module

public import FutureProof.Runtime
public import Lean
public meta import FutureProof.Runtime
public meta import Lean

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.backendErrors : Bool := {
  defValue := false
  descr := "Include backend details when debugging DSL failures"
}

register_option futureproof.pretty : Bool := {
  defValue := false
  descr := "Print types using the proof DSL vocabulary"
}

namespace FutureProof

structure DiagnosticBinding where
  name : String
  type : String

structure Diagnostic where
  code : String
  operation : String
  message : String
  expectedType : Option String := none
  context : Array DiagnosticBinding := #[]
  hint : String
  backend : Option String := none

def diagnosticExpression (value : Expr) : MetaM String := do
  let value := Collections.sourceExpression (← instantiateMVars value)
  withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
    return (← PrettyPrinter.ppExpr value).pretty

def Diagnostic.render (diagnostic : Diagnostic) : String := Id.run do
  let mut lines := #[s!"[{diagnostic.code}] {diagnostic.operation}: {diagnostic.message}"]
  if let some expected := diagnostic.expectedType then lines := lines.push s!"Expected: {expected}"
  unless diagnostic.context.isEmpty do
    let bindings := diagnostic.context.map fun b => s!"{b.name}: {b.type}"
    lines := lines.push s!"Available: {String.intercalate ", " bindings.toList}"
  lines := lines.push s!"Hint: {diagnostic.hint}"
  if let some backend := diagnostic.backend then lines := lines.push s!"Backend detail: {backend}"
  return String.intercalate "\n" lines.toList

initialize diagnosticStore : Std.Mutex (Nat × Std.HashMap Name Diagnostic) ← Std.Mutex.new (0, {})

def rememberDiagnostic (diagnostic : Diagnostic) : BaseIO Name :=
  diagnosticStore.atomically do
    let (next, entries) ← get
    let token := Name.num `FutureProof.diagnosticToken next
    set (next + 1, entries.insert token diagnostic)
    return token

partial def diagnosticToken? : MessageData → Option Name
  | .tagged name body =>
      if name.getPrefix == `FutureProof.diagnosticToken then some name else diagnosticToken? body
  | .withContext _ body | .withNamingContext _ body | .nest _ body | .group body
  | .ofWidget _ body | .ofOriginatingSyntax _ body => diagnosticToken? body
  | .compose left right => diagnosticToken? left <|> diagnosticToken? right
  | .trace _ header children => diagnosticToken? header <|> children.findSome? diagnosticToken?
  | _ => none

def diagnosticOfException? (error : Exception) : BaseIO (Option Diagnostic) := do
  match error with
  | .error _ message =>
      match diagnosticToken? message with
      | some token => diagnosticStore.atomically do return (← get).2[token]?
      | none => return none
  | .internal .. => return none

def isInterfaceScopeType : Expr → Bool
  | .mdata information body => information.getBool `FutureProof.interfaceScope || isInterfaceScopeType body
  | _ => false

def diagnosticContext : MetaM (Array DiagnosticBinding) := do
  let mut bindings := #[]
  for decl in (← getLCtx) do
    unless decl.isImplementationDetail || isInterfaceScopeType decl.type do
      bindings := bindings.push { name := decl.userName.eraseMacroScopes.toString, type := ← diagnosticExpression decl.type }
  return bindings

def declarationOptions (options : Options) : Options :=
  ((options.setBool `autoImplicit false).setBool `linter.unusedVariables false).setBool `futureproof.pretty true

def diagnosticData (operation : String) (source : Syntax) (expected? : Option Expr)
    (error : Exception) : MetaM (Syntax × Diagnostic) :=
  Core.withCurrHeartbeats <| MonadRecDepth.withRecDepth 0 do
  let raw ← error.toMessageData.toString
  let expected ← expected?.filter (!·.isMVar) |>.mapM diagnosticExpression
  let ref := if source.getPos?.isSome then source else error.getRef
  return (ref, {
    code := "dsl.proof_failed", operation, message := raw
    expectedType := expected, context := ← diagnosticContext
    hint := "Check the goal, available bindings, and recipe."
    backend := if futureproof.backendErrors.get (← getOptions) then some raw else none
  })

def diagnosticFromException (operation : String) (source : Syntax) (expected? : Option Expr)
    (error : Exception) : MetaM Diagnostic := do
  if let some diagnostic ← diagnosticOfException? error then return diagnostic
  if error matches .internal .. then throw error
  return (← diagnosticData operation source expected? error).2

def diagnosticException (operation : String) (source : Syntax) (expected? : Option Expr)
    (error : Exception) : MetaM Exception :=
  Core.withCurrHeartbeats <| MonadRecDepth.withRecDepth 0 do
  if error matches .internal .. then return error
  if error.isInterrupt || error.toMessageData.hasTag (· == `FutureProof.diagnostic) then return error
  let (ref, diagnostic) ← diagnosticData operation source expected? error
  let token ← liftM (rememberDiagnostic diagnostic)
  return .error ref (.tagged `FutureProof.diagnostic (.tagged token diagnostic.render))

def withDiagnostic (operation : String) (source : Syntax) (expected? : Option Expr)
    (action : TermElabM result) : TermElabM result := do
  let start := (← Core.getMessageLog).toArray.size
  let initial ← Term.saveState
  tryCatchRuntimeEx (do
    let result ← action
    let msgs := (← Core.getMessageLog).toArray
    if let some failure := (msgs.extract start msgs.size).find? (·.severity == .error) then
      throw (.error source failure.data)
    return result) fun error => do
    if error matches .internal .. then throw error
    let error ← diagnosticException operation source expected? error
    initial.restore (restoreInfo := true)
    throw error

def withCommandDiagnostic (operation : String) (source : Syntax)
    (action : Elab.Command.CommandElabM Unit) : Elab.Command.CommandElabM Unit := do
  let initial ← get
  try
    action
    let msgs := (← get).messages.toArray
    if let some failure := (msgs.extract initial.messages.toArray.size msgs.size).find? (·.severity == .error) then
      throw (.error source failure.data)
  catch error =>
    if error matches .internal .. then throw error
    let error ← Elab.Command.liftTermElabM (liftM (diagnosticException operation source none error))
    modify fun state => { state with env := initial.env, messages := initial.messages, snapshotTasks := initial.snapshotTasks }
    throw error

end FutureProof

end
