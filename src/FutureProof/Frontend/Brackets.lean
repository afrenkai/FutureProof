module

public import FutureProof.Frontend.Syntax

@[expose] public meta section

open Lean Elab Term Meta Parser
set_option linter.unusedVariables false

namespace FutureProof

structure BracketFamily where
  declaration : Name
  arity : Nat
  operation : String
  arityError : String

def bracketFamily? (name : Name) : Option BracketFamily :=
  match name.eraseMacroScopes with
  | `list | `FutureProof.list | `_root_.FutureProof.list =>
      some ⟨`FutureProof.list, 1, "list type", "list type expects one element type"⟩
  | `array | `FutureProof.array | `_root_.FutureProof.array =>
      some ⟨`FutureProof.array, 1, "array type", "array type expects one element type"⟩
  | `optional | `FutureProof.optional | `_root_.FutureProof.optional =>
      some ⟨`FutureProof.optional, 1, "optional type", "optional type expects one element type"⟩
  | `io | `FutureProof.io | `_root_.FutureProof.io =>
      some ⟨`FutureProof.io, 1, "io type", "io type expects one result type"⟩
  | `state | `FutureProof.state | `_root_.FutureProof.state =>
      some ⟨`FutureProof.state, 2, "state type", "state type expects a store type and a value type"⟩
  | `reader | `FutureProof.reader | `_root_.FutureProof.reader =>
      some ⟨`FutureProof.reader, 2, "reader type", "reader type expects an environment type and a value type"⟩
  | `result | `FutureProof.result | `_root_.FutureProof.result =>
      some ⟨`FutureProof.result, 2, "result type", "result type expects a value type and an error type"⟩
  | `tuple | `FutureProof.tuple | `_root_.FutureProof.tuple =>
      some ⟨`FutureProof.tuple, 2, "tuple type", "tuple type expects two element types"⟩
  | other => none

partial def bracketReceiverName? (source : Syntax) : Option Name :=
  if source.isIdent then some source.getId
  else if source.isOfKind ``Parser.Term.explicitUniv then bracketReceiverName? source[0]
  else none

def bracketApplication (function : Term) (arguments : Array Term) : Term :=
  ⟨mkNode ``Parser.Term.app #[function.raw, mkNullNode (arguments.map (·.raw))]⟩

def elaborateBracketType (family : BracketFamily) (source : Syntax)
    (receiver : Term) (arguments : Array Term) (expected : Option Expr)
    (resolved : Option Expr) : TermElabM Expr :=
  withDiagnostic family.operation source expected do
    unless arguments.size == family.arity do throwErrorAt source family.arityError
    let value ← if let some value := resolved then pure value else mkConstWithFreshMVarLevels family.declaration
    discard <| addTermInfo receiver.raw value
    let function ← exprToSyntax value
    withoutErrToSorry <| withSynthesize (postpone := .yes) do
      let elaborated ← elabTermEnsuringType (bracketApplication function arguments) expected
      let elaborated ← instantiateMVars elaborated
      if #[`FutureProof.io, `FutureProof.state, `FutureProof.reader].contains family.declaration then pure elaborated else whnf elaborated

def elaborateBracketIndex (source : Syntax) (receiver : Term)
    (arguments : Array Term) (expected : Option Expr) (resolved : Option Expr := none) : TermElabM Expr :=
  withDiagnostic "index" source expected do
    unless arguments.size == 1 do throwErrorAt source "collection indexing expects one index"
    let index := arguments[0]!
    let receiver ← if let some value := resolved then do
      discard <| addTermInfo receiver.raw value
      exprToSyntax value
    else pure receiver
    withoutErrToSorry <| withSynthesize (postpone := .yes) do
      elabTermEnsuringType (← `(getElem $receiver:term $index:term (by get_elem_tactic))) expected

def bracketReceiverCandidates (receiver : Term) : TermElabM (Array Expr) :=
  match receiver.raw with
  | .ident information spelling name resolved => do
      let choices ← try resolveName receiver.raw name resolved [] catch error => do
        if error.isInterrupt || error.isRuntime then throw error
        pure []
      return (choices.filter fun choice => choice.2.1.isEmpty).toArray.map (·.1)
  | other => return #[← elabTerm receiver none]

def elaborateBrackets (source : Syntax) (receiver : Term)
    (arguments : Array Term) (expected : Option Expr) : TermElabM Expr := do
  let family := (bracketReceiverName? receiver).bind bracketFamily?
  let some family := family | return ← elaborateBracketIndex source receiver arguments expected
  let candidates ← bracketReceiverCandidates receiver
  let alias := candidates.find? (·.isConstOf family.declaration)
  let values := candidates.filter (fun value => !value.isConstOf family.declaration)
  if values.isEmpty then return ← elaborateBracketType family source receiver arguments expected alias
  let mut successes : Array (TermElabResult Expr) := #[]
  let mut failures : Array (TermElabResult Expr) := #[]
  for value in values do
    let indexed ← Term.observing <| elaborateBracketIndex source receiver arguments expected (some value)
    match indexed with
    | .ok value saved => successes := successes.push indexed
    | .error failure saved =>
        if failure.isInterrupt then throw failure
        if value.isFVar || !(← whnf (← inferType value)).isForall then
          failures := failures.push indexed
  if successes.size == 1 then
    if let some success := successes[0]? then return ← applyResult success
  if successes.size > 1 then
    return ← withDiagnostic "index" source expected do
      throwErrorAt receiver "ambiguous collection name"
  let typed ← Term.observing <| elaborateBracketType family source receiver arguments expected alias
  match typed with
  | .ok value saved => applyResult typed
  | .error failure saved =>
      if let some indexed := failures[0]? then applyResult indexed else applyResult typed

end FutureProof

syntax:max (name := FutureProof.singleBrackets) (priority := high)
  term:max dslSyntax(noWs "[" withoutPosition(term) "]") : term
syntax:max (name := FutureProof.multipleBrackets)
  term:max dslSyntax(noWs "[" withoutPosition(term) "," withoutPosition(term,*,?) "]") : term
syntax:max (name := FutureProof.emptyBrackets) term:max dslSyntax(noWs "[" "]") : term

@[term_elab FutureProof.singleBrackets]
def FutureProof.elaborateSingleBrackets : TermElab := fun source expected =>
  elaborateBrackets source ⟨(source.getArg 0)⟩ #[⟨(source.getArg 2)⟩] expected

@[term_elab FutureProof.multipleBrackets]
def FutureProof.elaborateMultipleBrackets : TermElab := fun source expected =>
  elaborateBrackets source ⟨(source.getArg 0)⟩
    (#[⟨(source.getArg 2)⟩] ++ (source.getArg 4).getSepArgs.map (fun argument => (⟨argument⟩ : Term))) expected

@[term_elab FutureProof.emptyBrackets]
def FutureProof.elaborateEmptyBrackets : TermElab := fun source expected =>
  elaborateBrackets source ⟨(source.getArg 0)⟩ #[] expected
