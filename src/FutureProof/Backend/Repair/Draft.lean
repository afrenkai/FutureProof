module

public import FutureProof.Backend.Proof.Model
public import FutureProof.Frontend.Diagnostics
public meta import FutureProof.Backend.Proof.Model

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.inspectDraft : Bool := {
  defValue := false
  descr := "Inspect an unfinished proof without exporting a declaration"
}

register_option futureproof.draftSession : Name := {
  defValue := .anonymous
  descr := "Internal draft inspection session"
}

register_option futureproof.draftOwner : Name := {
  defValue := .anonymous
  descr := "Internal enclosing draft step"
}

namespace FutureProof

initialize draftRoots : EnvExtension (Array Name) ← registerEnvExtension (pure #[])
initialize nativeDraftRoots : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

def draftInspectionEnabled : TermElabM Bool := do
  if !futureproof.inspectDraft.get (← getOptions) then return false
  return (draftRoots.getState (← getEnv)).contains (futureproof.draftSession.get (← getOptions))

def nativeDraftInspectionEnabled : TermElabM Bool := do
  return (← draftInspectionEnabled) &&
    (nativeDraftRoots.getState (← getEnv)).contains (futureproof.draftSession.get (← getOptions))

def draftHoleFunction? (value : Expr) : Option Expr := do
  guard <| value.isAppOf ``sorryAx && value.getAppNumArgs >= 3
  let tag ← value.getArg! 2 |>.name?
  guard <| tag.eraseMacroScopes == `FutureProof.draftHole || tag.eraseMacroScopes == `FutureProof.nativeDraftHole
  return value.getBoundedAppFn (value.getAppNumArgs - 3)

def draftHoleName? (value : Expr) : Option Name := do
  let function ← draftHoleFunction? value
  (function.getArg! 2).name?

def isNativeDraftHole (value : Expr) : Bool :=
  (draftHoleName? value).any (fun name => name.eraseMacroScopes == `FutureProof.nativeDraftHole)

set_option linter.unusedVariables false in
partial def onlyDraftHoles (value : Expr) : Bool :=
  if (draftHoleFunction? value).isSome then
    onlyDraftHoles (value.getArg! 0) && (value.getAppArgs.extract 3 value.getAppNumArgs).all onlyDraftHoles
  else if value.isConstOf ``sorryAx then false
  else match value with
    | .app function argument => onlyDraftHoles function && onlyDraftHoles argument
    | .lam name type body info | .forallE name type body info => onlyDraftHoles type && onlyDraftHoles body
    | .letE name type definition body nondependent => onlyDraftHoles type && onlyDraftHoles definition && onlyDraftHoles body
    | .mdata data body | .proj structureName index body => onlyDraftHoles body
    | other => true

def hasUnresolvedPlaceholders (expression : Expr) : CoreM Bool := do
  return expression.hasExprMVar ||
    (!(← getOptions).getBool `FutureProof.inferUniverses false && expression.hasLevelMVar)

def draftPlaceholder (type : Expr) (allowPendingProofs : Bool := false) : TermElabM Expr := do
  let type ← instantiateMVars type
  if !allowPendingProofs && (← hasUnresolvedPlaceholders type) then
    throwError "proof hole requires an explicit type"
  let context ← getLCtx
  let native := (← nativeDraftInspectionEnabled) && context.any LocalDecl.isAuxDecl
  let locals := if native then #[] else context.getFVars
  let mut closedType := type
  for binding in locals.reverse do
    let declaration ← binding.fvarId!.getDecl
    let domain ← instantiateMVars declaration.type
    if ← hasUnresolvedPlaceholders domain then throwError "proof hole requires an explicit type"
    closedType := .forallE declaration.userName domain (closedType.abstract #[binding]) .default
  let tag ← mkFreshUserName (if native then `FutureProof.nativeDraftHole else `FutureProof.draftHole)
  let taggedType := mkForall `tag .default (mkConst ``Lean.Name) closedType
  let function := mkApp (← mkSorry taggedType true) (toExpr tag)
  return mkAppN function locals

def recordDraftFailure (step : Step) (expected? : Option Expr) (error? : Option Exception) : TermElabM Checked := do
  let some type := expected? | throwErrorAt step.value "proof hole requires an explicit type"
  return {type, value := ← draftPlaceholder type, isHole := error?.isNone, failure? := error?}

structure DraftScope where
  id : Name
  session : Name
  owner : Name
  source : Syntax
  context : LocalContext
  metacontext : MetavarContext
  nodes : Array Node
  deriving TypeName, Inhabited

set_option linter.unusedVariables false in
partial def draftScopes (tree : InfoTree) : Array DraftScope :=
  match tree with
  | .context context subtree => draftScopes subtree
  | .node information children =>
      let current := match information with
        | .ofCustomInfo custom => custom.value.get? DraftScope |>.toArray
        | other => #[]
      children.foldl (fun scopes child => scopes ++ draftScopes child) current
  | .hole identifier => #[]

structure NativeEvidence where
  session : Name
  owner : String
  namespacePrefix : Name := .anonymous
  openDecls : List OpenDecl := []
  expression : Syntax := .missing
  goal : Expr
  context : LocalContext
  metacontext : MetavarContext
  localInstances : LocalInstances
  placeholder : Expr
  deriving TypeName, Inhabited

set_option linter.unusedVariables false in
partial def nativeEvidenceScopes (tree : InfoTree)
    (metacontext? : Option MetavarContext := none) : Array NativeEvidence :=
  match tree with
  | .context (.commandCtx context) subtree => nativeEvidenceScopes subtree (some context.mctx)
  | .context context subtree => nativeEvidenceScopes subtree metacontext?
  | .node information children =>
      let current := match information with
        | .ofCustomInfo custom => custom.value.get? NativeEvidence |>.toArray.map fun evidence =>
            {evidence with metacontext := metacontext?.getD evidence.metacontext}
        | other => #[]
      children.foldl (fun scopes child => scopes ++ nativeEvidenceScopes child metacontext?) current
  | .hole identifier => #[]

end FutureProof
