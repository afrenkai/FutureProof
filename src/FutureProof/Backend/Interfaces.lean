module

public import FutureProof.Backend.DataTypes

@[expose] public meta section

open Lean Elab Term Meta

syntax (name := interfaceDeclaration) dslSyntax((docComment)? "interface " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  ("returns" "(" withoutForbidden(term) ")")? ("extends" "(" term,+ ")")?
  "{" recordField* "}" ("deriving" ident,+)?) : command

syntax (name := implementationDeclaration) dslSyntax(("local ")? "impl " ident "(" withoutForbidden(sepBy(proofParam, ",")) ")"
  "returns" "(" withoutForbidden(term) ")" " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : command

syntax:max (name := FutureProof.implementationBody) "implementation_body% " term : term

@[term_elab FutureProof.implementationBody]
def FutureProof.elaborateImplementationBody : TermElab := fun source expected => do
  let expected ← expected.mapM instantiateMVars
  let elaborate := elabTermEnsuringType source[1] expected (implicitLambda := false)
  if expected.any Expr.hasLevelMVar then FutureProof.withUniverseInference elaborate else elaborate

elab_rules : command
  | `(command| $[$documentation:docComment]? interface $name:ident $[($parameters:proofParam,*)]? $[returns ($output:term)]? $[extends ($parents:term,*)]?
      { $fields:recordField* } $[deriving $derivations:ident,*]?) =>
    FutureProof.elaborateRecord name (parameters.map (·.getElems) |>.getD #[]) output
      (parents.map (·.getElems) |>.getD #[]) fields (derivations.map (·.getElems) |>.getD #[]) true documentation
  | `(command| $[local%$locality?]? impl $name:ident ($parameters:proofParam,*) returns ($output:term)
      { $steps:proofStmt* return $value:term; }) => do
    Command.withScope (fun scope => {scope with opts := Elab.async.set (FutureProof.declarationOptions scope.opts) false}) <|
      FutureProof.withCommandDiagnostic s!"implementation {name.getId.eraseMacroScopes}" (← getRef) do
        let type ← liftMacroM <| FutureProof.bindParameters parameters.getElems output false
        let body ← `(proof { $steps:proofStmt* return $value:term; })
        let body ← liftMacroM <| FutureProof.bindParameters parameters.getElems body true
        let body ← `(no_implicit_lambda% (implementation_body% $body:term))
        let declaration ← if locality?.isSome then
          `(command| local instance $name:ident : $type:term := $body:term)
        else `(command| instance $name:ident : $type:term := $body:term)
        Command.elabCommand declaration

syntax:lead (name := interfaceScope) dslSyntax("using" "(" withoutForbidden(term,+) ")" ppSpace term) : term

partial def FutureProof.elaborateInterfaceChoices (implementations : List Term) (body : Term)
    (expected : Option Expr) : TermElabM Expr := do
  match implementations with
  | [] => elabTermEnsuringType body expected
  | implementation :: remaining =>
    let value ← ensureComplete implementation (← elabTermEnsuringType implementation none)
    let type ← inferType value
    unless (← isClass? type).isSome do
      throwErrorAt implementation "interface scope requires an interface implementation"
    let name ← mkFreshUserName `selectedInterface
    let type := mkMData (KVMap.empty.setBool `FutureProof.interfaceScope true) type
    withLetDecl name type value fun binding => do
      let declaration ← binding.fvarId!.getDecl
      withLocalInstances [declaration] do
        let result ← ensureComplete body (← elaborateInterfaceChoices remaining body expected)
        return .letE name (← instantiateMVars type) (← instantiateMVars value)
          (result.abstract #[binding]) false

@[term_elab interfaceScope]
def FutureProof.elaborateInterfaceScope : TermElab := fun source expected =>
  withDiagnostic "interface scope" source expected do
    let `(using($implementations:term,*) $body:term) := source | throwUnsupportedSyntax
    elaborateInterfaceChoices implementations.getElems.toList body expected
