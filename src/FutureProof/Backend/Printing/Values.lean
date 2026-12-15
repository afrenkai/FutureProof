module

public import FutureProof.Backend.Printing
public import FutureProof.Backend.DataTypes
public import FutureProof.Frontend.Logic

@[expose] public meta section

open Lean Meta PrettyPrinter Delaborator SubExpr

namespace FutureProof.Printing.Values
set_option linter.unusedVariables false

@[delab app]
def parallelCollection : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let .const name levels := expression.getAppFn | Delaborator.failure
  unless (Collections.sourceOperation name).isSome do Delaborator.failure
  let original := Collections.sourceExpression expression
  if original == expression then Delaborator.failure
  withTheReader SubExpr (fun context => {context with expr := original}) delab

mutual
partial def valueWithType (type : Expr) : Delab := withIncRecDepth do
  let callable ← if (← resolveCallSignature? type).isSome then pure true else pure (← whnf type).isForall
  unless callable do return ← delab
  let expression ← getExpr
  match expression with
  | .mdata information body => withMDataExpr (valueWithType type)
  | .app function argument =>
    if expression.isAppOfArity ``id 2 then withNaryArg 1 (valueWithType type) else delab
  | .lam name domain body information =>
    let signature ← if let some signature ← resolveCallSignature? type then pure signature
      else pure ({arity := 1, type} : CallSignature)
    let (parameters, output) ← lambdaGroup signature.type signature.arity signature.zeroArguments
    if parameters.isEmpty then `(lambda: $output:term)
    else `(lambda ($parameters:proofParam,*): $output:term)
  | other => delab

partial def lambdaGroup (type : Expr) (remaining : Nat) (empty : Bool) :
    DelabM (Array (TSyntax `proofParam) × Term) := withIncRecDepth do
  if remaining == 0 && !empty then return (#[], ← valueWithType type)
  let expression ← getExpr
  match expression with
  | .mdata information body => withMDataExpr (lambdaGroup type remaining empty)
  | .app function argument =>
    if expression.isAppOfArity ``id 2 then return ← withNaryArg 1 (lambdaGroup type remaining empty)
    expandLambdaGroup type remaining empty
  | .lam name domain body information =>
    match remaining with
    | 0 =>
      if empty then
        let .forallE typeName input output inputInformation ← whnf type | Delaborator.failure
        unless input.isConstOf ``Unit do Delaborator.failure
        withBindingBodyUnusedName fun invocation => do
          let value ← valueWithType (output.instantiate1 (mkConst ``Unit.unit))
          return (#[], value)
      else return (#[], ← valueWithType type)
    | count + 1 =>
      let .forallE typeName input output inputInformation ← whnf type | Delaborator.failure
      let optional := input.isAppOfArity ``optParam 2
      let inputSyntax ← descend input 0 do
        if optional then withNaryArg 0 delab else delab
      let defaultValue ← if optional then some <$> descend input 0 (withNaryArg 1 delab) else pure none
      let chosen ← getUnusedName name body
      withBindingBody' chosen (fun value => return (← mkAnnotatedIdent chosen value, value)) fun (name, value) => do
        let parameter ← match inputInformation with
          | .implicit | .strictImplicit => `(proofParam| implicit $name:ident : $inputSyntax:term)
          | .instImplicit => `(proofParam| requires $name:ident : $inputSyntax:term)
          | .default =>
            if let some defaultValue := defaultValue then
              `(proofParam| $name:ident : $inputSyntax:term = $defaultValue:term)
            else `(proofParam| $name:ident : $inputSyntax:term)
        let (parameters, result) ← lambdaGroup (output.instantiate1 value) count empty
        return (#[parameter] ++ parameters, result)
  | other =>
    if remaining == 0 && !empty then return (#[], ← valueWithType type)
    expandLambdaGroup type remaining empty

partial def expandLambdaGroup (type : Expr) (remaining : Nat) (empty : Bool) :
    DelabM (Array (TSyntax `proofParam) × Term) := withIncRecDepth do
  let count := remaining + if empty then 1 else 0
  if count == 0 then Delaborator.failure
  let expression ← getExpr
  let expanded ← forallBoundedTelescope (← whnf type) (some count) fun inputs output => do
    unless inputs.size == count do Delaborator.failure
    mkLambdaFVars inputs (mkAppN expression inputs)
  withTheReader SubExpr (fun context => {context with expr := expanded}) (lambdaGroup type remaining empty)
end

@[delab lam]
def lambdaValue : Delab := whenPPOption futureproof.pretty.get do
  valueWithType (← inferType (← getExpr))

@[delab app.id]
def callableValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let arguments := expression.getAppArgs
  unless arguments.size >= 2 do Delaborator.failure
  let type := arguments[0]!
  unless (← resolveCallSignature? type).isSome || (← whnf type).isForall do Delaborator.failure
  let function ← withNaryArg 1 (valueWithType type)
  if arguments.size == 2 then return function
  let mut printed : Array Term := #[]
  for index in [2:arguments.size] do
    printed := printed.push (← withNaryArg index delab)
  callApplications type function (arguments.extract 2 arguments.size) printed


partial def recordFields : DelabM (Array (TSyntax `namedArgument)) := withIncRecDepth do
  let expression ← getExpr
  let some constructor ← isConstructorApp? expression | Delaborator.failure
  let arguments := expression.getAppArgs
  let type ← (arguments.extract 0 constructor.numParams).foldlM (init := ← inferType expression.getAppFn) fun type argument => do
    let .forallE name domain body information ← whnf type | Delaborator.failure
    return body.instantiate1 argument
  collectRecordFields constructor arguments 0 type
where
  collectRecordFields (constructor : ConstructorVal) (arguments : Array Expr)
      (index : Nat) (type : Expr) : DelabM (Array (TSyntax `namedArgument)) := withIncRecDepth do
    if index == constructor.numFields then return #[]
    let env ← getEnv
    let some name := (getStructureFields env constructor.induct)[index]? | Delaborator.failure
    let some information := Lean.getFieldInfo? env constructor.induct name | Delaborator.failure
    let .forallE parameter domain output binderInformation ← whnf type | Delaborator.failure
    let position := constructor.numParams + index
    let some value := arguments[position]? | Delaborator.failure
    let fields ← withNaryArg position do
      let parent ← if let some parent := information.subobject? then do
        let nested ← isConstructorApp? (← getExpr)
        if nested.any (fun nested => nested.induct == parent) then some <$> recordFields else pure none
      else pure none
      if let some fields := parent then return fields
      let printed ← valueWithType domain
      let fieldPosition ← nextExtraPos
      let field : Ident := ⟨annotatePos fieldPosition (mkIdent name)⟩
      addFieldInfo fieldPosition information.projFn name field value
      return #[← `(namedArgument| $field:ident = $printed:term)]
    let remaining ← collectRecordFields constructor arguments (index + 1) (output.instantiate1 value)
    return fields ++ remaining

@[delab app]
def recordValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let some constructor ← isConstructorApp? expression | Delaborator.failure
  let env ← getEnv
  unless isStructure env constructor.induct do Delaborator.failure
  unless expression.getAppNumArgs == constructor.numParams + constructor.numFields do Delaborator.failure
  if hasPPUsingAnonymousConstructorAttribute env constructor.induct then Delaborator.failure
  unless (appUnexpanderAttribute.getValues env constructor.name).isEmpty do Delaborator.failure
  unless ← getPPOption getPPStructureInstances do Delaborator.failure
  let type ← withType delab
  let fields ← recordFields
  if fields.isEmpty then `($type:term()) else `($type:term($fields:namedArgument,*))

@[delab app.Array.mk, delab app.List.toArray]
def arrayValue : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let source ← withNaryArg 1 delab
  match source with
  | `([$entries:term,*]) => `(array($entries:term,*))
  | other => do
    let method := mkIdent `toArray
    `(($source:term).$method:ident())

@[delab app.Vector.mk]
def vectorValue : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 4 do Delaborator.failure
  let printed ← withNaryArg 2 delab
  let `(array($values:term,*)) := printed | Delaborator.failure
  `(vec<$values:term,*>)

def constructorReference (name : Name) (levels : List Level) : Delab :=
  FutureProof.Printing.referenceSyntax name levels

@[delab app.And.intro]
def conjunctionValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  unless expression.getAppNumArgs == 4 do Delaborator.failure
  let name ← constructorReference ``FutureProof.both expression.getAppFn.constLevels!
  let left ← withNaryArg 2 delab
  let right ← withNaryArg 3 delab
  `($name:term($left:term, $right:term))

@[delab app.Iff.intro, delab app.FutureProof.equivalence]
def equivalenceValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  unless expression.getAppNumArgs == 4 do Delaborator.failure
  let name ← constructorReference ``FutureProof.equivalence []
  let forwardType ← inferType expression.getAppArgs[2]!
  let backwardType ← inferType expression.getAppArgs[3]!
  let forward ← withNaryArg 2 (valueWithType (markCallType forwardType 1))
  let backward ← withNaryArg 3 (valueWithType (markCallType backwardType 1))
  `($name:term($forward:term, $backward:term))

@[delab app.Or.inl, delab app.Or.inr]
def disjunctionValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  unless expression.getAppNumArgs == 3 do Delaborator.failure
  let name ← constructorReference (if expression.getAppFn.isConstOf ``Or.inl then ``FutureProof.either_left else ``FutureProof.either_right) expression.getAppFn.constLevels!
  let evidence ← withNaryArg 2 delab
  `($name:term($evidence:term))

@[delab app.Eq.refl]
def equalityValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  unless expression.getAppNumArgs == 2 do Delaborator.failure
  let name ← constructorReference ``FutureProof.same expression.getAppFn.constLevels!
  if (← read).inPattern then return ← `($name:term())
  let value ← withNaryArg 1 delab
  `($name:term($value:term))

@[delab app.Exists.intro]
def witnessValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  unless expression.getAppNumArgs == 4 do Delaborator.failure
  let name ← constructorReference ``FutureProof.witness expression.getAppFn.constLevels!
  let value ← withNaryArg 2 delab
  let evidence ← withNaryArg 3 delab
  `($name:term($value:term, $evidence:term))

@[delab app.True.intro]
def truthValue : Delab := whenPPOption futureproof.pretty.get do
  constructorReference ``FutureProof.truth []

@[delab app.Except.ok, delab app.Except.error]
def resultValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  unless expression.getAppNumArgs == 3 do Delaborator.failure
  let value ← withNaryArg 2 delab
  if expression.getAppFn.isConstOf ``Except.ok then `(success($value:term)) else `(failure($value:term))

@[delab app.False.elim]
def impossibleValue : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let evidence ← withNaryArg 1 delab
  `(match ($evidence:term) {})

end FutureProof.Printing.Values
