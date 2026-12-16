module

public import FutureProof.Backend.Declarations
public import FutureProof.Backend.Functions
public import FutureProof.Backend.Proof
public import FutureProof.Frontend.Language
public meta import FutureProof.Backend.Declarations
public meta import FutureProof.Backend.Functions
public meta import FutureProof.Backend.Proof
public meta import FutureProof.Frontend.Language

@[expose] public meta section

open Lean Meta PrettyPrinter Delaborator SubExpr

namespace FutureProof.Printing

set_option linter.unusedVariables false

@[term_elab FutureProof.displayType]
def elaborateDisplayType : Elab.Term.TermElab := fun source expected => do
  let type ← Elab.Term.elabType source[1]
  Elab.Term.ensureHasType expected (mkMData (KVMap.empty.setBool `FutureProof.displayType true) type)

def referenceSyntax (name : Name) (levels : List Level) : Delab :=
  withTheReader SubExpr (fun context => { context with expr := mkConst name levels }) delabConst

def prettyApp (arity : Nat) (render : Expr → Delab) : Delab :=
  whenPPOption futureproof.pretty.get do
    let expression ← getExpr
    unless expression.getAppNumArgs == arity do Delaborator.failure
    render expression

def unaryBracketType (family : Name) : Delab := prettyApp 1 fun _ => do
  let element ← withNaryArg 0 delab
  let ident := mkIdent family
  `($ident:ident[$element:term])

def binaryBracketType (family : Name) : Delab := prettyApp 2 fun expression => do
  let first ← withNaryArg 0 delab
  let second ← withNaryArg 1 delab
  let target ← referenceSyntax family expression.getAppFn.constLevels!
  `($target:term[$first:term, $second:term])

def formatParam (name : Ident) (input : Term) (info : BinderInfo) (default? : Option Term) :
    DelabM (TSyntax `proofParam) :=
  match info with
  | .implicit | .strictImplicit => `(proofParam| implicit $name:ident : $input:term)
  | .instImplicit => `(proofParam| requires $name:ident : $input:term)
  | .default =>
    if let some defaultValue := default? then `(proofParam| $name:ident : $input:term = $defaultValue:term)
    else `(proofParam| $name:ident : $input:term)

partial def callGroup (remaining : Nat) (empty : Bool) :
    DelabM (Array (TSyntax `proofParam) × Array Term × Term) := do
  match ← getExpr with
  | .mdata _ _ => withMDataExpr (callGroup remaining empty)
  | expression =>
    match remaining with
    | 0 =>
      let output ← if empty then do
        let .forallE _ domain _ _ := expression | Delaborator.failure
        unless domain.isConstOf ``Unit do Delaborator.failure
        withBindingBodyUnusedName fun _ => delab
      else delab
      return (#[], #[], output)
    | count + 1 =>
      let .forallE _ domain _ information := expression | Delaborator.failure
      let optional := domain.isAppOfArity ``optParam 2
      let input ← withBindingDomain (if optional then withNaryArg 0 delab else delab)
      let defaultValue ← if optional then some <$> withBindingDomain (withNaryArg 1 delab) else pure none
      withBindingBodyUnusedName fun name => do
        let parameter ← formatParam ⟨name⟩ input information defaultValue
        let (named, positional, output) ← callGroup count empty
        return (#[parameter] ++ named, #[input] ++ positional, output)

@[delab mdata]
def callType : Delab := do
  if ← getPPOption getPPMData then Delaborator.failure
  let .mdata information _ ← getExpr | Delaborator.failure
  if information.getBool `FutureProof.displayType then
    return ← withOptions (·.setBool `futureproof.pretty true) (withMDataExpr delab)
  let some (.ofNat arity) := information.find `FutureProof.callArity | Delaborator.failure
  withOptions (·.setBool `futureproof.pretty true) do
    let (named, positional, output) ← withMDataExpr <| callGroup arity (information.getBool `FutureProof.callEmpty)
    if information.getBool `FutureProof.callParameterNames && !named.isEmpty then
      `(($named:proofParam,*) -> $output:term)
    else `(($positional:term,*) -> $output:term)

@[delab app.IO, delab app.FutureProof.io] def ioType : Delab := unaryBracketType `io
@[delab app.List, delab app.FutureProof.list] def listType : Delab := unaryBracketType `list
@[delab app.Option, delab app.FutureProof.optional] def optionalType : Delab := unaryBracketType `optional
@[delab app.Array, delab app.FutureProof.array] def arrayType : Delab := unaryBracketType `array
@[delab app.FutureProof.state, delab app.StateM] def stateType : Delab := binaryBracketType ``FutureProof.state
@[delab app.FutureProof.reader, delab app.ReaderM] def readerType : Delab := binaryBracketType ``FutureProof.reader

@[delab app.Vector]
def vectorType : Delab := prettyApp 2 fun _ => do
  `(vec<$(← withNaryArg 0 delab):term, $(← withNaryArg 1 delab):term>)

@[delab app.Prod]
def tupleType : Delab := prettyApp 2 fun _ => do
  `(tuple($(← withNaryArg 0 delab):term, $(← withNaryArg 1 delab):term))

@[delab app.Except]
def resultType : Delab := prettyApp 2 fun _ => do
  let error ← withNaryArg 0 delab
  let value ← withNaryArg 1 delab
  let family := mkIdent `result
  `($family:ident[$value:term, $error:term])

@[delab sort]
def propositionSort : Delab := whenPPOption futureproof.pretty.get do
  let .sort level ← getExpr | Delaborator.failure
  unless level.isZero do Delaborator.failure
  referenceSyntax ``prop []

@[delab forallE]
def quantifiedType : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let .forallE _ domain body information := expression | Delaborator.failure
  if ← isProp expression then
    let input ← withBindingDomain delab
    let implication ← if !body.hasLooseBVar 0 && information.isExplicit then isProp domain else pure false
    withBindingBodyUnusedName fun name => do
      let name : Ident := ⟨name⟩
      let output ← delab
      if implication then return ← `($input:term implies $output:term)
      match information with
      | .default => `(forall ($name:ident : $input:term), $output:term)
      | .implicit | .strictImplicit => `(forall (implicit $name:ident : $input:term), $output:term)
      | .instImplicit => `(forall (requires $name:ident : $input:term), $output:term)
  else
    let empty := domain.isConstOf ``Unit && !body.hasLooseBVar 0
    let (named, positional, output) ← callGroup (if empty then 0 else 1) empty
    if !empty && (body.hasLooseBVar 0 || information != .default || domain.isAppOfArity ``optParam 2) then
      `(($named:proofParam,*) -> $output:term)
    else `(($positional:term,*) -> $output:term)

@[delab app.Exists]
def existentialType : Delab := prettyApp 2 fun _ => do
  let input ← withNaryArg 0 delab
  withNaryArg 1 do
    let predicate := FutureProof.exposeCallValue (← getExpr)
    let predicate ← if predicate.isLambda then pure predicate else etaExpand predicate
    withTheReader SubExpr (fun context => {context with expr := predicate}) do
      withBindingBodyUnusedName fun name => do
        let name : Ident := ⟨name⟩
        `(exists ($name:ident : $input:term), $(← delab):term)

partial def callArguments (type : Expr) (remaining : Nat) (empty : Bool)
    (runtime : Array Expr) (printed : Array Term) (runtimePosition printedPosition : Nat)
    (visible : Array Term := #[]) (receiver : Option Nat := none)
    (named : Array (TSyntax `namedArgument) := #[])
    : DelabM (Expr × Nat × Nat × Array Term × Array (TSyntax `namedArgument)) := do
  match remaining with
  | 0 => return (type, runtimePosition, printedPosition, visible, named)
  | count + 1 =>
    let .forallE name domain body information ← whnf type | Delaborator.failure
    let some value := runtime[runtimePosition]? | Delaborator.failure
    let output := body.instantiate1 value
    if receiver == some runtimePosition then
      callArguments output count empty runtime printed (runtimePosition + 1) printedPosition visible receiver named
    else if information.isExplicit then
      let some source := printed[printedPosition]? | Delaborator.failure
      let visible := if empty && count == 0 then visible else visible.push source
      callArguments output count empty runtime printed (runtimePosition + 1) (printedPosition + 1) visible receiver named
    else
      let named ← if information != .instImplicit && !body.hasLooseBVar 0 &&
          !(← whnf domain).isSort && !(← isProp domain) then
        let parameter := mkIdent name
        pure (named.push (← `(namedArgument| $parameter:ident = $(← withNaryArg runtimePosition delab):term)))
      else pure named
      callArguments output count empty runtime printed (runtimePosition + 1) printedPosition visible receiver named

partial def callApplications (type : Expr) (function : Term) (runtime : Array Expr) (printed : Array Term)
    (runtimePosition printedPosition : Nat := 0) (receiver : Option Nat := none) : Delab := do
  if runtimePosition == runtime.size then
    unless printedPosition == printed.size do Delaborator.failure
    return function
  let signature ← if let some signature ← resolveCallSignature? type then pure signature else do
    let supplied := runtime.size - runtimePosition
    pure ({arity := min supplied ((← nativeCallBoundary? type).getD supplied), type} : CallSignature)
  let count := signature.arity + if signature.zeroArguments then 1 else 0
  if count == 0 then Delaborator.failure
  let (output, runtimePosition, printedPosition, arguments, named) ←
    callArguments signature.type count signature.zeroArguments runtime printed runtimePosition printedPosition #[] receiver
  let function ← if named.isEmpty then
    if !arguments.isEmpty then `($function:term($arguments:term,*))
    else if signature.zeroArguments || receiver.isSome then `($function:term())
    else pure function
  else
    let positional ← arguments.mapM fun argument => `(callArgument| $argument:term)
    let named ← named.mapM fun argument => `(callArgument| $argument:namedArgument)
    let combined := positional ++ named
    `($function:term($combined:callArgument,*))
  callApplications output function runtime printed runtimePosition printedPosition receiver

@[delab app]
def application : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  if expression.getAppFn.isLambda then
    if ← isType expression then
      let reduced := expression.getAppFn.betaRev expression.getAppRevArgs (preserveMData := true)
      if reduced != expression then
        return ← withTheReader SubExpr (fun context => {context with expr := reduced}) delab
  let printed ← delabApp
  unless printed.raw.isOfKind ``Lean.Parser.Term.app do return printed
  let function : Term := ⟨printed.raw[0]⟩
  let arguments := printed.raw[1].getArgs
  if arguments.any (·.isOfKind ``Lean.Parser.Term.namedArgument) || function.raw.isOfKind ``Lean.Parser.Term.explicit then return printed
  let arguments := arguments.map fun argument => (⟨argument⟩ : Term)
  let runtime := expression.getAppArgs
  let identity := expression.getAppFn.isConstOf ``id && runtime.size >= 2
  let type ← if identity then pure runtime[0]! else inferType expression.getAppFn
  let runtime := if identity then runtime.extract 2 runtime.size else runtime
  let receiver ← if function.raw.isOfKind ``Lean.Parser.Term.proj then pure ((← appFieldNotationCandidate?).map Prod.fst) else pure none
  callApplications type function runtime arguments (receiver := receiver)

namespace Values

@[delab app]
def parallelCollection : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let .const name _ := expression.getAppFn | Delaborator.failure
  unless (Collections.sourceOperation name).isSome do Delaborator.failure
  let original := Collections.sourceExpression expression
  if original == expression then Delaborator.failure
  withTheReader SubExpr (fun context => {context with expr := original}) delab

mutual
partial def valueWithType (type : Expr) : Delab := withIncRecDepth do
  unless (← resolveCallSignature? type).isSome || (← whnf type).isForall do return ← delab
  let expression ← getExpr
  match expression with
  | .mdata _ _ => withMDataExpr (valueWithType type)
  | .app _ _ => if expression.isAppOfArity ``id 2 then withNaryArg 1 (valueWithType type) else delab
  | .lam _ _ _ _ =>
    let signature := (← resolveCallSignature? type).getD {arity := 1, type}
    let (parameters, output) ← lambdaGroup signature.type signature.arity signature.zeroArguments
    if parameters.isEmpty then `(lambda: $output:term) else `(lambda ($parameters:proofParam,*): $output:term)
  | _ => delab

partial def lambdaGroup (type : Expr) (remaining : Nat) (empty : Bool) :
    DelabM (Array (TSyntax `proofParam) × Term) := withIncRecDepth do
  if remaining == 0 && !empty then return (#[], ← valueWithType type)
  let expression ← getExpr
  match expression with
  | .mdata _ _ => withMDataExpr (lambdaGroup type remaining empty)
  | .app _ _ =>
    if expression.isAppOfArity ``id 2 then return ← withNaryArg 1 (lambdaGroup type remaining empty)
    expandLambdaGroup type remaining empty
  | .lam name _ body _ =>
    match remaining with
    | 0 =>
      if empty then
        let .forallE _ input output _ ← whnf type | Delaborator.failure
        unless input.isConstOf ``Unit do Delaborator.failure
        withBindingBodyUnusedName fun _ => return (#[], ← valueWithType (output.instantiate1 (mkConst ``Unit.unit)))
      else return (#[], ← valueWithType type)
    | count + 1 =>
      let .forallE _ input output inputInformation ← whnf type | Delaborator.failure
      let optional := input.isAppOfArity ``optParam 2
      let inputSyntax ← descend input 0 (if optional then withNaryArg 0 delab else delab)
      let defaultValue ← if optional then some <$> descend input 0 (withNaryArg 1 delab) else pure none
      let chosen ← getUnusedName name body
      withBindingBody' chosen (fun value => return (← mkAnnotatedIdent chosen value, value)) fun (name, value) => do
        let parameter ← formatParam name inputSyntax inputInformation defaultValue
        let (parameters, result) ← lambdaGroup (output.instantiate1 value) count empty
        return (#[parameter] ++ parameters, result)
  | _ => expandLambdaGroup type remaining empty

partial def expandLambdaGroup (type : Expr) (remaining : Nat) (empty : Bool) :
    DelabM (Array (TSyntax `proofParam) × Term) := withIncRecDepth do
  let count := remaining + if empty then 1 else 0
  if count == 0 then Delaborator.failure
  let expression ← getExpr
  let expanded ← forallBoundedTelescope (← whnf type) (some count) fun inputs _ => do
    unless inputs.size == count do Delaborator.failure
    mkLambdaFVars inputs (mkAppN expression inputs)
  withTheReader SubExpr (fun context => {context with expr := expanded}) (lambdaGroup type remaining empty)
end

@[delab lam]
def lambdaValue : Delab := whenPPOption futureproof.pretty.get do
  valueWithType (← inferType (← getExpr))

@[delab app.id]
def callableValue : Delab := whenPPOption futureproof.pretty.get do
  let arguments := (← getExpr).getAppArgs
  unless arguments.size >= 2 do Delaborator.failure
  let type := arguments[0]!
  unless (← resolveCallSignature? type).isSome || (← whnf type).isForall do Delaborator.failure
  let function ← withNaryArg 1 (valueWithType type)
  if arguments.size == 2 then return function
  let mut printed : Array Term := #[]
  for index in [2:arguments.size] do printed := printed.push (← withNaryArg index delab)
  callApplications type function (arguments.extract 2 arguments.size) printed

partial def recordFields : DelabM (Array (TSyntax `namedArgument)) := withIncRecDepth do
  let expression ← getExpr
  let some constructor ← isConstructorApp? expression | Delaborator.failure
  let arguments := expression.getAppArgs
  let type ← (arguments.extract 0 constructor.numParams).foldlM (init := ← inferType expression.getAppFn) fun type argument => do
    let .forallE _ _ body _ ← whnf type | Delaborator.failure
    return body.instantiate1 argument
  collectRecordFields constructor arguments 0 type
where
  collectRecordFields (constructor : ConstructorVal) (arguments : Array Expr)
      (index : Nat) (type : Expr) : DelabM (Array (TSyntax `namedArgument)) := withIncRecDepth do
    if index == constructor.numFields then return #[]
    let env ← getEnv
    let some name := (getStructureFields env constructor.induct)[index]? | Delaborator.failure
    let some information := Lean.getFieldInfo? env constructor.induct name | Delaborator.failure
    let .forallE _ domain output _ ← whnf type | Delaborator.failure
    let position := constructor.numParams + index
    let some value := arguments[position]? | Delaborator.failure
    let fields ← withNaryArg position do
      let parent ← if let some parent := information.subobject? then do
        let nested ← isConstructorApp? (← getExpr)
        if nested.any (·.induct == parent) then some <$> recordFields else pure none
      else pure none
      if let some fields := parent then return fields
      let printed ← valueWithType domain
      let fieldPosition ← nextExtraPos
      let field : Ident := ⟨annotatePos fieldPosition (mkIdent name)⟩
      addFieldInfo fieldPosition information.projFn name field value
      return #[← `(namedArgument| $field:ident = $printed:term)]
    return fields ++ (← collectRecordFields constructor arguments (index + 1) (output.instantiate1 value))

@[delab app]
def recordValue : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let some constructor ← isConstructorApp? expression | Delaborator.failure
  let env ← getEnv
  unless isStructure env constructor.induct &&
    expression.getAppNumArgs == constructor.numParams + constructor.numFields &&
    !hasPPUsingAnonymousConstructorAttribute env constructor.induct &&
    (appUnexpanderAttribute.getValues env constructor.name).isEmpty &&
    (← getPPOption getPPStructureInstances) do Delaborator.failure
  let type ← withType delab
  let fields ← recordFields
  if fields.isEmpty then `($type:term()) else do
    let args ← fields.mapM fun field => `(callArgument| $field:namedArgument)
    `($type:term($args:callArgument,*))

@[delab app.Array.mk, delab app.List.toArray]
def arrayValue : Delab := prettyApp 2 fun _ => do
  let source ← withNaryArg 1 delab
  match source with
  | `([$entries:term,*]) => `(array($entries:term,*))
  | _ => let method := mkIdent `toArray; `(($source:term).$method:ident())

@[delab app.Vector.mk]
def vectorValue : Delab := prettyApp 4 fun _ => do
  let `(array($values:term,*)) ← withNaryArg 2 delab | Delaborator.failure
  `(vec<$values:term,*>)

@[delab app.And.intro]
def conjunctionValue : Delab := prettyApp 4 fun expression => do
  let name ← referenceSyntax ``FutureProof.both expression.getAppFn.constLevels!
  `($name:term($(← withNaryArg 2 delab):term, $(← withNaryArg 3 delab):term))

@[delab app.Iff.intro, delab app.FutureProof.equivalence]
def equivalenceValue : Delab := prettyApp 4 fun expression => do
  let name ← referenceSyntax ``FutureProof.equivalence []
  let forwardType ← inferType expression.getAppArgs[2]!
  let backwardType ← inferType expression.getAppArgs[3]!
  let forward ← withNaryArg 2 (valueWithType (markCallType forwardType 1))
  let backward ← withNaryArg 3 (valueWithType (markCallType backwardType 1))
  `($name:term($forward:term, $backward:term))

@[delab app.Or.inl, delab app.Or.inr]
def disjunctionValue : Delab := prettyApp 3 fun expression => do
  let target := if expression.getAppFn.isConstOf ``Or.inl then ``FutureProof.either_left else ``FutureProof.either_right
  let name ← referenceSyntax target expression.getAppFn.constLevels!
  `($name:term($(← withNaryArg 2 delab):term))

@[delab app.Eq.refl]
def equalityValue : Delab := prettyApp 2 fun expression => do
  let name ← referenceSyntax ``FutureProof.same expression.getAppFn.constLevels!
  if (← read).inPattern then return ← `($name:term())
  `($name:term($(← withNaryArg 1 delab):term))

@[delab app.Exists.intro]
def witnessValue : Delab := prettyApp 4 fun expression => do
  let name ← referenceSyntax ``FutureProof.witness expression.getAppFn.constLevels!
  `($name:term($(← withNaryArg 2 delab):term, $(← withNaryArg 3 delab):term))

@[delab app.True.intro]
def truthValue : Delab := whenPPOption futureproof.pretty.get (referenceSyntax ``FutureProof.truth [])

@[delab app.Except.ok, delab app.Except.error]
def resultValue : Delab := prettyApp 3 fun expression => do
  let value ← withNaryArg 2 delab
  if expression.getAppFn.isConstOf ``Except.ok then `(success($value:term)) else `(failure($value:term))

@[delab app.False.elim]
def impossibleValue : Delab := prettyApp 2 fun _ => do `(match ($(← withNaryArg 1 delab):term) {})

end Values

namespace Bodies

def withReadableOverApp (arity : Nat) (render : Delab) : Delab := do
  let expression ← getExpr
  let count := expression.getAppNumArgs
  unless count ≥ arity do Delaborator.failure
  let printed ← withOverApp arity render
  if count == arity || !printed.raw.isOfKind ``Lean.Parser.Term.app then return printed
  let function : Term := ⟨printed.raw[0]⟩
  let arguments := printed.raw[1].getArgs
  if arguments.any (·.isOfKind ``Lean.Parser.Term.namedArgument) then return printed
  let extra := count - arity
  let type ← inferType (expression.getBoundedAppFn extra)
  callApplications type function (expression.getBoundedAppArgs extra) (arguments.map fun a => (⟨a⟩ : Term))

@[delab letE]
def localBindings : Delab := whenPPOption futureproof.pretty.get do
  let .letE name type value body nondependent ← getExpr | Delaborator.failure
  let interfaceScope := match type with
    | .mdata information _ => information.getBool `FutureProof.interfaceScope
    | _ => false
  let chosen ← getUnusedName name body
  let printedValue ← descend value 1 (Values.valueWithType type)
  let (name, output) ← withLetDecl chosen type value (nondep := nondependent) fun binding => do
    let output ← if interfaceScope then
      withLocalInstances [← binding.fvarId!.getDecl] (descend (body.instantiate1 value) 2 delab)
    else descend (body.instantiate1 binding) 2 delab
    return (← mkAnnotatedIdent chosen binding, output)
  if interfaceScope then
    if let `(using($remaining:term,*) $result:term) := output then
      return ← `(using($printedValue:term, $remaining:term,*) $result:term)
    return ← `(using($printedValue:term) $output:term)
  let (steps, result) := proofParts output
  let printedType ← descend type 0 delab
  `(proof { let $name:ident : $printedType:term = $printedValue:term; $steps:proofStmt* $result:term })

@[delab app.ite]
def conditional : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 5 do
  let type := (← getExpr).getAppArgs[0]!
  let condition ← withNaryArg 1 delab
  let (yesSteps, yesResult) := proofParts (← withNaryArg 3 (Values.valueWithType type))
  let (noSteps, noResult) := proofParts (← withNaryArg 4 (Values.valueWithType type))
  `(if ($condition:term) { $yesSteps:proofStmt* return $yesResult:term; }
    else { $noSteps:proofStmt* return $noResult:term; })

def typedAlternative (type : Expr) (count : Nat) (value : Expr) : MetaM Expr := do
  forallBoundedTelescope type (some count) fun parameters output => do
    unless (← resolveCallSignature? output).isSome do return value
    mkLambdaFVars parameters (← retargetCallValue (mkAppN value parameters).headBeta output)

def typedAlternatives (expression : Expr) (counts : Array Nat) : MetaM Expr := do
  let arguments := expression.getAppArgs
  if arguments.size < counts.size then return expression
  let first := arguments.size - counts.size
  let mut type ← inferType expression.getAppFn
  let mut typed := #[]
  for index in [:arguments.size] do
    let .forallE _ domain output _ ← whnf type | return expression
    let argument := arguments[index]!
    let value ← if index < first then pure argument else typedAlternative domain counts[index - first]! argument
    typed := typed.push value
    type := output.instantiate1 argument
  return mkAppN expression.getAppFn typed

@[delab app.dite]
def conditionalEvidence : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 5 do
  let expression ← typedAlternatives (← getExpr) #[1, 1]
  let `(if $evidence:ident : $condition:term then $yes:term else $no:term) ←
    withTheReader SubExpr (fun context => {context with expr := expression}) delabDIte | Delaborator.failure
  let (yesSteps, yesResult) := proofParts yes
  let (noSteps, noResult) := proofParts no
  `(if ($evidence:ident : $condition:term) { $yesSteps:proofStmt* return $yesResult:term; }
    else { $noSteps:proofStmt* return $noResult:term; })

@[delab app.cond]
def booleanConditional : Delab := whenPPOption futureproof.pretty.get <| withReadableOverApp 4 do
  let type := (← getExpr).getAppArgs[0]!
  let condition ← withNaryArg 1 delab
  let (yesSteps, yesResult) := proofParts (← withNaryArg 2 (Values.valueWithType type))
  let (noSteps, noResult) := proofParts (← withNaryArg 3 (Values.valueWithType type))
  let trueCase ← referenceSyntax ``Bool.true []
  let falseCase ← referenceSyntax ``Bool.false []
  `(match ($condition:term) {
    case $trueCase:term { $yesSteps:proofStmt* return $yesResult:term; }
    case $falseCase:term { $noSteps:proofStmt* return $noResult:term; }
  })

def caseBranches (patterns : Array (Syntax.TSepArray `term ",")) (bodies : Array Term) :
    DelabM (Array (TSyntax `proofCase)) := do
  unless patterns.size == bodies.size do Delaborator.failure
  patterns.mapIdxM fun index inputs => do
    let (steps, result) := proofParts bodies[index]!
    `(proofCase| case $inputs:term,* { $steps:proofStmt* return $result:term; })

@[delab app]
def matchValue : Delab := whenPPOption futureproof.pretty.get do
  let .const name _ := (← getExpr).getAppFn | Delaborator.failure
  let some information ← getMatcherInfo? name | Delaborator.failure
  withReadableOverApp information.arity do
    let expression ← typedAlternatives (← getExpr) information.altNumParams
    let printed ← withTheReader SubExpr (fun context => {context with expr := expression}) delabAppMatch
    match printed with
    | `(match $inputs:matchDiscr,* with $[| $patterns:term,* => $bodies:term]*) =>
      `(match ($inputs:matchDiscr,*) { $(← caseBranches patterns bodies):proofCase* })
    | `(match (motive := $motive:term) $inputs:matchDiscr,* with $[| $patterns:term,* => $bodies:term]*) =>
      `((match ($inputs:matchDiscr,*) { $(← caseBranches patterns bodies):proofCase* } : $(← withType delab):term))
    | `(nomatch $inputs:term,*) =>
      `(match ($(← inputs.getElems.mapM fun v => `(matchDiscr| $v:term)):matchDiscr,*) {})
    | _ => Delaborator.failure

end Bodies
end FutureProof.Printing

end
