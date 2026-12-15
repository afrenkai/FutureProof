module

public import FutureProof.Backend.Functions
public import FutureProof.Backend.DataTypes
public import FutureProof.Backend.Effects

@[expose] public meta section

open Lean Meta PrettyPrinter Delaborator SubExpr

namespace FutureProof.Printing

@[term_elab FutureProof.displayType]
def elaborateDisplayType : Elab.Term.TermElab := fun source expected => do
  let type ← Elab.Term.elabType source[1]
  Elab.Term.ensureHasType expected (mkMData (KVMap.empty.setBool `FutureProof.displayType true) type)

set_option linter.unusedVariables false

partial def callGroup (remaining : Nat) (empty : Bool) :
    DelabM (Array (TSyntax `proofParam) × Array Term × Term) := do
  match ← getExpr with
  | .mdata information body => withMDataExpr (callGroup remaining empty)
  | expression =>
    match remaining with
    | 0 =>
      let output ← if empty then do
        let .forallE name domain body information := expression | Delaborator.failure
        unless domain.isConstOf ``Unit do Delaborator.failure
        withBindingBodyUnusedName fun invocation => delab
      else delab
      return (#[], #[], output)
    | count + 1 =>
      let .forallE name domain body information := expression | Delaborator.failure
      let optional := domain.isAppOfArity ``optParam 2
      let input ← withBindingDomain do
        if optional then withNaryArg 0 delab else delab
      let defaultValue ← if optional then
        some <$> withBindingDomain (withNaryArg 1 delab)
      else pure none
      withBindingBodyUnusedName fun name => do
        let name : Ident := ⟨name⟩
        let parameter ← match information with
          | .implicit | .strictImplicit => `(proofParam| implicit $name:ident : $input:term)
          | .instImplicit => `(proofParam| requires $name:ident : $input:term)
          | .default =>
            if let some defaultValue := defaultValue then
              `(proofParam| $name:ident : $input:term = $defaultValue:term)
            else `(proofParam| $name:ident : $input:term)
        let (named, positional, output) ← callGroup count empty
        return (#[parameter] ++ named, #[input] ++ positional, output)

@[delab mdata]
def callType : Delab := do
  if ← getPPOption getPPMData then Delaborator.failure
  let .mdata information body ← getExpr | Delaborator.failure
  if information.getBool `FutureProof.displayType then
    return ← withOptions (fun options => options.setBool `futureproof.pretty true) (withMDataExpr delab)
  let some (.ofNat arity) := information.find `FutureProof.callArity | Delaborator.failure
  withOptions (fun options => options.setBool `futureproof.pretty true) do
    let (named, positional, output) ← withMDataExpr <| callGroup arity (information.getBool `FutureProof.callEmpty)
    if information.getBool `FutureProof.callParameterNames && !named.isEmpty then
      `(fn($named:proofParam,*) returns($output:term))
    else `(fn($positional:term,*) returns($output:term))

@[delab app.IO, delab app.FutureProof.io]
def ioType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 1 do Delaborator.failure
  let element ← withNaryArg 0 delab
  let family := mkIdent `io
  `($family:ident[$element:term])

@[delab app.EIO, delab app.EST]
def expandedIoType : Delab := whenPPOption futureproof.pretty.get do
  let value ← getExpr
  let arguments := value.getAppArgs
  let index ← if value.getAppFn.isConstOf ``EIO && arguments.size == 2 && arguments[0]!.isConstOf ``IO.Error then
    pure 1
  else if value.getAppFn.isConstOf ``EST && arguments.size == 3 && arguments[0]!.isConstOf ``IO.Error && arguments[1]!.isConstOf ``IO.RealWorld then
    pure 2
  else Delaborator.failure
  let element ← withNaryArg index delab
  let family := mkIdent `io
  `($family:ident[$element:term])

def referenceSyntax (name : Name) (levels : List Level) : Delab :=
  withTheReader SubExpr (fun context => { context with expr := mkConst name levels }) delabConst

@[delab app.FutureProof.state, delab app.StateM]
def stateType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let store ← withNaryArg 0 delab
  let value ← withNaryArg 1 delab
  let family ← referenceSyntax ``FutureProof.state (← getExpr).getAppFn.constLevels!
  `($family:term[$store:term, $value:term])

@[delab app.FutureProof.reader, delab app.ReaderM]
def readerType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let environment ← withNaryArg 0 delab
  let value ← withNaryArg 1 delab
  let family ← referenceSyntax ``FutureProof.reader (← getExpr).getAppFn.constLevels!
  `($family:term[$environment:term, $value:term])

@[delab app.StateT, delab app.ReaderT]
def pureTransformerType : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let arguments := expression.getAppArgs
  unless arguments.size == 3 && arguments[1]!.isConstOf ``Id do Delaborator.failure
  let environment ← withNaryArg 0 delab
  let value ← withNaryArg 2 delab
  let name := if expression.getAppFn.isConstOf ``StateT then ``FutureProof.state else ``FutureProof.reader
  let family ← referenceSyntax name (expression.getAppFn.constLevels!.take 1)
  `($family:term[$environment:term, $value:term])

@[delab app.List, delab app.FutureProof.list]
def listType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 1 do Delaborator.failure
  let element ← withNaryArg 0 delab
  let family := mkIdent `list
  `($family:ident[$element:term])

@[delab app.Option, delab app.FutureProof.optional]
def optionalType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 1 do Delaborator.failure
  let element ← withNaryArg 0 delab
  let family := mkIdent `optional
  `($family:ident[$element:term])

@[delab app.Array, delab app.FutureProof.array]
def arrayType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 1 do Delaborator.failure
  let element ← withNaryArg 0 delab
  let family := mkIdent `array
  `($family:ident[$element:term])

@[delab app.Vector]
def vectorType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let element ← withNaryArg 0 delab
  let length ← withNaryArg 1 delab
  `(vec<$element:term, $length:term>)

@[delab app.Prod]
def tupleType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let first ← withNaryArg 0 delab
  let second ← withNaryArg 1 delab
  `(tuple($first:term, $second:term))

@[delab app.Except]
def resultType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let error ← withNaryArg 0 delab
  let value ← withNaryArg 1 delab
  let family := mkIdent `result
  `($family:ident[$value:term, $error:term])

@[delab sort]
def propositionSort : Delab := whenPPOption futureproof.pretty.get do
  let .sort level ← getExpr | Delaborator.failure
  unless level.isZero do Delaborator.failure
  withTheReader SubExpr (fun context => {context with expr := mkConst ``prop}) delabConst

@[delab forallE]
def quantifiedType : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let .forallE name domain body information := expression | Delaborator.failure
  if ← isProp expression then
    let input ← withBindingDomain delab
    let implication ← if !body.hasLooseBVar 0 && information.isExplicit then isProp domain else pure false
    withBindingBodyUnusedName fun name => do
      let name : Ident := ⟨name⟩
      let output ← delab
      if implication then return ← `($input:term implies $output:term)
      let quantified ← match information with
        | .default => `(forall ($name:ident : $input:term), $output:term)
        | .implicit | .strictImplicit => `(forall (implicit $name:ident : $input:term), $output:term)
        | .instImplicit => `(forall (requires $name:ident : $input:term), $output:term)
      return quantified
  else
    let empty := domain.isConstOf ``Unit && !body.hasLooseBVar 0
    let (named, positional, output) ← callGroup (if empty then 0 else 1) empty
    if !empty && (body.hasLooseBVar 0 || information != .default || domain.isAppOfArity ``optParam 2) then
      `(fn($named:proofParam,*) returns($output:term))
    else `(fn($positional:term,*) returns($output:term))

@[delab app.Exists]
def existentialType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).getAppNumArgs == 2 do Delaborator.failure
  let input ← withNaryArg 0 delab
  withNaryArg 1 do
    let predicate := FutureProof.exposeCallValue (← getExpr)
    let predicate ← if predicate.isLambda then pure predicate else etaExpand predicate
    withTheReader SubExpr (fun context => {context with expr := predicate}) do
      withBindingBodyUnusedName fun name => do
        let name : Ident := ⟨name⟩
        let output ← delab
        `(exists ($name:ident : $input:term), $output:term)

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
        let argument ← withNaryArg runtimePosition delab
        let parameter := mkIdent name
        pure (named.push (← `(namedArgument| $parameter:ident = $argument:term)))
      else pure named
      callArguments output count empty runtime printed (runtimePosition + 1) printedPosition visible receiver named

partial def callApplications (type : Expr) (function : Term) (runtime : Array Expr) (printed : Array Term)
    (runtimePosition printedPosition : Nat := 0) (receiver : Option Nat := none) : Delab := do
  if runtimePosition == runtime.size then
    unless printedPosition == printed.size do Delaborator.failure
    return function
  let signature ← if let some signature ← resolveCallSignature? type then pure signature else do
    let supplied := runtime.size - runtimePosition
    let arity := min supplied ((← nativeCallBoundary? type).getD supplied)
    pure ({arity, type} : CallSignature)
  let count := signature.arity + if signature.zeroArguments then 1 else 0
  if count == 0 then Delaborator.failure
  let (output, runtimePosition, printedPosition, arguments, named) ← callArguments signature.type count signature.zeroArguments runtime printed runtimePosition printedPosition #[] receiver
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
  if arguments.any (fun argument => argument.isOfKind ``Lean.Parser.Term.namedArgument) then
    return printed
  if function.raw.isOfKind ``Lean.Parser.Term.explicit then return printed
  let arguments := arguments.map fun argument => (⟨argument⟩ : Term)
  let value ← getExpr
  let runtime := value.getAppArgs
  let identity := value.getAppFn.isConstOf ``id && runtime.size >= 2
  let type ← if identity then pure runtime[0]! else inferType value.getAppFn
  let runtime := if identity then runtime.extract 2 runtime.size else runtime
  let receiver ← if function.raw.isOfKind ``Lean.Parser.Term.proj then
    pure ((← appFieldNotationCandidate?).map Prod.fst)
  else pure none
  callApplications type function runtime arguments (receiver := receiver)

end FutureProof.Printing
