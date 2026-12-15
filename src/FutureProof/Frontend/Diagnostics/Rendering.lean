module

public import FutureProof.Frontend.Diagnostics.Model
public import FutureProof.Runtime
public meta import FutureProof.Frontend.Diagnostics.Model
public meta import FutureProof.Runtime

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

def diagnosticName (name : Name) : String :=
  match name with
  | `Nat => "nat"
  | `FutureProof.Reducer => "Reducer"
  | `IO | `FutureProof.io => "io"
  | `StateM | `FutureProof.state => "state"
  | `ReaderM | `FutureProof.reader => "reader"
  | `Int => "int"
  | `Real | `FutureProof.real => "real"
  | `FutureProof.derivative => "derivative"
  | `Real.log | `FutureProof.log => "log"
  | `FutureProof.differentiableAt => "differentiableAt"
  | `FutureProof.differentiable => "differentiable"
  | `FutureProof.continuous => "continuous"
  | `Bool => "bool"
  | `FutureProof.bool => "bool"
  | `Option.some => "some"
  | `String => "str"
  | `FutureProof.str => "str"
  | `Except.ok => "success"
  | `Except.error => "failure"
  | `Option.none => "none"
  | `Bool.true => "true"
  | `Bool.false => "false"
  | other => other.eraseMacroScopes.toString

def diagnosticDefault? (value : Expr) : MetaM (Option String) := do
  unless (← getEnv).contains `FutureProof.Printing.Values.valueWithType do return none
  withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
    return some (← PrettyPrinter.ppExpr value).pretty

set_option linter.unusedVariables false in
partial def diagnosticExpression (value : Expr) : MetaM String := do
  let value := Collections.sourceExpression (← instantiateMVars value)
  match value with
  | .const name levels => return diagnosticName name
  | .fvar identifier => return (← identifier.getDecl).userName.eraseMacroScopes.toString
  | .sort level => return if level.isZero then "prop" else "Type"
  | .lit (.natVal value) => return toString value
  | .lit (.strVal value) => return (repr value).pretty
  | .mvar identifier => return "unresolved"
  | .bvar index => return "bound value"
  | .mdata metadata body =>
      if metadata.getBool `FutureProof.emptyLambda then
        let .lam name domain value information := body
          | return ← diagnosticExpression body
        return ← withLocalDecl name information domain (kind := .implDetail) fun token => do
          return s!"lambda: {← diagnosticExpression (value.instantiate1 token)}"
      if let some (.ofNat arity) := metadata.find `FutureProof.callArity then
        let named := metadata.getBool `FutureProof.callParameterNames
        let rec collect (type : Expr) (remaining : Nat) : MetaM (Array String × String) := do
          match remaining with
          | 0 =>
              let output : Expr ← if metadata.getBool `FutureProof.callEmpty then do
                match ← whnf type with
                | .forallE name domain body information => pure (body.instantiate1 (mkConst ``Unit.unit))
                | other => pure type
              else pure type
              return (#[], ← diagnosticExpression output)
          | count + 1 =>
              let type ← whnf type
              let .forallE name domain body information := type
                | return (#[], ← diagnosticExpression type)
              let optional := domain.isAppOfArity ``optParam 2
              let domainText ← diagnosticExpression (if optional then domain.getAppArgs[0]! else domain)
              let dependent := body.hasLooseBVar 0
              let name := if name.isAnonymous then `input else name.eraseMacroScopes
              withLocalDecl name information domain fun input => do
                let (parameters, output) ← collect (body.instantiate1 input) count
                let parameter ← if optional then do
                  let defaultValue ← if let some printed ← diagnosticDefault? domain.getAppArgs[1]! then pure printed
                    else diagnosticExpression domain.getAppArgs[1]!
                  pure s!"{name} : {domainText} = {defaultValue}"
                else pure (if named || dependent || information != .default then s!"{name} : {domainText}" else domainText)
                let parameter := match information with
                  | .implicit | .strictImplicit => s!"implicit {parameter}"
                  | .instImplicit => s!"requires {parameter}"
                  | .default => parameter
                return (#[parameter] ++ parameters, output)
        let (parameters, output) ← collect body arity
        return s!"fn({String.intercalate ", " parameters.toList}) returns({output})"
      diagnosticExpression body
  | .letE name type value body nondependent => diagnosticExpression (body.instantiate1 value)
  | .forallE name domain body binderInfo =>
      if domain.isConstOf ``Unit then
        return s!"fn() returns({← diagnosticExpression (body.instantiate1 (mkConst ``Unit.unit))})"
      let optional := domain.isAppOfArity ``optParam 2
      let domainText ← diagnosticExpression (if optional then domain.getAppArgs[0]! else domain)
      let proposition ← isProp value
      let dependent := body.hasLooseBVar 0
      let implication ← if proposition && !dependent && binderInfo.isExplicit && !optional then isProp domain else pure false
      let name := if name.isAnonymous then `input else name.eraseMacroScopes
      withLocalDeclD name domain fun input => do
        let body ← diagnosticExpression (body.instantiate1 input)
        if implication then return s!"({domainText} implies {body})"
        let parameter ← if optional then do
          let value ← if let some printed ← diagnosticDefault? domain.getAppArgs[1]! then pure printed
            else diagnosticExpression domain.getAppArgs[1]!
          pure s!"{name} : {domainText} = {value}"
        else pure (if dependent || proposition || binderInfo != .default then s!"{name} : {domainText}" else domainText)
        let parameter := match binderInfo with
          | .implicit | .strictImplicit => s!"implicit {parameter}"
          | .instImplicit => s!"requires {parameter}"
          | .default => parameter
        if proposition then return s!"forall ({parameter}), {body}"
        return s!"fn({parameter}) returns({body})"
  | .lam name domain body binderInfo =>
      let name := if name.isAnonymous then `value else name.eraseMacroScopes
      withLocalDeclD name domain fun input => do
        return s!"lambda {name}: {← diagnosticExpression (body.instantiate1 input)}"
  | .proj structureName index body =>
      let field := (getStructureInfo? (← getEnv) structureName).bind fun info => info.fieldNames[index]?
      return s!"({← diagnosticExpression body}).{field.map diagnosticName |>.getD s!"field{index}"}"
  | .app function argument =>
      let head := value.getAppFn
      let arguments := value.getAppArgs
      if head.isConst then
        let name := head.constName!
        if #[`List.nil, `List.cons, `List.toArray, `Array.mk, `Vector.mk, `Prod.mk].contains name then
          if let some printed ← diagnosticDefault? value then return printed
        if name == ``sorryAx then return "unresolved"
        if name == ``id && arguments.size >= 2 then
          return ← diagnosticExpression ((mkAppN arguments[1]! (arguments.extract 2 arguments.size)).headBeta)
        let operator? := match name with
          | `HAdd.hAdd | `Nat.add | `Int.add => some "+"
          | `HSub.hSub | `Nat.sub | `Int.sub => some "-"
          | `HMul.hMul | `Nat.mul | `Int.mul => some "*"
          | `HDiv.hDiv => some "/"
          | `HPow.hPow => some "^"
          | `HAppend.hAppend => some "++"
          | `LT.lt | `Nat.lt | `Int.lt => some "<"
          | `LE.le | `Nat.le | `Int.le => some "<="
          | `GT.gt => some ">"
          | `GE.ge => some ">="
          | other => none
        if let some operator := operator? then
          if arguments.size >= 2 then
            return s!"({← diagnosticExpression arguments[arguments.size - 2]!} {operator} {← diagnosticExpression arguments[arguments.size - 1]!})"
        if name == `Continuous && arguments.size == 5 then
          let input ← whnf arguments[0]!
          let output ← whnf arguments[1]!
          if input.isConstOf `Real && output.isConstOf `Real &&
              (← getEnv).contains `FutureProof.continuous then
            let equivalent ← withoutModifyingState <|
              isDefEq value (mkApp (mkConst `FutureProof.continuous) arguments[4]!)
            if equivalent then return s!"continuous({← diagnosticExpression arguments[4]!})"
        if name == `Eq && arguments.size == 3 then
          return s!"({← diagnosticExpression arguments[1]!} equals {← diagnosticExpression arguments[2]!})"
        if (name == `And || name == `Or || name == `Iff) && arguments.size == 2 then
          let operator := if name == `And then "and" else if name == `Or then "or" else "iff"
          return s!"({← diagnosticExpression arguments[0]!} {operator} {← diagnosticExpression arguments[1]!})"
        if name == `Exists && arguments.size == 2 then
          let name := (← getLCtx).getUnusedName `value
          return ← withLocalDeclD name arguments[0]! fun input => do
            let predicate := mkApp arguments[1]! input
            let predicate := predicate.headBeta
            return s!"exists ({name} : {← diagnosticExpression arguments[0]!}), {← diagnosticExpression predicate}"
        if name == `Not && arguments.size == 1 then
          return s!"not ({← diagnosticExpression arguments[0]!})"
        if (name == `IO || name == `FutureProof.io) && arguments.size == 1 then
          return s!"io[{← diagnosticExpression arguments[0]!}]"
        if name == `EIO && arguments.size >= 1 && arguments[0]!.isConstOf ``IO.Error then
          if arguments.size == 1 then return "io"
          if arguments.size == 2 then return s!"io[{← diagnosticExpression arguments[1]!}]"
        if name == `EST && arguments.size >= 2 && arguments[0]!.isConstOf ``IO.Error && arguments[1]!.isConstOf ``IO.RealWorld then
          if arguments.size == 2 then return "io"
          if arguments.size == 3 then return s!"io[{← diagnosticExpression arguments[2]!}]"
        let pureState := (#[`StateM, `FutureProof.state].contains name && arguments.size == 2) ||
          (name == `StateT && arguments.size == 3 && arguments[1]!.isConstOf ``Id)
        let pureReader := (#[`ReaderM, `FutureProof.reader].contains name && arguments.size == 2) ||
          (name == `ReaderT && arguments.size == 3 && arguments[1]!.isConstOf ``Id)
        if pureState || pureReader then
          let family := if pureState then "state" else "reader"
          let resultIndex := if arguments.size == 2 then 1 else 2
          return s!"{family}[{← diagnosticExpression arguments[0]!}, {← diagnosticExpression arguments[resultIndex]!}]"
        if name == `Except && arguments.size == 2 then
          return s!"result[{← diagnosticExpression arguments[1]!}, {← diagnosticExpression arguments[0]!}]"
        if (name == `List || name == `Option || name == `Array) && arguments.size == 1 then
          let container := if name == `List then "list" else if name == `Option then "optional" else "array"
          return s!"{container}[{← diagnosticExpression arguments[0]!}]"
        if name == `Vector && arguments.size == 2 then
          return s!"vec<{← diagnosticExpression arguments[0]!}, {← diagnosticExpression arguments[1]!}>"
        if name == `Prod && arguments.size == 2 then
          return s!"tuple({← diagnosticExpression arguments[0]!}, {← diagnosticExpression arguments[1]!})"
        if name == ``optParam && arguments.size == 2 then
          return ← diagnosticExpression arguments[0]!
        if name == `OfNat.ofNat && arguments.size >= 2 then
          return ← diagnosticExpression arguments[1]!
      let mut type ← inferType head
      let mut visible : Array String := #[]
      let mut named : Array String := #[]
      for argument in arguments do
        type ← whnf type
        match type with
        | .forallE name domain body binderInfo =>
            let hiddenData := !binderInfo.isExplicit && binderInfo != .instImplicit && !body.hasLooseBVar 0 &&
              !(← whnf domain).isSort && !(← isProp domain)
            if binderInfo.isExplicit || hiddenData then
              let printed ← if (← whnf domain).isForall then do
                let annotated := mkApp2 (mkConst ``id [← getLevel domain]) domain argument
                if let some printed ← diagnosticDefault? annotated then pure printed
                else diagnosticExpression argument
              else diagnosticExpression argument
              if binderInfo.isExplicit then visible := visible.push printed
              else named := named.push s!"{name.eraseMacroScopes} = {printed}"
            type := body.instantiate1 argument
        | other => visible := visible.push (← diagnosticExpression argument)
      let function ← diagnosticExpression head
      visible := visible ++ named
      if visible.isEmpty then return function
      return s!"{function}({String.intercalate ", " visible.toList})"

def Diagnostic.render (diagnostic : Diagnostic) : String := Id.run do
  let mut lines := #[s!"[{diagnostic.code}] {diagnostic.operation}: {diagnostic.message}"]
  if let some expected := diagnostic.expectedType then lines := lines.push s!"Expected: {expected}"
  if let some actual := diagnostic.actualType then lines := lines.push s!"Received: {actual}"
  if let some requirement := diagnostic.requiredInterface then lines := lines.push s!"Required implementation: {requirement}"
  unless diagnostic.context.isEmpty do
    let bindings := diagnostic.context.map fun binding => s!"{binding.name}: {binding.type}"
    lines := lines.push s!"Available: {String.intercalate ", " bindings.toList}"
  lines := lines.push s!"Hint: {diagnostic.hint}"
  if let some backend := diagnostic.backend then lines := lines.push s!"Backend detail: {backend}"
  return String.intercalate "\n" lines.toList

end FutureProof
