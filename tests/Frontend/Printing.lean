import Backend.ZeroArguments
open Lean Elab Term Meta FutureProof
set_option linter.unusedVariables false
namespace PrintingTests


fn localValues(offset : nat) returns(nat) {
  const values = [offset];
  return len(values);
}

fn dataType() returns(Type) { return list[nat]; }
fn consumeData(values : dataType()) returns(nat) { return values.length; }
fn typeFactory() returns(fn(nat, nat) returns(Type)) {
  return lambda (left : nat, right : nat): vec<nat, left + right>;
}
fn consumeFactory(values : typeFactory()(2, 3)) returns(nat) { return 0; }
fn nestedFactory() returns(fn() returns(Type)) { return lambda: list[nat]; }
fn consumeNested(values : nestedFactory()()) returns(nat) { return 0; }
fn curriedType(left : nat) returns(fn(nat) returns(Type)) {
  return lambda (right : nat): vec<nat, left + right>;
}
fn consumeCurried(values : curriedType(2)(3)) returns(nat) { return 0; }

proof_theorem eachNumberHasWitness() returns(forall (value : nat), exists (copy : nat), copy equals value) {
  return lambda (value : nat): witness(value, same(value));
}
#check_proof_axioms eachNumberHasWitness

def checkPrintedType (type : Expr) : TermElabM String := do
  let printed ← PrettyPrinter.ppExpr type
  let .ok parsed := Parser.runParserCategory (← getEnv) `term printed.pretty
    | throwError "A displayed DSL type could not be parsed: {printed}"
  let restored ← elabType parsed
  unless ← isDefEq type restored do
    throwError "A displayed DSL type changed its meaning: {printed}"
  checkFunctionGroups type restored
  return printed.pretty

run_cmd Command.liftTermElabM do
  let quantifiedProof ← checkPrintedType (← getConstInfo ``eachNumberHasWitness).type
  unless diagnosticContains quantifiedProof "forall" && diagnosticContains quantifiedProof "exists" do
    throwError "A theorem type lost its English quantifiers: {quantifiedProof}"
  let empty ← checkPrintedType (← getConstInfo ``ZeroArgumentTests.number).type
  unless empty == "fn() returns(nat)" do
    throwError "An empty function exposed its hidden invocation argument: {empty}"
  let effect ← checkPrintedType (← getConstInfo ``EffectTests.repairedEffect).type
  unless effect == "fn() returns(io[nat])" do
    throwError "A displayed function exposed its I/O representation: {effect}"
  let grouped ← checkPrintedType (← getConstInfo ``CallableTypeTests.Computed.grouped).type
  unless diagnosticContains grouped "callbackType(true)" do
    throwError "A type-level function lost its Python-style call: {grouped}"
  for name in #[``consumeData, ``consumeFactory, ``consumeNested, ``consumeCurried,
      ``CallContractTests.keepVector, ``CallContractTests.makeAdder,
      ``CallableTypeTests.optionalNamedCallbackType, ``CallableTypeTests.factoryAlias] do
    discard <| checkPrintedType (← getConstInfo name).type
  for source in #[
    (← `(fn(nat, nat) returns(optional[list[nat]]))),
    (← `(fn(value : nat = 7) returns(io[nat]))),
    (← `(fn(implicit element : Type, requires addition : Add(element), value : element) returns(element))),
    (← `(fn(count : nat) returns(vec<nat, count>))),
    (← `(fn(nat) returns(fn() returns(result[array[nat], str])))),
    (← `(fn(action : state[nat, str], initial : nat) returns(tuple(str, nat)))),
    (← `(fn(environment : str) returns(reader[str, optional[nat]]))),
    (← `(fn(tuple(nat, str)) returns(list[nat]))),
    (← `(fn(p : prop) returns(p implies p)))
  ] do
    discard <| checkPrintedType (← elabType source)

  withOptions (fun options => options.setBool `futureproof.pretty true) do
    let quantified ← checkPrintedType (← elabType (← `(forall (value : nat), value equals value)))
    unless diagnosticContains quantified "forall" do
      throwError "A quantified claim exposed its backend notation: {quantified}"

  withOptions (fun options => options.setBool `futureproof.pretty true) do
    for source in #[
      (← `(exists (value : nat), value equals value)),
      (← `(forall (predicate : fn(nat) returns(prop)), Exists predicate)),
      (← `(Exists(lambda (value : nat): value equals value))),
      (← `(forall (implicit element : Type), forall (value : element), value equals value)),
      (← `(forall (implicit element : Type), forall (requires addition : Add(element)), True))
    ] do
      discard <| checkPrintedType (← elabType source)
  let dependent ← elabType (← `(fn(value : nat) returns(fn(other : nat) returns(vec<nat, value>))))
  unless (dependent.find? fun expression => match expression with
    | .forallE name domain body information => name.eraseMacroScopes == `other
    | other => false).isSome do
    throwError "The shadowed-name fixture has no inner parameter"
  let shadowed ← Core.transform dependent (pre := fun expression => do
    match expression with
    | .forallE name domain body information =>
      if name.eraseMacroScopes == `other then return .done (.forallE `value domain body information)
      else return .continue
    | other => return .continue)
  discard <| checkPrintedType shadowed

example : forall (left right : nat), left equals left := fun left right => rfl
example : forall {element : Type} (value : element), value equals value := fun value => rfl

def hiddenOffset {offset : nat} (value : nat) : nat := value + offset
def hiddenCallback {callback : nat → nat} (value : nat) : nat := callback value

run_cmd Command.liftTermElabM do
  withOptions (fun options => options.setBool `futureproof.pretty true) do
    for (source, parameter) in #[
        (← `(hiddenOffset(2, offset = 7) equals 9), "offset = 7"),
        (← `(hiddenCallback(2, callback = Nat.succ) equals 3), "callback = Nat.succ")] do
      let original ← elabType source
      for displayed in #[← diagnosticExpression original, (← PrettyPrinter.ppExpr original).pretty] do
        unless diagnosticContains displayed parameter do
          throwError "A displayed call lost its hidden data argument: {displayed}"
        let .ok parsed := Parser.runParserCategory (← getEnv) `term displayed
          | throwError "A displayed hidden-argument call did not parse: {displayed}"
        let restored ← ensureComplete parsed (← elabType parsed)
        unless ← isDefEq original restored do
          throwError "A displayed hidden-argument call changed its meaning: {displayed}"

end PrintingTests
