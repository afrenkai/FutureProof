import Frontend.Printing

open Lean Elab Term Meta FutureProof
set_option linter.unusedVariables false

namespace ValuePrintingTests

struct Point { x : nat; y : nat; }
struct Located extends(Point) { label : str; }
struct Empty {}
struct Sized { count : nat; values : vec<nat, count>; }
struct CallbackBox(element : Type) { combine : fn(element, element) returns(element); }
struct Fact returns(prop) { holds : True; }

fn withPoint(point : Point = Point(x = 1, y = 2)) returns(nat) { return point.x; }
fn withVector(values : vec<nat, 2> = vec<1, 2>) returns(nat) { return values[0]; }
fn withZero(callback : fn() returns(nat) = lambda: 3) returns(nat) { return callback(); }
fn withGrouped(callback : fn(nat, nat) returns(nat) = lambda left, right: left + right) returns(nat) {
  return callback(2, 3);
}
fn withCurried(callback : fn(nat) returns(fn(nat) returns(nat)) = lambda left: lambda right: left + right) returns(nat) {
  return callback(2)(3);
}
fn withDefault(callback : fn(value : nat = 7) returns(nat) = lambda value: value + 1) returns(nat) {
  return callback();
}
fn callbackRecord() returns(CallbackBox(nat)) {
  return CallbackBox(nat)(combine = lambda left, right: left + right);
}

example : withZero() equals 3 := rfl
example : withGrouped() equals 5 := rfl
example : withCurried() equals 5 := rfl
example : withDefault() equals 8 := rfl
example : callbackRecord().combine(2, 3) equals 5 := rfl

def checkPrintedValue (value : Expr) : TermElabM String := do
  let value ← ensureComplete (← getRef) value
  let type ← inferType value
  let printed ← withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
    PrettyPrinter.ppExpr value
  let .ok parsed := Parser.runParserCategory (← getEnv) `term printed.pretty
    | throwError "A displayed DSL value could not be parsed: {printed}"
  let restored ← elabTermEnsuringType parsed (some type) (implicitLambda := false)
  let restored ← ensureComplete parsed restored
  unless ← isDefEq value restored do
    throwError "A displayed DSL value changed its meaning: {printed}"
  checkFunctionGroups type (← inferType restored)
  return printed.pretty

def checkValue (source : Syntax) : TermElabM String := do
  checkPrintedValue (← elabTerm source none)

run_cmd Command.liftTermElabM do
  for (source, expected) in #[
    ((← `(lambda (value : nat): value + 1)), "lambda (value : nat): value + 1"),
    ((← `(lambda: 3)), "lambda: 3"),
    ((← `(lambda (token : Unit): 3)), "lambda (token : Unit): 3"),
    ((← `(lambda (statement : Prop): statement)), "lambda (statement : prop): statement"),
    ((← `(lambda (left : nat, right : nat): left + right)), "lambda (left : nat, right : nat): left + right"),
    ((← `(lambda (left : nat): lambda (right : nat): left + right)), "lambda (left : nat): lambda (right : nat): left + right"),
    ((← `(Point(x = 1, y = 2))), "Point(x = 1, y = 2)"),
    ((← `(Located(x = 1, y = 2, label = "here"))), "Located(x = 1, y = 2, label = \"here\")"),
    ((← `(Empty())), "Empty()"),
    ((← `(Sized(count = 2, values = vec<1, 2>))), "Sized(count = 2, values = vec<1, 2>)"),
    ((← `(True.intro)), "truth"),
    ((← `(And.intro True.intro True.intro)), "both(truth, truth)"),
    ((← `((Or.inl True.intro : True or False))), "either_left(truth)"),
    ((← `((Or.inr True.intro : False or True))), "either_right(truth)"),
    ((← `(Eq.refl (3 : nat))), "same(3)"),
    ((← `(Exists.intro (3 : nat) (Eq.refl 3))), "witness(3, same(3))"),
    ((← `(Fact(holds = True.intro))), "Fact(holds = truth)"),
    ((← `((Except.ok 3 : result[nat, str]))), "success(3)"),
    ((← `((Except.error "failed" : result[nat, str]))), "failure(\"failed\")"),
    ((← `((some(3) : optional[nat]))), "some(3)")
  ] do
    let printed ← checkValue source
    unless printed == expected do throwError "Expected {expected}, received {printed}"
  for source in #[
    (← `(lambda (implicit element : Type, requires addition : Add(element), value : element): value + value)),
    (← `(lambda (outer : nat): lambda (inner : nat): outer + inner)),
    (← `(lambda (prop : nat): lambda (statement : Prop): statement)),
    (← `(lambda (truth : nat): True.intro)),
    (← `(lambda (both : nat): And.intro True.intro True.intro)),
    (← `((vec<Type, Type> : vec<Type 1, 2>))),
    (← `((vec<True, False> : vec<prop, 2>))),
    (← `(lambda (evidence : False): (False.elim evidence : nat)))
  ] do
    discard <| checkValue source
  for name in #[``withPoint, ``withVector, ``withZero, ``withGrouped, ``withCurried, ``withDefault] do
    discard <| PrintingTests.checkPrintedType (← getConstInfo name).type
  let zeroDiagnostic ← diagnosticExpression (← getConstInfo ``withZero).type
  let recordDiagnostic ← diagnosticExpression (← getConstInfo ``withPoint).type
  let groupedDiagnostic ← diagnosticExpression (← getConstInfo ``withGrouped).type
  unless diagnosticContains zeroDiagnostic "lambda: 3" && diagnosticContains recordDiagnostic "Point(x = 1, y = 2)" &&
      diagnosticContains groupedDiagnostic "lambda (left : nat, right : nat):" do
    throwError "Default values in diagnostics exposed their backend representation: {zeroDiagnostic}; {recordDiagnostic}; {groupedDiagnostic}"
  let record ← checkPrintedValue ((mkApp (← getConstInfo ``callbackRecord).value! (mkConst ``Unit.unit)).headBeta)
  unless diagnosticContains record "lambda (left : nat, right : nat):" do
    throwError "A stored callback lost its declared argument group: {record}"
  let captured ← elabTerm (← `(lambda (outer : nat): lambda (inner : nat): outer + inner)) none
  let shadowed ← Core.transform (← instantiateMVars captured) (pre := fun expression => do
    match expression with
    | .lam name domain body information =>
      if name.eraseMacroScopes == `inner then return .done (.lam `outer domain body information)
      else return .continue
    | other => return .continue)
  discard <| checkPrintedValue shadowed
  let native ← elabTerm (← `(fun (left : nat) => Nat.add left)) none
  let native ← instantiateMVars native
  let nativeText ← withOptions (fun options => options.setBool `futureproof.pretty false) (PrettyPrinter.ppExpr native)
  if diagnosticContains nativeText.pretty "lambda" then
    throwError "The DSL value printer changed ordinary Lean display: {nativeText}"
  let groupedType ← elabType (← `(fn(nat, nat) returns(nat)))
  let applied ← mkAppM ``id #[native]
  let grouped := mkApp2 applied.getAppFn groupedType native
  discard <| checkPrintedValue grouped

end ValuePrintingTests
