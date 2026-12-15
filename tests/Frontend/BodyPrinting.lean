import Frontend.ValuePrinting

open Lean Elab Term Meta FutureProof ValuePrintingTests

set_option linter.unusedVariables false

namespace BodyPrintingTests

fn withBranch(callback : fn(nat) returns(nat) =
    lambda value: if (value equals 0) { return 1; } else { return value; }) returns(nat) {
  return callback(3);
}
fn withMatch(callback : fn(optional[nat]) returns(nat) =
    lambda value: match (value) { case none { return 0; } case some(number) { return number; } }) returns(nat) {
  return callback(some(3));
}

enum Kind { case number; case text; }
fn payloadType(kind : Kind) returns(Type) {
  return match (kind) { case Kind.number { return nat; } case Kind.text { return str; } };
}
fn payload(kind : Kind) returns(payloadType(kind)) {
  return match (kind) { case Kind.number { return 7; } case Kind.text { return "seven"; } };
}

fn matchObservation(value : optional[nat],
    inspect : fn(left : optional[nat], right : optional[nat], evidence : left equals right) returns(nat)) returns(nat) {
  return match (observed : value) {
    case none { return inspect(value, none, observed); }
    case some(number) { return inspect(value, some(number), observed); }
  };
}
#check_proof_axioms matchObservation

proof_fill
fn repairedMatch(value : optional[nat],
    inspect : fn(left : optional[nat], right : optional[nat], evidence : left equals right) returns(nat)) returns(nat) {
  return match (observed : value) {
    case none { return hole; }
    case some(number) { return number; }
  };
} with { at [0, 0, 0] from inspect(value, none, observed); }
#check_proof_axioms repairedMatch

fn chooseGrouped(value : nat) returns(fn(nat, nat) returns(nat)) {
  return if (observed : value equals 0) {
    return lambda left, right: left + right + value;
  } else {
    return lambda left, right: left + right;
  };
}
fn chooseMatch(value : optional[nat]) returns(fn(nat, nat) returns(nat)) {
  return match (value) {
    case none { return lambda left, right: left + right; }
    case some(number) { return lambda left, right: left + right + number; }
  };
}

example : withBranch() equals 3 := rfl
example : withMatch() equals 3 := rfl
example : payload(Kind.number) equals 7 := rfl
example : payload(Kind.text) equals "seven" := rfl
example : chooseGrouped(0)(2, 3) equals 5 := rfl
example : chooseMatch(some(4))(2, 3) equals 9 := rfl

proof_theorem typedSymmetry() returns((3 : nat) equals 3) {
  const reverse : fn(left : nat, right : nat, evidence : left equals right) returns(right equals left)
    from lambda (left : nat, right : nat, evidence : left equals right):
      match (evidence) { case same() { return same(left); } };
  return reverse(3, 3, same(3));
}
#check_proof_axioms typedSymmetry

partial def hasNativeControl (source : Syntax) : Bool :=
  (source.isAtom && #["fun", "=>", "|", ":=", "then", "bif", "nomatch"].contains source.getAtomVal) ||
    source.getArgs.any hasNativeControl

def checkBody (source : Syntax) : TermElabM String := do
  let value ← ensureComplete source (← elabTerm source none)
  let printed ← checkPrintedValue value
  let .ok parsed := Parser.runParserCategory (← getEnv) `term printed
    | throwError "A displayed DSL body could not be parsed: {printed}"
  if hasNativeControl parsed then throwError "A displayed DSL body exposed native control syntax: {printed}"
  return printed

def checkDeclarationBody (name : Name) : TermElabM String := do
  let declaration ← getConstInfo name
  let value := declaration.value!
  let applied ← mkAppM ``id #[value]
  let value := mkApp2 applied.getAppFn declaration.type value
  let printed ← checkPrintedValue value
  let .ok parsed := Parser.runParserCategory (← getEnv) `term printed
    | throwError "A displayed declaration body could not be parsed: {printed}"
  if hasNativeControl parsed then throwError "A displayed declaration exposed native control syntax: {printed}"
  return printed

run_cmd Command.liftTermElabM do
  for source in #[
    (← `(lambda (value : nat): if (value equals 0) { return 1; } else { return value; })),
    (← `(lambda (value : optional[nat]): match (value) {
      case none { return 0; } case some(number) { return number; }
    })),
    (← `(lambda (value : optional[nat]): match (value) {
      case none { return 0; } case some(val = number) { return number; }
    })),
    (← `(lambda (value : list[nat]): match (value) {
      case [] { return 0; } case [head, *tail] { return head; }
    })),
    (← `(lambda (left : optional[nat], right : optional[nat]): match (left, right) {
      case some(first), some(second) { return first + second; }
      case otherLeft, otherRight { return otherLeft.getD(0) + otherRight.getD(0); }
    })),
    (← `(lambda (value : nat): proof {
      const doubled = value + value; const total = doubled + 1; return (total, doubled);
    })),
    (← `(lambda (value : nat, use : fn(value equals 0) returns(nat)):
      if (observed : value equals 0) { return use(observed); } else { return value; })),
    (← `(lambda (flag : boolean): cond(flag, (3 : nat), 4))),
    (← `(lambda (value : nat, left : fn(nat, nat) returns(nat), right : fn(nat, nat) returns(nat)):
      (if (value equals 0) { return left; } else { return right; })(2, 3))),
    (← `(lambda (value : optional[nat], left : fn(nat, nat) returns(nat), right : fn(nat, nat) returns(nat)):
      (match (value) { case none { return left; } case some(number) { return right; } })(2, 3))),
    (← `(lambda (point : Point): match (point) { case Point.mk left right { return left + right; } })),
    (← `(lambda (point : Located): match (point) {
      case Located(x = left, y = right, label = title) { return left + right + title.length; }
    })),
    (← `(lambda (value : ValuePrintingTests.Empty): match (value) { case ValuePrintingTests.Empty() { return (3 : nat); } })),
    (← `(lambda (box : CallbackBox(nat)): match (box) {
      case CallbackBox(nat)(combine = combine) { return combine(2, 3); }
    })),
    (← `(lambda (batch : Sized): match (batch) {
      case Sized(count = size, values = entries) { return size + entries.toArray.size; }
    })),
    (← `(lambda (fact : Fact): match (fact) { case Fact(holds = evidence) { return evidence; } })),
    (← `(lambda (fact : True): match (fact) { case truth { return truth; } })),
    (← `(show fn(left : nat, right : nat, evidence : left equals right) returns(right equals left) from
      lambda (left : nat, right : nat, evidence : left equals right):
        match (evidence) { case rfl { return same(left); } }))
  ] do
    discard <| checkBody source
  for name in #[``payload, ``matchObservation, ``chooseGrouped, ``chooseMatch] do
    discard <| checkDeclarationBody name
  withOptions (fun options => options.setBool `pp.motives.all true) do
    let printed ← checkDeclarationBody ``payload
    unless diagnosticContains printed "match (" do
      throwError "An explicit dependent match exposed a generated implementation name: {printed}"
  for name in #[``withBranch, ``withMatch] do
    discard <| PrintingTests.checkPrintedType (← getConstInfo name).type

run_cmd do
  let draft ← DraftTests.inspectSource (← `(command|
    fn evidenceDraft(value : optional[nat]) returns(nat) {
      return match (observed : value) {
        case none { return hole; }
        case some(number) { return same(value); }
      };
    }))
  let some missing := draft.nodes.find? (fun node => node.status == .open)
    | throwError "The named-match draft lost its hole"
  unless missing.context.any (fun fact => fact.name == "observed") do
    throwError "The named-match draft lost its branch evidence"

run_cmd do
  DeclarationPlanningTests.rejectsText
    "fn invalidPattern(value : nat) returns(nat) { return match (value) { case withBranch(3) { return 0; } }; }"
    `invalidPattern "dsl.invalid_pattern"
  DeclarationPlanningTests.rejectsText
    "fn duplicatePattern(left : nat, right : nat) returns(nat) { return match (left, right) { case value, value { return value; } }; }"
    `duplicatePattern "dsl.duplicate_pattern_name"
  DeclarationPlanningTests.rejectsText
    "fn invalidRecordPattern(point : ValuePrintingTests.Point) returns(nat) { return match (point) { case ValuePrintingTests.Point(absent = value) { return value; } }; }"
    `invalidRecordPattern "dsl.record_fields"

end BodyPrintingTests
