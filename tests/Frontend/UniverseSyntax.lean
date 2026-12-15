module

public import FutureProof

@[expose] public section

open FutureProof

namespace UniverseSyntaxTests

universes(u, v);

fn identityValue(implicit element : sort_at(u), value : element) returns(element) {
  return value;
}

fn pairType(firstType : type_at(u), secondType : type_at(v)) returns(type_at(max(u, v))) {
  return tuple(firstType, secondType);
}

fn listType(element : type_at(u)) returns(type_at(u)) {
  return at_levels(list, u)(element);
}

fn sortCarrier(element : sort_at(u)) returns(sort_at(u + 1)) {
  return sort_at(u);
}

proof_theorem typeFormsAgree() returns(type_at(0) equals Type) {
  return same(Type);
}

proof_theorem proofUniverse() returns(at_levels(identityValue, 0)(truth) equals truth) {
  return same(truth);
}

proof_theorem dataUniverse() returns(at_levels(identityValue, 1)(element = nat, value = 3) equals 3) {
  return same(3);
}

proof_theorem explicitTypeArguments() returns(identityValue(element = nat, value = 4) equals 4) {
  return same(4);
}

proof_fill
fn repairedValue(implicit element : type_at(u), value : element) returns(element) {
  return hole;
} with { return from value; }

#check_proof_axioms identityValue
#check_proof_axioms pairType
#check_proof_axioms listType
#check_proof_axioms sortCarrier
#check_proof_axioms typeFormsAgree
#check_proof_axioms proofUniverse
#check_proof_axioms dataUniverse
#check_proof_axioms explicitTypeArguments
#check_proof_axioms repairedValue


fn specializedCallback() returns(fn(nat) returns(nat)) {
  return at_levels(identityValue, 1);
}

fn storedSpecialization(value : nat) returns(nat) {
  const callback = at_levels(identityValue, 1);
  return callback(element = nat, value = value);
}

fn dependentFunctionType(implicit domain : sort_at(u),
    codomain : fn(domain) returns(sort_at(v))) returns(sort_at(imax(u, v))) {
  return fn(value : domain) returns(codomain(value));
}

proof_theorem callbacksAgree() returns(
    specializedCallback()(7) equals 7 and storedSpecialization(9) equals 9) {
  return both(same(7), same(9));
}

#check_proof_axioms specializedCallback
#check_proof_axioms storedSpecialization
#check_proof_axioms dependentFunctionType
#check_proof_axioms callbacksAgree

open Lean Elab Term in
meta def rejectUniverse (text code : String) : TermElabM Unit := do
  let snapshot ← Term.saveState
  let failure ← try
    let source ← ofExcept <| Parser.runParserCategory (← getEnv) `term text
    withOptions (fun options => autoImplicit.set options false) <|
      withoutAutoBoundImplicit <| withoutErrToSorry do
        discard <| FutureProof.ensureComplete source (← elabTerm source none)
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  snapshot.restore (restoreInfo := true)
  let some message := failure | throwError "invalid universe expression was accepted: {text}"
  unless FutureProof.diagnosticContains message code do
    throwError "unexpected universe diagnostic: {message}"

run_cmd Lean.Elab.Command.runTermElabM fun sectionVariables => do
  discard <| pure sectionVariables
  rejectUniverse "type_at(missingUniverse)" "dsl.unknown_universe"
  rejectUniverse "at_levels(Nat, 0)" "dsl.universe_arity"
  rejectUniverse "at_levels(List, 0, 0)" "dsl.universe_arity"
  rejectUniverse "type_at(0 + 33)" "dsl.universe_offset"

open Lean Elab Command in
meta def rejectUniverseDeclaration (text : String) : CommandElabM Unit := do
  let source ← ofExcept <| Parser.runParserCategory (← getEnv) `command text
  let before ← getLevelNames
  let rejected ← try
    FutureProof.elaborateUniverseDeclaration source
    pure false
  catch error =>
    let message ← error.toMessageData.toString
    unless FutureProof.diagnosticContains message "dsl.duplicate_universe" do
      throwError "unexpected universe declaration error: {message}"
    pure true
  unless rejected do throwError "duplicate universe declaration was accepted"
  unless (← getLevelNames) == before do throwError "failed universe declaration changed scope"

run_cmd do
  rejectUniverseDeclaration "universes(u);"
  rejectUniverseDeclaration "universes(freshLevel, freshLevel);"

end UniverseSyntaxTests
