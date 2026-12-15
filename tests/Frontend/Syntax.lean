import FutureProof

open Lean Parser FutureProof

namespace SyntaxTests

def parse (environment : Environment) (category : Name) (source : String) (options : Options := {}) : ParserState :=
  (categoryParser category 0).fn.run (mkInputContext source "<syntax-test>")
    { env := environment, options } (getTokenTable environment) (mkParserState source)

run_cmd do
  let environment ← getEnv
  let examples : Array (Name × String × String) := #[
    (`command, "proof_theorem broken() returns(True) { solve claim : True from True.intro return claim; }", "semicolon"),
    (`command, "proof_theorem broken() returns(True) { solve claim : True True.intro; return claim; }", "from"),
    (`command, "proof_theorem broken() returns(True) { solve claim : True from True.intro; }", "return"),
    (`command, "fn broken(value nat) returns(nat) { return value; }", "annotation"),
    (`command, "fn broken() { return 3; }", "return type"),
    (`command, "enum Color { case red }", "semicolon"),
    (`command, "struct Point { x : nat }", "semicolon"),
    (`term, "lambda value value", "separator"),
    (`term, "lambda (value : nat) value", "separator"),
    (`term, "optional[nat", "bracketed"),
    (`term, "vec<nat, 3", "Close vec"),
    (`term, "both(left = True.intro right = True.intro)", "parenthesized"),
    (`term, "match (value) { case some(number) { return number } }", "semicolon"),
    (`term, "if (true) { return 1; }", "else"),
    (`proofRecipe, "all { assumption reflexive; }", "semicolon"),
    (`command, "proof_fill proof_theorem broken() returns(True) { return hole; } with { return True.intro; }", "from")]
  for (category, source, advice) in examples do
    let parsed := parse environment category source
    let errors := parsed.allErrors
    unless !errors.isEmpty && errors.all (fun entry => entry.2.2.unexpected.startsWith "[dsl.syntax]") do
      throwError "DSL syntax did not own this failure: {source}; {errors.map (fun entry => toString entry.2.2)}"
    unless errors.any (fun entry => diagnosticContains entry.2.2.unexpected advice) do
      throwError "Missing useful syntax advice {advice}: {source}; {errors.map (fun entry => toString entry.2.2)}"

run_cmd do
  let environment ← getEnv
  let source := "fn café(value : nat) returns(nat) {\n  return value\n}"
  let options := futureproof.diagnosticsJson.set {} true
  let parsed := parse environment `command source options
  let some entry := parsed.allErrors[0]? | throwError "malformed function had no syntax diagnostic"
  let .ok diagnostic := Json.parse entry.2.2.unexpected | throwError "syntax feedback is not JSON: {entry.2.2}"
  unless (diagnostic.getObjValAs? String "code").toOption == some "dsl.syntax" &&
      (diagnostic.getObjValAs? Nat "line").toOption == some 3 &&
      (diagnostic.getObjValAs? Nat "column").toOption == some 0 &&
      (diagnostic.getObjValAs? Nat "endColumn").toOption == some 1 &&
      (diagnostic.getObjVal? "backend").toOption == some Json.null do
    throwError "syntax feedback lost its code, UTF-8 source range, or default privacy: {diagnostic}"
  let debug := parse environment `command source (futureproof.backendErrors.set options true)
  let some entry := debug.allErrors[0]? | throwError "debug syntax failure disappeared"
  let .ok diagnostic := Json.parse entry.2.2.unexpected | throwError "debug syntax feedback is not JSON"
  unless (diagnostic.getObjValAs? String "backend").toOption.any (fun text => !text.isEmpty) do
    throwError "opt-in backend detail is missing"

run_cmd do
  let environment ← getEnv
  let native := parse environment `command "def unfinished : Nat :="
  unless native.hasError && native.allErrors.all (fun entry => !diagnosticContains entry.2.2.unexpected "dsl.syntax") do
    throwError "DSL syntax diagnostics changed an ordinary Lean command"
  for source in #[
      "proof_theorem good(p : prop, hp : p) returns(p) { return hp; }",
      "fn good(value : nat) returns(nat) { return value; }",
      "enum Color { case red; case blue; }",
      "struct Point { x : nat; y : nat = 0; }",
      "struct Legacy {Element : Type} where value : Element",
      "struct Empty",
      "proof_fill proof_theorem good() returns(True) { return hole; } with { return from True.intro; }"] do
    let parsed := parse environment `command source
    unless parsed.allErrors.isEmpty && parsed.pos == source.rawEndPos do
      throwError "valid DSL command failed parsing: {source}"
  for source in #["same(3)", "same((3 = 3))", "same(value = 3)", "same(value = (3 = 3))", "same(value = same(value = 3))", "same()", "[1, 2]", "[value for value in values]", "lambda (value : nat): value"] do
    let parsed := parse environment `term source
    unless parsed.allErrors.isEmpty && parsed.pos == source.rawEndPos do
      throwError "valid DSL expression failed parsing: {source}; at {parsed.pos.byteIdx}; {parsed.allErrors.map (fun entry => toString entry.2.2)}"

run_cmd do
  let source := "fn café(value : nat) returns(nat) {\n  return value\n}"
  let input := mkInputContext source "<syntax-frontend>"
  let parsed := parseCommand input { env := ← getEnv, options := futureproof.diagnosticsJson.set {} true } {} {}
  let messages := parsed.2.2.toArray
  unless messages.size == 1 do
    throwError "the frontend emitted duplicate syntax errors: {messages.size}"
  let text ← messages[0]!.data.toString
  let .ok diagnostic := Json.parse text | throwError "the frontend replaced DSL feedback with a backend message: {text}"
  unless (diagnostic.getObjValAs? String "code").toOption == some "dsl.syntax" &&
      (diagnostic.getObjValAs? Nat "line").toOption == some 3 do
    throwError "the frontend lost the syntax code or source location"

end SyntaxTests
