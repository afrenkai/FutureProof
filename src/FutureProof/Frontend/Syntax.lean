module

public import FutureProof.Frontend.Diagnostics

@[expose] public meta section

open Lean Parser

namespace FutureProof

def syntaxOperation (parser : Parser) : String :=
  let keyword := match parser.info.firstTokens with
    | .tokens keywords | .optTokens keywords => keywords.headD "expression"
    | .epsilon | .unknown => "expression"
  match keyword.trimAscii.toString with
  | "proof_theorem" => "proof declaration"
  | "proof" => "proof block"
  | "fn" => "function"
  | "decreases" => "recursion measure"
  | "struct" => "record declaration"
  | "interface" => "interface declaration"
  | "impl" | "local" => "implementation"
  | "enum" => "data type declaration"
  | "case" => "case branch"
  | "const" => "constant binding"
  | "solve" => "proof binding"
  | "lambda" => "lambda"
  | "derive" | "all" | "any" | "induction" => "proof recipe"
  | "optional[" => "optional type"
  | "array[" => "array type"
  | "array(" => "array value"
  | "list[" => "list type"
  | "tuple(" | "tuple[" => "tuple"
  | "vec<" => "vector"
  | "[" => "bracketed expression"
  | "match" => "case expression"
  | "if" => "conditional"
  | "#check_proof_recipe" => "repair recipe"
  | "#proof_graph" | "#proof_graph_json" => "proof graph"
  | "#proof_plan" | "#proof_plan_json" => "proof draft"
  | "proof_fill" | "at" => "proof filling"
  | other => other

def syntaxAdvice (error : Parser.Error) : String × String :=
  let expects := fun token => error.expected.contains s!"'{token}'" || error.expected.contains token ||
    error.unexpected == s!"'{token}'"
  if expects ";" then
    ("A statement is missing its ending semicolon.", "End each binding and return statement with ;, and separate proof recipes with ;.")
  else if expects "from" then
    ("The binding needs a value after from.", "Write const name : type from value;.")
  else if expects "return" then
    ("The block needs a final return value.", "End the block with return value; before the closing brace.")
  else if expects "returns" then
    ("The declaration needs its return type.", "Write : type := expression or use returns(type) before a brace-delimited body.")
  else if expects "else" then
    ("The conditional needs an else branch.", "Write if (condition) { return value; } else { return other; }.")
  else if expects ")" then
    ("The parenthesized expression is incomplete.", "Close the parameter list or expression with ); separate entries with commas.")
  else if expects "]" then
    ("The bracketed expression is incomplete.", "Close the list or type arguments with ]; separate entries with commas.")
  else if expects ">" then
    ("The vector expression is incomplete.", "Close vec<...> with >; use vec<nat, 3> for a type and vec<1, 2, 3> for a value.")
  else if expects "}" then
    ("The block is incomplete.", "Close the block with }; include return value; in each function or proof branch.")
  else if expects "{" then
    ("The block needs an opening brace.", "Write { before the block contents and } after them.")
  else if expects ":" then
    ("A type annotation or lambda separator is missing.", "Use name : type for parameters and fields, or lambda name: expression for a function value.")
  else if expects "identifier" then
    ("A name is missing or uses a reserved keyword.", "Supply a name such as value or claim; put reserved names inside « » when necessary.")
  else
    ("The expression is incomplete or has unexpected syntax.", "Check the value, commas, brackets, and semicolons near this position.")

def syntaxError (operation : String) (context : ParserContext) (position : String.Pos.Raw)
    (error : Parser.Error) : Parser.Error := Id.run do
  if error.unexpected.startsWith "[dsl.syntax]" ||
      (error.unexpected.startsWith "{" && diagnosticContains error.unexpected "\"code\":\"dsl.syntax\"") then
    return { error with unexpectedTk := .missing, expected := [] }
  let start := error.unexpectedTk.getPos?.getD position
  let stop := error.unexpectedTk.getTailPos?.getD start
  let startPosition := context.fileMap.toPosition start
  let endPosition := context.fileMap.toPosition stop
  let (message, hint) := syntaxAdvice error
  let diagnostic : Diagnostic := {
    code := "dsl.syntax", operation, message, hint
    line := startPosition.line, column := startPosition.column
    endLine := endPosition.line, endColumn := endPosition.column
    backend := if futureproof.backendErrors.get context.options then some (toString error) else none
  }
  let text := if futureproof.diagnosticsJson.get context.options then (toJson diagnostic).compress else diagnostic.render
  return { unexpected := text }

def dslSyntax (parser : Parser) : Parser := {
  parser with
  fn := fun context initial => Id.run do
    let parsed := parser.fn context initial
    if !parsed.hasError && parsed.recoveredErrors.size == initial.recoveredErrors.size then return parsed
    if parsed.pos == initial.pos && parsed.recoveredErrors.size == initial.recoveredErrors.size then return parsed
    let operation := syntaxOperation parser
    let recovered := parsed.recoveredErrors.mapIdx fun index (position, stack, error) =>
      if index < initial.recoveredErrors.size then (position, stack, error)
      else (error.unexpectedTk.getPos?.getD position, stack, syntaxError operation context position error)
    return { parsed with
      errorMsg := parsed.errorMsg.map (syntaxError operation context parsed.pos)
      recoveredErrors := recovered }
}

@[combinator_formatter dslSyntax]
def dslSyntax.formatter (parser : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := parser

@[combinator_parenthesizer dslSyntax]
def dslSyntax.parenthesizer (parser : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := parser

attribute [run_builtin_parser_attribute_hooks] dslSyntax

@[run_builtin_parser_attribute_hooks]
def positionalArguments : Parser :=
  notFollowedBy (atomic (ident >> symbol "=")) "a named argument"

@[run_builtin_parser_attribute_hooks]
def positionalValue : Parser := positionalArguments >> categoryParser `term 0

initialize do
  Parser.registerAlias ``positionalArguments ``positionalArguments positionalArguments
    (info := { stackSz? := some 0 })
  PrettyPrinter.Formatter.registerAlias ``positionalArguments positionalArguments.formatter
  PrettyPrinter.Parenthesizer.registerAlias ``positionalArguments positionalArguments.parenthesizer
  register_parser_alias dslSyntax { autoGroupArgs := false, stackSz? := none }

end FutureProof

syntax:max (name := FutureProof.callSignature) "call_signature% " num num term : term
syntax:max (name := FutureProof.callValue) "call_value% " num term : term
syntax:max (name := FutureProof.callBody) "call_body% " term : term

syntax:max (name := FutureProof.zeroCall) "zero_call% " term : term

syntax:max (name := FutureProof.displayType) "display_type% " term : term

declare_syntax_cat terminationClause

