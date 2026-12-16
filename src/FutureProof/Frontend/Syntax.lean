module

public import FutureProof.Frontend.Diagnostics
public meta import FutureProof.Frontend.Diagnostics

@[expose] public meta section

open Lean Parser

namespace FutureProof

def dslSyntax (parser : Parser) : Parser := parser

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
