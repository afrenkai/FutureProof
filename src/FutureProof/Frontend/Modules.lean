module

public import FutureProof.Frontend.Syntax

@[expose] public meta section

def FutureProof.scopeKeyword : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "scope " (includeIdent := true)
def FutureProof.exportsKeyword : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "exports " (includeIdent := true)
def FutureProof.useKeyword : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "use " (includeIdent := true)

syntax (name := FutureProof.scopeBlock) dslSyntax(FutureProof.scopeKeyword ident " {" (ppLine command)* ppDedent(ppLine) "}") : command
syntax (name := FutureProof.exportsBlock) dslSyntax(FutureProof.exportsKeyword "{" (ppLine command)* ppDedent(ppLine) "}") : command
syntax (name := FutureProof.useScopedNamespace) dslSyntax(FutureProof.useKeyword "scoped " ident,+ ";") : command
syntax (name := FutureProof.useNamespace) dslSyntax(FutureProof.useKeyword ident,+ ";") : command

macro_rules
  | `(command| scope $name:ident { $commands:command* }) => do
      let opening ← `(command| namespace $name:ident)
      let closing ← `(command| end $name:ident)
      return Lean.mkNullNode (#[opening.raw] ++ commands.map (·.raw) ++ #[closing.raw])
  | `(command| exports { $commands:command* }) => do
      let opening ← `(command| @[expose] public section)
      let closing ← `(command| end)
      return Lean.mkNullNode (#[opening.raw] ++ commands.map (·.raw) ++ #[closing.raw])
  | `(command| use $names:ident,*;) => do
      let commands ← names.getElems.mapM fun name => `(command| open $name:ident)
      return Lean.mkNullNode (commands.map (·.raw))

macro_rules
  | `(command| use scoped $names:ident,*;) => do
      let commands ← names.getElems.mapM fun name => `(command| open scoped $name:ident)
      return Lean.mkNullNode (commands.map (·.raw))
