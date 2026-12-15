module

public import FutureProof.Backend.Calls

@[expose] public meta section

open Lean Elab Term Meta

def FutureProof.maximumUniverseKeyword : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "max" (includeIdent := true)
def FutureProof.imaxUniverseKeyword : Lean.Parser.Parser := Lean.Parser.nonReservedSymbol "imax" (includeIdent := true)

declare_syntax_cat futureproofLevel
syntax:max ident : futureproofLevel
syntax:max num : futureproofLevel
syntax:max "(" futureproofLevel ")" : futureproofLevel
syntax:65 futureproofLevel:65 " + " num : futureproofLevel
syntax:max (priority := high) FutureProof.maximumUniverseKeyword "(" futureproofLevel,+ ")" : futureproofLevel
syntax:max (priority := high) FutureProof.imaxUniverseKeyword "(" futureproofLevel ", " futureproofLevel ")" : futureproofLevel

namespace FutureProof

partial def lowerUniverseLevel (source : TSyntax `futureproofLevel) : MacroM (TSyntax `level) :=
  match source with
  | `(futureproofLevel| $name:ident) => `(level| $name:ident)
  | `(futureproofLevel| $value:num) => `(level| $value:num)
  | `(futureproofLevel| ($inner:futureproofLevel)) => do
      let inner ← lowerUniverseLevel inner
      `(level| ($inner:level))
  | `(futureproofLevel| $inner:futureproofLevel + $offset:num) => do
      let inner ← lowerUniverseLevel inner
      `(level| $inner:level + $offset:num)
  | `(futureproofLevel| max($entries:futureproofLevel,*)) => do
      let entries ← entries.getElems.mapM lowerUniverseLevel
      `(level| max $entries:level*)
  | `(futureproofLevel| imax($first:futureproofLevel, $second:futureproofLevel)) => do
      let first ← lowerUniverseLevel first
      let second ← lowerUniverseLevel second
      `(level| imax $first:level $second:level)
  | other => Macro.throwErrorAt other "Invalid FutureProof universe level."

syntax (name := universeDeclaration) dslSyntax("universes(" ident,+ ")" ";") : command
syntax:max (name := typeUniverse) dslSyntax("type_at(" futureproofLevel ")") : term
syntax:max (name := sortUniverse) dslSyntax("sort_at(" futureproofLevel ")") : term
syntax:max (name := universeReference) dslSyntax("at_levels(" ident ", " futureproofLevel,+ ")") : term

@[command_elab universeDeclaration]
def elaborateUniverseDeclaration : Command.CommandElab := fun source =>
  withCommandDiagnostic "universe declaration" source do
    let names := source[1].getSepArgs
    let mut seen : NameSet := {}
    for name in ← Command.getLevelNames do seen := seen.insert name
    for name in names do
      if seen.contains name.getId then
        throwErrorAt name "Duplicate FutureProof universe level {name.getId.eraseMacroScopes}."
      seen := seen.insert name.getId
    for name in names do Command.addUnivLevel name

@[term_elab typeUniverse]
def elaborateTypeUniverse : TermElab := fun source expected =>
  withDiagnostic "type universe" source expected do
    let level ← liftMacroM <| lowerUniverseLevel ⟨source[1]⟩
    elabTermEnsuringType (← `(Type $level:level)) expected

@[term_elab sortUniverse]
def elaborateSortUniverse : TermElab := fun source expected =>
  withDiagnostic "sort universe" source expected do
    let level ← liftMacroM <| lowerUniverseLevel ⟨source[1]⟩
    elabTermEnsuringType (← `(Sort $level:level)) expected

@[term_elab universeReference]
def elaborateUniverseReference : TermElab := fun source expected =>
  withDiagnostic "universe arguments" source expected do
    let name : Ident := ⟨source[1]⟩
    let levels ← source[3].getSepArgs.mapM fun level => liftMacroM <| lowerUniverseLevel ⟨level⟩
    let reference ← `($name:ident.{$levels:level,*})
    let value ← probeFunction reference
    let type ← inferType value
    if let some target := expected then
      if let some result ← preserveFunctionReference value type target then return result
      return ← ensureHasType expected value
    if (← resolveCallSignature? type).isSome then
      retargetCallValue value (← functionValueType type)
    else pure value

end FutureProof
