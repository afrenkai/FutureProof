module

public import FutureProof.Frontend.Source
public meta import FutureProof.Frontend.Source

@[expose] public meta section

open Lean

namespace FutureProof

def parseStepBody (source : TSyntax `proofStmt) : MacroM Step := do
  match source with
  | `(proofStmt| $id:ident : $type:term $[:= $evidence:term]?;) =>
      let value ← match evidence with
        | some provided => pure provided
        | none => withRef id `(hole)
      return { id, type? := some type, value }
  | `(proofStmt| const $id:ident = $value:term;) =>
      return { id, type? := none, value }
  | `(proofStmt| const $id:ident : $type:term from $value:term;)
  | `(proofStmt| solve $id:ident : $type:term from $value:term;) =>
      return { id, type? := some type, value }
  | `(proofStmt| assert $type:term from $value:term;) =>
      let fresh ← withFreshMacroScope <| `(ident| assertion)
      let id := mkIdentFrom type.raw fresh.getId
      return { id, type? := some type, value, assertion := true }
  | `(proofStmt| assert $type:term;) =>
      let fresh ← withFreshMacroScope <| `(ident| assertion)
      let id := mkIdentFrom type.raw fresh.getId
      let value ← `(by first | assumption | rfl | decide)
      return { id, type? := some type, value, assertion := true }
  | other => Macro.throwErrorAt other "unsupported proof statement"

def parseStep (source : TSyntax `proofStmt) : MacroM Step := do
  return { (← parseStepBody source) with source := source.raw }

end FutureProof
