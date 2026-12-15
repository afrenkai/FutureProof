import Lean

open Lean Elab

elab "#audit_proof_control " name:ident : command => do
  let names ← Command.liftCoreM <| realizeGlobalConstWithInfos name
  unless names.length == 1 do throwErrorAt name "proof control must identify one declaration"
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let axioms ← collectAxioms names[0]!
  unless axioms.all allowed.contains do throwErrorAt name "unexpected proof axiom: {axioms}"
