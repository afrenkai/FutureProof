import FutureProof.Frontend.Proof

open Lean Elab FutureProof

run_cmd do
  let (bindings, result) ← liftMacroM do
    let body ← `(proof {
      const value = 1;
      const identity : value equals value from same(value);
      identity
    })
    let (statements, result) := proofParts body
    return (← statements.mapM parseStep, result)
  unless bindings.map (·.id.getId.eraseMacroScopes) == #[`value, `identity] &&
      bindings.map (·.type?.isSome) == #[false, true] &&
      result.raw.getId.eraseMacroScopes == `identity do
    throwError "proof expressions lost their bindings or result"
