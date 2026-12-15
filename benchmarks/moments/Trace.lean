import FutureProof

open Lean Elab Term

elab "timedEvidence " index:num evidence:term : term <= expected => do
  let thread ← IO.getTID
  let start ← IO.monoNanosNow
  let value ← FutureProof.ensureComplete evidence (← elabTermEnsuringType evidence expected)
  let stop ← IO.monoNanosNow
  IO.println <| "FUTUREPROOF_JOB " ++ (Json.mkObj [
    ("index", toJson index.getNat), ("thread", toJson thread.toNat),
    ("start", toJson start), ("stop", toJson stop)]).compress
  return value
