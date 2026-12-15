import Lean

open Lean Elab

namespace BenchmarkFixtures

initialize phaseStarted : IO.Ref Nat ← IO.mkRef 0

elab "#proof_timer_start" : command => do
  discard <| IO.wait (← getEnv).checked
  phaseStarted.set (← IO.monoNanosNow)

elab "#proof_timer_finish" : command => do
  let submitted ← IO.monoNanosNow
  let started ← phaseStarted.get
  unless started > 0 do throwError "proof timer was not started"
  discard <| IO.wait (← getEnv).checked
  let checked ← IO.monoNanosNow
  let seconds := fun (duration : Nat) => duration.toFloat / 1000000000
  IO.println <| "FUTUREPROOF_PHASES " ++ (Json.mkObj [
    ("submissionSeconds", toJson (seconds (submitted - started))),
    ("kernelTailSeconds", toJson (seconds (checked - submitted))),
    ("checkedConstructionSeconds", toJson (seconds (checked - started)))
  ]).compress

end BenchmarkFixtures
