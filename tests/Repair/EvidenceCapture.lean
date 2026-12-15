import FutureProof
import FutureProof.Backend.Repair.EvidenceCapture

open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace EvidenceCaptureTests

def captureText (text : String) : Command.CommandElabM CapturedRecursion := do
  let .ok declaration := Parser.runParserCategory (← getEnv) `command text
    | throwError "recursion capture source did not parse"
  captureNativeEvidence declaration

def replay (captured : CapturedRecursion) (text : String) : Command.CommandElabM (Array DraftInspection) := do
  let .ok expression := Parser.runParserCategory (← getEnv) `term text
    | throwError "recursion evidence did not parse"
  let tags := captured.inputs.map (·.tag) ++ captured.evidence.filterMap (fun evidence => draftHoleName? evidence.placeholder)
  Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    let jobs := captured.evidence.mapIdx fun index evidence =>
      (index, withCapturedEvidence captured evidence fun goal => do
        inspectNestedBodyInputs "decrease" (← getLCtx).getFVars goal #[] ⟨expression⟩
          none #[] tags true)
    let results ← runJobs jobs
    return results.qsort (fun left right => left.1 < right.1) |>.map (·.2)

run_cmd do
  let captured ← captureText
    "fn combined(value : nat) returns(nat) decreases(value) using(hole) { return if (value > 1) { return combined(value - 1) + combined(value - 2); } else { return hole; }; }"
  unless captured.failure?.isNone && captured.evidence.size == 2 && captured.inputs.size == 1 do
    throwError "body holes prevented complete recursion-evidence capture"
  if (← getEnv).contains `EvidenceCaptureTests.combined then
    throwError "temporary recursion capture exported an unfinished declaration"
  let inspected ← replay captured "hole"
  let some first := inspected[0]? | throwError "missing first recursive-call goal"
  let some second := inspected[1]? | throwError "missing second recursive-call goal"
  unless inspected.size == 2 && inspected.all (fun inspected =>
      !inspected.draft.complete && inspected.draft.nodes.any (fun node => node.status == .open)) &&
      first.draft.goal != second.draft.goal do
    throwError "one shared proof hole lost a distinct recursive-call goal"
  let inaccessible ← replay captured "combined(value)"
  unless inaccessible.all (fun inspected => inspected.draft.nodes.any (fun node => node.diagnostic.any
      (fun diagnostic => (diagnostic.getObjValAs? String "code").toOption == some "dsl.unknown_name"))) do
    throwError "a proof candidate could access temporary unfinished declarations"
  let checked ← replay captured "derive { arithmetic [] }"
  unless checked.all (fun inspected => inspected.draft.complete) do
    throwError "valid shared evidence did not check in every recursive-call context"

run_cmd do
  let captured ← captureText
    "fn nested(value : nat) returns(nat) decreases(value) using(hole) { return if (value > 1) { return nested(nested(value - 1)); } else { return hole; }; }"
  unless captured.failure?.isNone && captured.evidence.size == 2 do
    throwError "nested recursive calls lost a native evidence context"
  let inspected ← replay captured "hole"
  let some earlier := draftHoleName? captured.evidence[0]!.placeholder
    | throwError "captured recursion evidence lost its tracked placeholder"
  let some second := inspected[1]? | throwError "missing nested recursive-call goal"
  unless second.inputs.any (fun inputs => inputs.contains earlier) do
    throwError "nested recursive-call evidence lost its earlier proof prerequisite"

run_cmd do
  let captured ← captureText
    "mutual { fn even(value : nat) returns(bool) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return odd(value - 1); }; } fn odd(value : nat) returns(bool) decreases(value) using(hole) { return if (value equals 0) { return hole; } else { return even(value - 1); }; } }"
  unless captured.failure?.isNone && captured.evidence.size == 2 && captured.inputs.size == 2 &&
      captured.evidence.any (fun evidence => evidence.owner == "even") &&
      captured.evidence.any (fun evidence => evidence.owner == "odd") do
    throwError "mutual recursion capture did not retain every owner and unfinished body"
  let inspected ← replay captured "derive { arithmetic [] }"
  unless inspected.all (fun inspected => inspected.draft.complete) do
    throwError "mutual evidence could not be replayed under the original environment"

run_cmd do
  let captured ← captureText
    "fn invalid(value : missingType) returns(nat) decreases(value) using(hole) { return invalid(value); }"
  unless captured.failure?.isSome && captured.evidence.isEmpty && captured.inputs.isEmpty do
    throwError "a failed native capture exposed a misleading partial set of goals"
  if (← getEnv).contains `EvidenceCaptureTests.invalid then
    throwError "a failed capture exported its declaration"

end EvidenceCaptureTests
