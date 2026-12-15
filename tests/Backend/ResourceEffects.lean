import Backend.StateReader

open FutureProof

namespace ResourceEffectTests

deriving instance DecidableEq for Except

fn recordEvent(log : IO.Ref(list[str]), event : str) returns(io[Unit]) {
  return log.modify(lambda events: events ++ [event]);
}

fn resourceCase(acquireFails : bool, consumeFails : bool, releaseFails : bool)
    : io[tuple(result[nat, str], list[str])] := proof {
  const setup : io[IO.Ref(list[str])] from IO.mkRef([]);
  setup.bind(lambda log: proof {
    const readLog : io[list[str]] from log.get();
    const useResource : io[nat] from withResource(
      recordEvent(log, "acquire").bind(lambda:
        if acquireFails then throw(IO.userError("acquire failed")) else pure(7)),
      lambda resource: recordEvent(log, "release " ++ toString(resource)).bind(lambda:
        if releaseFails then throw(IO.userError("release failed")) else pure(Unit.unit)),
      lambda resource: recordEvent(log, "use " ++ toString(resource)).bind(lambda:
        if consumeFails then throw(IO.userError("use failed")) else pure(resource + 1))
    );
    const outcome : io[result[nat, str]] from recover(
      useResource.map(lambda value: success(value)),
      lambda error: pure(failure(error.toString()))
    );
    outcome.bind(lambda resultValue: readLog.map(lambda events: tuple(resultValue, events)))
  })
}

fn resourceBehavior() returns(io[bool]) {
  return resourceCase(false, false, false).bind(lambda completed:
    resourceCase(true, true, true).bind(lambda acquisitionFailed:
      resourceCase(false, true, false).bind(lambda consumptionFailed:
        resourceCase(false, false, true).bind(lambda cleanupFailed:
          resourceCase(false, true, true).map(lambda (bothFailed : tuple(result[nat, str], list[str])):
            decide(
              completed equals tuple(success(8), ["acquire", "use 7", "release 7"]) and
              acquisitionFailed equals tuple(failure("acquire failed"), ["acquire"]) and
              consumptionFailed equals tuple(failure("use failed"), ["acquire", "use 7", "release 7"]) and
              cleanupFailed equals tuple(failure("release failed"), ["acquire", "use 7", "release 7"]) and
              bothFailed equals tuple(failure("release failed"), ["acquire", "use 7", "release 7"])))))));
}

/-- info: true -/
#guard_msgs in
#eval resourceBehavior()

open Lean Elab Command DeclarationPlanningTests in
run_cmd do
  rejectsText "fn wrongRelease() returns(io[nat]) { return withResource(pure(7), lambda handle: pure(3), lambda handle: pure(handle + 1)); }" `wrongRelease "dsl.type_mismatch"
  rejectsText "fn wrongConsumer() returns(io[nat]) { return withResource(pure(7), lambda handle: pure(tuple()), Nat.succ); }" `wrongConsumer "dsl.type_mismatch"

#check_proof_axioms recordEvent
#check_proof_axioms resourceCase
#check_proof_axioms resourceBehavior

end ResourceEffectTests
