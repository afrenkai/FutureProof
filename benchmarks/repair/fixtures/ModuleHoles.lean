module

public import FutureProof

use FutureProof;
set_option futureproof.maxWorkers 2

exports {
scope ModuleRepairTasks {
universes(u);

-- Keep éπ in the fixed source so export offsets cross multibyte text.
fn keptIdentity(implicit element : sort_at(u), value : element) returns(element) {
  return value;
}

#proof_task_json
fn genericIdentity(implicit element : type_at(u), value : element) returns(element) {
  return hole;
}

#proof_task_json
fn callbackFactory() returns(fn(nat) returns(nat)) {
  return hole;
}

#proof_task_json
fn specializedValue(value : nat) returns(nat) {
  return hole;
}

#proof_task_json
proof_theorem positive(value : nat) returns(keptIdentity(value) + 1 > 0) {
  return hole;
}
}
}
