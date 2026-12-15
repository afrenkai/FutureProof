module

public import Integration.Modules.Producer
public import DHT

@[expose] public section

open FutureProof ModuleProducer

namespace ModernConsumer

proof_theorem importedValues(value : nat) returns(
    identityValue(value) equals value and
    repairedValue(value) equals value and
    boxValue(value).value equals value) {
  return both(same(value), both(same(value), same(value)));
}

proof_theorem importedProof(value : nat) returns(identityValue(value) + 1 > 0) {
  return incrementPositive(value);
}

#check DHT.stochasticDoobHTransform
#check_proof_axioms importedValues
#check_proof_axioms importedProof

end ModernConsumer
