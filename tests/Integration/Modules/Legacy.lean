import Integration.Modules.Consumer

open FutureProof ModuleProducer

namespace LegacyConsumer

proof_theorem importedValues(value : nat) returns(repairedValue(value) equals value) {
  return same(value);
}

proof_theorem importedProof(value : nat) returns(identityValue(value) + 1 > 0) {
  return ModernConsumer.importedProof(value);
}

#check_proof_axioms importedValues
#check_proof_axioms importedProof

end LegacyConsumer
