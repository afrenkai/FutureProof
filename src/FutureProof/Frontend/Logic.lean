module

public import FutureProof.Frontend.Language

@[expose] public section

namespace FutureProof

set_option linter.defProp false in
@[match_pattern] abbrev equivalence {first second : Prop}
    (forward : first → second) (backward : second → first) : first ↔ second :=
  Iff.intro forward backward

end FutureProof

namespace Iff

theorem forward {first second : Prop} (related : first ↔ second) (evidence : first) : second :=
  related.mp evidence

theorem backward {first second : Prop} (related : first ↔ second) (evidence : second) : first :=
  related.mpr evidence

end Iff
