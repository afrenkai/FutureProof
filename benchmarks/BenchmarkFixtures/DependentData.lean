import Lean

namespace DataChain

structure Packed where
  count : Nat
  entries : Vector Nat count

def seed : Packed := ⟨200, Vector.replicate 200 1⟩
def grow (packed : Packed) : Packed := ⟨packed.count + 1, packed.entries.push 0⟩
def final : Packed := grow (grow (grow (grow (grow (grow (grow (grow seed)))))))

end DataChain
