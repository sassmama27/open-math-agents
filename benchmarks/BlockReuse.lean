import BlockInputs

namespace PrimeCounting36141
private theorem arithmetic31 : ∀ i : Fin 32,
    before31[i.val]! - (cofactor31[i.val]! - 10) = after31[i.val]! := by
  decide +kernel
private theorem guard31 : ∀ i : Fin 32, 31*31 ≤ input31 i := by
  decide +kernel

private theorem stepForPrime (t v : Nat)
    (h : (t+2).Prime ∧ (t+2)*(t+2) ≤ v) :
    stageCount (t+1) v =
      stageCount t v - (stageCount t (v/(t+2)) - stageCount t (t+2-1)) := by
  rw [stageCount, if_pos h]

set_option maxHeartbeats 4000000 in
theorem dependencyBlock31 (i : Fin 32) : stageCount 30 (input31 i) = after31[i.val]! := by
  have h := stepForPrime 29 (input31 i) ⟨by decide, guard31 i⟩
  exact h.trans ((congrArg₂ Nat.sub (inputs31 i).1
    (congrArg₂ Nat.sub (inputs31 i).2 base31)).trans (arithmetic31 i))

#print axioms dependencyBlock31
end PrimeCounting36141
