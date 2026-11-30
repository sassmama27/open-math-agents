import BlockInputs

namespace PrimeCounting36141

private theorem skipStages (start length v : Nat)
    (h : ∀ k < length, ¬ ((start+k+2).Prime ∧ (start+k+2)*(start+k+2) ≤ v)) :
    stageCount (start+length) v = stageCount start v := by
  induction length with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, stageCount, if_neg (h k (Nat.lt_succ_self k))]
    exact ih (fun j hj => h j (Nat.lt.step hj))

private theorem verifyBlock {size : Nat} (start length : Nat)
    (query left right result : Fin size → Nat) (base : Nat)
    (leftProof : ∀ i, stageCount start (query i) = left i)
    (rightProof : ∀ i, stageCount start (query i / (start+length+2)) = right i)
    (baseProof : stageCount start (start+length+1) = base)
    (primeProof : (start+length+2).Prime)
    (checked : (∀ k < length, ¬ (start+k+2).Prime) ∧
      (∀ i, (start+length+2)*(start+length+2) ≤ query i ∧
        left i - (right i - base) = result i)) :
    ∀ i, stageCount (start+length+1) (query i) = result i := by
  intro i
  have skip (v : Nat) : stageCount (start+length) v = stageCount start v :=
    skipStages start length v (fun k hk h => checked.1 k hk h.1)
  rw [stageCount, if_pos ⟨primeProof, (checked.2 i).1⟩]
  have baseIndex : start+length+2-1 = start+length+1 := by omega
  simp only [baseIndex, skip, leftProof, rightProof, baseProof]
  exact (checked.2 i).2

private theorem smallCheck : (∀ k : Fin 1, ¬ (28+k.val+2).Prime) ∧
    (∀ i : Fin 8, 31*31 ≤ input31 ⟨i.val, by omega⟩ ∧
      before31[i.val]! - (cofactor31[i.val]! - 10) = after31[i.val]!) := by
  decide +kernel

private theorem prior (v : Nat) : stageCount 29 v = stageCount 28 v := by
  exact skipStages 28 1 v (by
    intro k hk h
    have he : k = 0 := by omega
    subst k
    exact (by decide : ¬ Nat.Prime 30) h.1)

theorem skipVerifierTest (i : Fin 8) :
    stageCount 30 (input31 ⟨i.val, by omega⟩) = after31[i.val]! :=
  verifyBlock 28 1
    (fun j : Fin 8 => input31 ⟨j.val, by omega⟩)
    (fun j => before31[j.val]!) (fun j => cofactor31[j.val]!)
    (fun j => after31[j.val]!) 10
    (fun j => (prior _).symm.trans (inputs31 ⟨j.val, by omega⟩).1)
    (fun j => (prior _).symm.trans (inputs31 ⟨j.val, by omega⟩).2)
    ((prior _).symm.trans base31)
    (by decide)
    ⟨fun k hk => smallCheck.1 ⟨k,hk⟩, smallCheck.2⟩ i

#print axioms skipVerifierTest
end PrimeCounting36141
