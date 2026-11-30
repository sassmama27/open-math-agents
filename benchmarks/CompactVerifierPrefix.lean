import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Fintype.Basic
import Lean.Elab.Tactic.Omega

namespace PrimeCounting36141

def stageCount : Nat → Nat → Nat
  | 0, v => v - 1
  | t+1, v =>
    let p := t+2
    if p.Prime ∧ p*p ≤ v then
      stageCount t v - (stageCount t (v/p) - stageCount t (p-1))
    else stageCount t v

private structure CountFact where
  stage : Nat
  bound : Nat
  count : Nat

private def ValidCount (f : CountFact) : Prop :=
  stageCount f.stage f.bound = f.count

private def lookupCount (rows : Array CountFact) (i : Nat) : CountFact :=
  if h : i < rows.size then rows[rows.size - 1 - i]'(by omega)
  else ⟨0, 0, 0⟩

private def ValidTable (rows : Array CountFact) : Prop :=
  ∀ i : Nat, ∀ h : i < rows.size, ValidCount rows[i]

private theorem lookupValid (rows : Array CountFact)
    (valid : ValidTable rows) (i : Nat) :
    ValidCount (lookupCount rows i) := by
  unfold lookupCount
  split
  · exact valid _ _
  · rfl

private theorem pushValid (rows : Array CountFact) (f : CountFact)
    (valid : ValidTable rows) (hf : ValidCount f) :
    ValidTable (rows.push f) := by
  intro i hi
  by_cases h : i < rows.size
  · simpa only [Array.getElem_push, dif_pos h] using valid i h
  · simpa only [Array.getElem_push, dif_neg h] using hf

private theorem skipCounts (start length v : Nat)
    (h : ∀ k : Fin length, ¬ ((start+k.val+2).Prime ∧
      (start+k.val+2)*(start+k.val+2) ≤ v)) :
    stageCount (start+length) v = stageCount start v := by
  induction length with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, stageCount, if_neg (h ⟨k, Nat.lt_succ_self k⟩)]
    exact ih (fun j => h ⟨j.val, Nat.lt.step j.isLt⟩)

private inductive CountRow where
  | initial (v : Nat)
  | skip (ref length : Nat)
  | update (left right base : Nat)

private def rowFact (known : Array CountFact) : CountRow → CountFact
  | .initial v => ⟨0, v, v-1⟩
  | .skip ref len =>
    let f := lookupCount known ref
    ⟨f.stage+len, f.bound, f.count⟩
  | .update l r b =>
    let x := lookupCount known l
    let y := lookupCount known r
    let z := lookupCount known b
    ⟨x.stage+1, x.bound, x.count-(y.count-z.count)⟩

private def checkRow (known : Array CountFact) : CountRow → Bool
  | .initial _ => true
  | .skip ref len =>
    let x := lookupCount known ref
    decide (∀ k : Fin len, ¬ ((x.stage+k.val+2).Prime ∧
      (x.stage+k.val+2)*(x.stage+k.val+2) ≤ x.bound))
  | .update l r b =>
    let x := lookupCount known l
    let y := lookupCount known r
    let z := lookupCount known b
    let p := x.stage+2
    decide (p.Prime ∧ p*p ≤ x.bound ∧
      y.stage = x.stage ∧ z.stage = x.stage ∧ y.bound = x.bound/p ∧ z.bound = p-1)

private theorem rowSound (known : Array CountFact) (row : CountRow)
    (valid : ValidTable known) (ok : checkRow known row = true) :
    ValidCount (rowFact known row) := by
  cases row with
  | initial v => rfl
  | skip ref len =>
    let x := lookupCount known ref
    have h : ∀ k : Fin len, ¬ ((x.stage+k.val+2).Prime ∧
        (x.stage+k.val+2)*(x.stage+k.val+2) ≤ x.bound) := of_decide_eq_true ok
    exact (skipCounts x.stage len x.bound h).trans (lookupValid known valid ref)
  | update l r b =>
    let x := lookupCount known l
    let y := lookupCount known r
    let z := lookupCount known b
    let p := x.stage+2
    have h : p.Prime ∧ p*p ≤ x.bound ∧
        y.stage = x.stage ∧ z.stage = x.stage ∧ y.bound = x.bound/p ∧ z.bound = p-1 :=
      of_decide_eq_true ok
    obtain ⟨hp, hs, hyr, hzr, hyb, hzb⟩ := h
    have hx : stageCount x.stage x.bound = x.count := lookupValid known valid l
    have hy : stageCount x.stage (x.bound/p) = y.count := by
      rw [← hyr, ← hyb]
      exact lookupValid known valid r
    have hz : stageCount x.stage (p-1) = z.count := by
      rw [← hzr, ← hzb]
      exact lookupValid known valid b
    change stageCount (x.stage+1) x.bound = x.count-(y.count-z.count)
    rw [stageCount, if_pos ⟨hp,hs⟩, hx, hy, hz]

private def verifyCounts (target : CountFact) : List CountRow → Array CountFact → Bool
  | [], known =>
    let f := lookupCount known 0
    decide (f.stage = target.stage ∧ f.bound = target.bound ∧ f.count = target.count)
  | row :: rows, known => checkRow known row && verifyCounts target rows (known.push (rowFact known row))

private theorem verifySound (target : CountFact) (rows : List CountRow) (known : Array CountFact)
    (valid : ValidTable known)
    (ok : verifyCounts target rows known = true) : ValidCount target := by
  induction rows generalizing known with
  | nil =>
    let f := lookupCount known 0
    have h : f.stage = target.stage ∧ f.bound = target.bound ∧ f.count = target.count :=
      of_decide_eq_true ok
    have hv : stageCount f.stage f.bound = f.count := lookupValid known valid 0
    change stageCount target.stage target.bound = target.count
    rw [← h.1, ← h.2.1, ← h.2.2]
    exact hv
  | cons row rows ih =>
    simp only [verifyCounts, Bool.and_eq_true] at ok
    exact ih _ (pushValid known _ valid (rowSound known row valid ok.1)) ok.2

private def sample : List CountRow := [
  .initial 100000,
  .initial 50000,
  .initial 1,
  .update 2 1 0,
  .initial 33333,
  .initial 16666,
  .update 1 0 3,
  .initial 2,
  .skip 0 1,
  .update 5 2 0,
  .skip 0 1,
  .initial 20000,
  .initial 10000,
  .update 1 0 10,
  .initial 6666,
  .initial 3333,
  .update 1 0 13,
  .update 3 0 8,
  .skip 0 1,
  .initial 4,
  .update 0 12 17,
  .skip 0 2,
  .update 11 3 0,
  .skip 0 1,
  .initial 14285,
  .initial 7142,
  .update 1 0 23,
  .initial 4761,
  .initial 2380,
  .update 1 0 26,
  .update 3 0 21,
  .skip 0 1]
set_option maxRecDepth 10000 in
private theorem checkedPrefix : verifyCounts ⟨3, 14285, 4763⟩ sample #[] = true := by
  decide +kernel

theorem compactPrefixResult : stageCount 3 14285 = 4763 :=
  verifySound _ _ #[] (by simp [ValidTable]) checkedPrefix

#print axioms compactPrefixResult
end PrimeCounting36141
