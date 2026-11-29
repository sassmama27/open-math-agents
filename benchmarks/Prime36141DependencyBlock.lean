import Mathlib

/- Draft for Left to Solve #36141.

   Store counts only for v ≤ √n and for v = n / i with i ≤ √n.
   A stage p removes multiples p*k with k ≥ p that survived the
   preceding stages. Preserve descending order of v within each stage
   so that each lookup still reads the preceding stage's count.
-/
namespace PrimeCounting36141

/-- Apply the first k updates in increasing offset order. -/
private def runUpdates (step : Nat → Array Nat → Array Nat) (initial : Array Nat) :
    Nat → Array Nat
  | 0 => initial
  | k+1 => step k (runUpdates step initial k)

private def largeStep (n p base : Nat) (small : Array Nat)
    (offset : Nat) (large : Array Nat) :=
  let i := offset + 1
  let j := i*p
  let previous := if j ≤ n.sqrt then large[j]! else small[n/j]!
  large.set! i (large[i]! - (previous - base))

private def smallStep (root p base offset : Nat) (small : Array Nat) :=
  let v := root-offset
  small.set! v (small[v]! - (small[v/p]! - base))

private structure Tables where
  small : Array Nat
  large : Array Nat

private def initial (n : Nat) : Tables :=
  ⟨Array.ofFn (fun i : Fin (n.sqrt+1) => i.val-1),
   Array.ofFn (fun i : Fin (n.sqrt+1) => n/i.val-1)⟩

private def advance (n p : Nat) (a : Tables) : Tables :=
  let base := a.small[p-1]!
  if a.small[p]! != base then
    ⟨runUpdates (smallStep n.sqrt p base) a.small (n.sqrt+1-p*p),
     runUpdates (largeStep n p base a.small) a.large (min n.sqrt (n/(p*p)))⟩
  else a

private def stages (n : Nat) : Nat → Tables
  | 0 => initial n
  | t+1 => advance n (t+2) (stages n t)

def quotientSieve (n : Nat) : Nat :=
  if n < 2 then 0 else (stages n (n.sqrt-1)).large[1]!

/-- Specification of a sieve stage. The stage for p counts numbers at
    least 2 with no prime divisor strictly smaller than p, except that
    each prime itself is retained. -/
def survivors (p v : Nat) : Finset Nat :=
  (Finset.Icc 2 v).filter fun k => ∀ q ∈ Finset.range p,
    q.Prime → q ∣ k → q = k

/-- Membership predicate without the upper bound on the candidate. -/
def Survives (p k : Nat) : Prop :=
  ∀ q : Nat, q < p → q.Prime → q ∣ k → q = k

/-- For a surviving candidate, a prime stage removes it exactly when
    the stage prime properly divides it. -/
theorem removed_iff {p m : Nat} (hp : p.Prime) (hm : Survives p m) :
    ¬ Survives (p + 1) m ↔ p ∣ m ∧ p ≠ m := by
  classical
  constructor
  · intro h
    by_contra hdiv
    apply h
    intro q hq hprime hdvd
    by_cases hlt : q < p
    · exact hm q hlt hprime hdvd
    · have heq : q = p := by omega
      subst q
      by_contra hne
      exact hdiv ⟨hdvd, hne⟩
  · rintro ⟨hdvd, hne⟩ h
    exact hne (h p (Nat.lt_succ_self p) hp hdvd)

/-- Multiplication by the stage prime preserves the survival predicate
    for cofactors at least as large as that prime. -/
theorem survives_mul_iff {p k : Nat} (hp : p.Prime) (hk : p ≤ k) :
    Survives p (p * k) ↔ Survives p k := by
  constructor
  · intro h q hq hprime hdvd
    have heq := h q hq hprime (dvd_mul_of_dvd_right hdvd p)
    have hle : k ≤ p * k := by
      calc
        k = 1 * k := (one_mul k).symm
        _ ≤ p * k := Nat.mul_le_mul_right k hp.one_lt.le
    omega
  · intro h q hq hprime hdvd
    rcases hprime.dvd_mul.mp hdvd with hd | hd
    · rcases (Nat.dvd_prime hp).mp hd with hOne | hEq
      · have htwo := hprime.two_le
        omega
      · omega
    · have heq := h q hq hprime hd
      omega

/-- Cofactors and deleted candidates correspond by multiplication and
    division by the stage prime. The lower bound on the candidate
    records that its smallest prime factor cannot exceed its cofactor. -/
def deletionEquiv (p v : Nat) (hp : p.Prime) :
    {k : Nat // p ≤ k ∧ k ≤ v / p ∧ Survives p k} ≃
    {m : Nat // p * p ≤ m ∧ m ≤ v ∧ Survives p m ∧ p ∣ m} where
  toFun k := ⟨p * k.val, by
    rcases k.property with ⟨hlo, hhi, hs⟩
    have hmul := (Nat.le_div_iff_mul_le hp.pos).mp hhi
    exact ⟨Nat.mul_le_mul_left p hlo, by simpa [Nat.mul_comm] using hmul,
      (survives_mul_iff hp hlo).mpr hs, ⟨k.val, rfl⟩⟩⟩
  invFun m := ⟨m.val / p, by
    rcases m.property with ⟨hlo, hhi, hs, hd⟩
    have hk := (Nat.le_div_iff_mul_le hp.pos).mpr hlo
    have heq : p * (m.val / p) = m.val := by
      simpa [Nat.mul_comm] using Nat.div_mul_cancel hd
    refine ⟨hk, Nat.div_le_div_right hhi, (survives_mul_iff hp hk).mp ?_⟩
    rw [heq]
    exact hs⟩
  left_inv k := by
    apply Subtype.ext
    change (p * k.val) / p = k.val
    simpa [Nat.mul_comm] using Nat.mul_div_cancel k.val hp.pos
  right_inv m := by
    apply Subtype.ext
    change p * (m.val / p) = m.val
    simpa [Nat.mul_comm] using Nat.div_mul_cancel m.property.2.2.2

/-- The two array index formulas agree when a quotient moves from the
    large table to the small table. -/
theorem quotientIndex (n i p : Nat) :
    (n / i) / p = n / (i * p) :=
  Nat.div_div_eq_div_mul n i p

/-- This is the proof interface for the remaining two obligations.
    The first is the computational evaluation and the second is the
    invariant linking the quotient tables to Mathlib's prime count. -/
theorem exactCount
    (hEval : quotientSieve 10425579253 = 473516370)
    (hInvariant : quotientSieve 10425579253 = Nat.primeCounting 10425579253) :
    Nat.primeCounting 10425579253 = 473516370 :=
  hInvariant.symm.trans hEval

theorem lowerBound
    (hEval : quotientSieve 10425579253 = 473516370)
    (hInvariant : quotientSieve 10425579253 = Nat.primeCounting 10425579253) :
    473516370 ≤ Nat.primeCounting 10425579253 :=
  (exactCount hEval hInvariant).ge

end PrimeCounting36141

namespace PrimeCounting36141

private theorem mem_survivors {p v k : Nat} :
    k ∈ survivors p v ↔ 2 ≤ k ∧ k ≤ v ∧ Survives p k := by
  simp only [survivors, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range,
    Survives, and_assoc]

/-- The difference in stage counts is the number of surviving cofactors. -/
theorem count_prime_stage {p v : Nat} (hp : p.Prime) (hsq : p*p ≤ v) :
    (survivors (p+1) v).card = (survivors p v).card -
      ((survivors p (v/p)).card - (survivors p (p-1)).card) := by
  classical
  let A := survivors p v
  let B := survivors (p+1) v
  let C := survivors p (v/p)
  let D := survivors p (p-1)
  have hab : B ⊆ A := by
    intro m hm
    obtain ⟨h2, hv, hs⟩ := mem_survivors.mp hm
    exact mem_survivors.mpr ⟨h2, hv, fun q hq => hs q (by omega)⟩
  have hpc : p ≤ v/p := (Nat.le_div_iff_mul_le hp.pos).mpr hsq
  have hdc : D ⊆ C := by
    intro k hk
    obtain ⟨h2, hk', hs⟩ := mem_survivors.mp hk
    exact mem_survivors.mpr ⟨h2, by omega, hs⟩
  have hco (k : Nat) : k ∈ C \ D ↔ p ≤ k ∧ k ≤ v/p ∧ Survives p k := by
    simp only [C, D, Finset.mem_sdiff, mem_survivors]
    have := hp.two_le
    grind
  have heq : A \ B = (C \ D).image (p * ·) := by
    ext m
    rw [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨h2, hv, hs⟩ := mem_survivors.mp ha
      obtain ⟨hd, hne⟩ := (removed_iff hp hs).mp
        (fun h => hb (mem_survivors.mpr ⟨h2, hv, h⟩))
      obtain ⟨k, rfl⟩ := hd
      have hk1 : k ≠ 1 := by intro h; simp [h] at hne
      have hk0 : k ≠ 0 := by intro h; simp [h] at h2
      have hkp : p ≤ k := by
        by_contra! h
        have hq := Nat.minFac_prime hk1
        have hle := Nat.minFac_le (by omega : 0 < k)
        have he := hs k.minFac (by omega) hq
          (dvd_mul_of_dvd_right (Nat.minFac_dvd k) p)
        have := hp.two_le
        nlinarith
      exact ⟨k, (hco k).mpr ⟨hkp, (Nat.le_div_iff_mul_le hp.pos).mpr
        (by simpa [Nat.mul_comm] using hv), (survives_mul_iff hp hkp).mp hs⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hkp, hv, hs⟩ := (hco k).mp hk
      have hm := (survives_mul_iff hp hkp).mpr hs
      have hbound := (Nat.le_div_iff_mul_le hp.pos).mp hv
      have := hp.two_le
      have hbig : p < p*k := by nlinarith
      refine ⟨mem_survivors.mpr ⟨by omega, by simpa [Nat.mul_comm] using hbound, hm⟩, ?_⟩
      intro hb
      exact (removed_iff hp hm).mpr ⟨⟨k, rfl⟩, by omega⟩ (mem_survivors.mp hb).2.2
  have hi : Function.Injective (p * ·) := by
    intro a b h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hc := congrArg Finset.card heq
  rw [Finset.card_sdiff_of_subset hab, Finset.card_image_of_injective _ hi,
    Finset.card_sdiff_of_subset hdc] at hc
  have := Finset.card_le_card hab
  change B.card = A.card - (C.card - D.card)
  omega

/-- At the stopping stage every remaining number is prime. -/
theorem terminal_count (n : Nat) :
    (survivors (n.sqrt+1) n).card = Nat.primeCounting n := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext k
  rw [mem_survivors, Nat.mem_primesLE]
  constructor
  · rintro ⟨hk, hkn, hs⟩
    refine ⟨hkn, ?_⟩
    by_contra h
    have hsquare := Nat.minFac_sq_le_self (by omega : 0 < k) h
    have hsmall : k.minFac ≤ k.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using hsquare)
    have hmono := Nat.sqrt_le_sqrt hkn
    have hp := Nat.minFac_prime (by omega : k ≠ 1)
    have he := hs k.minFac (by omega) hp (Nat.minFac_dvd k)
    exact h (he ▸ hp)
  · rintro ⟨hkn, hp⟩
    refine ⟨hp.two_le, hkn, fun q _ hq hd => ?_⟩
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · have := hq.two_le; omega
    · exact h

end PrimeCounting36141

namespace PrimeCounting36141

/-- Functional reference for the same count update, with immutable stage reads. -/
def stageCount : Nat → Nat → Nat
  | 0, v => v - 1
  | t+1, v =>
    let p := t+2
    if p.Prime ∧ p*p ≤ v then
      stageCount t v - (stageCount t (v/p) - stageCount t (p-1))
    else stageCount t v

theorem stageCount_spec (t v : Nat) :
    stageCount t v = (survivors (t+2) v).card := by
  induction t generalizing v with
  | zero =>
    have e : survivors 2 v = Finset.Icc 2 v := by
      ext k
      rw [mem_survivors, Finset.mem_Icc]
      constructor
      · exact fun h => ⟨h.1, h.2.1⟩
      · rintro ⟨h, h'⟩
        refine ⟨h, h', fun q hq hp _ => ?_⟩
        have := hp.two_le
        omega
    simp [stageCount, e, Nat.card_Icc]
  | succ t ih =>
    let p := t+2
    change (if p.Prime ∧ p*p ≤ v then stageCount t v - (stageCount t (v/p) - stageCount t (p-1)) else stageCount t v) = (survivors (p+1) v).card
    split
    · rename_i h
      rw [count_prime_stage h.1 h.2, ih, ih, ih]
    · rename_i h
      rw [ih]
      congr 1
      ext k
      rw [mem_survivors, mem_survivors]
      constructor
      · rintro ⟨hk, hv, hs⟩
        refine ⟨hk, hv, fun q hq hprime hd => ?_⟩
        by_cases hlt : q < p
        · exact hs q hlt hprime hd
        have he : q = p := by omega
        subst q
        by_contra hne
        have hnp : ¬ k.Prime := fun h => hne ((Nat.prime_dvd_prime_iff_eq hprime h).mp hd)
        have hm := Nat.minFac_prime (by omega : k ≠ 1)
        have hsquare := Nat.minFac_sq_le_self (by omega : 0 < k) hnp
        have hltfac : k.minFac < p := by
          by_contra! hg
          have hprod := Nat.mul_le_mul hg hg
          exact h ⟨hprime, by nlinarith [hprod]⟩
        exact hnp ((hs _ hltfac hm (Nat.minFac_dvd k)) ▸ hm)
      · rintro ⟨hk, hv, hs⟩
        exact ⟨hk, hv, fun q hq => hs q (by omega)⟩

theorem referenceSieve_correct (n : Nat) :
    stageCount (n.sqrt-1) n = Nat.primeCounting n := by
  cases n with
  | zero => decide
  | succ n =>
    have h : 1 ≤ (n+1).sqrt := Nat.le_sqrt.mpr (by simp)
    rw [stageCount_spec, show (n+1).sqrt-1+2 = (n+1).sqrt+1 by omega,
      terminal_count]

end PrimeCounting36141

namespace PrimeCounting36141

/-- Values after applying the current prime to one entry. -/
private def updateValue (old : Nat → Nat) (p v : Nat) :=
  old v - (old (v / p) - old (p - 1))

/-- During the ascending index loop, only indices below the cursor have
    received the new count. Index zero is unused. -/
private def largeReads (a : Array Nat) (old : Nat → Nat)
    (n p cursor : Nat) : Prop :=
  ∀ i, 0 < i → i ≤ n.sqrt →
    a[i]! = if i < cursor then updateValue old p (n / i) else old (n / i)

/-- During the descending value loop, entries above the cursor are new. -/
private def smallReads (a : Array Nat) (old : Nat → Nat)
    (root p cursor : Nat) : Prop :=
  ∀ v, v ≤ root →
    a[v]! = if cursor < v then updateValue old p v else old v

private theorem small_quotient_index {n j : Nat} (hj : n.sqrt < j) :
    n / j ≤ n.sqrt := by
  have hpos : 0 < j := by omega
  have hs := Nat.lt_succ_sqrt n
  have hm := Nat.mul_le_mul_left (n.sqrt + 1) (show n.sqrt + 1 ≤ j by omega)
  have h : n / j < n.sqrt + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr (by nlinarith)
  omega

/-- The two branches of the large-table lookup both return the old count. -/
private theorem large_lookup {n p i : Nat} {large small : Array Nat}
    {old : Nat → Nat} (hp : 2 ≤ p) (hi : 0 < i)
    (hl : largeReads large old n p i)
    (hs : ∀ v, v ≤ n.sqrt → small[v]! = old v) :
    (if i*p ≤ n.sqrt then large[i*p]! else small[n/(i*p)]!) =
      old ((n/i)/p) := by
  rw [quotientIndex]
  split
  · rename_i h
    have hgt : i < i*p := by nlinarith
    rw [hl _ (by omega) h, ite_eq_right (by omega)]
  · rename_i h
    exact hs _ (small_quotient_index (by omega))

/-- Updating the current large-table slot advances the invariant by one. -/
private theorem large_write {n p i : Nat} {large small : Array Nat}
    {old : Nat → Nat} (hp : 2 ≤ p) (hi : 0 < i) (hir : i ≤ n.sqrt)
    (hlen : n.sqrt < large.size) (hl : largeReads large old n p i)
    (hs : ∀ v, v ≤ n.sqrt → small[v]! = old v) :
    largeReads (large.set! i (large[i]! -
      ((if i*p ≤ n.sqrt then large[i*p]! else small[n/(i*p)]!) - old (p-1))))
      old n p (i+1) := by
  rw [large_lookup hp hi hl hs, hl i hi hir, ite_eq_right (Nat.lt_irrefl i)]
  intro j hj hjr
  have hi' : i < large.size := by omega
  have hj' : j < large.size := by omega
  by_cases he : j = i
  · subst j
    simp [Array.set!, Array.setIfInBounds, hi', updateValue]
  · have hiff : j < i+1 ↔ j < i := by omega
    have hread := hl j hj hjr
    simpa [Array.set!, Array.setIfInBounds, hi', hj', he, Ne.symm he, hiff]
      using hread

/-- A descending write reads the cofactor below the cursor, then advances
    the boundary between old and new entries. -/
private theorem small_write {root p v : Nat} {a : Array Nat}
    {old : Nat → Nat} (hp : 2 ≤ p) (hv : 0 < v) (hr : v ≤ root)
    (hlen : root < a.size) (hs : smallReads a old root p v) :
    smallReads (a.set! v (a[v]! - (a[v/p]! - old (p-1)))) old root p (v-1) := by
  have hd : v/p < v := Nat.div_lt_self hv (by omega)
  rw [hs v hr, ite_eq_right (Nat.lt_irrefl v), hs (v/p) (by omega), ite_eq_right (by omega)]
  intro j hj
  have hv' : v < a.size := by omega
  have hj' : j < a.size := by omega
  by_cases he : j = v
  · subst j
    have h : v-1 < v := by omega
    simp [Array.set!, Array.setIfInBounds, hv', updateValue, h]
  · have hiff : v-1 < j ↔ v < j := by omega
    have hread := hs j hj
    simpa [Array.set!, Array.setIfInBounds, hv', hj', he, Ne.symm he, hiff]
      using hread

end PrimeCounting36141

namespace PrimeCounting36141

private theorem survives_self_iff {p : Nat} (hp : 2 ≤ p) :
    Survives p p ↔ p.Prime := by
  constructor
  · intro h
    have hprime := Nat.minFac_prime (by omega : p ≠ 1)
    have hle := Nat.minFac_le (by omega : 0 < p)
    by_cases he : p.minFac = p
    · rwa [he] at hprime
    · exact False.elim (he (h _ (by omega) hprime (Nat.minFac_dvd p)))
  · intro h q _ hq hd
    exact (Nat.prime_dvd_prime_iff_eq hq h).mp hd

theorem table_prime_test {p : Nat} {small : Array Nat} (hp : 2 ≤ p)
    (reads : ∀ v, v ≤ p → small[v]! = (survivors p v).card) :
    (small[p]! != small[p-1]!) = true ↔ p.Prime := by
  classical
  rw [reads p (by omega), reads (p-1) (by omega)]
  have absent : p ∉ survivors p (p-1) :=
    fun h => by have := (mem_survivors.mp h).2.1; omega
  by_cases h : p.Prime
  · have hs := (survives_self_iff hp).mpr h
    have eq : survivors p p = insert p (survivors p (p-1)) := by
      ext k
      simp only [mem_survivors, Finset.mem_insert]
      by_cases e : k = p
      · subst k; simp [hp, hs]
      · constructor
        · rintro ⟨a,b,c⟩; exact Or.inr ⟨a, by omega, c⟩
        · rintro (rfl | ⟨a,b,c⟩)
          · contradiction
          · exact ⟨a, by omega, c⟩
    simp [eq, Finset.card_insert_of_notMem absent, h]
  · have eq : survivors p p = survivors p (p-1) := by
      ext k
      simp only [mem_survivors]
      constructor
      · rintro ⟨a,b,c⟩
        have ne : k ≠ p := fun e => h ((survives_self_iff hp).mp (e ▸ c))
        exact ⟨a, by omega, c⟩
      · rintro ⟨a,b,c⟩; exact ⟨a, by omega, c⟩
    simp [eq, h]

private theorem large_loop {n p : Nat} {s a : Array Nat} {old : Nat → Nat}
    (hp : 2 ≤ p) (size : n.sqrt < a.size)
    (hl : largeReads a old n p 1)
    (hs : ∀ v, v ≤ n.sqrt → s[v]! = old v) (k : Nat) (hk : k ≤ n.sqrt) :
    let out := runUpdates (largeStep n p (old (p-1)) s) a k
    n.sqrt < out.size ∧ largeReads out old n p (k+1) := by
  induction k with
  | zero => exact ⟨size, hl⟩
  | succ k ih =>
    obtain ⟨hlen, hread⟩ := ih (by omega)
    constructor
    · simpa [runUpdates, largeStep, Array.set!, Array.setIfInBounds,
        show k+1 < (runUpdates (largeStep n p (old (p-1)) s) a k).size by omega]
        using hlen
    · exact large_write hp (by omega) hk hlen hread hs

private theorem small_loop {root p : Nat} {a : Array Nat} {old : Nat → Nat}
    (hp : 2 ≤ p) (size : root < a.size) (hs : smallReads a old root p root)
    (k : Nat) (hk : k ≤ root) :
    let out := runUpdates (smallStep root p (old (p-1))) a k
    root < out.size ∧ smallReads out old root p (root-k) := by
  induction k with
  | zero => exact ⟨size, hs⟩
  | succ k ih =>
    obtain ⟨hlen, hread⟩ := ih (by omega)
    constructor
    · simpa [runUpdates, smallStep, Array.set!, Array.setIfInBounds,
        show root-k < (runUpdates (smallStep root p (old (p-1))) a k).size by omega]
        using hlen
    · simpa only [runUpdates, smallStep, Nat.sub_sub] using
        (small_write hp (by omega : 0 < root-k) (Nat.sub_le _ _) hlen hread)

/-- Specialize both inductions to the exact iteration counts in quotientSieve,
    including the empty small-table loop when p squared exceeds the root. -/
private theorem stage_loops {n p : Nat} {s a : Array Nat} (hp : 2 ≤ p)
    (hpr : p ≤ n.sqrt) (ha : n.sqrt < a.size) (hz : n.sqrt < s.size)
    (hs : ∀ v, v ≤ n.sqrt → s[v]! = (survivors p v).card)
    (hl : ∀ i, 0 < i → i ≤ n.sqrt → a[i]! = (survivors p (n/i)).card) :
    let old := fun v => (survivors p v).card
    let base := s[p-1]!
    let l := min n.sqrt (n/(p*p))
    let k := n.sqrt+1-p*p
    ((s[p]! != base) = true ↔ p.Prime) ∧
    largeReads (runUpdates (largeStep n p base s) a l) old n p (l+1) ∧
    smallReads (runUpdates (smallStep n.sqrt p base) s k) old n.sqrt p (n.sqrt-k) := by
  dsimp only
  constructor
  · exact table_prime_test hp (fun v hv => hs v (by omega))
  rw [hs (p-1) (by omega)]
  constructor
  · apply (large_loop hp ha ?_ hs _ (min_le_left _ _)).2
    intro i hi hir
    simpa [show ¬ i < 1 by omega] using hl i hi hir
  · have hsq : 1 ≤ p*p := by nlinarith
    apply (small_loop (old := fun v => (survivors p v).card) hp hz ?_ (n.sqrt+1-p*p) (by omega)).2
    intro v hv
    simpa [Nat.not_lt.mpr hv] using hs v hv

end PrimeCounting36141

namespace PrimeCounting36141

private structure Represents (n t : Nat) (a : Tables) : Prop where
  smallSize : n.sqrt < a.small.size
  largeSize : n.sqrt < a.large.size
  smallAt : ∀ v, v ≤ n.sqrt → a.small[v]! = stageCount t v
  largeAt : ∀ i, 0 < i → i ≤ n.sqrt → a.large[i]! = stageCount t (n/i)

private theorem initial_spec (n : Nat) : Represents n 0 (initial n) := by
  constructor
  · simp [initial]
  · simp [initial]
  · intro v hv
    simp [initial, stageCount, getElem!_pos, Nat.lt_succ_of_le hv]
  · intro i _ hi
    simp [initial, stageCount, getElem!_pos, Nat.lt_succ_of_le hi]

private theorem writes_size (step : Nat → Array Nat → Array Nat)
    (pres : ∀ k a, (step k a).size = a.size) (a : Array Nat) (k : Nat) :
    (runUpdates step a k).size = a.size := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [runUpdates, pres] using ih

private theorem advance_spec {n t : Nat} {a : Tables}
    (hr : t+2 ≤ n.sqrt) (h : Represents n t a) :
    Represents n (t+1) (advance n (t+2) a) := by
  let p := t+2
  have hp : 2 ≤ p := by dsimp [p]; omega
  have hs (v) (hv : v ≤ n.sqrt) : a.small[v]! = (survivors p v).card :=
    (h.smallAt v hv).trans (stageCount_spec t v)
  have hl (i) (hi : 0 < i) (hir : i ≤ n.sqrt) :
      a.large[i]! = (survivors p (n/i)).card :=
    (h.largeAt i hi hir).trans (stageCount_spec t (n/i))
  obtain ⟨guard, lg, sm⟩ := stage_loops hp hr h.largeSize h.smallSize hs hl
  have counts : (fun v => (survivors p v).card) = stageCount t :=
    funext fun v => (stageCount_spec t v).symm
  rw [counts] at lg sm
  change Represents n (t+1) (advance n p a)
  dsimp only [advance]
  split
  · rename_i enabled
    have prime := guard.mp enabled
    constructor
    · change n.sqrt < (runUpdates (smallStep _ _ _) _ _).size
      rw [writes_size]
      · exact h.smallSize
      · intro k arr
        simp [smallStep, Array.set!, Array.setIfInBounds]; split <;> simp
    · change n.sqrt < (runUpdates (largeStep _ _ _ _) _ _).size
      rw [writes_size]
      · exact h.largeSize
      · intro k arr
        simp [largeStep, Array.set!, Array.setIfInBounds]; split <;> simp
    · intro v hv
      have hh := sm v hv
      have sq : 0 < p*p := Nat.mul_pos (by omega) (by omega)
      have cond : n.sqrt-(n.sqrt+1-p*p) < v ↔ p*p ≤ v := by omega
      simpa only [cond, updateValue, stageCount, prime,
        true_and, p] using hh
    · intro i hi hir
      have hh := lg i hi hir
      have hpp : 0 < p*p := Nat.mul_pos (by omega) (by omega)
      have cond : i < min n.sqrt (n/(p*p))+1 ↔ p*p ≤ n/i := by
        rw [Nat.lt_succ_iff, le_min_iff, Nat.le_div_iff_mul_le hpp,
          Nat.le_div_iff_mul_le hi]
        simp [hir, Nat.mul_comm]
      simpa only [cond, updateValue, stageCount, prime,
        true_and, p] using hh
  · rename_i disabled
    have np : ¬ (t+2).Prime := fun hpr => disabled (guard.mpr hpr)
    exact ⟨h.smallSize, h.largeSize,
      fun v hv => by simpa only [stageCount, np, false_and, ite_false] using h.smallAt v hv,
      fun i hi hir => by simpa only [stageCount, np, false_and, ite_false] using h.largeAt i hi hir⟩

private theorem stages_spec (n t : Nat) (ht : t ≤ n.sqrt-1) :
    Represents n t (stages n t) := by
  induction t with
  | zero => exact initial_spec n
  | succ t ih => exact advance_spec (by omega) (ih (by omega))

theorem quotientSieve_correct (n : Nat) : quotientSieve n = Nat.primeCounting n := by
  by_cases hn : n < 2
  · interval_cases n <;> decide
  · have hr : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by simp; omega)
    have h := (stages_spec n (n.sqrt-1) le_rfl).largeAt 1 (by decide) hr
    simpa [quotientSieve, hn] using h.trans (by simpa using referenceSieve_correct n)

end PrimeCounting36141

namespace PrimeCounting36141

private def resume (n start : Nat) (a : Tables) : Nat → Tables
  | 0 => a
  | k+1 => advance n (start+k+2) (resume n start a k)

private theorem splitStages (n start k : Nat) :
    stages n (start+k) = resume n start (stages n start) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, stages, resume]
    exact congrArg (advance n (start+k+2)) ih

private def checkpoint : Tables := ⟨#[0,0,1,2,2,3,3,4,4,4,4,5,5,6,6,6,6,7,7,8,8,8,8,9,9,9,9,9,9,10,10,11,11,11,11,11,11,12,12,12,12,13,13,14,14,14,14,15,15,15,15,15,15,16,16,16,16,16,16,17,17,18,18,18,18,18,18,19,19,19,19,20,20,21,21,21,21,21,21,22,22,22,22,23,23,23,23,23,23,24,24,24,24,24,24,24,24,25,25,25,25,26,26,27,27,27,27,28,28,29,29,29,29,30,30,30,30,30,30,30,30,30,30,30,30,30,30,31,31,31,31,32,32,32,32,32,32,33,33,34,34,34,34,34,34,34,34,34,34,35,35,36,36,36,36,36,36,37,37,37,37,37,37,38,38,38,38,39,39,39,39,39,39,40,40,40,40,40,40,41,41,42,42,42,42,42,42,42,42,42,42,43,43,44,44,44,44,45,45,46,46,46,46,46,46,46,46,46,46,46,46,47,47,47,47,47,47,47,47,47,47,47,47,48,48,48,48,49,49,50,50,50,50,51,51,51,51,51,51,52,52,53,53,53,53,53,53,53,53,53,53,54,54,54,54,54,54,55,55,55,55,55,55,56,56,56,56,56,56,57,57,58,58,58,58,58,58,59,59,59,59,60,60,61,61,61,61,61,61,61,61,61,61,62,62,62,62,62,62,62,62,62,62,62,62,62,62,63,63,63,63,64,64,65,65,65,65],#[0,15315,7664,5109,3832,3062,2553,2180,1910,1698,1527,1385,1271,1173,1090,1015,952,898,844,801,762,728,693,665,636,610,587,566,546,524,509,492,478,465,454,441,429,416,403,395,385,377,367,359,351,344,337,329,324,319,312,305,300,296,290,286,282,278,273,268,264,262,257,252,248,244,241,238,233,230,226,223,222,220,217,217,214,211,207,205,204,202,199,197,195,193,191,189,189,188,186,184,180,180,179,177,175,172,171,169,168,166,165,163,162,161,160,158,157,156,155,154,154,153,151,150,149,147,146,146,145,143,141,141,139,139,138,138,137,137,136,135,134,133,132,131,130,129,128,128,127,127,126,125,125,124,124,123,122,121,121,121,119,119,118,117,116,115,115,114,114,114,113,112,111,110,110,108,108,107,107,106,106,106,105,105,103,103,102,102,101,101,101,100,100,99,99,99,99,99,99,99,97,97,97,97,97,96,96,95,95,94,94,94,93,93,92,92,92,91,91,91,91,91,91,90,89,88,88,87,87,87,87,86,86,86,85,85,84,84,84,83,83,82,82,82,82,82,81,80,80,80,80,80,80,79,79,79,79,79,78,78,77,77,77,77,77,77,76,76,76,76,75,75,74,74,74,74,74,73,73,73,73,72,72,72,72,72,72,71,71,71,71,71,70,70,70,69,69,68,68,68,68,68,68,68,68,67,67,67,67,67,67,66,66,66,66,66,66,66,66,66,66,66,66,66,65]⟩


private def expectedS : Array Nat := #[51053,51052,51052,51051,51051,51050,51050,51049,51049,51048,51048,51047,51047,51046,51046,51045,51045,51044,51044,51043,51043,51042,51042,51041,51041,51040,51040,51039,51039,51038,51038,51037]

private def expectedL : Array Nat := #[5212789627,2606394813,1737596542,1303197407,1042557925,868798271,744684232,651598703,579198847,521278963,473889966,434399136,400983817,372342116,347519308,325799352,306634684,289599424,274357349,260639481,248228077,236944983,226643027,217199568,208511585,200491909,193066282,186171058,179751366,173759654,168154504,162899676]


private theorem bound : 102105 ≤ (10425579253 : Nat).sqrt :=
  Nat.le_sqrt.mpr (by decide)

private theorem entriesS : ∀ k : Fin 32, stageCount 1 (102105-k.val) = expectedS[k.val]! := by
  decide +kernel

private theorem entriesL : ∀ k : Fin 32, stageCount 1 (10425579253/(k.val+1)) = expectedL[k.val]! := by
  decide +kernel

theorem targetSmallPrefix (k : Fin 32) :
    (stages 10425579253 1).small[102105-k.val]! = expectedS[k.val]! := by
  have h := stages_spec 10425579253 1 (by have := bound; omega)
  exact (h.smallAt _ (by have := bound; omega)).trans (entriesS k)

theorem targetLargePrefix (k : Fin 32) :
    (stages 10425579253 1).large[k.val+1]! = expectedL[k.val]! := by
  have h := stages_spec 10425579253 1 (by have := bound; omega)
  have hk := k.isLt
  exact (h.largeAt _ (by omega) (by have := bound; omega)).trans (entriesL k)

#print axioms targetSmallPrefix
#print axioms targetLargePrefix
end PrimeCounting36141

namespace PrimeCounting36141
private def input31 (i : Fin 32) : Nat := 10425579253/(i.val+1)
private def before31 : Array Nat := #[1646691300,823345654,548897106,411672832,329338271,274448565,235241620,205836423,182965705,164669136,149699216,137224282,126668574,117620819,109779426,102918218,96864215,91482857,86667969,82334572,78413886,74849610,71595283,68612140,65867659,63334288,60988571,58810413,56782469,54889716,53119081,51459110]
private def cofactor31 : Array Nat := #[53119081,26559549,17706367,13279778,10623826,8853182,7588450,6639889,5902130,5311913,4829021,4426605,4086090,3794228,3541282,3319950,3124664,2951076,2795757,2655965,2529493,2414512,2309538,2213301,2124780,2043051,1967384,1897123,1831701,1770653,1713532,1659985]
private def after31 : Array Nat := #[1593572229,796786115,531190749,398393064,318714455,265595393,227653180,199196544,177063585,159357233,144870205,132797687,122582494,113826601,106238154,99598278,93739561,88531791,83872222,79678617,75884403,72435108,69285755,66398849,63742889,61291247,59021197,56913300,54950778,53119073,51405559,49799135]

set_option maxHeartbeats 4000000 in
private theorem inputs31 : ∀ i : Fin 32,
    stageCount 29 (input31 i) = before31[i.val]! ∧
    stageCount 29 (input31 i / 31) = cofactor31[i.val]! := by
  decide +kernel

private theorem base31 : stageCount 29 30 = 10 := by decide +kernel
private theorem arithmetic31 : ∀ i : Fin 32,
    before31[i.val]! - (cofactor31[i.val]! - 10) = after31[i.val]! := by
  decide +kernel
private theorem guard31 : ∀ i : Fin 32, 31*31 ≤ input31 i := by
  decide +kernel

private theorem stepForPrime (t v : Nat)
    (h : (t+2).Prime ∧ (t+2)*(t+2) ≤ v) :
    stageCount (t+1) v =
      stageCount t v - (stageCount t (v/(t+2)) - stageCount t (t+2-1)) := by
  rw [stageCount, ite_eq_left h]

set_option maxHeartbeats 4000000 in
theorem dependencyBlock31 (i : Fin 32) : stageCount 30 (input31 i) = after31[i.val]! := by
  have h := stepForPrime 29 (input31 i) ⟨by decide, guard31 i⟩
  exact h.trans ((congrArg₂ Nat.sub (inputs31 i).1
    (congrArg₂ Nat.sub (inputs31 i).2 base31)).trans (arithmetic31 i))

#print axioms dependencyBlock31
end PrimeCounting36141
