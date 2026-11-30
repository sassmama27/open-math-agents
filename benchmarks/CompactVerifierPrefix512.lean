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
  .skip 0 1,
  .initial 2857,
  .initial 1428,
  .update 1 0 31,
  .initial 952,
  .initial 476,
  .update 1 0 34,
  .update 3 0 29,
  .skip 0 1,
  .update 8 0 18,
  .skip 0 1,
  .initial 6,
  .initial 3,
  .update 1 0 41,
  .skip 0 4,
  .update 22 4 0,
  .skip 0 3,
  .initial 9090,
  .initial 4545,
  .update 1 0 47,
  .initial 3030,
  .initial 1515,
  .update 1 0 50,
  .update 3 0 45,
  .skip 0 1,
  .initial 1818,
  .initial 909,
  .update 1 0 55,
  .initial 606,
  .initial 303,
  .update 1 0 58,
  .update 3 0 53,
  .skip 0 1,
  .update 8 0 42,
  .skip 0 1,
  .initial 1298,
  .initial 649,
  .update 1 0 65,
  .initial 432,
  .initial 216,
  .update 1 0 68,
  .update 3 0 63,
  .skip 0 1,
  .initial 259,
  .initial 129,
  .update 1 0 73,
  .initial 86,
  .initial 43,
  .update 1 0 76,
  .update 3 0 71,
  .skip 0 1,
  .update 8 0 60,
  .skip 0 1,
  .update 18 0 38,
  .skip 0 3,
  .initial 10,
  .initial 5,
  .update 1 0 85,
  .skip 45 1,
  .update 1 0 81,
  .skip 0 7,
  .update 44 6 0,
  .skip 0 1,
  .initial 7692,
  .initial 3846,
  .update 1 0 93,
  .initial 2564,
  .initial 1282,
  .update 1 0 96,
  .update 3 0 91,
  .skip 0 1,
  .initial 1538,
  .initial 769,
  .update 1 0 101,
  .initial 512,
  .initial 256,
  .update 1 0 104,
  .update 3 0 99,
  .skip 0 1,
  .update 8 0 88,
  .skip 0 1,
  .initial 1098,
  .initial 549,
  .update 1 0 111,
  .initial 366,
  .initial 183,
  .update 1 0 114,
  .update 3 0 109,
  .skip 0 1,
  .initial 219,
  .initial 109,
  .update 1 0 119,
  .initial 73,
  .initial 36,
  .update 1 0 122,
  .update 3 0 117,
  .skip 0 1,
  .update 8 0 106,
  .skip 0 1,
  .update 18 0 84,
  .skip 0 3,
  .initial 699,
  .initial 349,
  .update 1 0 131,
  .initial 233,
  .initial 116,
  .update 1 0 134,
  .update 3 0 129,
  .skip 0 1,
  .initial 139,
  .initial 69,
  .update 1 0 139,
  .initial 46,
  .initial 23,
  .update 1 0 142,
  .update 3 0 137,
  .skip 0 1,
  .update 8 0 126,
  .skip 0 1,
  .initial 99,
  .initial 49,
  .update 1 0 149,
  .initial 33,
  .initial 16,
  .update 1 0 152,
  .update 3 0 147,
  .skip 0 1,
  .initial 19,
  .initial 9,
  .update 1 0 157,
  .update 0 116 152,
  .skip 0 1,
  .update 5 0 141,
  .skip 0 1,
  .update 15 0 119,
  .skip 0 3,
  .update 35 0 75,
  .skip 0 1,
  .initial 12,
  .update 0 127 167,
  .update 0 150 162,
  .skip 0 9,
  .update 79 4 0,
  .skip 0 3,
  .initial 5882,
  .initial 2941,
  .update 1 0 174,
  .initial 1960,
  .initial 980,
  .update 1 0 177,
  .update 3 0 172,
  .skip 0 1,
  .initial 1176,
  .initial 588,
  .update 1 0 182,
  .initial 392,
  .initial 196,
  .update 1 0 185,
  .update 3 0 180,
  .skip 0 1,
  .update 8 0 169,
  .skip 0 1,
  .initial 840,
  .initial 420,
  .update 1 0 192,
  .initial 280,
  .initial 140,
  .update 1 0 195,
  .update 3 0 190,
  .skip 0 1,
  .initial 168,
  .initial 84,
  .update 1 0 200,
  .initial 56,
  .initial 28,
  .update 1 0 203,
  .update 3 0 198,
  .skip 0 1,
  .update 8 0 187,
  .skip 0 1,
  .update 18 0 165,
  .skip 0 3,
  .initial 534,
  .initial 267,
  .update 1 0 212,
  .initial 178,
  .initial 89,
  .update 1 0 215,
  .update 3 0 210,
  .skip 0 1,
  .initial 106,
  .initial 53,
  .update 1 0 220,
  .initial 35,
  .initial 17,
  .update 1 0 223,
  .update 3 0 218,
  .skip 0 1,
  .update 8 0 207,
  .skip 0 1,
  .initial 76,
  .initial 38,
  .update 1 0 230,
  .initial 25,
  .update 0 65 232,
  .update 2 0 227,
  .skip 0 1,
  .initial 15,
  .initial 7,
  .update 1 0 237,
  .update 153 233 238,
  .update 1 0 233,
  .skip 0 1,
  .update 6 0 222,
  .skip 0 1,
  .update 15 0 200,
  .skip 0 3,
  .update 35 0 156,
  .skip 0 1,
  .initial 452,
  .initial 226,
  .update 1 0 249,
  .initial 150,
  .initial 75,
  .update 1 0 252,
  .update 3 0 247,
  .skip 0 1,
  .initial 90,
  .initial 45,
  .update 1 0 257,
  .initial 30,
  .update 0 23 259,
  .update 2 0 254,
  .skip 0 1,
  .update 7 0 243,
  .skip 0 1,
  .initial 64,
  .initial 32,
  .update 1 0 266,
  .initial 21,
  .update 0 184 268,
  .update 2 0 263,
  .skip 0 1,
  .skip 102 1,
  .update 1 0 253,
  .skip 0 1,
  .update 10 0 231,
  .skip 0 3,
  .initial 41,
  .initial 20,
  .update 1 0 278,
  .initial 13,
  .update 0 240 280,
  .update 2 0 275,
  .skip 0 1,
  .initial 8,
  .update 0 267 284,
  .skip 0 2,
  .update 3 0 267,
  .skip 0 5,
  .update 12 0 199,
  .skip 0 1,
  .update 43 0 120,
  .skip 0 3,
  .update 140 8 292,
  .update 0 54 287,
  .skip 0 13,
  .update 123 3 0,
  .skip 0 1,
  .initial 5263,
  .initial 2631,
  .update 1 0 299,
  .initial 1754,
  .initial 877,
  .update 1 0 302,
  .update 3 0 297,
  .skip 0 1,
  .initial 1052,
  .initial 526,
  .update 1 0 307,
  .initial 350,
  .initial 175,
  .update 1 0 310,
  .update 3 0 305,
  .skip 0 1,
  .update 8 0 294,
  .skip 0 1,
  .initial 751,
  .initial 375,
  .update 1 0 317,
  .initial 250,
  .initial 125,
  .update 1 0 320,
  .update 3 0 315,
  .skip 0 1,
  .initial 50,
  .update 0 92 324,
  .update 72 0 319,
  .skip 0 1,
  .update 4 0 308,
  .skip 0 1,
  .update 14 0 286,
  .skip 0 3,
  .initial 478,
  .initial 239,
  .update 1 0 333,
  .initial 159,
  .initial 79,
  .update 1 0 336,
  .update 3 0 331,
  .skip 0 1,
  .initial 95,
  .initial 47,
  .update 1 0 341,
  .initial 31,
  .update 0 107 343,
  .update 2 0 338,
  .skip 0 1,
  .update 7 0 327,
  .skip 0 1,
  .initial 68,
  .initial 34,
  .update 1 0 350,
  .initial 22,
  .initial 11,
  .update 1 0 353,
  .update 3 0 348,
  .skip 0 1,
  .update 75 338 350,
  .skip 0 1,
  .update 2 0 339,
  .skip 0 1,
  .update 12 0 317,
  .skip 0 3,
  .update 31 0 273,
  .skip 0 1,
  .initial 404,
  .initial 202,
  .update 1 0 366,
  .initial 134,
  .initial 67,
  .update 1 0 369,
  .update 3 0 364,
  .skip 0 1,
  .initial 80,
  .initial 40,
  .update 1 0 374,
  .initial 26,
  .update 0 96 376,
  .update 2 0 371,
  .skip 0 1,
  .update 7 0 360,
  .skip 0 1,
  .initial 57,
  .update 0 179 382,
  .update 0 225 377,
  .skip 0 1,
  .update 32 300 385,
  .update 0 299 380,
  .skip 0 1,
  .update 3 0 369,
  .skip 0 1,
  .update 9 0 347,
  .skip 0 3,
  .initial 18,
  .update 271 0 393,
  .update 0 226 388,
  .skip 0 1,
  .update 159 355 396,
  .skip 0 2,
  .update 2 0 379,
  .skip 0 5,
  .update 8 0 311,
  .skip 0 1,
  .update 38 0 232,
  .skip 0 3,
  .initial 309,
  .initial 154,
  .update 1 0 406,
  .initial 103,
  .initial 51,
  .update 1 0 409,
  .update 3 0 404,
  .skip 0 1,
  .initial 61,
  .update 0 154 413,
  .update 136 330 414,
  .update 1 0 409,
  .skip 0 1,
  .update 5 0 398,
  .skip 0 1,
  .initial 44,
  .update 0 68 420,
  .initial 14,
  .update 0 185 422,
  .update 2 0 417,
  .skip 0 1,
  .update 0 139 406,
  .skip 0 1,
  .update 8 0 384,
  .skip 0 3,
  .update 226 7 429,
  .update 273 413 430,
  .update 1 0 425,
  .skip 0 1,
  .skip 194 2,
  .update 1 0 415,
  .skip 0 5,
  .update 7 0 347,
  .skip 0 1,
  .update 296 85 438,
  .update 0 42 433,
  .skip 0 9,
  .update 3 0 271,
  .skip 0 3,
  .update 39 0 148,
  .skip 0 1,
  .update 52 288 445,
  .update 0 404 440,
  .skip 0 15,
  .update 151 3 0,
  .skip 0 3,
  .initial 4347,
  .initial 2173,
  .update 1 0 452,
  .initial 1449,
  .initial 724,
  .update 1 0 455,
  .update 3 0 450,
  .skip 0 1,
  .initial 869,
  .initial 434,
  .update 1 0 460,
  .initial 289,
  .initial 144,
  .update 1 0 463,
  .update 3 0 458,
  .skip 0 1,
  .update 8 0 447,
  .skip 0 1,
  .initial 621,
  .initial 310,
  .update 1 0 470,
  .initial 207,
  .update 0 64 472,
  .update 2 0 467,
  .skip 0 1,
  .initial 124,
  .initial 62,
  .update 1 0 477,
  .update 0 199 472,
  .skip 0 1,
  .update 5 0 461,
  .skip 0 1,
  .update 14 0 439,
  .skip 0 3,
  .initial 395,
  .initial 197,
  .update 1 0 486,
  .initial 131,
  .initial 65,
  .update 1 0 489,
  .update 3 0 484,
  .skip 0 1,
  .initial 39,
  .update 157 0 493,
  .update 0 117 488,
  .skip 0 1,
  .update 4 0 477,
  .skip 0 1,
  .update 294 52 492,
  .skip 0 1,
  .update 0 112 481,
  .skip 0 1,
  .update 4 0 459,
  .skip 0 3,
  .update 20 0 415,
  .skip 0 1,
  .initial 334,
  .initial 167,
  .update 1 0 508
]
set_option maxRecDepth 10000 in
private theorem checkedPrefix : verifyCounts ⟨1, 334, 167⟩ sample #[] = true := by
  decide +kernel

theorem compactPrefixResult : stageCount 1 334 = 167 :=
  verifySound _ _ #[] (by simp [ValidTable]) checkedPrefix

#print axioms compactPrefixResult
end PrimeCounting36141
