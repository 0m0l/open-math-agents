import OMAStatements.S_mo_458327
import Mathlib

open OMA.S_mo_458327

namespace OMA.P_mo_458327

def Good (p : IntPoly) (s : Nat) (b c : Int) : Prop :=
  p 0 = 1 ∧ (∀ k > s, p k = 0) ∧ p s = b ∧ p (s-1) = -b*c

def cnt (a : Nat) : Int := if a = 1 then 1 else 0

lemma first (a : Nat) (ha : 0 < a) :
    Good (polyMulOneMinus polyOne a) a (-1) (cnt a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [polyMulOneMinus, polyOne, ha]
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    have hka : k-a ≠ 0 := by omega
    simp [polyMulOneMinus, polyOne, show ¬ k < a by omega, hk0, hka]
  · simp [polyMulOneMinus, polyOne, show a ≠ 0 by omega]
  · have h : a-1 < a := by omega
    by_cases h1 : a = 1
    · subst a
      norm_num [polyMulOneMinus, polyOne, cnt]
    · simp [polyMulOneMinus, polyOne, cnt, h, h1, show a-1 ≠ 0 by omega]

lemma step (p : IntPoly) (s a : Nat) (b c : Int)
    (hs : 0 < s) (ha : 0 < a) (h : Good p s b c) :
    Good (polyMulOneMinus p a) (s+a) (-b) (c+cnt a) := by
  obtain ⟨h0, hhi, ht, hn⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [polyMulOneMinus, ha, h0]
  · intro k hk
    rw [polyMulOneMinus, if_neg (by omega), hhi k (by omega), hhi (k-a) (by omega)]
    ring
  · rw [polyMulOneMinus, if_neg (by omega), hhi (s+a) (by omega),
      show s+a-a = s by omega, ht]
    ring
  · rw [polyMulOneMinus, if_neg (by omega), show s+a-1-a = s-1 by omega, hn]
    by_cases h1 : a = 1
    · subst a
      rw [show s+1-1 = s by omega, ht]
      simp [cnt]
      ring
    · rw [hhi (s+a-1) (by omega)]
      simp [cnt, h1]

lemma denom (a : Fin 5 → Nat) (ha : ∀ i, a i >= 1) :
    Good (weightDenom a) (weightSum a) (-1) (countWeightOne a : Int) := by
  have h0 := first (a 0) (ha 0)
  have h1 := step _ _ (a 1) _ _ (ha 0) (ha 1) h0
  have h2 := step _ _ (a 2) _ _ (by have := ha 0; omega) (ha 2) h1
  have h3 := step _ _ (a 3) _ _ (by have := ha 0; omega) (ha 3) h2
  have h4 := step _ _ (a 4) _ _ (by have := ha 0; omega) (ha 4) h3
  simpa [weightDenom, weightSum, countWeightOne, cnt, Nat.cast_ite] using h4

lemma rem (a : Fin 5 → Nat) (ha : ∀ i, a i >= 1) :
    weightDenom a 0 = 1 ∧
    (∀ k : Nat, k >= weightSum a → remainderNum a k = 0) ∧
    remainderNum a 0 = 1 - (countWeightOne a : Int) := by
  obtain ⟨h0, hhi, ht, hn⟩ := denom a ha
  have hs : 0 < weightSum a := by
    unfold weightSum
    have := ha 0
    omega
  refine ⟨h0, ?_, ?_⟩
  · intro k hk
    unfold remainderNum oneMinusXPow polyMulXPlusC
    rw [if_neg (by omega : k ≠ 0), if_neg (by omega : k ≠ 0)]
    by_cases he : k = weightSum a
    · subst k
      rw [if_neg (by omega), hn, ht]
      ring
    · by_cases he' : k = weightSum a + 1
      · subst k
        rw [if_pos rfl, show weightSum a+1-1 = weightSum a by omega, ht,
          hhi _ (by omega)]
        ring
      · rw [if_neg he', hhi k (by omega), hhi (k-1) (by omega)]
        ring
  · simp [remainderNum, oneMinusXPow, polyMulXPlusC, h0]

lemma chiBound (d : Nat) (hd : d >= 6) : p4HypersurfaceChi d <= -4 := by
  unfold p4HypersurfaceChi choose4
  have h : (5 : Int) ≤ ((d-1 : Nat) : Int) := by omega
  have hp : (120 : Int) ≤ ((d-1 : Nat) : Int) * (((d-1 : Nat) : Int)-1) *
      (((d-1 : Nat) : Int)-2) * (((d-1 : Nat) : Int)-3) := by
    calc
      (120 : Int) = 5*4*3*2 := by norm_num
      _ ≤ _ := by
        have h1 : 0 ≤ ((d-1 : Nat) : Int)-1 := by omega
        have h2 : 0 ≤ ((d-1 : Nat) : Int)-2 := by omega
        have h3 : 0 ≤ ((d-1 : Nat) : Int)-3 := by omega
        gcongr <;> first | positivity | omega
  omega

end OMA.P_mo_458327

open OMA.P_mo_458327

theorem OMA.solution : type_of% @OMA.S_mo_458327.main := by
  refine ⟨?_, ⟨?_, chiBound⟩, rem, ?_⟩
  · intro h01 h02 hh
    subst h01
    simp [surfaceChi]
    omega
  · norm_num [p4HypersurfaceChi, choose4]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsWellFormedWeights
      decide
    · decide
    · intro i
      fin_cases i <;> decide
    · intro x hx i
      rcases hx with ⟨h0,h1,h2,h3,h4⟩
      fin_cases i <;> simp_all
    · constructor
      · decide
      · intro k hk hk'
        interval_cases k <;> decide
    · constructor
      · decide
      · intro k hk hk'
        interval_cases k <;> decide
    · decide
    · decide
