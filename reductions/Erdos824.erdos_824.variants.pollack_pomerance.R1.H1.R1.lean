import OMAReductions.R_Erdos824_erdos_824_variants_pollack_pomerance_R1
import Mathlib

-- Reduction of Erdos824.erdos_824.variants.pollack_pomerance.R1.H1
-- Credit: @kingsznhone
-- Relaxes the prime-reservoir condition to Pollack-Pomerance polylogarithmic loss plus log absorption.

open Filter Finset
namespace OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R1_H1_R1

def H1 : Prop :=
  ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in atTop,
    c * (y : ℝ) ^ 13 / (Real.log (y : ℝ)) ^ k ≤
      (((Finset.Icc 1 (y ^ 13)).filter fun p : ℕ =>
        p.Prime ∧ ∀ q ∈ (p + 1).primeFactors, q ≤ y ^ 4).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, ∀ c : ℝ, 0 < c → ∀ᶠ y : ℕ in atTop,
    (Real.log (y : ℝ)) ^ k ≤ c * (y : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R1.H1 := by
  intro hcount hlog
  obtain ⟨k, c, hc, hcount⟩ := hcount
  filter_upwards [hcount, hlog (k * 10) (c ^ 10) (pow_pos hc 10),
    eventually_ge_atTop (2 : ℕ)] with y hy hsmall hyge
  let sP : Finset ℕ := (Finset.Icc 1 (y ^ 13)).filter fun p : ℕ =>
    p.Prime ∧ ∀ q ∈ (p + 1).primeFactors, q ≤ y ^ 4
  refine ⟨sP, ?_, ?_⟩
  · have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hyone : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
    have hy' : c * (y : ℝ) ^ 13 / (Real.log (y : ℝ)) ^ k ≤ (sP.card : ℝ) := hy
    have hmul := (div_le_iff₀ (pow_pos (Real.log_pos hyone) k)).mp hy'
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ c * (y : ℝ) ^ 13) hmul 10
    have hp' : c ^ 10 * (y : ℝ) ^ 130 ≤
        ((sP.card : ℝ) ^ 10) * (Real.log (y : ℝ)) ^ (k * 10) := by
      simpa only [mul_pow, ← pow_mul] using hp
    have hm := mul_le_mul_of_nonneg_left hsmall
      (pow_nonneg (Nat.cast_nonneg sP.card) 10)
    have hfinal : (c ^ 10 * (y : ℝ)) * (y : ℝ) ^ 129 ≤
        (c ^ 10 * (y : ℝ)) * (sP.card : ℝ) ^ 10 := by
      calc
        _ = c ^ 10 * (y : ℝ) ^ 130 := by ring
        _ ≤ _ := hp'
        _ ≤ _ := hm
        _ = _ := by ring
    have hout := (mul_le_mul_iff_right₀ (mul_pos (pow_pos hc 10) hypos)).mp hfinal
    exact_mod_cast hout
  · intro p hp
    obtain ⟨hpI, hpp, hs⟩ := Finset.mem_filter.mp hp
    exact ⟨hpp, (Finset.mem_Icc.mp hpI).2, hs⟩

end OMA.R_Erdos824_erdos_824_variants_pollack_pomerance_R1_H1_R1
