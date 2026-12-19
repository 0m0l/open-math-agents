import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ZetaValues

-- Step PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1
-- Credit: @yidakra

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1.H1 := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have h1 := le_hasSum (hasSum_zeta_nat hk0) 1 (fun _ _ => by positivity)
  have hb : bernoulli (2 * k) ≠ 0 := fun h0 => by simp [h0] at h1; linarith
  have hn : 1 ≤ (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs :=
    Int.natAbs_pos.2 (Rat.num_ne_zero.2 (by simp [hb, hk0]))
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ 2 * k - 2))
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right two_pos (by omega : 3 ≤ 2 * k - 1)) 1)) hn
  omega
