import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ZetaValues

/-!
# Proof of `PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H1`

Uses Euler's even-zeta evaluation `hasSum_zeta_nat` to show that `bernoulli (2 * k) ≠ 0` for
every `k ≥ 2`, whence the numerator of `|4 * bernoulli (2 * k) / k|` is at least `1`, and
`2^(2k - 2) ≥ 4`, `2^(2k - 1) - 1 ≥ 7` yield `|bP_{4k}| ≥ 28` and `|bP_{4k}| / 2 + 1 ≥ 15`.
-/

open scoped Nat

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H1_R1_H1_R1.H1 := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hsum := hasSum_zeta_nat hk0
  have hge1 : (1 : ℝ) ≤
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) := by
    have h1 := le_hasSum hsum 1 (fun _ _ => by positivity)
    simpa using h1
  have hbnz : bernoulli (2 * k) ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero, mul_zero, zero_div] at hge1
    linarith
  have hqne : |4 * bernoulli (2 * k) / (k : ℚ)| ≠ 0 :=
    abs_ne_zero.mpr (div_ne_zero (mul_ne_zero (by norm_num) hbnz) (by exact_mod_cast hk0))
  have hnum_pos : 1 ≤ (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs :=
    Nat.succ_le_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hqne))
  have hpow1 : 4 ≤ 2 ^ (2 * k - 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : 7 ≤ 2 ^ (2 * k - 1) - 1 := by
    have h8 : 8 ≤ 2 ^ (2 * k - 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hprod1 : 28 ≤ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) := by nlinarith
  have hprod : 28 ≤ 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) *
      (|4 * bernoulli (2 * k) / (k : ℚ)|).num.natAbs :=
    hprod1.trans (Nat.le_mul_of_pos_right _ hnum_pos)
  omega
