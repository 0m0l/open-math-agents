import OMAReductions.R_Erdos52_erdos_52_R3_H1_R1_H2_R1
import Mathlib

namespace Erdos52R3H1R1H2R1H1

open Finset
open scoped Pointwise

private theorem solve_H1 : OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1.H1 := by
  intro hcore ε hε hε_half
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := k + 3
  have hm3 : 3 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_lt : (1 : ℝ) / (m : ℝ) < ε := by
    have hle : (1 : ℝ) / (m : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
      exact_mod_cast (show k + 1 ≤ m by omega)
    linarith
  obtain ⟨D, hD1, hD⟩ := hcore m hm3
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  refine ⟨1 / (D : ℝ), by positivity, fun A hA_pos hgcd hsum henergy => ?_⟩
  rcases Nat.eq_zero_or_pos A.card with hA0 | hA_card_pos
  · rw [hA0, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
    exact Nat.cast_nonneg _
  · have hA_rpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_card_pos
    have hA_rge1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hA_card_pos
    have hsum_nat : (A + A).card ^ 2 ≤ A.card ^ 3 := by
      have h1 : (((A + A).card : ℝ)) ^ 2 ≤ ((A.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hsum 2
      have h2 : ((A.card : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (A.card : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast ((A.card : ℝ) ^ _), ← Real.rpow_mul hA_rpos.le]
        have : (3 : ℝ) / 2 * (2 : ℕ) = (3 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [h2] at h1
      exact_mod_cast h1
    have henergy_nat : A.card ^ 5 ≤ addEnergy A A ^ 2 := by
      have h1 : ((A.card : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 ≤ (addEnergy A A : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hA_rpos.le _) henergy 2
      have h2 : ((A.card : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (A.card : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast ((A.card : ℝ) ^ _), ← Real.rpow_mul hA_rpos.le]
        have : (5 : ℝ) / 2 * (2 : ℕ) = (5 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [h2] at h1
      exact_mod_cast h1
    have hcore_nat := hD A hA_pos hgcd hsum_nat henergy_nat
    have hcore_real : (A.card : ℝ) ^ (2 * m - 1) ≤ ((D : ℝ) * ((A * A).card : ℝ)) ^ m := by
      have h1 : ((A.card ^ (2 * m - 1) : ℕ) : ℝ) ≤ (((D * (A * A).card) ^ m : ℕ) : ℝ) := by
        exact_mod_cast hcore_nat
      push_cast at h1
      exact h1
    have hlhs_pow : ((1 / (D : ℝ)) * (A.card : ℝ) ^ (2 - 1 / (m : ℝ))) ^ m =
        (A.card : ℝ) ^ (2 * m - 1) / (D : ℝ) ^ m := by
      have hrpow : ((A.card : ℝ) ^ (2 - 1 / (m : ℝ))) ^ m = (A.card : ℝ) ^ (2 * m - 1) := by
        rw [← Real.rpow_natCast ((A.card : ℝ) ^ _), ← Real.rpow_mul hA_rpos.le,
          ← Real.rpow_natCast (A.card : ℝ) (2 * m - 1)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
        push_cast
        field_simp [hm_pos.ne']
      rw [mul_pow, one_div, inv_pow, hrpow, inv_mul_eq_div]
    have hpow_le : ((1 / (D : ℝ)) * (A.card : ℝ) ^ (2 - 1 / (m : ℝ))) ^ m ≤ ((A * A).card : ℝ) ^ m := by
      rw [hlhs_pow, div_le_iff₀ (pow_pos hD_pos m)]
      rw [mul_pow] at hcore_real
      linarith
    have hstep1 : (1 / (D : ℝ)) * (A.card : ℝ) ^ (2 - 1 / (m : ℝ)) ≤ ((A * A).card : ℝ) :=
      le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (Nat.cast_nonneg _) hpow_le
    have hstep2 : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 - 1 / (m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hA_rge1 (by linarith)
    have hstep3 : (1 / (D : ℝ)) * (A.card : ℝ) ^ (2 - ε) ≤
        (1 / (D : ℝ)) * (A.card : ℝ) ^ (2 - 1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep2 (by positivity)
    exact le_trans hstep3 hstep1

end Erdos52R3H1R1H2R1H1

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R3_H1_R1_H2_R1.H1 :=
  Erdos52R3H1R1H2R1H1.solve_H1
