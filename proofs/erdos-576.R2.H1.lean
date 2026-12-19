import OMAReductions.R_erdos_576_R2
import Mathlib

namespace Erdos576R2H1

open Filter OMA.S_erdos_576

private theorem solve_H1 : OMA.R_erdos_576_R2.H1 := by
  rintro ⟨a, b, ha_pos, hev⟩
  have ha_rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  refine ⟨1 / (a : ℝ), by positivity, (b : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [hev] with n ⟨hlo, hhi⟩
  have hpow5 : ((n : ℝ) ^ ((8 : ℝ) / 5)) ^ 5 = (n : ℝ) ^ 8 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : (8 : ℝ) / 5 * (5 : ℕ) = (8 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  constructor
  · have hloR : (n : ℝ) ^ 8 ≤ ((a : ℝ) * (ex n : ℝ)) ^ 5 := by
      rw [mul_pow]
      have h1 : ((n ^ 8 : ℕ) : ℝ) ≤ ((a ^ 5 * ex n ^ 5 : ℕ) : ℝ) := by exact_mod_cast hlo
      push_cast at h1
      exact h1
    rw [← hpow5] at hloR
    have h1 : (n : ℝ) ^ ((8 : ℝ) / 5) ≤ (a : ℝ) * (ex n : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hloR
    rw [one_div_mul_eq_div, div_le_iff₀ ha_rpos]
    linarith
  · have hhiR : (ex n : ℝ) ^ 5 ≤ ((b : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 5)) ^ 5 := by
      rw [mul_pow, hpow5]
      have h1 : ((ex n ^ 5 : ℕ) : ℝ) ≤ ((b ^ 5 * n ^ 8 : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at h1
      exact h1
    have h1 : (ex n : ℝ) ≤ (b : ℝ) * (n : ℝ) ^ ((8 : ℝ) / 5) :=
      le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hhiR
    have hnn : 0 ≤ (n : ℝ) ^ ((8 : ℝ) / 5) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    nlinarith

end Erdos576R2H1

theorem OMA.solution : OMA.R_erdos_576_R2.H1 :=
  Erdos576R2H1.solve_H1
