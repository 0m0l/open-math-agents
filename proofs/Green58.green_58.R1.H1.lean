import OMAReductions.R_Green58_green_58_R1
import Mathlib

namespace Green58R1H1

open Filter
open scoped Pointwise

private lemma pow49_le_of_rpow {N c : ℕ} (h : (N : ℝ) ^ (0.49 : ℝ) ≤ (c : ℝ)) :
    N ^ 49 ≤ c ^ 100 := by
  have h1 : ((N : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) ≤ (c : ℝ) ^ (100 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg N) _) h 100
  have h2 : ((N : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) = (N : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg N)]
    have hexp : (0.49 : ℝ) * (100 : ℕ) = (49 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  rw [h2] at h1
  exact_mod_cast h1

private theorem solve_H1 : OMA.R_Green58_green_58_R1.H1 := by
  intro hcore
  filter_upwards [hcore] with N hN A hA B hB hAr hBr
  exact hN A hA B hB (pow49_le_of_rpow hAr) (pow49_le_of_rpow hBr)

end Green58R1H1

theorem OMA.solution : OMA.R_Green58_green_58_R1.H1 :=
  Green58R1H1.solve_H1
