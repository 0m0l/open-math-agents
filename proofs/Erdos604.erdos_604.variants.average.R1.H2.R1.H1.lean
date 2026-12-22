import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H1 := by
  rintro ⟨K, N, hK, hN, h⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK0, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  intro A hA M hM hMs
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast le_trans hN hn)
  have hmain := h n hn A hA hM (by
    have := pow_lt_pow_left₀ hMs (by positivity) (two_ne_zero : 2 ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hlog] at this)
  calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((K : ℝ) * Real.log n * (((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) ^ 2) :=
      Real.sqrt_le_sqrt hmain
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (Nat.cast_nonneg _)]
