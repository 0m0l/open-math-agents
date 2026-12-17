import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  have h' : (2 : ℝ) * (SimpleGraph.classicalRamsey (k + 1) k : ℝ) ^ 4 ≤
      (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) ^ 4 := by exact_mod_cast h
  have hs : (Real.sqrt (Real.sqrt 2)) ^ 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, hs]
  exact h'
