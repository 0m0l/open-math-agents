import OMAReductions.R_Erdos510_erdos_510_R1
import Mathlib
open Real Polynomial Chebyshev in
theorem OMA.solution : OMA.R_Erdos510_erdos_510_R1.H1 := by
  rintro ⟨k, N₀, hk, hN⟩
  have hk : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / k, by positivity, Filter.eventually_atTop.2 ⟨N₀, fun N h A h0 hA => ?_⟩⟩
  obtain ⟨q, a, b, c, d⟩ := hN N h A h0 hA
  refine ⟨arccos q, ?_⟩
  have e : ∑ n ∈ A, cos (n * arccos q) = ((∑ n ∈ A, (T ℚ n).eval q : ℚ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    have t := T_real_cos (arccos q) n
    rw [cos_arccos (by exact_mod_cast a) (by exact_mod_cast b)] at t
    push_cast at t
    rw [← t, ← map_T (Rat.castHom ℝ), eval_map]
    exact eval₂_hom _ q
  rw [e]
  generalize (∑ n ∈ A, (T ℚ n).eval q : ℚ) = S at *
  have c : (S : ℝ) < 0 := by exact_mod_cast c
  have d : (N : ℝ) < k ^ 2 * S ^ 2 := by exact_mod_cast d
  have := (sqrt_lt' (by nlinarith)).2 (by nlinarith : (N:ℝ) < (-(k * S)) ^ 2)
  nlinarith [mul_pos (one_div_pos.2 hk) (sub_pos.2 this), one_div_mul_cancel hk.ne']
