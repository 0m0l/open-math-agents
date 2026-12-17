import OMAStatements.S_mo_395864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395864.main := by
  refine ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩, fun v hv => ?_⟩
  rintro ⟨M, hM⟩
  have h1 : (max M 0 + 1) ∈ {s : ℝ | 0 < s ∧ dist (s • v) (0 : EuclideanSpace ℝ (Fin 2)) = s} := by
    refine ⟨by positivity, ?_⟩
    rw [mem_sphere_zero_iff_norm] at hv
    rw [dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have := hM h1
  linarith [le_max_left M 0]
