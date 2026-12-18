import OMAStatements.S_mo_288295
import Mathlib

open OMA.S_mo_288295 in
theorem OMA.solution : type_of% @OMA.S_mo_288295.main := by
  intro d x hx
  set c : ℝ := ‖x 0 - x 1‖ ^ 2 with hc
  have hcpos : 0 < c := by
    have : 0 < ‖x 0 - x 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    positivity
  have hfun : (fun l : ℝ => (gaussKernel x l).det) =
      fun l : ℝ => 1 - Real.exp (-(l * c)) * Real.exp (-(l * c)) := by
    funext l
    rw [Matrix.det_fin_two]
    simp only [gaussKernel, Matrix.of_apply, sub_self, norm_zero]
    rw [norm_sub_rev (x 1) (x 0)]
    simp [hc]
  have hd : HasDerivAt (fun l : ℝ => 1 - Real.exp (-(l * c)) * Real.exp (-(l * c))) (2 * c) 0 := by
    have h1 : HasDerivAt (fun l : ℝ => -(l * c)) (-(1 * c)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const c).neg
    have h2 := h1.exp
    have h3 := (h2.mul h2).const_sub 1
    exact h3.congr_deriv (by simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]; ring)
  rw [hfun]
  refine ⟨?_, ?_⟩
  · show iteratedDeriv 1 _ 0 ≠ 0
    rw [iteratedDeriv_one, hd.deriv]
    positivity
  · intro k hk
    by_contra h
    push Not at h
    interval_cases k
    apply hk
    rw [iteratedDeriv_zero]
    simp
