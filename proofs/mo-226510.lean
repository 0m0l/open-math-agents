import OMAStatements.S_mo_226510
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226510.main := by
  have hc : deriv (fun t : ℝ => Real.cos (2 * t)) = fun t => -2 * Real.sin (2 * t) := by
    funext t
    have := ((hasDerivAt_id t).const_mul 2).cos
    simp only [id, mul_one] at this
    rw [this.deriv]; ring
  have hs : deriv (fun t : ℝ => Real.sin (2 * t)) = fun t => 2 * Real.cos (2 * t) := by
    funext t
    have := ((hasDerivAt_id t).const_mul 2).sin
    simp only [id, mul_one] at this
    rw [this.deriv]; ring
  have hc2 : deriv (fun t : ℝ => -2 * Real.sin (2 * t)) = fun t => -4 * Real.cos (2 * t) := by
    funext t
    have := (((hasDerivAt_id t).const_mul 2).sin).const_mul (-2)
    simp only [id, mul_one] at this
    rw [this.deriv]; ring
  have hs2 : deriv (fun t : ℝ => 2 * Real.cos (2 * t)) = fun t => -4 * Real.sin (2 * t) := by
    funext t
    have := (((hasDerivAt_id t).const_mul 2).cos).const_mul 2
    simp only [id, mul_one] at this
    rw [this.deriv]; ring
  have hu : deriv Real.cos = fun t => -Real.sin t := by funext t; simp
  have hu2 : deriv (fun t => -Real.sin t) = fun t => -Real.cos t := by funext t; simp
  refine ⟨![fun t => Real.cos (2 * t), fun t => Real.sin (2 * t), fun _ => 0], 4, Real.cos, 1/4,
    by norm_num, fun i => ?_, fun t => ?_, fun t => ?_, fun i t => ?_, Real.cos_periodic, Real.contDiff_cos,
    ⟨0, by simp⟩, by norm_num, by norm_num, fun t => ?_⟩
  · fin_cases i
    · refine ⟨fun t => ?_, by simp; fun_prop⟩
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2:ℕ):ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi]
    · refine ⟨fun t => ?_, by simp; fun_prop⟩
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + ((2:ℕ):ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_nat_mul_two_pi]
    · refine ⟨fun t => ?_, by simp; fun_prop⟩
      simp
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three, hc, hs]; nlinarith [Real.sin_sq_add_cos_sq (2 * t)]
  · fin_cases i
    · show deriv (deriv (fun t : ℝ => Real.cos (2 * t))) t + 4 * Real.cos (2 * t) = 0
      rw [hc, hc2]; ring
    · show deriv (deriv (fun t : ℝ => Real.sin (2 * t))) t + 4 * Real.sin (2 * t) = 0
      rw [hs, hs2]; ring
    · simp
  · simp [hu, hu2]; ring
