import OMAStatements.S_mo_266553

open OMA.S_mo_266553 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_266553.main := by
  intro n z hz
  have hbound (ξ : EuclideanSpace ℝ (Fin n)) :
      ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀ (abs_pos.mpr hz)
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] using
      Complex.abs_im_le_norm ((((‖ξ‖ ^ 2 : ℝ) : ℂ) - z))
  refine ⟨hbound, ?_⟩
  intro _ _ μ f _ hf
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall ?_)
    (hf.const_mul _) (Filter.Eventually.of_forall ?_)
  · intro ξ
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro ξ
    have hdiv : ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ≤ ‖f ξ‖ * |z.im|⁻¹ := by
      rw [div_eq_mul_inv, norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)
    calc
      _ ≤ ‖ξ‖ ^ 2 * (‖f ξ‖ * |z.im|⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiv 2) (sq_nonneg _)
      _ = _ := by rw [mul_pow]; ac_rfl
