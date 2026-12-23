import OMAStatements.S_mo_266553
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_266553.main := by
  intro n z hz
  have him_pos : 0 < |z.im| := abs_pos.mpr hz
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
    intro ξ
    rw [norm_inv]
    have hlow : |z.im| ≤ ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ := by
      have h1 := Complex.abs_im_le_norm ((((‖ξ‖ ^ 2 : ℝ) : ℂ) - z))
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
      exact h1
    exact inv_anti₀ him_pos hlow
  refine ⟨hpt, ?_⟩
  intro _ _ μ f hf_meas hf_int
  have hbound : ∀ ξ : EuclideanSpace ℝ (Fin n),
      ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2 ≤
        (|z.im|⁻¹) ^ 2 * (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) := by
    intro ξ
    rw [norm_div, div_eq_mul_inv, mul_pow]
    have hinv_sq : (‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖⁻¹) ^ 2 ≤ (|z.im|⁻¹) ^ 2 := by
      have h1 : ‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖⁻¹ ≤ |z.im|⁻¹ := by
        simpa [norm_inv] using hpt ξ
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h1 2
    calc ‖ξ‖ ^ 2 * (‖f ξ‖ ^ 2 * (‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖⁻¹) ^ 2)
        = (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) * (‖(((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖⁻¹) ^ 2 := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) * (|z.im|⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hinv_sq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (|z.im|⁻¹) ^ 2 * (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) := by ring
  have hcont_den : Continuous (fun ξ : EuclideanSpace ℝ (Fin n) =>
      (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)) := by
    exact (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).sub continuous_const
  have hlhs_meas : AEStronglyMeasurable
      (fun ξ => ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2) μ := by
    have h1 : AEStronglyMeasurable (fun ξ => ‖ξ‖ ^ 2) μ :=
      (continuous_norm.pow 2).aestronglyMeasurable
    have hden_ne : ∀ ξ : EuclideanSpace ℝ (Fin n), (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z) ≠ 0 := by
      intro ξ h0
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at this
      exact hz this
    have h2 : AEStronglyMeasurable (fun ξ => f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)) μ := by
      have hmul : AEStronglyMeasurable (f * (fun ξ => (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹)) μ :=
        hf_meas.mul (hcont_den.inv₀ hden_ne).aestronglyMeasurable
      exact hmul.congr (Filter.Eventually.of_forall fun ξ => by simp [Pi.mul_apply, div_eq_mul_inv])
    exact h1.mul (h2.norm.pow 2)
  have hlhs_int : Integrable
      (fun ξ => ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2) μ := by
    refine (hf_int.const_mul ((|z.im|⁻¹) ^ 2)).mono' hlhs_meas (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hbound ξ
  calc ∫ ξ, ‖ξ‖ ^ 2 * ‖f ξ / (((‖ξ‖ ^ 2 : ℝ) : ℂ) - z)‖ ^ 2 ∂μ
      ≤ ∫ ξ, (|z.im|⁻¹) ^ 2 * (‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2) ∂μ :=
        integral_mono hlhs_int (hf_int.const_mul _) hbound
    _ = (|z.im|⁻¹) ^ 2 * ∫ ξ, ‖ξ‖ ^ 2 * ‖f ξ‖ ^ 2 ∂μ :=
        integral_const_mul _ _
