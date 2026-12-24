import OMAStatements.S_mo_139844

open MeasureTheory Filter OMA.S_mo_139844
open scoped Topology FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_139844.main := by
  intro n hn f
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F : Lp (α := Space n) ℂ 2 := 𝓕 f
  have hnm (T : ℝ) (ξ : Space n) : ‖meanMultiplier T ξ‖ = |Real.sinc (2 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * T)| := by
    simp only [meanMultiplier, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsinc : Tendsto Real.sinc atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (g := fun x : ℝ => 1 / x) (Eventually.of_forall fun _ => norm_nonneg _)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Real.sinc_of_ne_zero hx.ne', Real.norm_eq_abs, abs_div, abs_of_pos hx]
          exact div_le_div_of_nonneg_right (abs_le.2 ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) hx.le)
      (by simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)))
  simpa [meanNormSq, F] using tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun T ξ => ‖meanMultiplier T ξ * F ξ‖ ^ 2) (f := fun _ : Space n => (0 : ℝ)) (fun ξ => ‖F ξ‖ ^ 2)
    (Eventually.of_forall fun T => ((show Continuous (meanMultiplier (n := n) T) by unfold meanMultiplier; fun_prop).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F)).norm.pow 2)
    (Eventually.of_forall fun T => Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, hnm]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sinc_le_one _)) 2)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F))
    (by filter_upwards [(volume : Measure (Space n)).ae_ne 0] with ξ hξ
        simpa [norm_mul, hnm] using ((hsinc.comp ((tendsto_const_mul_atTop_of_pos
          (by positivity : 0 < 2 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).2 tendsto_id)).abs.mul_const ‖F ξ‖).pow 2)
