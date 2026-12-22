import OMAStatements.S_mo_297175
import Mathlib

open MeasureTheory Set OMA.S_mo_297175

noncomputable def OMA.mo297175_F (s ξ : ℝ) : ℝ := (Icc (0:ℝ) 1).indicator 1 s * (1 + ξ ^ 2)⁻¹

theorem OMA.mo297175_g_memLp : MemLp (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) 2 volume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
  have h0 : 0 < 1 + ξ ^ 2 := by positivity
  have h1 : (1 + ξ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  have h2 : 0 ≤ (1 + ξ ^ 2)⁻¹ := by positivity
  nlinarith

theorem OMA.mo297175_lower (ξ : ℝ) : 1 / 2 ≤ mild OMA.mo297175_F 1 ξ := by
  unfold mild
  have hcongr : (∫ s in (0:ℝ)..1, Real.exp ((1 - s) * ξ ^ 2) * OMA.mo297175_F s ξ) =
      ∫ s in (0:ℝ)..1, Real.exp ((1 - s) * ξ ^ 2) * (1 + ξ ^ 2)⁻¹ := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp [OMA.mo297175_F, hs]
  rw [hcongr]
  have hmono : (∫ s in (0:ℝ)..1, (1 - s)) ≤ ∫ s in (0:ℝ)..1, Real.exp ((1 - s) * ξ ^ 2) * (1 + ξ ^ 2)⁻¹ := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun s : ℝ => Real.exp ((1 - s) * ξ ^ 2) * (1 + ξ ^ 2)⁻¹).intervalIntegrable _ _
    · intro s hs
      have h0 : 0 < 1 + ξ ^ 2 := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h0]
      have := Real.add_one_le_exp ((1 - s) * ξ ^ 2)
      nlinarith [hs.1, hs.2, sq_nonneg ξ]
  have hval : (∫ s in (0:ℝ)..1, (1 - s)) = 1 / 2 := by
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp; norm_num
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297175.main) := by
  intro h
  have hmeas : Measurable (Function.uncurry OMA.mo297175_F) := by
    unfold Function.uncurry OMA.mo297175_F
    apply Measurable.mul
    · exact (measurable_one.indicator measurableSet_Icc).comp measurable_fst
    · fun_prop
  have heven : ∀ s ξ, OMA.mo297175_F s (-ξ) = OMA.mo297175_F s ξ := by
    intro s ξ; simp [OMA.mo297175_F]
  have hF : ∀ s, OMA.mo297175_F s = (Icc (0:ℝ) 1).indicator (1 : ℝ → ℝ) s • fun ξ : ℝ => (1 + ξ ^ 2)⁻¹ := by
    intro s; ext ξ; simp [OMA.mo297175_F]
  have hLp : ∀ s, MemLp (OMA.mo297175_F s) 2 volume := by
    intro s; rw [hF]; exact OMA.mo297175_g_memLp.const_smul _
  have hnorm : (fun s => (eLpNorm (OMA.mo297175_F s) 2 volume).toReal) =
      (Icc (0:ℝ) 1).indicator (fun _ => (eLpNorm (fun ξ : ℝ => (1 + ξ ^ 2)⁻¹) 2 volume).toReal) := by
    ext s
    by_cases hs : s ∈ Icc (0:ℝ) 1
    · rw [hF, indicator_of_mem hs, indicator_of_mem hs]; simp
    · rw [hF, indicator_of_notMem hs, indicator_of_notMem hs]; simp
  have hL2 : MemLp (fun s => (eLpNorm (OMA.mo297175_F s) 2 volume).toReal) 2 (volume.restrict (Ici 0)) := by
    rw [hnorm]
    apply memLp_indicator_const 2 measurableSet_Icc
    right
    rw [Measure.restrict_apply measurableSet_Icc]
    exact ((measure_mono inter_subset_left).trans_lt (by simp)).ne
  obtain ⟨U, hU, -⟩ := h OMA.mo297175_F hmeas heven hLp hL2 1 one_pos
  have hm : MemLp (mild OMA.mo297175_F 1) 2 volume := (Lp.memLp U).ae_eq hU
  have hint := hm.integrable_sq
  have hc : Integrable (fun _ : ℝ => (1 / 4 : ℝ)) volume := by
    refine hint.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    have := OMA.mo297175_lower ξ
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    nlinarith
  rw [integrable_const_iff] at hc
  rcases hc with hc | hc
  · norm_num at hc
  · have := hc.measure_univ_lt_top
    simp at this
