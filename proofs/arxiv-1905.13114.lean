import OMAStatements.S_arxiv_1905_13114
import Mathlib
open Filter Topology OMA.S_arxiv_1905_13114 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_13114.main := by
  intro α β hα hαβ z hz
  have la : 0 < Real.log ‖α‖ := Real.log_pos hα
  have lb : Real.log ‖α‖ ≤ Real.log ‖β‖ := Real.log_le_log (by linarith) hαβ
  have hk1 : 0 < k₁ α β := div_pos la (by linarith)
  have hk2 : 0 < k₂ α β := div_pos (by linarith) (by linarith)
  have hk12 : k₁ α β ≤ k₂ α β := div_le_div_of_nonneg_right lb (by linarith)
  set k1 := k₁ α β
  set k2 := k₂ α β
  set a := ‖z.1‖ ^ 2 with ha_def
  set b := ‖z.2‖ ^ 2 with hb_def
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hT : 0 < a + b := by
    by_contra hc
    push Not at hc
    have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    rw [ha_def, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h1
    rw [hb_def, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h2
    exact hz (Prod.ext h1 h2)
  set F : ℝ → ℝ := fun s => a * s ^ (-2 * k1) + b * s ^ (-2 * k2) with hF
  have hanti : ∀ s t : ℝ, 0 < s → s < t → F t < F s := by
    intro s t hs hst
    have h1 : t ^ (-2 * k1) < s ^ (-2 * k1) := Real.rpow_lt_rpow_of_neg hs hst (by linarith)
    have h2 : t ^ (-2 * k2) < s ^ (-2 * k2) := Real.rpow_lt_rpow_of_neg hs hst (by linarith)
    simp only [hF]
    by_cases hapos : 0 < a
    · nlinarith [mul_le_mul_of_nonneg_left h2.le hb]
    · have hbpos : 0 < b := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h1.le ha]
  have hcont : ContinuousOn F (Set.Ioi 0) := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    exact ((continuousAt_const.mul (Real.continuousAt_rpow_const x _ (Or.inl hx0))).add
      (continuousAt_const.mul (Real.continuousAt_rpow_const x _ (Or.inl hx0)))).continuousWithinAt
  have hlim0 : Tendsto F atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * k1)).const_mul a).add
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * k2)).const_mul b)
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun s => ?_)
    simp only [hF, neg_mul]
  obtain ⟨s2, hs2F, hs2pos⟩ := ((hlim0.eventually (gt_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  have hliminf : Tendsto (fun s : ℝ => (a + b) * s ^ (-2 * k1)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by linarith : -2 * k1 < 0)).const_mul_atTop hT
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 < (a + b) * s ^ (-2 * k1) ∧ s ∈ Set.Ioo 0 (min 1 s2) :=
    (hliminf.eventually (eventually_gt_atTop 1)).and (Ioo_mem_nhdsGT (lt_min one_pos hs2pos))
  obtain ⟨s1, hs1big, hs1mem⟩ := hev.exists
  have hs1le1 : s1 ≤ 1 := le_trans hs1mem.2.le (min_le_left _ _)
  have hs1s2 : s1 < s2 := lt_of_lt_of_le hs1mem.2 (min_le_right _ _)
  have hF1 : 1 < F s1 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hs1mem.1 hs1le1 (by linarith : -2 * k2 ≤ -2 * k1)
    simp only [hF]
    nlinarith [mul_le_mul_of_nonneg_left h hb]
  have hIcc : ContinuousOn F (Set.Icc s1 s2) :=
    hcont.mono (fun x hx => lt_of_lt_of_le hs1mem.1 hx.1)
  obtain ⟨s, hsI, hFs⟩ := intermediate_value_Icc' hs1s2.le hIcc ⟨hs2F.le, hF1.le⟩
  have hspos : 0 < s := lt_of_lt_of_le hs1mem.1 hsI.1
  refine ⟨s, ⟨hspos, hFs⟩, ?_⟩
  rintro t ⟨ht, hFt⟩
  rcases lt_trichotomy t s with h | h | h
  · have := hanti t s ht h
    change F s < F t at this
    linarith [show F t = 1 from hFt]
  · exact h
  · have := hanti s t hspos h
    change F t < F s at this
    linarith [show F t = 1 from hFt]
