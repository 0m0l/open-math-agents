import OMAStatements.S_arxiv_2106_11556

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11556.main := by
  intro T a _ha y μ F hy hy₀ hym hF _hF₀ hFm hμ _hμ₀ hinc henv t ht₀ htT
  let g : ℝ → ℝ := fun x => μ (y x)
  let G : ℝ → ℝ := fun r => ∫ x in 0..r, g x
  have hg : ContinuousOn g (Icc 0 T) := hμ.comp hy hy₀
  have hgi {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ T) :
      IntervalIntegrable g volume s r :=
    (hg.mono (Icc_subset_Icc hs hr)).intervalIntegrable_of_Icc hsr
  have hG : ContinuousOn G (Icc 0 T) := by
    rw [← uIcc_of_le (ht₀.le.trans htT.le)]
    exact intervalIntegral.continuousOn_primitive_interval'
      (hgi le_rfl (ht₀.le.trans htT.le) le_rfl) left_mem_uIcc
  -- The parameter chosen at the right endpoint bounds the integrand on the interval.
  have hright {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hr : r < T) :
      y r - y s ≤ a * (r - s) + (r - s) * g r := by
    have hrmem : r ∈ Icc 0 T := ⟨(hs.trans hsr).le, hr.le⟩
    obtain ⟨p, hp, hp_bound⟩ := henv (y r) (hy₀ r hrmem)
    have hFp : ContinuousOn (fun x => F p (y x)) (Icc 0 T) :=
      hF.comp (continuousOn_const.prodMk hy) (fun x hx => ⟨hp, hy₀ x hx⟩)
    have hsub : Icc s r ⊆ Icc 0 T := Icc_subset_Icc hs.le hr.le
    have hbound :
        (∫ x in s..r, F p (y x)) ≤ ∫ _ in s..r, g r := by
      refine intervalIntegral.integral_mono_on hsr.le
        ((hFp.mono hsub).intervalIntegrable_of_Icc hsr.le) intervalIntegrable_const ?_
      intro x hx
      exact (hFm p hp (hy₀ x (hsub hx)) (hy₀ r hrmem)
        (hym (hsub hx) hrmem hx.2)).trans hp_bound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    exact (hinc s r hs hsr hr p hp).trans (add_le_add (le_refl _) hbound)
  change y t - y 0 ≤ a * t + G t
  by_contra! hfail
  obtain ⟨ε, hε, hεlt⟩ := exists_between (div_pos (sub_pos.mpr hfail) ht₀)
  have hεt := (lt_div_iff₀ ht₀).mp hεlt
  -- A maximum greater than the value at zero would be preceded by a larger value.
  let R : ℝ → ℝ := fun r => y r - a * r - G r - ε * r
  have hR : ContinuousOn R (Icc 0 t) :=
    (((hy.sub (continuousOn_const.mul continuousOn_id)).sub hG).sub
      (continuousOn_const.mul continuousOn_id)).mono (Icc_subset_Icc le_rfl htT.le)
  have hzero : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht₀.le⟩
  have hRt : R 0 < R t := by
    have hGzero : G 0 = 0 := intervalIntegral.integral_same
    simp only [R, hGzero, mul_zero, sub_zero]
    linarith only [hεt]
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩ hR
  have hRr : R 0 < R r := hRt.trans_le (hmax (right_mem_Icc.mpr ht₀.le))
  have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (fun h => (ne_of_lt hRr) (congrArg R h))
  have hrT : r < T := hr.2.trans_lt htT
  have hrmem : r ∈ Icc 0 T := ⟨hr₀.le, hrT.le⟩
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hg r hrmem) (ε / 2) (by linarith)
  obtain ⟨s, hs, hsr⟩ := exists_between (max_lt hr₀ (sub_lt_self r hδ))
  have hs₀ : 0 < s := (le_max_left _ _).trans_lt hs
  have hnear : r - δ < s := (le_max_right _ _).trans_lt hs
  have hsmall :
      (∫ _ in s..r, (g r - ε / 2)) ≤ ∫ x in s..r, g x := by
    refine intervalIntegral.integral_mono_on hsr.le
      intervalIntegrable_const (hgi hs₀.le hsr.le hrT.le) ?_
    intro x hx
    have hxmem : x ∈ Icc 0 T := Icc_subset_Icc hs₀.le hrT.le hx
    have hdist : dist x r < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1]
    have hgdist := hclose hxmem hdist
    rw [Real.dist_eq, abs_lt] at hgdist
    linarith [hgdist.1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hsmall
  have hadd : G s + (∫ x in s..r, g x) = G r :=
    intervalIntegral.integral_add_adjacent_intervals
      (hgi le_rfl hs₀.le (hsr.trans hrT).le) (hgi hs₀.le hsr.le hrT.le)
  have hstep := hright hs₀ hsr hrT
  have hmaxs : R s ≤ R r := hmax ⟨hs₀.le, hsr.le.trans hr.2⟩
  dsimp [R] at hmaxs
  linarith only [hmaxs, hstep, hadd, hsmall, mul_pos (sub_pos.mpr hsr) hε]
