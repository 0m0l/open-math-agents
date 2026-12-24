import OMAStatements.S_mo_272706
open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_272706.main := by
  let q : ℂ → ℝ := fun z => z.re ^ 2 + z.im ^ 2
  have hp z : 0 < 1 + q z := by positivity
  have hs : ContDiff ℝ ⊤ q := (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
  refine ⟨fun z => -(1 + q z)⁻¹, fun z => 2 / (1 + q z) ^ 2, ((contDiff_const.add hs).inv fun z => (hp z).ne').neg,
    contDiff_const.div ((contDiff_const.add hs).pow 2) fun z => (pow_pos (hp z) 2).ne', fun z => div_pos two_pos (pow_pos (hp z) 2),
    fun z => by simpa using ((continuous_id.tendsto 0).mul_const z).mono_left nhdsWithin_le_nhds, ?_, isCompact_singleton,
    fun z => ?_, fun z s => by simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (Real.hasDerivAt_exp s)).mul_const z,
    0, fun hc => noncompact_univ ℂ ((eq_univ_of_forall fun z => show -(1 + q z)⁻¹ ≤ 0 by linarith [inv_pos.2 (hp z)]) ▸ hc)⟩
  · ext z
    simp only [comap_norm_atTop, mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨w, hw⟩ => by_contra fun hz => not_tendsto_atTop_of_tendsto_nhds ((continuous_norm.tendsto w).comp hw)
      (by simpa [Function.comp_def] using tendsto_norm_cobounded_atTop.atTop_mul_const (norm_pos_iff.2 hz)), by rintro rfl; exact ⟨0, by simp⟩⟩
  · refine (HasFDerivAt.neg ((hasDerivAt_inv (hp z).ne').comp_hasFDerivAt z ((hasFDerivAt_const (1:ℝ) z).add
      ((Complex.reCLM.hasFDerivAt.pow 2).add (Complex.imCLM.hasFDerivAt.pow 2))))).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    simp; ring
