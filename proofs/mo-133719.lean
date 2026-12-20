import OMAStatements.S_mo_133719

open scoped ContDiff Manifold Topology
open Set Filter

-- The circle example of #97376, suggested in the comments to MO 133719.
theorem OMA.solution : type_of% @OMA.S_mo_133719.main := by
  let y : Circle → ℝ := fun z => (z : ℂ).im
  have hy : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ y := by
    let := finrank_real_complex_fact'
    exact Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
  refine ⟨{z | y z ≠ 0}, fun z => |y z|, isOpen_ne_fun hy.continuous continuous_const,
    ?_, hy.continuous.abs, ?_⟩
  · intro z hz
    exact ((contDiffAt_abs hz).contMDiffAt.comp z (hy z)).contMDiffWithinAt
  rintro ⟨g, hg, heq⟩
  let p : ℝ → Circle := fun t => Circle.exp (Real.arcsin t)
  have hd : DifferentiableAt ℝ (g ∘ p) 0 := by
    have hA : ContDiffAt ℝ ∞ Real.arcsin 0 :=
      Real.contDiffAt_arcsin (by norm_num) (by norm_num)
    have hG : ContDiff ℝ ∞ (g ∘ Circle.exp) :=
      contMDiff_iff_contDiff.mp (hg.comp contMDiff_circleExp)
    exact (hG.contDiffAt.comp 0 hA).differentiableAt (by simp)
  -- Off zero the chart lands in the open set. Continuity supplies the missing point.
  apply not_differentiableAt_abs_zero
  apply hd.congr_of_eventuallyEq
  apply (continuous_abs.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hd.continuousAt).mp
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)] with t ht hi
  have him : y (p t) = t := by
    simpa [y, p, Circle.coe_exp, Complex.exp_im] using Real.sin_arcsin' hi
  have hm : y (p t) ≠ 0 := by
    rw [him]
    exact ht
  exact (congrArg abs him.symm).trans (heq (subset_closure hm)).symm
