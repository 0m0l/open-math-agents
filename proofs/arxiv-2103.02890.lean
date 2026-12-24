import OMAStatements.S_arxiv_2103_02890

open MeasureTheory OMA.S_arxiv_2103_02890
open scoped ENNReal NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_02890.main) := by
  classical
  intro h
  let μ : Measure (Space 1) := (⊤ : ℝ≥0∞) • Measure.dirac 0
  have hb : areaBounded 0 1 1 1 μ := by
    refine ⟨0, ?_⟩
    intro f _ _ _
    have ha : area μ 1 f = fun _ => 0 := by
      funext ζ
      have hn : (0 : Space 1) ∉ approach ζ := by simp [approach]
      have hr : μ.restrict (approach ζ) = 0 := by
        simp [μ, Measure.restrict_smul, restrict_dirac, hn]
      simp [area, hr]
    simp [ha, inLp, pIntegral, aemeasurable_const]
  obtain ⟨C, hC⟩ := ((h 1 0 1 1 1 1 μ (by decide) (by norm_num)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one).1 le_rfl le_rfl).mp hb
  have hz : (0 : Space 1) ∈ ball 1 := by simp [ball]
  have ht : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos _)
  have hd : (0 : Space 1) ∈ bergmanBall 0 1 := by
    simp [bergmanBall, hz, ht]
  have hv : weightedVolume 1 0 (bergmanBall 0 1) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_
    unfold weightedVolume OMA.S_arxiv_2103_02890.normalize
    rw [Measure.smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  have hrho : rho 0 μ 1 0 = ⊤ := by
    unfold rho μ
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem hd, smul_eq_mul, mul_one,
      ENNReal.top_div_of_ne_top hv.ne]
  specialize hC 0 hz
  simpa [hrho] using hC
