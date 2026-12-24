import OMAStatements.S_mo_326294

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Smooth compactly supported approximants converge in the Bochner norm. Their iterated
derivatives through order two are continuous and compactly supported, hence bounded. -/
theorem OMA.solution : type_of% @OMA.S_mo_326294.main := by
  intro d R p f hpOne hpTop hf
  choose g hSupport hSmooth hError using fun n : ℕ =>
    hf.exist_eLpNorm_sub_le hpTop.ne hpOne.le (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hDiff (n : ℕ) : ContDiff ℝ 2 (g n) :=
    (hSmooth n).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  refine ⟨g, ?_, ?_⟩
  · intro n
    refine ⟨hSupport n, hDiff n, fun k hk => ?_⟩
    exact ((hSupport n).iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
      (ContDiff.continuous_iteratedFDeriv (by exact_mod_cast hk) (hDiff n))
  · have hLimit : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit
      (fun _ => bot_le) (fun n => ?_)
    rw [eLpNorm_sub_comm]
    exact hError n
