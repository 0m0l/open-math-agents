import OMAStatements.S_mo_403513

open OMA.S_mo_403513

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_403513.main := by
  refine ⟨?_, ?_⟩
  · intro Y X _ _ _ _ κ
    constructor
    · intro hκ
      obtain ⟨f, hf, hmap⟩ := κ.exists_measurable_map_eq_unitInterval
      refine ⟨f, ?_, hf, hmap⟩
      exact measurable_pi_lambda _ fun u => hf.comp (measurable_id.prodMk measurable_const)
    · rintro ⟨f, _, hf, hmap⟩
      refine ⟨fun y => ?_⟩
      rw [← hmap y]
      exact Measure.isProbabilityMeasure_map (hf.of_uncurry_left).aemeasurable
  · refine ⟨(2 : ENNReal)⁻¹ • (Measure.dirac false + Measure.dirac true),
      fun _ x => if x then 1 else 0,
      fun y x => if xor y x then 1 else 0, ?_, measurable_of_countable _,
      measurable_of_countable _, ?_, ?_⟩
    · constructor
      simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem,
        Set.mem_univ, smul_eq_mul]
      rw [← two_mul, mul_one, ENNReal.inv_mul_cancel] <;> norm_num
    · intro y
      rw [Measure.map_smul, Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
        Measure.map_add _ _ (measurable_of_countable _)]
      simp only [Measure.map_dirac]
      cases y <;> simp [add_comm]
    · rw [Measure.map_smul, Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
        Measure.map_add _ _ (measurable_of_countable _)]
      simp only [Measure.map_dirac]
      intro h
      have := congrArg (fun m : Measure (ℝ × ℝ) => m {((0 : ℝ), (0 : ℝ))}) h
      simp [Measure.dirac_apply_of_mem] at this
