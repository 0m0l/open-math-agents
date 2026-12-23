import OMAStatements.S_mo_410723

open OMA.S_mo_410723

theorem OMA.solution : type_of% @OMA.S_mo_410723.main := by
  intro M _ _ _ μ _ F hF
  let _ : MeasurableSpace F := MeasurableSpace.generateFrom (openHits F)
  let f : M → F := fun x => ⟨{x}, hF x⟩
  have hpre : ∀ U : Set M, f ⁻¹' (hit F U) = U := by
    intro U
    ext x
    simp [f, hit, Set.singleton_inter_nonempty]
  have hf : Measurable f := by
    apply measurable_generateFrom
    rintro H ⟨U, hU, rfl⟩
    rw [hpre U]
    exact hU.measurableSet
  refine ⟨MeasureTheory.Measure.map f μ, MeasureTheory.Measure.isProbabilityMeasure_map hf.aemeasurable, ?_⟩
  intro U hU
  have hm : MeasurableSet (hit F U) :=
    MeasurableSpace.measurableSet_generateFrom ⟨U, hU, rfl⟩
  rw [MeasureTheory.Measure.map_apply hf hm, hpre U]
