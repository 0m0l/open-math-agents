import OMAStatements.S_mo_415555

open MeasureTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    have h := hm E m (@Measure.dirac E m 0) (@Measure.dirac.isProbabilityMeasure E m 0)
      id
    have h2 : @StronglyMeasurable E E _ m id := h.mpr (@measurable_id E m)
    have h3 := h2.isSeparable_range
    rw [Set.range_id] at h3
    exact isSeparable_univ_iff.mp h3
  · intro hsep
    refine ⟨borel E, ?_⟩
    intro Ω mΩ P _ X
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    exact ⟨fun h => h.measurable, fun h => h.stronglyMeasurable⟩
