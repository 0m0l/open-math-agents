import OMAStatements.S_mo_378330

open OMA.S_mo_378330

theorem OMA.solution : type_of% @OMA.S_mo_378330.main := by
  intro a b C u hu
  constructor
  · intro h
    refine ⟨fun s => ∫ x in a..s, u x, ?_, ?_, ?_⟩
    · simp
    · simpa using h
    · intro t
      exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
        hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  · rintro ⟨z, hza, hzb, hz⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hz x)
      (hu.intervalIntegrable _ _), hza, hzb, sub_zero]
