import OMAStatements.S_mo_378330
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_378330.main := by
  intro a b C u hu
  constructor
  · intro h
    refine ⟨fun t => ∫ s in a..t, u s, by simp, h, fun t => ?_⟩
    exact intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _) (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  · rintro ⟨z, h0, h1, hz⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t) (hu.intervalIntegrable _ _), h0, h1]
    simp
