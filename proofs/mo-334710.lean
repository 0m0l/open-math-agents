import OMAStatements.S_mo_334710
import Mathlib

/-- Gauss's lemma in Mathlib form (minpoly over the fraction field is the image of the minpoly over the integrally closed domain), plus the fact that a root of a monic integer polynomial is integral. -/
theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  have key : IsIntegral ℤ θ → minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    fun h => minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h
  refine ⟨fun h => ⟨minpoly.monic h.tower_top, minpoly.monic h, key h⟩, ?_⟩
  constructor
  · intro h
    exact ⟨minpoly ℤ θ, minpoly.monic h, (key h).symm⟩
  · rintro ⟨f, hf, hfe⟩
    refine ⟨f, hf, ?_⟩
    have h := minpoly.aeval ℚ θ
    rw [← hfe, Polynomial.aeval_map_algebraMap] at h
    rw [← Polynomial.aeval_def]
    exact h
