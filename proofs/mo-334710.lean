import OMAStatements.S_mo_334710
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing

open OMA.S_mo_334710

theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  have hmap (h : IsIntegral ℤ θ) :
      minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h
  refine ⟨fun h => ⟨?_, minpoly.monic h, hmap h⟩, ?_⟩
  · rw [hmap h]
    exact (minpoly.monic h).map _
  · constructor
    · intro h
      exact ⟨minpoly ℤ θ, minpoly.monic h, (hmap h).symm⟩
    · rintro ⟨f, hf, heq⟩
      refine ⟨f, hf, ?_⟩
      change Polynomial.aeval θ f = 0
      rw [← Polynomial.aeval_map_algebraMap ℚ, heq]
      exact minpoly.aeval ℚ θ
