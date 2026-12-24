import OMAStatements.S_mo_334710
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

theorem OMA.solution : type_of% @OMA.S_mo_334710.main := by
  intro K _ _ θ
  have eq (h : IsIntegral ℤ θ) := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h
  refine ⟨fun h => ⟨by rw [eq h]; exact (minpoly.monic h).map _, minpoly.monic h, eq h⟩,
    fun h => ⟨_, minpoly.monic h, (eq h).symm⟩, ?_⟩
  rintro ⟨f,hf,e⟩
  refine ⟨f,hf,?_⟩
  change Polynomial.aeval θ f = 0
  rw [← Polynomial.aeval_map_algebraMap ℚ, e, minpoly.aeval]
