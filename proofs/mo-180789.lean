import OMAStatements.S_mo_180789
import Mathlib

open CategoryTheory AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_180789.main := by
  intro X Y f _ _
  constructor
  · intro hf
    have h1 := (IsClosedImmersion.iff_isProper_and_mono f).mp hf
    obtain ⟨hp, hm⟩ := h1
    refine ⟨fun T g g' e => ?_, ?_⟩
    · exact (cancel_mono f).mp e
    · have h2 : (ValuativeCriterion.Existence ⊓ @QuasiCompact) f :=
        UniversallyClosed.eq_valuativeCriterion ▸ (inferInstance : UniversallyClosed f)
      exact h2.1
  · rintro ⟨hinj, hex⟩
    have hm : Mono f := ⟨fun g g' e => hinj _ e⟩
    have hu : UniversallyClosed f := UniversallyClosed.of_valuativeCriterion f hex
    have hp : IsProper f := {}
    exact (IsClosedImmersion.iff_isProper_and_mono f).mpr ⟨hp, hm⟩
