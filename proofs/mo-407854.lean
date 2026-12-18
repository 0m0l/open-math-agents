import OMAStatements.S_mo_407854
import Mathlib

/-- Surjectivity of the quotient map, `Abelianization.ker_of`, and the universal property `Abelianization.lift`. -/
theorem OMA.solution : type_of% @OMA.S_mo_407854.main := by
  intro G _
  refine ⟨?_, Abelianization.ker_of G, ?_⟩
  · intro x
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, rfl⟩
  · intro A _
    constructor
    · intro φ ψ h
      exact Abelianization.hom_ext φ ψ h
    · intro f
      exact ⟨Abelianization.lift f, Abelianization.lift.symm_apply_apply f⟩
