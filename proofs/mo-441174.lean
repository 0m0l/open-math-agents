import OMAStatements.S_mo_441174
import Mathlib.GroupTheory.Abelianization.Defs

theorem OMA.solution : type_of% @OMA.S_mo_441174.main := by
  intro G A _ _
  refine ⟨?_, ?_⟩
  · intro φ ψ h
    exact Abelianization.hom_ext φ ψ h
  · intro f
    refine ⟨Abelianization.lift f, ?_⟩
    ext x
    simp
