import OMAStatements.S_mo_335971
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335971.main := by
  intro B A _ _ _ I hI n r P h
  have := Algebra.SubmersivePresentation.isStandardSmooth (⟨P, (IsNilpotent.isUnit_quotient_mk_iff ⟨2, by simp [← Ideal.map_pow, hI]⟩).1 h⟩ : Algebra.SubmersivePresentation B A (Fin n) (Fin r))
  exact (inferInstance : Algebra.Smooth B A).flat
