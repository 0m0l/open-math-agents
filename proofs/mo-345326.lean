import OMAStatements.S_mo_345326
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_345326

theorem OMA.solution : type_of% @OMA.S_mo_345326.main := by
  intro k A _ _ _ ε
  dsimp only
  refine ⟨RingHom.ker_isMaximal_of_surjective ε.toRingHom ?_, ?_⟩
  · intro x
    exact ⟨algebraMap k A x, ε.commutes x⟩
  · exact LinearMap.exists_rightInverse_of_surjective _ (Submodule.range_mkQ _)
