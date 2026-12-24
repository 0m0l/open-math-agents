import OMAStatements.S_mo_368266
import Mathlib

/-- Unfold membership in the unitary group; the determinant of a unitary matrix is a unitary complex number, hence of norm one. -/
theorem OMA.solution : type_of% @OMA.S_mo_368266.main := by
  intro n g
  have h1 : g.1 * g.1.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.1 g.2
  have h2 : g.1.conjTranspose * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 g.2
  refine ⟨h1, h2, ?_, ?_⟩
  · exact IsUnit.of_mul_eq_one _ h1
  · exact CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary g.2)
