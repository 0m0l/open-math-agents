import OMAStatements.S_mo_172071
import Mathlib

open OMA.S_mo_172071

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P]
  · simp [P]
  · exact Polynomial.monic_X_sub_C 1
  · simp [Q]
  · simp [Q]
  · have hdeg : P.degree = 2 := by
      unfold P
      compute_degree!
    rw [Polynomial.discr_of_degree_eq_two hdeg]
    simp [P]
