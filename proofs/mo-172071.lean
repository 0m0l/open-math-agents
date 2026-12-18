import OMAStatements.S_mo_172071
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hdeg : (OMA.S_mo_172071.P).degree = 2 := by
    unfold OMA.S_mo_172071.P; compute_degree!
  refine ⟨by simp [OMA.S_mo_172071.P], by simp [OMA.S_mo_172071.P], ?_, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_172071.Q; simpa using monic_X_sub_C (1 : ℚ)
  · simp [OMA.S_mo_172071.Q]
  · simp [OMA.S_mo_172071.Q]
  · rw [discr_of_degree_eq_two hdeg]
    simp [OMA.S_mo_172071.P, coeff_X, coeff_one]
