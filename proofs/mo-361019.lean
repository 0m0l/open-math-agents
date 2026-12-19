import OMAStatements.S_mo_361019
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [OMA.S_mo_361019.jacobian]
  simp [pow_two, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, Pi.single_apply]
  ring
