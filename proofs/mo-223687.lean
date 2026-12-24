import OMAStatements.S_mo_223687
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_223687.main := by
  intro R _ n
  refine ⟨?_, ?_⟩
  · have := MvPolynomial.prod_C_add_X_eq_sum_esymm (R := R) (σ := Fin n)
    rw [Fintype.card_fin] at this
    simpa [add_comm] using this
  · intro k σ
    exact MvPolynomial.esymm_isSymmetric (Fin n) R k σ
