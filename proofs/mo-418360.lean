import OMAStatements.S_mo_418360
import Mathlib

-- Problem: mo-418360
-- Upstream: https://mathoverflow.net/questions/418360
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_418360

theorem OMA.solution : type_of% @OMA.S_mo_418360.main := by
  intro n R x D B₂ B₄ h₂ h₄ q
  have hs : sharp R R x = 9 * (B₂ * B₂).trace := by
    simp only [sharp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show jacobi R x i j = -(3 * B₂ i j) by linarith [h₂ i j],
        show jacobi R x j i = -(3 * B₂ j i) by linarith [h₂ j i]]
    ring
  have ht : 5 * B₄.trace = -(B₂ * B₂).trace - D.trace / 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum, h₄,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
  rw [hs]
  constructor <;> intro h <;> linarith
