import OMAStatements.S_mo_188685
import Mathlib

-- Problem: mo-188685
-- Upstream: https://mathoverflow.net/questions/188685
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_188685

theorem OMA.solution : type_of% @OMA.S_mo_188685.main := by
  intro R inst
  refine ⟨?_, ?_, ?_⟩
  · intro M d P hP
    unfold matSubst
    rw [← one_mul d]
    apply hP.aeval
    intro i
    fin_cases i <;> exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
  · have h : matSubst (1 : Matrix (Fin 2) (Fin 2) R) =
        AlgHom.id R (MvPolynomial (Fin 2) R) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [matSubst]
    intro P
    rw [h]
    rfl
  · intro A B P
    have h : matSubst (A * B) = (matSubst B).comp (matSubst A) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [matSubst, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [h]
    rfl
