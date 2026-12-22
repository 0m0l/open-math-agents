import OMAStatements.S_mo_253296
import Mathlib

-- Problem: mo-253296
-- Upstream: https://mathoverflow.net/questions/253296
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_253296.main := by
  intro V R _ _ _ _ G _ σ
  dsimp only
  constructor
  · rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    rfl
  · rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    constructor
    · intro h u v
      have e := congrArg (fun M : Matrix V V R => M u (σ v)) h
      simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply,
        SimpleGraph.adjMatrix_apply] at e
      by_cases a : G.Adj u v <;> by_cases b : G.Adj (σ u) (σ v) <;> simp [a, b] at e ⊢
    · intro h
      ext u v
      simp only [Matrix.submatrix_apply, id_eq, SimpleGraph.adjMatrix_apply]
      simp only [h u (σ.symm v), Equiv.apply_symm_apply]
