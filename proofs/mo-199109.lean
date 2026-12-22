import OMAStatements.S_mo_199109
import Mathlib

-- Problem: mo-199109
-- Upstream: https://mathoverflow.net/questions/199109
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_199109.main := by
  intro N x
  refine ⟨Matrix.det_vandermonde x, sq_nonneg _, ?_, ?_⟩
  · rw [sq_pos_iff, Matrix.det_vandermonde_ne_zero_iff]
  · intro σ
    change ((Matrix.vandermonde x).submatrix σ id).det ^ 2 = _
    rw [Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
