import OMAStatements.S_arxiv_2309_13370
import Mathlib

/-!
Since M⁻¹ = (det M)⁻¹ • adj M, the left side is the third column of the transposed adjugate,
that is the third row of adj M. Its explicit 3 x 3 entries are the components of the cross
product of the first two columns of M.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13370.main := by
  intro M h
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.transpose_smul, Matrix.smul_mulVec, smul_smul,
    mul_inv_cancel₀ h, one_smul, Matrix.mulVec_single_one, Matrix.adjugate_fin_three, cross_apply]
  funext i
  fin_cases i
  · show M 1 0 * M 2 1 - M 1 1 * M 2 0 = M 1 0 * M 2 1 - M 2 0 * M 1 1
    ring
  · show -(M 0 0 * M 2 1) + M 0 1 * M 2 0 = M 2 0 * M 0 1 - M 0 0 * M 2 1
    ring
  · show M 0 0 * M 1 1 - M 0 1 * M 1 0 = M 0 0 * M 1 1 - M 1 0 * M 0 1
    ring
