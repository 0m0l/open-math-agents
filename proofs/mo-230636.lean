import OMAStatements.S_mo_230636
import Mathlib

/-!
The statement fails for odd `s`. Take `p = q = r = 0`, `s = 1` and `A` the identity, which lies in
its own connected component. The extended matrix is block diagonal with blocks `1`, `1` and `-1`
(the last one of size `1`), so its determinant is `-1`, not `1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230636.main) := by
  intro h
  have h1 := (h 0 0 0 1 (OMA.S_mo_230636.identity 0 0) mem_connectedComponent).1
  have h2 : (OMA.S_mo_230636.identity 0 0).val = 1 := rfl
  rw [h2] at h1
  unfold OMA.S_mo_230636.extend at h1
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    Matrix.det_neg, Matrix.det_one, Fintype.card_fin] at h1
  norm_num at h1
