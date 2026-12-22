import OMAStatements.S_mo_424041
import Mathlib
open Matrix OMA.S_mo_424041

theorem OMA.solution : type_of% @OMA.S_mo_424041.main := by
  intro n k V b R hdet hw x hx
  have hR : R = V.submatrix b id * Vᵀ := rfl
  have hA : IsUnit (V.submatrix b id).det := isUnit_iff_ne_zero.2 fun h => hdet (by rw [hR, transpose_mul, transpose_transpose, Matrix.mul_assoc, det_mul, h, zero_mul])
  have hRw : R *ᵥ weights R = 0 := by
    rw [weights, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec, sub_self]
  have hVw := congrArg (mulVec (V.submatrix b id)⁻¹) hRw
  rw [hR, ← mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_zero] at hVw
  have h0 : weights R ⬝ᵥ V *ᵥ x = 0 := by rw [dotProduct_mulVec, ← transpose_transpose V, vecMul_transpose, show Vᵀ *ᵥ weights R = 0 from hVw, dotProduct_comm, dotProduct_zero]
  have hVx : V *ᵥ x = 0 := funext fun i => (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hw j).le (hx j)).1 h0 i (Finset.mem_univ _))).resolve_left (hw i).ne'
  have := congrArg (mulVec (V.submatrix b id)⁻¹) (funext fun j => congrFun hVx (b j) : V.submatrix b id *ᵥ x = 0)
  rwa [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_zero] at this
