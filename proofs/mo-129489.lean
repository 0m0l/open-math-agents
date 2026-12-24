import OMAStatements.S_mo_129489
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_129489

theorem OMA.solution : type_of% @OMA.S_mo_129489.main := by
  intro R inst n X Y hx hy
  let b := Matrix.stdBasis R (Fin n) (Fin n)
  have coord (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
      b.repr M (i, j) = M i j := by
    rfl
  have mixed (A B : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
      (A * single i j (1 : R) * B) i j = A i i * B j j := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [LinearMap.trace_eq_matrix_trace R b, Matrix.trace, Fintype.sum_prod_type]
  have cy := Matrix.trace_mul_comm Y X
  simp only [Matrix.trace, Matrix.diag_apply] at hx hy cy ⊢
  simp only [LinearMap.toMatrix_apply, coord, LinearMap.comp_apply]
  simp only [b, Matrix.stdBasis_eq_single, ad, LinearMap.coe_mk, AddHom.coe_mk,
    mul_sub, sub_mul, Matrix.sub_apply]
  simp only [← mul_assoc, mixed, Matrix.mul_single_apply_same]
  simp only [mul_assoc, Matrix.single_mul_apply_same, one_mul, mul_one]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hx, hy, cy, mul_zero, sub_zero]
  ring
