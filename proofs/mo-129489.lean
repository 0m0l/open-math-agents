import OMAStatements.S_mo_129489
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Tactic.Ring

open OMA.S_mo_129489

theorem OMA.solution : type_of% @OMA.S_mo_129489.main := by
  intro R _ n X Y hX hY
  let b := Matrix.stdBasis R (Fin n) (Fin n)
  have hrepr : ∀ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n),
      b.repr M (i, j) = M i j := by
    intro M i j
    simp [b, Matrix.stdBasis]
  rw [LinearMap.trace_eq_matrix_trace R b (ad X ∘ₗ ad Y)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rw [Fintype.sum_prod_type]
  have hentry : ∀ i j : Fin n,
      b.repr ((ad X ∘ₗ ad Y) (b (i, j))) (i, j) =
        (X * Y) i i - X i i * Y j j - Y i i * X j j + (Y * X) j j := by
    intro i j
    rw [hrepr]
    simp only [LinearMap.comp_apply, ad, LinearMap.coe_mk, AddHom.coe_mk, b,
      Matrix.stdBasis_eq_single]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
    simp only [Finset.sum_sub_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    simp [ite_and, Finset.sum_ite_eq]
    ring
  simp_rw [hentry]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have hXY : ∑ x : Fin n, (X * Y) x x = (X * Y).trace := rfl
  have hYX : ∑ x : Fin n, (Y * X) x x = (Y * X).trace := rfl
  have hXt : ∑ x : Fin n, X x x = X.trace := rfl
  have hYt : ∑ x : Fin n, Y x x = Y.trace := rfl
  rw [hXY, hYX, hXt, hYt, hX, hY, Matrix.trace_mul_comm Y X]
  ring
