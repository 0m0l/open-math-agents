import OMAStatements.S_mo_165975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165975.main := by
  have htr : ∀ {R : Type} [CommRing R] {n m : ℕ} (X : Matrix (Fin n) (Fin n) R)
      (Y : Matrix (Fin m) (Fin m) R), (Matrix.kroneckerMap (· * ·) X Y).trace = X.trace * Y.trace := by
    intro R _ n m X Y
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  refine ⟨?_, ?_, by decide⟩
  · intro R _ A B C α β γ
    refine ⟨?_, ?_⟩
    · simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      ring
    · simp only [Fin.sum_univ_two]; ring
  · intro R _ A B C
    have h1 := Matrix.det_kronecker (Matrix.kroneckerMap (· * ·) A B) C
    have h2 := Matrix.det_kronecker A B
    rw [h1, h2]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
