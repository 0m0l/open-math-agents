import OMAStatements.S_mse_1817572
import Mathlib

open Matrix

private lemma mem_symplectic_iff_det_one (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    A ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ A.det = 1 := by
  constructor
  · exact SymplecticGroup.det_eq_one
  · intro hdet
    rw [SymplecticGroup.mem_iff']
    have hdet' : A (Sum.inl 0) (Sum.inl 0) * A (Sum.inr 0) (Sum.inr 0) -
        A (Sum.inl 0) (Sum.inr 0) * A (Sum.inr 0) (Sum.inl 0) = 1 := by
      have hre : A.det = (A.reindex finSumFinEquiv finSumFinEquiv).det := by simp
      rw [hre, Matrix.det_fin_two] at hdet
      have hs0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := by decide
      have hs1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := by decide
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1] using hdet
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J, Matrix.fromBlocks,
        Matrix.transpose_apply] <;> linarith

theorem OMA.solution : type_of% @OMA.S_mse_1817572.main := by
  refine ⟨mem_symplectic_iff_det_one, ?_⟩
  let e : Matrix.symplecticGroup (Fin 1) ℝ ≃* Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    { toFun := fun g =>
        ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ), by
          rw [Matrix.det_reindex_self]
          exact SymplecticGroup.det_eq_one g.2⟩
      invFun := fun h =>
        ⟨Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm (h : Matrix (Fin 2) (Fin 2) ℝ), by
          rw [mem_symplectic_iff_det_one, Matrix.det_reindex_self]
          exact h.2⟩
      left_inv := fun g => by
        apply Subtype.ext
        ext i j
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      right_inv := fun h => by
        apply Subtype.ext
        ext i j
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      map_mul' := fun g₁ g₂ => by
        apply Subtype.ext
        change Matrix.reindex finSumFinEquiv finSumFinEquiv
            ((g₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) * (g₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
          Matrix.reindex finSumFinEquiv finSumFinEquiv (g₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) *
          Matrix.reindex finSumFinEquiv finSumFinEquiv (g₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
        exact (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv).map_mul
          (g₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
          (g₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) }
  refine ⟨e, fun g i j => ?_⟩
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))
      (finSumFinEquiv i) (finSumFinEquiv j) =
    (g : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) i j
  simp [Matrix.reindex_apply]
