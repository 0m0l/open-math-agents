import OMAStatements.S_mo_253296
import Mathlib

/-- Left/right multiplication by a permutation matrix reindexes rows/columns, so both claims reduce to entrywise comparisons of 0/1 adjacency entries. -/
theorem OMA.solution : type_of% @OMA.S_mo_253296.main := by
  intro V R _ _ _ _ G _ σ P
  have hP : P = σ.toPEquiv.toMatrix := rfl
  have hPt : P.transpose = (σ⁻¹).toPEquiv.toMatrix := Matrix.transpose_permMatrix σ
  constructor
  · rw [hPt, hP, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    simp [SimpleGraph.adjMatrix_apply, Equiv.Perm.inv_def]
  · rw [hP, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    constructor
    · intro h u v
      have := congrFun (congrFun h u) (σ v)
      simp only [Matrix.submatrix_apply, id, SimpleGraph.adjMatrix_apply, Equiv.symm_apply_apply] at this
      by_cases h1 : G.Adj (σ u) (σ v) <;> by_cases h2 : G.Adj u v <;> simp [h1, h2] at this ⊢
    · intro h
      ext i j
      simp only [Matrix.submatrix_apply, id, SimpleGraph.adjMatrix_apply]
      have := h i (σ.symm j)
      rw [Equiv.apply_symm_apply] at this
      simp [this]
