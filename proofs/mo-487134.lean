import OMAStatements.S_mo_487134

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  intro n
  constructor
  · intro p τ
    rw [map_sum]
    simp only [rename_rename]
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => rename σ p)
  · intro σ
    dsimp only
    simp only [map_prod, map_sub, rename_X]
    let v : Fin n → MvPolynomial (Fin n) ℤ := X
    refine (Matrix.det_vandermonde (v ∘ σ)).symm.trans ?_
    refine (Matrix.det_permute σ (Matrix.vandermonde v)).trans ?_
    rw [Matrix.det_vandermonde]
