import OMAStatements.S_mo_487134

open OMA.S_mo_487134

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  intro n
  constructor
  · intro p τ
    simp only [map_sum, MvPolynomial.rename_rename]
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin n) => MvPolynomial.rename σ p)
  · intro σ
    dsimp only
    let v : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    change MvPolynomial.rename σ (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) =
      _ * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i))
    rw [← Matrix.det_vandermonde v, AlgHom.map_det]
    have h :
        (MvPolynomial.rename (R := ℤ) σ).mapMatrix (Matrix.vandermonde v) =
          (Matrix.vandermonde v).submatrix σ id := by
      ext i j
      simp [AlgHom.mapMatrix_apply, Matrix.submatrix_apply, v]
    rw [h]
    exact Matrix.det_permute σ (Matrix.vandermonde v)
