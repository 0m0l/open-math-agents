import OMAStatements.S_mo_383050

open OMA.S_mo_383050

theorem OMA.solution : type_of% @OMA.S_mo_383050.main := by
  intro k
  refine ⟨rfl, fun σ τ => rfl, ?_⟩
  intro σ
  let e := Equiv.prodCongrLeft (fun _ : Fin 2 => σ⁻¹)
  have h : LinearMap.toMatrix' (blockPerm σ) =
      (1 : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ).submatrix e id := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, Matrix.one_apply]
    change Pi.single (M := fun _ => ℝ) j 1 (e i) = _
    simp [Pi.single_apply, eq_comm]
  have hs : Equiv.Perm.sign e = 1 := by
    rw [Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Int.units_sq]
  rw [← LinearMap.det_toMatrix', h, Matrix.det_permute, hs]
  simp
