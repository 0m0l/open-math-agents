import OMAStatements.S_mo_434052

theorem OMA.solution : type_of% @OMA.S_mo_434052.main := by
  intro G X _ _ _ _ g
  let L : (X → ℚ) →ₗ[ℚ] (X → ℚ) :=
    { toFun := fun f x => f (g • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change LinearMap.trace ℚ (X → ℚ) L = _
  rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ X) L, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  simp [L, Pi.single_apply, Finset.sum_boole]
