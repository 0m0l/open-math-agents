import OMAStatements.S_mo_295866

theorem OMA.solution : type_of% @OMA.S_mo_295866.main := by
  intro n A B hApsd hBpsd
  constructor
  · rintro ⟨U, rfl⟩
    rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  · intro h
    have hA := hApsd.isHermitian
    have hB := hBpsd.isHermitian
    have he := (hA.eigenvalues_eq_eigenvalues_iff hB).2 h
    refine ⟨hB.eigenvectorUnitary * star hA.eigenvectorUnitary, ?_⟩
    rw [Unitary.conjStarAlgAut_mul_apply, hA.conjStarAlgAut_star_eigenvectorUnitary, he]
    exact hB.spectral_theorem
