import OMAStatements.S_mo_91421

theorem OMA.solution : type_of% @OMA.S_mo_91421.main := by
  have hchar2 : ∀ (F : Type) [Field F] (A : Matrix (Fin 2) (Fin 2) F),
      A.charpoly = Polynomial.X ^ 2 - Polynomial.C A.trace * Polynomial.X + Polynomial.C A.det := by
    intro F _ A
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.trace, Matrix.diag,
      Fin.sum_univ_two]
    ring
  refine ⟨hchar2, ?_, ?_, ?_⟩
  · intro p k _ a_p eps hk
    have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
    have hpow : (p : ZMod p) ^ (k - 1) = 0 := by
      rw [hp0]
      exact zero_pow (by omega)
    refine ⟨?_, ne_comm⟩
    rw [hpow, mul_zero, map_zero, add_zero]
    ring
  · intro F _ a_p eps ha
    rw [not_iff_not]
    constructor
    · intro h
      field_simp [ha]
      exact h
    · intro h
      have h' := congrArg (· * a_p) h
      simp only [inv_mul_cancel_right₀ ha] at h'
      linear_combination h'
  · intro F _ c₁ c₂ b
    let A : Matrix (Fin 2) (Fin 2) F := !![c₁, b; 0, c₂]
    have htr : A.trace = c₁ + c₂ := by
      simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hdet : A.det = c₁ * c₂ := by
      simp [A, Matrix.det_fin_two]
    refine ⟨htr, hdet, ?_⟩
    rw [hchar2 F A, htr, hdet, map_add, map_mul]
    ring
