import OMAStatements.S_mo_322204

-- Credit: @faddat

open scoped MatrixOrder Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) := by
  rintro ⟨m, n, -, hn, A, B, D, hH, hJ⟩
  set H : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Matrix.fromBlocks A B B.transpose D with hHdef
  set J : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (-A) (-B) B.transpose D with hJdef
  -- the signature matrix `T = diag(1, -1)`, so that `T * H = -J`
  set T : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ) with hTdef
  have hTH : T * H = -J := by
    rw [hTdef, hHdef, hJdef, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    simp
  have hT : T.IsHermitian := by
    rw [Matrix.IsHermitian, hTdef, Matrix.fromBlocks_conjTranspose]
    simp
  -- a symmetric square root `R` of `H`
  set R := CFC.sqrt H with hRdef
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg H
  have hRR : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hRh : R.conjTranspose = R := (Matrix.nonneg_iff_posSemidef.mp hR0).1
  have hRu : IsUnit R := by
    have h1 : IsUnit H := hH.isUnit
    rw [← hRR] at h1
    rw [Matrix.isUnit_iff_isUnit_det] at h1 ⊢
    rw [Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  -- `N = R * T * R` is symmetric with the same characteristic polynomial as `-J`
  set N := star R * T * R with hNdef
  have hNh : N.IsHermitian := by
    rw [hNdef, Matrix.star_eq_conjTranspose]
    exact Matrix.isHermitian_conjTranspose_mul_mul R hT
  have hchar : N.charpoly = (-J).charpoly := by
    rw [hNdef, Matrix.star_eq_conjTranspose, hRh, Matrix.charpoly_mul_comm, ← mul_assoc, hRR,
      Matrix.charpoly_mul_comm, hTH]
  -- all eigenvalues of `N` are positive
  have hNpos : N.PosDef := by
    rw [hNh.posDef_iff_eigenvalues_pos]
    intro i
    have h1 : hNh.eigenvalues i ∈ spectrum ℝ N := hNh.eigenvalues_mem_spectrum_real i
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar] at h1
    have h2 : Polynomial.IsRoot (((-J).map (algebraMap ℝ ℂ)).charpoly)
        (algebraMap ℝ ℂ (hNh.eigenvalues i)) := by
      rw [Matrix.charpoly_map]
      exact h1.map
    have h3 := Matrix.mem_spectrum_of_isRoot_charpoly h2
    have h4 : (-J).map (algebraMap ℝ ℂ) = -(J.map (algebraMap ℝ ℂ)) := by
      ext a b
      simp
    rw [h4, ← spectrum.neg_eq, Set.mem_neg] at h3
    have h5 := hJ _ h3
    simpa using h5
  -- hence `T` is positive definite, which is absurd
  have hTpos : T.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff hRu).mp hNpos
  let v : Fin m ⊕ Fin n → ℝ := Sum.elim 0 (fun _ => 1)
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h (Sum.inr ⟨0, hn⟩)
    simp [v] at this
  have hpos := hTpos.dotProduct_mulVec_pos hv
  have hval : star v ⬝ᵥ (T *ᵥ v) = -(n : ℝ) := by
    simp [v, hTdef, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec]
  rw [hval] at hpos
  have : (0 : ℝ) < n := by exact_mod_cast hn
  linarith
