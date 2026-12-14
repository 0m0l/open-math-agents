import OMAStatements.S_mo_452110

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  classical
  let X : Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) K) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  have hne : ∀ (k : ℕ) (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), (X.submatrix r c).det ≠ 0 := by
    intro k r c h0
    have hg : Function.Injective (fun p : Fin k × Fin k => (r p.1, c p.2)) := fun p q h =>
      Prod.ext (r.injective (Prod.ext_iff.1 h).1) (c.injective (Prod.ext_iff.1 h).2)
    have hX : X.submatrix r c = (Matrix.mvPolynomialX (Fin k) (Fin k) K).map
        (MvPolynomial.rename (fun p : Fin k × Fin k => (r p.1, c p.2))) := by
      ext i j
      simp [X]
    apply Matrix.det_mvPolynomialX_ne_zero (Fin k) K
    apply MvPolynomial.rename_injective _ hg
    rw [map_zero]
    refine (RingHom.map_det (MvPolynomial.rename (fun p : Fin k × Fin k => (r p.1, c p.2))).toRingHom
      (Matrix.mvPolynomialX (Fin k) (Fin k) K)).trans ?_
    rw [← h0, hX]
    rfl
  let P : MvPolynomial (Fin m × Fin n) K :=
    ∏ s : Σ k : Fin (m + 1), (Fin k ↪ Fin m) × (Fin k ↪ Fin n), (X.submatrix s.2.1 s.2.2).det
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => hne _ _ _
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x P ≠ 0 := by
    by_contra hcon
    exact hP (MvPolynomial.funext fun x => by
      rw [map_zero]
      by_contra h
      exact hcon ⟨x, h⟩)
  refine ⟨Matrix.of fun i j => x (i, j), fun k rows cols => ?_⟩
  have hk : k < m + 1 := Nat.lt_succ_of_le (by simpa using Fintype.card_le_of_embedding rows)
  have hx' := hx
  simp only [P, map_prod] at hx'
  have hmem := Finset.prod_ne_zero_iff.1 hx' ⟨⟨k, hk⟩, rows, cols⟩ (Finset.mem_univ _)
  rw [RingHom.map_det] at hmem
  have hA : (Matrix.of fun i j => x (i, j)).submatrix rows cols =
      (MvPolynomial.eval x).mapMatrix (X.submatrix rows cols) := by
    ext i j
    simp [X]
  rw [hA]
  exact hmem
