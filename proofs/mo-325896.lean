import OMAStatements.S_mo_325896

open OMA.S_mo_325896 MvPolynomial

theorem mo325896_a (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    f1 k p ^ p = X 0 ^ p - g k p ^ (p ^ 2) := by
  unfold f1
  rw [sub_pow_char, ← pow_mul, ← sq]

noncomputable def mo325896_fwd (k : Type) [Field k] (p : ℕ) :
    Polynomial (Polynomial k) →ₐ[k] MvPolynomial (Fin 2) k :=
  { Polynomial.eval₂RingHom (Polynomial.aeval (f1 k p)).toRingHom (g k p) with
    commutes' := fun r => by
      simp }

noncomputable def mo325896_inv (k : Type) [Field k] (p : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  MvPolynomial.aeval ![(Polynomial.C Polynomial.X : Polynomial (Polynomial k)) + Polynomial.X ^ p,
    -(Polynomial.C Polynomial.X : Polynomial (Polynomial k)) ^ p - Polynomial.X ^ (p ^ 2) +
      Polynomial.X]

theorem mo325896_fwd_C (k : Type) [Field k] (p : ℕ) (q : Polynomial k) :
    mo325896_fwd k p (Polynomial.C q) = Polynomial.aeval (f1 k p) q := by
  simp [mo325896_fwd]

theorem mo325896_fwd_X (k : Type) [Field k] (p : ℕ) :
    mo325896_fwd k p Polynomial.X = g k p := by
  simp [mo325896_fwd]

theorem mo325896_inv_g (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    mo325896_inv k p (g k p) = Polynomial.X := by
  unfold g mo325896_inv
  simp only [map_add, map_pow, MvPolynomial.aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_pow_char, ← pow_mul, ← sq]
  ring

theorem mo325896_equiv (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ e : Polynomial (Polynomial k) ≃ₐ[k] MvPolynomial (Fin 2) k,
      e (Polynomial.C Polynomial.X) = f1 k p ∧ e Polynomial.X = g k p ∧
      ∀ q : Polynomial k, e (Polynomial.C q) = Polynomial.aeval (f1 k p) q := by
  have h1 : (mo325896_fwd k p).comp (mo325896_inv k p) = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [mo325896_inv, AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.zero_eta,
        Fin.isValue, Matrix.cons_val_zero, AlgHom.id_apply]
      simp only [map_add, map_pow, mo325896_fwd_C, mo325896_fwd_X]
      simp only [Polynomial.aeval_X, f1]
      ring
    · simp only [mo325896_inv, AlgHom.comp_apply, MvPolynomial.aeval_X, Fin.mk_one,
        Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, AlgHom.id_apply]
      simp only [map_add, map_sub, map_neg, map_pow, mo325896_fwd_C, mo325896_fwd_X]
      rw [Polynomial.aeval_X, mo325896_a]
      have hg : g k p = X 0 ^ p + X 1 := rfl
      linear_combination hg
  have h2 : (mo325896_inv k p).comp (mo325896_fwd k p) = AlgHom.id k _ := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      show mo325896_inv k p (mo325896_fwd k p (Polynomial.C Polynomial.X)) = Polynomial.C Polynomial.X
      rw [mo325896_fwd_C, Polynomial.aeval_X]
      unfold f1
      rw [map_sub, map_pow, mo325896_inv_g]
      simp [mo325896_inv]
    · show mo325896_inv k p (mo325896_fwd k p Polynomial.X) = Polynomial.X
      rw [mo325896_fwd_X, mo325896_inv_g]
  refine ⟨AlgEquiv.ofAlgHom (mo325896_fwd k p) (mo325896_inv k p) h1 h2, ?_, ?_, ?_⟩
  · show mo325896_fwd k p (Polynomial.C Polynomial.X) = f1 k p
    rw [mo325896_fwd_C, Polynomial.aeval_X]
  · exact mo325896_fwd_X k p
  · intro q
    exact mo325896_fwd_C k p q

noncomputable def mo325896_sig (k : Type) [Field k] (p : ℕ) :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial k :=
  MvPolynomial.aeval ![Polynomial.X, -Polynomial.X ^ p]

noncomputable def mo325896_iota (k : Type) [Field k] :
    Polynomial k →ₐ[k] MvPolynomial (Fin 2) k :=
  Polynomial.aeval (X 0)

theorem mo325896_sig_iota (k : Type) [Field k] (p : ℕ) :
    (mo325896_sig k p).comp (mo325896_iota k) = AlgHom.id k _ := by
  apply Polynomial.algHom_ext
  simp [mo325896_sig, mo325896_iota]

theorem mo325896_sig_gen (k : Type) [Field k] (p : ℕ) :
    mo325896_sig k p (X 0 ^ p + X 1) = 0 := by
  simp [mo325896_sig]

theorem mo325896_mk (k : Type) [Field k] (p : ℕ) :
    (Ideal.Quotient.mkₐ k (Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)})).comp
      ((mo325896_iota k).comp (mo325896_sig k p)) =
    Ideal.Quotient.mkₐ k (Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)}) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [mo325896_sig, mo325896_iota]
  · simp only [AlgHom.comp_apply, mo325896_sig, mo325896_iota, MvPolynomial.aeval_X,
      Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_pow,
      Polynomial.aeval_X]
    simp only [Ideal.Quotient.mkₐ_eq_mk]
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span rfl : (X 0 ^ p + X 1 : MvPolynomial (Fin 2) k) ∈
        Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)})
    rw [map_add, map_pow] at h
    exact neg_eq_of_add_eq_zero_right h

theorem mo325896_quot (k : Type) [Field k] (p : ℕ) :
    Nonempty ((MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)})
      ≃ₐ[k] Polynomial k) := by
  have hI : ∀ a ∈ Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)},
      mo325896_sig k p a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, mo325896_sig_gen, mul_zero]
  refine ⟨AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ _ (mo325896_sig k p) hI)
    ((Ideal.Quotient.mkₐ k _).comp (mo325896_iota k)) ?_ ?_⟩
  · rw [← AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, mo325896_sig_iota]
  · apply Ideal.Quotient.algHom_ext
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, mo325896_mk]
    rfl

theorem mo325896_ker (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    RingHom.ker (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) =
      Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)} := by
  have hg : g k p = X 0 ^ p + X 1 := rfl
  have hgen : (MvPolynomial.aeval ![f1 k p, f2 k p] :
      MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) (X 0 ^ p + X 1) = 0 := by
    simp only [map_add, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mo325896_a]
    unfold f2
    linear_combination (-1 : MvPolynomial (Fin 2) k) * hg
  obtain ⟨e, -, -, he⟩ := mo325896_equiv k p
  apply le_antisymm
  · intro F hF
    have hF' : (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) F = 0 := hF
    have hmk := congrArg (fun φ => φ F) (mo325896_mk k p)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hmk
    have hdiff : F - mo325896_iota k (mo325896_sig k p F) ∈
        Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)} :=
      Ideal.Quotient.eq.mp hmk.symm
    have hker : ∀ a ∈ Ideal.span {(X 0 ^ p + X 1 : MvPolynomial (Fin 2) k)},
        (MvPolynomial.aeval ![f1 k p, f2 k p] :
          MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k) a = 0 := by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      rw [map_mul, hgen, mul_zero]
    have h0 := hker _ hdiff
    rw [map_sub, hF', zero_sub, neg_eq_zero] at h0
    have hTi : (MvPolynomial.aeval ![f1 k p, f2 k p] :
        MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial (Fin 2) k).comp (mo325896_iota k) =
        Polynomial.aeval (f1 k p) := by
      apply Polynomial.algHom_ext
      simp [mo325896_iota]
    have h1 : Polynomial.aeval (f1 k p) (mo325896_sig k p F) = 0 := by
      rw [← hTi]
      exact h0
    rw [← he] at h1
    have h2 : Polynomial.C (mo325896_sig k p F) = 0 := by
      apply e.injective
      rw [h1, map_zero]
    rw [Polynomial.C_eq_zero] at h2
    rw [h2, map_zero, sub_zero] at hdiff
    exact hdiff
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hgen

theorem OMA.solution : type_of% @OMA.S_mo_325896.main := by
  intro k _ p _ _
  have hg : g k p = X 0 ^ p + X 1 := rfl
  refine ⟨?_, ?_, mo325896_ker k p, mo325896_quot k p⟩
  · rw [mo325896_a]
    unfold f2
    linear_combination (-1 : MvPolynomial (Fin 2) k) * hg
  · obtain ⟨e, h1, h2, -⟩ := mo325896_equiv k p
    exact ⟨e, h1, h2⟩
