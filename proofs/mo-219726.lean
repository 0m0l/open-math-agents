import OMAStatements.S_mo_219726

open OMA.S_mo_219726

universe u

private noncomputable def evaluationEquiv {k : Type u} [CommRing k] {n : ℕ}
    (E : Set (MvPolynomial (Fin n) k)) (R : Type u) [CommRing R] [Algebra k R] :
    ((MvPolynomial (Fin n) k ⧸ Ideal.span E) →ₐ[k] R) ≃ Solutions E R := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span E)
  have evalEq (g : (MvPolynomial (Fin n) k ⧸ Ideal.span E) →ₐ[k] R) :
      MvPolynomial.aeval (fun i => g (q (MvPolynomial.X i))) = g.comp q :=
    (MvPolynomial.aeval_unique (g.comp q)).symm
  have vanishes (x : Solutions E R) (p : MvPolynomial (Fin n) k)
      (hp : p ∈ Ideal.span E) : MvPolynomial.aeval x.val p = 0 :=
    (Ideal.span_le.mpr (fun f hf => x.property f hf) :
      Ideal.span E ≤ RingHom.ker (MvPolynomial.aeval x.val).toRingHom) hp
  refine
    { toFun := fun g => ⟨fun i => g (q (MvPolynomial.X i)), ?_⟩
      invFun := fun x => Ideal.Quotient.liftₐ (Ideal.span E) (MvPolynomial.aeval x.val) (vanishes x)
      left_inv := ?_
      right_inv := ?_ }
  · intro p hp
    rw [evalEq, AlgHom.comp_apply]
    have hq : q p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hp)
    rw [hq, map_zero]
  · intro g
    apply Ideal.Quotient.algHom_ext k
    rw [Ideal.Quotient.liftₐ_comp]
    exact evalEq g
  · intro x
    apply Subtype.ext
    funext i
    change ((Ideal.Quotient.liftₐ (Ideal.span E) (MvPolynomial.aeval x.val) (vanishes x)).comp q)
      (MvPolynomial.X i) = x.val i
    rw [Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

private theorem evaluationEquiv_natural {k : Type u} [CommRing k] {n : ℕ}
    (E : Set (MvPolynomial (Fin n) k)) {R T : Type u}
    [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] T) (g : (MvPolynomial (Fin n) k ⧸ Ideal.span E) →ₐ[k] R) :
    evaluationEquiv E T (f.comp g) = mapSolutions E f (evaluationEquiv E R g) :=
  Subtype.ext rfl

theorem OMA.solution : type_of% @OMA.S_mo_219726.main := by
  intro k _ n m E F
  let es : Set (MvPolynomial (Fin n) k) := ↑E
  let fs : Set (MvPolynomial (Fin m) k) := ↑F
  let A := MvPolynomial (Fin n) k ⧸ Ideal.span es
  let B := MvPolynomial (Fin m) k ⧸ Ideal.span fs
  refine ⟨⟨evaluationEquiv es, fun _ _ _ _ _ _ f g => evaluationEquiv_natural es f g⟩, ?_⟩
  rintro ⟨e, he⟩
  let homEquiv (R : Type _) [CommRing R] [Algebra k R] :
      (A →ₐ[k] R) ≃ (B →ₐ[k] R) :=
    ((evaluationEquiv es R).trans (e R)).trans (evaluationEquiv fs R).symm
  have natural (R T : Type _) [CommRing R] [Algebra k R] [CommRing T] [Algebra k T]
      (f : R →ₐ[k] T) (g : A →ₐ[k] R) :
      homEquiv T (f.comp g) = f.comp (homEquiv R g) := by
    apply (evaluationEquiv fs T).injective
    simp only [homEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [evaluationEquiv_natural es f g, evaluationEquiv_natural fs f _, Equiv.apply_symm_apply]
    exact he R T f _
  let bToA : B →ₐ[k] A := homEquiv A (AlgHom.id k A)
  let aToB : A →ₐ[k] B := (homEquiv B).symm (AlgHom.id k B)
  have ha : homEquiv B aToB = AlgHom.id k B :=
    (homEquiv B).apply_symm_apply _
  have hab : aToB.comp bToA = AlgHom.id k B := by
    simpa only [AlgHom.comp_id, ha] using (natural A B aToB (AlgHom.id k A)).symm
  have hba : bToA.comp aToB = AlgHom.id k A := by
    apply (homEquiv A).injective
    simpa only [ha, AlgHom.comp_id] using natural B A bToA aToB
  exact ⟨AlgEquiv.ofAlgHom aToB bToA hab hba⟩
