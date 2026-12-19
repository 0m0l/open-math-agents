import OMAStatements.S_mo_319635

noncomputable section

open CategoryTheory Polynomial

namespace OMA.S_mo_319635

@[simp] lemma rankOne_apply {K : Type*} [Field K] (a x : K) :
    rankOne K a x = a * (x * x) := by
  simp [rankOne, smul_eq_mul]

private lemma parameter_ne_sq (x : K) : x ^ 2 ≠ parameter := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa [parameter] using h.symm)
  have hd := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hx hx, parameter, RatFunc.intDegree_X] at hd
  omega

private lemma polar_zero (a : K) : (rankOne K a).polarBilin = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, rankOne_apply,
    LinearMap.zero_apply]
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    _ = 2 * (a * x * y) := by ring
    _ = 0 := by rw [htwo, zero_mul]

private def rankOnePolynomial {F : Type*} [Field F] (a : F) : F[X] :=
  X ^ 2 - C a

private def generator {F : Type*} [Field F] (a : F) : CliffordAlgebra (rankOne F a) :=
  CliffordAlgebra.ι (rankOne F a) 1

private lemma image_of_rankOne {F : Type*} [Field F] (a x : F) :
    CliffordAlgebra.ι (rankOne F a) x = x • generator a := by
  simpa [generator, smul_eq_mul] using (CliffordAlgebra.ι (rankOne F a)).map_smul x (1 : F)

private lemma generator_sq {F : Type*} [Field F] (a : F) :
    generator a * generator a = algebraMap F _ a := by
  simp [generator, CliffordAlgebra.ι_sq_scalar]

private def rankOneEquiv {F : Type*} [Field F] (a : F) :
    CliffordAlgebra (rankOne F a) ≃ₐ[F] AdjoinRoot (rankOnePolynomial a) := by
  let p := rankOnePolynomial a
  have hadj : (AdjoinRoot.root p) * AdjoinRoot.root p = algebraMap F _ a := by
    have h := AdjoinRoot.eval₂_root p
    change (X ^ 2 - C a : F[X]).eval₂ (AdjoinRoot.of p) (AdjoinRoot.root p) = 0 at h
    simpa [pow_two, sub_eq_zero, AdjoinRoot.algebraMap_eq'] using h
  let toRoot : CliffordAlgebra (rankOne F a) →ₐ[F] AdjoinRoot p :=
    CliffordAlgebra.lift (rankOne F a) ⟨LinearMap.toSpanSingleton F _ (AdjoinRoot.root p), by
      intro x
      change (x • AdjoinRoot.root p) * (x • AdjoinRoot.root p) =
        algebraMap F _ (rankOne F a x)
      rw [smul_mul_smul_comm, hadj, Algebra.smul_def, rankOne_apply, ← map_mul]
      exact congrArg (algebraMap F (AdjoinRoot p)) (mul_comm _ _)⟩
  let evalMap : F[X] →ₐ[F] CliffordAlgebra (rankOne F a) := aeval (generator a)
  have kill : ∀ f : F[X], f ∈ (Ideal.span {p} : Ideal F[X]) → evalMap f = 0 := by
    have hspan : Ideal.span {p} ≤ RingHom.ker evalMap.toRingHom := by
      rw [Ideal.span_le]
      intro f hf
      rcases Set.mem_singleton_iff.mp hf with rfl
      change aeval (generator a) (X ^ 2 - C a) = 0
      rw [map_sub, map_pow, aeval_X, aeval_C, pow_two, generator_sq, sub_self]
    exact fun f hf => hspan hf
  let fromRoot : AdjoinRoot p →ₐ[F] CliffordAlgebra (rankOne F a) :=
    Ideal.Quotient.liftₐ (Ideal.span {p}) evalMap kill
  have hto : toRoot (generator a) = AdjoinRoot.root p := by
    simp only [toRoot, generator, CliffordAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply_one]
  have hfrom : fromRoot (AdjoinRoot.root p) = generator a := by
    change Ideal.Quotient.lift (Ideal.span {p}) evalMap.toRingHom kill
      (Ideal.Quotient.mk (Ideal.span {p}) X) = generator a
    rw [Ideal.Quotient.lift_mk]
    exact aeval_X (generator a)
  exact AlgEquiv.ofAlgHom toRoot fromRoot (by
    apply AdjoinRoot.algHom_ext
    change toRoot (fromRoot (AdjoinRoot.root p)) = AdjoinRoot.root p
    rw [hfrom, hto]) (by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change fromRoot (toRoot (CliffordAlgebra.ι (rankOne F a) x)) = _
    rw [image_of_rankOne, map_smul, map_smul, hto, hfrom]
    exact (image_of_rankOne a x).symm)

private lemma irreducible_parameter : Irreducible (rankOnePolynomial parameter) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hn : (rankOnePolynomial parameter).natDegree = 2 := by
      unfold rankOnePolynomial
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp :
        (C parameter).natDegree < (X ^ 2 : K[X]).natDegree)]
      simp
    simp [hn]
  · intro x hx
    apply parameter_ne_sq x
    simpa [Polynomial.IsRoot, rankOnePolynomial, sub_eq_zero] using hx

private lemma dual_not_equiv_field {R F : Type} [Field R] [Field F] :
    IsEmpty (ModuleCat.{0} (DualNumber R) ≌ ModuleCat.{0} F) := by
  let A := DualNumber R
  let aug : A →ₐ[R] R := TrivSqZeroExt.fstHom R R R
  let I : Ideal A := RingHom.ker aug.toRingHom
  let j : ModuleCat.of A I ⟶ ModuleCat.of A A := ModuleCat.ofHom I.subtype
  have hj : Mono j := (ModuleCat.mono_iff_injective j).2 Subtype.val_injective
  refine ⟨fun e => ?_⟩
  let J := e.functor.map j
  have hJ : Mono J := inferInstanceAs (Mono (e.functor.map j))
  obtain ⟨g, hg⟩ := J.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective J).mp hJ))
  let r := e.functor.preimage (ModuleCat.ofHom g)
  have hr : j ≫ r = 𝟙 _ := by
    apply e.functor.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact (ModuleCat.hom_ext hg).trans (e.functor.map_id _).symm
  let eps : A := DualNumber.eps
  have heps : eps ∈ I := by
    change eps.fst = 0
    exact DualNumber.fst_eps
  let u : I := ⟨eps, heps⟩
  have he : r.hom eps = u := by
    exact congrArg (fun m => m.hom u) hr
  have hmul : eps * (r.hom 1).val = 0 := by
    have hh : (r.hom 1).val.fst = 0 := (r.hom 1).property
    apply TrivSqZeroExt.ext
    · change (0 : R) * (r.hom 1).val.fst = 0
      exact zero_mul _
    · change (0 : R) * (r.hom 1).val.snd + 1 * (r.hom 1).val.fst = 0
      rw [hh, zero_mul, mul_zero, add_zero]
  have hs := congrArg Subtype.val (r.hom.map_smul eps (1 : A))
  change (r.hom (eps * 1)).val = eps * (r.hom 1).val at hs
  rw [mul_one, he, hmul] at hs
  have hz : (1 : R) = 0 := congrArg TrivSqZeroExt.snd hs
  exact one_ne_zero hz

private theorem not_equivalent :
    IsEmpty (ModuleCat.{0} (CliffordAlgebra (rankOne K 0)) ≌
      ModuleCat.{0} (CliffordAlgebra (rankOne K parameter))) := by
  let : Fact (Irreducible (rankOnePolynomial parameter)) := ⟨irreducible_parameter⟩
  have h0 : rankOne K 0 = 0 := by ext x; simp
  rw [h0]
  refine ⟨fun e => (dual_not_equiv_field (R := K) (F := AdjoinRoot (rankOnePolynomial parameter))).elim ?_⟩
  exact ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (CliffordAlgebraDualNumber.equiv (R := K)).toRingEquiv).trans e).trans
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (rankOneEquiv parameter).toRingEquiv).symm

private def polarEquiv {F V M : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup M] [Module F M] (q : QuadraticForm F V)
    (h : IsUnit (2 : Module.End F M)) :
    (CliffordAlgebra q →ₐ[F] Module.End F M) ≃ PolarAction (M := M) q :=
  (CliffordAlgebra.lift q).symm.trans <|
    Equiv.subtypeEquivRight fun c => CliffordAlgebra.forall_mul_self_eq_iff (Q := q) h c

theorem solution :
    ((rankOne K 0).polarBilin = (rankOne K parameter).polarBilin ∧
      IsEmpty (ModuleCat.{0} (CliffordAlgebra (rankOne K 0)) ≌
        ModuleCat.{0} (CliffordAlgebra (rankOne K parameter)))) ∧
    (∀ (F V M : Type) [Field F] [AddCommGroup V] [Module F V]
      [AddCommGroup M] [Module F M] (q : QuadraticForm F V),
      IsUnit (2 : Module.End F M) →
      Nonempty ((CliffordAlgebra (-q) →ₐ[F] Module.End F M) ≃ PolarAction (M := M) (-q))) := by
  refine ⟨⟨(polar_zero 0).trans (polar_zero parameter).symm, not_equivalent⟩, ?_⟩
  intro F V M _ _ _ _ _ q h
  exact ⟨polarEquiv (-q) h⟩

end OMA.S_mo_319635

theorem OMA.solution : type_of% @OMA.S_mo_319635.main :=
  OMA.S_mo_319635.solution
