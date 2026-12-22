import OMAStatements.S_mo_385266

-- Crux (the characteristic-zero local Jacobian criterion).
-- For every universe u and every commutative ring A : Type u with an algebra
-- structure over ℚ that is essentially of finite type, and every prime ideal
-- p of A, IsRegularLocalRing (Localization.AtPrime p) holds if and only if
-- Algebra.FormallySmooth ℚ (Localization.AtPrime p) holds.

open OMA.S_mo_385266 IsLocalRing
open scoped TensorProduct

noncomputable section

namespace MO385266

private lemma eval_factor {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I A n x)
  have ha' : AdicCompletion.eval I A m x = Ideal.Quotient.mk _ a := by
    change _ = x.val n at ha
    change x.val m = _
    rw [← AdicCompletion.transitionMap_comp_eval_apply I A hmn, ← ha]
    exact AdicCompletion.transitionMap_ideal_mk I hmn a
  have hm' : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk _ a := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ha']
    rfl
  have hn' : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ a := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ← ha]
    rfl
  rw [hm', hn']
  rfl

private def completionEquivOfQuotients {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B)
    (e : ∀ n : ℕ, (A ⧸ I ^ n) ≃+* (B ⧸ J ^ n))
    (h : ∀ {m n : ℕ} (hmn : m ≤ n) (x : A ⧸ I ^ n),
      Ideal.Quotient.factorPow J hmn (e n x) = e m (Ideal.Quotient.factorPow I hmn x)) :
    AdicCompletion I A ≃+* AdicCompletion J B := by
  let f := AdicCompletion.liftRingHom J
    (fun n ↦ (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom)
    (fun hmn ↦ by
      ext1 x
      exact (h hmn _).trans (congrArg _ (eval_factor I hmn x)))
  let g := AdicCompletion.liftRingHom I
    (fun n ↦ (e n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom)
    (fun {m n} hmn ↦ by
      ext1 x
      apply (e m).injective
      change e m (Ideal.Quotient.factorPow I hmn
        ((e n).symm (AdicCompletion.evalₐ J n x))) =
          e m ((e m).symm (AdicCompletion.evalₐ J m x))
      rw [RingEquiv.apply_symm_apply]
      simpa only [RingEquiv.apply_symm_apply, eval_factor J hmn] using
        (h hmn ((e n).symm (AdicCompletion.evalₐ J n x))).symm)
  exact RingEquiv.ofRingHom f g
    (by
      ext1 x
      apply AdicCompletion.ext_evalₐ
      intro n
      change AdicCompletion.evalₐ J n (f (g x)) = _
      dsimp only [f]
      rw [AdicCompletion.evalₐ_liftRingHom]
      change e n (AdicCompletion.evalₐ I n (g x)) = _
      dsimp only [g]
      rw [AdicCompletion.evalₐ_liftRingHom]
      exact (e n).apply_symm_apply _)
    (by
      ext1 x
      apply AdicCompletion.ext_evalₐ
      intro n
      change AdicCompletion.evalₐ I n (g (f x)) = _
      dsimp only [g]
      rw [AdicCompletion.evalₐ_liftRingHom]
      change (e n).symm (AdicCompletion.evalₐ J n (f x)) = _
      dsimp only [f]
      rw [AdicCompletion.evalₐ_liftRingHom]
      exact (e n).symm_apply_apply _)

abbrev P := MvPolynomial Unit ℚ
abbrev mP : Ideal P := MvPolynomial.idealOfVars Unit ℚ

private lemma span_eq_mP : Ideal.span {MvPolynomial.X ()} = mP := by
  change Ideal.span {MvPolynomial.X ()} =
    Ideal.span (Set.range (MvPolynomial.X : Unit → P))
  rw [Set.range_unique]

private instance : mP.IsMaximal := by
  let e := (MvPolynomial.uniqueAlgEquiv ℚ Unit).toRingEquiv
  have he : mP.map e.toRingHom = Ideal.span {Polynomial.X} := by
    rw [← span_eq_mP, Ideal.map_span]
    simp [e, MvPolynomial.uniqueAlgEquiv_apply]
  rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := mP), he]
  letI : (Ideal.span {Polynomial.X (R := ℚ)}).IsMaximal :=
    Polynomial.prime_X.isMaximal_span_singleton
  exact Ideal.comap_isMaximal_of_surjective e.toRingHom e.surjective

abbrev R₀ := Localization.AtPrime mP

private def completedR₀Equiv : PowerSeries ℚ ≃+* Completion R₀ :=
  (MvPowerSeries.toAdicCompletionAlgEquiv Unit ℚ).toRingEquiv.trans <|
    completionEquivOfQuotients mP (maximalIdeal R₀)
      (fun n ↦ (IsLocalization.AtPrime.equivQuotMaximalIdealPow mP R₀ n).toRingEquiv)
      (fun hmn x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl)

private instance : IsPrincipalIdealRing (Completion R₀) :=
  IsPrincipalIdealRing.of_surjective completedR₀Equiv.toRingHom completedR₀Equiv.surjective

private instance : IsDomain (Completion R₀) :=
  completedR₀Equiv.isDomain_iff.mp inferInstance

private instance : IsPrincipalIdealRing P :=
  IsPrincipalIdealRing.of_surjective (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm.toRingHom
    (MvPolynomial.uniqueAlgEquiv ℚ Unit).symm.surjective


private abbrev S₀ := Completion R₀

private lemma geom_regular_of_charZero (k A : Type*) [Field k] [CharZero k]
    [CommRing A] [Algebra k A] [IsRegularRing A] : GeometricallyRegular k A := by
  intro K _ _ _ _
  let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K)
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K)
  let e' : K ⊗[k] A ≃ₐ[k] A :=
    (Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : A ≃ₐ[k] A)).trans
      (Algebra.TensorProduct.lid k A)
  exact IsRegularRing.of_ringEquiv e'.symm.toRingEquiv

private lemma regular_of_dvr {R S : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra ℚ R] [CommRing S] [IsLocalRing S] [IsDomain S]
    [IsPrincipalIdealRing S] [Algebra R S] [Module.Flat R S]
    (hm : ExtendedIdeal R S = maximalIdeal S) : RegularAlgebra R S := by
  refine ⟨inferInstance, fun p hp ↦ ?_⟩
  letI : Algebra ℚ p.ResidueField := ((algebraMap R p.ResidueField).comp
    (algebraMap ℚ R)).toAlgebra
  letI : CharZero p.ResidueField :=
    charZero_of_injective_algebraMap (algebraMap ℚ p.ResidueField).injective
  letI : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  have hreg : IsRegularRing (p.Fiber S) := by
    by_cases h : p = ⊥
    · subst p
      let M := Algebra.algebraMapSubmonoid S (⊥ : Ideal R).primeCompl
      let T := Localization M
      let e : (⊥ : Ideal R).Fiber S ≃+* T :=
        (Ideal.Fiber.algEquivAux₁ (S := S) (⊥ : Ideal R)).toRingEquiv.trans
          ((Ideal.quotEquivOfEq (by rw [Ideal.map_bot, Ideal.map_bot])).trans
            (RingEquiv.quotientBot T))
      letI : IsDomain T := IsLocalization.isDomain_localization (M := M)
        (map_le_nonZeroDivisors_of_injective _ (FaithfulSMul.algebraMap_injective R S)
          (Ideal.primeCompl_le_nonZeroDivisors _))
      exact IsRegularRing.of_ringEquiv e.symm
    · have hmax : p = maximalIdeal R :=
        eq_maximalIdeal (IsPrime.to_maximal_ideal h)
      subst p
      let M := Algebra.algebraMapSubmonoid S (maximalIdeal R).primeCompl
      let T := Localization M
      let e : S ≃ₐ[S] T := IsLocalization.atUnits S M (by
        rintro _ ⟨r, hr, rfl⟩
        exact (notMem_maximalIdeal.mp hr).map (algebraMap R S))
      let e₁ : T ⧸ (ExtendedIdeal R S).map (algebraMap S T) ≃+*
          T ⧸ (maximalIdeal S).map (algebraMap S T) :=
        Ideal.quotEquivOfEq (congrArg (Ideal.map (algebraMap S T)) hm)
      let e₂ : T ⧸ (maximalIdeal S).map (algebraMap S T) ≃+* ResidueField S :=
        Ideal.quotientEquiv _ _ e.toRingEquiv.symm (by
          change maximalIdeal S =
            ((maximalIdeal S).map e.toRingEquiv.toRingHom).map e.toRingEquiv.symm.toRingHom
          rw [Ideal.map_map]
          change maximalIdeal S = (maximalIdeal S).map
            ((e.toRingEquiv.symm : T →+* S).comp (e.toRingEquiv : S →+* T))
          rw [RingEquiv.symm_comp, Ideal.map_id])
      let e' : (maximalIdeal R).Fiber S ≃+* ResidueField S :=
        (Ideal.Fiber.algEquivAux₁ (S := S) (maximalIdeal R)).toRingEquiv.trans (e₁.trans e₂)
      exact IsRegularRing.of_ringEquiv e'.symm
  exact geom_regular_of_charZero _ _

private lemma completionMap_of_equiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] (e : Completion R ≃ₐ[R] S)
    (x : Completion R) :
    completionMap R S x = AdicCompletion.of (ExtendedIdeal R S) S (e x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  let I := maximalIdeal R
  let J := ExtendedIdeal R S
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.eval I R n x)
  have hr' : AdicCompletion.evalₐ I n x = Ideal.Quotient.mk _ r := by
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), ← hr]
    rfl
  rw [AdicCompletion.evalₐ_of]
  have hcomp : AdicCompletion.evalₐ J n (completionMap R S x) =
      quotientBaseChange R S n (AdicCompletion.evalₐ I n x) := by
    unfold completionMap
    rw [AdicCompletion.evalₐ_liftAlgHom]
    · rfl
    · intro m n hmn
      ext1 x
      change Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)
        (quotientBaseChange R S n (AdicCompletion.evalₐ I n x)) =
          quotientBaseChange R S m (AdicCompletion.evalₐ I m x)
      rw [← eval_factor I hmn x]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
      rw [← ha]
      rfl
  rw [hcomp]
  rw [hr']
  change Ideal.Quotient.mk (J ^ n) (algebraMap R S r) = Ideal.Quotient.mk _ (e x)
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  have hmem : algebraMap R (Completion R) r - x ∈
      (ExtendedIdeal R (Completion R)) ^ n := by
    rw [← Ideal.map_pow, ← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval I.fg_of_isNoetherianRing]
    change AdicCompletion.eval I R n ((AdicCompletion.of I R) r - x) = 0
    rw [map_sub, sub_eq_zero, ← hr]
    rfl
  have heq : ((ExtendedIdeal R (Completion R)) ^ n).map e.toRingHom = J ^ n := by
    rw [← Ideal.map_pow, Ideal.map_map]
    have he' : e.toRingHom.comp (algebraMap R (Completion R)) = algebraMap R S := by
      exact RingHom.ext e.commutes
    rw [he', Ideal.map_pow]
  rw [← heq, ← e.commutes r, ← map_sub]
  exact Ideal.mem_map_of_mem e.toRingHom hmem

private lemma comparison_tmul_of_equiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] (e : Completion R ≃ₐ[R] S)
    (x : Completion R) (y : S) :
    comparisonMap R S (x ⊗ₜ[R] y) =
      AdicCompletion.of (ExtendedIdeal R S) S (e x * y) := by
  simp only [comparisonMap, Algebra.TensorProduct.lift_tmul, completionMap_of_equiv e]
  rfl

private lemma countable_localization (A B : Type*) [CommRing A] [CommRing B]
    [Algebra A B] [Countable A] (M : Submonoid A) [IsLocalization M B] : Countable B :=
  Function.Surjective.countable (f := fun x : A × M ↦ IsLocalization.mk' B x.1 x.2)
    (fun b ↦ by obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.mk'_surjective M b; exact ⟨(x, y), h⟩)

private instance : Countable R₀ := by
  letI : Countable (Polynomial ℚ) :=
    Cardinal.mk_le_aleph0_iff.mp
      (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  letI : Countable P := (MvPolynomial.uniqueAlgEquiv ℚ Unit).injective.countable
  exact countable_localization P R₀ mP.primeCompl

private instance : Uncountable S₀ := by
  let f : (ℕ → Bool) → PowerSeries ℚ := fun bits ↦
    PowerSeries.mk fun n ↦ if bits n then 1 else 0
  have hf : Function.Injective f := by
    intro a b hab
    funext n
    have hh := congrArg (PowerSeries.coeff n) hab
    simp only [f, PowerSeries.coeff_mk] at hh
    cases ha : a n <;> cases hb : b n <;> simp_all
  letI : Uncountable (ℕ → Bool) := by
    rw [uncountable_iff_forall_not_surjective]
    intro g hg
    obtain ⟨n, hn⟩ := hg (fun n ↦ !(g n n))
    have hh := congrFun hn n
    cases h : g n n <;> simp [h] at hh
  exact (completedR₀Equiv.injective.comp hf).uncountable

private lemma exists_transcendental (R S : Type*) [CommRing R] [IsDomain R] [Countable R]
    [CommRing S] [IsDomain S] [Uncountable S] [Algebra R S] [Module.IsTorsionFree R S] :
    ∃ x : S, Transcendental R x := by
  by_contra! h
  have hc := Algebraic.countable R S
  rw [show {x : S | IsAlgebraic R x} = Set.univ from
    Set.eq_univ_of_forall (fun x ↦ not_not.mp (h x))] at hc
  exact not_countable (Set.countable_univ_iff.mp hc)


open scoped nonZeroDivisors

set_option maxHeartbeats 2000000 in
private lemma diagonal_nonZeroDivisors {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Flat R S]
    (x : S) (hx : Transcendental R x) :
    ((1 : S) ⊗ₜ[R] x - x ⊗ₜ[R] (1 : S)) ∈ (S ⊗[R] S)⁰ := by
  let L := FractionRing S
  let ι : S →ₐ[R] L := IsScalarTower.toAlgHom R S L
  let j : S ⊗[R] S →ₐ[R] L ⊗[R] L := Algebra.TensorProduct.map ι ι
  have hι : Function.Injective ι := IsFractionRing.injective S L
  have hj : Function.Injective j :=
    TensorProduct.map_injective_of_flat_flat_of_isDomain ι.toLinearMap ι.toLinearMap hι hι
  let T := MvPolynomial Unit R
  let g : T →ₐ[R] L := MvPolynomial.aeval (fun _ : Unit ↦ ι x)
  have hg : Function.Injective g := by
    have hx' : Transcendental R (ι x) :=
      (transcendental_ringHom_iff_of_comp_eq (RingEquiv.refl R) ι hι (by ext; simp)).mpr hx
    exact algebraicIndependent_iff_injective_aeval.mp
      (algebraicIndependent_unique_type_iff.mpr hx')
  let K := FractionRing T
  let k : K →+* L := IsFractionRing.lift (K := K) (g := g.toRingHom) hg
  have hk : k.Flat := by
    letI : Algebra K L := k.toAlgebra
    exact Module.Flat.of_free
  have hflat : g.toRingHom.Flat := by
    have heq : k.comp (algebraMap T K) = g.toRingHom := by
      apply RingHom.ext
      intro a
      change k (algebraMap T K a) = g a
      exact IsFractionRing.lift_algebraMap (A := T) (K := K) (g := g.toRingHom) hg a
    have hTK : (algebraMap T K).Flat :=
      RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K T⁰)
    exact heq ▸ hTK.comp hk
  let f : L ⊗[R] T →ₐ[L] L ⊗[R] L := Algebra.TensorProduct.lTensor L g
  have hf : f.toRingHom.Flat := RingHom.Flat.lTensor (S := R) L hflat
  let z : L ⊗[R] T := (1 : L) ⊗ₜ[R] (MvPolynomial.X ()) - ι x ⊗ₜ[R] (1 : T)
  have hz : z ∈ (L ⊗[R] T)⁰ := by
    let e := MvPolynomial.algebraTensorAlgEquiv (σ := Unit) R L
    letI : IsDomain (L ⊗[R] T) := e.toRingEquiv.isDomain_iff.mpr inferInstance
    rw [mem_nonZeroDivisors_iff_ne_zero]
    intro eq
    have hL : e (ι x ⊗ₜ[R] (1 : T)) = MvPolynomial.C (ι x) := by
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
      simp [MvPolynomial.smul_eq_C_mul]
    have hR : e ((1 : L) ⊗ₜ[R] MvPolynomial.X ()) = MvPolynomial.X () := by
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
      simp
    have h' : e z = 0 := by rw [eq, map_zero]
    change e ((1 : L) ⊗ₜ[R] MvPolynomial.X () - ι x ⊗ₜ[R] (1 : T)) = 0 at h'
    rw [map_sub, hR, hL] at h'
    have h := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) h'
    have hn : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 := by
      intro hh
      have := congrArg (fun a : Unit →₀ ℕ ↦ a ()) hh
      simp at this
    simp [MvPolynomial.coeff_C, hn] at h
  letI : Algebra (L ⊗[R] T) (L ⊗[R] L) := f.toRingHom.toAlgebra
  haveI : Module.Flat (L ⊗[R] T) (L ⊗[R] L) := hf
  have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := L ⊗[R] L) hz
  refine mem_nonZeroDivisors_iff_left.mpr (fun y hy ↦ hj ?_)
  have hzy : f z = j ((1 : S) ⊗ₜ[R] x - x ⊗ₜ[R] (1 : S)) := by
    dsimp only [z]
    rw [map_sub, map_sub]
    change (1 : L) ⊗ₜ[R] g (MvPolynomial.X ()) - ι x ⊗ₜ[R] g 1 =
      ι 1 ⊗ₜ[R] ι x - ι x ⊗ₜ[R] ι 1
    have hgX : g (MvPolynomial.X ()) = ι x := by
      exact MvPolynomial.aeval_X (fun _ : Unit ↦ ι x) ()
    rw [hgX, map_one, map_one]
  apply hr
  change f z * j y = f z * j 0
  rw [hzy, ← map_mul, hy, map_zero, mul_zero]

private lemma comparison_not_flat_of_equiv {R S : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [Countable R] [CommRing S] [Algebra R S]
    [IsLocalRing S] [IsDomain (Completion R)] [Uncountable (Completion R)]
    (e : Completion R ≃ₐ[R] S) (hJ : ExtendedIdeal R S = maximalIdeal S) :
    ¬ (comparisonMap R S).toRingHom.Flat := by
  obtain ⟨x, hx⟩ := exists_transcendental R (Completion R)
  let d : Completion R ⊗[R] S := 1 ⊗ₜ[R] e x - x ⊗ₜ[R] 1
  let e' := Algebra.TensorProduct.congr (AlgEquiv.refl : Completion R ≃ₐ[R] Completion R) e.symm
  have hd : d ∈ (Completion R ⊗[R] S)⁰ := by
    refine mem_nonZeroDivisors_iff_left.mpr (fun y hy ↦ e'.injective ?_)
    have hdz : e' d ∈ (Completion R ⊗[R] Completion R)⁰ := by
      simpa [d, e'] using diagonal_nonZeroDivisors x hx
    exact (mem_nonZeroDivisors_iff_left.mp hdz) _ (by rw [← map_mul, hy, map_zero])
  let f := (comparisonMap R S).toRingHom
  letI : Algebra (Completion R ⊗[R] S) (CompletedAlgebra R S) := f.toAlgebra
  intro hf
  haveI : Module.Flat (Completion R ⊗[R] S) (CompletedAlgebra R S) := hf
  haveI : Nontrivial (CompletedAlgebra R S) := by
    unfold CompletedAlgebra
    rw [hJ]
    exact (AdicCompletion.evalOneₐ (maximalIdeal S)).toRingHom.domain_nontrivial
  have hkill : f d = 0 := by
    change (comparisonMap R S) d = 0
    simp [d, comparison_tmul_of_equiv e]
  apply one_ne_zero (α := CompletedAlgebra R S)
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := CompletedAlgebra R S) hd
  change f d * 1 = f d * 0
  rw [hkill, zero_mul, zero_mul]

universe u v

private def completionCongr {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (e : A ≃+* B) : Completion A ≃+* Completion B :=
  completionEquivOfQuotients (maximalIdeal A) (maximalIdeal B)
    (fun n ↦ Ideal.quotientEquiv _ _ e (by
      rw [Ideal.map_pow]
      exact congrArg (fun J : Ideal B ↦ J ^ n) (IsLocalRing.map_ringEquiv_maximalIdeal e).symm))
    (fun h x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

private lemma completionCongr_algebraMap {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (e : A ≃+* B) (x : A) :
    completionCongr e (algebraMap A (Completion A) x) =
      algebraMap B (Completion B) (e x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  simp only [completionCongr, completionEquivOfQuotients, RingEquiv.ofRingHom_apply,
    AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply, AlgHom.coe_toRingHom,
    AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, Ideal.quotientEquiv_mk]
  rfl

private abbrev R₁ := ULift.{u} R₀
private abbrev S₁ := ULift.{v} S₀

private instance : IsLocalRing R₁.{u} :=
  (ULift.ringEquiv : R₁.{u} ≃+* R₀).symm.isLocalRing

private instance : IsLocalRing S₁.{v} :=
  (ULift.ringEquiv : S₁.{v} ≃+* S₀).symm.isLocalRing

private instance : IsPrincipalIdealRing R₁.{u} :=
  IsPrincipalIdealRing.of_surjective (ULift.ringEquiv : R₁.{u} ≃+* R₀).symm.toRingHom
    (ULift.ringEquiv : R₁.{u} ≃+* R₀).symm.surjective

private instance : IsPrincipalIdealRing S₁.{v} :=
  IsPrincipalIdealRing.of_surjective (ULift.ringEquiv : S₁.{v} ≃+* S₀).symm.toRingHom
    (ULift.ringEquiv : S₁.{v} ≃+* S₀).symm.surjective

private instance : IsDomain R₁.{u} :=
  (ULift.ringEquiv : R₁.{u} ≃+* R₀).isDomain_iff.mpr inferInstance

private instance : IsDomain S₁.{v} :=
  (ULift.ringEquiv : S₁.{v} ≃+* S₀).isDomain_iff.mpr inferInstance

private instance : Algebra R₁.{u} S₁.{v} := ULift.algebra' R₀ S₁.{v}

private def completionEquivLift : Completion R₁.{u} ≃ₐ[R₁.{u}] S₁.{v} where
  __ := (completionCongr (ULift.ringEquiv : R₁.{u} ≃+* R₀)).trans ULift.ringEquiv.symm
  commutes' r := by
    change ULift.up (completionCongr ULift.ringEquiv (algebraMap R₁.{u} _ r)) =
      ULift.up (algebraMap R₀ S₀ r.down)
    rw [completionCongr_algebraMap]
    rfl

private lemma comparison_not_flat_lift :
    ¬ (comparisonMap R₁.{u} S₁.{v}).toRingHom.Flat := by
  let e := completionEquivLift.{u, v}
  letI : IsDomain (Completion R₁.{u}) := e.toRingEquiv.isDomain_iff.mpr inferInstance
  letI : Uncountable (Completion R₁.{u}) :=
    (e.symm.injective.comp (ULift.ringEquiv : S₁.{v} ≃+* S₀).symm.injective).uncountable
  apply comparison_not_flat_of_equiv e
  change Ideal.map (algebraMap R₁.{u} S₁.{v}) (maximalIdeal R₁.{u}) = _
  have he' : e.toRingHom.comp (algebraMap R₁.{u} (Completion R₁.{u})) =
      algebraMap R₁.{u} S₁.{v} := RingHom.ext e.commutes
  rw [← he', ← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map]
  exact IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv

private instance : IsPrincipalIdealRing (Completion R₁.{u}) :=
  IsPrincipalIdealRing.of_surjective (completionCongr
    (ULift.ringEquiv : R₁.{u} ≃+* R₀)).symm.toRingHom (completionCongr
    (ULift.ringEquiv : R₁.{u} ≃+* R₀)).symm.surjective

private instance : IsDomain (Completion R₁.{u}) :=
  (completionCongr (ULift.ringEquiv : R₁.{u} ≃+* R₀)).isDomain_iff.mpr inferInstance

private instance : Algebra.EssFiniteType ℚ R₀ :=
  have : Algebra.EssFiniteType P R₀ := Algebra.EssFiniteType.of_isLocalization R₀ mP.primeCompl
  Algebra.EssFiniteType.comp ℚ P R₀

private instance : Algebra.EssFiniteType ℚ R₁.{u} := by
  have : Algebra.FiniteType R₀ R₁.{u} :=
    Algebra.FiniteType.of_surjective (Algebra.ofId R₀ R₁.{u})
      (ULift.ringEquiv : R₁.{u} ≃+* R₀).symm.surjective
  exact Algebra.EssFiniteType.comp ℚ R₀ R₁.{u}

private lemma regular_lift : RegularAlgebra R₁.{u} S₁.{v} := by
  let e := completionEquivLift.{u, v}
  haveI : Module.Flat R₁.{u} S₁.{v} := by
    exact Module.Flat.of_linearEquiv (M := Completion R₁.{u}) (N := S₁.{v}) e.symm.toLinearEquiv
  apply regular_of_dvr
  change Ideal.map (algebraMap R₁.{u} S₁.{v}) (maximalIdeal R₁.{u}) = _
  have he' : e.toRingHom.comp (algebraMap R₁.{u} (Completion R₁.{u})) =
      algebraMap R₁.{u} S₁.{v} := RingHom.ext e.commutes
  rw [← he', ← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map]
  exact IsLocalRing.map_ringEquiv_maximalIdeal e.toRingEquiv

private lemma isDomain_of_prime_element_avoiding_minimal_prime
    {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (x : A)
    [(Ideal.span {x}).IsPrime] (p : Ideal A) [p.IsPrime] (hp : p ≤ Ideal.span {x})
    (hx : x ∉ p) : IsDomain A := by
  classical
  let I : Ideal A := Ideal.span {x}
  have hi : I ≠ ⊤ := Ideal.IsPrime.ne_top'
  have divide (a : A) (ha : a ≠ 0) : ∃ (n : ℕ) (b : A), b ∉ I ∧ a = x ^ n * b := by
    have hex : ∃ n : ℕ, a ∉ I ^ n := by
      by_contra! h
      apply ha
      have hm : a ∈ ⨅ n : ℕ, I ^ n := (Submodule.mem_iInf _).mpr h
      rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing I hi, Submodule.mem_bot] at hm
    let k := Nat.find hex
    have hk : a ∉ I ^ k := Nat.find_spec hex
    have hk0 : k ≠ 0 := by
      intro h
      simp [h, Ideal.one_eq_top] at hk
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hna : a ∈ I ^ n := by
      by_contra h
      have := Nat.find_min' hex h
      omega
    obtain ⟨b, hb⟩ : x ^ n ∣ a := by
      simpa only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hna
    refine ⟨n, b, ?_, hb⟩
    intro hbI
    apply hk
    rw [hn, pow_succ, hb]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n) hbI
  have hnz : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra! h
    obtain ⟨n, a', ha', rfl⟩ := divide a h.1
    obtain ⟨m, b', hb', rfl⟩ := divide b h.2
    have hpow (k : ℕ) : x ^ k ∉ p := by
      cases k with
      | zero => simpa using ((Ideal.ne_top_iff_one p).mp (show p ≠ ⊤ from Ideal.IsPrime.ne_top'))
      | succ k => exact fun hk ↦ hx ((‹p.IsPrime›.pow_mem_iff_mem _ (Nat.succ_pos _)).mp hk)
    have hz : (x ^ n * a') * (x ^ m * b') ∈ p := hab ▸ p.zero_mem
    rcases ‹p.IsPrime›.mem_or_mem hz with ha | hb
    · exact ha' (hp ((‹p.IsPrime›.mem_or_mem ha).resolve_left (hpow n)))
    · exact hb' (hp ((‹p.IsPrime›.mem_or_mem hb).resolve_left (hpow m)))
  letI : NoZeroDivisors A := ⟨hnz _ _⟩
  exact NoZeroDivisors.to_isDomain A

private lemma local_quotient_cotangent
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
    (hf : Function.Surjective (algebraMap A B)) :
    (RingHom.ker (algebraMap A B) ≤ maximalIdeal A ^ 2 →
      Module.finrank (ResidueField B) (CotangentSpace B) =
        Module.finrank (ResidueField A) (CotangentSpace A)) ∧
    (¬ RingHom.ker (algebraMap A B) ≤ maximalIdeal A ^ 2 →
      Module.finrank (ResidueField B) (CotangentSpace B) <
        Module.finrank (ResidueField A) (CotangentSpace A)) := by
  letI : IsLocalHom (algebraMap A B) := IsLocalHom.of_surjective _ hf
  have hmax := IsLocalRing.maximalIdeal_comap (algebraMap A B)
  have hker : RingHom.ker (algebraMap A B) ≤ maximalIdeal A := by
    rw [← hmax, RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have heq : (maximalIdeal B).comap (algebraMap A B) =
      RingHom.ker (algebraMap A B) ⊔ maximalIdeal A :=
    hmax.trans (sup_eq_right.mpr hker).symm
  let f := Ideal.mapCotangent (maximalIdeal A) (maximalIdeal B) (Algebra.ofId A B)
    (le_of_le_of_eq le_sup_right heq.symm)
  letI : Module (ResidueField A) (CotangentSpace B) :=
    Module.compHom (CotangentSpace B) (algebraMap (ResidueField A) (ResidueField B))
  haveI : IsScalarTower (ResidueField A) (ResidueField B) (CotangentSpace B) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hTower : IsScalarTower A (ResidueField B) (CotangentSpace B) :=
    IsScalarTower.to₁₃₄ A B (ResidueField B) (CotangentSpace B)
  haveI : IsScalarTower A (ResidueField A) (CotangentSpace B) :=
    IsScalarTower.of_algebraMap_smul fun a x => by
      calc
        algebraMap A (ResidueField A) a • x =
          algebraMap (ResidueField A) (ResidueField B) (algebraMap A (ResidueField A) a) • x :=
            (IsScalarTower.algebraMap_smul (ResidueField B) _ _).symm
        _ = algebraMap A (ResidueField B) a • x := by rw [← IsScalarTower.algebraMap_apply]
        _ = a • x := IsScalarTower.algebraMap_smul (ResidueField B) a x
  let g : CotangentSpace A →ₗ[ResidueField A] CotangentSpace B :=
    { toAddHom := f.toAddHom
      map_smul' := fun k x => by
        obtain ⟨a, rfl⟩ := residue_surjective k
        change f (residue A a • x) = residue A a • f x
        change f (algebraMap A (ResidueField A) a • x) = algebraMap A (ResidueField A) a • f x
        rw [IsScalarTower.algebraMap_smul (ResidueField A) a x,
          IsScalarTower.algebraMap_smul (ResidueField A) a (f x), map_smul] }
  have hs : Function.Surjective g := Ideal.mapCotangent_surjective_of_comap_eq hf heq
  have hsurjK : Function.Surjective (algebraMap (ResidueField A) (ResidueField B)) := by
    intro b
    obtain ⟨b, rfl⟩ := residue_surjective b
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨residue A a, rfl⟩
  have hK : Module.finrank (ResidueField A) (ResidueField B) = 1 :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).2
      ⟨(algebraMap (ResidueField A) (ResidueField B)).injective, hsurjK⟩
  have hrank : Module.finrank (ResidueField A) (CotangentSpace B) =
      Module.finrank (ResidueField B) (CotangentSpace B) := by
    rw [← Module.finrank_mul_finrank (ResidueField A) (ResidueField B), hK, one_mul]
  have hlinear : Module.finrank (ResidueField B) (CotangentSpace B) +
      Module.finrank (ResidueField A) g.ker =
        Module.finrank (ResidueField A) (CotangentSpace A) := by
    have hR : g.range = ⊤ := LinearMap.range_eq_top.mpr hs
    have h := g.finrank_range_add_finrank_ker
    rw [hR, finrank_top, hrank] at h
    exact h
  have hzero : g.ker = ⊥ ↔ RingHom.ker (algebraMap A B) ≤ maximalIdeal A ^ 2 := by
    rw [← (Submodule.restrictScalars_injective A ..).eq_iff]
    change f.ker = ⊥ ↔ _
    change (Ideal.mapCotangent (maximalIdeal A) (maximalIdeal B) (Algebra.ofId A B)
      (le_of_le_of_eq le_sup_right heq.symm)).ker = ⊥ ↔ _
    rw [Ideal.mapCotangent_ker_of_surjective hf heq, ← le_bot_iff, Submodule.map_le_iff_le_comap]
    constructor
    · intro h x hx
      have hx' : x ∈ maximalIdeal A := hker hx
      have hz := h (show (⟨x, hx'⟩ : maximalIdeal A) ∈
        Submodule.comap (maximalIdeal A).subtype
          (RingHom.ker (algebraMap A B) ⊓ maximalIdeal A) from ⟨hx, hx'⟩)
      exact (Ideal.toCotangent_eq_zero _ ⟨x, hx'⟩).mp ((Submodule.mem_bot A).mp hz)
    · intro h x hx
      change (maximalIdeal A).toCotangent x ∈ (⊥ : Submodule A (CotangentSpace A))
      exact (Submodule.mem_bot A).mpr ((Ideal.toCotangent_eq_zero _ x).mpr (h hx.1))
  constructor
  · intro h
    have hz : Module.finrank (ResidueField A) g.ker = 0 := Submodule.finrank_eq_zero.mpr (hzero.mpr h)
    simpa only [hz, add_zero] using hlinear
  · intro h
    have hn : 0 < Module.finrank (ResidueField A) g.ker :=
      Nat.pos_of_ne_zero (fun he => h (hzero.mp (Submodule.finrank_eq_zero.mp he)))
    omega

-- A parameter outside the square of the maximal ideal lowers both dimensions by one.
private lemma regular_quotient_parameter
    {A : Type*} [CommRing A] [IsRegularLocalRing A] (x : A)
    (hx : x ∈ maximalIdeal A) (hx₂ : x ∉ maximalIdeal A ^ 2) :
    IsRegularLocalRing (A ⧸ Ideal.span {x}) ∧
      ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A := by
  let I : Ideal A := Ideal.span {x}
  let B := A ⧸ I
  have hI : I ≤ maximalIdeal A := (Ideal.span_singleton_le_iff_mem _).mpr hx
  letI : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI)
  letI : IsLocalRing B := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hf : Function.Surjective (algebraMap A B) := Ideal.Quotient.mk_surjective
  have hn : ¬ RingHom.ker (algebraMap A B) ≤ maximalIdeal A ^ 2 := by
    rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]
    exact fun h => hx₂ (h (Ideal.mem_span_singleton_self x))
  have hc := (local_quotient_cotangent hf).2 hn
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hc
  have hle : ringKrullDim A ≤ ringKrullDim B + 1 := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact Ideal.height_le_ringKrullDim_quotient_add_one hx
  have ha := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
  have hs : ((maximalIdeal B).spanFinrank : WithBot ℕ∞) + 1 ≤ ringKrullDim A := by
    rw [← ha, ← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast hc
  have hB : ((maximalIdeal B).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim B :=
    ENat.WithBot.add_le_add_one_right_iff.mp (hs.trans hle)
  have hreg : IsRegularLocalRing B := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B hB
  refine ⟨hreg, le_antisymm ?_ hle⟩
  rwa [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)]

-- Prime avoidance gives a parameter outside all minimal primes.
private lemma regularLocal_isDomain_aux :
    ∀ n : ℕ, ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
      ringKrullDim A = n → IsDomain A := by
  intro n
  induction n with
  | zero =>
    intro A _ _ hA
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
    rw [hA, Nat.cast_zero, Nat.cast_eq_zero] at h
    letI := (finrank_cotangentSpace_eq_zero_iff.mp h).toField
    infer_instance
  | succ n ih =>
    intro A _ _ hA
    have hpos : 0 < ringKrullDim A := by rw [hA, ← Nat.cast_zero]; exact_mod_cast Nat.succ_pos n
    have hne := hpos.ne.symm
    obtain ⟨a, b, hab⟩ := Order.krullDim_pos_iff.mp hpos
    have hm : a.asIdeal < maximalIdeal A :=
      (show a.asIdeal < b.asIdeal from hab).trans_le
        (le_maximalIdeal (show b.asIdeal ≠ ⊤ from Ideal.IsPrime.ne_top'))
    have hm₂ := maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hne
    let s : Set (Ideal A) := insert (maximalIdeal A ^ 2) ((⊥ : Ideal A).minimalPrimes)
    have hs : s.Finite :=
      ((⊥ : Ideal A).finite_minimalPrimes_of_isNoetherianRing A).insert _
    have hpavoid := Ideal.subset_union_prime_finite hs (f := id)
      (maximalIdeal A ^ 2) (maximalIdeal A ^ 2) (I := maximalIdeal A)
      (fun p hp hne _ => ((Set.mem_insert_iff.mp hp).resolve_left hne).1.1)
    have hnot : ¬ (↑(maximalIdeal A) : Set A) ⊆ ⋃ p ∈ s, (↑(id p) : Set A) := by
      intro h
      obtain ⟨p, hp, hle⟩ := hpavoid.mp h
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hm₂.not_ge hle
      · haveI : p.IsPrime := hp.1.1
        have hpm : p = maximalIdeal A := (le_maximalIdeal Ideal.IsPrime.ne_top').antisymm hle
        have hap : a.asIdeal ≤ p := hpm ▸ hm.le
        exact hm.not_ge (hpm ▸ hp.2 ⟨a.isPrime, bot_le⟩ hap)
    obtain ⟨x, hxm, hxs⟩ := Set.not_subset.mp hnot
    have hx₂ : x ∉ maximalIdeal A ^ 2 :=
      fun h => hxs (Set.mem_iUnion₂.mpr ⟨_, Set.mem_insert _ _, h⟩)
    obtain ⟨hreg, hdim⟩ := regular_quotient_parameter x hxm hx₂
    have hn : ringKrullDim (A ⧸ Ideal.span {x}) = n := by
      rw [hA, Nat.cast_succ] at hdim
      exact ENat.WithBot.add_one_cancel.mp hdim
    haveI : IsDomain (A ⧸ Ideal.span {x}) := ih _ hn
    haveI : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
    obtain ⟨q, hq, hq'⟩ := Ideal.exists_minimalPrimes_le (I := ⊥)
      (J := Ideal.span {x}) bot_le
    haveI : q.IsPrime := hq.1.1
    exact isDomain_of_prime_element_avoiding_minimal_prime x q hq'
      (fun h => hxs (Set.mem_iUnion₂.mpr ⟨q, Set.mem_insert_of_mem _ hq, h⟩))

private lemma regularLocal_isDomain (A : Type*) [CommRing A] [IsRegularLocalRing A] :
    IsDomain A :=
  regularLocal_isDomain_aux (maximalIdeal A).spanFinrank A
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)).symm

open KaehlerDifferential

private def cotangentCongr {B : Type*} [CommRing B] {I J : Ideal B}
    (h : I = J) : I.Cotangent ≃ₗ[B] J.Cotangent := by
  subst J
  exact LinearEquiv.refl _ _

private lemma cotangentCongr_apply {B : Type*} [CommRing B] {I J : Ideal B}
    (h : I = J) (x : B) (hx : x ∈ I) :
    cotangentCongr h (I.toCotangent ⟨x, hx⟩) = J.toCotangent ⟨x, h ▸ hx⟩ := by
  subst J
  rfl

private lemma cotangentCongr_symm {B : Type*} [CommRing B] {I J : Ideal B}
    (h : I = J) : (cotangentCongr h).symm = cotangentCongr h.symm := by
  subst J
  rfl

-- The cotangent section over the residue field detects the parameter by a unit derivative.
private lemma parameter_derivation
    {B : Type*} [CommRing B] [IsLocalRing B] [Algebra ℚ B]
    [Algebra.FormallySmooth ℚ B] [Algebra.FormallySmooth ℚ (ResidueField B)]
    (x : B) (hx : x ∈ maximalIdeal B) (hx₂ : x ∉ maximalIdeal B ^ 2) :
    ∃ d : Ω[B⁄ℚ] →ₗ[B] B, IsUnit (d (D ℚ B x)) := by
  let K := ResidueField B
  let m := maximalIdeal B
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := ℚ)
    (P := B) (A := K) (residue_surjective (R := B))).mp inferInstance
  have hI : RingHom.ker (algebraMap B K) = m := Ideal.mk_ker
  let e := cotangentCongr hI
  let z : m.Cotangent := m.toCotangent ⟨x, hx⟩
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one K
    (show z ≠ 0 from fun h => hx₂ ((m.toCotangent_eq_zero _).mp h))
  let θ : Ω[B⁄ℚ] →ₗ[B] K :=
    μ.restrictScalars B ∘ₗ e.toLinearMap ∘ₗ l ∘ₗ TensorProduct.mk B K Ω[B⁄ℚ] 1
  let ρ : B →ₗ[B] K := (Algebra.ofId B K).toLinearMap
  obtain ⟨d, hd⟩ := Module.projective_lifting_property ρ θ residue_surjective
  refine ⟨d, isUnit_of_map_unit (residue B) _ ?_⟩
  let I := RingHom.ker (algebraMap B K)
  have hxI : x ∈ I := by
    change x ∈ RingHom.ker (algebraMap B K)
    rw [hI]
    exact hx
  have hl' := LinearMap.congr_fun hl (I.toCotangent ⟨x, hxI⟩)
  change l (1 ⊗ₜ[B] D ℚ B x) = I.toCotangent ⟨x, hxI⟩ at hl'
  have hd' := LinearMap.congr_fun hd (D ℚ B x)
  change algebraMap B K (d (D ℚ B x)) = μ (e (l (1 ⊗ₜ[B] D ℚ B x))) at hd'
  change IsUnit (algebraMap B K (d (D ℚ B x)))
  rw [hd', hl']
  change IsUnit (μ (cotangentCongr hI (I.toCotangent ⟨x, hxI⟩)))
  rw [cotangentCongr_apply]
  change IsUnit (μ z)
  exact hμ.symm ▸ isUnit_one

private lemma smooth_quotient_parameter
    {B : Type*} [CommRing B] [IsLocalRing B] [Algebra ℚ B]
    [Algebra.FormallySmooth ℚ B] [Algebra.FormallySmooth ℚ (ResidueField B)]
    (x : B) (hx : x ∈ maximalIdeal B) (hx₂ : x ∉ maximalIdeal B ^ 2) :
    Algebra.FormallySmooth ℚ (B ⧸ Ideal.span {x}) := by
  obtain ⟨d, hd⟩ := parameter_derivation x hx hx₂
  let I : Ideal B := Ideal.span {x}
  let A := B ⧸ I
  let J := RingHom.ker (algebraMap B A)
  have hJI : J = I := Ideal.mk_ker
  let z : I.Cotangent := I.toCotangent ⟨x, Ideal.mem_span_singleton_self x⟩
  let t : Ω[B⁄ℚ] →ₗ[B] I.Cotangent :=
    (LinearMap.toSpanSingleton B I.Cotangent (hd.unit⁻¹ • z)).comp d
  refine (Algebra.FormallySmooth.iff_split_injection (R := ℚ)
    (P := B) (A := A) Ideal.Quotient.mk_surjective).mpr ⟨(cotangentCongr hJI.symm).toLinearMap ∘ₗ
      (LinearMap.liftBaseChange A t).restrictScalars B, ?_⟩
  ext1 y
  obtain ⟨y, rfl⟩ := J.toCotangent_surjective y
  change cotangentCongr hJI.symm ((LinearMap.liftBaseChange A t)
    (1 ⊗ₜ[B] D ℚ B y)) = J.toCotangent y
  apply (cotangentCongr hJI.symm).symm.injective
  rw [LinearEquiv.symm_apply_apply, cotangentCongr_symm]
  change (LinearMap.liftBaseChange A t) (1 ⊗ₜ[B] D ℚ B y) =
    cotangentCongr hJI (J.toCotangent y)
  rw [cotangentCongr_apply]
  let y' : I := ⟨y, hJI ▸ y.2⟩
  change (LinearMap.liftBaseChange A t) (1 ⊗ₜ[B] D ℚ B y') = I.toCotangent y'
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp y'.2
  have hy : y' = b • (⟨x, Ideal.mem_span_singleton_self x⟩ : I) :=
      Subtype.ext (hb.trans (mul_comm _ _))
  rw [LinearMap.liftBaseChange_tmul, one_smul, hy, map_smul]
  change t (D ℚ B (b * x)) = b • z
  rw [(D ℚ B).leibniz, map_add, map_smul, map_smul]
  rw [Ideal.Cotangent.smul_eq_zero_of_mem (Ideal.mem_span_singleton_self x), add_zero]
  change b • (d (D ℚ B x) • (hd.unit⁻¹ • z)) = b • z
  have hu : d (D ℚ B x) * (↑(hd.unit⁻¹) : B) = 1 := Units.mul_inv_of_eq hd.unit_spec
  rw [Units.smul_def, ← mul_smul (d (D ℚ B x)) (↑(hd.unit⁻¹) : B) z, hu, one_smul]

private lemma ideal_eq_bot_of_cotangent_le_maximalIdeal
    {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (I : Ideal B) (hI : I ≤ maximalIdeal B)
    (hV : (⊤ : Submodule B I.Cotangent) ≤ maximalIdeal B • ⊤) : I = ⊥ := by
  letI : Module.Finite B I.Cotangent := Module.Finite.of_surjective I.toCotangent I.toCotangent_surjective
  have hbot : (⊤ : Submodule B I.Cotangent) ≤ ⊥ :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal B)
      (N := (⊥ : Submodule B I.Cotangent)) (N' := ⊤) Module.Finite.fg_top
      (maximalIdeal_le_jacobson (⊥ : Ideal B)) (by rw [bot_sup_eq]; exact hV)
  have hsub : Subsingleton I.Cotangent :=
    subsingleton_of_forall_eq 0 fun x => (Submodule.mem_bot B).mp (hbot (Submodule.mem_top (x := x)))
  rcases (Ideal.isIdempotentElem_iff_eq_bot_or_top_of_isLocalRing I).mp
      (I.cotangent_subsingleton_iff.mp hsub) with h | h
  · exact h
  · exact False.elim ((maximalIdeal.isMaximal B).ne_top (top_unique (h ▸ hI)))

set_option maxHeartbeats 1000000 in
private lemma smooth_small_kernel_injective
    {B A : Type*} [CommRing B] [CommRing A] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra ℚ B] [Algebra ℚ A] [Algebra B A] [IsScalarTower ℚ B A]
    [Algebra.FormallySmooth ℚ B] [Algebra.FormallySmooth ℚ A]
    (hf : Function.Surjective (algebraMap B A))
    (hker : RingHom.ker (algebraMap B A) ≤ maximalIdeal B ^ 2) :
    Function.Injective (algebraMap B A) := by
  let I := RingHom.ker (algebraMap B A)
  let m := maximalIdeal B
  obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection (R := ℚ) hf).mp inferInstance
  let t : Ω[B⁄ℚ] →ₗ[B] I.Cotangent := l ∘ₗ TensorProduct.mk B A Ω[B⁄ℚ] 1
  let V : Submodule B I.Cotangent := m • ⊤
  have hm (b : B) (hb : b ∈ m ^ 2) : t (D ℚ B b) ∈ V := by
    rw [pow_two, ← smul_eq_mul] at hb
    refine Submodule.smul_induction_on hb ?_ ?_
    · intro a ha b hb
      change t (D ℚ B (a * b)) ∈ V
      rw [(D ℚ B).leibniz, map_add, map_smul, map_smul]
      exact V.add_mem (Submodule.smul_mem_smul ha trivial) (Submodule.smul_mem_smul hb trivial)
    · intro a b ha hb
      rw [map_add, map_add]
      exact V.add_mem ha hb
  have hV : (⊤ : Submodule B I.Cotangent) ≤ V := by
    intro c _
    obtain ⟨b, rfl⟩ := I.toCotangent_surjective c
    have hl' := LinearMap.congr_fun hl (I.toCotangent b)
    change t (D ℚ B b) = I.toCotangent b at hl'
    rw [← hl']
    exact hm b (hker b.2)
  apply (RingHom.injective_iff_ker_eq_bot (algebraMap B A)).mpr
  exact ideal_eq_bot_of_cotangent_le_maximalIdeal I
    (hker.trans (Ideal.pow_le_self two_ne_zero)) hV

-- Remove parameters from the kernel until it lies in the square of the maximal ideal.
set_option maxHeartbeats 1000000 in
private lemma regular_iff_smooth_of_local_surjection_aux :
    ∀ n : ℕ, ∀ (B : Type u) (A : Type v) [CommRing B] [IsRegularLocalRing B]
      [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [Algebra ℚ B] [Algebra ℚ A] [Algebra.EssFiniteType ℚ B]
      [Algebra.FormallySmooth ℚ B] (f : B →ₐ[ℚ] A),
      Function.Surjective f → ringKrullDim B = n →
      (IsRegularLocalRing A ↔ Algebra.FormallySmooth ℚ A) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B A _ _ _ _ _ _ _ _ _ f hf hB
    letI : Algebra B A := f.toAlgebra
    letI : IsScalarTower ℚ B A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    have hf' : Function.Surjective (algebraMap B A) := hf
    let I := RingHom.ker (algebraMap B A)
    by_cases hI : I ≤ maximalIdeal B ^ 2
    · constructor
      · intro hreg
        have hdim : ringKrullDim A = ringKrullDim B := by
          rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := A),
            ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := B),
            spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
            spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
            (local_quotient_cotangent hf').1 hI]
        have hi : Function.Injective f := by
          apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
          change I = ⊥
          by_contra h
          obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
          haveI := regularLocal_isDomain B
          have hd := ringKrullDim_succ_le_of_surjective f.toRingHom hf
            (mem_nonZeroDivisors_iff_ne_zero.mpr hx₀) hx
          rw [hdim, hB, ← Nat.cast_one, ← Nat.cast_add] at hd
          exact Nat.not_succ_le_self n (by exact_mod_cast hd)
        exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective f ⟨hi, hf⟩)
      · intro hsm
        have hi := smooth_small_kernel_injective hf' hI
        exact IsRegularLocalRing.of_ringEquiv (AlgEquiv.ofBijective f ⟨hi, hf⟩).toRingEquiv
    · obtain ⟨x, hx, hx₂⟩ := SetLike.not_le_iff_exists.mp hI
      haveI : IsLocalHom (algebraMap B A) := IsLocalHom.of_surjective _ hf'
      have hxm : x ∈ maximalIdeal B := by
        rw [← IsLocalRing.maximalIdeal_comap (algebraMap B A)]
        change algebraMap B A x ∈ maximalIdeal A
        rw [show algebraMap B A x = 0 from hx]
        exact (maximalIdeal A).zero_mem
      haveI : Algebra.EssFiniteType ℚ (ResidueField B) :=
        Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom ℚ B (ResidueField B)) residue_surjective
      haveI : Algebra.FormallySmooth ℚ (ResidueField B) := inferInstance
      have hsm := smooth_quotient_parameter x hxm hx₂
      obtain ⟨hreg, hdim⟩ := regular_quotient_parameter x hxm hx₂
      let J : Ideal B := Ideal.span {x}
      have hgker : J ≤ RingHom.ker f.toRingHom :=
        (Ideal.span_singleton_le_iff_mem _).mpr hx
      let g : (B ⧸ J) →ₐ[ℚ] A := Ideal.Quotient.liftₐ J f hgker
      have hg : Function.Surjective g := by
        intro a
        obtain ⟨b, rfl⟩ := hf a
        exact ⟨Ideal.Quotient.mk J b, rfl⟩
      let d := (maximalIdeal (B ⧸ J)).spanFinrank
      have hd : ringKrullDim (B ⧸ J) = d :=
        (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B ⧸ J)).symm
      have hdn : d < n := by
        rw [hB, hd, ← Nat.cast_one, ← Nat.cast_add] at hdim
        exact Nat.lt_of_succ_le (by exact_mod_cast hdim.le)
      exact ih d hdn (B ⧸ J) A g hg hd

private lemma regular_iff_smooth_of_local_surjection
    {B A : Type*} [CommRing B] [IsRegularLocalRing B] [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra ℚ B] [Algebra ℚ A]
    [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B]
    (f : B →ₐ[ℚ] A) (hf : Function.Surjective f) :
    IsRegularLocalRing A ↔ Algebra.FormallySmooth ℚ A :=
  regular_iff_smooth_of_local_surjection_aux (maximalIdeal B).spanFinrank B A f hf
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)).symm

private lemma regularLocus_eq_smoothLocus_finiteType
    (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (p : Ideal A) [p.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime p) ↔
      Algebra.FormallySmooth ℚ (Localization.AtPrime p) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℚ A)
  let B := MvPolynomial (Fin n) ℚ
  let q := p.comap f.toRingHom
  haveI : q.IsPrime := Ideal.IsPrime.comap _
  let C := Localization.AtPrime q
  let D := Localization.AtPrime p
  have hq : ∀ y : q.primeCompl, IsUnit ((algebraMap A D).comp f.toRingHom y) :=
    fun y => IsLocalization.map_units D (⟨f y, y.2⟩ : p.primeCompl)
  let g : C →ₐ[ℚ] D :=
    { IsLocalization.lift hq with
      commutes' := fun r => by
        change IsLocalization.lift hq (algebraMap ℚ C r) = algebraMap ℚ D r
        rw [IsScalarTower.algebraMap_apply ℚ B C, IsLocalization.lift_eq hq, RingHom.comp_apply]
        change algebraMap A D (f (algebraMap ℚ B r)) = algebraMap ℚ D r
        rw [f.commutes, IsScalarTower.algebraMap_apply ℚ A D] }
  have hg : Function.Surjective g := by
    intro d
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl d
    obtain ⟨b, rfl⟩ := hf a
    obtain ⟨c, hc⟩ := hf s.val
    let t : q.primeCompl := ⟨c, by change f c ∉ p; rw [hc]; exact s.2⟩
    refine ⟨IsLocalization.mk' C b t, ?_⟩
    apply (IsLocalization.eq_mk'_iff_mul_eq).2
    have ht : (algebraMap A D) s.val = g (algebraMap B C t) := by
      change _ = IsLocalization.lift hq (algebraMap B C t)
      rw [IsLocalization.lift_eq, RingHom.comp_apply]
      exact congrArg (algebraMap A D) hc.symm
    rw [ht, ← map_mul, IsLocalization.mk'_spec]
    change IsLocalization.lift hq (algebraMap B C b) = _
    rw [IsLocalization.lift_eq]
    rfl
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ A
  exact regular_iff_smooth_of_local_surjection g hg

private lemma regularLocus_eq_smoothLocus (A : Type*) [CommRing A] [Algebra ℚ A]
    [Algebra.EssFiniteType ℚ A] :
    {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} =
      Algebra.smoothLocus ℚ A := by
  let B := Algebra.EssFiniteType.subalgebra ℚ A
  let M := Algebra.EssFiniteType.submonoid ℚ A
  ext p
  let q := PrimeSpectrum.comap (algebraMap B A) p
  have : IsLocalization.AtPrime (Localization.AtPrime p.asIdeal) q.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ p.asIdeal
  let e := (IsLocalization.algEquiv q.asIdeal.primeCompl
    (Localization.AtPrime q.asIdeal) (Localization.AtPrime p.asIdeal)).restrictScalars ℚ
  change IsRegularLocalRing (Localization.AtPrime p.asIdeal) ↔
    Algebra.FormallySmooth ℚ (Localization.AtPrime p.asIdeal)
  rw [← Algebra.FormallySmooth.iff_of_equiv e, ← regularLocus_eq_smoothLocus_finiteType]
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv,
    fun h => IsRegularLocalRing.of_ringEquiv e.toRingEquiv⟩

private lemma trdeg_toNat_eq_of_algebraic (B A : Type*) [CommRing B] [CommRing A]
    [IsDomain A] [Algebra ℚ B] [Algebra ℚ A] [Algebra B A] [IsScalarTower ℚ B A]
    [FaithfulSMul B A] [Algebra.IsAlgebraic B A] :
    (Algebra.trdeg ℚ B).toNat = (Algebra.trdeg ℚ A).toNat := by
  haveI : Nontrivial B := (algebraMap B A).domain_nontrivial
  have h := lift_trdeg_add_eq ℚ B A
  simpa only [trdeg_eq_zero, Cardinal.lift_zero, add_zero, Cardinal.toNat_lift]
    using congrArg Cardinal.toNat h

private lemma height_eq_under_of_integral {B A : Type*} [CommRing B] [CommRing A]
    [IsDomain A] [Algebra B A] [FaithfulSMul B A] [Algebra.IsIntegral B A]
    [IsIntegrallyClosed B] (p : Ideal A) [p.IsPrime] :
    p.height = (p.under B).height := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hf : StrictMono f := by
    intro a b hab
    change a.asIdeal.comap (algebraMap B A) < b.asIdeal.comap (algebraMap B A)
    exact Ideal.IsIntegral.comap_lt_comap (show a.asIdeal < b.asIdeal from hab)
  have hlift (a : PrimeSpectrum A) (b : PrimeSpectrum B) (h : b < f a) :
      ∃ a' < a, f a' = b := by
    obtain ⟨a', ha', hprime, hover⟩ := a.asIdeal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under B) (show b.asIdeal < a.asIdeal.under B from h)
    exact ⟨⟨a', hprime⟩, ha', PrimeSpectrum.ext hover.over.symm⟩
  let a : PrimeSpectrum A := ⟨p, inferInstance⟩
  change a.asIdeal.height = (f a).asIdeal.height
  rw [a.height_eq_orderHeight, (f a).height_eq_orderHeight]
  exact Order.height_eq_of_strictMono f hf hlift a

private lemma trdeg_poly_succ (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] :
    (Algebra.trdeg ℚ (Polynomial B)).toNat = (Algebra.trdeg ℚ B).toNat + 1 := by
  rw [← trdeg_add_eq ℚ B, Polynomial.trdeg_of_isDomain, Cardinal.toNat_add]
  · simp
  · exact trdeg_lt_aleph0_of_finiteType
  · exact Cardinal.one_lt_aleph0

set_option maxHeartbeats 1000000 in
private lemma univariate_height_one_trdeg (B : Type) [CommRing B] [IsDomain B]
    [Algebra ℚ B] [Algebra.FiniteType ℚ B]
    (hdrop : ∀ (q : Ideal B) [q.IsPrime], q.height = 1 →
      (Algebra.trdeg ℚ (B ⧸ q)).toNat + 1 = (Algebra.trdeg ℚ B).toNat)
    (P : Ideal (Polynomial B)) [P.IsPrime] (hP : P.height = 1) :
    (Algebra.trdeg ℚ (Polynomial B ⧸ P)).toNat + 1 =
      (Algebra.trdeg ℚ B).toNat + 1 := by
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℚ B
  let q := P.comap Polynomial.C
  haveI : q.IsPrime := Ideal.IsPrime.comap Polynomial.C
  by_cases hq0 : q = ⊥
  · letI : FaithfulSMul B (Polynomial B ⧸ P) := by
      change @FaithfulSMul B (Polynomial B ⧸ P) (Algebra.toSMul)
      rw [faithfulSMul_iff_algebraMap_injective, RingHom.injective_iff_ker_eq_bot]
      change RingHom.ker ((Ideal.Quotient.mk P).comp Polynomial.C) = ⊥
      rw [← RingHom.comap_ker, Ideal.mk_ker]
      exact hq0
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show P ≠ ⊥ by rintro rfl; rw [Ideal.height_bot] at hP; exact zero_ne_one hP)
    let x := Ideal.Quotient.mk P Polynomial.X
    have heval : Polynomial.aeval x = Ideal.Quotient.mkₐ B P :=
      Polynomial.algHom_ext (by simp [x])
    have hx : IsAlgebraic B x := ⟨f, hf0, by
      rw [heval]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hf⟩
    haveI : Algebra.IsAlgebraic B (Polynomial B ⧸ P) := by
      constructor
      intro y
      have hy : y ∈ Algebra.adjoin B {x} := by
        rw [Algebra.adjoin_singleton_eq_range_aeval, heval]
        exact Ideal.Quotient.mk_surjective y
      exact (Algebra.isAlgebraic_adjoin_singleton_iff.mpr hx) y hy
    rw [← trdeg_toNat_eq_of_algebraic B (Polynomial B ⧸ P)]
  · let Q := q.map Polynomial.C
    haveI : Q.IsPrime := (Ideal.isPrime_map_C_iff_isPrime q).mpr inferInstance
    have hQP : Q ≤ P := Ideal.map_comap_le
    have hQ0 : (⊥ : Ideal (Polynomial B)) < Q := by
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq0
      exact bot_lt_iff_ne_bot.mpr fun h => by
        have hm : Polynomial.C a ∈ Q := Ideal.mem_map_of_mem Polynomial.C ha
        rw [h, Submodule.mem_bot] at hm
        exact ha0 (Polynomial.C_eq_zero.mp hm)
    have hQP' : Q = P := by
      by_contra hne
      have h₁ := Ideal.height_add_one_le_of_lt_of_isPrime hQ0
      have h₂ := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hQP hne)
      rw [Ideal.height_bot, zero_add] at h₁
      rw [hP] at h₂
      exact (not_le_of_gt (show (1 : ℕ∞) < 1 + 1 by decide))
        ((add_le_add_left h₁ 1).trans h₂)
    haveI : P.LiesOver q := ⟨rfl⟩
    have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown q P
    change P.height = q.height + (P.map (Ideal.Quotient.mk Q)).height at hh
    rw [← hQP', Ideal.map_quotient_self, Ideal.height_bot, add_zero, hQP', hP] at hh
    let e' : (Polynomial B ⧸ Q) ≃ₐ[ℚ] Polynomial (B ⧸ q) :=
      { q.polynomialQuotientEquivQuotientPolynomial.symm with
        commutes' := fun r => by
          change q.polynomialQuotientEquivQuotientPolynomial.symm
            (Ideal.Quotient.mk Q (Polynomial.C (algebraMap ℚ B r))) =
              Polynomial.C (Ideal.Quotient.mk q (algebraMap ℚ B r))
          rw [Ideal.polynomialQuotientEquivQuotientPolynomial_symm_mk, Polynomial.map_C] }
    rw [← (Ideal.quotientEquivAlgOfEq ℚ hQP').trdeg_eq, e'.trdeg_eq, trdeg_poly_succ,
      @hdrop q inferInstance hh.symm]


set_option maxHeartbeats 1000000 in
private lemma polynomial_height_one_trdeg (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℚ))
    [p.IsPrime] (hp : p.height = 1) :
    (Algebra.trdeg ℚ ((MvPolynomial (Fin n) ℚ) ⧸ p)).toNat + 1 =
      (Algebra.trdeg ℚ (MvPolynomial (Fin n) ℚ)).toNat := by
  induction n with
  | zero =>
    let e := (MvPolynomial.isEmptyAlgEquiv ℚ (Fin 0)).toRingEquiv
    haveI : (p.map e).IsPrime := Ideal.map_isPrime_of_equiv e
    have hz : p.map e = ⊥ :=
      (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right Ideal.IsPrime.ne_top'
    have he := e.height_map p
    rw [hz, Ideal.height_bot, hp] at he
    exact (zero_ne_one he).elim
  | succ n ih =>
    let B := MvPolynomial (Fin n) ℚ
    let e := MvPolynomial.finSuccEquiv ℚ n
    let P : Ideal (Polynomial B) := p.map e.toRingHom
    haveI : P.IsPrime := Ideal.map_isPrime_of_equiv e
    have hP : P.height = 1 := (e.toRingEquiv.height_map p).trans hp
    let eQ : (MvPolynomial (Fin (n + 1)) ℚ ⧸ p) ≃ₐ[ℚ] (Polynomial B ⧸ P) :=
      Ideal.quotientEquivAlg p P e rfl
    have hQtr : Algebra.trdeg ℚ (MvPolynomial (Fin (n + 1)) ℚ ⧸ p) =
        Algebra.trdeg ℚ (Polynomial B ⧸ P) := eQ.trdeg_eq
    have hPtr : Algebra.trdeg ℚ (MvPolynomial (Fin (n + 1)) ℚ) =
        Algebra.trdeg ℚ (Polynomial B) := e.trdeg_eq
    rw [hQtr, hPtr, trdeg_poly_succ]
    exact univariate_height_one_trdeg B (fun q _ hq => ih q hq) P hP

set_option maxHeartbeats 600000 in
private lemma finiteType_height_one_trdeg (A : Type*) [CommRing A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    (hp : p.height = 1) :
    (Algebra.trdeg ℚ (A ⧸ p)).toNat + 1 = (Algebra.trdeg ℚ A).toNat := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg ℚ A
  let B := MvPolynomial (Fin n) ℚ
  letI : Algebra B A := g.toAlgebra
  letI : IsScalarTower ℚ B A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hg
  letI : Algebra.IsIntegral B A := ⟨hint⟩
  let q := p.under B
  have hq : q.height = 1 := (height_eq_under_of_integral p).symm.trans hp
  have h₁ := trdeg_toNat_eq_of_algebraic B A
  have h₂ := trdeg_toNat_eq_of_algebraic (B ⧸ q) (A ⧸ p)
  rw [← h₁, ← h₂]
  exact polynomial_height_one_trdeg n q hq

set_option maxHeartbeats 650000 in
private lemma affine_height_one_trdeg (A : Type*) [CommRing A] [Algebra ℚ A]
    [Algebra.EssFiniteType ℚ A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    (hp : p.height = 1) :
    (Algebra.trdeg ℚ (A ⧸ p)).toNat + 1 = (Algebra.trdeg ℚ A).toNat := by
  let B := Algebra.EssFiniteType.subalgebra ℚ A
  let M := Algebra.EssFiniteType.submonoid ℚ A
  let q := p.under B
  have hq : q.height = 1 := (IsLocalization.height_under M p).trans hp
  haveI : Algebra.IsAlgebraic B A := IsLocalization.isAlgebraic A M
  have h₁ := trdeg_toNat_eq_of_algebraic B A
  letI : p.LiesOver q := ⟨rfl⟩
  letI : Algebra (B ⧸ q) (A ⧸ p) := Ideal.Quotient.algebraOfLiesOver p q
  letI : IsScalarTower ℚ (B ⧸ q) (A ⧸ p) := Ideal.Quotient.isScalarTower_of_liesOver ℚ p q
  letI : FaithfulSMul (B ⧸ q) (A ⧸ p) := Ideal.Quotient.instFaithfulSMul p q
  haveI : IsDomain (B ⧸ q) := Ideal.Quotient.isDomain q
  haveI : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  haveI : Algebra.IsAlgebraic (B ⧸ q) (A ⧸ p) := by
    constructor
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    have hm : IsUnit (Ideal.Quotient.mk p (algebraMap B A m)) :=
      (IsLocalization.map_units A m).map (Ideal.Quotient.mk p)
    refine IsAlgebraic.of_mul (R := B ⧸ q) (y := Ideal.Quotient.mk p (algebraMap B A m))
      hm.mem_nonZeroDivisors
      (isAlgebraic_algebraMap (Ideal.Quotient.mk q m.val)) ?_
    rw [← map_mul, IsLocalization.mk'_spec' (S := A)]
    exact isAlgebraic_algebraMap (Ideal.Quotient.mk q a)
  have h₂ := trdeg_toNat_eq_of_algebraic (B ⧸ q) (A ⧸ p)
  rw [← h₁, ← h₂]
  exact finiteType_height_one_trdeg B q hq

private lemma isOpen_smoothLocus_of_essFiniteType (A : Type*) [CommRing A] [Algebra ℚ A]
    [Algebra.EssFiniteType ℚ A] : IsOpen (Algebra.smoothLocus ℚ A) := by
  let B := Algebra.EssFiniteType.subalgebra ℚ A
  let M := Algebra.EssFiniteType.submonoid ℚ A
  have h : PrimeSpectrum.comap (algebraMap B A) ⁻¹' Algebra.smoothLocus ℚ B =
      Algebra.smoothLocus ℚ A := by
    ext p
    let q := PrimeSpectrum.comap (algebraMap B A) p
    have : IsLocalization.AtPrime (Localization.AtPrime p.asIdeal) q.asIdeal :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ p.asIdeal
    exact Algebra.FormallySmooth.iff_of_equiv
      ((IsLocalization.algEquiv q.asIdeal.primeCompl _ _).restrictScalars ℚ)
  rw [← h]
  haveI : Algebra.FinitePresentation ℚ B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact (Algebra.isOpen_smoothLocus (R := ℚ) (A := B)).preimage
    (PrimeSpectrum.continuous_comap _)

set_option maxHeartbeats 800000 in
private lemma quotient_height_one {A : Type*} [CommRing A] [IsNoetherianRing A]
    {p q : PrimeSpectrum A} (h : p ⋖ q) :
    (q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)).height = 1 := by
  let f := Ideal.Quotient.mk p.asIdeal
  let j := q.asIdeal.map f
  have hker : RingHom.ker f ≤ q.asIdeal := by
    simpa only [f, Ideal.mk_ker] using (show p.asIdeal ≤ q.asIdeal from h.lt.le)
  have hj : j.comap f = q.asIdeal := by
    rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
  haveI : j.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  refine le_antisymm ((Ideal.height_le_iff (p := j) (n := 1)).mpr fun a ha haj ↦ ?_) ?_
  · letI : a.IsPrime := ha
    let a' : PrimeSpectrum A := ⟨a.comap f, Ideal.IsPrime.comap f⟩
    have haa : p ≤ a' := by
      change p.asIdeal ≤ Ideal.comap f a
      calc
        p.asIdeal = RingHom.ker f := Ideal.mk_ker.symm
        _ = Ideal.comap f ⊥ := rfl
        _ ≤ Ideal.comap f a := Ideal.comap_mono bot_le
    have haq : a' < q := by
      change Ideal.comap f a < q.asIdeal
      rw [← hj]
      exact lt_of_le_of_ne (Ideal.comap_mono haj.le) (fun heq ↦
        haj.ne (Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective heq))
    have hpa : a' = p := (eq_or_lt_of_le haa).resolve_right (fun h' ↦ h.2 h' haq) |>.symm
    have ha0 : a = ⊥ := by
      apply Ideal.comap_injective_of_surjective f Ideal.Quotient.mk_surjective
      change a'.asIdeal = RingHom.ker f
      rw [hpa]
      simp [f]
    simp [ha0, Ideal.height_bot]
  · have hj' : (⊥ : Ideal (A ⧸ p.asIdeal)) < j := by
      by_contra! h'
      have hj0 : j = ⊥ :=
        ((eq_or_lt_of_le (bot_le : (⊥ : Ideal (A ⧸ p.asIdeal)) ≤ j)).resolve_right h').symm
      apply h.lt.ne
      apply PrimeSpectrum.ext
      rw [← hj, hj0]
      exact Ideal.mk_ker.symm
    simpa [Ideal.height_bot] using Ideal.height_add_one_le_of_lt_of_isPrime hj'

set_option maxHeartbeats 800000 in
private lemma catenary_of_essFiniteType (A : Type*) [CommRing A] [IsNoetherianRing A]
    [Algebra ℚ A] [Algebra.EssFiniteType ℚ A] : Catenary A := by
  let rank (p : PrimeSpectrum A) := (Algebra.trdeg ℚ (A ⧸ p.asIdeal)).toNat
  have hstep {p q : PrimeSpectrum A} (h : p ⋖ q) : rank q + 1 = rank p := by
    let j := q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)
    haveI : j.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
        simpa only [Ideal.mk_ker] using (show p.asIdeal ≤ q.asIdeal from h.lt.le))
    have hf := affine_height_one_trdeg (A ⧸ p.asIdeal) j (quotient_height_one h)
    let e : ((A ⧸ p.asIdeal) ⧸ j) ≃ₐ[ℚ] A ⧸ q.asIdeal :=
      DoubleQuot.quotQuotEquivQuotOfLEₐ ℚ h.lt.le
    rw [e.trdeg_eq] at hf
    exact hf
  have hlen (c : RelSeries {pq : PrimeSpectrum A × PrimeSpectrum A | pq.1 ⋖ pq.2}) :
      rank c.last + c.length = rank c.head := by
    induction c using RelSeries.inductionOn' with
    | singleton p => simp
    | snoc c q h ih =>
      have hs := hstep (show c.last ⋖ q from h)
      simp only [RelSeries.last_snoc, RelSeries.head_snoc, RelSeries.snoc_length]
      omega
  intro p q _
  constructor
  · have hq := q.asIdeal.height_ne_top_of_isPrime
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hq
    refine ⟨n, fun c _ hc ↦ ?_⟩
    have hb := Order.length_le_height_last (p := c)
    rw [hc] at hb
    rw [← q.height_eq_orderHeight] at hb
    exact_mod_cast (show (c.length : ℕ∞) ≤ n by simpa only [← hn] using hb)
  · intro c d hcp hcq hdp hdq
    have hc := hlen c
    have hd := hlen d
    rw [hcp, hcq] at hc
    rw [hdp, hdq] at hd
    omega

private lemma finiteType_loci {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Algebra ℚ R] [Algebra.EssFiniteType ℚ R]
    (A : Type*) [CommRing A] [Algebra R A] [Algebra.FiniteType R A] :
    IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} ∧
      Catenary A := by
  letI : Algebra ℚ A := ((algebraMap R A).comp (algebraMap ℚ R)).toAlgebra
  letI : IsScalarTower ℚ R A := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.EssFiniteType ℚ A := Algebra.EssFiniteType.comp ℚ R A
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  exact ⟨(regularLocus_eq_smoothLocus A).symm ▸ isOpen_smoothLocus_of_essFiniteType A,
    catenary_of_essFiniteType A⟩

private lemma excellent_lift : IsExcellentLocalRing R₁.{u} := by
  refine ⟨regular_of_dvr AdicCompletion.maximalIdeal_eq_map.symm, ?_⟩
  intro A _ _ _
  exact finiteType_loci (R := R₁.{u}) A

end MO385266

open MO385266

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385266.main) := by
  intro h
  apply comparison_not_flat_lift
  exact h R₁ S₁ excellent_lift regular_lift
