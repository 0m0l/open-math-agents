import OMAStatements.S_mo_428132

namespace OMA.Mo428132Proof

noncomputable section

open OMA.S_mo_428132

open Polynomial
open scoped Polynomial

abbrev mo428132Prime : Ideal ℚ[X] := Ideal.span {Polynomial.X}

instance mo428132Prime_maximal : mo428132Prime.IsMaximal := by
  change (Ideal.span {(Polynomial.X : ℚ[X])}).IsMaximal
  rw [← Polynomial.ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective _ (fun r ↦ ⟨Polynomial.C r, by simp⟩)

abbrev Mo428132A := Localization.AtPrime mo428132Prime
abbrev Mo428132B := PowerSeries ℚ

noncomputable def mo428132Map : Mo428132A →+* Mo428132B :=
  IsLocalization.lift (g := Polynomial.coeToPowerSeries.ringHom)
    (M := mo428132Prime.primeCompl) fun y ↦ by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      apply isUnit_iff_ne_zero.mpr
      have h := Ideal.mem_primeCompl_iff.mp y.property
      simpa [← Polynomial.ker_constantCoeff, RingHom.mem_ker, ←
        PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] using h

@[simp] lemma mo428132Map_algebraMap (v : ℚ[X]) :
    mo428132Map (algebraMap ℚ[X] Mo428132A v) = (v : Mo428132B) :=
  IsLocalization.lift_eq _ _

@[simp] lemma mo428132Map_X :
    mo428132Map (algebraMap ℚ[X] Mo428132A Polynomial.X) = PowerSeries.X := by
  simp

lemma mo428132Map_maximalIdeal :
    (IsLocalRing.maximalIdeal Mo428132A).map mo428132Map =
      Ideal.span {(PowerSeries.X : Mo428132B)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]
  exact (Ideal.map_span _ _).trans (by
    simp [mo428132Prime])

lemma mo428132Map_pow_le (n : ℕ) :
    IsLocalRing.maximalIdeal Mo428132A ^ n ≤
      (Ideal.span {(PowerSeries.X : Mo428132B)} ^ n).comap mo428132Map := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, mo428132Map_maximalIdeal]

noncomputable def mo428132QuotientMap (n : ℕ) :=
  Ideal.quotientMap (Ideal.span {(PowerSeries.X : Mo428132B)} ^ n)
    mo428132Map (mo428132Map_pow_le n)

lemma mo428132_quotient_bijective (n : ℕ) :
    Function.Bijective (mo428132QuotientMap n) := by
  let e := IsLocalization.AtPrime.equivQuotMaximalIdealPow mo428132Prime Mo428132A n
  have heq :
      (mo428132QuotientMap n).comp e.toRingEquiv.toRingHom =
      Ideal.quotientMap (Ideal.span {(PowerSeries.X : Mo428132B)} ^ n)
        Polynomial.coeToPowerSeries.ringHom (I := mo428132Prime ^ n) (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span]
          simp) := by
    apply RingHom.ext
    intro p
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
    simp [e, mo428132QuotientMap, Ideal.quotientMap_mk]
  have hinj : Function.Injective ((mo428132QuotientMap n).comp e.toRingEquiv.toRingHom) := by
    rw [heq]
    apply Ideal.quotientMap_injective'
    intro p hp
    change ((p : ℚ[X]) : Mo428132B) ∈ Ideal.span {(PowerSeries.X : Mo428132B)} ^ n at hp
    rw [mo428132Prime, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hp
    obtain ⟨q, hq⟩ := hp
    intro d hd
    rw [← Polynomial.coeff_coe, hq, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hd)]
  have hsurj : Function.Surjective ((mo428132QuotientMap n).comp e.toRingEquiv.toRingHom) := by
    rw [heq]
    intro p
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
    refine ⟨Ideal.Quotient.mk _ (q.trunc n), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    change PowerSeries.X ^ n ∣ ((q.trunc n : ℚ[X]) : Mo428132B) - q
    refine ⟨-(PowerSeries.mk fun i ↦ PowerSeries.coeff (i + n) q), ?_⟩
    have hq := PowerSeries.eq_X_pow_mul_shift_add_trunc n q
    rw [mul_neg]
    linear_combination - hq
  exact ⟨fun x y h ↦ by
      have hz := hinj (a₁ := e.symm x) (a₂ := e.symm y) (by simpa using h)
      simpa using congrArg e hz,
    fun q ↦ by
      obtain ⟨v, hv⟩ := hsurj q
      exact ⟨e v, hv⟩⟩

abbrev mo428132I : Ideal Mo428132A := IsLocalRing.maximalIdeal Mo428132A
abbrev mo428132J : Ideal Mo428132B := Ideal.span {PowerSeries.X}

noncomputable def mo428132QuotientEquiv (n : ℕ) :
    (Mo428132A ⧸ mo428132I ^ n) ≃+* (Mo428132B ⧸ mo428132J ^ n) :=
  RingEquiv.ofBijective _ (mo428132_quotient_bijective n)

lemma mo428132QuotientEquiv_mk (n : ℕ) (a : Mo428132A) :
    mo428132QuotientEquiv n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (mo428132Map a) :=
  rfl

lemma mo428132QuotientEquiv_transition {m n : ℕ} (hmn : m ≤ n)
    (x : Mo428132A ⧸ mo428132I ^ n) :
    Ideal.Quotient.factorPow mo428132J hmn (mo428132QuotientEquiv n x) =
      mo428132QuotientEquiv m (Ideal.Quotient.factorPow mo428132I hmn x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

lemma mo428132Eval_transition {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion mo428132I Mo428132A) :
    Ideal.Quotient.factorPow mo428132I hmn (AdicCompletion.evalₐ mo428132I n x) =
      AdicCompletion.evalₐ mo428132I m x := by
  obtain ⟨r, rfl⟩ := AdicCompletion.mk_surjective mo428132I Mo428132A x
  change Ideal.Quotient.factorPow mo428132I hmn
      (AdicCompletion.evalₐ mo428132I n (AdicCompletion.mkₐ mo428132I r)) =
    AdicCompletion.evalₐ mo428132I m (AdicCompletion.mkₐ mo428132I r)
  rw [AdicCompletion.evalₐ_mkₐ, AdicCompletion.evalₐ_mkₐ]
  exact AdicCompletion.Ideal.mk_eq_mk mo428132I hmn r

private def mo428132FromQuotient (n : ℕ) :
    AdicCompletion mo428132I Mo428132A →+* (Mo428132B ⧸ mo428132J ^ n) :=
  (mo428132QuotientEquiv n).toRingHom.comp (AdicCompletion.evalₐ mo428132I n).toRingHom

private lemma mo428132FromQuotient_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow mo428132J hmn).comp (mo428132FromQuotient n) =
      mo428132FromQuotient m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow mo428132J hmn
      (mo428132QuotientEquiv _ (AdicCompletion.evalₐ mo428132I _ x)) =
    mo428132QuotientEquiv _ (AdicCompletion.evalₐ mo428132I _ x)
  rw [mo428132QuotientEquiv_transition, mo428132Eval_transition]

noncomputable def mo428132FromCompletion : AdicCompletion mo428132I Mo428132A →+* Mo428132B :=
  IsAdicComplete.liftRingHom mo428132J mo428132FromQuotient mo428132FromQuotient_compat

@[simp] lemma mo428132FromCompletion_mk (n : ℕ) (x : AdicCompletion mo428132I Mo428132A) :
    Ideal.Quotient.mk (mo428132J ^ n) (mo428132FromCompletion x) =
      mo428132QuotientEquiv n (AdicCompletion.evalₐ mo428132I n x) := by
  exact IsAdicComplete.mk_liftRingHom mo428132J mo428132FromQuotient
    mo428132FromQuotient_compat n x

private def mo428132ToQuotient (n : ℕ) : Mo428132B →+* (Mo428132A ⧸ mo428132I ^ n) :=
  (mo428132QuotientEquiv n).symm.toRingHom.comp (Ideal.Quotient.mk _)

private lemma mo428132ToQuotient_compat {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow mo428132I hmn).comp (mo428132ToQuotient n) =
      mo428132ToQuotient m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow mo428132I hmn
      ((mo428132QuotientEquiv n).symm (Ideal.Quotient.mk _ x)) =
    (mo428132QuotientEquiv m).symm (Ideal.Quotient.mk _ x)
  apply (mo428132QuotientEquiv m).injective
  rw [← mo428132QuotientEquiv_transition, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]
  rfl

noncomputable def mo428132ToCompletion : Mo428132B →+* AdicCompletion mo428132I Mo428132A :=
  AdicCompletion.liftRingHom mo428132I mo428132ToQuotient mo428132ToQuotient_compat

@[simp] lemma mo428132ToCompletion_eval (n : ℕ) (x : Mo428132B) :
    AdicCompletion.evalₐ mo428132I n (mo428132ToCompletion x) =
      (mo428132QuotientEquiv n).symm (Ideal.Quotient.mk _ x) := by
  exact AdicCompletion.evalₐ_liftRingHom mo428132I mo428132ToQuotient
    mo428132ToQuotient_compat n x

noncomputable def mo428132CompletionEquiv : AdicCompletion mo428132I Mo428132A ≃+* Mo428132B where
  __ := mo428132FromCompletion
  invFun := mo428132ToCompletion
  left_inv x := AdicCompletion.ext_evalₐ (fun n ↦ by simp)
  right_inv := by
    have h : (mo428132FromCompletion ∘ mo428132ToCompletion) = id := by
      apply IsHausdorff.funext' mo428132J
      intro n x
      simp
    exact congrFun h

@[simp] lemma mo428132CompletionEquiv_algebraMap (a : Mo428132A) :
    mo428132CompletionEquiv (algebraMap Mo428132A _ a) = mo428132Map a := by
  have h : (mo428132FromCompletion ∘ algebraMap Mo428132A _) = ⇑mo428132Map := by
    apply IsHausdorff.funext' mo428132J
    intro n x
    simp [AdicCompletion.algebraMap_apply, mo428132QuotientEquiv_mk]
  exact congrFun h a

open Algebra TensorProduct Ideal nonZeroDivisors

private theorem mo428132_artinian_regular (D : Type) [CommRing D] [IsArtinianRing D]
    [IsReduced D] : IsRegularRing D := by
  rw [isRegularRing_iff]
  intro p hp
  let f := (IsArtinianRing.isField_of_isReduced_of_isLocalRing (Localization.AtPrime p)).toField
  infer_instance

private theorem mo428132_field_geometricallyRegular (k F K : Type) [Field k] [Field F]
    [Field K] [CharZero k] [Algebra k F] [Algebra k K] [Module.Finite k K] :
    IsRegularRing (K ⊗[k] F) := by
  letI : Algebra.FormallyEtale k K := Algebra.FormallyEtale.of_isSeparable k K
  letI : Algebra.FormallyUnramified F (F ⊗[k] K) := inferInstance
  letI : Module.Finite F (F ⊗[k] K) := inferInstance
  letI : IsArtinianRing (F ⊗[k] K) := IsArtinianRing.of_finite F _
  letI : IsReduced (F ⊗[k] K) :=
    Algebra.FormallyUnramified.isReduced_of_field F _
  letI := mo428132_artinian_regular (F ⊗[k] K)
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k F K).toRingEquiv

private theorem mo428132_fiber_closed (R S : Type) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    (hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S) :
    IsField ((IsLocalRing.maximalIdeal R).Fiber S) := by
  let p := IsLocalRing.maximalIdeal R
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let SO := Localization M
  letI : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  let e := Ideal.Fiber.algEquivAux₁ (S := S) p
  let eS : S ≃ₐ[S] SO := IsLocalization.atUnits S M (by
    rintro x ⟨a, ha, rfl⟩
    exact (show IsUnit a from by simpa [p, IsLocalRing.mem_maximalIdeal] using ha).map _)
  let eQ : (S ⧸ p.map (algebraMap R S)) ≃+*
      (SO ⧸ (p.map (algebraMap R S)).map (algebraMap S SO)) :=
    Ideal.quotientEquiv _ _ eS.toRingEquiv (by congr)
  have hfield : IsField (S ⧸ p.map (algebraMap R S)) := by
    rw [show p.map (algebraMap R S) = IsLocalRing.maximalIdeal S from hmap]
    exact (inferInstance : Field (IsLocalRing.ResidueField S)).toIsField
  exact (e.toRingEquiv.trans eQ.symm).toMulEquiv.isField hfield

private theorem mo428132_fiber_generic (R S : Type) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing S] [Algebra R S]
    (inj : Function.Injective (algebraMap R S)) (t : R)
    (ht : Irreducible (algebraMap R S t)) : IsField ((⊥ : Ideal R).Fiber S) := by
  let p : Ideal R := ⊥
  letI : p.IsPrime := isPrime_bot
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let SO := Localization M
  letI : Algebra S (p.Fiber S) := Algebra.TensorProduct.rightAlgebra
  let e := Ideal.Fiber.algEquivAux₁ (S := S) p
  change p.Fiber S ≃ₐ[S] SO ⧸ (p.map (algebraMap R S)).map (algebraMap S SO) at e
  have hsub : M ≤ S⁰ := by
    rintro x ⟨a, ha, rfl⟩
    have hane : a ≠ 0 := by simpa [p] using ha
    simpa [mem_nonZeroDivisors_iff_ne_zero] using inj.ne hane
  have hdiv : ∀ x ∈ S⁰, ∃ y ∈ M, x ∣ y := by
    intro x hx
    have hxne : x ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hx
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hxne ht
    refine ⟨(algebraMap R S t)^n, ⟨t^n, ?_, map_pow _ _ _⟩, hn.dvd⟩
    have htne : t ≠ 0 := by
      intro h
      apply ht.ne_zero
      simp [h]
    simpa [p] using pow_ne_zero n htne
  letI : IsFractionRing S SO :=
    IsLocalization.of_le_of_exists_dvd M (S := SO) S⁰ hsub hdiv
  let eF := IsLocalization.algEquiv S⁰ SO (FractionRing S)
  have hf : IsField SO := eF.toRingEquiv.toMulEquiv.isField (Field.toIsField _)
  have hp : (p.map (algebraMap R S)).map (algebraMap S SO) = ⊥ := by simp [p]
  have hq : IsField (SO ⧸ (p.map (algebraMap R S)).map (algebraMap S SO)) := by
    rw [hp]
    exact (RingEquiv.quotientBot SO).toMulEquiv.isField hf
  exact e.toRingEquiv.toMulEquiv.isField hq

theorem mo428132_of_DVR (R S : Type) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [IsDiscreteValuationRing R] [IsDiscreteValuationRing S]
    [Algebra ℚ R] [Algebra R S] (inj : Function.Injective (algebraMap R S))
    (t : R) (ht : Irreducible (algebraMap R S t))
    (hmap : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = IsLocalRing.maximalIdeal S) :
    RegularAlgebra R S := by
  letI : Module.IsTorsionFree R S := by
    constructor
    intro a ha x y h
    have ha0 : a ≠ 0 := by
      intro haz
      exact zero_ne_one (ha.left (show a * 0 = a * 1 by simp [haz]))
    have hmapne : algebraMap R S a ≠ 0 := fun h ↦ ha0 (inj (h.trans (map_zero _).symm))
    exact mul_left_cancel₀ hmapne (by simpa [Algebra.smul_def] using h)
  refine ⟨inferInstance, ?_⟩
  intro p hp K _ _ _
  have hf : IsField (p.Fiber S) := by
    by_cases h : p = ⊥
    · subst p
      exact mo428132_fiber_generic R S inj t ht
    · have hmax := hp.isMaximal_of_ne_bot h
      have heq := IsLocalRing.eq_maximalIdeal hmax
      subst p
      exact mo428132_fiber_closed R S hmap
  letI F := hf.toField
  haveI : CharZero p.ResidueField := by
    let e : ℚ →+* p.ResidueField := (algebraMap R p.ResidueField).comp (algebraMap ℚ R)
    exact charZero_of_injective_ringHom e.injective
  exact mo428132_field_geometricallyRegular p.ResidueField (p.Fiber S) K

open scoped TensorProduct

theorem etale_image_isAlgebraic {R K L S : Type*} [CommRing R] [Field K] [Field L]
    [CommRing S] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R S] [Algebra.Etale R S] (f : S →ₐ[R] L) (s : S) :
    IsAlgebraic K (f s) := by
  let : Module.Finite K (K ⊗[R] S) :=
    Algebra.FormallyUnramified.finite_of_free K (K ⊗[R] S)
  let g := f.liftEquiv R K S L
  have hs : IsIntegral K (1 ⊗ₜ[R] s : K ⊗[R] S) := IsIntegral.of_finite K _
  simpa [g] using (IsIntegral.map g hs).isAlgebraic

theorem countable_of_pointwise_etale_factorization {R K B L : Type} [CommRing R] [Field K]
    [Countable K] [CommRing B] [Field L] [Algebra R K] [Algebra R B] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] (i : B →ₐ[R] L) (hi : Function.Injective i)
    (h : ∀ b : B, ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Algebra.Etale R S),
      ∃ (f : S →ₐ[R] B) (s : S), f s = b) : Countable B := by
  have halg (b : B) : IsAlgebraic K (i b) := by
    obtain ⟨S, _, _, _, f, s, rfl⟩ := h b
    exact etale_image_isAlgebraic (i.comp f) s
  let : Countable { x : L // IsAlgebraic K x } := Algebraic.countable K L
  let a : B → { x : L // IsAlgebraic K x } := fun b ↦ ⟨i b, halg b⟩
  exact (show Function.Injective a from fun _ _ hEq ↦ hi (Subtype.ext_iff.mp hEq)).countable

theorem not_countable_powerSeries_rat : ¬ Countable (PowerSeries ℚ) := by
  classical
  intro h
  let : Countable (PowerSeries ℚ) := h
  let f (S : Set ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n ↦ if n ∈ S then 1 else 0)
  have hf : Function.Injective f := by
    intro S T hST
    ext n
    have e := congrArg (PowerSeries.coeff n) hST
    by_cases hnS : n ∈ S <;> by_cases hnT : n ∈ T <;>
      simp [f, PowerSeries.coeff_mk, hnS, hnT] at e ⊢
  obtain ⟨g, hg⟩ := exists_injective_nat (PowerSeries ℚ)
  exact Function.cantor_injective (g ∘ f) (hg.comp hf)

open CategoryTheory Limits

theorem countable_of_filtered_etale_colimit {R K B L : Type} [CommRing R] [Field K]
    [Countable K] [CommRing B] [Field L] [Algebra R K] [Algebra R B] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] (i : B →ₐ[R] L) (hi : Function.Injective i)
    {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (hpt : c.pt = CommRingCat.mkUnder (CommRingCat.of R) B)
    (het : ∀ j, ((F.obj j).hom.hom).Etale) : Countable B := by
  obtain ⟨P, ι⟩ := c
  dsimp at hpt
  subst P
  apply countable_of_pointwise_etale_factorization (K := K) i hi
  intro b
  let U : Under (CommRingCat.of R) ⥤ Type := Under.forget _ ⋙ forget CommRingCat
  have hU := isColimitOfPreserves U hc
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hU b
  let : Algebra R (F.obj j).right := ((F.obj j).hom.hom).toAlgebra
  let f : (F.obj j).right →ₐ[R] B :=
    { __ := (ι.app j).right.hom
      commutes' := fun r ↦
        congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of B ↦ g r) (Under.w (ι.app j)) }
  exact ⟨(F.obj j).right, inferInstance, inferInstance, (het j).toAlgebra, f, a, ha⟩

theorem countable_of_isLocalization {R S : Type*} [CommRing R] [Countable R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] : Countable S :=
  (IsLocalization.mk'_surjective (S := S) M).countable

theorem countable_of_filtered_etale_colimit_domains {R B : Type} [CommRing R] [IsDomain R]
    [Countable R] [CommRing B] [IsDomain B] [Algebra R B]
    (hRB : Function.Injective (algebraMap R B)) {J : Type} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (hpt : c.pt = CommRingCat.mkUnder (CommRingCat.of R) B)
    (het : ∀ j, ((F.obj j).hom.hom).Etale) : Countable B := by
  let K := FractionRing R
  let L := FractionRing B
  let aRL : Algebra R L := ((algebraMap B L).comp (algebraMap R B)).toAlgebra
  let : SMul R L := aRL.toSMul
  let : SMul B L := (inferInstance : Algebra B L).toSMul
  let : IsScalarTower R B L := IsScalarTower.of_algebraMap_eq' (R := R) (S := B) (A := L) rfl
  let aKL : Algebra K L := (IsFractionRing.map (K := K) (L := L) hRB).toAlgebra
  let : SMul K L := aKL.toSMul
  let : SMul R K := (inferInstance : Algebra R K).toSMul
  let : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq' (R := R) (S := K) (A := L) <| by
    change (algebraMap B L).comp (algebraMap R B) =
      (IsFractionRing.map (K := K) (L := L) hRB).comp (algebraMap R K)
    simp only [IsFractionRing.map, IsLocalization.map_comp]
  let : Countable K := countable_of_isLocalization (S := K) (nonZeroDivisors R)
  exact countable_of_filtered_etale_colimit (K := K) (IsScalarTower.toAlgHom R B L)
    (IsFractionRing.injective B L) F c hc hpt het

private theorem completionMap_injective : Function.Injective mo428132Map := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq mo428132Prime.primeCompl _).2
  intro p q
  simp only [mo428132Map_algebraMap]
  exact ⟨fun h ↦ congrArg (fun r : ℚ[X] ↦ (r : Mo428132B))
      (IsLocalization.injective _ mo428132Prime.primeCompl_le_nonZeroDivisors h),
    fun h ↦ congrArg (algebraMap ℚ[X] Mo428132A) (Polynomial.coe_injective ℚ h)⟩

theorem witness : type_of% @OMA.S_mo_428132.main := by
  letI : Algebra Mo428132A Mo428132B := mo428132Map.toAlgebra
  let : Countable (Polynomial ℚ) := Cardinal.mk_le_aleph0_iff.mp <| by
    rw [Polynomial.cardinalMk_eq_max]
    exact max_le (Cardinal.mk_le_aleph0_iff.mpr inferInstance) le_rfl
  let : Countable Mo428132A := countable_of_isLocalization mo428132Prime.primeCompl
  have hne : mo428132Prime ≠ ⊥ := by
    intro h
    have hx : (Polynomial.X : ℚ[X]) ∈ mo428132Prime := Ideal.subset_span (Set.mem_singleton _)
    exact Polynomial.X_ne_zero (R := ℚ) (by simpa [h] using hx)
  have : IsDiscreteValuationRing Mo428132A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℚ[X] hne _
  have hinj : Function.Injective (algebraMap Mo428132A Mo428132B) := completionMap_injective
  refine ⟨Mo428132A, inferInstance, inferInstance, inferInstance, Mo428132B, inferInstance,
    inferInstance, ⟨{ __ := mo428132CompletionEquiv
                      commutes' := mo428132CompletionEquiv_algebraMap }⟩, ?_, ?_⟩
  · apply mo428132_of_DVR Mo428132A Mo428132B hinj (algebraMap ℚ[X] Mo428132A Polynomial.X)
    · change Irreducible (mo428132Map (algebraMap ℚ[X] Mo428132A Polynomial.X))
      simpa only [mo428132Map_X] using (PowerSeries.X_irreducible (R := ℚ))
    · change Ideal.map mo428132Map _ = _
      rw [mo428132Map_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
  · intro ⟨J, _, _, F, c, hpt, ⟨hc⟩, het⟩
    exact not_countable_powerSeries_rat
      (countable_of_filtered_etale_colimit_domains hinj F c hc hpt het)

end

end OMA.Mo428132Proof

theorem OMA.solution : type_of% @OMA.S_mo_428132.main := by
  exact OMA.Mo428132Proof.witness
