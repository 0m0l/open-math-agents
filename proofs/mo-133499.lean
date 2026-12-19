import OMAStatements.S_mo_133499

/-
Crux. For every integrally closed commutative local domain A and every
algebraically closed field F with an A-algebra structure making F a fraction
field of A, the following holds. For every monic f in A[X] and every a₀ in A
with f(a₀) in the maximal ideal of A, there exists a in A with f(a) = 0
and a - a₀ in the maximal ideal of A.
-/

open Polynomial IsLocalRing OMA.S_mo_133499

universe u

noncomputable section

private theorem henselian_of_algClosed_fraction (A F : Type*) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsIntegrallyClosed A] [Field F] [Algebra A F] [IsFractionRing A F]
    [IsAlgClosed F] : HenselianLocalRing A where
  is_henselian f hf a₀ ha₀ _ := by
    classical
    have hs : f.Splits := by
      refine (IsAlgClosed.splits (f.map (algebraMap A F))).of_splits_map_of_injective
        (IsFractionRing.injective A F) ?_
      intro a ha
      apply IsIntegrallyClosed.algebraMap_eq_of_integral
      refine ⟨f, hf, ?_⟩
      rw [eval₂_eq_eval_map]
      exact (IsRoot.def).mp (isRoot_of_mem_roots ha)
    let k := ResidueField A
    let q : A →+* k := residue A
    have hz : (f.map q).eval (q a₀) = 0 := by
      rw [eval_map, eval₂_at_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha₀
    rw [hs.eq_prod_roots_of_monic hf] at hz
    simp only [eval_map, eval₂_multiset_prod, Multiset.map_map, Function.comp_def,
      eval₂_sub, eval₂_X, eval₂_C] at hz
    obtain ⟨a, ha, hx0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    refine ⟨a, isRoot_of_mem_roots ha, ?_⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (a - a₀) = 0
    rw [map_sub, sub_eq_zero]
    exact (sub_eq_zero.mp hx0).symm

private abbrev K := FractionRing (Polynomial ℂ)

private noncomputable abbrev embed : Polynomial ℂ →ₐ[ℂ] K :=
  IsScalarTower.toAlgHom ℂ (Polynomial ℂ) K

private noncomputable abbrev atZero : Polynomial K →ₐ[ℂ] K :=
  (aeval (0 : K)).restrictScalars ℂ

-- The constant coefficient lies in ℂ[X] inside its fraction field.
private noncomputable def seed : Subalgebra ℂ (Polynomial K) :=
  embed.range.comap atZero

private abbrev D := ↥seed

private noncomputable def residueSeed : D →ₐ[ℂ] ℂ :=
  (aeval (0 : ℂ)).comp <|
    (AlgEquiv.ofInjective embed (IsFractionRing.injective (Polynomial ℂ) K)).symm.toAlgHom.comp <|
      (atZero.comp seed.val).codRestrict embed.range fun p => p.property

private noncomputable abbrev tK : K := algebraMap (Polynomial ℂ) K X

private theorem tK_ne_zero : tK ≠ 0 := by
  exact (injective_iff_map_eq_zero _).mp (IsFractionRing.injective (Polynomial ℂ) K) _ |>.mt X_ne_zero

private noncomputable def t : D :=
  ⟨C tK, ⟨X, by simp [atZero]⟩⟩

private noncomputable def s (n : ℕ) : D :=
  ⟨C (tK⁻¹ ^ n) * X, ⟨0, by simp [atZero]⟩⟩

private theorem residue_t : residueSeed t = 0 := by
  have h : (atZero.comp seed.val).codRestrict embed.range (fun p => p.property) t =
      AlgEquiv.ofInjective embed (IsFractionRing.injective (Polynomial ℂ) K) X := by
    apply Subtype.ext
    change atZero (C tK) = _
    simp only [atZero, AlgHom.restrictScalars_apply, aeval_C, Algebra.algebraMap_self_apply,
      AlgEquiv.ofInjective_apply]
    rfl
  change aeval (0 : ℂ) ((AlgEquiv.ofInjective embed
    (IsFractionRing.injective (Polynomial ℂ) K)).symm
      ((atZero.comp seed.val).codRestrict embed.range (fun p => p.property) t)) = 0
  rw [h, AlgEquiv.symm_apply_apply, aeval_X]

private theorem s_zero_ne : s 0 ≠ 0 := by
  intro h
  have := congrArg (fun p : D => (p : Polynomial K)) h
  simpa [s] using this

private theorem t_pow_mul_s (n : ℕ) : t ^ n * s n = s 0 := by
  apply Subtype.ext
  change C tK ^ n * (C (tK⁻¹ ^ n) * X) = C (tK⁻¹ ^ 0) * X
  rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ tK_ne_zero]
  simp

-- Localize the integral closure in an algebraic closure at a prime over p.
private theorem exists_henselian_local_extension (D : Type u) [CommRing D] [IsDomain D]
    (p : Ideal D) [p.IsPrime] :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsIntegrallyClosed R)
      (_ : HenselianLocalRing R) (f : D →+* R),
      Function.Injective f ∧ ∀ x ∈ p, f x ∈ maximalIdeal R := by
  let K := FractionRing D
  let F := AlgebraicClosure K
  let B := ↥(integralClosure D F)
  have hDF : Function.Injective (algebraMap D F) := by
    rw [IsScalarTower.algebraMap_eq D K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective D K)
  letI : Algebra.IsAlgebraic D F :=
    (IsFractionRing.comap_isAlgebraic_iff (K := K)).mpr inferInstance
  letI : IsFractionRing B F :=
    integralClosure.isFractionRing_of_algebraic (fun x h => hDF (h.trans (map_zero _).symm))
  letI : IsIntegrallyClosed B := IsIntegrallyClosed.of_isIntegrallyClosedIn B F
  have hDB : Function.Injective (algebraMap D B) := by
    intro x y h
    apply hDF
    simpa only [IsScalarTower.algebraMap_apply D B F] using congrArg (algebraMap B F) h
  obtain ⟨q, -, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
    (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hDB]; exact bot_le)
  letI : q.IsPrime := hq
  let R := Localization.AtPrime q
  letI algBR : Algebra B R := inferInstanceAs (Algebra B (Localization q.primeCompl))
  letI : SMul B R := algBR.toSMul
  letI : IsLocalization q.primeCompl R :=
    inferInstanceAs (IsLocalization q.primeCompl (Localization q.primeCompl))
  let g : R →+* F := IsLocalization.map F (T := nonZeroDivisors B)
    (RingHom.id B) q.primeCompl_le_nonZeroDivisors
  letI algRF : Algebra R F := g.toAlgebra
  letI : SMul R F := algRF.toSMul
  letI : SMul B F := (inferInstance : Algebra B F).toSMul
  letI : IsScalarTower B R F := IsScalarTower.of_algebraMap_eq' <| by
    show algebraMap B F = g.comp (algebraMap B R)
    simpa only [RingHom.comp_id] using
      (IsLocalization.map_comp (M := q.primeCompl) (S := R) (Q := F)
        (T := nonZeroDivisors B) (g := RingHom.id B) q.primeCompl_le_nonZeroDivisors).symm
  letI : IsFractionRing R F :=
    IsFractionRing.isFractionRing_of_isLocalization q.primeCompl R F q.primeCompl_le_nonZeroDivisors
  letI : IsIntegrallyClosed R :=
    isIntegrallyClosed_of_isLocalization R q.primeCompl q.primeCompl_le_nonZeroDivisors
  letI : HenselianLocalRing R := henselian_of_algClosed_fraction R F
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    (algebraMap B R).comp (algebraMap D B), ?_, ?_⟩
  · exact (IsLocalization.injective R q.primeCompl_le_nonZeroDivisors).comp hDB
  · intro x hx
    change algebraMap B R (algebraMap D B x) ∈ maximalIdeal R
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := q)]
    apply Ideal.mem_map_of_mem
    change x ∈ q.comap (algebraMap D B)
    rwa [hqp]

private theorem identity_henselization (R : Type*) [CommRing R] [HenselianLocalRing R] :
    IsHenselization (RingHom.id R) := by
  refine ⟨isLocalHom_id R, ?_⟩
  intro A _ _ f hf
  refine ⟨f, ⟨hf, f.comp_id⟩, ?_⟩
  intro g hg
  simpa only [RingHom.comp_id] using hg.2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133499.main) := by
  intro h
  let q : ULift D →+* ℂ :=
    residueSeed.toRingHom.comp (ULift.ringEquiv : ULift D ≃+* D).toRingHom
  let p := RingHom.ker q
  letI : p.IsPrime := RingHom.ker_isPrime q
  letI : IsDomain (ULift D) :=
    (ULift.ringEquiv : ULift D ≃+* D).injective.isDomain
      (ULift.ringEquiv : ULift D ≃+* D).toRingHom
  obtain ⟨R, _, _, _, _, f, hf, hp⟩ := exists_henselian_local_extension (ULift D) p
  let up : D ≃+* ULift D := ULift.ringEquiv.symm
  let g : D →+* R := f.comp up.toRingHom
  letI : Algebra ℂ R := (g.comp (algebraMap ℂ D)).toAlgebra
  have ht : g t ∈ maximalIdeal R := by
    apply hp (up t)
    change residueSeed t = 0
    exact residue_t
  have hs : g (s 0) ≠ 0 := by
    intro he
    apply s_zero_ne
    exact (hf.comp up.injective) (he.trans (map_zero g).symm)
  have hk : algebraMap R (Completion R) (g (s 0)) = 0 := by
    apply AdicCompletion.ext_evalₐ
    intro n
    change AdicCompletion.evalₐ (maximalIdeal R) n
      (AdicCompletion.of (maximalIdeal R) R (g (s 0))) = _
    rw [AdicCompletion.evalₐ_of, map_zero, Ideal.Quotient.eq_zero_iff_mem]
    rw [← t_pow_mul_s n, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ht n)
  obtain ⟨j, -, hj, hji, -⟩ := h R R (RingHom.id R) (identity_henselization R)
  have hj' : j = algebraMap R (Completion R) := by
    simpa only [RingHom.comp_id] using hj
  apply hs
  apply hji
  rw [hj', hk, map_zero]
