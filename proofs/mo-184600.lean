import OMAStatements.S_mo_184600

/-
Crux. For all p n : ℕ with p prime and n ≠ 0, put F := CyclotomicField n ℚ.
For every v : HeightOneSpectrum (𝓞 F), put L := v.adicCompletion F.
For every f : Padic p →ₐ[ℚ] L with Continuous f, use f to make L a Padic p-algebra.
Then Algebra.adjoin (Padic p) {algebraMap F L (IsCyclotomicExtension.zeta n ℚ F)} = ⊤.
-/

open IsDedekindDomain HeightOneSpectrum OMA.S_mo_184600
open scoped NumberField

private theorem padicCompletionHom (p : ℕ) [hp : Fact p.Prime]
    {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    ∃ f : Padic p →ₐ[ℚ] v.adicCompletion F, Continuous f := by
  let u := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm (⟨p, hp.out⟩ : Nat.Primes)
  have hu : u.asIdeal = Ideal.span ({(p : ℤ)} : Set ℤ) := by
    change (Ideal.span ({(p : ℤ)} : Set ℤ)).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  letI : v.asIdeal.LiesOver u.asIdeal := by simpa only [hu] using hv
  let g : WithVal (u.valuation ℚ) →+* WithVal (v.valuation F) := algebraMap _ _
  have hg : Continuous g :=
    (uniformContinuous_algebraMap_liesOver (L := F) (K := ℚ) (v := u) (w := v)).continuous
  let g' := UniformSpace.Completion.mapRingHom g hg
  let h : Padic p →+* v.adicCompletion F :=
    (adicCompletion.equiv F v).symm.toRingHom.comp
      (g'.comp ((adicCompletion.equiv ℚ u).toRingHom.comp
        (Padic.adicCompletionEquiv ℤ (⟨p, hp.out⟩ : Nat.Primes)).toAlgEquiv.toRingEquiv.toRingHom))
  let f : Padic p →ₐ[ℚ] v.adicCompletion F :=
    { h with
      commutes' := fun q => by
        exact DFunLike.congr_fun
          (Subsingleton.elim (h.comp (algebraMap ℚ (Padic p))) (algebraMap ℚ (v.adicCompletion F))) q }
  refine ⟨f, ?_⟩
  exact (adicCompletion.continuous_ofCompletion F v).comp
    (UniformSpace.Completion.continuous_map.comp
      ((adicCompletion.continuous_toCompletion ℚ u).comp
        (Padic.adicCompletionEquiv ℤ (⟨p, hp.out⟩ : Nat.Primes)).continuous))

private theorem cyclotomicCompletion (p n : ℕ) [Fact p.Prime] [NeZero n]
    (v : HeightOneSpectrum (𝓞 (CyclotomicField n ℚ)))
    (hv : v.asIdeal.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ))) :
    Nonempty (v.adicCompletion (CyclotomicField n ℚ) ≃A[ℚ] localCyclotomic p n) := by
  let F := CyclotomicField n ℚ
  let L := v.adicCompletion F
  obtain ⟨f, hf⟩ := padicCompletionHom p v hv
  letI : Algebra (Padic p) L := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ (Padic p) L := IsScalarTower.of_algHom f
  letI : ContinuousSMul (Padic p) L :=
    ⟨by
      change Continuous (fun x : Padic p × L => x.1 • x.2)
      simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      exact (hf.comp continuous_fst).mul continuous_snd⟩
  letI : NeZero (n : ℚ) := ⟨by exact_mod_cast NeZero.ne n⟩
  letI : IsCyclotomicExtension {n} ℚ F :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let ζ := IsCyclotomicExtension.zeta n ℚ F
  have hζ : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ F
  let i : F →ₐ[ℚ] L := IsScalarTower.toAlgHom ℚ F L
  have hζ' : IsPrimitiveRoot (i ζ) n := hζ.map_of_injective i.injective
  let D := Algebra.adjoin (Padic p) ({i ζ} : Set L)
  letI hDfin : Module.Finite (Padic p) D :=
    Algebra.finite_adjoin_simple_of_isIntegral
      ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n),
        by simp [hζ'.pow_eq_one]⟩
  -- The finite-dimensional local span contains the dense image of the global field.
  have hclosed : IsClosed (D : Set L) := D.toSubmodule.closed_of_finiteDimensional
  have hi : Set.range i ⊆ (D : Set L) := by
    have hle : Algebra.adjoin ℚ ({ζ} : Set F) ≤ (D.restrictScalars ℚ).comap i := by
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
        (Algebra.subset_adjoin (Set.mem_singleton (i ζ))))
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ] at hle
    rintro _ ⟨x, rfl⟩
    exact hle (show x ∈ (⊤ : Subalgebra ℚ F) from Algebra.mem_top)
  have hdense : DenseRange i := v.denseRange_algebraMap F
  have hDtop : D = ⊤ := by
    apply Algebra.eq_top_iff.mpr
    intro x
    have hx : x ∈ closure (Set.range i) := hdense x
    exact closure_minimal hi hclosed hx
  haveI : IsCyclotomicExtension {n} (Padic p) L :=
    (IsCyclotomicExtension.iff_singleton n (Padic p) L).mpr ⟨⟨i ζ, hζ'⟩, fun x => by
      have hle : D ≤ Algebra.adjoin (Padic p) {z : L | z ^ n = 1} :=
        Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hζ'.pow_eq_one)
      exact hle (by rw [hDtop]; exact Algebra.mem_top)⟩
  haveI : IsCyclotomicExtension {n} (Padic p) (localCyclotomic p n) := by
    have hs : ∀ m ∈ ({n} : Set ℕ), m ≠ 0 → ∃ z : PadicAlgCl p, IsPrimitiveRoot z m := by
      intro m hm _
      obtain rfl := Set.mem_singleton_iff.mp hm
      exact HasEnoughRootsOfUnity.prim
    have hset :
        {b : PadicAlgCl p | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ b ^ m = 1} =
          {b : PadicAlgCl p | b ^ n = 1} := by
      ext b
      simp [NeZero.ne n]
    rw [localCyclotomic, ← hset]
    exact IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      {n} (Padic p) (PadicAlgCl p) hs
  let e := IsCyclotomicExtension.algEquiv {n} (Padic p) L (localCyclotomic p n)
  letI : Module.Finite (Padic p) L :=
    IsCyclotomicExtension.finiteDimensional {n} (Padic p) L
  letI : Module.Finite (Padic p) (localCyclotomic p n) :=
    IsCyclotomicExtension.finiteDimensional {n} (Padic p) _
  exact ⟨{ __ := e.restrictScalars ℚ
           continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
           continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }⟩

theorem OMA.solution : type_of% @OMA.S_mo_184600.main := by
  intro p ℓ k hp hℓ _
  dsimp only
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : NeZero (ℓ ^ k) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  let F := CyclotomicField (ℓ ^ k) ℚ
  letI : NeZero ((ℓ ^ k : ℕ) : ℚ) := ⟨by exact_mod_cast NeZero.ne (ℓ ^ k)⟩
  letI : IsCyclotomicExtension {ℓ ^ k} ℚ F :=
    CyclotomicField.isCyclotomicExtension (ℓ ^ k) ℚ
  refine ⟨IsCyclotomicExtension.isGalois {ℓ ^ k} ℚ F, ?_, ?_⟩
  · intro q hq hqℓ
    have hqz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    apply (NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hqz).mp
    rw [IsCyclotomicExtension.Rat.discr_prime_pow ℓ k F]
    intro hd
    rcases hqz.dvd_mul.mp hd with hsign | hpow
    · exact hqz.not_unit (isUnit_of_dvd_unit hsign ((isUnit_neg_one : IsUnit (-1 : ℤ)).pow _))
    · exact hqℓ ((Nat.prime_dvd_prime_iff_eq hq hℓ).mp
        (Int.ofNat_dvd.mp (hqz.dvd_of_dvd_pow hpow)))
  · let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hP : P ≠ ⊥ := by simp [P, hp.out.ne_zero]
    haveI : P.IsPrime := (Ideal.span_singleton_prime hpz.ne_zero).mpr hpz
    haveI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
    obtain ⟨Q, hQ, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) P
    have hQ₀ : Q ≠ ⊥ := by
      intro h
      apply hP
      rw [Ideal.liesOver_iff] at hover
      rw [hover, h, Ideal.under_def]
      exact Ideal.comap_bot_of_injective (algebraMap ℤ (𝓞 F))
        (FaithfulSMul.algebraMap_injective _ _)
    let v : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ.isPrime, hQ₀⟩
    exact ⟨v, hover, cyclotomicCompletion p (ℓ ^ k) v hover⟩
