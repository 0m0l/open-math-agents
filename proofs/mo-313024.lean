import OMAStatements.S_mo_313024

open OMA.S_mo_313024
open scoped NumberField Pointwise

private theorem integerRingFrac (L : Type*) [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] :
    IsFractionRing (𝓞 L) L := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have : Algebra.IsAlgebraic ℤ L :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic ℚ L)
  exact IsIntegralClosure.isFractionRing_of_algebraic ℤ (𝓞 L)
    (fun _ hx => by simpa using hx)

private theorem continuousIntegerAction (K L : Type*) [Field K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] :
    letI : TopologicalSpace (𝓞 L) := ⊥
    ContinuousSMul (L ≃ₐ[K] L) (𝓞 L) := by
  let : TopologicalSpace (𝓞 L) := ⊥
  let : DiscreteTopology (𝓞 L) := ⟨rfl⟩
  refine (continuousSMul_iff_stabilizer_isOpen (M := L ≃ₐ[K] L) (X := 𝓞 L)).2 ?_
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := K) (x : L) using 1
  ext g
  change g • x = x ↔ g (x : L) = x
  exact NumberField.RingOfIntegers.coe_injective.eq_iff.symm

private abbrev intPrime (n : ℕ) : Ideal ℤ := Ideal.span {(n : ℤ)}

private theorem intPrime_isPrime (n : ℕ) [hn : Fact n.Prime] : (intPrime n).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hn.out.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hn.out)

private theorem intPrime_ne_bot (n : ℕ) [hn : Fact n.Prime] : intPrime n ≠ ⊥ :=
  Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast hn.out.ne_zero)

private theorem intPrime_isMaximal (n : ℕ) [hn : Fact n.Prime] : (intPrime n).IsMaximal := by
  let := intPrime_isPrime n
  exact (intPrime_isPrime n).isMaximal (intPrime_ne_bot n)

section Localization

variable {R : Type*} [CommRing R] [IsDomain R]
    (p : Ideal R) [p.IsPrime] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

private noncomputable abbrev localFractionAlgebra : Algebra (Localization.AtPrime p) K :=
  IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime p) K
    p.primeCompl (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors

private theorem localFraction :
    letI := localFractionAlgebra p K
    IsFractionRing (Localization.AtPrime p) K := by
  let : Algebra (Localization.AtPrime p) K := localFractionAlgebra p K
  have : IsScalarTower R (Localization.AtPrime p) K :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime p) K
      p.primeCompl (nonZeroDivisors R) p.primeCompl_le_nonZeroDivisors
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl
    (Localization.AtPrime p) K

end Localization

private abbrev L := AlgebraicClosure ℚ

private theorem cubeQuadratic {D : Type*} [Field D] {z : D}
    (hz : IsPrimitiveRoot z 3) : z ^ 2 + z + 1 = 0 := by
  have hp := hz.pow_eq_one
  have he : (z - 1) * (z ^ 2 + z + 1) = 0 := by linear_combination hp
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hz.ne_one (by decide)))

private theorem fixCubeAtTwo
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {K S : Type*} [Field K] [Field S] [Algebra A K] [IsFractionRing A K]
    [Algebra A S] [Algebra K S] [IsScalarTower A K S] [IsSepClosure K S]
    (P : Ideal (integralClosure A S)) [P.IsPrime] (h2 : (2 : integralClosure A S) ∈ P)
    {z : S} (hz : IsPrimitiveRoot z 3) :
    z ∈ strictHenselFraction A K S P := by
  apply (IntermediateField.mem_fixedField_iff _ _).2
  intro g hg
  let w : integralClosure A S := ⟨z, IsIntegral.of_pow (by decide)
    (hz.pow_eq_one.symm ▸ isIntegral_one)⟩
  have hw : w ^ 2 + w + 1 = 0 := Subtype.ext (cubeQuadratic hz)
  have hgw : (g • w) ^ 2 + g • w + 1 = 0 := by
    simpa only [smul_add, smul_pow', smul_one, smul_zero] using congrArg (g • ·) hw
  have hd : (g • w - w) * (g • w + w + 1) = 0 := by
    linear_combination hgw - hw
  rcases mul_eq_zero.mp hd with hd | hd
  · exact congrArg Subtype.val (sub_eq_zero.mp hd)
  · have hc : g • w - w ∈ P := hg w
    let f := Ideal.Quotient.mk P
    have hf : f (g • w) = f w := sub_eq_zero.mp (by
      rw [← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hc)
    have htwo : f (2 : integralClosure A S) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
    have hone : (1 : integralClosure A S ⧸ P) = 0 := by
      have hsum := congrArg f hd
      simp only [map_add, map_one, map_zero, hf] at hsum
      rw [map_ofNat] at htwo
      linear_combination hsum - f w * htwo
    have honeMem : (1 : integralClosure A S) ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_one] using hone)
    exact (‹P.IsPrime›.ne_top (P.eq_top_of_isUnit_mem honeMem isUnit_one)).elim

private noncomputable def integersToLocal (A S : Type*) [CommRing A]
    [Field S] [Algebra A S] : 𝓞 S →+* integralClosure A S :=
  (algebraMap (𝓞 S) S).codRestrict (integralClosure A S).toSubring
    (fun b => b.isIntegral_coe.tower_top)

/-- Clearing a denominator outside the base prime transports inertia to the localization. -/
private theorem localizedInertia {A S K : Type*} [CommRing A]
    [Field S] [Field K] [Algebra A K] [Algebra A S] [Algebra K S] [IsScalarTower A K S]
    (p : Ideal ℤ) [p.IsPrime] [IsLocalization.AtPrime A p] (P : Ideal (integralClosure A S))
    (g : S ≃ₐ[K] S) (hg : g ∈ (P.comap (integersToLocal A S)).inertia (S ≃ₐ[K] S)) :
    g ∈ P.inertia (S ≃ₐ[K] S) := by
  intro x
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl
    (x : S) x.2
  let y : 𝓞 S := ⟨m • (x : S), hm⟩
  have hmem : integersToLocal A S (g • y - y) ∈ P := hg y
  have hmul : integersToLocal A S (g • y - y) =
      (g • x - x) * algebraMap ℤ (integralClosure A S) (m : ℤ) := by
    apply Subtype.ext
    change g (m • (x : S)) - m • (x : S) = (g (x : S) - (x : S)) * ((m : ℤ) : S)
    rw [Submonoid.smul_def, map_zsmul, ← zsmul_sub, zsmul_eq_mul, mul_comm]
  rw [hmul] at hmem
  have hu : IsUnit (algebraMap ℤ (integralClosure A S) (m : ℤ)) := by
    rw [IsScalarTower.algebraMap_apply ℤ A (integralClosure A S)]
    exact (IsLocalization.map_units A m).map (algebraMap A (integralClosure A S))
  exact (P.mul_unit_mem_iff_mem hu).mp hmem

private theorem contractedPrime {A S : Type*} [CommRing A] [Field S] [Algebra A S]
    [IsLocalRing A] (p : Ideal ℤ) [p.IsPrime] [IsLocalization.AtPrime A p]
    (P : (IsLocalRing.maximalIdeal A).primesOver (integralClosure A S)) :
    (P.1.comap (integersToLocal A S)).LiesOver p := by
  constructor
  change p = (P.1.comap (integersToLocal A S)).comap (algebraMap ℤ (𝓞 S))
  rw [Ideal.comap_comap, show (integersToLocal A S).comp (algebraMap ℤ (𝓞 S)) =
    algebraMap ℤ (integralClosure A S) from Subsingleton.elim _ _]
  change p = P.1.under ℤ
  rw [← Ideal.under_under (B := A) P.1, ← Ideal.over_def P.1 (IsLocalRing.maximalIdeal A),
    IsLocalization.AtPrime.under_maximalIdeal A p]

private theorem galMovesPrimitiveCube {S : Type*} [Field S] [Algebra ℚ S] [IsGalois ℚ S]
    {z : S} (hz : IsPrimitiveRoot z 3) : ∃ g : S ≃ₐ[ℚ] S, g z ≠ z := by
  by_contra! h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr h)
  have he : q ^ 2 + q + 1 = 0 := by
    apply (algebraMap ℚ S).injective
    simpa only [map_add, map_pow, map_one, map_zero, hq] using cubeQuadratic hz
  nlinarith [sq_nonneg (q + 1/2)]

private theorem movesCubeAtThree {S : Type*} [Field S] [Algebra ℚ S]
    [IsAlgClosed S] [Algebra.IsAlgebraic ℚ S] [IsGalois ℚ S]
    (Q : (intPrime 3).primesOver (𝓞 S))
    {z : S} (hz : IsPrimitiveRoot z 3) :
    ∃ g ∈ Q.1.inertia (S ≃ₐ[ℚ] S), g z ≠ z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let E : IntermediateField ℚ S := IntermediateField.adjoin ℚ ({z} : Set S)
  let G := S ≃ₐ[ℚ] S
  let H := S ≃ₐ[E] S
  have hzE : z ∈ E := IntermediateField.subset_adjoin ℚ _ rfl
  let zE : E := ⟨z, hzE⟩
  -- The cyclotomic ideal lemmas use the canonical rational algebra.
  let adjoinAlgebra : Algebra ℚ E := E.algebra
  let rationalAlgebra : Algebra ℚ E := DivisionRing.toRatAlgebra
  have hadjoin : @IsCyclotomicExtension {3} ℚ E _ _ adjoinAlgebra :=
    hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hcycl : @IsCyclotomicExtension {3} ℚ E _ _ rationalAlgebra :=
    (show adjoinAlgebra = rationalAlgebra from Subsingleton.elim _ _) ▸ hadjoin
  let : Algebra ℚ E := rationalAlgebra
  have : NumberField E := IsCyclotomicExtension.numberField {3} ℚ E
  let p := intPrime 3
  have hpm : p.IsMaximal := intPrime_isMaximal 3
  let q := Q.1.under (𝓞 E)
  have hq : q.LiesOver p := Ideal.LiesOver.tower_bot Q.1 q p
  have hqm : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q p
  have hdim : Module.finrank (ℤ ⧸ p) (𝓞 E ⧸ q) = 1 := by
    rw [← Ideal.inertiaDeg_eq_of_isMaximal p q]
    exact IsCyclotomicExtension.Rat.inertiaDeg_eq_of_prime 3 E q
  let : Field (ℤ ⧸ p) := Ideal.Quotient.field p
  let : Field (𝓞 E ⧸ q) := Ideal.Quotient.field q
  have hsurj : Function.Surjective (algebraMap (ℤ ⧸ p) (𝓞 E ⧸ q)) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdim).2
  have : IsFractionRing (𝓞 S) S := integerRingFrac S
  have : IsGalois E S := IsGalois.tower_top_intermediateField E
  have : IsGaloisGroup H (𝓞 E) (𝓞 S) := IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 S) E S
  let : TopologicalSpace (𝓞 S) := ⊥
  let : DiscreteTopology (𝓞 S) := ⟨rfl⟩
  have : ContinuousSMul H (𝓞 S) := continuousIntegerAction E S
  have ha (h : H) (b : 𝓞 S) : h.restrictScalars ℚ • b = h • b :=
    NumberField.RingOfIntegers.coe_injective rfl
  have hi (g : G) : (g • Q.1).under (𝓞 E) = q := by
    let q' := (g • Q.1).under (𝓞 E)
    have : q'.LiesOver p := Ideal.LiesOver.tower_bot (g • Q.1) q' p
    change q' = q
    rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' 3 E
      (IsCyclotomicExtension.zeta_spec (n := 3) ℚ E) q',
      IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' 3 E
      (IsCyclotomicExtension.zeta_spec (n := 3) ℚ E) q]
  -- Correct the action on the prime using an automorphism fixing the cube root.
  obtain ⟨g, hg⟩ := galMovesPrimitiveCube hz
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := H)
    (g • Q.1) Q.1 (hi g)
  have hstab : h.restrictScalars ℚ * g ∈ MulAction.stabilizer G Q.1 := by
    change (h.restrictScalars ℚ * g) • Q.1 = Q.1
    rw [mul_smul]
    refine Eq.trans ?_ hh.symm
    ext b
    simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have he : (h.restrictScalars ℚ)⁻¹ = (h⁻¹).restrictScalars ℚ := rfl
    rw [he, ha]
  let g₀ : MulAction.stabilizer G Q.1 := ⟨h.restrictScalars ℚ * g, hstab⟩
  have hz0 : (g₀ : G) z ≠ z := by
    intro he
    apply hg
    apply h.injective
    change h (g z) = h z
    rw [show h z = z from h.commutes zE]
    exact he
  let τ₀ := Ideal.Quotient.stabilizerHom Q.1 p G g₀
  let τ : (𝓞 S ⧸ Q.1) ≃ₐ[𝓞 E ⧸ q] (𝓞 S ⧸ Q.1) :=
    AlgEquiv.ofRingEquiv (f := τ₀.toRingEquiv) (by
      intro b
      obtain ⟨a, rfl⟩ := hsurj b
      change τ₀ (algebraMap (𝓞 E ⧸ q) (𝓞 S ⧸ Q.1) (algebraMap (ℤ ⧸ p) _ a)) =
        algebraMap (𝓞 E ⧸ q) (𝓞 S ⧸ Q.1) (algebraMap (ℤ ⧸ p) _ a)
      have : IsScalarTower (ℤ ⧸ p) (𝓞 E ⧸ q) (𝓞 S ⧸ Q.1) :=
        IsScalarTower.of_algebraMap_eq (Quotient.ind fun a => rfl)
      rw [← IsScalarTower.algebraMap_apply]
      exact τ₀.commutes a)
  -- Correct the resulting action on the residue field while still fixing the cube root.
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) q Q.1 τ
  let σ : G := ((k : H).restrictScalars ℚ)⁻¹ * g₀
  have hinertia : σ ∈ Q.1.inertia G := by
    intro b
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    have hk' (a : 𝓞 S) :
        Ideal.Quotient.mk Q.1 ((k : H) • a) = τ₀ (Ideal.Quotient.mk Q.1 a) :=
      congrArg (fun e : (𝓞 S ⧸ Q.1) ≃ₐ[𝓞 E ⧸ q] (𝓞 S ⧸ Q.1) =>
        e (Ideal.Quotient.mk Q.1 a)) hk
    apply τ₀.injective
    have hcomp : (k : H) • (σ • b) = (g₀ : G) • b := by
      rw [← ha, ← mul_smul, show (k : H).restrictScalars ℚ * σ = (g₀ : G) by simp [σ]]
    have he := hk' (σ • b)
    rw [hcomp] at he
    exact he.symm.trans (Ideal.Quotient.stabilizerHom_apply Q.1 p G g₀ b).symm
  refine ⟨σ, hinertia, ?_⟩
  intro he
  apply hz0
  have hkz : (k : H) z = z := (k : H).commutes zE
  change (k : H).symm ((g₀ : G) z) = z at he
  calc
    (g₀ : G) z = (k : H) ((k : H).symm ((g₀ : G) z)) :=
      ((k : H).apply_symm_apply _).symm
    _ = (k : H) z := congrArg (k : H) he
    _ = z := hkz

private theorem primeAboveNat {A S : Type*} [CommRing A] [IsLocalRing A]
    [Field S] [Algebra A S] (n : ℕ) [(intPrime n).IsPrime]
    [IsLocalization.AtPrime A (intPrime n)]
    (P : (IsLocalRing.maximalIdeal A).primesOver (integralClosure A S)) :
    (n : integralClosure A S) ∈ P.1 := by
  have hmem : (n : ℤ) ∈ (P.1.comap (integersToLocal A S)).under ℤ := by
    rw [← @Ideal.over_def _ _ _ _ _ _ _ (contractedPrime (intPrime n) P)]
    exact Ideal.subset_span (Set.mem_singleton _)
  change integersToLocal A S (algebraMap ℤ (𝓞 S) (n : ℤ)) ∈ P.1 at hmem
  simpa only [map_natCast] using hmem

private theorem nonisoAtTwoAndThree
    {A B S : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Field S] [Algebra ℚ S] [IsSepClosure ℚ S] [IsAlgClosed S]
    [Algebra A ℚ] [Algebra B ℚ] [IsFractionRing A ℚ] [IsFractionRing B ℚ]
    [Algebra A S] [Algebra B S] [IsScalarTower A ℚ S] [IsScalarTower B ℚ S]
    [(intPrime 2).IsPrime] [(intPrime 3).IsPrime]
    [IsLocalization.AtPrime A (intPrime 2)] [IsLocalization.AtPrime B (intPrime 3)]
    (P : (IsLocalRing.maximalIdeal A).primesOver (integralClosure A S))
    (Q : (IsLocalRing.maximalIdeal B).primesOver (integralClosure B S)) :
    ¬ Nonempty (strictHenselFraction A ℚ S P.1 ≃+* strictHenselFraction B ℚ S Q.1) := by
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap ℚ S).injective
  rintro ⟨f⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot S 3
  let F := strictHenselFraction A ℚ S P.1
  let E := strictHenselFraction B ℚ S Q.1
  let w : F := ⟨z, fixCubeAtTwo P.1 (by exact_mod_cast primeAboveNat 2 P) hz⟩
  have hw : IsPrimitiveRoot w 3 := hz.of_map_of_injective F.val.injective
  have hv := (hw.map_of_injective f.injective).map_of_injective E.val.injective
  let Q' : (intPrime 3).primesOver (𝓞 S) :=
    ⟨Q.1.comap (integersToLocal B S), (Ideal.primesOver.isPrime _ Q).comap _, contractedPrime (intPrime 3) Q⟩
  obtain ⟨g, hg, hmove⟩ := movesCubeAtThree Q' hv
  exact hmove ((IntermediateField.mem_fixedField_iff _ _).1 (f w).2 _
    (localizedInertia (intPrime 3) Q.1 g hg))

private theorem closureFaithful (A K S : Type*) [CommRing A] [IsDomain A]
    [Field K] [Field S] [Algebra A K] [IsFractionRing A K]
    [Algebra A S] [Algebra K S] [IsScalarTower A K S] :
    FaithfulSMul A (integralClosure A S) := by
  apply (faithfulSMul_iff_algebraMap_injective A (integralClosure A S)).2
  intro x y h
  refine IsFractionRing.injective A K ((algebraMap K S).injective ?_)
  have h' := congrArg Subtype.val h
  change algebraMap A S x = algebraMap A S y at h'
  simpa only [IsScalarTower.algebraMap_apply A K S] using h'

private theorem intLocalization (p : Ideal ℤ) [p.IsPrime] :
    @IsLocalization.AtPrime ℤ _ (Localization.AtPrime p) _ (Ring.toIntAlgebra _) p _ := by
  let localizationAlgebra : Algebra ℤ (Localization.AtPrime p) := inferInstance
  have h : @IsLocalization.AtPrime ℤ _ (Localization.AtPrime p) _ localizationAlgebra p _ :=
    inferInstance
  exact (show localizationAlgebra = Ring.toIntAlgebra _ from Subsingleton.elim _ _) ▸ h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313024.main) := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : (intPrime 2).IsPrime := intPrime_isPrime 2
  have : (intPrime 3).IsPrime := intPrime_isPrime 3
  let A := Localization.AtPrime (intPrime 2)
  let B := Localization.AtPrime (intPrime 3)
  have : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (intPrime_ne_bot 2) A
  have : IsDiscreteValuationRing B :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (intPrime_ne_bot 3) B
  let : Algebra A ℚ := localFractionAlgebra (intPrime 2) ℚ
  let : Algebra B ℚ := localFractionAlgebra (intPrime 3) ℚ
  have : IsFractionRing A ℚ := localFraction (intPrime 2) ℚ
  have : IsFractionRing B ℚ := localFraction (intPrime 3) ℚ
  let : Algebra ℚ L := AlgebraicClosure.instAlgebra ℚ
  have : IsAlgClosure ℚ L := inferInstanceAs (IsAlgClosure ℚ (AlgebraicClosure ℚ))
  let : Algebra A L := AlgebraicClosure.instAlgebra ℚ
  let : Algebra B L := AlgebraicClosure.instAlgebra ℚ
  have : IsScalarTower A ℚ L := inferInstanceAs (IsScalarTower A ℚ (AlgebraicClosure ℚ))
  have : IsScalarTower B ℚ L := inferInstanceAs (IsScalarTower B ℚ (AlgebraicClosure ℚ))
  have : @IsLocalization.AtPrime ℤ _ A _ (Ring.toIntAlgebra A) (intPrime 2) _ :=
    intLocalization (intPrime 2)
  have : @IsLocalization.AtPrime ℤ _ B _ (Ring.toIntAlgebra B) (intPrime 3) _ :=
    intLocalization (intPrime 3)
  have : FaithfulSMul A (integralClosure A L) := closureFaithful A ℚ L
  have : FaithfulSMul B (integralClosure B L) := closureFaithful B ℚ L
  let P : (IsLocalRing.maximalIdeal A).primesOver (integralClosure A L) :=
    Classical.choice inferInstance
  let Q : (IsLocalRing.maximalIdeal B).primesOver (integralClosure B L) :=
    Classical.choice inferInstance
  exact nonisoAtTwoAndThree P Q (h A B ℚ ℚ L L P Q ⟨RingEquiv.refl ℚ⟩)
