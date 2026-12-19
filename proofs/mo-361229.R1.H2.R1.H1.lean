import OMAReductions.R_mo_361229_R1_H2_R1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section


/-!
Ported source from AxiomMath/Stacks, commit 012108f61d7f92a6ffc35ec3f263b6da5d438125.
Released under Apache-2.0; the accompanying manifest includes the original LICENSE.
Modified for a single-file compatibility check: module/import wrappers and citation attributes
removed; explanatory comments compressed; public sections made ordinary sections and closed
at their original file boundaries. Compatibility repairs are recorded in the accompanying manifest.
Theorem statements are unchanged; all proof repairs use ordinary Lean terms and tactics.
Target: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This is a verification candidate, not a verified proof receipt.
-/

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/Defs.lean
section PortModule0
section

universe u

section

open AlgebraicGeometry CategoryTheory CommRingCat TensorProduct

abbrev Algebra.IsGeometricallyIrreducible (k S : Type u) [Field k] [CommRing S]
    [Algebra k S] : Prop :=
  GeometricallyIrreducible (Spec.map (ofHom (algebraMap k S)))

theorem Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    (k S : Type u) [Field k] [CommRing S] [Algebra k S] :
    Algebra.IsGeometricallyIrreducible k S ↔
      ∀ (k' : Type u) [Field k'] [Algebra k k'],
        IrreducibleSpace (PrimeSpectrum (S ⊗[k] k')) := by
  rw [Algebra.IsGeometricallyIrreducible, geometricallyIrreducible_iff,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => ?_
  exact ⟨fun h _ _ => ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X)
      (pullbackSpecIso k S K) (h ..),
    fun h _ _ => ObjectProperty.prop_of_iso (fun X : Scheme => IrreducibleSpace X)
      (pullbackSpecIso k S K).symm (h ..)⟩

theorem Algebra.isGeometricallyIrreducible_self (k : Type u) [Field k] :
    Algebra.IsGeometricallyIrreducible k k := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro K _ _
  have : IsDomain (k ⊗[k] K) := (Algebra.TensorProduct.lid k K).toMulEquiv.isDomain K
  infer_instance

theorem Algebra.isGeometricallyIrreducible_polynomial (k : Type u) [Field k] :
    Algebra.IsGeometricallyIrreducible k (Polynomial k) := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro K _ _
  have e : (Polynomial k ⊗[k] K) ≃ₐ[k] Polynomial K :=
    (Algebra.TensorProduct.comm k (Polynomial k) K).trans (polyEquivTensor k K).symm
  have : IsDomain (Polynomial k ⊗[k] K) := e.toMulEquiv.isDomain (Polynomial K)
  infer_instance

end
end
end PortModule0

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparableTensor.lean
section PortModule1
section

open scoped TensorProduct

theorem finite_separableClosure_kernel_aux_domain
    (k : Type*) [Field k] (ι : Type*) (k' : Type*) [Field k'] [Algebra k k'] :
    IsDomain (TensorProduct k k' (FractionRing (MvPolynomial ι k))) := by
  let P := MvPolynomial ι k
  let B := FractionRing P
  let S := TensorProduct k P k'
  have hSdom : IsDomain S := by
    have e2 : TensorProduct k k' P ≃ₐ[k'] MvPolynomial ι k' := MvPolynomial.algebraTensorAlgEquiv k
        k'
    have : IsDomain (TensorProduct k k' P) := e2.toMulEquiv.isDomain (MvPolynomial ι k')
    have e1 : TensorProduct k P k' ≃ₐ[k] TensorProduct k k' P := Algebra.TensorProduct.comm k _ _
    exact e1.toMulEquiv.isDomain (TensorProduct k k' P)
  have hinj : Function.Injective (algebraMap P S) := FaithfulSMul.algebraMap_injective P S
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors P)) (TensorProduct P
      S B) :=
    IsLocalization.tensor B (nonZeroDivisors P)
  have hsub : Algebra.algebraMapSubmonoid S (nonZeroDivisors P) ≤ nonZeroDivisors S := by
    rintro x ⟨p, hp, rfl⟩
    have hp' : p ≠ 0 := by simpa [mem_nonZeroDivisors_iff_ne_zero] using hp
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hh => hp' (hinj (by rw [hh]; simp))
  have hdom2 : IsDomain (TensorProduct P S B) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (TensorProduct P S B) hsub
  have ec : TensorProduct P B S ≃ₐ[B] TensorProduct k B k' :=
    Algebra.TensorProduct.cancelBaseChange k P B B k'
  have e0 : TensorProduct P S B ≃ₐ[P] TensorProduct P B S := Algebra.TensorProduct.comm P _ _
  have d1 : IsDomain (TensorProduct P B S) := e0.symm.toMulEquiv.isDomain (TensorProduct P S B)
  have d2 : IsDomain (TensorProduct k B k') := ec.symm.toMulEquiv.isDomain (TensorProduct P B S)
  have e2 : TensorProduct k B k' ≃ₐ[k] TensorProduct k k' B := Algebra.TensorProduct.comm k _ _
  exact e2.symm.toMulEquiv.isDomain (TensorProduct k B k')

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem finite_separableClosure_kernel (k K : Type*) [Field k] [Field K] [Algebra k K]
    (s : Finset K) (htb : IsTranscendenceBasis k (fun x : (s : Set K) => (x : K)))
    (hfin : Module.Finite ↥(IntermediateField.adjoin k (s : Set K))
      ↥(separableClosure (↥(IntermediateField.adjoin k (s : Set K))) K)) :
    Module.Finite k ↥(separableClosure k K) := by
  set F₀ := IntermediateField.adjoin k (s : Set K) with hF₀def
  set k' := separableClosure k K with hk'def
  set E := separableClosure (↥F₀) K with hEdef

  have hstep1 : k' ≤ IntermediateField.restrictScalars k E :=
    separableClosure.le_restrictScalars k (↥F₀) K
  have halg : Algebra.IsAlgebraic k ↥k' := separableClosure.isAlgebraic k K

  have hld : k'.LinearDisjoint (↥F₀) := by
    have hai : AlgebraicIndependent k (fun x : (s : Set K) => (x : K)) := htb.left
    have hr : Set.range (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
    have hadj : IntermediateField.adjoin k (Set.range (fun x : (s : Set K) => (x : K))) = F₀ := by
      rw [hF₀def, hr]
    have efield : FractionRing (MvPolynomial (s : Set K) k) ≃ₐ[k] ↥F₀ :=
      hai.aevalEquivField.trans (IntermediateField.equivOfEq hadj)
    have hdomFr : IsDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k))) :=
      finite_separableClosure_kernel_aux_domain k (s : Set K) ↥k'
    have tcongr : TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k)) ≃ₐ[k]
        TensorProduct k ↥k' ↥F₀ :=
      Algebra.TensorProduct.congr (AlgEquiv.refl) efield
    have hdomF₀ : IsDomain (TensorProduct k ↥k' ↥F₀) :=
      tcongr.symm.toMulEquiv.isDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K)
          k)))
    have hisField : IsField (TensorProduct k ↥k' ↥F₀) :=
      Algebra.TensorProduct.isField_of_isAlgebraic k ↥k' ↥F₀ (Or.inl halg)
    exact IntermediateField.LinearDisjoint.of_isField hisField

  have hrank : Module.rank (↥F₀) ↥(IntermediateField.adjoin (↥F₀) (↑k' : Set K)) = Module.rank k
      ↥k' :=
    hld.adjoin_rank_eq_rank_left_of_isAlgebraic_left
  have hle : IntermediateField.adjoin (↥F₀) (↑k' : Set K) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx => hstep1 hx
  have : Module.Finite (↥F₀) ↥E := hfin
  have hle_rank : Module.rank (↥F₀) ↥(IntermediateField.adjoin (↥F₀) (↑k' : Set K)) ≤ Module.rank
      (↥F₀) ↥E :=
    LinearMap.rank_le_of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  have hE_fin : Module.rank (↥F₀) ↥E < Cardinal.aleph0 := Module.rank_lt_aleph0_iff.mpr
      inferInstance
  have hkk'_fin : Module.rank k ↥k' < Cardinal.aleph0 := by
    rw [← hrank]
    exact hle_rank.trans_lt hE_fin
  exact Module.rank_lt_aleph0_iff.mp hkk'_fin

theorem essFiniteType_separableClosure (k K : Type*) [Field k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] :
    Algebra.EssFiniteType k (separableClosure k K) := by

  obtain ⟨s, hs⟩ :=
      IntermediateField.exists_finset_maximalFor_isTranscendenceBasis_separableClosure k K
  set F₀ := IntermediateField.adjoin k (s : Set K) with hF₀
  have htb : IsTranscendenceBasis k (fun x : (s : Set K) => (x : K)) := hs.left
  have h1 : Algebra.IsAlgebraic
      (↥(Algebra.adjoin k (Set.range (fun x : (s : Set K) => (x : K))))) K := htb.isAlgebraic
  have hr : Set.range (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
  rw [hr] at h1
  have halg : Algebra.IsAlgebraic F₀ K := by
    constructor; intro x; rw [IntermediateField.isAlgebraic_adjoin_iff]; exact h1.isAlgebraic x
  have hEFT : Algebra.EssFiniteType F₀ K :=
    Algebra.EssFiniteType.of_comp k F₀ K
  have hfin : Module.Finite F₀ K :=
    @Algebra.finite_of_essFiniteType_of_isAlgebraic _ _ _ _ _ hEFT halg
  have hMfin : Module.Finite F₀ ↥(separableClosure F₀ K) := by
    have : FiniteDimensional F₀ K := hfin
    exact Module.Finite.of_injective
      (IsScalarTower.toAlgHom F₀ (separableClosure F₀ K) K).toLinearMap Subtype.val_injective
  have hkfin : Module.Finite k ↥(separableClosure k K) :=
    finite_separableClosure_kernel k K s htb hMfin
  infer_instance

theorem part2 (k K : Type*) [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) :
    Module.Finite k (separableClosure k K) := by

  rw [IntermediateField.fg_top_iff] at hfg

  have hef : Algebra.EssFiniteType k (separableClosure k K) :=
    essFiniteType_separableClosure k K

  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem directedUnion_subdomain_isDomain
    (R : Type*) [CommRing R] [Nontrivial R]
    (S : Set (Subalgebra ℕ R))

    (hdir : DirectedOn (· ≤ ·) S)
    (hcover : ∀ x : R, ∃ A ∈ S, x ∈ A)
    (hdom : ∀ A ∈ S, IsDomain A) :
    NoZeroDivisors R := by

  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨A₁, hA₁, haA₁⟩ := hcover a
  obtain ⟨A₂, hA₂, hbA₂⟩ := hcover b
  obtain ⟨A, hA, hA₁A, hA₂A⟩ := hdir A₁ hA₁ A₂ hA₂
  have haA : a ∈ A := hA₁A haA₁
  have hbA : b ∈ A := hA₂A hbA₂
  have := hdom A hA
  set a' : ↥A := ⟨a, haA⟩ with ha'
  set b' : ↥A := ⟨b, hbA⟩ with hb'
  have hab' : a' * b' = 0 := by
    apply Subtype.ext
    push_cast
    simpa using hab
  rcases mul_eq_zero.mp hab' with h | h
  · left
    have : (a' : R) = 0 := by rw [h]; rfl
    simpa [ha'] using this
  · right
    have : (b' : R) = 0 := by rw [h]; rfl
    simpa [hb'] using this

private theorem coeff_isSeparable_of_factor
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    {E : Type*} [Field E] [Algebra F E] (α : E)
    (f : Polynomial K) (hfm : f.Monic) (hfd : f ∣ (minpoly F α).map (algebraMap F K))
    (hsα : (minpoly F α).Separable) (hα0 : minpoly F α ≠ 0) (n : ℕ) :
    IsSeparable F (f.coeff n) := by
  set Ω := AlgebraicClosure K
  set fΩ := f.map (algebraMap K Ω) with hfΩ
  have hfΩmonic : fΩ.Monic := hfm.map _
  have hsplit : fΩ.Splits := IsAlgClosed.splits fΩ
  have hpΩ : (minpoly F α).map (algebraMap F Ω)
      = ((minpoly F α).map (algebraMap F K)).map (algebraMap K Ω) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F K Ω]
  have hpΩne : (minpoly F α).map (algebraMap F Ω) ≠ 0 := by
    rw [hpΩ]
    exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective K Ω)).mpr
      ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective F K)).mpr hα0)
  have hfΩdvd : fΩ ∣ (minpoly F α).map (algebraMap F Ω) := by
    rw [hpΩ, hfΩ]; exact Polynomial.map_dvd _ hfd
  have hroots_mem : ∀ r ∈ fΩ.roots, r ∈ Set.range (algebraMap (separableClosure F Ω) Ω) := by
    intro r hr
    have hrp : r ∈ ((minpoly F α).map (algebraMap F Ω)).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpΩne hfΩdvd) hr
    rw [Polynomial.mem_roots hpΩne] at hrp
    have hev : (minpoly F α).map (algebraMap F Ω) |>.IsRoot r := hrp
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hev
    have hsepr : IsSeparable F r := hsα.of_dvd (minpoly.dvd F r hev)
    exact ⟨⟨r, mem_separableClosure_iff.mpr hsepr⟩, rfl⟩
  have hlift : fΩ ∈ Polynomial.lifts (algebraMap (separableClosure F Ω) Ω) := by
    rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit hfΩmonic]
    apply Subsemiring.multiset_prod_mem
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, hs⟩ := hroots_mem r hr
    rw [Polynomial.mem_lifts]
    refine ⟨(Polynomial.X : Polynomial (separableClosure F Ω)) - Polynomial.C s, ?_⟩
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hs]
  obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts fΩ).mp hlift n
  have hcfΩ : fΩ.coeff n = algebraMap K Ω (f.coeff n) := by rw [hfΩ, Polynomial.coeff_map]
  have hcsep : IsSeparable F (fΩ.coeff n) := by
    rw [← hc]
    have hcs : IsSeparable F c := Algebra.IsSeparable.isSeparable F c
    have hmap : minpoly F (algebraMap (separableClosure F Ω) Ω c) = minpoly F c :=
      minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective _ _) c
    unfold IsSeparable at hcs ⊢
    rwa [hmap]
  rw [hcfΩ] at hcsep
  have hmap2 : minpoly F (algebraMap K Ω (f.coeff n)) = minpoly F (f.coeff n) :=
    minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective K Ω) (f.coeff n)
  unfold IsSeparable at hcsep ⊢
  rwa [hmap2] at hcsep

theorem tensorSep_minpoly_irreducible (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    {E : Type*} [Field E] [Algebra F E] (α : E)
    (hα : IsIntegral F α) (hsα : (minpoly F α).Separable) :
    Irreducible ((minpoly F α).map (algebraMap F K)) := by

  set p := minpoly F α with hp
  have hpm : p.Monic := minpoly.monic hα
  have hpne : p ≠ 0 := hpm.ne_zero
  have hirr : Irreducible p := minpoly.irreducible hα
  have hpdeg : 0 < p.natDegree := hirr.natDegree_pos
  set pK := p.map (algebraMap F K) with hpK
  have hpKm : pK.Monic := hpm.map _
  have hpKdeg : pK.natDegree = p.natDegree := by rw [hpK]; exact hpm.natDegree_map _
  have hinjFK : Function.Injective (algebraMap F K) := FaithfulSMul.algebraMap_injective F K
  rw [Polynomial.Monic.irreducible_iff_natDegree hpKm]
  refine ⟨?_, ?_⟩
  · intro h1
    have : pK.natDegree = 0 := by rw [h1]; simp
    rw [hpKdeg] at this
    omega
  · intro g h hgm hhm hgh
    have hgdvd : g ∣ pK := ⟨h, hgh.symm⟩
    have hglift : g ∈ Polynomial.lifts (algebraMap F K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have hsep : IsSeparable F (g.coeff n) :=
        coeff_isSeparable_of_factor F K α g hgm (by rw [← hpK]; exact hgdvd)
          (by rw [← hp]; exact hsα) (by rw [← hp]; exact hpne) n
      have hmem : g.coeff n ∈ separableClosure F K := mem_separableClosure_iff.mpr hsep
      rw [hsc] at hmem
      exact IntermediateField.mem_bot.mp hmem
    obtain ⟨g₀, hg₀map, hg₀deg, hg₀mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hglift hgm
    have hg₀dvd : g₀ ∣ p := by
      rw [← Polynomial.map_dvd_map (algebraMap F K) hinjFK hg₀mon, hg₀map, ← hpK]
      exact hgdvd
    obtain ⟨e, he⟩ := hg₀dvd
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · left
      have hz : g₀.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · right
      have hez : e.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hpdeg2 : p.natDegree = g₀.natDegree + e.natDegree := by
        rw [he]; exact Polynomial.natDegree_mul (hg₀mon.ne_zero)
          (by rintro rfl; simp only [mul_zero] at he; exact hpne (by rw [he]))
      have hghdeg : pK.natDegree = g.natDegree + h.natDegree := by
        rw [← hgh]; exact hgm.natDegree_mul hhm
      omega

open Polynomial in

theorem tensorSep_finite_isField (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    (L : IntermediateField F (SeparableClosure F)) [FiniteDimensional F L] :
    IsField (K ⊗[F] L) := by

  have hsep : Algebra.IsSeparable F L := IntermediateField.isSeparable_tower_bot F L

  set pb : PowerBasis F L := Field.powerBasisOfFiniteOfSeparable F L with hpb
  set p : F[X] := minpoly F pb.gen with hp
  set pK : K[X] := p.map (algebraMap F K) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite F pb.gen)

  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible F K hsc pb.gen (IsIntegral.of_finite F pb.gen)
      (Algebra.IsSeparable.isSeparable F pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional K (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite

  have hroot : (aeval (AdjoinRoot.root pK) (minpoly F pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← Polynomial.aeval_map_algebraMap K, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : L →ₐ[F] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg

  set φ := Algebra.TensorProduct.lift (Algebra.ofId K (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : K) ⊗ₜ[F] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, Algebra.TensorProduct.lift_tmul]; simp [hg, PowerBasis.lift_gen]

  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff]
    rintro x rfl
    exact ⟨(1 : K) ⊗ₜ[F] pb.gen, hφgen⟩

  have hdimL : Module.finrank F L = p.natDegree := by
    rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank K (K ⊗[F] L) = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank K (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective F K)]
  have hdimeq : Module.finrank K (K ⊗[F] L) = Module.finrank K (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj

  let e : (K ⊗[F] L) ≃ₐ[K] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot pK)) e.toMulEquiv

private theorem map_id_injective_of_injective (F K : Type*) [Field F] [Field K] [Algebra F K]
    {A B : Type*} [Field A] [Field B] [Algebra F A] [Algebra F B] (ι : A →ₐ[F] B)
    (hι : Function.Injective ι) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id K K) ι) :=
  Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := K) ι.toLinearMap hι

set_option synthInstance.maxHeartbeats 40000 in

theorem geomIrred_tensor_sep_isDomain (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥) :
    IsDomain (K ⊗[F] (SeparableClosure F)) := by

  set R := K ⊗[F] (SeparableClosure F) with hR

  let φ : (L : IntermediateField F (SeparableClosure F)) → (K ⊗[F] L →ₐ[K] R) :=
    fun L => Algebra.TensorProduct.map (AlgHom.id K K) L.val

  have hφinj : ∀ (L : IntermediateField F (SeparableClosure F)), Function.Injective (φ L) :=
    fun L => map_id_injective_of_injective F K L.val L.val.injective

  have hmono : ∀ (L₁ L₂ : IntermediateField F (SeparableClosure F)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (Algebra.TensorProduct.map (AlgHom.id K K) (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id K K) (L₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩

  let S : Set (Subalgebra ℕ R) :=
    { A | ∃ L : IntermediateField F (SeparableClosure F),
        FiniteDimensional F L ∧ A = ((φ L).range).restrictScalars ℕ }

  have hcov : ∀ x : R, ∃ L : IntermediateField F (SeparableClosure F),
      FiniteDimensional F L ∧ x ∈ (φ L).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, Subalgebra.zero_mem _⟩
    | tmul k s =>
        refine ⟨IntermediateField.adjoin F {s}, ?_, ?_⟩
        · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
        · refine ⟨k ⊗ₜ[F] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin F {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id K K) _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨L₁, hL₁, haL₁⟩ := ha
        obtain ⟨L₂, hL₂, hbL₂⟩ := hb
        refine ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono L₁ (L₁ ⊔ L₂) le_sup_left haL₁)
          (hmono L₂ (L₁ ⊔ L₂) le_sup_right hbL₂)

  have hnzd : NoZeroDivisors R := by
    refine directedUnion_subdomain_isDomain R S ?_ ?_ ?_
    ·
      rintro A₁ ⟨L₁, hL₁, rfl⟩ A₂ ⟨L₂, hL₂, rfl⟩
      refine ⟨((φ (L₁ ⊔ L₂)).range).restrictScalars ℕ,
        ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, rfl⟩, ?_, ?_⟩
      · exact fun x hx => hmono L₁ (L₁ ⊔ L₂) le_sup_left hx
      · exact fun x hx => hmono L₂ (L₁ ⊔ L₂) le_sup_right hx
    ·
      intro x
      obtain ⟨L, hL, hxL⟩ := hcov x
      exact ⟨((φ L).range).restrictScalars ℕ, ⟨L, hL, rfl⟩, hxL⟩
    ·
      rintro A ⟨L, hL, rfl⟩
      have hfield : IsField (K ⊗[F] L) := tensorSep_finite_isField F K hsc L
      let : Field (K ⊗[F] L) := hfield.toField
      have : IsDomain (K ⊗[F] L) := Field.isDomain
      let e : (K ⊗[F] L) ≃ₐ[K] (φ L).range := AlgEquiv.ofInjective (φ L) (hφinj L)
      have : IsDomain ((φ L).range) := e.symm.toMulEquiv.isDomain (K ⊗[F] L)
      exact (inferInstance : IsDomain ((φ L).range))
  exact NoZeroDivisors.to_isDomain R

theorem tensorSep_algSep_isDomain (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hdom : IsDomain (K ⊗[F] (SeparableClosure F)))
    (Ls : Type) [Field Ls] [Algebra F Ls]
    [Algebra.IsSeparable F Ls] [Algebra.IsAlgebraic F Ls] :
    IsDomain (K ⊗[F] Ls) := by
  have : IsDomain (K ⊗[F] (SeparableClosure F)) := hdom

  let ι : Ls →ₐ[F] SeparableClosure F := IsSepClosed.lift
  have hιinj : Function.Injective ι := ι.injective

  let φ : K ⊗[F] Ls →ₐ[K] K ⊗[F] (SeparableClosure F) :=
    Algebra.TensorProduct.map (AlgHom.id K K) ι
  have hφinj : Function.Injective φ := map_id_injective_of_injective F K ι hιinj

  exact Function.Injective.isDomain φ.toRingHom hφinj
end
end PortModule1

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/IrreducibilityDescent.lean
section PortModule2
section

open scoped TensorProduct

private theorem flat_algebraMap_mem_nonZeroDivisors
    (B : Type*) [CommRing B] [IsDomain B] (R : Type*) [CommRing R] [Algebra B R]
    [Module.Flat B R] (p : B) (hp : p ∈ nonZeroDivisors B) :
    (algebraMap B R) p ∈ nonZeroDivisors R := by
  have hBinj : Function.Injective (LinearMap.lsmul B B p) := by
    intro a b hab
    simp only [LinearMap.lsmul_apply, smul_eq_mul] at hab
    exact mul_left_cancel₀ (nonZeroDivisors.ne_zero hp) hab
  have hT := Module.Flat.lTensor_preserves_injective_linearMap (M := R)
    (LinearMap.lsmul B B p) hBinj
  have hcomm : (TensorProduct.rid B R).toLinearMap.comp
      (LinearMap.lTensor R (LinearMap.lsmul B B p))
      = (LinearMap.lsmul B R p).comp (TensorProduct.rid B R).toLinearMap := by
    ext r
    simp [LinearMap.lsmul_apply, TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  have hRinj : Function.Injective (LinearMap.lsmul B R p) := by
    have h1 : Function.Injective ((TensorProduct.rid B R).toLinearMap.comp
        (LinearMap.lTensor R (LinearMap.lsmul B B p))) :=
      (TensorProduct.rid B R).injective.comp hT
    rw [hcomm] at h1
    intro a b hab
    obtain ⟨a', rfl⟩ := (TensorProduct.rid B R).surjective a
    obtain ⟨b', rfl⟩ := (TensorProduct.rid B R).surjective b
    exact congrArg _ (h1 hab)
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · apply hRinj
    simp only [LinearMap.lsmul_apply, map_zero]
    rw [Algebra.smul_def]; exact hy
  · apply hRinj
    simp only [LinearMap.lsmul_apply, map_zero]
    rw [Algebra.smul_def, mul_comm]; exact hy

private theorem comap_nilradical_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) : (nilradical S).comap f = nilradical R := by
  rw [nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, Ideal.comap_bot_of_injective f hf]
  rfl

theorem tensor_irreducible_of_fractionRing
    (Ls : Type*) [Field Ls] (B : Type*) [CommRing B] [IsDomain B] [Algebra Ls B]
    (L : Type*) [Field L] [Algebra Ls L]
    (hE : IrreducibleSpace (PrimeSpectrum ((FractionRing B) ⊗[Ls] L))) :
    IrreducibleSpace (PrimeSpectrum (B ⊗[Ls] L)) := by

  set R := B ⊗[Ls] L with hR
  set E := FractionRing B with hEdef

  have hloc : IsLocalization (Algebra.algebraMapSubmonoid R (nonZeroDivisors B))
      (TensorProduct B R E) := IsLocalization.tensor E (nonZeroDivisors B)

  have hsub : Algebra.algebraMapSubmonoid R (nonZeroDivisors B) ≤ nonZeroDivisors R := by
    rintro x ⟨p, hp, rfl⟩
    exact flat_algebraMap_mem_nonZeroDivisors B R p hp

  have hlocinj : Function.Injective (algebraMap R (TensorProduct B R E)) :=
    IsLocalization.injective (TensorProduct B R E) hsub

  have eRE : TensorProduct B R E ≃ₐ[B] E ⊗[Ls] L :=
    (Algebra.TensorProduct.comm B R E).trans
      ((Algebra.TensorProduct.cancelBaseChange Ls B E E L).restrictScalars B)

  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at hE ⊢

  have hET : (nilradical (TensorProduct B R E)).IsPrime := by
    rw [← comap_nilradical_of_injective (eRE : TensorProduct B R E →+* E ⊗[Ls] L) eRE.injective]
    exact hE.comap (eRE : TensorProduct B R E →+* E ⊗[Ls] L)

  rw [← comap_nilradical_of_injective _ hlocinj]
  exact hET.comap (algebraMap R (TensorProduct B R E))

theorem tensorField_irreducible_descent_of_algClosure
    (Ls : Type*) [Field Ls] (E : Type*) [Field E] [Algebra Ls E]
    (Ebar : Type*) [Field Ebar] [Algebra Ls Ebar] [Algebra E Ebar]
    [IsScalarTower Ls E Ebar]
    (L : Type*) [Field L] [Algebra Ls L]
    (hEbar : IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L))) :
    IrreducibleSpace (PrimeSpectrum (E ⊗[Ls] L)) := by

  set R0 := E ⊗[Ls] L with hR0
  let eqv : (TensorProduct E R0 Ebar) ≃+* (Ebar ⊗[Ls] L) :=
    (Algebra.TensorProduct.comm E R0 Ebar).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange Ls E Ebar Ebar L).toRingEquiv
  have hT : IrreducibleSpace (PrimeSpectrum (TensorProduct E R0 Ebar)) := by
    let H : PrimeSpectrum (TensorProduct E R0 Ebar) ≃ₜ PrimeSpectrum (Ebar ⊗[Ls] L) :=
    { toFun := PrimeSpectrum.comap eqv.symm.toRingHom
      invFun := PrimeSpectrum.comap eqv.toRingHom
      left_inv := by intro x; simp [← PrimeSpectrum.comap_comp_apply]
      right_inv := by intro x; simp [← PrimeSpectrum.comap_comp_apply]
      continuous_toFun := PrimeSpectrum.continuous_comap _
      continuous_invFun := PrimeSpectrum.continuous_comap _ }
    exact H.irreducibleSpace_iff.mpr hEbar
  have hsurj := PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := R0) (B := TensorProduct E R0 Ebar)
  exact Function.Surjective.irreducibleSpace
      (PrimeSpectrum.continuous_comap _) hsurj

theorem irreducibleSpace_baseChange_purelyInseparable
    (Ls' : Type*) [Field Ls'] (B' : Type*) [CommRing B'] [IsDomain B'] [Algebra Ls' B']
    (L : Type*) [Field L] [Algebra Ls' L] [IsPurelyInseparable Ls' L] :
    IrreducibleSpace (PrimeSpectrum (B' ⊗[Ls'] L)) := by

  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  set R := B' ⊗[Ls'] L with hR
  have : Nontrivial R := by infer_instance
  obtain ⟨q, hq⟩ := ExpChar.exists Ls'
  have hqne : q ≠ 0 := (expChar_pos Ls' q).ne'
  have hinjLs : Function.Injective (algebraMap Ls' R) := (algebraMap Ls' R).injective
  have : ExpChar R q := expChar_of_injective_ringHom hinjLs q
  set φ : B' →+* R := Algebra.TensorProduct.includeLeftRingHom with hφ
  have hφinj : Function.Injective φ := by
    have hL : Function.Injective (algebraMap Ls' L) := (algebraMap Ls' L).injective
    exact Algebra.TensorProduct.includeLeft_injective (S := Ls') hL
  have hext : ∀ (z : R) (m : ℕ), z ^ (q ^ m) ∈ φ.range →
      ∀ N, m ≤ N → z ^ (q ^ N) ∈ φ.range := by
    intro z m hm N hN
    have hzz : z ^ (q ^ N) = (z ^ (q ^ m)) ^ (q ^ (N - m)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hN]
    rw [hzz]; exact Subring.pow_mem _ hm _
  have key : ∀ z : R, ∃ n : ℕ, z ^ (q ^ n) ∈ φ.range := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b x =>
        obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem Ls' q x
        refine ⟨n, ?_⟩
        have hpt : (b ⊗ₜ[Ls'] x : R) ^ (q ^ n) = φ (c • b ^ (q ^ n)) := by
          rw [Algebra.TensorProduct.tmul_pow, ← hc, hφ]
          show _ = Algebra.TensorProduct.includeLeftRingHom (c • b ^ (q ^ n))
          rw [Algebra.TensorProduct.includeLeftRingHom_apply,
            Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
        rw [hpt]; exact ⟨_, rfl⟩
    | add z w hz hw =>
        obtain ⟨nz, hnz⟩ := hz
        obtain ⟨nw, hnw⟩ := hw
        refine ⟨max nz nw, ?_⟩
        have hadd : (z + w) ^ (q ^ (max nz nw))
            = z ^ (q ^ (max nz nw)) + w ^ (q ^ (max nz nw)) := by
          have := (iterateFrobenius R q (max nz nw)).map_add z w
          simpa [iterateFrobenius_def] using this
        rw [hadd]
        exact Subring.add_mem _ (hext z nz hnz _ (le_max_left _ _))
          (hext w nw hnw _ (le_max_right _ _))
  constructor
  · rw [Ideal.ne_top_iff_one, mem_nilradical]
    rintro ⟨k, hk⟩
    simp at hk
  · intro x y hxy
    rw [mem_nilradical] at hxy
    obtain ⟨nx, ax, hax⟩ := key x
    obtain ⟨ny, ay, hay⟩ := key y
    set N := max nx ny with hN
    have hxN : x ^ (q ^ N) ∈ φ.range := hext x nx ⟨ax, hax⟩ N (le_max_left _ _)
    have hyN : y ^ (q ^ N) ∈ φ.range := hext y ny ⟨ay, hay⟩ N (le_max_right _ _)
    obtain ⟨a, ha⟩ := hxN
    obtain ⟨b, hb⟩ := hyN
    have hqNne : q ^ N ≠ 0 := pow_ne_zero _ hqne
    have heq : (x * y) ^ (q ^ N) = φ (a * b) := by
      rw [mul_pow, ← ha, ← hb, map_mul]
    have hprodnil : IsNilpotent ((x * y) ^ (q ^ N)) := by
      obtain ⟨k, hk⟩ := hxy
      refine ⟨k, ?_⟩
      rw [← pow_mul, mul_comm (q ^ N) k, pow_mul, hk, zero_pow hqNne]
    rw [heq] at hprodnil
    have habnil : IsNilpotent (a * b) := by
      obtain ⟨k, hk⟩ := hprodnil
      exact ⟨k, hφinj (by rwa [map_pow, map_zero])⟩
    have hab0 : a * b = 0 := IsReduced.eq_zero _ habnil
    rcases mul_eq_zero.mp hab0 with h0 | h0
    · left
      rw [mem_nilradical]
      exact ⟨q ^ N, by rw [← ha, h0, map_zero]⟩
    · right
      rw [mem_nilradical]
      exact ⟨q ^ N, by rw [← hb, h0, map_zero]⟩

set_option synthInstance.maxHeartbeats 40000 in

theorem perfectBase_algClosure_tensor_isField
    (P : Type*) [Field P] [PerfectField P]
    (Ω : Type*) [Field Ω] [Algebra P Ω] [IsAlgClosed Ω]
    [Algebra.IsSeparable P Ω] [Algebra.IsAlgebraic P Ω]
    (L' : Type*) [Field L'] [Algebra P L']
    (hsc : separableClosure P L' = ⊥) :
    IsField (Ω ⊗[P] L') := by

  have : IsSepClosure P Ω := ⟨IsSepClosed.of_isAlgClosed Ω, inferInstance⟩
  let eΩ : Ω ≃ₐ[P] (SeparableClosure P) := IsSepClosure.equiv P Ω (SeparableClosure P)

  let e1 : (Ω ⊗[P] L') ≃ₐ[P] ((SeparableClosure P) ⊗[P] L') :=
    Algebra.TensorProduct.congr eΩ (AlgEquiv.refl)
  let e2 : ((SeparableClosure P) ⊗[P] L') ≃ₐ[P] (L' ⊗[P] (SeparableClosure P)) :=
    Algebra.TensorProduct.comm P (SeparableClosure P) L'
  let e : (Ω ⊗[P] L') ≃ₐ[P] (L' ⊗[P] (SeparableClosure P)) := e1.trans e2

  suffices h : IsField (L' ⊗[P] (SeparableClosure P)) by
    exact MulEquiv.isField h e.toMulEquiv

  set R := L' ⊗[P] (SeparableClosure P) with hR
  have : IsDomain R := geomIrred_tensor_sep_isDomain P L' hsc
  let φ : (L : IntermediateField P (SeparableClosure P)) → (L' ⊗[P] L →ₐ[L'] R) :=
    fun L => Algebra.TensorProduct.map (AlgHom.id L' L') L.val
  have hφinj : ∀ (L : IntermediateField P (SeparableClosure P)), Function.Injective (φ L) := by
    intro L
    have key : (φ L).toLinearMap = LinearMap.lTensor L' (L.val.toLinearMap) := by
      apply TensorProduct.ext'
      intro x y
      show (φ L) (x ⊗ₜ[P] y) = LinearMap.lTensor L' (L.val.toLinearMap) (x ⊗ₜ[P] y)
      rw [LinearMap.lTensor_tmul]
      show Algebra.TensorProduct.map (AlgHom.id L' L') L.val (x ⊗ₜ[P] y) = _
      rw [Algebra.TensorProduct.map_tmul]
      rfl
    rw [show ⇑(φ L) = ⇑(LinearMap.lTensor L' (L.val.toLinearMap)) from by rw [← key]; rfl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ L.val.injective
  have hmono : ∀ (L₁ L₂ : IntermediateField P (SeparableClosure P)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (Algebra.TensorProduct.map (AlgHom.id L' L') (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id L' L') (L₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  have hcov : ∀ x : R, ∃ L : IntermediateField P (SeparableClosure P),
      FiniteDimensional P L ∧ x ∈ (φ L).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, inferInstance, Subalgebra.zero_mem _⟩
    | tmul k s =>
        refine ⟨IntermediateField.adjoin P {s}, ?_, ?_⟩
        · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
        · refine ⟨k ⊗ₜ[P] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin P {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id L' L') _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨L₁, hL₁, haL₁⟩ := ha
        obtain ⟨L₂, hL₂, hbL₂⟩ := hb
        refine ⟨L₁ ⊔ L₂, IntermediateField.finiteDimensional_sup L₁ L₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono L₁ (L₁ ⊔ L₂) le_sup_left haL₁)
          (hmono L₂ (L₁ ⊔ L₂) le_sup_right hbL₂)
  refine ⟨exists_pair_ne R, fun x y => mul_comm x y, ?_⟩
  intro a ha
  obtain ⟨L, hL, haL⟩ := hcov a
  have : FiniteDimensional P L := hL
  have hfield : IsField (L' ⊗[P] L) := tensorSep_finite_isField P L' hsc L
  let : Field (L' ⊗[P] L) := hfield.toField
  have : IsDomain (L' ⊗[P] L) := Field.isDomain

  let e : (L' ⊗[P] L) ≃ₐ[L'] (φ L).range := AlgEquiv.ofInjective (φ L) (hφinj L)
  have hrangeField : IsField ((φ L).range) := MulEquiv.isField hfield e.symm.toMulEquiv

  set a' : (φ L).range := ⟨a, haL⟩ with ha'
  have ha'0 : a' ≠ 0 := by
    intro h
    apply ha
    have : (a' : R) = 0 := by rw [h]; rfl
    simpa [ha'] using this
  obtain ⟨c, hc⟩ := hrangeField.mul_inv_cancel ha'0
  refine ⟨(c : R), ?_⟩
  have : ((a' * c : (φ L).range) : R) = ((1 : (φ L).range) : R) := by rw [hc]
  rw [Subalgebra.coe_mul, Subalgebra.coe_one] at this
  simpa [ha'] using this

theorem algClosure_tensor_fg
    (P : Type*) [Field P]
    (Ω : Type*) [Field Ω] [Algebra P Ω]
    (L' : Type*) [Field L'] [Algebra P L']
    (hfg : (⊤ : IntermediateField P L').FG)
    (hF : IsField (Ω ⊗[P] L')) :
    letI : Field (Ω ⊗[P] L') := hF.toField
    (⊤ : IntermediateField Ω (Ω ⊗[P] L')).FG := by

  let : Field (Ω ⊗[P] L') := hF.toField
  classical
  rw [IntermediateField.fg_def] at hfg
  obtain ⟨S, hSfin, hSadj⟩ := hfg
  refine ⟨hSfin.toFinset.image (Algebra.TensorProduct.includeRight : L' →ₐ[P] _), ?_⟩
  rw [Finset.coe_image, Set.Finite.coe_toFinset]
  set K : IntermediateField Ω (Ω ⊗[P] L') :=
    IntermediateField.adjoin Ω (Algebra.TensorProduct.includeRight '' S) with hK
  have hmem : ∀ b : L', (Algebra.TensorProduct.includeRight b : Ω ⊗[P] L') ∈ K := by
    have hsub : S ⊆ ((K.restrictScalars P).comap
        (Algebra.TensorProduct.includeRight)) := by
      intro s hs
      show Algebra.TensorProduct.includeRight s ∈ K
      exact IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
    have hle : IntermediateField.adjoin P S ≤
        (K.restrictScalars P).comap (Algebra.TensorProduct.includeRight) :=
      IntermediateField.adjoin_le_iff.mpr hsub
    rw [hSadj] at hle
    intro b
    exact hle (by trivial)

  have hpure : ∀ x : Ω ⊗[P] L', x ∈ {t | ∃ a b, a ⊗ₜ[P] b = t} →
      x ∈ (K.toSubalgebra.restrictScalars P) := by
    rintro x ⟨a, b, rfl⟩
    have hx : a ⊗ₜ[P] b
        = algebraMap Ω (Ω ⊗[P] L') a * Algebra.TensorProduct.includeRight b := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul]; simp
    show a ⊗ₜ[P] b ∈ K.toSubalgebra
    rw [hx]
    exact mul_mem (K.algebraMap_mem a) (hmem b)
  rw [eq_top_iff]
  rintro x -
  have hxsub : x ∈ K.toSubalgebra.restrictScalars P := by
    have htop : Algebra.adjoin P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t} = ⊤ :=
      Algebra.TensorProduct.adjoin_tmul_eq_top P Ω L'
    have hsub2 : Algebra.adjoin P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t}
        ≤ K.toSubalgebra.restrictScalars P :=
      Algebra.adjoin_le hpure
    have hx : x ∈ Algebra.adjoin P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t} := by
      rw [htop]; trivial
    exact hsub2 hx
  exact hxsub

open Polynomial in

theorem tensorSep_finite_isField'
    (K₀ : Type*) [Field K₀] (M : Type*) [Field M] [Algebra K₀ M]
    (hsc : separableClosure K₀ M = ⊥)
    (F' : Type*) [Field F'] [Algebra K₀ F'] [Algebra.IsSeparable K₀ F'] [FiniteDimensional K₀ F'] :
    IsField (M ⊗[K₀] F') := by
  set pb : PowerBasis K₀ F' := Field.powerBasisOfFiniteOfSeparable K₀ F' with hpb
  set p : K₀[X] := minpoly K₀ pb.gen with hp
  set pK : M[X] := p.map (algebraMap K₀ M) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite K₀ pb.gen)
  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible K₀ M hsc pb.gen (IsIntegral.of_finite K₀ pb.gen)
      (Algebra.IsSeparable.isSeparable K₀ pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional M (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite
  have hroot : (aeval (AdjoinRoot.root pK) (minpoly K₀ pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← Polynomial.aeval_map_algebraMap M, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : F' →ₐ[K₀] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg
  set φ := Algebra.TensorProduct.lift (Algebra.ofId M (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : M) ⊗ₜ[K₀] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, Algebra.TensorProduct.lift_tmul]; simp [hg, PowerBasis.lift_gen]
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff]
    rintro x rfl
    exact ⟨(1 : M) ⊗ₜ[K₀] pb.gen, hφgen⟩
  have hdimL : Module.finrank K₀ F' = p.natDegree := by rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank M (M ⊗[K₀] F') = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank M (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective K₀ M)]
  have hdimeq : Module.finrank M (M ⊗[K₀] F') = Module.finrank M (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj
  let ee : (M ⊗[K₀] F') ≃ₐ[M] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (Field.toIsField (AdjoinRoot pK)) ee.toMulEquiv
end
end PortModule2

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/AlgClosedBase.lean
section PortModule3
section

open scoped TensorProduct

theorem algClosedBase_omega_alg_closed_in_Ebar
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (β : Ebar) (hβ : IsIntegral Ω β) :
    β ∈ Set.range (algebraMap Ω Ebar) := by
  have hirr : Irreducible (minpoly Ω β) := minpoly.irreducible hβ
  have hdeg : (minpoly Ω β).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible Ω hirr
  exact minpoly.mem_range_of_degree_eq_one Ω β hdeg

theorem algClosedBase_mvpoly_exists_eval_ne_zero
    (Ω : Type*) [Field Ω] [Infinite Ω] (ι : Type*)
    (h : MvPolynomial ι Ω) (hh : h ≠ 0) :
    ∃ x : ι → Ω, MvPolynomial.eval x h ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hh (MvPolynomial.funext (fun x => by rw [hcon x, map_zero]))

theorem algClosedBase_mvpoly_eq_zero_of_vanish
    (Ω : Type*) [Field Ω] [Infinite Ω] (ι : Type*) (a g : MvPolynomial ι Ω)
    (ha : a ≠ 0)
    (hvanish : ∀ x : ι → Ω, MvPolynomial.eval x a ≠ 0 → MvPolynomial.eval x g = 0) :
    g = 0 := by
  have hag : a * g = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x a = 0
    · rw [hx, zero_mul]
    · rw [hvanish x hx, mul_zero]
  rcases mul_eq_zero.mp hag with h | h
  · exact absurd h ha
  · exact h

open MvPolynomial in

noncomputable def algClosedBase_myPhi (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (ι : Type*) (lam : ι → Ω) :
    (Ebar ⊗[Ω] MvPolynomial ι Ω) →ₐ[Ω] Ebar :=
  (Algebra.TensorProduct.rid Ω Ω Ebar).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id Ω Ebar) (MvPolynomial.aeval lam))

open MvPolynomial in

theorem algClosedBase_myPhi_tmul (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (ι : Type*) (lam : ι → Ω) (a : Ebar) (h : MvPolynomial ι Ω) :
    algClosedBase_myPhi Ω Ebar ι lam (a ⊗ₜ[Ω] h)
      = a * algebraMap Ω Ebar (MvPolynomial.aeval lam h) := by
  show (Algebra.TensorProduct.rid Ω Ω Ebar)
    (Algebra.TensorProduct.map (AlgHom.id Ω Ebar) (MvPolynomial.aeval lam) (a ⊗ₜ[Ω] h)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.rid_tmul,
    Algebra.smul_def, mul_comm]

noncomputable def algClosedBase_jK (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    MvPolynomial ι Ω →ₐ[Ω] K₀ :=
  e.toAlgHom.comp
    (IsScalarTower.toAlgHom Ω (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω)))

theorem algClosedBase_jK_apply (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (c : MvPolynomial ι Ω) :
    algClosedBase_jK Ω K₀ ι e c
      = e (algebraMap (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω)) c) := rfl

theorem algClosedBase_clear_one (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (k : K₀) :
    ∃ (a : MvPolynomial ι Ω) (c : MvPolynomial ι Ω), c ≠ 0 ∧
      algClosedBase_jK Ω K₀ ι e c * k = algClosedBase_jK Ω K₀ ι e a := by
  obtain ⟨a, c, hc, hac⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι Ω) (e.symm k)
  have hcne : c ≠ 0 := nonZeroDivisors.ne_zero hc
  refine ⟨a, c, hcne, ?_⟩
  set f := algebraMap (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω)) with hf
  have hfc : f c ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective (MvPolynomial ι Ω)
      (FractionRing (MvPolynomial ι Ω)))).mpr hcne
  have h1 : f a = e.symm k * f c := by
    field_simp [f] at hac ⊢
    linear_combination hac
  rw [algClosedBase_jK_apply, algClosedBase_jK_apply, h1, map_mul, AlgEquiv.apply_symm_apply,
    mul_comm]

noncomputable def algClosedBase_incl (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    (Ebar ⊗[Ω] MvPolynomial ι Ω) →ₐ[Ω] (Ebar ⊗[Ω] K₀) :=
  Algebra.TensorProduct.map (AlgHom.id Ω Ebar) (algClosedBase_jK Ω K₀ ι e)

theorem algClosedBase_incl_tmul (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (x : Ebar) (a : MvPolynomial ι Ω) :
    algClosedBase_incl Ω Ebar K₀ ι e (x ⊗ₜ[Ω] a) = x ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e a := by
  rw [algClosedBase_incl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

theorem algClosedBase_clear_gen (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (b : Ebar ⊗[Ω] K₀) :
    ∃ (c : MvPolynomial ι Ω) (b₀ : Ebar ⊗[Ω] MvPolynomial ι Ω), c ≠ 0 ∧
      algClosedBase_incl Ω Ebar K₀ ι e b₀ = (1 ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e c) * b := by
  induction b using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
  | tmul x k =>
      obtain ⟨a, c, hc, hck⟩ := algClosedBase_clear_one Ω K₀ ι e k
      refine ⟨c, x ⊗ₜ[Ω] a, hc, ?_⟩
      rw [algClosedBase_incl_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hck]
  | add x y hx hy =>
      obtain ⟨cx, bx, hcx, hbx⟩ := hx
      obtain ⟨cy, by', hcy, hby⟩ := hy
      refine ⟨cx * cy, ((1 : Ebar) ⊗ₜ[Ω] cy) * bx + ((1 : Ebar) ⊗ₜ[Ω] cx) * by',
        mul_ne_zero hcx hcy, ?_⟩
      have key : (1 : Ebar) ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e (cx * cy)
          = (1 ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e cx)
              * ((1 : Ebar) ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e cy) := by
        rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [map_add, map_mul, map_mul, algClosedBase_incl_tmul, algClosedBase_incl_tmul, hbx, hby,
        key]
      ring

theorem algClosedBase_jK_injective (Ω : Type*) [Field Ω] (K₀ : Type*) [Field K₀] [Algebra Ω K₀]
    (ι : Type*) (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    Function.Injective (algClosedBase_jK Ω K₀ ι e) := by
  intro a b hab
  rw [algClosedBase_jK_apply, algClosedBase_jK_apply] at hab
  exact IsFractionRing.injective (MvPolynomial ι Ω) (FractionRing (MvPolynomial ι Ω))
    (e.injective hab)

theorem algClosedBase_incl_injective (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) :
    Function.Injective (algClosedBase_incl Ω Ebar K₀ ι e) := by
  exact TensorProduct.map_injective_of_flat_flat (AlgHom.id Ω Ebar).toLinearMap
    (algClosedBase_jK Ω K₀ ι e).toLinearMap Function.injective_id
    (algClosedBase_jK_injective Ω K₀ ι e)

theorem algClosedBase_myPhi_repr (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (ι : Type*) (b : Module.Basis (Module.Free.ChooseBasisIndex Ω Ebar) Ω Ebar) (lam : ι → Ω)
    (w : Ebar ⊗[Ω] MvPolynomial ι Ω) (i : Module.Free.ChooseBasisIndex Ω Ebar) :
    b.repr (algClosedBase_myPhi Ω Ebar ι lam w) i
      = MvPolynomial.eval lam
          ((Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
            (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x h =>
      rw [algClosedBase_myPhi_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.basis_repr_tmul, MvPolynomial.aeval_eq_eval, mul_comm x,
        ← Algebra.smul_def, map_smul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]

theorem algClosedBase_incl_repr (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    (b : Module.Basis (Module.Free.ChooseBasisIndex Ω Ebar) Ω Ebar)
    (w : Ebar ⊗[Ω] MvPolynomial ι Ω) (i : Module.Free.ChooseBasisIndex Ω Ebar) :
    (Algebra.TensorProduct.basis K₀ b).repr
        (Algebra.TensorProduct.comm Ω Ebar K₀ (algClosedBase_incl Ω Ebar K₀ ι e w)) i
      = algClosedBase_jK Ω K₀ ι e
          ((Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
            (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x h =>
      rw [algClosedBase_incl_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.basis_repr_tmul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul]
      congr 1
      rw [MvPolynomial.algebraMap_eq,
        show (MvPolynomial.C ((b.repr x) i) : MvPolynomial ι Ω)
          = algebraMap Ω (MvPolynomial ι Ω) ((b.repr x) i) from rfl,
        AlgHom.commutes]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]

theorem algClosedBase_isIntegral_of_relation (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (d : ℕ) (c : ℕ → Ω) (hcd : c d ≠ 0) (β : Ebar)
    (hroot : ∑ j ∈ Finset.range (d + 1), algebraMap Ω Ebar (c j) * β ^ j = 0) :
    IsIntegral Ω β := by
  rw [← isAlgebraic_iff_isIntegral]
  refine ⟨∑ j ∈ Finset.range (d+1), Polynomial.C (c j) * Polynomial.X ^ j, ?_, ?_⟩
  · intro hp
    apply hcd
    have := congrArg (fun q => Polynomial.coeff q d) hp
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Finset.sum_ite_eq'] using this
  · rw [map_sum, ← hroot]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

theorem algClosedBase_specialization_slice
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    (u v : Ebar ⊗[Ω] MvPolynomial ι Ω) (hv : v ≠ 0)
    (d : ℕ) (a : ℕ → MvPolynomial ι Ω) (had : a d ≠ 0)
    (hrel : ∑ j ∈ Finset.range (d + 1),
        (1 ⊗ₜ[Ω] a j) * u ^ j * v ^ (d - j) = 0) :
    ∃ r : K₀, algClosedBase_incl Ω Ebar K₀ ι e u
      = (1 ⊗ₜ[Ω] r) * algClosedBase_incl Ω Ebar K₀ ι e v := by
  classical
  have : Infinite Ω := inferInstance
  set κ := Module.Free.ChooseBasisIndex Ω Ebar with hκ
  set b : Module.Basis κ Ω Ebar := Module.Free.chooseBasis Ω Ebar with hb

  set co : (Ebar ⊗[Ω] MvPolynomial ι Ω) → κ → MvPolynomial ι Ω := fun w i =>
    (Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
      (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i with hco
  have hcop : ∀ w i, co w i = (Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr
      (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) w) i := fun w i => by rw [hco]

  have hvc_ne : ∃ i, co v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    have h0 : (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω) v) = 0 := by
      apply (Algebra.TensorProduct.basis (MvPolynomial ι Ω) b).repr.injective
      rw [map_zero]
      refine Finsupp.ext (fun i => ?_)
      rw [← hcop v i, hcon i, Finsupp.coe_zero, Pi.zero_apply]
    have hinj := (Algebra.TensorProduct.comm Ω Ebar (MvPolynomial ι Ω)).injective
    apply hinj
    rw [h0, map_zero]
  obtain ⟨istar, hvstar⟩ := hvc_ne

  have hkey : ∀ i, co u i * co v istar = co u istar * co v i := by
    intro i
    have := algClosedBase_mvpoly_eq_zero_of_vanish Ω ι (a d * co v istar)
      (co u i * co v istar - co u istar * co v i) (mul_ne_zero had hvstar) ?_
    · exact sub_eq_zero.mp this
    ·
      intro lam hlam
      rw [map_mul] at hlam
      have hadlam : MvPolynomial.eval lam (a d) ≠ 0 := fun h => hlam (by rw [h, zero_mul])
      have hvstarlam : MvPolynomial.eval lam (co v istar) ≠ 0 := fun h => hlam (by rw [h, mul_zero])

      set Φ := algClosedBase_myPhi Ω Ebar ι lam with hΦ
      set pu := Φ u with hpu
      set pv := Φ v with hpv
      have hpv_ne : pv ≠ 0 := by
        intro h
        apply hvstarlam
        have hb2 := algClosedBase_myPhi_repr Ω Ebar ι b lam v istar
        rw [← hΦ, ← hpv, h, ← hcop v istar] at hb2
        simpa using hb2.symm

      have hΦrel : ∑ j ∈ Finset.range (d + 1),
          algebraMap Ω Ebar (MvPolynomial.eval lam (a j)) * pu ^ j * pv ^ (d - j) = 0 := by
        have := congrArg Φ hrel
        rw [map_sum, map_zero] at this
        rw [← this]
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_mul, map_mul, map_pow, map_pow, ← hpu, ← hpv]
        congr 1
        congr 1
        rw [hΦ, algClosedBase_myPhi_tmul, one_mul, MvPolynomial.aeval_eq_eval]

      set β := pu * pv⁻¹ with hβ
      have hβrel : ∑ j ∈ Finset.range (d + 1),
          algebraMap Ω Ebar (MvPolynomial.eval lam (a j)) * β ^ j = 0 := by
        have hpvd : pv ^ d ≠ 0 := pow_ne_zero d hpv_ne
        apply mul_right_cancel₀ hpvd
        rw [zero_mul, ← hΦrel, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range, Nat.lt_succ_iff] at hj
        have hk : pv⁻¹ ^ j * pv ^ d = pv ^ (d - j) := by
          have h2 : pv ^ d = pv ^ j * pv ^ (d - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
          rw [h2, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hpv_ne), one_mul]
        rw [hβ, mul_pow, mul_assoc, mul_assoc, hk, mul_assoc]

      have hβint : IsIntegral Ω β :=
        algClosedBase_isIntegral_of_relation Ω Ebar d (fun j => MvPolynomial.eval lam (a j))
          hadlam β hβrel
      obtain ⟨cc, hcc⟩ := algClosedBase_omega_alg_closed_in_Ebar Ω Ebar β hβint

      have hpu_eq : pu = cc • pv := by
        rw [Algebra.smul_def, hcc, hβ, mul_assoc, inv_mul_cancel₀ hpv_ne, mul_one]

      have hslice : ∀ i, MvPolynomial.eval lam (co u i) = cc * MvPolynomial.eval lam (co v i) := by
        intro i
        have hu := algClosedBase_myPhi_repr Ω Ebar ι b lam u i
        have hvv := algClosedBase_myPhi_repr Ω Ebar ι b lam v i
        rw [← hΦ, ← hpu, ← hcop u i] at hu
        rw [← hΦ, ← hpv, ← hcop v i] at hvv
        rw [hpu_eq, map_smul, Finsupp.smul_apply, smul_eq_mul, hvv] at hu
        rw [← hu]

      rw [map_sub, map_mul, map_mul, hslice i, hslice istar]
      ring

  have hjvstar : algClosedBase_jK Ω K₀ ι e (co v istar) ≠ 0 := by
    exact (map_ne_zero_iff _ (algClosedBase_jK_injective Ω K₀ ι e)).2 hvstar
  set r : K₀ := algClosedBase_jK Ω K₀ ι e (co u istar) * (algClosedBase_jK Ω K₀ ι e (co v istar))⁻¹
    with hr
  refine ⟨r, ?_⟩

  have hjK : ∀ i, algClosedBase_jK Ω K₀ ι e (co u i)
      = r * algClosedBase_jK Ω K₀ ι e (co v i) := by
    intro i
    have happ := congrArg (algClosedBase_jK Ω K₀ ι e) (hkey i)
    rw [map_mul, map_mul] at happ
    rw [hr]
    field_simp
    linear_combination happ

  apply (Algebra.TensorProduct.comm Ω Ebar K₀).injective
  apply (Algebra.TensorProduct.basis K₀ b).repr.injective
  ext i
  rw [algClosedBase_incl_repr Ω Ebar K₀ ι e b u i, ← hcop u i]
  rw [map_mul]
  rw [Algebra.TensorProduct.comm_tmul]
  rw [show (r ⊗ₜ[Ω] (1 : Ebar)) * (Algebra.TensorProduct.comm Ω Ebar K₀)
      (algClosedBase_incl Ω Ebar K₀ ι e v)
      = r • (Algebra.TensorProduct.comm Ω Ebar K₀) (algClosedBase_incl Ω Ebar K₀ ι e v) from by
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
    algClosedBase_incl_repr Ω Ebar K₀ ι e b v i, ← hcop v i]
  exact hjK i

theorem algClosedBase_clear_to_relation
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k)
    (β : FractionRing (Ebar ⊗[Ω] K₀)) (hβ : IsIntegral K₀ β) :
    ∃ (u v : Ebar ⊗[Ω] MvPolynomial ι Ω) (d : ℕ) (a : ℕ → MvPolynomial ι Ω),
      v ≠ 0 ∧ a d ≠ 0 ∧
      (∑ j ∈ Finset.range (d + 1), (1 ⊗ₜ[Ω] a j) * u ^ j * v ^ (d - j) = 0) ∧
      algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
            (algClosedBase_incl Ω Ebar K₀ ι e v) ≠ 0 ∧
      β * algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
            (algClosedBase_incl Ω Ebar K₀ ι e v)
        = algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
            (algClosedBase_incl Ω Ebar K₀ ι e u) := by
  classical
  set incl := algClosedBase_incl Ω Ebar K₀ ι e with hincl
  set jK := algClosedBase_jK Ω K₀ ι e with hjK
  set aM := algebraMap (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀)) with haM

  have haM_inj : Function.Injective aM :=
    IsFractionRing.injective (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀))
  have hincl_inj : Function.Injective incl := algClosedBase_incl_injective Ω Ebar K₀ ι e
  have hjK_inj : Function.Injective jK := algClosedBase_jK_injective Ω K₀ ι e
  have hKB_inj : Function.Injective (algebraMap K₀ (Ebar ⊗[Ω] K₀)) :=
    (algebraMap K₀ (Ebar ⊗[Ω] K₀)).injective

  have htmul (k : K₀) : (1 : Ebar) ⊗ₜ[Ω] k = algebraMap K₀ (Ebar ⊗[Ω] K₀) k := (hAlg k).symm

  have htmul_ne (k : K₀) (hk : k ≠ 0) : (1 : Ebar) ⊗ₜ[Ω] k ≠ 0 := by
    rw [htmul]
    exact fun h => hk (hKB_inj (by rw [h, map_zero]))

  have hbridge (k : K₀) : aM ((1 : Ebar) ⊗ₜ[Ω] k)
      = algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) k := by
    rw [htmul, haM,
      ← IsScalarTower.algebraMap_apply K₀ (Ebar ⊗[Ω] K₀) (FractionRing (Ebar ⊗[Ω] K₀)) k]

  obtain ⟨u', v', hv'mem, hdiv⟩ :=
    IsFractionRing.div_surjective (A := Ebar ⊗[Ω] K₀) (K := FractionRing (Ebar ⊗[Ω] K₀)) β
  have hv'ne : v' ≠ 0 := nonZeroDivisors.ne_zero hv'mem
  have haMv'ne : aM v' ≠ 0 := (map_ne_zero_iff aM haM_inj).mpr hv'ne
  have hβdiv : β * aM v' = aM u' := by
    rw [← hdiv]
    exact div_mul_cancel₀ (aM u') haMv'ne

  obtain ⟨cv, v₀, hcv, hv₀⟩ := algClosedBase_clear_gen Ω Ebar K₀ ι e v'

  set w := ((1 : Ebar) ⊗ₜ[Ω] jK cv) * u' with hw

  obtain ⟨cw, u₀, hcw, hu₀⟩ := algClosedBase_clear_gen Ω Ebar K₀ ι e w

  set v : Ebar ⊗[Ω] MvPolynomial ι Ω := ((1 : Ebar) ⊗ₜ[Ω] cw) * v₀ with hv

  have hinclv : incl v = ((1 : Ebar) ⊗ₜ[Ω] jK cw) * incl v₀ := by
    rw [hv, map_mul, algClosedBase_incl_tmul]

  have hinclvne : incl v ≠ 0 := by
    rw [hinclv, hv₀]
    exact mul_ne_zero (htmul_ne _ ((map_ne_zero_iff _ hjK_inj).2 hcw))
      (mul_ne_zero (htmul_ne _ ((map_ne_zero_iff _ hjK_inj).2 hcv)) hv'ne)

  have hVne : aM (incl v) ≠ 0 := (map_ne_zero_iff aM haM_inj).mpr hinclvne

  have hMid : β * aM (incl v) = aM (incl u₀) := by
    have hawval : aM w = aM ((1:Ebar) ⊗ₜ[Ω] jK cv) * aM u' := by
      rw [hw, map_mul]
    have h1 : β * aM (incl v₀) = aM w := by
      rw [hv₀, map_mul, hawval]
      linear_combination aM ((1:Ebar) ⊗ₜ[Ω] jK cv) * hβdiv
    have hu₀val : aM (incl u₀) = aM ((1:Ebar) ⊗ₜ[Ω] jK cw) * aM w := by
      rw [hu₀, map_mul]
    rw [hinclv, map_mul, hu₀val]
    linear_combination aM ((1:Ebar) ⊗ₜ[Ω] jK cw) * h1

  have hvne : v ≠ 0 := (map_ne_zero_iff _ hincl_inj).1 hinclvne

  set p := minpoly K₀ β with hp
  have hpmon : p.Monic := minpoly.monic hβ
  set d := p.natDegree with hd
  have hpcoeffd : p.coeff d = 1 := hpmon.coeff_natDegree

  have hcd : ∀ j : ℕ, ∃ (aj cj : MvPolynomial ι Ω), cj ≠ 0 ∧ jK cj * p.coeff j = jK aj :=
    fun j => algClosedBase_clear_one Ω K₀ ι e (p.coeff j)
  choose aj cj hcjne hcjeq using hcd

  set cc : MvPolynomial ι Ω := ∏ i ∈ Finset.range (d + 1), cj i with hcc
  have hccne : cc ≠ 0 := by
    rw [hcc]; exact Finset.prod_ne_zero_iff.mpr (fun i _ => hcjne i)

  set a : ℕ → MvPolynomial ι Ω :=
    fun j => (∏ i ∈ (Finset.range (d + 1)).erase j, cj i) * aj j with ha

  have hkey : ∀ j ∈ Finset.range (d + 1), jK cc * p.coeff j = jK (a j) := by
    intro j hj
    have hsplit : cc = (∏ i ∈ (Finset.range (d + 1)).erase j, cj i) * cj j := by
      rw [hcc, Finset.prod_erase_mul _ _ hj]
    rw [hsplit, ha, map_mul, map_mul]
    rw [mul_assoc, hcjeq j]

  have had : a d ≠ 0 := by
    have hdmem : d ∈ Finset.range (d + 1) := Finset.self_mem_range_succ d
    have : jK cc = jK (a d) := by
      have := hkey d hdmem
      rwa [hpcoeffd, mul_one] at this
    have had_eq : a d = cc := (hjK_inj this).symm
    rw [had_eq]; exact hccne
  refine ⟨u₀, v, d, a, hvne, had, ?_, hVne, hMid⟩

  apply hincl_inj
  rw [map_zero]
  apply haM_inj
  rw [map_zero, map_sum, map_sum]

  have haeval : ∑ j ∈ Finset.range (d + 1),
      algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) * β ^ j = 0 := by
    have h0 : (Polynomial.aeval β) p = 0 := minpoly.aeval K₀ β
    rw [Polynomial.aeval_eq_sum_range] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def]

  have key : ∀ j ∈ Finset.range (d + 1),
      aM (incl ((1 ⊗ₜ[Ω] a j) * u₀ ^ j * v ^ (d - j)))
        = aM ((1 : Ebar) ⊗ₜ[Ω] jK cc)
          * (algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) * β ^ j)
          * aM (incl v) ^ d := by
    intro j hj
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

    have hexp : incl ((1 ⊗ₜ[Ω] a j) * u₀ ^ j * v ^ (d - j))
        = ((1 : Ebar) ⊗ₜ[Ω] jK (a j)) * incl u₀ ^ j * incl v ^ (d - j) := by
      rw [hincl, hjK]
      rw [map_mul, map_mul, map_pow, map_pow, algClosedBase_incl_tmul]
    rw [hexp, map_mul, map_mul, map_pow, map_pow]

    rw [← hMid]
    rw [mul_pow]

    have hcoeff : aM ((1 : Ebar) ⊗ₜ[Ω] jK (a j))
        = aM ((1 : Ebar) ⊗ₜ[Ω] jK cc)
          * algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) := by
      have hsplit2 : (1 : Ebar) ⊗ₜ[Ω] jK (a j)
          = ((1 : Ebar) ⊗ₜ[Ω] jK cc) * ((1 : Ebar) ⊗ₜ[Ω] p.coeff j) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← (hkey j hj)]
      rw [hsplit2, map_mul, hbridge, hbridge]
    rw [hcoeff]
    have hpow : aM (incl v) ^ j * aM (incl v) ^ (d - j) = aM (incl v) ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hjle]
    rw [← hpow]
    ring
  rw [Finset.sum_congr rfl key]

  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [haeval, mul_zero, zero_mul]

theorem algClosedBase_alg_closed_in_fracTensor
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k)
    (β : FractionRing (Ebar ⊗[Ω] K₀)) (hβ : IsIntegral K₀ β) :
    β ∈ Set.range (algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀))) := by
  classical
  obtain ⟨u, v, d, a, hv, had, hrel, hvM, hquot⟩ :=
    algClosedBase_clear_to_relation Ω Ebar K₀ ι e hAlg β hβ
  obtain ⟨r, hr⟩ := algClosedBase_specialization_slice Ω Ebar K₀ ι e u v hv d a had hrel
  refine ⟨r, ?_⟩
  set M := FractionRing (Ebar ⊗[Ω] K₀) with hM
  set B := Ebar ⊗[Ω] K₀ with hB
  have hKr : algebraMap K₀ M r = algebraMap B M (algebraMap K₀ B r) :=
    IsScalarTower.algebraMap_apply K₀ B M r
  have hImg : algebraMap B M (algClosedBase_incl Ω Ebar K₀ ι e u)
      = algebraMap B M (algebraMap K₀ B r)
        * algebraMap B M (algClosedBase_incl Ω Ebar K₀ ι e v) := by
    rw [hr, map_mul]
    congr 2
    rw [hAlg r]
  rw [← hquot] at hImg
  rw [hKr]
  exact mul_right_cancel₀ hvM hImg.symm

theorem algClosedBase_minpoly_natDegree_eq_one
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k)
    (α : FractionRing (Ebar ⊗[Ω] K₀)) (hα : IsSeparable K₀ α) :
    (minpoly K₀ α).natDegree = 1 := by
  have hint : IsIntegral K₀ α := hα.isIntegral
  obtain ⟨r, hr⟩ := algClosedBase_alg_closed_in_fracTensor Ω Ebar K₀ ι e hAlg α hint
  have hαr : α = algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) r := hr.symm
  rw [hαr, minpoly.eq_X_sub_C (FractionRing (Ebar ⊗[Ω] K₀)) r]
  simp

theorem sepClosed_K0_in_M
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    [IsDomain (Ebar ⊗[Ω] K₀)]
    [Algebra K₀ (Ebar ⊗[Ω] K₀)]
    (hAlg : ∀ k : K₀, algebraMap K₀ (Ebar ⊗[Ω] K₀) k = (1 : Ebar) ⊗ₜ[Ω] k) :
    separableClosure K₀ (FractionRing (Ebar ⊗[Ω] K₀)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_separableClosure_iff] at hx
  rw [IntermediateField.mem_bot]
  have hdeg : (minpoly K₀ x).natDegree = 1 :=
    algClosedBase_minpoly_natDegree_eq_one Ω Ebar K₀ ι e hAlg x hx
  have hint : IsIntegral K₀ x := hx.isIntegral
  have hdeg1 : (minpoly K₀ x).degree = 1 := by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hdeg]; rfl
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K₀ x hdeg1
  exact ⟨y, hy⟩

theorem algClosedBase_core
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (Kt : Type*) [Field Kt] [Algebra Ω Kt] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] Kt)
    [IsDomain (Ebar ⊗[Ω] Kt)]
    (F' : Type*) [Field F'] [Algebra Ω F'] [Algebra Kt F'] [IsScalarTower Ω Kt F']
    [Algebra.IsSeparable Kt F'] [FiniteDimensional Kt F'] :
    IsDomain (Ebar ⊗[Ω] F') := by
  let algKtB : Algebra Kt (Ebar ⊗[Ω] Kt) := Algebra.TensorProduct.rightAlgebra
  set B := Ebar ⊗[Ω] Kt with hB
  have hsc : separableClosure Kt (FractionRing B) = ⊥ :=
    sepClosed_K0_in_M Ω Ebar Kt ι e (fun _ => rfl)
  have hMfield : IsField ((FractionRing B) ⊗[Kt] F') :=
    tensorSep_finite_isField' Kt (FractionRing B) hsc F'
  let : Field ((FractionRing B) ⊗[Kt] F') := hMfield.toField
  have hMdom : IsDomain ((FractionRing B) ⊗[Kt] F') := Field.isDomain
  have hBF'dom : IsDomain (B ⊗[Kt] F') := by
    let ψ : B →ₐ[Kt] (FractionRing B) := IsScalarTower.toAlgHom Kt B (FractionRing B)
    have hψinj : Function.Injective ψ := IsFractionRing.injective B (FractionRing B)
    let Φ : (B ⊗[Kt] F') →ₐ[Kt] ((FractionRing B) ⊗[Kt] F') :=
      Algebra.TensorProduct.map ψ (AlgHom.id Kt F')
    have hΦinj : Function.Injective Φ :=
      TensorProduct.map_injective_of_flat_flat ψ.toLinearMap (AlgHom.id Kt F').toLinearMap
        hψinj Function.injective_id
    exact Function.Injective.isDomain Φ.toRingHom hΦinj
  have eglue : (Ebar ⊗[Ω] Kt) ⊗[Kt] F' ≃+* Ebar ⊗[Ω] F' := by
    have hmap : ∀ x : Kt, (algebraMap Kt (Ebar ⊗[Ω] Kt)) x = 1 ⊗ₜ[Ω] x := fun x => rfl
    have einner : (Ebar ⊗[Ω] Kt) ≃ₐ[Kt] (Kt ⊗[Ω] Ebar) :=
      AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm Ω Ebar Kt).toRingEquiv)
        (by intro x; rw [hmap]; simp)
    have e0 := Algebra.TensorProduct.comm Kt (Ebar ⊗[Ω] Kt) F'
    have e1 := Algebra.TensorProduct.congr (AlgEquiv.refl (R := Kt) (A₁ := F')) einner
    have e2 := Algebra.TensorProduct.cancelBaseChange Ω Kt Kt F' Ebar
    have e3 := Algebra.TensorProduct.comm Ω F' Ebar
    exact (((e0.trans e1).trans e2).toRingEquiv).trans e3.toRingEquiv
  exact eglue.symm.toMulEquiv.isDomain (B ⊗[Kt] F')

theorem algClosedBase_tensor_isDomain
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (F' : Type*) [Field F'] [Algebra Ω F']
    (hfg : (⊤ : IntermediateField Ω F').FG) :
    IsDomain (Ebar ⊗[Ω] F') := by

  have : PerfectField Ω := inferInstance
  have hEFT : Algebra.EssFiniteType Ω F' := IntermediateField.fg_top_iff.mp hfg
  obtain ⟨s, htb, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField Ω F'

  set K₀ := IntermediateField.adjoin Ω (↑s : Set F') with hK₀
  have h1 := htb.isAlgebraic
  have hsepI : Algebra.IsSeparable ↥K₀ F' := hsep
  have halg : Algebra.IsAlgebraic ↥K₀ F' := by
    constructor; intro x
    rw [hK₀, IntermediateField.isAlgebraic_adjoin_iff]
    have hx := h1.isAlgebraic x
    have heq : Set.range (Subtype.val : (↑s:Set F')→F') = (↑s : Set F') := Subtype.range_coe
    exact heq ▸ hx
  have hEFTk : Algebra.EssFiniteType ↥K₀ F' := Algebra.EssFiniteType.of_comp Ω ↥K₀ F'
  have hfinK0 : Module.Finite ↥K₀ F' := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hai : AlgebraicIndependent Ω (Subtype.val : (↑s:Set F')→F') := htb.left
  have hadj : IntermediateField.adjoin Ω (Set.range (Subtype.val : (↑s:Set F')→F')) = K₀ := by
    rw [hK₀, Subtype.range_coe]
  have efield : FractionRing (MvPolynomial (↑s:Set F') Ω) ≃ₐ[Ω] ↥K₀ :=
    hai.aevalEquivField.trans (IntermediateField.equivOfEq hadj)

  set Kt := FractionRing (MvPolynomial (↑s:Set F') Ω) with hKt
  let algKtF' : Algebra Kt F' := RingHom.toAlgebra ((algebraMap ↥K₀ F').comp efield.toRingHom)
  have hKtmap : ∀ c : Kt, (algebraMap Kt F') c = (algebraMap ↥K₀ F') (efield c) := fun c => rfl
  have hstΩ : IsScalarTower Ω Kt F' := by
    refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
    rw [hKtmap (algebraMap Ω Kt x), AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply Ω ↥K₀ F']
  have hsepKt : Algebra.IsSeparable Kt F' :=
    Algebra.IsSeparable.of_equiv_equiv efield.symm.toRingEquiv (RingEquiv.refl F')
      (by ext c; change (algebraMap Kt F') (efield.symm c) = (algebraMap ↥K₀ F') c
          rw [hKtmap, AlgEquiv.apply_symm_apply])
  have hfinKt : FiniteDimensional Kt F' := by
    show Module.Finite Kt F'
    rw [Module.finite_def, Submodule.fg_def]
    obtain ⟨b, hb⟩ : (⊤ : Submodule ↥K₀ F').FG := (Module.finite_def.mp hfinK0)
    refine ⟨(b : Set F'), b.finite_toSet, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hxK0 : x ∈ Submodule.span ↥K₀ (b : Set F') := by rw [hb]; trivial
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span Kt (b : Set F'))
      ?_ ?_ ?_ ?_ hxK0
    · intro y hy; exact Submodule.subset_span hy
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz; exact Submodule.add_mem _ hy hz
    · intro a y _ hy
      have hrw : a • y = (efield.symm a) • y := by
        rw [Algebra.smul_def, Algebra.smul_def, hKtmap, AlgEquiv.apply_symm_apply]
      rw [hrw]; exact Submodule.smul_mem _ _ hy

  have hBdom : IsDomain (Ebar ⊗[Ω] Kt) :=
    finite_separableClosure_kernel_aux_domain Ω (↑s:Set F') Ebar

  exact algClosedBase_core Ω Ebar Kt (↑s : Set F') (AlgEquiv.refl) F'

theorem tensorAlgClosed_algClosedBase_isDomain
    (P : Type*) [Field P]
    (Ω : Type*) [Field Ω] [Algebra P Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar] [Algebra P Ebar] [IsScalarTower P Ω Ebar]
    [IsAlgClosed Ebar]
    (L' : Type*) [Field L'] [Algebra P L']
    (hfg : (⊤ : IntermediateField P L').FG)
    (hF : IsField (Ω ⊗[P] L')) :
    IsDomain (Ebar ⊗[P] L') := by

  let : Field (Ω ⊗[P] L') := hF.toField

  have e : (Ebar ⊗[Ω] (Ω ⊗[P] L')) ≃ₐ[Ebar] (Ebar ⊗[P] L') :=
    Algebra.TensorProduct.cancelBaseChange P Ω Ebar Ebar L'
  suffices h : IsDomain (Ebar ⊗[Ω] (Ω ⊗[P] L')) by
    exact e.symm.toMulEquiv.isDomain (Ebar ⊗[Ω] (Ω ⊗[P] L'))
  have hfgF : (⊤ : IntermediateField Ω (Ω ⊗[P] L')).FG := algClosure_tensor_fg P Ω L' hfg hF
  exact algClosedBase_tensor_isDomain Ω Ebar (Ω ⊗[P] L') hfgF

theorem tensorAlgClosed_perfectBase_isDomain
    (P : Type*) [Field P] [PerfectField P]
    (Ebar : Type*) [Field Ebar] [Algebra P Ebar] [IsAlgClosed Ebar]
    (L' : Type*) [Field L'] [Algebra P L']
    (hfg : (⊤ : IntermediateField P L').FG)
    (hsc : separableClosure P L' = ⊥) :
    IsDomain (Ebar ⊗[P] L') := by

  set Ω : Type _ := ↥(algebraicClosure P Ebar) with hΩ
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := P) (K := Ω)
  have : Algebra.IsSeparable P Ω := inferInstance
  have : Algebra.IsAlgebraic P Ω := inferInstance
  have hF : IsField (Ω ⊗[P] L') :=
    perfectBase_algClosure_tensor_isField P Ω L' hsc
  exact tensorAlgClosed_algClosedBase_isDomain P Ω Ebar L' hfg hF
end
end PortModule3

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparablyClosedBase.lean
section PortModule4
section

open scoped TensorProduct

universe uLs uEbar uL

theorem irreducibleSpace_of_surjective_nilKer {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hsurj : Function.Surjective f) (hker : RingHom.ker f ≤ nilradical A)
    (hB : IrreducibleSpace (PrimeSpectrum B)) : IrreducibleSpace (PrimeSpectrum A) := by
  have hbij := PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hker
  let e : (A ⧸ RingHom.ker f) ≃+* B := RingHom.quotientKerEquivOfSurjective hsurj
  have hb2 : Function.Surjective
      (PrimeSpectrum.comap (e.toRingHom : (A ⧸ RingHom.ker f) →+* B)) := by
    intro x
    refine ⟨PrimeSpectrum.comap e.symm.toRingHom x, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply]; simp
  have hcomp : Function.Surjective
      (PrimeSpectrum.comap (Ideal.Quotient.mk (RingHom.ker f)) ∘ PrimeSpectrum.comap e.toRingHom) :=
    hbij.right.comp hb2
  have heq : (PrimeSpectrum.comap (Ideal.Quotient.mk (RingHom.ker f)) ∘ PrimeSpectrum.comap
      e.toRingHom)
      = PrimeSpectrum.comap f := by rw [← PrimeSpectrum.comap_comp]; congr 1
  rw [heq] at hcomp
  exact Function.Surjective.irreducibleSpace (PrimeSpectrum.continuous_comap _) hcomp

private theorem toLinearMap_map_id_eq_lTensor {R S A B D : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [CommRing D] [Algebra R S] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] [Algebra R B] [Algebra R D] (g : B →ₐ[R] D) :
    (Algebra.TensorProduct.map (AlgHom.id S A) g).toLinearMap = LinearMap.lTensor A g.toLinearMap :=
  rfl

set_option maxHeartbeats 1500000 in

set_option synthInstance.maxHeartbeats 200000 in

theorem perfectBase_fg_assemble
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (L' : Type (max uEbar uL)) [Field L'] [Algebra (↥(perfectClosure Ls Ebar)) L']
    (g : ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L) →ₐ[↥(perfectClosure Ls Ebar)] L')
    (hsurj : Function.Surjective g)
    (hker : RingHom.ker g.toRingHom ≤ nilradical ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L))
    (hdom : IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L')) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by

  set P := ↥(perfectClosure Ls Ebar) with hP
  have estar := Algebra.TensorProduct.cancelBaseChange Ls P Ebar Ebar L
  let gM := Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) g
  let gL : (P ⊗[Ls] L) →ₗ[P] L' := g.toLinearMap
  let kL : (LinearMap.ker gL) →ₗ[P] (P ⊗[Ls] L) := (LinearMap.ker gL).subtype
  let g2 := gM.comp estar.symm.toAlgHom
  have : IsDomain (Ebar ⊗[P] L') := hdom
  have hBirr : IrreducibleSpace (PrimeSpectrum (Ebar ⊗[P] L')) := PrimeSpectrum.irreducibleSpace
  have hgMsurj : Function.Surjective gM := by
    change Function.Surjective (LinearMap.lTensor Ebar gL)
    exact LinearMap.lTensor_surjective Ebar hsurj
  have hg2surj : Function.Surjective g2 := hgMsurj.comp estar.symm.surjective

  have : Module.Flat P Ebar := inferInstance
  have hExact : Function.Exact kL gL := LinearMap.exact_subtype_ker_map gL
  have hExactE : Function.Exact (LinearMap.lTensor Ebar kL) (LinearMap.lTensor Ebar gL) :=
    @Module.Flat.lTensor_exact P Ebar
      (inferInstance : CommRing P) (inferInstance : AddCommGroup Ebar)
      (inferInstance : Module P Ebar) (inferInstance : Module.Flat P Ebar)
      (LinearMap.ker gL) (P ⊗[Ls] L) L'
      (inferInstance : AddCommGroup (LinearMap.ker gL))
      (inferInstance : AddCommGroup (P ⊗[Ls] L)) (inferInstance : AddCommGroup L')
      (inferInstance : Module P (LinearMap.ker gL))
      (inferInstance : Module P (P ⊗[Ls] L)) (inferInstance : Module P L')
      kL gL hExact

  have hgen : ∀ v,
      IsNilpotent (estar (LinearMap.lTensor Ebar kL v)) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul e x =>
        simp only [LinearMap.lTensor_tmul, kL, Submodule.subtype_apply]
        have hxnil : IsNilpotent ((x : P ⊗[Ls] L)) := by
          apply hker
          have hx2 : g.toLinearMap (x : P ⊗[Ls] L) = 0 := x.property
          change g (x : P ⊗[Ls] L) = 0
          exact hx2
        obtain ⟨n, hn⟩ := hxnil
        refine IsNilpotent.map ?_ estar.toRingHom
        refine ⟨n, ?_⟩
        have hpow := Algebra.TensorProduct.tmul_pow
          (R := P) (A := Ebar) (B := P ⊗[Ls] L) e (x : P ⊗[Ls] L) n
        exact hpow.trans (by rw [hn, TensorProduct.tmul_zero])
    | add a b ha hb =>
        simp only [map_add]
        exact Commute.isNilpotent_add (Commute.all _ _) ha hb

  have hker2 : RingHom.ker g2.toRingHom ≤ nilradical (Ebar ⊗[Ls] L) := by
    intro u hu
    rw [RingHom.mem_ker] at hu
    have hu0 : gM (estar.symm u) = 0 := hu
    have hwk : LinearMap.lTensor Ebar gL (estar.symm u) = 0 := by
      change gM (estar.symm u) = 0
      exact hu0
    obtain ⟨v, hv⟩ := (hExactE (estar.symm u)).mp hwk
    rw [mem_nilradical]
    have hue : u = estar (estar.symm u) := by rw [AlgEquiv.apply_symm_apply]
    rw [hue, ← hv]
    exact hgen v
  exact irreducibleSpace_of_surjective_nilKer g2.toRingHom hg2surj hker2 hBirr

theorem reducedQuotient_isField_of_qpow
    (L : Type*) [Field L] (T : Type*) [CommRing T] [Algebra L T]
    (q : ℕ) (hq : 1 ≤ q)
    (hkey : ∀ t : T, ∃ n : ℕ, t ^ (q ^ n) ∈ (algebraMap L T).range)
    [hprime : (nilradical T).IsPrime] :
    IsField (T ⧸ nilradical T) := by
  set N := nilradical T with hN
  have : N.IsPrime := hprime
  have : IsDomain (T ⧸ N) := Ideal.Quotient.isDomain N
  have hinj : Function.Injective (algebraMap L (T ⧸ N)) :=
    (algebraMap L (T ⧸ N)).injective
  have : Algebra.IsIntegral L (T ⧸ N) := by
    constructor
    intro x
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, a, ha⟩ := hkey t
    refine ⟨Polynomial.X ^ (q ^ n) - Polynomial.C a, ?_, ?_⟩
    · apply Polynomial.monic_X_pow_sub_C
      exact (Nat.one_le_iff_ne_zero).mp (Nat.one_le_pow _ _ hq)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have : (Ideal.Quotient.mk N) t ^ (q ^ n) = algebraMap L (T ⧸ N) a := by
        rw [← map_pow]
        show (Ideal.Quotient.mk N) (t ^ (q^n)) = (Ideal.Quotient.mk N) (algebraMap L T a)
        rw [ha]
      rw [this]; ring
  exact (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField L)

theorem tensor_qpow_mem_rightRange
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P] [IsPurelyInseparable Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (q : ℕ) [ExpChar Ls q] :
    letI : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
    ∀ z : P ⊗[Ls] L, ∃ n : ℕ, z ^ (q ^ n) ∈ (algebraMap L (P ⊗[Ls] L)).range := by
  let : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
  set R := P ⊗[Ls] L with hR
  have hqne : q ≠ 0 := (expChar_pos Ls q).ne'
  have e1 : ∀ (l : L), (algebraMap L R) l = 1 ⊗ₜ[Ls] l := fun l => rfl
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b x =>
      obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem Ls q b
      refine ⟨n, c • x ^ (q ^ n), ?_⟩
      rw [Algebra.TensorProduct.tmul_pow, ← hc, e1,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add z w hz hw =>
      obtain ⟨nz, hnz⟩ := hz
      obtain ⟨nw, hnw⟩ := hw
      refine ⟨max nz nw, ?_⟩
      have : ExpChar R q := expChar_of_injective_ringHom (algebraMap Ls R).injective q
      have hmono : ∀ (u : R) (k m : ℕ), u ^ (q ^ k) ∈ (algebraMap L R).range → k ≤ m →
          u ^ (q ^ m) ∈ (algebraMap L R).range := fun u k m hk hkm => by
        rw [show u ^ (q ^ m) = (u ^ (q ^ k)) ^ (q ^ (m - k)) by
          rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hkm]]
        exact Subring.pow_mem _ hk _
      have hadd : (z + w) ^ (q ^ (max nz nw))
          = z ^ (q ^ (max nz nw)) + w ^ (q ^ (max nz nw)) := by
        have := (iterateFrobenius R q (max nz nw)).map_add z w
        simpa [iterateFrobenius_def] using this
      rw [hadd]
      refine Subring.add_mem _ ?_ ?_
      · exact hmono z nz _ hnz (le_max_left _ _)
      · exact hmono w nw _ hnw (le_max_right _ _)

theorem nilradicalIsPrime_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hB : (nilradical B).IsPrime) : (nilradical A).IsPrime := by
  have h1 : nilradical A = Ideal.comap (e : A →+* B) (nilradical B) := by
    rw [nilradical, nilradical, Ideal.comap_radical]
    congr 1
    rw [show (0 : Ideal A) = ⊥ from rfl, show (0 : Ideal B) = ⊥ from rfl]
    exact (Ideal.comap_bot_of_injective (e : A →+* B) e.injective).symm
  rw [h1]
  exact Ideal.IsPrime.comap _

theorem fg_top_of_span_adjoin
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (L' : Type*) [Field L'] [Algebra P L']
    (φ : L →+* L')
    (s : Finset L) (hs : IntermediateField.adjoin Ls (s : Set L) = ⊤)
    (hLs : ∀ c : Ls, φ (algebraMap Ls L c) ∈ Set.range (algebraMap P L'))
    (hspan : Submodule.span P (Set.range φ) = ⊤) :
    (⊤ : IntermediateField P L').FG := by
  classical
  refine ⟨s.image φ, ?_⟩
  set K := IntermediateField.adjoin P ((s.image φ : Finset L') : Set L') with hK
  have hsK : (φ '' (s : Set L)) ⊆ (K : Set L') := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply IntermediateField.subset_adjoin
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨x, hx, rfl⟩
  have hφL : ∀ l : L, φ l ∈ K := by
    have hcomap :
        (IntermediateField.adjoin Ls (s : Set L)).toSubfield ≤ Subfield.comap φ K.toSubfield := by
      apply IntermediateField.adjoin_le_subfield
      · intro y hy
        obtain ⟨c, rfl⟩ := hy
        simp only [SetLike.mem_coe, Subfield.mem_comap]
        obtain ⟨p, hp⟩ := hLs c
        rw [← hp]
        exact K.algebraMap_mem p
      · intro y hy
        simp only [SetLike.mem_coe, Subfield.mem_comap]
        exact hsK ⟨y, hy, rfl⟩
    rw [hs] at hcomap
    intro l
    have : l ∈ Subfield.comap φ K.toSubfield := hcomap (by trivial)
    rwa [Subfield.mem_comap] at this
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ Submodule.span P (Set.range φ) := by rw [hspan]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨l, rfl⟩; exact hφL l
  · exact zero_mem _
  · intro a b _ _ ha hb; exact add_mem ha hb
  · intro p a _ ha; exact Submodule.smul_mem K.toSubmodule p ha

theorem span_range_includeRight_map_eq_top
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (L' : Type*) [CommRing L'] [Algebra P L']
    (g : (P ⊗[Ls] L) →ₐ[P] L') (hg : Function.Surjective g) :
    Submodule.span P (Set.range (fun l : L => g (1 ⊗ₜ[Ls] l))) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨t, rfl⟩ := hg y
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p l =>
      have hpt : (p ⊗ₜ[Ls] l : P ⊗[Ls] L) = p • (1 ⊗ₜ[Ls] l) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hpt, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem separableClosure_eq_bot_of_le
    (Ls : Type*) [Field Ls] (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) (M : IntermediateField Ls L) :
    separableClosure Ls ↥M = ⊥ := by
  refine eq_bot_iff.mpr (fun x hx => ?_)
  rw [mem_separableClosure_iff] at hx
  have hsep : IsSeparable Ls (M.val x) := hx.map M.val M.val.injective
  have hmem : M.val x ∈ separableClosure Ls L := by
    rw [mem_separableClosure_iff]; exact hsep
  rw [hsc, IntermediateField.mem_bot] at hmem
  obtain ⟨y, hy⟩ := hmem
  rw [IntermediateField.mem_bot]
  refine ⟨y, M.val.injective ?_⟩
  have : M.val (algebraMap Ls ↥M y) = M.val x := by
    rw [M.val.commutes y]; exact hy
  exact this

open IntermediateField in

theorem qpow_mem_of_integral_sepBot
    (Ls : Type*) [Field Ls] (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) (q : ℕ) [ExpChar Ls q]
    (l : L) (halg : IsIntegral Ls l) :
    ∃ b, l ^ (q ^ b) ∈ (algebraMap Ls L).range := by
  have : Algebra.IsAlgebraic Ls ↥Ls⟮l⟯ := IntermediateField.isAlgebraic_adjoin_simple halg
  have hscM : separableClosure Ls ↥Ls⟮l⟯ = ⊥ := separableClosure_eq_bot_of_le Ls L hsc Ls⟮l⟯
  have : IsPurelyInseparable Ls ↥Ls⟮l⟯ := (separableClosure.eq_bot_iff).mp hscM
  obtain ⟨b, c, hc⟩ := IsPurelyInseparable.pow_mem Ls q (IntermediateField.AdjoinSimple.gen Ls l)
  refine ⟨b, c, ?_⟩
  have hmap :
      (algebraMap (↥Ls⟮l⟯) L) ((IntermediateField.AdjoinSimple.gen Ls l) ^ (q ^ b))
        = l ^ (q ^ b) := by
    rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
  rw [← hmap, ← hc, ← IsScalarTower.algebraMap_apply Ls (↥Ls⟮l⟯) L c]

theorem qpow_mem_imp_mem_of_perfect
    (P : Type*) [Field P] [PerfectField P] (E : Type*) [Field E] [Algebra P E]
    (q : ℕ) [ExpChar P q] (x : E)
    (M : ℕ) (hp : x ^ (q ^ M) ∈ (algebraMap P E).range) :
    x ∈ (algebraMap P E).range := by
  have : ExpChar E q := expChar_of_injective_ringHom (algebraMap P E).injective q
  have : PerfectRing P q := PerfectField.toPerfectRing q
  obtain ⟨p, hp⟩ := hp
  obtain ⟨y, hy⟩ := (iterateFrobeniusEquiv P q M).surjective p
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at hy
  refine ⟨y, ?_⟩
  have h2 : x ^ (q ^ M) = (algebraMap P E y) ^ (q ^ M) := by
    rw [← hp, ← hy, map_pow]
  have hinj : Function.Injective (iterateFrobenius E q M) :=
    (iterateFrobenius E q M).injective
  apply hinj
  rw [iterateFrobenius_def, iterateFrobenius_def, ← h2]

theorem perfectBase_reducedQuotient_sepClosed
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P]
    [IsPurelyInseparable Ls P] [PerfectField P]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥)
    (L' : Type*) [Field L'] [Algebra P L']
    (g : (P ⊗[Ls] L) →ₐ[P] L')
    (hsurj : Function.Surjective g) :
    separableClosure P L' = ⊥ := by
  obtain ⟨q, hq⟩ := ExpChar.exists Ls
  have : ExpChar Ls q := hq
  have : ExpChar P q := expChar_of_injective_ringHom (algebraMap Ls P).injective q
  let instLalg : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
  let instLsL' : Algebra Ls L' := ((algebraMap P L').comp (algebraMap Ls P)).toAlgebra
  have : IsScalarTower Ls P L' := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  set ψ : L →ₐ[Ls] L' := (g.restrictScalars Ls).comp Algebra.TensorProduct.includeRight with hψ
  let instLL' : Algebra L L' := ψ.toRingHom.toAlgebra
  have hstLL' : IsScalarTower Ls L L' :=
    IsScalarTower.of_algebraMap_eq fun c => (AlgHom.commutes ψ c).symm
  have hPint : Algebra.IsIntegral Ls P := inferInstance
  have hLalgmap : (algebraMap L L') = (ψ : L →+* L') := rfl
  have hpiLL' : ∀ x : L', ∃ a : ℕ, x ^ (q ^ a) ∈ (algebraMap L L').range := by
    intro x
    obtain ⟨t, rfl⟩ := hsurj x
    obtain ⟨a, ht⟩ := tensor_qpow_mem_rightRange Ls P L q t
    refine ⟨a, ?_⟩
    obtain ⟨l, hl⟩ := ht
    refine ⟨l, ?_⟩
    rw [hLalgmap]
    show ψ l = g t ^ (q ^ a)
    rw [hψ]
    show (g.restrictScalars Ls) (Algebra.TensorProduct.includeRight l) = g t ^ (q ^ a)
    rw [← map_pow]
    show g (Algebra.TensorProduct.includeRight l) = g (t ^ (q ^ a))
    have hcast : (Algebra.TensorProduct.includeRight l : P ⊗[Ls] L) = t ^ (q ^ a) := hl
    rw [hcast]
  rw [eq_bot_iff]
  intro x hx
  rw [mem_separableClosure_iff] at hx
  have hxint : IsIntegral P x := hx.isIntegral
  obtain ⟨a, l, hl⟩ := hpiLL' x
  have hxqa : x ^ (q ^ a) = algebraMap L L' l := hl.symm
  have hint1 : IsIntegral P (x ^ (q ^ a)) := hxint.pow _
  have hint2 : IsIntegral Ls (x ^ (q ^ a)) := isIntegral_trans _ hint1
  rw [hxqa] at hint2
  have hlLs : IsIntegral Ls l :=
    IsIntegral.tower_bot (A := L) (B := L') (by rw [hLalgmap]; exact ψ.injective) hint2
  obtain ⟨b, c, hc⟩ := qpow_mem_of_integral_sepBot Ls L hsc q l hlLs
  have hxP : x ^ (q ^ (a + b)) ∈ (algebraMap P L').range := by
    refine ⟨algebraMap Ls P c, ?_⟩
    have e : x ^ (q ^ (a + b)) = (x ^ (q ^ a)) ^ (q ^ b) := by
      rw [← pow_mul, ← pow_add]
    rw [e, hxqa, ← map_pow, ← hc, hLalgmap]
    show algebraMap P L' (algebraMap Ls P c) = ψ (algebraMap Ls L c)
    rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply Ls P L' c]
  rw [IntermediateField.mem_bot]
  exact qpow_mem_imp_mem_of_perfect P L' q x (a + b) hxP

theorem perfectBase_reducedQuotient_field_abstract
    (Ls : Type uLs) [Field Ls] (P : Type uEbar) [Field P] [Algebra Ls P]
    [IsPurelyInseparable Ls P] [PerfectField P]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hfgL : (⊤ : IntermediateField Ls L).FG)
    (hsc : separableClosure Ls L = ⊥)
    (hirrLP : IrreducibleSpace (PrimeSpectrum (L ⊗[Ls] P))) :
    ∃ (L' : Type (max uEbar uL)) (_ : Field L')
        (_ : Algebra P L')
        (g : (P ⊗[Ls] L) →ₐ[P] L'),
        Function.Surjective g ∧
        RingHom.ker g.toRingHom ≤ nilradical (P ⊗[Ls] L) ∧
        (⊤ : IntermediateField P L').FG ∧
        separableClosure P L' = ⊥ := by
  let instLalg : Algebra L (P ⊗[Ls] L) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨q, hq⟩ := ExpChar.exists Ls
  have : ExpChar Ls q := hq
  have hq1 : 1 ≤ q := expChar_pos Ls q
  have hprime : (nilradical (P ⊗[Ls] L)).IsPrime := by
    have hpB : (nilradical (L ⊗[Ls] P)).IsPrime :=
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical).mp hirrLP
    exact nilradicalIsPrime_of_ringEquiv
      (Algebra.TensorProduct.comm Ls P L).toRingEquiv hpB
  have hkey := tensor_qpow_mem_rightRange Ls P L q
  have hisfield : IsField ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) :=
    reducedQuotient_isField_of_qpow L (P ⊗[Ls] L) q hq1 hkey
  let fieldInst : Field ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) := hisfield.toField
  set g : (P ⊗[Ls] L) →ₐ[P] ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) :=
    Ideal.Quotient.mkₐ P (nilradical (P ⊗[Ls] L)) with hg
  have hsurj : Function.Surjective g := Ideal.Quotient.mkₐ_surjective P _
  have hker : RingHom.ker g.toRingHom ≤ nilradical (P ⊗[Ls] L) := by
    have hk : RingHom.ker g.toRingHom = nilradical (P ⊗[Ls] L) := by
      rw [hg, AlgHom.toRingHom_eq_coe]
      ext x
      rw [RingHom.mem_ker]
      show (Ideal.Quotient.mk _) x = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [hk]
  refine ⟨(P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L), fieldInst, inferInstance, g, hsurj, hker, ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hfgL
    refine fg_top_of_span_adjoin Ls P L _ ((g : (P ⊗[Ls] L) →+* _).comp
      (Algebra.TensorProduct.includeRight : L →ₐ[Ls] (P ⊗[Ls] L)).toRingHom) s hs ?_ ?_
    · intro c
      refine ⟨algebraMap Ls P c, ?_⟩
      rw [RingHom.comp_apply]
      show algebraMap P ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) (algebraMap Ls P c)
        = g (Algebra.TensorProduct.includeRight (algebraMap Ls L c))
      have h1 : (Algebra.TensorProduct.includeRight (algebraMap Ls L c) : P ⊗[Ls] L)
          = algebraMap P (P ⊗[Ls] L) (algebraMap Ls P c) := by
        rw [Algebra.TensorProduct.includeRight_apply,
          ← IsScalarTower.algebraMap_apply Ls P (P ⊗[Ls] L) c,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
      rw [h1, AlgHom.commutes]
    · exact span_range_includeRight_map_eq_top Ls P L _ g hsurj
  · exact perfectBase_reducedQuotient_sepClosed Ls P L hsc _ g hsurj

theorem perfectBase_reducedQuotient_field
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hfgL : (⊤ : IntermediateField Ls L).FG)
    (hsc : separableClosure Ls L = ⊥) :
    ∃ (L' : Type (max uEbar uL)) (_ : Field L')
        (_ : Algebra (↥(perfectClosure Ls Ebar)) L')
        (g : ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L) →ₐ[↥(perfectClosure Ls Ebar)] L'),
        Function.Surjective g ∧
        RingHom.ker g.toRingHom ≤ nilradical ((↥(perfectClosure Ls Ebar)) ⊗[Ls] L) ∧
        (⊤ : IntermediateField (↥(perfectClosure Ls Ebar)) L').FG ∧
        separableClosure (↥(perfectClosure Ls Ebar)) L' = ⊥ := by

  have hirrLP : IrreducibleSpace (PrimeSpectrum (L ⊗[Ls] (↥(perfectClosure Ls Ebar)))) :=
    irreducibleSpace_baseChange_purelyInseparable Ls L (↥(perfectClosure Ls Ebar))
  exact perfectBase_reducedQuotient_field_abstract Ls (↥(perfectClosure Ls Ebar)) L hfgL hsc hirrLP

theorem tensorAlgClosed_perfectBase_irreducible_fg
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hfgL : (⊤ : IntermediateField Ls L).FG)
    (hsc : separableClosure Ls L = ⊥)
    (hA2 : ∀ (L' : Type (max uEbar uL)) [Field L'] [Algebra (↥(perfectClosure Ls Ebar)) L'],
        (⊤ : IntermediateField (↥(perfectClosure Ls Ebar)) L').FG →
        separableClosure (↥(perfectClosure Ls Ebar)) L' = ⊥ →
        IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L')) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  obtain ⟨L', _, _, g, hsurj, hker, hfg', hsc'⟩ :=
    perfectBase_reducedQuotient_field Ls Ebar L hfgL hsc
  have hdom : IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L') := hA2 L' hfg' hsc'
  exact perfectBase_fg_assemble Ls Ebar L L' g hsurj hker hdom

theorem tensorAlgClosed_perfectBase_irreducible_colimit
    (Ls : Type*) [Field Ls] (Ebar : Type*) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type*) [Field L] [Algebra Ls L]
    (hFG : ∀ (M : IntermediateField Ls L), M.FG →
        IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] ↥M))) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by

  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  let φ : (M : IntermediateField Ls L) → (Ebar ⊗[Ls] ↥M →ₐ[Ebar] (Ebar ⊗[Ls] L)) :=
    fun M => Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) M.val
  have hφinj : ∀ (M : IntermediateField Ls L), Function.Injective (φ M) := by
    intro M
    have key : (φ M).toLinearMap = LinearMap.lTensor Ebar (M.val.toLinearMap) :=
      toLinearMap_map_id_eq_lTensor M.val
    rw [show ⇑(φ M) = ⇑(LinearMap.lTensor Ebar (M.val.toLinearMap)) from by rw [← key]; rfl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ M.val.injective
  have hmono : ∀ (M₁ M₂ : IntermediateField Ls L), M₁ ≤ M₂ →
      (φ M₁).range ≤ (φ M₂).range := by
    intro M₁ M₂ h
    have hfac : φ M₁ = (φ M₂).comp
        (Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) (IntermediateField.inclusion h)) := by
      show Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) (M₁.val) = _
      rw [← Algebra.TensorProduct.map_comp]; congr 1
    rw [hfac, AlgHom.range_comp]
    rintro x ⟨y, -, rfl⟩
    exact ⟨_, rfl⟩
  have hcov : ∀ x : Ebar ⊗[Ls] L, ∃ M : IntermediateField Ls L, M.FG ∧ x ∈ (φ M).range := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨⊥, IntermediateField.fg_bot, Subalgebra.zero_mem _⟩
    | tmul e s =>
        refine ⟨IntermediateField.adjoin Ls {s}, ?_, ?_⟩
        · have h := IntermediateField.fg_adjoin_finset (F := Ls) ({s} : Finset L)
          rw [Finset.coe_singleton] at h
          exact h
        · refine ⟨e ⊗ₜ[Ls] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin Ls {s} (Set.mem_singleton s)
          · show Algebra.TensorProduct.map (AlgHom.id Ebar Ebar) _ _ = _
            rw [Algebra.TensorProduct.map_tmul]; rfl
    | add a b ha hb =>
        obtain ⟨M₁, hM₁, haM₁⟩ := ha
        obtain ⟨M₂, hM₂, hbM₂⟩ := hb
        refine ⟨M₁ ⊔ M₂, IntermediateField.fg_sup hM₁ hM₂, ?_⟩
        exact Subalgebra.add_mem _ (hmono M₁ (M₁ ⊔ M₂) le_sup_left haM₁)
          (hmono M₂ (M₁ ⊔ M₂) le_sup_right hbM₂)
  have hreflect : ∀ (M : IntermediateField Ls L) (u : Ebar ⊗[Ls] ↥M),
      IsNilpotent (φ M u) → IsNilpotent u := by
    intro M u h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, hφinj M ?_⟩
    have e1 : (φ M).toRingHom (u ^ n) = ((φ M).toRingHom u) ^ n := map_pow (φ M).toRingHom u n
    show (φ M).toRingHom (u ^ n) = (φ M).toRingHom 0
    rw [map_zero, e1]
    exact hn
  constructor
  · rw [Ideal.ne_top_iff_one, mem_nilradical]
    exact not_isNilpotent_one
  · intro a b hab
    rw [mem_nilradical] at hab
    obtain ⟨Ma, hMa, ha⟩ := hcov a
    obtain ⟨Mb, hMb, hb⟩ := hcov b
    set M := Ma ⊔ Mb with hM
    have hMfg : M.FG := IntermediateField.fg_sup hMa hMb
    have haM : a ∈ (φ M).range := hmono Ma M le_sup_left ha
    have hbM : b ∈ (φ M).range := hmono Mb M le_sup_right hb
    obtain ⟨a', ha'⟩ := haM
    obtain ⟨b', hb'⟩ := hbM
    have ha'' : (φ M) a' = a := ha'
    have hb'' : (φ M) b' = b := hb'
    have hMprime : (nilradical (Ebar ⊗[Ls] ↥M)).IsPrime := by
      rw [← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      exact hFG M hMfg
    have hab' : IsNilpotent (a' * b') := hreflect M _ (by rwa [map_mul, ha'', hb''])
    have hmem : a' * b' ∈ nilradical (Ebar ⊗[Ls] ↥M) := mem_nilradical.mpr hab'
    have hpush : ∀ x : Ebar ⊗[Ls] ↥M, x ∈ nilradical (Ebar ⊗[Ls] ↥M) →
        φ M x ∈ nilradical (Ebar ⊗[Ls] L) := fun x hx =>
      mem_nilradical.mpr ((mem_nilradical.mp hx).map (φ M).toRingHom)
    rcases hMprime.mem_or_mem hmem with h | h
    · exact Or.inl (ha'' ▸ hpush _ h)
    · exact Or.inr (hb'' ▸ hpush _ h)

theorem tensorAlgClosed_irreducible_of_perfectBase_domain
    (Ls : Type uLs) [Field Ls] (Ebar : Type uEbar) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type uL) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥)
    (hA2 : ∀ (L' : Type (max uEbar uL)) [Field L'] [Algebra (↥(perfectClosure Ls Ebar)) L'],
        (⊤ : IntermediateField (↥(perfectClosure Ls Ebar)) L').FG →
        separableClosure (↥(perfectClosure Ls Ebar)) L' = ⊥ →
        IsDomain (Ebar ⊗[↥(perfectClosure Ls Ebar)] L')) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by

  refine tensorAlgClosed_perfectBase_irreducible_colimit Ls Ebar L ?_
  intro M hfgM

  have : Algebra.EssFiniteType Ls ↥M := IntermediateField.essFiniteType_iff.mpr hfgM
  have hfgTop : (⊤ : IntermediateField Ls ↥M).FG := IntermediateField.fg_top Ls ↥M

  have hscM : separableClosure Ls ↥M = ⊥ := separableClosure_eq_bot_of_le Ls L hsc M
  exact tensorAlgClosed_perfectBase_irreducible_fg Ls Ebar ↥M hfgTop hscM hA2

theorem tensorAlgClosed_irreducible_of_sepClosed
    (Ls : Type*) [Field Ls] (Ebar : Type*) [Field Ebar] [Algebra Ls Ebar] [IsAlgClosed Ebar]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (Ebar ⊗[Ls] L)) := by
  have : PerfectField (↥(perfectClosure Ls Ebar)) := inferInstance
  refine tensorAlgClosed_irreducible_of_perfectBase_domain Ls Ebar L hsc ?_
  intro L' _ _ hfg hsc'
  exact tensorAlgClosed_perfectBase_isDomain (↥(perfectClosure Ls Ebar)) Ebar L' hfg hsc'

theorem tensorField_irreducible_of_sepClosed
    (Ls : Type*) [Field Ls] (E : Type*) [Field E] [Algebra Ls E]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (E ⊗[Ls] L)) := by

  have hEbar : IrreducibleSpace (PrimeSpectrum ((AlgebraicClosure E) ⊗[Ls] L)) :=
    tensorAlgClosed_irreducible_of_sepClosed Ls (AlgebraicClosure E) L hsc

  exact tensorField_irreducible_descent_of_algClosure Ls E (AlgebraicClosure E) L hEbar

theorem geomPure_baseChange_irreducible
    (Ls : Type*) [Field Ls] (B : Type*) [CommRing B] [IsDomain B] [Algebra Ls B]
    (L : Type*) [Field L] [Algebra Ls L]
    (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (B ⊗[Ls] L)) :=
  tensor_irreducible_of_fractionRing Ls B L
    (tensorField_irreducible_of_sepClosed Ls (FractionRing B) L hsc)

theorem irreducibleSpace_tensor_of_relSepClosed_bot
    (F K : Type*) [Field F] [Field K] [Algebra F K]
    (Ls : Type*) [Field Ls] [Algebra F Ls]
    (L : Type) [Field L] [Algebra F L] [Algebra Ls L] [IsScalarTower F Ls L]
    (hdom : IsDomain (K ⊗[F] Ls)) (hsc : separableClosure Ls L = ⊥) :
    IrreducibleSpace (PrimeSpectrum (K ⊗[F] L)) := by

  let : Algebra Ls (K ⊗[F] Ls) := Algebra.TensorProduct.rightAlgebra

  have hirr : IrreducibleSpace (PrimeSpectrum ((K ⊗[F] Ls) ⊗[Ls] L)) :=
    geomPure_baseChange_irreducible Ls (K ⊗[F] Ls) L hsc

  have eglue : (K ⊗[F] Ls) ⊗[Ls] L ≃+* K ⊗[F] L := by
    have hmap : ∀ s : Ls, (algebraMap Ls (K ⊗[F] Ls)) s = 1 ⊗ₜ[F] s := fun s => rfl

    have einner : (K ⊗[F] Ls) ≃ₐ[Ls] (Ls ⊗[F] K) :=
      AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm F K Ls).toRingEquiv)
        (by intro s; rw [hmap]; simp)

    have e0 := Algebra.TensorProduct.comm Ls (K ⊗[F] Ls) L
    have e1 := Algebra.TensorProduct.congr (AlgEquiv.refl (R := Ls) (A₁ := L)) einner
    have e2 := Algebra.TensorProduct.cancelBaseChange F Ls Ls L K
    have e3 := Algebra.TensorProduct.comm F L K
    exact (((e0.trans e1).trans e2).toRingEquiv).trans e3.toRingEquiv

  let h : PrimeSpectrum (K ⊗[F] L) ≃ₜ PrimeSpectrum ((K ⊗[F] Ls) ⊗[Ls] L) :=
  { toFun := PrimeSpectrum.comap eglue.toRingHom
    invFun := PrimeSpectrum.comap eglue.symm.toRingHom
    left_inv := by intro x; simp [← PrimeSpectrum.comap_comp_apply]
    right_inv := by intro x; simp [← PrimeSpectrum.comap_comp_apply]
    continuous_toFun := PrimeSpectrum.continuous_comap _
    continuous_invFun := PrimeSpectrum.continuous_comap _ }
  exact h.irreducibleSpace_iff.mpr hirr

theorem irreducibleSpace_tensor_of_algSep_domain (F K : Type*) [Field F] [Field K]
    [Algebra F K] (L : Type) [Field L] [Algebra F L]
    (hBdom : IsDomain (K ⊗[F] ↥(separableClosure F L))) :
    IrreducibleSpace (PrimeSpectrum (K ⊗[F] L)) := by

  have hsc : separableClosure (↥(separableClosure F L)) L = ⊥ :=
    separableClosure.separableClosure_eq_bot F L

  exact irreducibleSpace_tensor_of_relSepClosed_bot F K (↥(separableClosure F L)) L hBdom hsc

theorem geomIrred_descent (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hdom : IsDomain (K ⊗[F] (SeparableClosure F)))
    (L : Type) [Field L] [Algebra F L] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[F] L)) := by

  have hsep : Algebra.IsSeparable F ↥(separableClosure F L) :=
    separableClosure.isSeparable F L
  have halg : Algebra.IsAlgebraic F ↥(separableClosure F L) :=
    separableClosure.isAlgebraic F L
  have hBdom : IsDomain (K ⊗[F] ↥(separableClosure F L)) :=
    tensorSep_algSep_isDomain F K hdom ↥(separableClosure F L)

  exact irreducibleSpace_tensor_of_algSep_domain F K L hBdom

theorem geomIrred_of_sepClosed (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥)
    (L : Type) [Field L] [Algebra F L] :
    IrreducibleSpace (PrimeSpectrum (K ⊗[F] L)) := by

  have hdom : IsDomain (K ⊗[F] (SeparableClosure F)) :=
    geomIrred_tensor_sep_isDomain F K hsc
  exact geomIrred_descent F K hdom L

theorem part1 (k K : Type*) [Field k] [Field K] [Algebra k K] :
    ∀ (L : Type) [Field L] [Algebra (separableClosure k K) L],
      IrreducibleSpace (PrimeSpectrum (K ⊗[separableClosure k K] L)) := by
  intro L _ _

  have hsc : separableClosure (separableClosure k K) K = ⊥ :=
    separableClosure.separableClosure_eq_bot k K

  exact geomIrred_of_sepClosed (separableClosure k K) K hsc L
end
end PortModule4

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure.lean
section PortModule5

end PortModule5

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/Criteria.lean
section PortModule6
section

universe u

namespace Stacks.Irreducibility.SeparableCriteria

open AlgebraicGeometry CommRingCat TensorProduct

section Nilradical

variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]

private theorem nilradical_eq_comap (φ : F) (hφ : RingHom.ker φ ≤ nilradical A) :
    nilradical A = (nilradical B).comap φ := by
  rw [nilradical, nilradical, Ideal.comap_radical, Ideal.zero_eq_bot, Ideal.zero_eq_bot,
    ← RingHom.ker_eq_comap_bot]
  exact le_antisymm (Ideal.radical_mono bot_le)
    (Ideal.radical_idem (⊥ : Ideal A) ▸ Ideal.radical_mono hφ)

theorem nilradical_eq_comap_of_injective (φ : F) (hφ : Function.Injective φ) :
    nilradical A = (nilradical B).comap φ :=
  nilradical_eq_comap φ (by
    rw [RingHom.ker_eq_comap_bot, Ideal.comap_bot_of_injective φ hφ]; exact bot_le)

private theorem isPrime_nilradical_of_ker_le_nilradical (φ : F)
    (hφ : RingHom.ker φ ≤ nilradical A) (h : (nilradical B).IsPrime) :
    (nilradical A).IsPrime := by
  rw [nilradical_eq_comap φ hφ]; exact h.comap _

theorem isPrime_nilradical_of_injective (φ : F) (hφ : Function.Injective φ)
    (h : (nilradical B).IsPrime) : (nilradical A).IsPrime := by
  rw [nilradical_eq_comap_of_injective φ hφ]; exact h.comap _

private theorem map_nilradical_le (φ : F) : (nilradical A).map φ ≤ nilradical B := by
  rw [nilradical, nilradical]
  exact le_trans (Ideal.map_radical_le (f := φ)) (Ideal.radical_mono (by simp))

end Nilradical

section TensorMap

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

theorem injective_tensorProduct_map_id {E L : Type*} [CommRing E] [Algebra k E]
    [CommRing L] [Algebra k L] (f : E →ₐ[k] L) (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id k R) f) := by
  have h : Function.Injective (TensorProduct.map (LinearMap.id : R →ₗ[k] R) f.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat' _ _ Function.injective_id hf
  intro x y hxy
  refine h (a₁ := x) (a₂ := y) ?_
  simpa [← AlgHom.toLinearMap_apply, Algebra.TensorProduct.toLinearMap_map,
    TensorProduct.AlgebraTensorModule.map_eq] using hxy

variable {K : Type*} [Field K] [Algebra k K]

private theorem range_tensorProduct_map_val_mono {E₁ E₂ : IntermediateField k K} (h : E₁ ≤ E₂) :
    (Algebra.TensorProduct.map (AlgHom.id k R) E₁.val).range ≤
      (Algebra.TensorProduct.map (AlgHom.id k R) E₂.val).range := by
  have hcomp : (Algebra.TensorProduct.map (AlgHom.id k R) E₂.val).comp
      (Algebra.TensorProduct.map (AlgHom.id k R) (IntermediateField.inclusion h)) =
      Algebra.TensorProduct.map (AlgHom.id k R) E₁.val := by
    rw [← Algebra.TensorProduct.map_comp]; rfl
  rw [← hcomp]
  exact AlgHom.range_comp_le_range _ _

private theorem exists_finiteDimensional_mem_range [Algebra.IsAlgebraic k K] (x : R ⊗[k] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      x ∈ (Algebra.TensorProduct.map (AlgHom.id k R) E.val).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, zero_mem _⟩
  | tmul r a =>
      exact ⟨IntermediateField.adjoin k {a},
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
        ⟨r ⊗ₜ ⟨a, IntermediateField.subset_adjoin k _ rfl⟩, by simp⟩⟩
  | add x y hx hy =>
      obtain ⟨E₁, h₁, hx⟩ := hx
      obtain ⟨E₂, h₂, hy⟩ := hy
      exact ⟨E₁ ⊔ E₂, IntermediateField.finiteDimensional_sup E₁ E₂,
        add_mem (range_tensorProduct_map_val_mono le_sup_left hx)
          (range_tensorProduct_map_val_mono le_sup_right hy)⟩

private theorem isPrime_nilradical_tensorProduct_of_forall_finiteDimensional
    [Algebra.IsAlgebraic k K]
    (h : ∀ E : IntermediateField k K, FiniteDimensional k E → (nilradical (R ⊗[k] E)).IsPrime) :
    (nilradical (R ⊗[k] K)).IsPrime := by
  have key : ∀ E : IntermediateField k K, nilradical (R ⊗[k] E) =
      (nilradical (R ⊗[k] K)).comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val) := fun E =>
    nilradical_eq_comap_of_injective _
      (injective_tensorProduct_map_id E.val E.val.toRingHom.injective)
  refine Ideal.isPrime_iff.2 ⟨fun htop => (h ⊥ inferInstance).ne_top ?_, fun {x y} hxy => ?_⟩
  · rw [key ⊥, htop, Ideal.comap_top]
  · obtain ⟨E₁, h₁, hx⟩ := exists_finiteDimensional_mem_range (R := R) x
    obtain ⟨E₂, h₂, hy⟩ := exists_finiteDimensional_mem_range (R := R) y
    obtain ⟨E, hE₁, hE₂, hfd⟩ :
        ∃ E : IntermediateField k K, E₁ ≤ E ∧ E₂ ≤ E ∧ FiniteDimensional k E :=
      ⟨E₁ ⊔ E₂, le_sup_left, le_sup_right, IntermediateField.finiteDimensional_sup E₁ E₂⟩
    have hprime := h E hfd
    rw [key E] at hprime
    obtain ⟨a, ha⟩ := (AlgHom.mem_range _).1 (range_tensorProduct_map_val_mono (R := R) hE₁ hx)
    obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 (range_tensorProduct_map_val_mono (R := R) hE₂ hy)
    have hab : a * b ∈ Ideal.comap (Algebra.TensorProduct.map (AlgHom.id k R) E.val)
        (nilradical (R ⊗[k] K)) := by
      rw [Ideal.mem_comap, map_mul, ha, hb]; exact hxy
    rcases hprime.mem_or_mem hab with hm | hm
    · exact Or.inl (by rw [← ha]; exact Ideal.mem_comap.1 hm)
    · exact Or.inr (by rw [← hb]; exact Ideal.mem_comap.1 hm)

end TensorMap

private theorem isPrime_nilradical_tensorProduct_of_isSepClosed (K : Type*) [Field K]
    [IsSepClosed K] (A B : Type*) [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (hA : (nilradical A).IsPrime) (hB : (nilradical B).IsPrime) :
    (nilradical (A ⊗[K] B)).IsPrime := by
  have hAd : IsDomain (A ⧸ nilradical A) := Ideal.Quotient.isDomain _
  have hBd : IsDomain (B ⧸ nilradical B) := Ideal.Quotient.isDomain _
  refine isPrime_nilradical_of_ker_le_nilradical
    (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ K (nilradical A))
      (Ideal.Quotient.mkₐ K (nilradical B))) ?_ ?_
  · rw [Algebra.TensorProduct.map_ker _ _ (Ideal.Quotient.mkₐ_surjective K _)
      (Ideal.Quotient.mkₐ_surjective K _), ← RingHom.ker_coe_toRingHom,
      ← RingHom.ker_coe_toRingHom (Ideal.Quotient.mkₐ K (nilradical B)),
      Ideal.Quotient.mkₐ_ker, Ideal.Quotient.mkₐ_ker]
    exact sup_le (map_nilradical_le _) (map_nilradical_le _)
  · have hF : (nilradical ((A ⧸ nilradical A) ⊗[K]
        FractionRing (B ⧸ nilradical B))).IsPrime := by
      rw [← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      exact geomPure_baseChange_irreducible K (A ⧸ nilradical A)
        (FractionRing (B ⧸ nilradical B))
        (IntermediateField.eq_bot_of_isSepClosed_of_isSeparable _)
    exact isPrime_nilradical_of_injective _
      (injective_tensorProduct_map_id (R := A ⧸ nilradical A)
        (IsScalarTower.toAlgHom K (B ⧸ nilradical B) (FractionRing (B ⧸ nilradical B)))
        (IsFractionRing.injective _ _)) hF

private theorem isPrime_nilradical_tensorProduct_of_isSepClosed_extension {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] (ksep : Type*) [Field ksep] [Algebra k ksep] [IsSepClosed ksep]
    (k' : Type*) [Field k'] [Algebra k k'] (h : (nilradical (R ⊗[k] ksep)).IsPrime) :
    (nilradical (R ⊗[k] k')).IsPrime := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (ksep ⊗[k] k')
  have hF : (nilradical ((ksep ⊗[k] k') ⧸ m)).IsPrime := by
    rw [nilradical_eq_bot_iff.2 inferInstance]; exact Ideal.isPrime_bot
  have hR : (nilradical (ksep ⊗[k] R)).IsPrime :=
    isPrime_nilradical_of_injective (Algebra.TensorProduct.comm k ksep R) (AlgEquiv.injective _) h
  have hRF : (nilradical (R ⊗[k] ((ksep ⊗[k] k') ⧸ m))).IsPrime :=
    isPrime_nilradical_of_injective
      (((Algebra.TensorProduct.cancelBaseChange k ksep ksep ((ksep ⊗[k] k') ⧸ m)
            R).toRingEquiv.trans
          (Algebra.TensorProduct.comm k ((ksep ⊗[k] k') ⧸ m) R).toRingEquiv).symm)
      (RingEquiv.injective _)
      (isPrime_nilradical_tensorProduct_of_isSepClosed ksep _ _ hF hR)
  exact isPrime_nilradical_of_injective _
    (injective_tensorProduct_map_id (R := R)
      ((Ideal.Quotient.mkₐ k m).comp Algebra.TensorProduct.includeRight)
      (RingHom.injective _)) hRF

theorem solution (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] (ksep kbar : Type u) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar] :
    List.TFAE
      [∀ (k' : Type u) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [Algebra.IsSeparable k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] ksep)),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] kbar)),
        GeometricallyIrreducible (Spec.map (ofHom (algebraMap k R)))] := by
  have : IsSepClosed ksep := IsSepClosure.sep_closed k
  have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic k ksep := Algebra.IsIntegral.isAlgebraic
  tfae_have 1 → 2 := fun h k' _ _ _ _ => h k'
  tfae_have 2 → 3 := by
    intro h2
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    exact isPrime_nilradical_tensorProduct_of_forall_finiteDimensional (R := R) fun E _ =>
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 (h2 E)
  tfae_have 3 → 1 := by
    intro h3 k' _ _
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h3 ⊢
    exact isPrime_nilradical_tensorProduct_of_isSepClosed_extension ksep k' h3
  tfae_have 1 → 4 := fun h => h kbar
  tfae_have 4 → 3 := by
    intro h4
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical] at h4 ⊢
    exact isPrime_nilradical_of_injective _
      (injective_tensorProduct_map_id (R := R) (IsAlgClosed.lift : ksep →ₐ[k] kbar)
        (RingHom.injective _)) h4
  tfae_have 1 ↔ 5 :=
    (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct k R).symm
  tfae_finish

end Stacks.Irreducibility.SeparableCriteria

open AlgebraicGeometry CommRingCat TensorProduct

theorem AlgebraicGeometry.geometricallyIrreducible_tfae (k R : Type u) [Field k]
    [CommRing R] [Algebra k R] (ksep kbar : Type u) [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep] [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar] :
    List.TFAE
      [∀ (k' : Type u) [Field k'] [Algebra k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
          [Algebra.IsSeparable k k'], IrreducibleSpace (PrimeSpectrum (R ⊗[k] k')),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] ksep)),
        IrreducibleSpace (PrimeSpectrum (R ⊗[k] kbar)),
        GeometricallyIrreducible (Spec.map (ofHom (algebraMap k R)))] :=
    by apply Stacks.Irreducibility.SeparableCriteria.solution

namespace Stacks.Irreducibility.SepClosedField

theorem solution (k R : Type u) [Field k] [IsSepClosed k] [CommRing R] [Algebra k R] :
    Algebra.IsGeometricallyIrreducible k R ↔ IrreducibleSpace (PrimeSpectrum R) :=
  ((AlgebraicGeometry.geometricallyIrreducible_tfae k R k (AlgebraicClosure k)).out 4 2).trans
    (PrimeSpectrum.homeomorphOfRingEquiv
      (Algebra.TensorProduct.rid k k R).toRingEquiv).irreducibleSpace_iff

end Stacks.Irreducibility.SepClosedField

theorem Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum
    (k R : Type u) [Field k] [IsSepClosed k] [CommRing R] [Algebra k R] :
    Algebra.IsGeometricallyIrreducible k R ↔ IrreducibleSpace (PrimeSpectrum R) :=
    by apply Stacks.Irreducibility.SepClosedField.solution

end
end PortModule6

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/AdjoinTranscendental.lean
section PortModule7
section

universe u

section

namespace Stacks.Irreducibility.RationalFunctions

open AlgebraicGeometry CommRingCat Polynomial RatFunc TensorProduct

noncomputable local instance : type_of% @Polynomial.algebra := @Polynomial.algebra

section Nilradical

variable {A B F : Type*} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B]

private theorem isPrime_nilradical_congr (e : A ≃+* B) :
    (nilradical A).IsPrime ↔ (nilradical B).IsPrime :=
  ⟨SeparableCriteria.isPrime_nilradical_of_injective e.symm e.symm.injective,
    SeparableCriteria.isPrime_nilradical_of_injective e e.injective⟩

private theorem disjoint_nonZeroDivisors_nilradical (h : (nilradical A).IsPrime) :
    Disjoint (nonZeroDivisors A : Set A) (nilradical A) := by
  refine Set.disjoint_left.mpr fun {a} ha hnil ↦ h.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  obtain ⟨n, hn⟩ := mem_nilradical.mp hnil
  have h1 : (1 : A) = 0 := (mem_nonZeroDivisors_iff.mp (hn ▸ pow_mem ha n)).2 1 (mul_zero 1)
  exact mem_nilradical.mpr ⟨1, by rw [pow_one, h1]⟩

private theorem isPrime_nilradical_iff_of_isLocalization [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (hM : M ≤ nonZeroDivisors A) :
    (nilradical A).IsPrime ↔ (nilradical B).IsPrime := by
  rw [IsLocalization.isPrime_iff_isPrime_disjoint M B, Ideal.under_def,
    ← SeparableCriteria.nilradical_eq_comap_of_injective (algebraMap A B)
      (IsLocalization.injective B hM)]
  exact (and_iff_left_of_imp fun h ↦
    (disjoint_nonZeroDivisors_nilradical h).mono_left fun _ hx ↦ hM hx).symm

end Nilradical

section Flat

private theorem algebraMapSubmonoid_nonZeroDivisors_le {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] :
    Algebra.algebraMapSubmonoid S (nonZeroDivisors R) ≤ nonZeroDivisors S := by
  rintro _ ⟨p, hp, rfl⟩
  refine mem_nonZeroDivisors_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    exact (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hp).right_eq_zero_of_smul
      (by rw [Algebra.smul_def]; simpa [mul_comm] using hx)

end Flat

section RatFunc

private noncomputable def tensorProductPolynomialRingEquiv (k K Ω : Type u) [Field k] [Field K]
    [Algebra k K] [CommRing Ω] [Algebra k Ω] [Algebra k[X] Ω] [IsScalarTower k k[X] Ω] :
    K[X] ⊗[k[X]] Ω ≃+* K ⊗[k] Ω :=
  (((Algebra.TensorProduct.comm k[X] K[X] Ω).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl
        (Algebra.IsPushout.equiv k k[X] K K[X]).symm).trans
          (Algebra.TensorProduct.cancelBaseChange k k[X] k[X] Ω K))).toRingEquiv).trans
    (Algebra.TensorProduct.comm k Ω K).toRingEquiv

set_option maxHeartbeats 1000000 in
private theorem isPrime_nilradical_tensorProduct_ratFunc_iff (k K Ω : Type u) [Field k] [Field K]
    [Algebra k K] [Field Ω] [Algebra k Ω] [Algebra k⟮X⟯ Ω] [IsScalarTower k k⟮X⟯ Ω] :
    (nilradical (K ⊗[k] Ω)).IsPrime ↔ (nilradical (K⟮X⟯ ⊗[k⟮X⟯] Ω)).IsPrime := by
  let _ : Algebra k[X] Ω := ((algebraMap k⟮X⟯ Ω).comp (algebraMap k[X] k⟮X⟯)).toAlgebra
  have _ : IsScalarTower k[X] k⟮X⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k k[X] Ω := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [RingHom.algebraMap_toAlgebra]
    simp [IsScalarTower.algebraMap_apply k k⟮X⟯ Ω]
  have hflatBase : Module.Flat k[X] k⟮X⟯ :=
    IsLocalization.flat k⟮X⟯ (nonZeroDivisors k[X])
  have hflatΩ : Module.Flat k⟮X⟯ Ω := inferInstance
  have _ : Module.Flat k[X] Ω := Module.Flat.trans k[X] k⟮X⟯ Ω
  let A := K[X] ⊗[k[X]] Ω
  let B := A ⊗[K[X]] K⟮X⟯
  let C := K⟮X⟯ ⊗[k[X]] Ω
  let D := K⟮X⟯ ⊗[k⟮X⟯] Ω
  have hloc : IsLocalization
      (Algebra.algebraMapSubmonoid A (nonZeroDivisors K[X])) B :=
    IsLocalization.tensor K⟮X⟯ (nonZeroDivisors K[X])
  have hregular : Algebra.algebraMapSubmonoid A
      (nonZeroDivisors K[X]) ≤ nonZeroDivisors A :=
    algebraMapSubmonoid_nonZeroDivisors_le (R := K[X]) (S := A)
  let e0 : A ≃+* K ⊗[k] Ω := tensorProductPolynomialRingEquiv k K Ω
  let e1 : B ≃+* C :=
    (Algebra.TensorProduct.comm K[X] A K⟮X⟯).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k[X] K[X] K⟮X⟯ K⟮X⟯ Ω).toRingEquiv
  let e2 : D ≃+* C :=
    (IsLocalization.algebraTensorEquiv (nonZeroDivisors k[X]) k⟮X⟯ K⟮X⟯ Ω).toRingEquiv
  have h0 : (nilradical A).IsPrime ↔ (nilradical (K ⊗[k] Ω)).IsPrime :=
    isPrime_nilradical_congr (A := A) (B := K ⊗[k] Ω) e0
  have h1 : (nilradical A).IsPrime ↔ (nilradical B).IsPrime :=
    isPrime_nilradical_iff_of_isLocalization (A := A) (B := B)
      (Algebra.algebraMapSubmonoid A (nonZeroDivisors K[X])) hregular
  have h2 : (nilradical B).IsPrime ↔ (nilradical C).IsPrime :=
    isPrime_nilradical_congr (A := B) (B := C) e1
  have h3 : (nilradical D).IsPrime ↔ (nilradical C).IsPrime :=
    isPrime_nilradical_congr (A := D) (B := C) e2
  exact h0.symm.trans (h1.trans (h2.trans h3.symm))

end RatFunc

private theorem geometricallyIrreducible_of_isPrime_nilradical (k K Ω : Type u) [Field k]
    [Field K] [Algebra k K] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (h : (nilradical (K ⊗[k] Ω)).IsPrime) :
    GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) := by
  refine ((AlgebraicGeometry.geometricallyIrreducible_tfae k K (SeparableClosure k)
    (AlgebraicClosure k)).out 3 4).mp ?_
  have g : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
  exact SeparableCriteria.isPrime_nilradical_of_injective
    (Algebra.TensorProduct.map (AlgHom.id k K) g)
    (SeparableCriteria.injective_tensorProduct_map_id g g.toRingHom.injective) h

theorem solution (k K : Type u) [Field k] [Field K] [Algebra k K] :
    GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) ↔
      GeometricallyIrreducible (Spec.map (ofHom (algebraMap k⟮X⟯ K⟮X⟯))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k⟮X⟯ K⟮X⟯).mpr fun Ω _ _ ↦ ?_
    let _ : Algebra k Ω := ((algebraMap k⟮X⟯ Ω).comp (algebraMap k k⟮X⟯)).toAlgebra
    have _ : IsScalarTower k k⟮X⟯ Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical,
      ← isPrime_nilradical_tensorProduct_ratFunc_iff k K Ω,
      ← PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
    exact (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k K).mp h Ω
  · exact geometricallyIrreducible_of_isPrime_nilradical k K (AlgebraicClosure k⟮X⟯)
      ((isPrime_nilradical_tensorProduct_ratFunc_iff k K (AlgebraicClosure k⟮X⟯)).mpr
        (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
          ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
            k⟮X⟯ K⟮X⟯).mp h (AlgebraicClosure k⟮X⟯))))

end Stacks.Irreducibility.RationalFunctions

section

open AlgebraicGeometry CommRingCat RatFunc

noncomputable local instance : type_of% @Polynomial.algebra := @Polynomial.algebra

theorem AlgebraicGeometry.GeometricallyIrreducible.iff_ratFunc (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) ↔
      GeometricallyIrreducible (Spec.map (ofHom (algebraMap k⟮X⟯ K⟮X⟯))) :=
  Stacks.Irreducibility.RationalFunctions.solution k K

namespace Stacks.Irreducibility.AdjoinTranscendental

open AlgebraicGeometry CategoryTheory CommRingCat IntermediateField

open scoped Polynomial RatFunc

noncomputable local instance : type_of% @Polynomial.algebra := @Polynomial.algebra

noncomputable section

private theorem prop_specMap_ofHom_of_ringEquiv {A B A' B' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {f : A →+* B}
    {f' : A' →+* B'} (α : A ≃+* A') (β : B ≃+* B') (hcomm : ∀ a, f' (α a) = β (f a))
    (h : P (Spec.map (ofHom f))) : P (Spec.map (ofHom f')) := by
  have hβ : IsIso (ofHom (β.symm : B' →+* B)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr β.symm.bijective
  have hα : IsIso (ofHom (α.symm : A' →+* A)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr α.symm.bijective
  have key : ofHom (α.symm : A' →+* A) ≫ ofHom f = ofHom f' ≫ ofHom (β.symm : B' →+* B) := by
    ext a
    have h₂ := hcomm (α.symm a)
    rw [α.apply_symm_apply] at h₂
    simp [h₂]
  have e : Arrow.mk (Spec.map (ofHom f)) ≅ Arrow.mk (Spec.map (ofHom f')) :=
    Arrow.isoMk (asIso (Spec.map (ofHom (β.symm : B' →+* B))))
      (asIso (Spec.map (ofHom (α.symm : A' →+* A))))
      (by simpa only [Arrow.mk_hom, asIso_hom, ← Spec.map_comp]
        using congrArg Spec.map key.symm)
  exact (P.arrow_mk_iso_iff e).mp h

private theorem RatFunc.ringHom_ext {k P : Type*} [Field k] [CommRing P]
    {φ ψ : RatFunc k →+* P} (hC : ∀ a : k, φ (RatFunc.C a) = ψ (RatFunc.C a))
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ :=
  IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    (Polynomial.ringHom_ext (by simpa using hC) (by simpa using hX))

private theorem RatFunc.coe_algEquivOfTranscendental_C {k E : Type*} [Field k] [Field E]
    [Algebra k E] {y : E} (hy : Transcendental k y) (a : k) :
    ((RatFunc.algEquivOfTranscendental y hy (RatFunc.C a) : ↥k⟮y⟯) : E) = algebraMap k E a := by
  rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  simp

private def IntermediateField.ringEquivOfMemIff {F F' E : Type*} [Field F] [Field F'] [Field E]
    [Algebra F E] [Algebra F' E] (S : IntermediateField F E) (T : IntermediateField F' E)
    (h : ∀ y : E, y ∈ S ↔ y ∈ T) : ↥S ≃+* ↥T where
  toFun z := ⟨z.1, (h z.1).1 z.2⟩
  invFun z := ⟨z.1, (h z.1).2 z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[local simp] private theorem IntermediateField.coe_ringEquivOfMemIff {F F' E : Type*} [Field F] [Field F']
    [Field E] [Algebra F E] [Algebra F' E] (S : IntermediateField F E)
    (T : IntermediateField F' E) (h : ∀ y : E, y ∈ S ↔ y ∈ T) (z : ↥S) :
    ((IntermediateField.ringEquivOfMemIff S T h z : ↥T) : E) = (z : E) :=
  rfl


section RatFuncMap

variable {M L : Type u} [Field M] [Field L] [Algebra M L]

private theorem algebraMap_ratFunc_algebraMap (p : M[X]) :
    algebraMap (RatFunc M) (RatFunc L) (algebraMap M[X] (RatFunc M) p)
      = algebraMap L[X] (RatFunc L) (p.map (algebraMap M L)) := by
  rw [← IsScalarTower.algebraMap_apply M[X] (RatFunc M) (RatFunc L),
    IsScalarTower.algebraMap_apply M[X] L[X] (RatFunc L)]
  simp [RingHom.algebraMap_toAlgebra]

private theorem algebraMap_ratFunc_C (a : M) :
    algebraMap (RatFunc M) (RatFunc L) (RatFunc.C a) = RatFunc.C (algebraMap M L a) := by
  rw [← RatFunc.algebraMap_C, algebraMap_ratFunc_algebraMap]
  simp

private theorem algebraMap_ratFunc_X :
    algebraMap (RatFunc M) (RatFunc L) RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, algebraMap_ratFunc_algebraMap]
  simp

end RatFuncMap

section Tower

variable {M L K : Type u} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K] [Algebra L K]
  [IsScalarTower M L K] {x : K}

private theorem mem_adjoin_range_algebraMap_iff (y : K) :
    y ∈ (L⟮x⟯ : IntermediateField L K) ↔ y ∈ adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)) := by
  have h1 : (adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))).restrictScalars M
      = adjoin M ({x} ∪ Set.range (algebraMap L K)) := by
    rw [← adjoin_adjoin_left]
  have h2 : (L⟮x⟯ : IntermediateField L K).restrictScalars M
      = adjoin M ({x} ∪ Set.range (algebraMap L K)) := by
    have hi : algebraMap L K
        = (algebraMap ↥(IsScalarTower.toAlgHom M L K).fieldRange K)
          ∘ (AlgHom.equivFieldRange (IsScalarTower.toAlgHom M L K)) := rfl
    rw [restrictScalars_adjoin_of_algEquiv (AlgHom.equivFieldRange
      (IsScalarTower.toAlgHom M L K)) hi, restrictScalars_adjoin, AlgHom.coe_fieldRange,
      Set.union_comm]
    rfl
  rw [← mem_restrictScalars (K := M) (E := (L⟮x⟯ : IntermediateField L K)),
    ← mem_restrictScalars (K := M) (E := adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))), h1, h2]

private theorem algebraMap_algEquivOfTranscendental_comm (hxM : Transcendental M x)
    (hx : Transcendental L x) (u : RatFunc M) :
    algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))
        (RatFunc.algEquivOfTranscendental x hxM u)
      = (RatFunc.algEquivOfTranscendental x hx).toRingEquiv.trans
          (IntermediateField.ringEquivOfMemIff (L⟮x⟯ : IntermediateField L K) _
            mem_adjoin_range_algebraMap_iff)
          (algebraMap (RatFunc M) (RatFunc L) u) := by
  refine FaithfulSMul.algebraMap_injective _ K (RingHom.congr_fun (RatFunc.ringHom_ext
    (φ := (algebraMap ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))) K).comp
      ((algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))).comp
        (RatFunc.algEquivOfTranscendental x hxM).toRingEquiv.toRingHom))
    (ψ := (algebraMap ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K))) K).comp
      (((RatFunc.algEquivOfTranscendental x hx).toRingEquiv.trans
        (IntermediateField.ringEquivOfMemIff (L⟮x⟯ : IntermediateField L K) _
          mem_adjoin_range_algebraMap_iff)).toRingHom.comp
        (algebraMap (RatFunc M) (RatFunc L)))) (fun a ↦ ?_) ?_) u)
  · simp [algebraMap_ratFunc_C, RatFunc.coe_algEquivOfTranscendental_C,
      IsScalarTower.algebraMap_apply M L K]
  · simp [algebraMap_ratFunc_X]

end Tower

theorem solution
    {M L K : Type u} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K] [Algebra L K]
    [IsScalarTower M L K]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap M L)))]
    {x : K} (hx : Transcendental L x) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom
      (algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))))) := by
  have hxM : Transcendental M x := hx.of_tower_top M
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact prop_specMap_ofHom_of_ringEquiv _ (RatFunc.algEquivOfTranscendental x hxM).toRingEquiv
    ((RatFunc.algEquivOfTranscendental x hx).toRingEquiv.trans
      (IntermediateField.ringEquivOfMemIff (L⟮x⟯ : IntermediateField L K) _
        mem_adjoin_range_algebraMap_iff))
    (algebraMap_algEquivOfTranscendental_comm hxM hx)
    ((AlgebraicGeometry.GeometricallyIrreducible.iff_ratFunc M L).mp ‹_›)

end

end Stacks.Irreducibility.AdjoinTranscendental

section

open AlgebraicGeometry IntermediateField

theorem AlgebraicGeometry.geometricallyIrreducible_specMap_adjoin_of_transcendental
    {M L K : Type u} [Field M] [Field L] [Field K] [Algebra M L] [Algebra M K] [Algebra L K]
    [IsScalarTower M L K]
    [GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap M L)))]
    {x : K} (hx : Transcendental L x) :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom
      (algebraMap ↥M⟮x⟯ ↥(adjoin ↥M⟮x⟯ (Set.range (algebraMap L K)))))) :=
  Stacks.Irreducibility.AdjoinTranscendental.solution hx
end
end
end
end
end PortModule7

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/Subalgebra.lean
section PortModule8
section

universe u v w w₁ w₂

open scoped TensorProduct

noncomputable abbrev dlAlg
    (k : Type u) [CommRing k]
    {ι : Type w₁} [Preorder ι] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i → G j) :
    Algebra k (Ring.DirectLimit G f) :=
  RingHom.toAlgebra
    ((Ring.DirectLimit.of G f (Classical.arbitrary ι)).comp
      (algebraMap k (G (Classical.arbitrary ι))))

theorem tensorProduct_map_subalgebra_val_injective
    (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S]
    (k' : Type w) [Field k'] [Algebra k k'] (S' : Subalgebra k S) :
    Function.Injective (Algebra.TensorProduct.map S'.val (AlgHom.id k k')) := by
  have heq : ((Algebra.TensorProduct.map S'.val (AlgHom.id k k')).toLinearMap
        : (S' ⊗[k] k') →ₗ[k] (S ⊗[k] k'))
      = LinearMap.rTensor k' S'.val.toLinearMap := by
    ext x y
    simp [LinearMap.rTensor_tmul]
  show Function.Injective (Algebra.TensorProduct.map S'.val (AlgHom.id k k')).toLinearMap
  rw [heq]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective

theorem exists_fg_subalgebra_mem_range
    (k : Type u) [Field k] (S : Type v) [CommRing S] [Algebra k S]
    (k' : Type w) [Field k'] [Algebra k k'] (a : S ⊗[k] k') :
    ∃ (S' : Subalgebra k S), S'.FG ∧
      a ∈ AlgHom.range (Algebra.TensorProduct.map S'.val (AlgHom.id k k')) := by
  classical
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset a
  set S' := Algebra.adjoin k (s.image Prod.fst : Set S)
  have hmem : ∀ p ∈ s, p.fst ∈ S' := fun p hp =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
  refine ⟨S', Subalgebra.fg_adjoin_finset _, ?_⟩
  rw [AlgHom.mem_range]
  refine ⟨∑ p ∈ s.attach, (⟨p.val.fst, hmem p.val p.property⟩ : S') ⊗ₜ[k] p.val.snd, ?_⟩
  rw [map_sum, ← Finset.sum_attach s (fun p => p.fst ⊗ₜ[k] p.snd)]
  exact Finset.sum_congr rfl fun p _ => by simp [Algebra.TensorProduct.map_tmul]

theorem irreducibleSpace_primeSpectrum_iff_nilradical_isPrime (R : Type*) [CommRing R] :
    IrreducibleSpace (PrimeSpectrum R) ↔ (nilradical R).IsPrime := by
  rw [← PrimeSpectrum.vanishingIdeal_univ,
    ← PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime]
  exact irreducibleSpace_def _

theorem nilradical_tensorProduct_isPrime_of_isGeometricallyIrreducible {k A : Type u} [Field k]
    [CommRing A] [Algebra k A] (h : Algebra.IsGeometricallyIrreducible k A)
    (k' : Type u) [Field k'] [Algebra k k'] : (nilradical (A ⊗[k] k')).IsPrime :=
  (irreducibleSpace_primeSpectrum_iff_nilradical_isPrime _).mp
    ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k A).mp h k')

theorem nontrivial_tensorProduct_of_isGeometricallyIrreducible {k A : Type u} [Field k]
    [CommRing A] [Algebra k A] (h : Algebra.IsGeometricallyIrreducible k A)
    (k' : Type u) [Field k'] [Algebra k k'] : Nontrivial (A ⊗[k] k') := by
  by_contra h'
  rw [not_nontrivial_iff_subsingleton] at h'
  exact (nilradical_tensorProduct_isPrime_of_isGeometricallyIrreducible h k').ne_top
    (Subsingleton.elim _ _)

theorem irreducibleSpace_of_denseRange {X : Type*} [TopologicalSpace X]
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace X] {g : X → Y}
    (hg : Continuous g) (hd : DenseRange g) : IrreducibleSpace Y := by
  rw [irreducibleSpace_def]
  have h : IsIrreducible (closure (g '' Set.univ)) :=
    (((irreducibleSpace_def X).mp ‹_›).image g hg.continuousOn).closure
  rwa [Set.image_univ, hd.closure_range] at h

theorem irreducibleSpace_primeSpectrum_of_injective {R : Type*} [CommRing R]
    {S : Type*} [CommRing S] (g : R →+* S) (hg : Function.Injective g)
    [IrreducibleSpace (PrimeSpectrum S)] :
    IrreducibleSpace (PrimeSpectrum R) := by
  refine irreducibleSpace_of_denseRange (PrimeSpectrum.continuous_comap g)
    ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr ?_)
  rw [(RingHom.injective_iff_ker_eq_bot g).mp hg]
  exact bot_le

theorem nilradical_mem_iff_of_injective {A B : Type*} [CommRing A] [CommRing B]
    (j : A →+* B) (hj : Function.Injective j) (a : A) :
    a ∈ nilradical A ↔ j a ∈ nilradical B := by
  simp only [mem_nilradical, IsNilpotent]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by rw [← map_pow, hn, map_zero]⟩
  · rintro ⟨n, hn⟩; exact ⟨n, hj (by rw [map_pow, hn, map_zero])⟩

private theorem isGeometricallyIrreducible_of_nilradical_mem_or_mem
    (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]
    (hnt : ∀ (k' : Type u) [Field k'] [Algebra k k'], Nontrivial (S ⊗[k] k'))
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'] {x y : S ⊗[k] k'},
      x * y ∈ nilradical (S ⊗[k] k') → x ∈ nilradical (S ⊗[k] k') ∨ y ∈ nilradical (S ⊗[k] k')) :
    Algebra.IsGeometricallyIrreducible k S := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro k' _ _
  rw [irreducibleSpace_primeSpectrum_iff_nilradical_isPrime]
  have := hnt k'
  refine ⟨?_, fun {x y} hxy => h k' hxy⟩
  rw [Ideal.ne_top_iff_one]
  simpa [mem_nilradical] using not_isNilpotent_one (R := S ⊗[k] k')

theorem mem_range_tensorMap_mono
    {k : Type u} [Field k] {S : Type v} [CommRing S] [Algebra k S]
    {k' : Type w} [Field k'] [Algebra k k']
    {S₁ S₂ : Subalgebra k S} (h : S₁ ≤ S₂) (a : S ⊗[k] k')
    (ha : a ∈ AlgHom.range (Algebra.TensorProduct.map S₁.val (AlgHom.id k k'))) :
    a ∈ AlgHom.range (Algebra.TensorProduct.map S₂.val (AlgHom.id k k')) := by
  obtain ⟨b, rfl⟩ := ha
  rw [AlgHom.mem_range]
  refine ⟨Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id k k') b, ?_⟩
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
  congr 1

theorem isGeometricallyIrreducible_of_subalgebra
    (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]
    (hS : Algebra.IsGeometricallyIrreducible k S)
    (S' : Subalgebra k S) :
    Algebra.IsGeometricallyIrreducible k S' := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro k' _ _
  have := (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
    k S).mp hS k'

  exact irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.map S'.val (AlgHom.id k k')).toRingHom
    (tensorProduct_map_subalgebra_val_injective k S k' S')

theorem nontrivial_tensorProduct_of_forall_fg
    (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]
    (hS : ∀ (S' : Subalgebra k S), S'.FG →
      Algebra.IsGeometricallyIrreducible k S')
    (k' : Type u) [Field k'] [Algebra k k'] :
    Nontrivial (S ⊗[k] k') := by

  have := nontrivial_tensorProduct_of_isGeometricallyIrreducible (hS ⊥ Subalgebra.fg_bot) k'

  exact (tensorProduct_map_subalgebra_val_injective k S k' ⊥).nontrivial

theorem nilradical_tensorProduct_mem_or_mem_of_forall_fg
    (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]
    (hS : ∀ (S' : Subalgebra k S), S'.FG →
      Algebra.IsGeometricallyIrreducible k S')
    (k' : Type u) [Field k'] [Algebra k k']
    {x y : S ⊗[k] k'} (hxy : x * y ∈ nilradical (S ⊗[k] k')) :
    x ∈ nilradical (S ⊗[k] k') ∨ y ∈ nilradical (S ⊗[k] k') := by
  obtain ⟨S₁, hS₁fg, hxr⟩ := exists_fg_subalgebra_mem_range k S k' x
  obtain ⟨S₂, hS₂fg, hyr⟩ := exists_fg_subalgebra_mem_range k S k' y
  set S' : Subalgebra k S := S₁ ⊔ S₂
  obtain ⟨x₀, hx₀⟩ := mem_range_tensorMap_mono (S₂ := S') le_sup_left x hxr
  obtain ⟨y₀, hy₀⟩ := mem_range_tensorMap_mono (S₂ := S') le_sup_right y hyr
  set j : (S' ⊗[k] k') →ₐ[k] (S ⊗[k] k') := Algebra.TensorProduct.map S'.val (AlgHom.id k k')
  have hinj : Function.Injective j := tensorProduct_map_subalgebra_val_injective k S k' S'

  have hxy0 : x₀ * y₀ ∈ nilradical (S' ⊗[k] k') := by
    rwa [nilradical_mem_iff_of_injective j.toRingHom hinj, map_mul, hx₀, hy₀]

  refine ((nilradical_tensorProduct_isPrime_of_isGeometricallyIrreducible
    (hS S' (hS₁fg.sup hS₂fg)) k').mem_or_mem hxy0).imp (fun h => ?_) (fun h => ?_)
  · rwa [nilradical_mem_iff_of_injective j.toRingHom hinj, hx₀] at h
  · rwa [nilradical_mem_iff_of_injective j.toRingHom hinj, hy₀] at h

theorem isGeometricallyIrreducible_of_forall_fg
    (k : Type u) [Field k] (S : Type u) [CommRing S] [Algebra k S]
    (hS : ∀ (S' : Subalgebra k S), S'.FG →
      Algebra.IsGeometricallyIrreducible k S') :
    Algebra.IsGeometricallyIrreducible k S := by
  exact isGeometricallyIrreducible_of_nilradical_mem_or_mem k S
    (nontrivial_tensorProduct_of_forall_fg k S hS)
    (nilradical_tensorProduct_mem_or_mem_of_forall_fg k S hS)

theorem dlAlg_of_apply
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (i : ι) (x : k) :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    Ring.DirectLimit.of G (fun i j h => (f i j h : G i → G j)) i (algebraMap k (G i) x)
      = algebraMap k (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j))) x := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))
  show Ring.DirectLimit.of G (fun i j h => (f i j h : G i → G j)) i (algebraMap k (G i) x)
      = Ring.DirectLimit.of G (fun i j h => (f i j h : G i → G j)) (Classical.arbitrary ι)
          (algebraMap k (G (Classical.arbitrary ι)) x)
  obtain ⟨m, him, ham⟩ := directed_of (· ≤ ·) i (Classical.arbitrary ι)
  rw [← Ring.DirectLimit.of_f him, ← Ring.DirectLimit.of_f ham, hf, hf]

noncomputable def dlOfAlg
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (i : ι) :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    G i →ₐ[k] Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) :=
  letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
  { Ring.DirectLimit.of G (fun i j h => (f i j h : G i → G j)) i with
    commutes' := fun x => dlAlg_of_apply k G f hf i x }

noncomputable def dlTransAlg
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    (k' : Type w) [Field k'] [Algebra k k'] {i j : ι} (hij : i ≤ j) :
    (G i ⊗[k] k') →ₐ[k] (G j ⊗[k] k') :=
  Algebra.TensorProduct.map
    ({ f i j hij with commutes' := fun x => hf i j hij x }) (AlgHom.id k k')

noncomputable def dlTensorMap
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (k' : Type w) [Field k'] [Algebra k k'] (i : ι) :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    (G i ⊗[k] k') →ₐ[k] (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k') :=
  letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
  Algebra.TensorProduct.map (dlOfAlg k G f hf i) (AlgHom.id k k')

theorem dlTensorMap_comp_dlTransAlg
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (k' : Type w) [Field k'] [Algebra k k'] {i j : ι} (hij : i ≤ j)
    (a₀ : G i ⊗[k] k') :
    dlTensorMap k G f hf k' j (dlTransAlg k G f hf k' hij a₀)
      = dlTensorMap k G f hf k' i a₀ := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))
  have key : (dlTensorMap k G f hf k' j).comp (dlTransAlg k G f hf k' hij)
      = dlTensorMap k G f hf k' i := by
    apply Algebra.TensorProduct.ext
    · ext b
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        dlTransAlg, dlTensorMap, dlOfAlg, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_mk, AlgHom.coe_id, id_eq]
      rw [Ring.DirectLimit.of_f]
    · ext c
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply,
        dlTransAlg, dlTensorMap, dlOfAlg, Algebra.TensorProduct.map_tmul,
        map_one, AlgHom.coe_id, id_eq]
  exact DFunLike.congr_fun key a₀

theorem dlTensorMap_surjective
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (k' : Type w) [Field k'] [Algebra k k']
    (a : letI := dlAlg k G (fun i j h => (f i j h : G i → G j));
         Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k') :
    ∃ (i : ι) (a₀ : G i ⊗[k] k'), dlTensorMap k G f hf k' i a₀ = a := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨Classical.arbitrary ι, 0, map_zero _⟩
  | tmul g c =>
    obtain ⟨i, b, hb⟩ := Ring.DirectLimit.exists_of g
    refine ⟨i, b ⊗ₜ c, ?_⟩
    simp only [dlTensorMap, dlOfAlg, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_mk, AlgHom.coe_id, id_eq]
    rw [hb]
  | add x y hx hy =>
    obtain ⟨i₁, a₁, ha₁⟩ := hx
    obtain ⟨i₂, a₂, ha₂⟩ := hy
    obtain ⟨i, hi₁, hi₂⟩ := directed_of (· ≤ ·) i₁ i₂
    refine ⟨i, dlTransAlg k G f hf k' hi₁ a₁ + dlTransAlg k G f hf k' hi₂ a₂, ?_⟩
    rw [map_add, dlTensorMap_comp_dlTransAlg, dlTensorMap_comp_dlTransAlg, ha₁, ha₂]

section TensorSystem

variable (k : Type u) [Field k] {ι : Type w₁} [Preorder ι]
  (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
  (f : (i j : ι) → i ≤ j → G i →+* G j)
  (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
    f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
  (k' : Type w) [Field k'] [Algebra k k']

@[simp]
theorem dlTransAlg_tmul {i j : ι} (hij : i ≤ j) (a : G i) (c : k') :
    dlTransAlg k G f hf k' hij (a ⊗ₜ c) = f i j hij a ⊗ₜ c :=
  rfl

theorem dlTransAlg_refl [DirectedSystem G (fun i j h => (f i j h : G i → G j))] (i : ι) :
    dlTransAlg k G f hf k' (le_refl i) = AlgHom.id k (G i ⊗[k] k') :=
  Algebra.TensorProduct.ext' fun a c => by
    rw [dlTransAlg_tmul, AlgHom.id_apply]
    congr 1
    exact DirectedSystem.map_self (f := fun i j h => (f i j h : G i → G j)) a

theorem dlTransAlg_comp [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    {i j l : ι} (hij : i ≤ j) (hjl : j ≤ l) :
    (dlTransAlg k G f hf k' hjl).comp (dlTransAlg k G f hf k' hij)
      = dlTransAlg k G f hf k' (hij.trans hjl) :=
  Algebra.TensorProduct.ext' fun a c => by
    rw [AlgHom.comp_apply, dlTransAlg_tmul, dlTransAlg_tmul, dlTransAlg_tmul]
    congr 1
    exact DirectedSystem.map_map (f := fun i j h => (f i j h : G i → G j)) hij hjl a

theorem dlTransAlg_directedSystem [DirectedSystem G (fun i j h => (f i j h : G i → G j))] :
    DirectedSystem (fun i => G i ⊗[k] k')
      (fun i j h => ((dlTransAlg k G f hf k' h).toRingHom : G i ⊗[k] k' → G j ⊗[k] k')) := by
  constructor
  · intro i x
    exact DFunLike.congr_fun (dlTransAlg_refl k G f hf k' i) x
  · intro _ _ _ hij hjk x
    exact DFunLike.congr_fun (dlTransAlg_comp k G f hf k' hij hjk) x

abbrev dlTensorLimit : Type _ :=
  Ring.DirectLimit (fun i => G i ⊗[k] k')
    (fun i j h => ((dlTransAlg k G f hf k' h).toRingHom : G i ⊗[k] k' → G j ⊗[k] k'))

variable [IsDirected ι (· ≤ ·)] [Nonempty ι]
  [DirectedSystem G (fun i j h => (f i j h : G i → G j))]

noncomputable def dlTensorOf (i : ι) :
    letI : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
    G i ⊗[k] k' →ₐ[k] dlTensorLimit k G f hf k' :=
  haveI := dlTransAlg_directedSystem k G f hf k'
  dlOfAlg k (fun i => G i ⊗[k] k') (fun _ _ h => (dlTransAlg k G f hf k' h).toRingHom)
    (fun _ _ h x => (dlTransAlg k G f hf k' h).commutes x) i

theorem dlTensorOf_trans {i j : ι} (hij : i ≤ j) (a : G i ⊗[k] k') :
    dlTensorOf k G f hf k' j (dlTransAlg k G f hf k' hij a) = dlTensorOf k G f hf k' i a := by
  have := dlTransAlg_directedSystem k G f hf k'
  exact Ring.DirectLimit.of_f (G := fun i => G i ⊗[k] k')
    (f := fun i j h => ((dlTransAlg k G f hf k' h).toRingHom : G i ⊗[k] k' → G j ⊗[k] k')) hij a

theorem dlTensorOf_one_tmul {i j : ι} (hij : i ≤ j) (c : k') :
    dlTensorOf k G f hf k' j (1 ⊗ₜ c) = dlTensorOf k G f hf k' i (1 ⊗ₜ c) := by
  simpa using dlTensorOf_trans k G f hf k' hij (1 ⊗ₜ c)

noncomputable def dlTensorInvLeft :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    letI : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
    Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) →ₐ[k] dlTensorLimit k G f hf k' :=
  letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
  letI : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
  { Ring.DirectLimit.lift G (fun i j h => (f i j h : G i → G j)) _
      (fun i => ((dlTensorOf k G f hf k' i).comp Algebra.TensorProduct.includeLeft).toRingHom)
      (fun _ _ hij x => by simpa using dlTensorOf_trans k G f hf k' hij (x ⊗ₜ 1)) with
    commutes' := fun x =>
      (Ring.DirectLimit.lift_of _ _ _ (Classical.arbitrary ι) _).trans
        (((dlTensorOf k G f hf k' _).comp Algebra.TensorProduct.includeLeft).commutes x) }

theorem dlTensorInvLeft_of (i : ι) (b : G i) :
    dlTensorInvLeft k G f hf k' (Ring.DirectLimit.of G (fun i j h => (f i j h : G i → G j)) i b)
      = dlTensorOf k G f hf k' i (b ⊗ₜ 1) := by
  simp [dlTensorInvLeft]

noncomputable def dlTensorInv :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    letI : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
    Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k' →ₐ[k]
      dlTensorLimit k G f hf k' :=
  letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
  letI : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
  Algebra.TensorProduct.lift (dlTensorInvLeft k G f hf k')
    ((dlTensorOf k G f hf k' (Classical.arbitrary ι)).comp Algebra.TensorProduct.includeRight)
    fun _ _ => Commute.all _ _

theorem dlTensorInv_dlTensorMap (i : ι) (a : G i ⊗[k] k') :
    dlTensorInv k G f hf k' (dlTensorMap k G f hf k' i a) = dlTensorOf k G f hf k' i a := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))
  let : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b c =>
    obtain ⟨m, him, ham⟩ := directed_of (· ≤ ·) i (Classical.arbitrary ι)
    show dlTensorInv k G f hf k'
      (Ring.DirectLimit.of G (fun i j h => (f i j h : G i → G j)) i b ⊗ₜ c) = _
    rw [dlTensorInv, Algebra.TensorProduct.lift_tmul, dlTensorInvLeft_of, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply, ← dlTensorOf_one_tmul k G f hf k' ham,
      dlTensorOf_one_tmul k G f hf k' him, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]

end TensorSystem

theorem dlTensorMap_zero_exact
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type w₂) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (k' : Type w) [Field k'] [Algebra k k'] (i : ι) (a₀ : G i ⊗[k] k')
    (h0 : dlTensorMap k G f hf k' i a₀ = 0) :
    ∃ (j : ι) (hij : i ≤ j), dlTransAlg k G f hf k' hij a₀ = 0 := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))
  let : Algebra k (dlTensorLimit k G f hf k') := dlAlg k _ _
  have := dlTransAlg_directedSystem k G f hf k'
  have h : dlTensorOf k G f hf k' i a₀ = 0 := by
    rw [← dlTensorInv_dlTensorMap, h0, map_zero]
  exact Ring.DirectLimit.of.zero_exact
    (f' := fun i j h => (dlTransAlg k G f hf k' h).toRingHom) h

theorem nontrivial_directLimit_tensorProduct
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type u) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (hG : ∀ i, Algebra.IsGeometricallyIrreducible k (G i))
    (k' : Type u) [Field k'] [Algebra k k'] :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    Nontrivial (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k') := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))

  set i₀ := Classical.arbitrary ι

  refine ⟨1, 0, fun hcontra => ?_⟩

  have h0 : dlTensorMap k G f hf k' i₀ (1 : G i₀ ⊗[k] k') = 0 := by
    rw [map_one, hcontra]

  obtain ⟨j, hij, hj⟩ := dlTensorMap_zero_exact k G f hf k' i₀ (1 : G i₀ ⊗[k] k') h0

  rw [map_one] at hj

  have := nontrivial_tensorProduct_of_isGeometricallyIrreducible (hG j) k'
  exact one_ne_zero hj

theorem nilradical_directLimit_tensorProduct_mem_or_mem
    (k : Type u) [Field k]
    {ι : Type w₁} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type u) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (hG : ∀ i, Algebra.IsGeometricallyIrreducible k (G i))
    (k' : Type u) [Field k'] [Algebra k k']
    {x y : letI := dlAlg k G (fun i j h => (f i j h : G i → G j));
           Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k'}
    (hxy : letI := dlAlg k G (fun i j h => (f i j h : G i → G j));
           x * y ∈ nilradical (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k')) :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j));
    x ∈ nilradical (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k')
      ∨ y ∈ nilradical (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j)) ⊗[k] k') := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))

  obtain ⟨i₁, x₀, hx₀⟩ := dlTensorMap_surjective k G f hf k' x
  obtain ⟨i₂, y₀', hy₀'⟩ := dlTensorMap_surjective k G f hf k' y

  obtain ⟨i, hi₁, hi₂⟩ := directed_of (· ≤ ·) i₁ i₂
  set X₀ : G i ⊗[k] k' := dlTransAlg k G f hf k' hi₁ x₀ with hX₀def
  set Y₀ : G i ⊗[k] k' := dlTransAlg k G f hf k' hi₂ y₀' with hY₀def
  have hx : dlTensorMap k G f hf k' i X₀ = x := by
    rw [hX₀def, dlTensorMap_comp_dlTransAlg, hx₀]
  have hy : dlTensorMap k G f hf k' i Y₀ = y := by
    rw [hY₀def, dlTensorMap_comp_dlTransAlg, hy₀']

  rw [mem_nilradical] at hxy
  obtain ⟨n, hn⟩ := hxy
  have hφ0 : dlTensorMap k G f hf k' i ((X₀ * Y₀) ^ n) = 0 := by
    rw [map_pow, map_mul, hx, hy, hn]

  obtain ⟨j, hij, hj⟩ := dlTensorMap_zero_exact k G f hf k' i ((X₀ * Y₀) ^ n) hφ0
  set x₁ : G j ⊗[k] k' := dlTransAlg k G f hf k' hij X₀ with hx₁def
  set y₁ : G j ⊗[k] k' := dlTransAlg k G f hf k' hij Y₀ with hy₁def
  have hxy1 : x₁ * y₁ ∈ nilradical (G j ⊗[k] k') := by
    rw [mem_nilradical]
    refine ⟨n, ?_⟩
    rw [hx₁def, hy₁def, ← map_mul, ← map_pow, hj]

  have hirr := nilradical_tensorProduct_isPrime_of_isGeometricallyIrreducible (hG j) k'

  have hφjx : dlTensorMap k G f hf k' j x₁ = x := by
    rw [hx₁def, dlTensorMap_comp_dlTransAlg, hx]
  have hφjy : dlTensorMap k G f hf k' j y₁ = y := by
    rw [hy₁def, dlTensorMap_comp_dlTransAlg, hy]
  exact (hirr.mem_or_mem hxy1).imp
    (fun h => hφjx ▸ IsNilpotent.map h (dlTensorMap k G f hf k' j))
    (fun h => hφjy ▸ IsNilpotent.map h (dlTensorMap k G f hf k' j))

theorem isGeometricallyIrreducible_directLimit
    (k : Type u) [Field k]
    {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (G : ι → Type u) [∀ i, CommRing (G i)] [∀ i, Algebra k (G i)]
    (f : (i j : ι) → i ≤ j → G i →+* G j)
    (hf : ∀ (i j : ι) (h : i ≤ j) (x : k),
      f i j h (algebraMap k (G i) x) = algebraMap k (G j) x)
    [DirectedSystem G (fun i j h => (f i j h : G i → G j))]
    (hG : ∀ i, Algebra.IsGeometricallyIrreducible k (G i)) :
    letI := dlAlg k G (fun i j h => (f i j h : G i → G j))
    Algebra.IsGeometricallyIrreducible k
      (Ring.DirectLimit G (fun i j h => (f i j h : G i → G j))) := by
  let := dlAlg k G (fun i j h => (f i j h : G i → G j))
  exact isGeometricallyIrreducible_of_nilradical_mem_or_mem k _
    (nontrivial_directLimit_tensorProduct k G f hf hG)
    (nilradical_directLimit_tensorProduct_mem_or_mem k G f hf hG)
end
end PortModule8

-- Source: StacksFrontier/RingTheory/GeometricallyIrreducible/Tower.lean
section PortModule9
section

universe u

namespace Stacks.Irreducibility.TowerTransitivity

open AlgebraicGeometry CategoryTheory CommRingCat

private theorem specMap_algebraMap_eq_comp (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    Spec.map (ofHom (algebraMap R B)) =
      Spec.map (ofHom (algebraMap A B)) ≫ Spec.map (ofHom (algebraMap R A)) := by
  rw [IsScalarTower.algebraMap_eq R A B, ofHom_comp, Spec.map_comp]

theorem solution (k K S : Type u) [Field k] [Field K] [CommRing S] [Algebra k K]
    [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    [Algebra.IsGeometricallyIrreducible k K] [Algebra.IsGeometricallyIrreducible K S] :
    Algebra.IsGeometricallyIrreducible k S := by
  rw [Algebra.IsGeometricallyIrreducible, specMap_algebraMap_eq_comp k K S]
  exact GeometricallyIrreducible.comp _ _

end Stacks.Irreducibility.TowerTransitivity

section

theorem Algebra.IsGeometricallyIrreducible.trans (k K S : Type u) [Field k] [Field K]
    [CommRing S] [Algebra k K] [Algebra K S] [Algebra k S] [IsScalarTower k K S]
    [Algebra.IsGeometricallyIrreducible k K] [Algebra.IsGeometricallyIrreducible K S] :
    Algebra.IsGeometricallyIrreducible k S :=
  Stacks.Irreducibility.TowerTransitivity.solution k K S

end

namespace Stacks.Irreducibility.TrivialAlgClosure

open Polynomial TensorProduct

section Polynomials

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem exists_monic_map_eq_of_monic_of_dvd_map (h : algebraicClosure k K = ⊥) {p : k[X]}
    (hp : p.Monic) {q : K[X]} (hq : q.Monic) (hdvd : q ∣ p.map (algebraMap k K)) :
    ∃ q₀ : k[X], q₀.Monic ∧ q₀.map (algebraMap k K) = q := by
  have hlifts : q ∈ lifts (algebraMap k K) := (lifts_iff_coeff_lifts q).mpr fun n =>
    IntermediateField.mem_bot.mp (h ▸ mem_algebraicClosure_iff.mpr
      (Polynomial.isIntegral_coeff_of_dvd p q hp hq hdvd n).isAlgebraic)
  obtain ⟨q₀, hmap, -, hmonic⟩ := lifts_and_degree_eq_and_monic hlifts hq
  exact ⟨q₀, hmonic, hmap⟩

private theorem irreducible_map_of_algebraicClosure_eq_bot (h : algebraicClosure k K = ⊥)
    {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) :
    Irreducible (p.map (algebraMap k K)) := by
  have hinj := Polynomial.map_injective (algebraMap k K) (algebraMap k K).injective
  rw [Polynomial.irreducible_of_monic (hp.map _)
    fun h1 => hirr.ne_one (hinj (by rw [h1, Polynomial.map_one]))]
  intro a b ha hb hab
  obtain ⟨A, hA, hAa⟩ := exists_monic_map_eq_of_monic_of_dvd_map h hp ha (Dvd.intro _ hab)
  obtain ⟨B, hB, hBb⟩ := exists_monic_map_eq_of_monic_of_dvd_map h hp hb (Dvd.intro_left _ hab)
  have hABp : A * B = p := hinj (by rw [Polynomial.map_mul, hAa, hBb, hab])
  exact ((Polynomial.irreducible_of_monic hp hirr.ne_one).mp hirr A B hA hB hABp).imp
    (fun h1 => by rw [← hAa, h1, Polynomial.map_one])
    (fun h1 => by rw [← hBb, h1, Polynomial.map_one])

end Polynomials

private theorem isDomain_tensorProduct_of_irreducible_map {k K k' : Type*} [Field k] [Field K]
    [Algebra k K] [Field k'] [Algebra k k'] {α : k'} (hα : Algebra.adjoin k {α} = ⊤)
    (hirr : Irreducible ((minpoly k α).map (algebraMap k K))) : IsDomain (K ⊗[k] k') := by
  have : Fact (Irreducible ((minpoly k α).map (algebraMap k K))) := ⟨hirr⟩
  have haeval : aeval ((1 : K) ⊗ₜ[k] α) ((minpoly k α).map (algebraMap k K)) = 0 := by
    rw [aeval_map_algebraMap K, ← Algebra.TensorProduct.includeRight_apply, aeval_algHom_apply,
      minpoly.aeval, map_zero]
  set ψ := AdjoinRoot.liftAlgHom ((minpoly k α).map (algebraMap k K))
    (Algebra.ofId K (K ⊗[k] k')) (1 ⊗ₜ[k] α) (by simpa [aeval_def] using haeval) with hψ
  have hgen : Algebra.adjoin K {(1 : K) ⊗ₜ[k] α} = ⊤ := by
    simpa using Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K) {α} hα
  have hsurj : Function.Surjective ψ := (AlgHom.range_eq_top ψ).mp <| top_le_iff.mp <| hgen ▸
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨AdjoinRoot.root _, by simp [hψ]⟩)
  have e : AdjoinRoot ((minpoly k α).map (algebraMap k K)) ≃ₐ[K] K ⊗[k] k' :=
    AlgEquiv.ofBijective ψ ⟨ψ.toRingHom.injective, hsurj⟩
  exact e.symm.toRingEquiv.injective.isDomain

theorem solution (k K : Type u) [Field k] [Field K] [Algebra k K]
    (h : algebraicClosure k K = ⊥) : Algebra.IsGeometricallyIrreducible k K := by
  refine ((AlgebraicGeometry.geometricallyIrreducible_tfae k K (SeparableClosure k)
    (AlgebraicClosure k)).out 1 4).mp ?_
  intro k' _ _ _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k k'
  have hint : IsIntegral k α := IsIntegral.of_finite k α
  have : IsDomain (K ⊗[k] k') := isDomain_tensorProduct_of_irreducible_map
    (by rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hα,
      IntermediateField.top_toSubalgebra])
    (irreducible_map_of_algebraicClosure_eq_bot h (minpoly.monic hint) (minpoly.irreducible hint))
  infer_instance

end Stacks.Irreducibility.TrivialAlgClosure

theorem Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot (k K : Type u)
    [Field k] [Field K] [Algebra k K] (h : algebraicClosure k K = ⊥) :
    Algebra.IsGeometricallyIrreducible k K :=
  Stacks.Irreducibility.TrivialAlgClosure.solution k K h

namespace Stacks.Irreducibility.TrivialSepClosure

open AlgebraicGeometry CommRingCat

open scoped IntermediateField TensorProduct

theorem irreducibleSpace_primeSpectrum_of_injective {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) (hf : Function.Injective f)
    (h : IrreducibleSpace (PrimeSpectrum B)) : IrreducibleSpace (PrimeSpectrum A) :=
  PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
    (SeparableCriteria.isPrime_nilradical_of_injective f hf
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp h))

private theorem irreducibleSpace_primeSpectrum_tensorProduct_comm {k : Type*} (A B : Type*)
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (h : IrreducibleSpace (PrimeSpectrum (B ⊗[k] A))) :
    IrreducibleSpace (PrimeSpectrum (A ⊗[k] B)) :=
  irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.comm k A B).toRingHom (AlgEquiv.injective _) h

theorem isGeometricallyIrreducible_of_injective {k A B : Type u} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra.IsGeometricallyIrreducible k B]
    (f : A →ₐ[k] B) (hf : Function.Injective f) : Algebra.IsGeometricallyIrreducible k A := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro F _ _
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := F) f.toLinearMap hf
  have heq : ((Algebra.TensorProduct.map f (AlgHom.id k F)).toLinearMap :
      (A ⊗[k] F) →ₗ[k] (B ⊗[k] F)) = LinearMap.rTensor F f.toLinearMap := by
    ext x y; simp
  rw [← heq] at hinj
  exact irreducibleSpace_primeSpectrum_of_injective
    (Algebra.TensorProduct.map f (AlgHom.id k F)).toRingHom hinj
    ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct k B).mp
      ‹_› F)

private theorem finrank_eq_one_of_irreducibleSpace (k L : Type u) [Field k] [Field L]
    [Algebra k L] [Algebra.IsSeparable k L] [FiniteDimensional k L]
    (h : IrreducibleSpace (PrimeSpectrum (L ⊗[k] AlgebraicClosure k))) :
    Module.finrank k L = 1 := by
  have : Algebra.FormallyEtale k L := .of_isSeparable k L
  have hred : IsReduced (AlgebraicClosure k ⊗[k] L) :=
    Algebra.FormallyUnramified.isReduced_of_field (AlgebraicClosure k) _
  have hirr : IrreducibleSpace (PrimeSpectrum (AlgebraicClosure k ⊗[k] L)) :=
    irreducibleSpace_primeSpectrum_tensorProduct_comm _ _ h
  have hbot : (⊥ : Ideal (AlgebraicClosure k ⊗[k] L)).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hred]
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hirr
  have : IsDomain (AlgebraicClosure k ⊗[k] L) := .of_bot_isPrime _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := AlgebraicClosure k) (K := AlgebraicClosure k ⊗[k] L)
  rw [← Module.finrank_baseChange (R := AlgebraicClosure k) (S := k) (M' := L)]
  simpa using (AlgEquiv.ofBijective (Algebra.ofId (AlgebraicClosure k)
    (AlgebraicClosure k ⊗[k] L)) hb).toLinearEquiv.finrank_eq.symm

private theorem isGeometricallyIrreducible_of_isPurelyInseparable (k L : Type u) [Field k]
    [Field L] [Algebra k L] [IsPurelyInseparable k L] :
    Algebra.IsGeometricallyIrreducible k L := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  intro F _ _
  exact irreducibleSpace_primeSpectrum_tensorProduct_comm _ _
    ((Homeomorph.irreducibleSpace_iff
      ((PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k L F).homeomorph _)).mpr
      inferInstance)

private theorem isPurelyInseparable_of_separableClosure_eq_bot {k K : Type u} [Field k] [Field K]
    [Algebra k K] (h : separableClosure k K = ⊥) (L : IntermediateField k K)
    [Algebra.IsAlgebraic k L] : IsPurelyInseparable k ↥L := by
  rw [isPurelyInseparable_iff]
  intro x
  refine ⟨Algebra.IsIntegral.isIntegral x, fun hx => ?_⟩
  have hmem : (x : K) ∈ (⊥ : IntermediateField k K) := by
    rw [← h]
    exact mem_separableClosure_iff.mpr (by rwa [IsSeparable, ← IntermediateField.minpoly_eq])
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hmem
  exact ⟨y, Subtype.ext hy⟩

theorem solution (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    separableClosure k K = ⊥ ↔ GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) := by
  constructor
  · intro h
    have := isPurelyInseparable_of_separableClosure_eq_bot h (algebraicClosure k K)
    have h1 : Algebra.IsGeometricallyIrreducible k ↥(algebraicClosure k K) :=
      isGeometricallyIrreducible_of_isPurelyInseparable k _
    have h2 : Algebra.IsGeometricallyIrreducible ↥(algebraicClosure k K) K :=
      Algebra.IsGeometricallyIrreducible.of_algebraicClosure_eq_bot _ K
        (algebraicClosure.algebraicClosure_eq_bot k K)
    exact Algebra.IsGeometricallyIrreducible.trans k ↥(algebraicClosure k K) K
  · intro h
    rw [eq_bot_iff, SetLike.le_def]
    intro α hα
    have hsep : IsSeparable k α := mem_separableClosure_iff.mp hα
    have : FiniteDimensional k ↥k⟮α⟯ :=
      IntermediateField.adjoin.finiteDimensional hsep.isIntegral
    have : Algebra.IsSeparable k ↥k⟮α⟯ :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k K).mpr hsep
    have : Algebra.IsGeometricallyIrreducible k ↥k⟮α⟯ :=
      isGeometricallyIrreducible_of_injective (B := K) k⟮α⟯.val Subtype.val_injective
    rw [← IntermediateField.adjoin_simple_eq_bot_iff]
    refine IntermediateField.finrank_eq_one_iff.mp
      (finrank_eq_one_of_irreducibleSpace k _ ?_)
    exact (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct
      k ↥k⟮α⟯).mp ‹_› (AlgebraicClosure k)

end Stacks.Irreducibility.TrivialSepClosure

open AlgebraicGeometry CommRingCat

theorem separableClosure.eq_bot_iff_geometricallyIrreducible (k K : Type u) [Field k]
    [Field K] [Algebra k K] :
    separableClosure k K = ⊥ ↔ GeometricallyIrreducible (Spec.map (ofHom (algebraMap k K))) :=
  Stacks.Irreducibility.TrivialSepClosure.solution k K

end
end PortModule9

-- Source: StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Bertini.lean
section PortModule10
section

namespace Algebra

universe u

noncomputable local instance : type_of% @Polynomial.algebra := @Polynomial.algebra
open scoped RatFunc

private theorem linearCombination_delta_transcendental
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
    (n : ℕ) (x : Fin n → Ω) (ξ δ : Ω)
    (hind : AlgebraicIndependent k
      (Sum.elim x (Bool.rec ξ δ))) :
    Transcendental (Algebra.adjoin k (Set.range x ∪ {ξ})) δ := by
  let y : Fin n ⊕ Bool → Ω := Sum.elim x (Bool.rec ξ δ)
  have ht := hind.transcendental_adjoin
    (s := Set.range Sum.inl ∪ {Sum.inr false}) (i := Sum.inr true) (by simp)
  have him : y '' (Set.range Sum.inl ∪ {Sum.inr false}) = Set.range x ∪ {ξ} := by
    ext z; simp [y, eq_comm]
  rwa [him] at ht

private noncomputable def translatePolynomial
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i +
    MvPolynomial.C (algebraMap k K (a * c i)))

private theorem translatePolynomial_comp
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    (translatePolynomial k K n c a).comp
        (translatePolynomial k K n c (-a)) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp [translatePolynomial]

private noncomputable def translatePolynomialEquiv
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K := by
  let f := translatePolynomial k K n c a
  have hleft (z : MvPolynomial (Fin n) K) :
      translatePolynomial k K n c (-a) (translatePolynomial k K n c a z) = z := by
    simpa [neg_neg, AlgHom.comp_apply] using
      congrArg (fun h : MvPolynomial (Fin n) K →ₐ[K] _ => h z)
        (translatePolynomial_comp k K n c (-a))
  have hright (z : MvPolynomial (Fin n) K) :
      translatePolynomial k K n c a (translatePolynomial k K n c (-a) z) = z := by
    simpa [AlgHom.comp_apply] using
      congrArg (fun h : MvPolynomial (Fin n) K →ₐ[K] _ => h z)
        (translatePolynomial_comp k K n c a)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      rw [← hleft x, ← hleft y, h]
    · intro y
      exact ⟨translatePolynomial k K n c (-a) y, hright y⟩
  exact AlgEquiv.ofBijective f hf

private noncomputable def translateFractionRing
    (k K : Type u) [Field k] [Field K] [Algebra k K]
    (n : ℕ) (c : Fin n → k) (a : k) :
    FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K]
      FractionRing (MvPolynomial (Fin n) K) :=
  IsFractionRing.algEquivOfAlgEquiv (translatePolynomialEquiv k K n c a)

private noncomputable def translateField
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω) (c : Fin n → k)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x) (a : k) : Ω ≃ₐ[K] Ω := by
  let e : FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] Ω :=
    hx.aevalEquivField.trans ((IntermediateField.equivOfEq hgen).trans
      IntermediateField.topEquiv)
  exact e.symm.trans ((translateFractionRing k K n c a).trans e)

private theorem translateField_apply
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω) (c : Fin n → k)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x) (a : k) (i : Fin n) :
    translateField k K Ω n x c hgen hx a (x i) =
      x i + algebraMap k Ω (a * c i) := by
  let e : FractionRing (MvPolynomial (Fin n) K) ≃ₐ[K] Ω :=
    hx.aevalEquivField.trans ((IntermediateField.equivOfEq hgen).trans
      IntermediateField.topEquiv)
  have he : e (algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (MvPolynomial.X i)) = x i := by
    simp [e]
  have he' : e.symm (x i) = algebraMap (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (MvPolynomial.X i) :=
    e.injective (by simpa using he.symm)
  show e ((translateFractionRing k K n c a) (e.symm (x i))) = _
  rw [he', translateFractionRing, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  simp [translatePolynomialEquiv, e, translatePolynomial]
  simp only [IsScalarTower.algebraMap_apply k K Ω a,
    IsScalarTower.algebraMap_apply k K Ω (c i)]

private theorem translateField_apply_linearCombination
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω) (g : Fin n → K) (c : Fin n → k)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x) (a : k) :
    translateField k K Ω n x c hgen hx a
        (∑ i, algebraMap K Ω (g i) * x i) =
      (∑ i, algebraMap K Ω (g i) * x i) +
        algebraMap k Ω a *
          ∑ i, algebraMap K Ω (algebraMap k K (c i) * g i) := by
  simp_rw [map_sum, map_mul, AlgEquiv.commutes, translateField_apply, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, IsScalarTower.algebraMap_apply k K Ω (c i)]
  ring

private theorem fg_top_of_fg_subfield
    (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω]
    (L : IntermediateField k Ω) (hfg : (⊤ : IntermediateField k Ω).FG) :
    (⊤ : IntermediateField L Ω).FG := by
  have : Algebra.EssFiniteType k Ω := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType L Ω := Algebra.EssFiniteType.of_comp k L Ω
  exact IntermediateField.fg_top L Ω

private theorem fg_top_adjoin_variables
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (x : Fin n → Ω)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hfg : (⊤ : IntermediateField k K).FG) :
    (⊤ : IntermediateField k Ω).FG := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  have hfgΩ : (⊤ : IntermediateField K Ω).FG := by
    rw [← hgen]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range x)
  have : Algebra.EssFiniteType K Ω := IntermediateField.fg_top_iff.mp hfgΩ
  have : Algebra.EssFiniteType k Ω := Algebra.EssFiniteType.comp k K Ω
  exact IntermediateField.fg_top k Ω

private theorem mem_range_of_isSeparable
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (h : Algebra.IsGeometricallyIrreducible F E) {z : E} (hz : IsSeparable F z) :
    z ∈ Set.range (algebraMap F E) := by
  have hz' : z ∈ separableClosure F E := hz
  rwa [(separableClosure.eq_bot_iff_geometricallyIrreducible F E).mpr h] at hz'

private theorem comp_symm_eq_of_comp_eq
    {F E F' E' : Type*} [Field F] [Field E] [Field F'] [Field E']
    [Algebra F E] [Algebra F' E']
    (f : F ≃+* F') (g : E ≃+* E')
    (hcomm : (algebraMap F' E').comp f = g.toRingHom.comp (algebraMap F E)) :
    (algebraMap F E).comp f.symm = g.symm.toRingHom.comp (algebraMap F' E') := by
  ext a
  apply g.injective
  simpa using (RingHom.congr_fun hcomm (f.symm a)).symm

private theorem isGeometricallyIrreducible_of_equiv
    {F E F' E' : Type u} [Field F] [Field E] [Field F'] [Field E']
    [Algebra F E] [Algebra F' E']
    (f : F ≃+* F') (g : E ≃+* E')
    (hcomm : (algebraMap F' E').comp f = g.toRingHom.comp (algebraMap F E))
    (h : Algebra.IsGeometricallyIrreducible F E) :
    Algebra.IsGeometricallyIrreducible F' E' := by
  refine (separableClosure.eq_bot_iff_geometricallyIrreducible F' E').mp
    (le_antisymm (fun z hz ↦ ?_) bot_le)
  have hz' := _root_.IsSeparable.of_equiv_equiv f.symm g.symm
    (comp_symm_eq_of_comp_eq f g hcomm) hz
  obtain ⟨a, ha⟩ := mem_range_of_isSeparable h hz'
  exact ⟨f a, by simpa [ha] using RingHom.congr_fun hcomm a⟩

private theorem exists_adjoin_eq_of_isSeparable
    {F E I : Type u} [Field F] [Field E] [Algebra F E] [Infinite I]
    (hfg : (⊤ : IntermediateField F E).FG)
    (z : I → E) (hz : ∀ i, IsSeparable F (z i)) :
    ∃ i j, i ≠ j ∧ IntermediateField.adjoin F {z i} =
      IntermediateField.adjoin F {z j} := by
  have : Module.Finite F (separableClosure F E) := part2 F E hfg
  have : Finite (IntermediateField F (separableClosure F E)) :=
    Field.finite_intermediateField_of_exists_primitive_element F _
      (Field.exists_primitive_element F _)
  let f (i : I) : IntermediateField F (separableClosure F E) :=
    IntermediateField.adjoin F {⟨z i, hz i⟩}
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine ⟨i, j, hne, ?_⟩
  simpa [f, IntermediateField.adjoin_map] using congrArg
    (fun L : IntermediateField F (separableClosure F E) ↦ L.map (separableClosure F E).val) hij

private theorem isSeparable_of_le
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    {L M : IntermediateField F E} (hLM : L ≤ M) {z : E}
    (hz : IsSeparable L z) : IsSeparable M z := by
  let : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  have : IsScalarTower L M E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact hz.tower_top M

set_option maxHeartbeats 1000000 in
private theorem mem_adjoin_of_isSeparable_of_transcendental
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) (hL : Algebra.IsGeometricallyIrreducible F L)
    {t z : E} (ht : Transcendental L t)
    (hz : IsSeparable (IntermediateField.adjoin F {t}) z)
    (hzL : z ∈ IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (Set.range (algebraMap L E))) :
    z ∈ IntermediateField.adjoin F {t} := by
  let A := IntermediateField.adjoin F {t}
  let M := IntermediateField.adjoin A (Set.range (algebraMap L E))
  haveI : Algebra.IsGeometricallyIrreducible F L := hL
  have hM : Algebra.IsGeometricallyIrreducible A M :=
    AlgebraicGeometry.geometricallyIrreducible_specMap_adjoin_of_transcendental
      (M := F) (L := L) (K := E) ht
  let z' : M := ⟨z, hzL⟩
  have hz' : IsSeparable A z' := by
    change (minpoly A z').Separable
    rw [IntermediateField.minpoly_eq]
    exact hz
  obtain ⟨a, ha⟩ := mem_range_of_isSeparable (F := A) (E := M) hM hz'
  have ha' : (a : E) = z := congrArg (fun q : M ↦ (q : E)) ha
  exact ha' ▸ a.property

private theorem self_mem_adjoin_adjoin {F E : Type u} [Field F] [Field E] [Algebra F E]
    (t : E) (s : Set E) : t ∈ IntermediateField.adjoin (IntermediateField.adjoin F {t}) s :=
  (IntermediateField.adjoin (IntermediateField.adjoin F {t}) s).algebraMap_mem
    ⟨t, IntermediateField.mem_adjoin_simple_self F t⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem exists_mem_adjoin_of_separable_family
    {F E I : Type u} [Field F] [Field E] [Algebra F E] [Infinite I]
    (hE : Algebra.IsGeometricallyIrreducible F E)
    (S : IntermediateField F E) (hfg : (⊤ : IntermediateField S E).FG)
    (t z : I → E) (ht : ∀ i, t i ∈ S)
    (hgen : ∀ i j, i ≠ j → IntermediateField.adjoin F {t i, t j} = S)
    (hind : ∀ i j, i ≠ j → Transcendental (IntermediateField.adjoin F {t i}) (t j))
    (hz : ∀ i, IsSeparable (IntermediateField.adjoin F {t i}) (z i)) :
    ∃ j, z j ∈ IntermediateField.adjoin F {t j} := by
  have hzS (i : I) : IsSeparable S (z i) :=
    isSeparable_of_le (IntermediateField.adjoin_simple_le_iff.mpr (ht i)) (hz i)
  obtain ⟨i, j, hij, heq⟩ := exists_adjoin_eq_of_isSeparable hfg z hzS
  let A := IntermediateField.adjoin F {t i}
  let U := IntermediateField.adjoin A {z i}
  let L : IntermediateField F E := U.restrictScalars F
  have hL : Algebra.IsGeometricallyIrreducible F L :=
    isGeometricallyIrreducible_of_subalgebra F E hE L.toSubalgebra
  have : Algebra.IsAlgebraic A U :=
    IntermediateField.isAlgebraic_adjoin_simple (hz i).isIntegral
  have : IsScalarTower A U E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hjU : Transcendental U (t j) :=
    (Algebra.IsAlgebraic.transcendental_iff A U).mp (hind i j hij)
  have hj : Transcendental L (t j) := hjU
  refine ⟨j, mem_adjoin_of_isSeparable_of_transcendental L hL hj (hz j) ?_⟩
  let M := IntermediateField.adjoin (IntermediateField.adjoin F {t j})
    (Set.range (algebraMap L E))
  have hLi : z i ∈ L := IntermediateField.subset_adjoin A {z i} (by simp)
  have hti : t i ∈ L := by
    show algebraMap A E ⟨t i, IntermediateField.mem_adjoin_simple_self F (t i)⟩ ∈ U
    exact U.algebraMap_mem _
  have hLM : L.toSubfield ≤ M.toSubfield := fun a ha ↦
    IntermediateField.subset_adjoin _ _ ⟨⟨a, ha⟩, rfl⟩
  have htj : t j ∈ M := self_mem_adjoin_adjoin (t j) _
  have hSM : S.toSubfield ≤ M.toSubfield := by
    rw [← hgen i j hij]
    apply IntermediateField.adjoin_le_subfield
    · rintro a ⟨b, rfl⟩
      exact hLM (L.algebraMap_mem b)
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact hLM hti
      · exact Set.mem_singleton_iff.mp ha ▸ htj
  have hsup : (IntermediateField.adjoin S {z i}).toSubfield ≤ M.toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro a ⟨b, rfl⟩
      exact hSM b.property
    · intro a ha
      exact Set.mem_singleton_iff.mp ha ▸ hLM hLi
  apply hsup
  rw [heq]
  exact IntermediateField.mem_adjoin_simple_self S (z j)

private def subfieldRingEquivOfMemIff
    {F F' E E' : Type u} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E']
    (L : IntermediateField F E) (M : IntermediateField F' E')
    (e : E ≃+* E') (he : ∀ z, z ∈ L ↔ e z ∈ M) : L ≃+* M where
  toFun z := ⟨e z, (he z).mp z.property⟩
  invFun z := ⟨e.symm z, (he _).mpr (by simp)⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z)
  right_inv z := Subtype.ext (e.apply_symm_apply z)
  map_mul' z w := Subtype.ext (map_mul e (z : E) (w : E))
  map_add' z w := Subtype.ext (map_add e (z : E) (w : E))

private theorem map_adjoin_of_translate
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    {ι : Type*} (x : ι → E) (d : ι → F) (e : E ≃ₐ[F] E)
    (he : ∀ i, e (x i) = x i + algebraMap F E (d i)) :
    (IntermediateField.adjoin F (Set.range x)).map e.toAlgHom =
      IntermediateField.adjoin F (Set.range x) := by
  let B := IntermediateField.adjoin F (Set.range x)
  apply le_antisymm
  · rw [IntermediateField.adjoin_map]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [AlgEquiv.coe_toAlgHom, he]
    exact B.add_mem (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩) (B.algebraMap_mem _)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have hx : e (x i) ∈ B.map e.toAlgHom :=
      ⟨x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩, rfl⟩
    simpa [he] using (B.map e.toAlgHom).sub_mem hx ((B.map e.toAlgHom).algebraMap_mem (d i))

private theorem mem_adjoin_map_iff
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField F E) (e : E ≃ₐ[F] E)
    (hB : B.map e.toAlgHom = B) (t z : E) :
    z ∈ IntermediateField.adjoin B {t} ↔ e z ∈ IntermediateField.adjoin B {e t} := by
  have h : ((IntermediateField.adjoin B {t}).restrictScalars F).map e.toAlgHom =
      (IntermediateField.adjoin B {e t}).restrictScalars F := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.map_sup, hB,
      IntermediateField.adjoin_map]
    simp
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have : e z ∈ ((IntermediateField.adjoin B {t}).restrictScalars F).map e.toAlgHom :=
      ⟨z, hz, rfl⟩
    rwa [h] at this
  · obtain ⟨w, hw, hew⟩ :
        e z ∈ ((IntermediateField.adjoin B {t}).restrictScalars F).map e.toAlgHom := by
      rwa [h]
    exact e.injective hew ▸ hw

private theorem transcendental_map_adjoin
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField F E) (e : E ≃ₐ[F] E)
    (hB : B.map e.toAlgHom = B) {t z : E}
    (hz : Transcendental (IntermediateField.adjoin B {t}) z) :
    Transcendental (IntermediateField.adjoin B {e t}) (e z) := by
  let f := subfieldRingEquivOfMemIff (IntermediateField.adjoin B {t})
    (IntermediateField.adjoin B {e t}) e.toRingEquiv (mem_adjoin_map_iff B e hB t)
  intro ha
  apply hz
  have hc : (algebraMap (IntermediateField.adjoin B {t}) E).comp f.symm =
      e.symm.toRingHom.comp (algebraMap (IntermediateField.adjoin B {e t}) E) := rfl
  simpa using ha.ringHom_of_comp_eq f.symm e.symm f.symm.injective hc

private theorem isSeparable_map_adjoin
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField F E) (e : E ≃ₐ[F] E)
    (hB : B.map e.toAlgHom = B) {t z : E}
    (hz : IsSeparable (IntermediateField.adjoin B {t}) z) :
    IsSeparable (IntermediateField.adjoin B {e t}) (e z) := by
  let f := subfieldRingEquivOfMemIff (IntermediateField.adjoin B {t})
    (IntermediateField.adjoin B {e t}) e.toRingEquiv (mem_adjoin_map_iff B e hB t)
  exact _root_.IsSeparable.of_equiv_equiv f e.toRingEquiv rfl hz

private theorem adjoin_pair_affine
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    (x y : E) (a b : F) (hab : a ≠ b) :
    IntermediateField.adjoin F
      {x + algebraMap F E a * y, x + algebraMap F E b * y} =
      IntermediateField.adjoin F {x, y} := by
  let L := IntermediateField.adjoin F {x + algebraMap F E a * y, x + algebraMap F E b * y}
  let M := IntermediateField.adjoin F {x, y}
  have hx : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
  have hy : y ∈ M := IntermediateField.subset_adjoin F _ (by simp)
  have ha : x + algebraMap F E a * y ∈ L := IntermediateField.subset_adjoin F _ (by simp)
  have hb : x + algebraMap F E b * y ∈ L := IntermediateField.subset_adjoin F _ (by simp)
  have hn : algebraMap F E b - algebraMap F E a ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hab ((algebraMap F E).injective h).symm
  have hyL : y ∈ L := by
    have heq : (x + algebraMap F E b * y - (x + algebraMap F E a * y)) /
        (algebraMap F E b - algebraMap F E a) = y := by
      apply (div_eq_iff hn).mpr
      ring
    rw [← heq]
    exact L.div_mem (L.sub_mem hb ha) (L.sub_mem (L.algebraMap_mem _) (L.algebraMap_mem _))
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl) <;> exact M.add_mem hx (M.mul_mem (M.algebraMap_mem _) hy)
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl)
    · simpa using L.sub_mem ha (L.mul_mem (L.algebraMap_mem a) hyL)
    · exact hyL

private theorem transcendental_add_mul
    {F E : Type u} [Field F] [Field E] [Algebra F E]
    {x y : E} (hx : IsAlgebraic F x) (hy : Transcendental F y)
    {a : F} (ha : a ≠ 0) : Transcendental F (x + algebraMap F E a * y) := by
  intro h
  apply hy
  have h' := (h.sub hx).mul (isAlgebraic_algebraMap (R := F) a⁻¹)
  have hn : algebraMap F E a ≠ 0 := (map_ne_zero (algebraMap F E)).mpr ha
  have heq : (x + algebraMap F E a * y - x) / algebraMap F E a = y := by
    apply (div_eq_iff hn).mpr
    ring
  rwa [map_inv₀, ← div_eq_mul_inv, heq] at h'

private theorem isGeometricallyIrreducible_adjoin_of_translations
    {k E : Type u} [Field k] [Field E] [Algebra k E] [Infinite k]
    (B : IntermediateField k E)
    (hE : Algebra.IsGeometricallyIrreducible B E)
    (hfg : (⊤ : IntermediateField B E).FG)
    (ξ δ : E) (htrans : Transcendental (IntermediateField.adjoin B {ξ}) δ)
    (σ : k → E ≃ₐ[k] E)
    (hB : ∀ a, B.map (σ a).toAlgHom = B)
    (hξ : ∀ a, σ a ξ = ξ + algebraMap k E a * δ)
    (hδ : ∀ a, σ a δ = δ) :
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin B {ξ}) E := by
  refine (separableClosure.eq_bot_iff_geometricallyIrreducible _ E).mp
    (le_antisymm (fun θ hθ ↦ ?_) bot_le)
  let t (a : k) : E := ξ + algebraMap k E a * δ
  let S := IntermediateField.adjoin B {ξ, δ}
  have ht (a : k) : t a ∈ S := by
    apply S.add_mem (IntermediateField.subset_adjoin B _ (by simp))
    apply S.mul_mem _ (IntermediateField.subset_adjoin B _ (by simp))
    exact S.algebraMap_mem (algebraMap k B a)
  have hgen (a b : k) (hab : a ≠ b) : IntermediateField.adjoin B {t a, t b} = S := by
    simpa only [t, ← IsScalarTower.algebraMap_apply k B E] using
      adjoin_pair_affine (F := B) ξ δ (algebraMap k B a) (algebraMap k B b)
        fun h ↦ hab ((algebraMap k B).injective h)
  have hind (a b : k) (hab : a ≠ b) :
      Transcendental (IntermediateField.adjoin B {t a}) (t b) := by
    have hδa : Transcendental (IntermediateField.adjoin B {t a}) δ := by
      have h := transcendental_map_adjoin B (σ a) (hB a) htrans
      rwa [hξ a, hδ a] at h
    let A := IntermediateField.adjoin B {t a}
    have : IsScalarTower k A E := IsScalarTower.of_algebraMap_eq fun r ↦
      IsScalarTower.algebraMap_apply k B E r
    have hx : IsAlgebraic A (t a) :=
      isAlgebraic_algebraMap (R := A)
        ⟨t a, IntermediateField.mem_adjoin_simple_self B (t a)⟩
    have h := transcendental_add_mul hx hδa
      (a := algebraMap k A (b - a)) ((map_ne_zero (algebraMap k A)).mpr (sub_ne_zero.mpr hab.symm))
    have heq : t a + algebraMap A E (algebraMap k A (b - a)) * δ = t b := by
      rw [← IsScalarTower.algebraMap_apply k A E]
      dsimp [t]
      rw [map_sub]
      ring
    rwa [heq] at h
  have hz (a : k) : IsSeparable (IntermediateField.adjoin B {t a}) (σ a θ) := by
    have h := isSeparable_map_adjoin B (σ a) (hB a) hθ
    rwa [hξ a] at h
  obtain ⟨a, ha⟩ := exists_mem_adjoin_of_separable_family hE S
    (fg_top_of_fg_subfield B E S hfg) t (fun a ↦ σ a θ) ht hgen hind hz
  have hmem : θ ∈ IntermediateField.adjoin B {ξ} :=
    (mem_adjoin_map_iff B (σ a) (hB a) ξ θ).mpr (by simpa only [hξ a, t] using ha)
  exact ⟨⟨θ, hmem⟩, rfl⟩

private theorem isGeometricallyIrreducible_linearCombination_of_infinite
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Infinite k]
    (n : ℕ) (x : Fin n → Ω) (g : Fin n → K)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x)
    (hE : Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin k (Set.range x)) Ω)
    (hfg : (⊤ : IntermediateField k K).FG) (c : Fin n → k)
    (hind : AlgebraicIndependent k
      (Sum.elim x (Bool.rec (∑ i, algebraMap K Ω (g i) * x i)
        (∑ i, algebraMap K Ω (algebraMap k K (c i) * g i))))) :
    Algebra.IsGeometricallyIrreducible
      (IntermediateField.adjoin k (Set.range x ∪ {∑ i, algebraMap K Ω (g i) * x i})) Ω := by
  let B := IntermediateField.adjoin k (Set.range x)
  let ξ : Ω := ∑ i, algebraMap K Ω (g i) * x i
  let δ : Ω := ∑ i, algebraMap K Ω (algebraMap k K (c i) * g i)
  have htrans : Transcendental (IntermediateField.adjoin B {ξ}) δ := by
    show Transcendental ((IntermediateField.adjoin B {ξ}).restrictScalars k) δ
    rw [IntermediateField.adjoin_adjoin_left]
    exact IntermediateField.transcendental_adjoin_iff.mpr
      (linearCombination_delta_transcendental k Ω n x ξ δ hind)
  let σ (a : k) : Ω ≃ₐ[k] Ω := (translateField k K Ω n x c hgen hx a).restrictScalars k
  have hB (a : k) : B.map (σ a).toAlgHom = B :=
    map_adjoin_of_translate x (fun i ↦ a * c i) (σ a)
      (translateField_apply k K Ω n x c hgen hx a)
  have hξ (a : k) : σ a ξ = ξ + algebraMap k Ω a * δ :=
    translateField_apply_linearCombination k K Ω n x g c hgen hx a
  have hδ (a : k) : σ a δ = δ := by
    dsimp [σ, δ]
    simp only [map_sum, AlgEquiv.commutes]
  have h := isGeometricallyIrreducible_adjoin_of_translations B hE
    (fg_top_of_fg_subfield k Ω B (fg_top_adjoin_variables k K Ω n x hgen hfg))
    ξ δ htrans σ hB hξ hδ
  change Algebra.IsGeometricallyIrreducible
    ((IntermediateField.adjoin B {ξ}).restrictScalars k) Ω at h
  rwa [IntermediateField.adjoin_adjoin_left] at h

private theorem adjoin_base_le
    (F K E : Type u) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (s : Set E) : (IntermediateField.adjoin F s).toSubfield ≤
      (IntermediateField.adjoin K s).toSubfield := by
  apply IntermediateField.adjoin_le_subfield
  · rintro z ⟨a, rfl⟩
    rw [IsScalarTower.algebraMap_apply F K E]
    exact IntermediateField.algebraMap_mem _ _
  · exact IntermediateField.subset_adjoin K s

private theorem mem_adjoin_range_iff
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (t z : E) : z ∈ IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (Set.range (algebraMap K E)) ↔ z ∈ IntermediateField.adjoin K {t} := by
  let A := IntermediateField.adjoin F {t}
  let D := IntermediateField.adjoin A (Set.range (algebraMap K E))
  let C := IntermediateField.adjoin K {t}
  constructor
  · apply IntermediateField.adjoin_le_subfield
    · rintro z ⟨a, rfl⟩
      exact adjoin_base_le F K E {t} a.property
    · exact C.set_range_subset
  · apply IntermediateField.adjoin_le_subfield
    · exact IntermediateField.subset_adjoin A _
    · intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact self_mem_adjoin_adjoin t _

private theorem isGeometricallyIrreducible_adjoin_transcendental
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    (hK : Algebra.IsGeometricallyIrreducible F K) {t : E} (ht : Transcendental K t)
    [Algebra (IntermediateField.adjoin F {t}) (IntermediateField.adjoin K {t})]
    [IsScalarTower (IntermediateField.adjoin F {t}) (IntermediateField.adjoin K {t}) E] :
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F {t})
      (IntermediateField.adjoin K {t}) := by
  let A := IntermediateField.adjoin F {t}
  let D := IntermediateField.adjoin A (Set.range (algebraMap K E))
  let C := IntermediateField.adjoin K {t}
  let e : D ≃+* C := subfieldRingEquivOfMemIff D C (RingEquiv.refl E)
    (mem_adjoin_range_iff t)
  have hD : Algebra.IsGeometricallyIrreducible A D :=
    AlgebraicGeometry.geometricallyIrreducible_specMap_adjoin_of_transcendental ht
  exact isGeometricallyIrreducible_of_equiv (RingEquiv.refl A) e
    (RingHom.ext fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply A C E a).symm) hD

private theorem isGeometricallyIrreducible_of_equiv_overfield
    {F K F' K' E : Type u} [Field F] [Field K] [Field F'] [Field K'] [Field E]
    [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    [Algebra F' K'] [Algebra F' E] [Algebra K' E] [IsScalarTower F' K' E]
    (eF : F ≃+* F') (eK : K ≃+* K')
    (heF : ∀ a, algebraMap F' E (eF a) = algebraMap F E a)
    (heK : ∀ a, algebraMap K' E (eK a) = algebraMap K E a)
    (h : Algebra.IsGeometricallyIrreducible F K) :
    Algebra.IsGeometricallyIrreducible F' K' := by
  apply isGeometricallyIrreducible_of_equiv eF eK _ h
  ext a
  apply (algebraMap K' E).injective
  show algebraMap K' E (algebraMap F' K' (eF a)) =
    algebraMap K' E (eK (algebraMap F K a))
  rw [← IsScalarTower.algebraMap_apply F' K' E, heF, heK,
    ← IsScalarTower.algebraMap_apply F K E]

private theorem isGeometricallyIrreducible_adjoin_of_restrictScalars_eq
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F E] [Algebra K E]
    (B : IntermediateField F E) (C : IntermediateField K E)
    [Algebra B C] [IsScalarTower B C E]
    (t : E) (ht : Transcendental C t)
    (h : Algebra.IsGeometricallyIrreducible B C)
    (B' : IntermediateField F E) (C' : IntermediateField K E)
    [Algebra B' C'] [IsScalarTower B' C' E]
    (hB : (IntermediateField.adjoin B {t}).restrictScalars F = B')
    (hC : (IntermediateField.adjoin C {t}).restrictScalars K = C') :
    Algebra.IsGeometricallyIrreducible B' C' := by
  let A := IntermediateField.adjoin B {t}
  let D := IntermediateField.adjoin C {t}
  let : Algebra A D := (Subfield.inclusion (adjoin_base_le B C E {t})).toAlgebra
  have : IsScalarTower A D E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hD : Algebra.IsGeometricallyIrreducible A D :=
    isGeometricallyIrreducible_adjoin_transcendental h ht
  let eB : A ≃+* B' := (IntermediateField.equivOfEq hB).toRingEquiv
  let eC : D ≃+* C' := (IntermediateField.equivOfEq hC).toRingEquiv
  exact isGeometricallyIrreducible_of_equiv_overfield (E := E) eB eC
    (fun _ ↦ rfl) (fun _ ↦ rfl) hD

private theorem isGeometricallyIrreducible_adjoin_finset
    {F K E : Type u} [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} (x : ι → E) (hx : AlgebraicIndependent K x)
    (hK : Algebra.IsGeometricallyIrreducible F K) (s : Finset ι) :
    ∀ [Algebra (IntermediateField.adjoin F (x '' (s : Set ι)))
        (IntermediateField.adjoin K (x '' (s : Set ι)))]
      [IsScalarTower (IntermediateField.adjoin F (x '' (s : Set ι)))
        (IntermediateField.adjoin K (x '' (s : Set ι))) E],
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F (x '' (s : Set ι)))
      (IntermediateField.adjoin K (x '' (s : Set ι))) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro _ _
    have hF : IntermediateField.adjoin F (x '' (↑(∅ : Finset ι) : Set ι)) = ⊥ := by simp
    have hK' : IntermediateField.adjoin K (x '' (↑(∅ : Finset ι) : Set ι)) = ⊥ := by simp
    let eF := (IntermediateField.botEquiv F E).symm.trans (IntermediateField.equivOfEq hF.symm)
    let eK := (IntermediateField.botEquiv K E).symm.trans (IntermediateField.equivOfEq hK'.symm)
    refine isGeometricallyIrreducible_of_equiv eF.toRingEquiv eK.toRingEquiv
      (RingHom.ext fun a ↦ Subtype.ext ?_) hK
    simp only [RingHom.comp_apply]
    rw [← IntermediateField.algebraMap_apply
        (IntermediateField.adjoin K (x '' (↑(∅ : Finset ι) : Set ι))),
      ← IsScalarTower.algebraMap_apply
        (IntermediateField.adjoin F (x '' (↑(∅ : Finset ι) : Set ι)))
        (IntermediateField.adjoin K (x '' (↑(∅ : Finset ι) : Set ι))) E]
    simpa [eF, eK] using IsScalarTower.algebraMap_apply F K E a
  | @insert i s hi ih =>
    intro _ _
    let B := IntermediateField.adjoin F (x '' (s : Set ι))
    let C := IntermediateField.adjoin K (x '' (s : Set ι))
    let B' := IntermediateField.adjoin F (x '' (↑(insert i s) : Set ι))
    let C' := IntermediateField.adjoin K (x '' (↑(insert i s) : Set ι))
    let : Algebra B C := (Subfield.inclusion (adjoin_base_le F K E (x '' (s : Set ι)))).toAlgebra
    have : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hC : Algebra.IsGeometricallyIrreducible B C := ih
    have ht : Transcendental C (x i) :=
      IntermediateField.transcendental_adjoin_iff.mpr (hx.transcendental_adjoin hi)
    apply isGeometricallyIrreducible_adjoin_of_restrictScalars_eq B C (x i) ht hC B' C' <;>
    · rw [IntermediateField.adjoin_adjoin_left]
      congr 1
      simp [Finset.coe_insert, Set.image_insert_eq]

private theorem isGeometricallyIrreducible_of_adjoin_eq_top
    (F K E : Type u) [Field F] [Field K] [Field E]
    [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} [Finite ι] (x : ι → E) (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hK : Algebra.IsGeometricallyIrreducible F K) :
    Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F (Set.range x)) E := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let s : Set E := x '' (↑(Finset.univ : Finset ι) : Set ι)
  let B := IntermediateField.adjoin F s
  let C := IntermediateField.adjoin K s
  let : Algebra B C := (Subfield.inclusion (adjoin_base_le F K E s)).toAlgebra
  have : IsScalarTower B C E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hC : Algebra.IsGeometricallyIrreducible B C :=
    isGeometricallyIrreducible_adjoin_finset x hx hK Finset.univ
  have hgen' : C = ⊤ := by simpa only [C, s, Finset.coe_univ, Set.image_univ] using hgen
  let e : C ≃+* E :=
    ((IntermediateField.equivOfEq hgen').trans IntermediateField.topEquiv).toRingEquiv
  have h := isGeometricallyIrreducible_of_equiv (RingEquiv.refl B) e rfl hC
  have hB : B = IntermediateField.adjoin F (Set.range x) := by
    simp only [B, s, Finset.coe_univ, Set.image_univ]
  exact isGeometricallyIrreducible_of_equiv (IntermediateField.equivOfEq hB).toRingEquiv
    (RingEquiv.refl E) rfl h

private theorem algebraicIndependent_adjoin_transcendental
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent F x)
    {t : L} (ht : Transcendental E t) :
    AlgebraicIndependent (IntermediateField.adjoin F {t}) (algebraMap E L ∘ x) := by
  have ht' : AlgebraicIndependent E (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have h := (hx.sumElim_comp ht').comp (Equiv.sumComm ι Unit)
    (Equiv.sumComm ι Unit).injective
  have heq : (Sum.elim (fun _ : Unit => t) (algebraMap E L ∘ x)) ∘
      (Equiv.sumComm ι Unit) = Sum.elim (algebraMap E L ∘ x) (fun _ : Unit => t) := by
    funext i
    cases i <;> rfl
  rw [heq] at h
  have h' := (AlgebraicIndependent.sumElim_iff.mp h).2
  rw [Set.range_const] at h'
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr h'

private theorem algebraMap_mem_adjoin_image
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (t : L) (s : Set E) {z : E} (hz : z ∈ IntermediateField.adjoin F s) :
    algebraMap E L z ∈
      IntermediateField.adjoin (IntermediateField.adjoin F {t}) (algebraMap E L '' s) := by
  let M := IntermediateField.adjoin (IntermediateField.adjoin F {t}) (algebraMap E L '' s)
  have hle : (IntermediateField.adjoin F s).toSubfield ≤ M.toSubfield.comap (algebraMap E L) := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      show algebraMap E L (algebraMap F E a) ∈ M
      rw [← IsScalarTower.algebraMap_apply F E L]
      exact M.algebraMap_mem (algebraMap F (IntermediateField.adjoin F {t}) a)
    · intro b hb
      exact IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩
  exact hle hz

private theorem adjoin_adjoin_transcendental_eq_top
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {ι : Type*} (x : ι → E)
    (hx : IntermediateField.adjoin F (Set.range x) = ⊤)
    (t : L) (ht : IntermediateField.adjoin E {t} = ⊤) :
    IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (Set.range (algebraMap E L ∘ x)) = ⊤ := by
  let A := IntermediateField.adjoin F {t}
  let M := IntermediateField.adjoin A (Set.range (algebraMap E L ∘ x))
  have hE : ∀ z : E, algebraMap E L z ∈ M := by
    intro z
    have hz : z ∈ IntermediateField.adjoin F (Set.range x) := by rw [hx]; trivial
    simpa [M, A, Set.range_comp] using algebraMap_mem_adjoin_image t (Set.range x) hz
  have hle : (IntermediateField.adjoin E {t}).toSubfield ≤ M.toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro z ⟨a, rfl⟩
      exact hE a
    · intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      exact self_mem_adjoin_adjoin t _
  exact top_unique fun z _ ↦ hle (by rw [ht]; trivial)

private theorem ratFunc_ringHom_ext {F L : Type*} [Field F] [CommRing L]
    {f g : RatFunc F →+* L} (hC : ∀ a, f (RatFunc.C a) = g (RatFunc.C a))
    (hX : f RatFunc.X = g RatFunc.X) : f = g :=
  IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial F))
    (Polynomial.ringHom_ext (by simpa using hC) (by simpa using hX))

private theorem ratFunc_algebraMap_C
    {F E : Type u} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap (RatFunc F) (RatFunc E) (RatFunc.C a) = RatFunc.C (algebraMap F E a) := by
  rw [← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply
    (Polynomial F) (RatFunc F) (RatFunc E),
    IsScalarTower.algebraMap_apply (Polynomial F) (Polynomial E) (RatFunc E)]
  simp [RingHom.algebraMap_toAlgebra]

private theorem ratFunc_algebraMap_X
    {F E : Type u} [Field F] [Field E] [Algebra F E] :
    algebraMap (RatFunc F) (RatFunc E) RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply
    (Polynomial F) (RatFunc F) (RatFunc E),
    IsScalarTower.algebraMap_apply (Polynomial F) (Polynomial E) (RatFunc E)]
  simp [RingHom.algebraMap_toAlgebra]

private theorem isGeometricallyIrreducible_of_adjoin_transcendental
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    {t : L} (ht : Transcendental E t)
    (hgen : IntermediateField.adjoin E {t} = ⊤)
    (h : Algebra.IsGeometricallyIrreducible (IntermediateField.adjoin F {t}) L) :
    Algebra.IsGeometricallyIrreducible F E := by
  let A := IntermediateField.adjoin F {t}
  let f : RatFunc F ≃+* A := (RatFunc.algEquivOfTranscendental t (ht.of_tower_top F)).toRingEquiv
  let g : RatFunc E ≃ₐ[E] L := (RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have hc : (algebraMap A L).comp f =
      g.toRingHom.comp (algebraMap (RatFunc F) (RatFunc E)) := by
    apply ratFunc_ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ratFunc_algebraMap_C]
      show ((RatFunc.algEquivOfTranscendental t (ht.of_tower_top F)) (RatFunc.C a) : L) =
        g (RatFunc.C (algebraMap F E a))
      rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes,
        ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      exact IsScalarTower.algebraMap_apply F E L a
    · simp only [RingHom.comp_apply, ratFunc_algebraMap_X]
      show ((RatFunc.algEquivOfTranscendental t (ht.of_tower_top F)) RatFunc.X : L) =
        ((RatFunc.algEquivOfTranscendental t ht) RatFunc.X : L)
      simp only [RatFunc.algEquivOfTranscendental_X]
  exact (AlgebraicGeometry.GeometricallyIrreducible.iff_ratFunc F E).mpr
    (isGeometricallyIrreducible_of_equiv f.symm g.symm.toRingEquiv
      (comp_symm_eq_of_comp_eq f g.toRingEquiv hc) h)

private theorem adjoin_baseChange_comm
    {F E L : Type u} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (s : Set E) (t : L) :
    (IntermediateField.adjoin (IntermediateField.adjoin F {t})
      (algebraMap E L '' s)).toSubfield =
      (IntermediateField.adjoin (IntermediateField.adjoin F s) {t}).toSubfield := by
  let A := IntermediateField.adjoin F {t}
  let B := IntermediateField.adjoin F s
  let D := IntermediateField.adjoin A (algebraMap E L '' s)
  let C := IntermediateField.adjoin B {t}
  have htC : t ∈ C := IntermediateField.mem_adjoin_simple_self B t
  have hAD : t ∈ D := self_mem_adjoin_adjoin t _
  apply le_antisymm
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨a, rfl⟩
      exact adjoin_base_le F B L {t} a.property
    · rintro _ ⟨b, hb, rfl⟩
      exact C.algebraMap_mem ⟨b, IntermediateField.subset_adjoin F s hb⟩
  · apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨b, rfl⟩
      exact algebraMap_mem_adjoin_image t s b.property
    · intro z hz
      rwa [Set.mem_singleton_iff.mp hz]

theorem isGeometricallyIrreducible_adjoin_linearCombination
    (k K Ω : Type u) [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (n : ℕ) (_hn : 0 < n) (x : Fin n → Ω) (g : Fin n → K)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (hx : AlgebraicIndependent K x)
    (hK : Algebra.IsGeometricallyIrreducible k K)
    (hfg : (⊤ : IntermediateField k K).FG)
    (c : Fin n → k)
    (hind : AlgebraicIndependent k
      (Sum.elim x (Bool.rec
        (∑ i, algebraMap K Ω (g i) * x i)
        (∑ i, algebraMap K Ω ((algebraMap k K (c i)) * g i))))) :
    let ξ : Ω := ∑ i, algebraMap K Ω (g i) * x i
    let F : IntermediateField k Ω :=
      IntermediateField.adjoin k (Set.range x ∪ {ξ})
    letI : Algebra F Ω := F.toSubalgebra.toAlgebra
    Algebra.IsGeometricallyIrreducible F Ω := by
  classical
  let L := RatFunc Ω
  let T : L := RatFunc.X
  let k' := IntermediateField.adjoin k {T}
  let K' := IntermediateField.adjoin K {T}
  let : Algebra k' K' := (Subfield.inclusion (adjoin_base_le k K L {T})).toAlgebra
  have : IsScalarTower k' K' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K' L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let x' : Fin n → L := algebraMap Ω L ∘ x
  let g' : Fin n → K' := algebraMap K K' ∘ g
  let c' : Fin n → k' := algebraMap k k' ∘ c
  have hT : Transcendental Ω T := RatFunc.transcendental_X
  have hx' : AlgebraicIndependent K' x' := algebraicIndependent_adjoin_transcendental hx hT
  have hgen' : IntermediateField.adjoin K' (Set.range x') = ⊤ :=
    adjoin_adjoin_transcendental_eq_top x hgen T RatFunc.adjoin_X
  have hK' : Algebra.IsGeometricallyIrreducible k' K' :=
    isGeometricallyIrreducible_adjoin_transcendental hK (hT.of_tower_top K)
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType K K' := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton T))
  have : Algebra.EssFiniteType k K' := Algebra.EssFiniteType.comp k K K'
  have : Algebra.EssFiniteType k' K' := Algebra.EssFiniteType.of_comp k k' K'
  have hfg' : (⊤ : IntermediateField k' K').FG := IntermediateField.fg_top k' K'
  have : Infinite (RatFunc k) := Infinite.of_injective
    (algebraMap (Polynomial k) (RatFunc k)) (IsFractionRing.injective (Polynomial k) (RatFunc k))
  have : Infinite k' := Infinite.of_injective
    (RatFunc.algEquivOfTranscendental T (hT.of_tower_top k))
    (RatFunc.algEquivOfTranscendental T (hT.of_tower_top k)).injective
  let ξ : Ω := ∑ i, algebraMap K Ω (g i) * x i
  let δ : Ω := ∑ i, algebraMap K Ω (algebraMap k K (c i) * g i)
  have hξ : (∑ i, algebraMap K' L (g' i) * x' i) = algebraMap Ω L ξ := by
    dsimp only [g', x', ξ, Function.comp_apply]
    simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply K K' L,
      IsScalarTower.algebraMap_apply K Ω L]
  have hδ : (∑ i, algebraMap K' L (algebraMap k' K' (c' i) * g' i)) =
      algebraMap Ω L δ := by
    dsimp only [g', c', δ, Function.comp_apply]
    simp only [map_sum, map_mul, ← IsScalarTower.algebraMap_apply k k' K',
      ← IsScalarTower.algebraMap_apply k K' L, ← IsScalarTower.algebraMap_apply K K' L,
      ← IsScalarTower.algebraMap_apply K Ω L, ← IsScalarTower.algebraMap_apply k K L]
  have hind' : AlgebraicIndependent k'
      (Sum.elim x' (Bool.rec (∑ i, algebraMap K' L (g' i) * x' i)
        (∑ i, algebraMap K' L (algebraMap k' K' (c' i) * g' i)))) := by
    have h := algebraicIndependent_adjoin_transcendental hind hT
    rw [hξ, hδ]
    convert h using 1
    · funext i
      cases i with
      | inl i => rfl
      | inr b => cases b <;> rfl
    · rfl
  have hL := isGeometricallyIrreducible_linearCombination_of_infinite k' K' L n x' g'
    hgen' hx' (isGeometricallyIrreducible_of_adjoin_eq_top k' K' L x' hx' hgen' hK')
    hfg' c' hind'
  rw [hξ] at hL
  have hs : Set.range x' ∪ {algebraMap Ω L ξ} =
      algebraMap Ω L '' (Set.range x ∪ {ξ}) := by
    simp only [Set.image_union, Set.image_singleton, ← Set.range_comp, x']
  rw [hs] at hL
  let F := IntermediateField.adjoin k (Set.range x ∪ {ξ})
  let D := IntermediateField.adjoin k' (algebraMap Ω L '' (Set.range x ∪ {ξ}))
  let C := IntermediateField.adjoin F {T}
  let e : D ≃+* C := subfieldRingEquivOfMemIff D C (RingEquiv.refl L) fun z ↦
    Iff.of_eq (congrArg (fun S : Subfield L ↦ z ∈ S)
      (adjoin_baseChange_comm (Set.range x ∪ {ξ}) T))
  have hC : Algebra.IsGeometricallyIrreducible C L :=
    isGeometricallyIrreducible_of_equiv e (RingEquiv.refl L) rfl hL
  exact isGeometricallyIrreducible_of_adjoin_transcendental hT RatFunc.adjoin_X hC

end Algebra

end
end PortModule10

section ChartFunctionFieldHelpers
namespace Algebra
universe u
open MvPolynomial
section FunctionField

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] {σ : Type*}
  [Algebra (MvPolynomial σ K) Ω] [IsScalarTower K (MvPolynomial σ K) Ω]
  [IsFractionRing (MvPolynomial σ K) Ω]

theorem algebraicIndependent_algebraMap_X :
    AlgebraicIndependent K
      (fun i : σ => algebraMap (MvPolynomial σ K) Ω (X i)) :=
  (MvPolynomial.algebraicIndependent_X σ K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω)
    (IsFractionRing.injective (MvPolynomial σ K) Ω)

theorem adjoin_range_algebraMap_X_eq_top :
    IntermediateField.adjoin K
      (Set.range fun i : σ => algebraMap (MvPolynomial σ K) Ω (X i)) = ⊤ := by
  have himage : (Set.range fun i : σ ↦ algebraMap (MvPolynomial σ K) Ω (X i)) =
      IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω ''
        Set.range (X : σ → MvPolynomial σ K) := by
    rw [← Set.range_comp]; rfl
  have hrange : (IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω).range =
      Algebra.adjoin K
        (Set.range fun i : σ ↦ algebraMap (MvPolynomial σ K) Ω (X i)) := by
    rw [himage, Algebra.adjoin_image, MvPolynomial.adjoin_range_X, Algebra.map_top]
  have h := IsFractionRing.algHom_fieldRange_eq_of_comp_eq_of_range_eq
    (g := IsScalarTower.toAlgHom K (MvPolynomial σ K) Ω) (f := AlgHom.id K Ω)
    (by ext <;> rfl) hrange
  rw [AlgHom.fieldRange_eq_top.mpr fun y ↦ ⟨y, rfl⟩] at h
  exact h.symm

end FunctionField
end Algebra
end ChartFunctionFieldHelpers

-- Source: StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniGenericLine.lean
section PortModule11
section

universe u

open MvPolynomial

namespace Algebra

theorem transcendental_algebraMap_mul_add {S A : Type*} [CommRing S] [IsDomain S] [CommRing A]
    [IsDomain A] [Algebra S A] {t : A} (ht : Transcendental S t) {a : S}
    (ha : algebraMap S A a ≠ 0) (b : S) :
    Transcendental S (algebraMap S A a * t + algebraMap S A b) := by
  intro h
  have h1 : IsAlgebraic S (algebraMap S A a * t) := by
    simpa using h.sub (isAlgebraic_algebraMap (R := S) (A := A) b)
  exact ht (IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero ha)
    (isAlgebraic_algebraMap a) h1)

section LineCut

variable {E L Ω : Type u} [Field E] [Field L] [Field Ω] [Algebra E L] [Algebra L Ω]
  [Algebra E Ω] [IsScalarTower E L Ω]

theorem algebraicIndependent_lineCut {ι : Type*} {x : Fin 2 → Ω} (hx : AlgebraicIndependent L x)
    {s t : L} {w : ι → L}
    (h : AlgebraicIndependent E fun o : Option (Option ι) => o.elim s fun o' => o'.elim t w) :
    AlgebraicIndependent E fun o : Option (Fin 2 ⊕ Option ι) =>
      o.elim (algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1)
        (Sum.elim x fun o' => algebraMap L Ω (o'.elim s w)) := by
  set Z : Fin 2 ⊕ Option ι → Ω := Sum.elim x fun o' => algebraMap L Ω (o'.elim s w) with hZ
  have h1 := h.sumElim_comp hx
  let f : Option (Fin 2 ⊕ Option ι) → Fin 2 ⊕ Option (Option ι) := fun o =>
    o.elim (Sum.inr (some none))
      (Sum.elim Sum.inl fun o' => Sum.inr (o'.elim none fun j => some (some j)))
  have hf : Function.Injective f := by
    rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [f]
  have h2 := h1.comp f hf
  have hfam : (Sum.elim x (algebraMap L Ω ∘ fun o : Option (Option ι) =>
      o.elim s fun o' => o'.elim t w)) ∘ f = fun o => o.elim (algebraMap L Ω t) Z := by
    funext o
    rcases o with _ | _ | _ | _ <;> simp [f, Z]
  rw [hfam, AlgebraicIndependent.option_iff] at h2
  refine AlgebraicIndependent.option_iff.mpr ⟨h2.1, ?_⟩
  let S := Algebra.adjoin E (Set.range Z)
  let a : S := ⟨x 0, Algebra.subset_adjoin ⟨Sum.inl 0, rfl⟩⟩
  let b : S := -(⟨algebraMap L Ω s, Algebra.subset_adjoin ⟨Sum.inr none, rfl⟩⟩ *
    ⟨x 1, Algebra.subset_adjoin ⟨Sum.inl 1, rfl⟩⟩)
  have hrw : algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1 =
      algebraMap S Ω a * algebraMap L Ω t + algebraMap S Ω b := by
    simp only [a, b, map_neg, map_mul]
    show _ = x 0 * _ + -(algebraMap L Ω s * x 1)
    ring
  rw [hrw]
  exact transcendental_algebraMap_mul_add h2.2 (hx.ne_zero 0) b

theorem isGeometricallyIrreducible_lineCut [hL : Algebra.IsGeometricallyIrreducible E L]
    (hfg : (⊤ : IntermediateField E L).FG) {ι : Type*} {x : Fin 2 → Ω}
    (hgen : IntermediateField.adjoin L (Set.range x) = ⊤) (hx : AlgebraicIndependent L x)
    {s t : L} {w : ι → L}
    (h : AlgebraicIndependent E fun o : Option (Option ι) => o.elim s fun o' => o'.elim t w) :
    letI F := IntermediateField.adjoin E
      (Set.range x ∪ {algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1})
    letI : Algebra F Ω := F.toSubalgebra.toAlgebra
    Algebra.IsGeometricallyIrreducible F Ω := by
  have hAI := algebraicIndependent_lineCut hx h
  have hξ : ∑ i, algebraMap L Ω (![t, -s] i) * x i =
      algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1 := by
    simp [Fin.sum_univ_two]
    ring
  let f : Fin 2 ⊕ Bool → Option (Fin 2 ⊕ Option ι) :=
    Sum.elim (fun i => some (Sum.inl i)) fun b => b.rec none (some (Sum.inr none))
  have hf : Function.Injective f := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [f]
  have key := isGeometricallyIrreducible_adjoin_linearCombination E L Ω 2 (by norm_num) x
    ![t, -s] hgen hx hL hfg ![0, -1] (by
      convert hAI.comp f hf using 1
      funext o
      rcases o with i | _ | _
      · simp [f]
      · simp [f, hξ]
      · simp [f])
  exact hξ ▸ key

theorem algebraicIndependent_adjoin_lineCut {ι : Type*} {x : Fin 2 → Ω}
    (hx : AlgebraicIndependent L x) {s t : L} {w : ι → L}
    (h : AlgebraicIndependent E fun o : Option (Option ι) => o.elim s fun o' => o'.elim t w) :
    AlgebraicIndependent
      (IntermediateField.adjoin E
        (Set.range x ∪ {algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1}))
      fun o : Option ι => algebraMap L Ω (o.elim s w) := by
  have hAI := algebraicIndependent_lineCut hx h
  set ξ := algebraMap L Ω t * x 0 - algebraMap L Ω s * x 1
  let X : Option (Fin 2) → Ω := fun o => o.elim ξ x
  let f : Option ι ⊕ Option (Fin 2) → Option (Fin 2 ⊕ Option ι) :=
    Sum.elim (fun o => some (Sum.inr o)) fun o => o.elim none fun i => some (Sum.inl i)
  have hf : Function.Injective f := by
    rintro (_ | _ | _) (_ | _ | _) <;> simp [f]
  have h2 := hAI.comp f hf
  have hfam : (fun o : Option (Fin 2 ⊕ Option ι) =>
      o.elim ξ (Sum.elim x fun o' => algebraMap L Ω (o'.elim s w))) ∘ f =
      Sum.elim (fun o : Option ι => algebraMap L Ω (o.elim s w)) X := by
    funext o
    rcases o with (_ | _) | (_ | _) <;> simp [f, X]
  rw [hfam, AlgebraicIndependent.sumElim_iff] at h2
  have hrange : Set.range X = Set.range x ∪ {ξ} := by
    rw [Set.union_singleton]
    exact Option.range_elim ξ x
  rw [← hrange, IntermediateField.algebraicIndependent_adjoin_iff]
  exact h2.2

end LineCut

section Adjoin

variable {k K E L : Type*} [Field k] [Field K] [Field E] [Field L] [Algebra k K] [Algebra k E]
  [Algebra E L] [Algebra k L] [Algebra K L] [IsScalarTower k E L] [IsScalarTower k K L]

theorem adjoin_eq_top_of_image_subset {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {T : Set L}
    (hST : algebraMap K L '' S ⊆ IntermediateField.adjoin E T) :
    IntermediateField.adjoin E T = ⊤ := by
  refine top_le_iff.mp (h.symm.trans_le ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ IntermediateField.adjoin k S := hS ▸ IntermediateField.mem_top
  have hmap : IsScalarTower.toAlgHom k K L z ∈
      (IntermediateField.adjoin k S).map (IsScalarTower.toAlgHom k K L) := ⟨z, hz, rfl⟩
  rw [IntermediateField.adjoin_map] at hmap
  have hle : IntermediateField.adjoin k (IsScalarTower.toAlgHom k K L '' S) ≤
      (IntermediateField.adjoin E T).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    exact hST
  exact hle hmap

theorem fg_top_of_adjoin_range_eq_top (hfg : (⊤ : IntermediateField k K).FG)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) :
    (⊤ : IntermediateField E L).FG := by
  classical
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.image (algebraMap K L), (adjoin_eq_top_of_image_subset hS h ?_)⟩
  intro z hz
  exact IntermediateField.subset_adjoin E _ (by simpa using hz)

omit [Algebra k K] [Algebra k E] [Algebra k L] [IsScalarTower k E L] [IsScalarTower k K L] in

theorem adjoin_range_algebraMap_eq_top_of_subset {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra E Ω]
    [IsScalarTower E L Ω] [Algebra K Ω] [IsScalarTower K L Ω] {ι : Type*} {x : ι → Ω}
    (hgen : IntermediateField.adjoin L (Set.range x) = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤)
    (F : IntermediateField E Ω) (hx : Set.range x ⊆ F) :
    IntermediateField.adjoin F (Set.range (algebraMap K Ω)) = ⊤ := by
  set M := IntermediateField.adjoin F (Set.range (algebraMap K Ω))
  have hL : ∀ l : L, algebraMap L Ω l ∈ M := by
    intro l
    have hl : l ∈ IntermediateField.adjoin E (Set.range (algebraMap K L)) :=
      h ▸ IntermediateField.mem_top
    have hmap : IsScalarTower.toAlgHom E L Ω l ∈
        (IntermediateField.adjoin E (Set.range (algebraMap K L))).map
          (IsScalarTower.toAlgHom E L Ω) := ⟨l, hl, rfl⟩
    rw [IntermediateField.adjoin_map] at hmap
    have hle : IntermediateField.adjoin E
        (IsScalarTower.toAlgHom E L Ω '' Set.range (algebraMap K L)) ≤ M.restrictScalars E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin F _ ⟨z, IsScalarTower.algebraMap_apply K L Ω z⟩
    exact hle hmap
  refine top_le_iff.mp fun z _ => ?_
  have hz : z ∈ IntermediateField.adjoin L (Set.range x) := hgen ▸ IntermediateField.mem_top
  have hle : (IntermediateField.adjoin L (Set.range x)).toSubfield ≤ M.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨l, rfl⟩ | ⟨i, rfl⟩)
    · exact hL l
    · exact M.algebraMap_mem (⟨x i, hx ⟨i, rfl⟩⟩ : F)
  exact hle hz

omit [Algebra k K] [Algebra K L] [IsScalarTower k K L] [Algebra E L] [Algebra k L]
  [IsScalarTower k E L] in

theorem adjoin_range_comp_union_eq_restrictScalars {Ω : Type*} [Field Ω] [Algebra E Ω]
    [Algebra k Ω] [IsScalarTower k E Ω] {ι : Type*} {p : ι → E}
    (hp : IntermediateField.adjoin k (Set.range p) = ⊤) (T : Set Ω) :
    IntermediateField.adjoin k (Set.range (algebraMap E Ω ∘ p) ∪ T) =
      (IntermediateField.adjoin E T).restrictScalars k := by
  set M := IntermediateField.adjoin k (Set.range (algebraMap E Ω ∘ p) ∪ T)
  refine le_antisymm ?_ fun z hz => ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | hT)
    · exact IntermediateField.algebraMap_mem _ (p i)
    · exact IntermediateField.subset_adjoin E T hT
  · have hE : ∀ e : E, algebraMap E Ω e ∈ M := by
      intro e
      have he : e ∈ IntermediateField.adjoin k (Set.range p) := hp ▸ IntermediateField.mem_top
      have hmap : IsScalarTower.toAlgHom k E Ω e ∈
          (IntermediateField.adjoin k (Set.range p)).map (IsScalarTower.toAlgHom k E Ω) :=
        ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
      exact IntermediateField.adjoin.mono k _ _ Set.subset_union_left hmap
    have hz' : z ∈ IntermediateField.adjoin E T := hz
    have hle : (IntermediateField.adjoin E T).toSubfield ≤ M.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨e, rfl⟩ | hT)
      · exact hE e
      · exact IntermediateField.subset_adjoin k _ (Set.mem_union_right _ hT)
    exact hle hz'

omit [Algebra k K] [Algebra K L] [IsScalarTower k K L] [Algebra E L] [Algebra k L]
  [IsScalarTower k E L] in

theorem adjoin_range_eq_top_of_restrictScalars {Ω : Type*} [Field Ω] [Algebra E Ω] [Algebra k Ω]
    [IsScalarTower k E Ω] (F : IntermediateField E Ω) [IsScalarTower k F Ω] {ι : Type*}
    (q : ι → F)
    (hq : IntermediateField.adjoin k (Set.range (algebraMap F Ω ∘ q)) = F.restrictScalars k) :
    IntermediateField.adjoin k (Set.range q) = ⊤ := by
  apply IntermediateField.map_injective (IsScalarTower.toAlgHom k F Ω)
  rw [IntermediateField.adjoin_map, ← Set.range_comp]
  rw [show (⇑(IsScalarTower.toAlgHom k F Ω) ∘ q) = algebraMap F Ω ∘ q from rfl, hq]
  ext z
  simp only [IntermediateField.mem_restrictScalars, IntermediateField.mem_map,
    IntermediateField.mem_top, true_and, IsScalarTower.coe_toAlgHom']
  exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩

end Adjoin

section Reindex

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem algebraicIndependent_lastCases {β : Type*} {n : ℕ} {a : β → A} {b : Fin n × β → A}
    (h : AlgebraicIndependent R (Sum.elim a b)) :
    AlgebraicIndependent R fun q : Fin (n + 1) × β =>
      Fin.lastCases (motive := fun _ => β → A) a (fun i j => b (i, j)) q.1 q.2 := by
  let φ : Fin (n + 1) × β → β ⊕ (Fin n × β) := fun q =>
    Fin.lastCases (motive := fun _ => β ⊕ (Fin n × β)) (Sum.inl q.2) (fun i => Sum.inr (i, q.2))
      q.1
  have hφ : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp_all [φ]
  convert h.comp φ hφ using 1
  funext ⟨i, j⟩
  induction i using Fin.lastCases <;> simp [φ]

theorem range_lastCases {α β : Type*} {n : ℕ} (a : β → α) (b : Fin n × β → α) :
    (Set.range fun q : Fin (n + 1) × β =>
      Fin.lastCases (motive := fun _ => β → α) a (fun i j => b (i, j)) q.1 q.2) =
      Set.range b ∪ Set.range a := by
  ext z
  constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr ⟨j, by simp⟩
    | cast i => exact Or.inl ⟨(i, j), by simp⟩
  · rintro (⟨⟨i, j⟩, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨(i.castSucc, j), by simp⟩
    · exact ⟨(Fin.last n, j), by simp⟩

theorem algebraicIndependent_three_of_option {ι : Type*} {ξ : A} {x : Fin 2 → A} {z : ι → A}
    (h : AlgebraicIndependent R fun o : Option (Fin 2 ⊕ ι) => o.elim ξ (Sum.elim x z)) :
    AlgebraicIndependent R ![x 0, x 1, ξ] := by
  let f : Fin 3 → Option (Fin 2 ⊕ ι) := ![some (Sum.inl 0), some (Sum.inl 1), none]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  convert h.comp f hf using 1
  funext j
  fin_cases j <;> rfl

theorem range_three {α : Type*} (x : Fin 2 → α) (ξ : α) :
    Set.range ![x 0, x 1, ξ] = Set.range x ∪ {ξ} := by
  ext z
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Fin.exists_fin_succ]
  simp [eq_comm, or_assoc]

end Reindex

section GenericLine

theorem exists_isGeometricallyIrreducible_genericLine (k K : Type u) [Field k] [Field K]
    [Algebra k K] [Algebra.IsGeometricallyIrreducible k K]
    (hfg : (⊤ : IntermediateField k K).FG) (n : ℕ) {ι : Type u} (s : K) (t : Fin n → K)
    (w : ι → K)
    (hind : AlgebraicIndependent k fun o : Option (Fin n ⊕ ι) => o.elim s (Sum.elim t w)) :
    ∃ (E L : Type u) (_ : Field E) (_ : Field L) (_ : Algebra k E) (_ : Algebra E L)
      (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k E L) (_ : IsScalarTower k K L)
      (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Algebra.IsGeometricallyIrreducible E L ∧
      IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤ ∧
      AlgebraicIndependent E (fun o : Option ι => algebraMap K L (o.elim s w)) ∧
      ∀ i, algebraMap K L (t i) * algebraMap E L (p i 0) =
        algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L s := by
  induction n generalizing ι with
  | zero =>
    refine ⟨k, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, Fin.elim0, ?_, ?_, inferInstance, ?_, ?_,
      fun i => i.elim0⟩
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
    · simp
    · let f : Option ι → Option (Fin 0 ⊕ ι) := fun o => o.elim none fun j => some (Sum.inr j)
      have hf : Function.Injective f := by
        rintro (_ | _) (_ | _) <;> simp [f]
      convert hind.comp f hf using 1
      funext o
      rcases o with _ | _ <;> simp [f]
  | succ n ih =>

    let w' : Option ι → K := fun o => o.elim (t (Fin.last n)) w
    let g : Option (Fin n ⊕ Option ι) → Option (Fin (n + 1) ⊕ ι) := fun o =>
      o.elim none (Sum.elim (fun i => some (Sum.inl i.castSucc))
        fun o' => o'.elim (some (Sum.inl (Fin.last n))) fun j => some (Sum.inr j))
    have hg : Function.Injective g := by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [g, Fin.castSucc_ne_last, Fin.castSucc_inj,
        (Fin.castSucc_ne_last _).symm]
    have hind' : AlgebraicIndependent k fun o : Option (Fin n ⊕ Option ι) =>
        o.elim s (Sum.elim (t ∘ Fin.castSucc) w') := by
      convert hind.comp g hg using 1
      funext o
      rcases o with _ | _ | _ | _ <;> simp [g, w']
    obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hL, hLgen, hsw, hrel⟩ :=
      ih (t ∘ Fin.castSucc) w' hind'
    clear ih hind hind' hg

    let Ω := FractionRing (MvPolynomial (Fin 2) L)
    let x : Fin 2 → Ω := fun i => algebraMap (MvPolynomial (Fin 2) L) Ω (X i)
    have hxgen : IntermediateField.adjoin L (Set.range x) = ⊤ :=
      adjoin_range_algebraMap_X_eq_top L Ω
    have hx : AlgebraicIndependent L x := algebraicIndependent_algebraMap_X L Ω
    have hLfg : (⊤ : IntermediateField E L).FG := fg_top_of_adjoin_range_eq_top hfg hLgen
    have hcut : AlgebraicIndependent E fun o : Option (Option ι) =>
        o.elim (algebraMap K L s) fun o' => o'.elim (algebraMap K L (t (Fin.last n)))
          (algebraMap K L ∘ w) := by
      convert hsw using 1
      funext o
      rcases o with _ | _ | _ <;> simp [w']
    set ξ : Ω := algebraMap L Ω (algebraMap K L (t (Fin.last n))) * x 0 -
      algebraMap L Ω (algebraMap K L s) * x 1 with hξ
    let F := IntermediateField.adjoin E (Set.range x ∪ {ξ})
    have hFgi : Algebra.IsGeometricallyIrreducible F Ω :=
      isGeometricallyIrreducible_lineCut hLfg hxgen hx hcut
    have hFind := algebraicIndependent_adjoin_lineCut (Ω := Ω) hx hcut
    have hAI := algebraicIndependent_lineCut (Ω := Ω) hx hcut
    have hxF : ∀ i, x i ∈ F := fun i =>
      IntermediateField.subset_adjoin E _ (Set.mem_union_left _ ⟨i, rfl⟩)
    have hξF : ξ ∈ F := IntermediateField.subset_adjoin E _ (Set.mem_union_right _ rfl)
    have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq fun c => rfl
    let newp : Fin 3 → F := ![⟨x 0, hxF 0⟩, ⟨x 1, hxF 1⟩, ⟨ξ, hξF⟩]
    let p' : Fin (n + 1) → Fin 3 → F :=
      Fin.lastCases newp fun i j => algebraMap E F (p i j)
    have hcomp : algebraMap F Ω ∘ newp = ![x 0, x 1, ξ] := by
      funext j
      fin_cases j <;> rfl
    refine ⟨F, Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, this, inferInstance, p', ?_, ?_, hFgi, ?_, ?_, ?_⟩
    · have hold : AlgebraicIndependent k fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2) :=
        hpind.map' (f := IsScalarTower.toAlgHom k E F) (algebraMap E F).injective
      have hnew : AlgebraicIndependent E newp := by
        refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom E F Ω) ?_
        rw [show (⇑(IsScalarTower.toAlgHom E F Ω) ∘ newp) = algebraMap F Ω ∘ newp from rfl, hcomp]
        exact algebraicIndependent_three_of_option hAI
      have hrange : Set.range (fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)) ⊆
          Set.range (algebraMap E F) := fun _ ⟨q, hq⟩ => ⟨p q.1 q.2, hq⟩
      have hkEF : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun c =>
        Subtype.ext (IsScalarTower.algebraMap_apply k E Ω c)
      have hsum := hold.sumElim_of_tower (S := E) hrange hnew
      have hfin := algebraicIndependent_lastCases hsum
      exact hfin
    · refine adjoin_range_eq_top_of_restrictScalars F _ ?_
      rw [← adjoin_range_comp_union_eq_restrictScalars hpgen, ← range_three x ξ, Set.range_comp]
      have hr := range_lastCases newp fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)
      rw [show (fun q : Fin (n + 1) × Fin 3 => p' q.1 q.2) = _ from rfl, hr, Set.image_union,
        ← Set.range_comp, ← Set.range_comp, hcomp]
      rfl
    · exact adjoin_range_algebraMap_eq_top_of_subset hxgen hLgen F
        (by rintro _ ⟨i, rfl⟩; exact hxF i)
    · convert hFind using 1
      funext o
      rcases o with _ | _ <;> simp [IsScalarTower.algebraMap_apply K L Ω]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [p', newp, Fin.lastCases_last]
        show _ * x 0 = ξ + x 1 * _
        rw [hξ, IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s]
        ring
      | cast i =>
        have h := congrArg (algebraMap L Ω) (hrel i)
        simp only [p', Fin.lastCases_castSucc, map_mul, map_add, Function.comp_apply] at h ⊢
        rw [IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s,
          ← IsScalarTower.algebraMap_apply E F Ω, ← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E F Ω, IsScalarTower.algebraMap_apply E L Ω,
          IsScalarTower.algebraMap_apply E L Ω (p i 2),
          IsScalarTower.algebraMap_apply E L Ω (p i 1)]
        exact h

end GenericLine

end Algebra
end
end PortModule11

-- Source: StacksFrontier/FieldTheory/IntegralPrimitiveElement.lean
section PortModule12
section

open Polynomial IntermediateField

namespace IntermediateField

theorem adjoin_simple_smul {K L : Type*} [Field K] [Field L] [Algebra K L] {c : K}
    (hc : c ≠ 0) (x : L) : K⟮c • x⟯ = K⟮x⟯ := by
  refine le_antisymm ?_ ?_ <;> rw [adjoin_simple_le_iff]
  · rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem _ c) (mem_adjoin_simple_self K x)
  · have hmem : algebraMap K L c⁻¹ * (c • x) ∈ K⟮c • x⟯ :=
      mul_mem (algebraMap_mem _ c⁻¹) (mem_adjoin_simple_self K (c • x))
    rwa [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem

end IntermediateField

namespace Polynomial

theorem minpoly_scaleRoots_smul {K L : Type*} [Field K] [Field L] [Algebra K L] {c : K}
    (hc : c ≠ 0) {x : L} (hx : IsIntegral K x) :
    (minpoly K x).scaleRoots c = minpoly K (c • x) := by
  have key : ∀ (d : K) (y : L) (q : K[X]), aeval y q = 0 →
      aeval (d • y) (q.scaleRoots d) = 0 := fun d y q hq => by
    simpa only [aeval_def, ← Algebra.smul_def] using
      scaleRoots_eval₂_eq_zero (p := q) (algebraMap K L) (r := y) (s := d) hq
  refine minpoly.unique K (c • x) ((monic_scaleRoots_iff c).mpr (minpoly.monic hx))
    (key c x _ (minpoly.aeval K x)) ?_
  intro q hqmonic hq
  calc ((minpoly K x).scaleRoots c).degree
      = (minpoly K x).degree := degree_scaleRoots _
    _ ≤ (q.scaleRoots c⁻¹).degree :=
        minpoly.min K x ((monic_scaleRoots_iff c⁻¹).mpr hqmonic) <| by
          simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using key c⁻¹ (c • x) q hq
    _ = q.degree := degree_scaleRoots _

end Polynomial

namespace Field

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem exists_integral_primitive_element_of_isFractionRing :
    ∃ (F : R[X]) (β : L), F.Monic ∧ F.map (algebraMap R K) = minpoly K β ∧ K⟮β⟯ = ⊤ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hint : IsIntegral K α := IsIntegral.of_finite K α
  set P : K[X] := minpoly K α with hPdef
  have hPmonic : P.Monic := minpoly.monic hint
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R)
    (Finset.range (P.natDegree + 1)) P.coeff
  set c : K := algebraMap R K (b : R) with hcdef
  have hc0 : c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hlifts : P.scaleRoots c ∈ lifts (algebraMap R K) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_scaleRoots]
    rcases lt_trichotomy n P.natDegree with hn | hn | hn
    · obtain ⟨r, hr⟩ := hb n (Finset.mem_range.mpr (by lia))
      refine ⟨r * (b : R) ^ (P.natDegree - n - 1), ?_⟩
      have hpow : c ^ (P.natDegree - n) = c * c ^ (P.natDegree - n - 1) := by
        rw [← pow_succ']
        congr 1
        lia
      rw [Algebra.smul_def, ← hcdef] at hr
      rw [map_mul, map_pow, hpow, ← hcdef, ← mul_assoc, hr]
      ring
    · subst hn
      rw [hPmonic.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      exact ⟨1, map_one _⟩
    · rw [P.coeff_eq_zero_of_natDegree_lt hn, zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨F, hFmap, -, hFmonic⟩ :=
    lifts_and_natDegree_eq_and_monic hlifts ((monic_scaleRoots_iff c).mpr hPmonic)
  refine ⟨F, c • α, hFmonic, ?_, ?_⟩
  · rw [hFmap, hPdef, minpoly_scaleRoots_smul hc0 hint]
  · rw [IntermediateField.adjoin_simple_smul hc0, hα]

end Field

end
end PortModule12

-- Source: StacksFrontier/FieldTheory/PrimitiveHypersurfaceModel.lean
section PortModule13
section

universe u

open Polynomial

namespace Field

theorem exists_primitive_hypersurface_model (k K : Type u) [Field k] [PerfectField k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : IsEmpty ((∅ : Finset K) : Set K) := by simp
    exact hz ((hs.isEmpty_iff_isAlgebraic.mp inferInstance).isAlgebraic z)
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hne.card_pos; lia⟩
  let e : (s : Set K) ≃ Fin (n + 1) := s.equivFin.trans (finCongr hn)
  let t : Fin (n + 1) → K := fun i => (e.symm i : K)
  have ht : AlgebraicIndependent k t := hs.1.comp e.symm e.symm.injective
  have hrange : Set.range t = (s : Set K) :=
    (e.symm.surjective.range_comp _).trans Subtype.range_coe
  set M := IntermediateField.adjoin k (Set.range t) with hM
  have : Algebra.IsSeparable M K := by rwa [hM, hrange]
  have : Algebra.EssFiniteType M K := Algebra.EssFiniteType.of_comp k M K
  have : FiniteDimensional M K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let R0 := MvPolynomial (Fin (n + 1)) k
  let tM : Fin (n + 1) → M := fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  let : Algebra R0 M := (MvPolynomial.aeval tM).toAlgebra
  have hval : ∀ f : R0, (algebraMap R0 M f : K) = MvPolynomial.aeval t f := by
    intro f
    show (IsScalarTower.toAlgHom k M K) (MvPolynomial.aeval tM f) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hinj : Function.Injective (algebraMap R0 M) := fun a b hab =>
    ht (by rw [← hval, ← hval, hab])
  have : FaithfulSMul R0 M := (faithfulSMul_iff_algebraMap_injective R0 M).mpr hinj
  have : IsFractionRing R0 M := by
    refine IsFractionRing.of_field R0 M fun w => ?_
    obtain ⟨r, hr, q, hq, hw⟩ := IntermediateField.mem_adjoin_iff_div.mp w.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨b, rfl⟩ := hq
    refine ⟨a, b, Subtype.ext ?_⟩
    rw [hw, IntermediateField.coe_div, hval, hval]
    rfl
  obtain ⟨F, β, hFm, hFmin, hβ⟩ :=
    Field.exists_integral_primitive_element_of_isFractionRing (R := R0) (K := M) (L := K)
  let : Algebra R0 K := ((algebraMap M K).comp (algebraMap R0 M)).toAlgebra
  have : IsScalarTower R0 M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAeq : (MvPolynomial.aeval t).toRingHom = algebraMap R0 K :=
    RingHom.ext fun f => (hval f).symm
  have : Module.IsTorsionFree R0 K := by
    rwa [Module.isTorsionFree_iff_algebraMap_injective, ← hAeq]
  have hint : IsIntegral R0 β := ⟨F, hFm, by
    rw [← aeval_def, ← aeval_map_algebraMap M, hFmin, minpoly.aeval]⟩
  have hmin : minpoly R0 β = F := by
    apply map_injective (algebraMap R0 M) hinj
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' M hint, hFmin]
  refine ⟨n, t, β, F, ht, hFm, fun f => ?_, ?_, ?_⟩
  · rw [hAeq, ← aeval_def, ← hmin]
    exact minpoly.isIntegrallyClosed_dvd_iff hint f
  · rw [hAeq, ← aeval_def, ← aeval_map_algebraMap M, ← derivative_map, hFmin]
    exact (Algebra.IsSeparable.isSeparable M β).aeval_derivative_ne_zero (minpoly.aeval M β)
  · rw [← IntermediateField.adjoin_adjoin_left, ← hM, hβ, IntermediateField.restrictScalars_top]

theorem exists_nonempty_algHom_of_hypersurface_model {k K : Type u} [Field k] [Field K]
    [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K} (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] :
    ∃ g : MvPolynomial (Fin (n + 1)) k, MvPolynomial.aeval t g ≠ 0 ∧
      ∀ (F : Type*) [Field F] [Algebra k F]
        (ψ : Polynomial (MvPolynomial (Fin (n + 1)) k) →ₐ[k] F),
        ψ P = 0 → ψ (C g) ≠ 0 → Nonempty (B →ₐ[k] F) := by
  classical
  let R0 := MvPolynomial (Fin (n + 1)) k
  let : Algebra R0 K := (MvPolynomial.aeval t).toAlgebra
  have hR0 : ∀ r : R0, algebraMap R0 K r = MvPolynomial.aeval t r := fun _ => rfl
  have hker' : ∀ f : R0[X], aeval y f = 0 ↔ P ∣ f := hker
  have hyint : IsIntegral R0 y := ⟨P, hP, (hker' P).mpr dvd_rfl⟩
  let S : Subalgebra R0 K := Algebra.adjoin R0 {y}
  have hSmem : ∀ z ∈ S, ∃ f : R0[X], z = aeval y f := fun z hz => by
    obtain ⟨f, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval R0 y).le hz
    exact ⟨f, rfl⟩
  have hle : Algebra.adjoin k (Set.range t ∪ {y}) ≤ S.restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | rfl)
    · have : algebraMap R0 K (MvPolynomial.X i) = t i := by simp [hR0]
      rw [← this]
      exact S.algebraMap_mem _
    · exact Algebra.self_mem_adjoin_singleton R0 _
  have hden : ∀ z : K, ∃ g : R0, MvPolynomial.aeval t g ≠ 0 ∧ ∃ f : R0[X],
      MvPolynomial.aeval t g * z = aeval y f := by
    intro z
    have hz : z ∈ IntermediateField.adjoin k (Set.range t ∪ {y}) :=
      hgen ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    have hb' : b ∈ S := hle hb
    by_cases hb0 : b = 0
    · exact ⟨1, by simp, 0, by simp [hb0]⟩
    have hbS : (⟨b, hb'⟩ : S) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
    have hbint : IsIntegral R0 (⟨b, hb'⟩ : S) :=
      (isIntegral_algHom_iff S.val Subtype.val_injective).mp (adjoin_le_integralClosure hyint hb')
    have hcomap := Ideal.comap_ne_bot_of_integral_mem hbS (Ideal.mem_span_singleton_self _) hbint
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp hr)
    have hcK : (c : K) * b = algebraMap R0 K r := congrArg Subtype.val hc
    obtain ⟨f, hf⟩ := hSmem _ (S.mul_mem c.2 (hle ha))
    refine ⟨r, fun h => hr0 (ht (by rw [h, map_zero])), f, ?_⟩
    rw [← hR0, ← hcK, ← hf]
    field_simp
  obtain ⟨SB, hSB⟩ := Algebra.FiniteType.out (R := k) (A := B)
  choose gs hgs fs hfs using fun b : B => hden b
  let g : R0 := ∏ b ∈ SB, gs b
  have hg : MvPolynomial.aeval t g ≠ 0 := by
    simp only [g, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => hgs b
  have hKden : ∀ z ∈ Algebra.adjoin k (B.val '' (SB : Set B)),
      ∃ m : ℕ, ∃ f : R0[X], MvPolynomial.aeval t g ^ m * z = aeval y f := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨1, C (∏ b' ∈ SB.erase b, gs b') * fs b, ?_⟩
      rw [pow_one, map_mul, aeval_C, ← hfs, hR0, ← mul_assoc, ← map_mul,
        Finset.prod_erase_mul _ _ hb]
      rfl
    | algebraMap c =>
      refine ⟨0, C (algebraMap k R0 c), ?_⟩
      rw [pow_zero, one_mul, aeval_C, hR0, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
    | add z w _ _ hz hw =>
      obtain ⟨m, f, hf⟩ := hz
      obtain ⟨m', f', hf'⟩ := hw
      refine ⟨m + m', C (g ^ m') * f + C (g ^ m) * f', ?_⟩
      simp only [map_add, map_mul, aeval_C, hR0, map_pow, ← hf, ← hf']
      ring
    | mul z w _ _ hz hw =>
      obtain ⟨m, f, hf⟩ := hz
      obtain ⟨m', f', hf'⟩ := hw
      refine ⟨m + m', f * f', ?_⟩
      rw [map_mul, ← hf, ← hf']
      ring
  have hBden : ∀ b : B, ∃ m : ℕ, ∃ f : R0[X], MvPolynomial.aeval t g ^ m * b = aeval y f :=
    fun b => hKden b (by rw [← AlgHom.map_adjoin, hSB]; exact ⟨b, trivial, rfl⟩)
  refine ⟨g, hg, fun F _ _ ψ hψP hψg => ?_⟩
  let I : Ideal R0[X] := Ideal.span {P}
  let q : R0[X] →ₐ[k] K := (aeval y).restrictScalars k
  have hq : ∀ f, q f = 0 ↔ f ∈ I := fun f => (hker' f).trans Ideal.mem_span_singleton.symm
  let qbar : (R0[X] ⧸ I) →ₐ[k] K := Ideal.Quotient.liftₐ I q fun f hf => (hq f).mpr hf
  have hqbar : Function.Injective qbar := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hq f).mp ha)
  let γ : R0[X] ⧸ I := Ideal.Quotient.mk I (C g)
  have hqγ : qbar γ = MvPolynomial.aeval t g := by simp [qbar, γ, q, hR0]
  let T := Localization.Away γ
  let ι : T →ₐ[k] K := IsLocalization.Away.liftAlgHom γ (f := qbar)
    (by rw [hqγ]; exact isUnit_iff_ne_zero.mpr hg)
  have hι : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers γ) a
    have hx : qbar x = 0 := by
      have h := congrArg ι (IsLocalization.mk'_spec T x s)
      rw [map_mul, ha, zero_mul] at h
      simpa [ι] using h.symm
    show IsLocalization.mk' T x s = 0
    rw [hqbar (hx.trans (map_zero qbar).symm), IsLocalization.mk'_zero]
  have hB : B ≤ ι.range := by
    intro b hb
    obtain ⟨m, f, hf⟩ := hBden ⟨b, hb⟩
    refine ⟨IsLocalization.mk' T (Ideal.Quotient.mk I f) (⟨γ ^ m, m, rfl⟩ : Submonoid.powers γ), ?_⟩
    show ι _ = b
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift,
      IsLocalization.lift_mk'_spec]
    show q f = qbar (γ ^ m) * b
    rw [map_pow, hqγ]
    exact hf.symm
  let toT : B →ₐ[k] T :=
    (AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (Subalgebra.inclusion hB)
  let ψbar : (R0[X] ⧸ I) →ₐ[k] F := Ideal.Quotient.liftₐ I ψ fun f hf => by
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, hψP, zero_mul]
  let ψT : T →ₐ[k] F := IsLocalization.Away.liftAlgHom γ (f := ψbar)
    (by rw [show ψbar γ = ψ (C g) from rfl]; exact isUnit_iff_ne_zero.mpr hψg)
  exact ⟨ψT.comp toT⟩

end Field
end
end PortModule13

-- Source: StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/PolynomialIrreducibility.lean
section PortModule14
section

universe u v w x y

namespace MvPolynomial

noncomputable local instance : type_of% @MvPolynomial.algebraMvPolynomial := @MvPolynomial.algebraMvPolynomial

private lemma exists_nonzero_constant_mem
    (A K L τ : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [IsAlgClosed L] [Finite τ]
    (I : Ideal (MvPolynomial τ A))
    (h : ∀ x : τ → L, ¬ ∀ p ∈ I,
      eval₂Hom ((algebraMap K L).comp (algebraMap A K)) x p = 0) :
    ∃ f : A, f ≠ 0 ∧ C f ∈ I := by
  classical
  let J := I.map (algebraMap (MvPolynomial τ A) (MvPolynomial τ K))
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal L hm
    apply h x
    intro p hp
    have hp' := hJm (Ideal.mem_map_of_mem
      (algebraMap (MvPolynomial τ A) (MvPolynomial τ K)) hp)
    rw [hx, mem_vanishingIdeal_singleton_iff] at hp'
    simpa only [MvPolynomial.algebraMap_def, aeval_eq_eval₂Hom, eval₂Hom_map_hom] using hp'
  have h1 : algebraMap (MvPolynomial τ A) (MvPolynomial τ K) 1 ∈ J := by simp [hJ]
  obtain ⟨m, hm, hmI⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      ((nonZeroDivisors A).map (C (σ := τ))) (MvPolynomial τ K) I 1).mp h1
  obtain ⟨f, hf, rfl⟩ := hm
  exact ⟨f, mem_nonZeroDivisors_iff_ne_zero.mp hf, by simpa using hmI⟩

private lemma exists_nonzero_coeff_of_not_isUnit
    {R ι : Type*} [Field R] {p : MvPolynomial ι R}
    (hp : p ≠ 0) (hu : ¬ IsUnit p) :
    ∃ d : ι →₀ ℕ, d ≠ 0 ∧ p.coeff d ≠ 0 := by
  classical
  by_contra! h
  have he : p = C (p.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · simp [hd]
    · simp [coeff_C_of_ne_zero hd, h d hd]
  apply hu
  rw [he]
  apply IsUnit.map C
  apply isUnit_iff_ne_zero.mpr
  intro hc
  apply hp
  rw [he, hc, map_zero]

private lemma not_isUnit_of_coeff_ne_zero
    {R ι : Type*} [CommRing R] [IsReduced R]
    {p : MvPolynomial ι R} {d : ι →₀ ℕ}
    (hd : d ≠ 0) (hc : p.coeff d ≠ 0) : ¬ IsUnit p := by
  intro hu
  obtain ⟨a, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact hc (coeff_C_of_ne_zero hd a)

private lemma support_subset_Iic_of_totalDegree_le
    {R ι : Type*} [CommSemiring R] [Finite ι] [DecidableEq ι]
    (p : MvPolynomial ι R) {N : ℕ} (hp : p.totalDegree ≤ N) :
    p.support ⊆ Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => N) := by
  intro d hd
  rw [Finset.mem_Iic]
  exact fun i => (le_degreeOf_of_mem_support i hd).trans
    ((degreeOf_le_totalDegree p i).trans hp)

private noncomputable def genericPolynomial
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i : β) :
    MvPolynomial ι (MvPolynomial (β × s) R) :=
  ∑ d : s, monomial d.val (X (i, d))

private lemma coeff_genericPolynomial
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i : β) (d : s) :
    (genericPolynomial R s i).coeff d.val = X (i, d) := by
  classical
  simp [genericPolynomial, coeff_sum, coeff_monomial]

private lemma map_genericPolynomial
    {R S ι β : Type*} [CommSemiring R] [CommSemiring S]
    (s : Finset (ι →₀ ℕ)) (i : β) (φ : R →+* S)
    (x : β × s → S) :
    (genericPolynomial R s i).map (eval₂Hom φ x) =
      ∑ d : s, monomial d.val (x (i, d)) := by
  classical
  simp [genericPolynomial, map_sum, map_monomial]

private lemma sum_monomial_subtype_coeff
    {R ι : Type*} [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (p : MvPolynomial ι R) (hp : p.support ⊆ s) :
    ∑ d : s, monomial d.val (p.coeff d.val) = p := by
  classical
  calc
    _ = ∑ d ∈ s, monomial d (p.coeff d) :=
      (Finset.sum_subtype s (fun _ => Iff.rfl) (fun d => monomial d (p.coeff d))).symm
    _ = ∑ d ∈ p.support, monomial d (p.coeff d) := by
      symm
      apply Finset.sum_subset hp
      intro d _ hd
      simp [notMem_support_iff.mp hd]
    _ = p := support_sum_monomial_coeff p

private lemma map_genericPolynomial_eq
    {R S ι β : Type*} [CommSemiring R] [CommSemiring S]
    (s : Finset (ι →₀ ℕ)) (i : β) (φ : R →+* S) (x : β × s → S)
    (p : MvPolynomial ι S) (hp : p.support ⊆ s) (hx : ∀ d : s, x (i, d) = p.coeff d.val) :
    (genericPolynomial R s i).map (eval₂Hom φ x) = p := by
  rw [map_genericPolynomial]
  simpa [hx] using sum_monomial_subtype_coeff s p hp

private noncomputable def nonconstantCertificate
    {ι β : Type*} (R : Type*) [CommSemiring R]
    (s : Finset (ι →₀ ℕ)) (i j : β) :
    MvPolynomial (β × s) R := by
  classical
  exact ∑ d : s, if d.val = 0 then 0 else X (j, d) * X (i, d)

private lemma not_isUnit_map_genericPolynomial
    {R S ι β : Type*} [CommSemiring R] [CommRing S] [IsReduced S] [Nontrivial S]
    (s : Finset (ι →₀ ℕ)) (i j : β) (φ : R →+* S)
    (x : β × s → S)
    (h : eval₂Hom φ x (nonconstantCertificate R s i j) = 1) :
    ¬ IsUnit ((genericPolynomial R s i).map (eval₂Hom φ x)) := by
  classical
  intro hu
  obtain ⟨a, _, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hx (d : s) (hd : d.val ≠ 0) : x (i, d) = 0 := by
    have he := congrArg (coeff d.val) ha
    simpa [coeff_map, coeff_genericPolynomial, coeff_C_of_ne_zero hd] using he
  have hz : eval₂Hom φ x (nonconstantCertificate R s i j) = 0 := by
    unfold nonconstantCertificate
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro d _
    by_cases hd : d.val = 0
    · simp [hd]
    · simp [hd, hx d hd]
  exact zero_ne_one (hz.symm.trans h)

private lemma eval_nonconstantCertificate
    {R S ι β : Type*} [CommSemiring R] [Field S] [DecidableEq ι]
    (s : Finset (ι →₀ ℕ)) (i j : β) (φ : R →+* S)
    (x : β × s → S) (d : s) (hd : d.val ≠ 0)
    (hc : x (i, d) ≠ 0)
    (hx : ∀ e : s, x (j, e) = if e = d then (x (i, d))⁻¹ else 0) :
    eval₂Hom φ x (nonconstantCertificate R s i j) = 1 := by
  classical
  simp only [nonconstantCertificate, map_sum, apply_ite, map_zero, map_mul,
    eval₂Hom_X', hx]
  rw [Finset.sum_eq_single d]
  · simp [hd, hc]
  · intro e _ he
    simp [he]
  · simp

private noncomputable def factorizationIdeal
    {A ι : Type*} [CommRing A] (P : MvPolynomial ι A) (s : Finset (ι →₀ ℕ)) :
    Ideal (MvPolynomial (Fin 4 × s) A) :=
  Ideal.span (Set.range (fun d =>
      (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).coeff d) ∪
    {nonconstantCertificate A s (0 : Fin 4) 2 - 1, nonconstantCertificate A s (1 : Fin 4) 3 - 1})

private lemma not_forall_eval_factorizationIdeal
    {A L ι : Type*} [CommRing A] [Field L] (P : MvPolynomial ι A) (c : A →+* L)
    (hP : Irreducible (P.map c)) (s : Finset (ι →₀ ℕ)) (x : Fin 4 × s → L) :
    ¬ ∀ p ∈ factorizationIdeal P s, eval₂Hom c x p = 0 := by
  intro hx
  let F := eval₂Hom c x
  have hFC : F.comp C = c := by ext a; simp [F]
  have hE : (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).map F = 0 := by
    ext d
    rw [coeff_map, coeff_zero]
    exact hx _ (Ideal.subset_span (Or.inl ⟨d, rfl⟩))
  have hfac : P.map c =
      (genericPolynomial A s (0 : Fin 4)).map F * (genericPolynomial A s 1).map F := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_mul, map_map, hFC] using hE
  have hone (p : MvPolynomial (Fin 4 × s) A) (hp : p - 1 ∈ factorizationIdeal P s) : F p = 1 := by
    apply sub_eq_zero.mp
    simpa only [map_sub, map_one] using hx _ hp
  have hU := hone _ (Ideal.subset_span (Or.inr (Set.mem_insert _ _)))
  have hV := hone _ (Ideal.subset_span (Or.inr (Set.mem_insert_of_mem _ rfl)))
  rcases hP.isUnit_or_isUnit hfac with hQ | hR
  · exact not_isUnit_map_genericPolynomial s 0 2 c x hU hQ
  · exact not_isUnit_map_genericPolynomial s 1 3 c x hV hR

private lemma exists_factorizationIdeal_le_ker
    {A S ι : Type*} [CommRing A] [Field S] (P : MvPolynomial ι A) (s : Finset (ι →₀ ℕ))
    (φ : A →+* S) {q r : MvPolynomial ι S} (hqs : q.support ⊆ s) (hrs : r.support ⊆ s)
    (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hq : ¬ IsUnit q) (hr : ¬ IsUnit r) (hqr : P.map φ = q * r) :
    ∃ x, factorizationIdeal P s ≤ RingHom.ker (eval₂Hom φ x) := by
  classical
  obtain ⟨d, hd, hqd⟩ := exists_nonzero_coeff_of_not_isUnit hq0 hq
  obtain ⟨e, he, hre⟩ := exists_nonzero_coeff_of_not_isUnit hr0 hr
  let d' : s := ⟨d, hqs (mem_support_iff.mpr hqd)⟩
  let e' : s := ⟨e, hrs (mem_support_iff.mpr hre)⟩
  let x : Fin 4 × s → S := fun z =>
    if z.1 = 0 then q.coeff z.2.val else
    if z.1 = 1 then r.coeff z.2.val else
    if z.1 = 2 then (if z.2 = d' then (q.coeff d)⁻¹ else 0) else
      (if z.2 = e' then (r.coeff e)⁻¹ else 0)
  let F := eval₂Hom φ x
  have hFC : F.comp C = φ := by ext a; simp [F]
  have hQ : (genericPolynomial A s (0 : Fin 4)).map F = q :=
    map_genericPolynomial_eq s 0 φ x q hqs fun _ => by simp [x]
  have hR : (genericPolynomial A s (1 : Fin 4)).map F = r :=
    map_genericPolynomial_eq s 1 φ x r hrs fun _ => by simp [x]
  have hU : F (nonconstantCertificate A s (0 : Fin 4) 2) = 1 := by
    apply eval_nonconstantCertificate s 0 2 φ x d' hd
    · simpa [x, d'] using hqd
    · exact fun a => by simp [x, d']
  have hV : F (nonconstantCertificate A s (1 : Fin 4) 3) = 1 := by
    apply eval_nonconstantCertificate s 1 3 φ x e' he
    · simpa [x, e'] using hre
    · exact fun a => by simp [x, e']
  have hE : (P.map C - genericPolynomial A s (0 : Fin 4) * genericPolynomial A s 1).map F = 0 := by
    simp only [map_sub, map_mul, map_map, hFC, hQ, hR, hqr, sub_self]
  refine ⟨x, ?_⟩
  unfold factorizationIdeal
  apply Ideal.span_le.mpr
  rintro a (⟨d, rfl⟩ | rfl | rfl)
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, coeff_map, coeff_zero] using
      congrArg (coeff d) hE
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] using hU
  · simpa only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] using hV

private lemma exists_nonzero_no_bounded_factorization
    (A K L ι : Type*) [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [IsAlgClosed L]
    (P : MvPolynomial ι A)
    (hP : Irreducible (P.map ((algebraMap K L).comp (algebraMap A K))))
    (s : Finset (ι →₀ ℕ)) :
    ∃ f : A, f ≠ 0 ∧ ∀ (S : Type*) [Field S] (φ : A →+* S), φ f ≠ 0 →
      ∀ q r : MvPolynomial ι S, q.support ⊆ s → r.support ⊆ s →
        q ≠ 0 → r ≠ 0 → P.map φ = q * r → IsUnit q ∨ IsUnit r := by
  obtain ⟨f, hf, hfI⟩ := exists_nonzero_constant_mem A K L (Fin 4 × s) (factorizationIdeal P s)
    (not_forall_eval_factorizationIdeal P _ hP s)
  refine ⟨f, hf, fun S _ φ hφ q r hqs hrs hq0 hr0 hqr => ?_⟩
  by_contra! hu
  obtain ⟨x, hx⟩ := exists_factorizationIdeal_le_ker P s φ hqs hrs hq0 hr0 hu.1 hu.2 hqr
  exact hφ (by simpa only [RingHom.mem_ker, eval₂Hom_C] using hx hfI)

theorem exists_away_irreducible_map
    (A : Type u) [CommRing A] [IsDomain A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K]
    (Kbar : Type w) [Field Kbar] [Algebra K Kbar] [IsAlgClosed Kbar]
    (ι : Type x) [Finite ι] (P : MvPolynomial ι A)
    (hP : Irreducible (P.map ((algebraMap K Kbar).comp (algebraMap A K)))) :
    ∃ f : A, f ≠ 0 ∧
      ∀ (κ : Type y) [Field κ] (φ : Localization.Away f →+* κ),
        Irreducible (P.map (φ.comp (algebraMap A (Localization.Away f)))) := by
  classical
  obtain ⟨d, hd, hPd⟩ := exists_nonzero_coeff_of_not_isUnit hP.ne_zero hP.not_isUnit
  have hPdA : P.coeff d ≠ 0 := fun h => hPd (by simp [coeff_map, h])
  let s := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ : ι => P.totalDegree)
  obtain ⟨f, hf, hspecialize⟩ :=
    exists_nonzero_no_bounded_factorization A K Kbar ι P hP s
  refine ⟨f * P.coeff d, mul_ne_zero hf hPdA, fun κ _ φ => ?_⟩
  let ψ := φ.comp (algebraMap A (Localization.Away (f * P.coeff d)))
  have hψ : ψ (f * P.coeff d) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f * P.coeff d))
      (f * P.coeff d)).map φ).ne_zero
  rw [map_mul] at hψ
  obtain ⟨hψf, hψd⟩ := mul_ne_zero_iff.mp hψ
  have hcoeff : (P.map ψ).coeff d ≠ 0 := by simpa only [coeff_map] using hψd
  have hzero : P.map ψ ≠ 0 := fun h => hcoeff (by rw [h, coeff_zero])
  refine ⟨not_isUnit_of_coeff_ne_zero hd hcoeff, fun q r hqr => ?_⟩
  obtain ⟨hq, hr⟩ := mul_ne_zero_iff.mp (hqr ▸ hzero : q * r ≠ 0)
  have hdegree : q.totalDegree + r.totalDegree ≤ P.totalDegree := by
    rw [← totalDegree_mul_of_isDomain hq hr, ← hqr]
    exact Finset.sup_mono (support_map_subset ψ P)
  exact hspecialize κ ψ hψf q r
    (support_subset_Iic_of_totalDegree_le q (by omega))
    (support_subset_Iic_of_totalDegree_le r (by omega)) hq hr hqr

end MvPolynomial

end
end PortModule14


/-!
Append after CompactBertiniPort.lean. Based on AxiomMath/Stacks
012108f61d7f92a6ffc35ec3f263b6da5d438125, BertiniGenericLine.lean, Apache-2.0.
Modified theorem: preserves the full original conclusion and additionally proves that
the two slope/denominator parameters per cut form a transcendence basis over the
original function field. The new assertions are proved in the same induction.
Unverified Lean 4.33.1 candidate; no additional assumptions.
-/
namespace Algebra
universe u
open MvPolynomial

set_option maxHeartbeats 2000000 in
theorem exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence (k K : Type u) [Field k] [Field K]
    [Algebra k K] [Algebra.IsGeometricallyIrreducible k K]
    (hfg : (⊤ : IntermediateField k K).FG) (n : ℕ) {ι : Type u} (s : K) (t : Fin n → K)
    (w : ι → K)
    (hind : AlgebraicIndependent k fun o : Option (Fin n ⊕ ι) => o.elim s (Sum.elim t w)) :
    ∃ (E L : Type u) (_ : Field E) (_ : Field L) (_ : Algebra k E) (_ : Algebra E L)
      (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k E L) (_ : IsScalarTower k K L)
      (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Algebra.IsGeometricallyIrreducible E L ∧
      IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤ ∧
      AlgebraicIndependent E (fun o : Option ι => algebraMap K L (o.elim s w)) ∧
      AlgebraicIndependent K
        (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) ∧
      IntermediateField.adjoin K
        (Set.range fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) = ⊤ ∧
      ∀ i, algebraMap K L (t i) * algebraMap E L (p i 0) =
        algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L s := by
  induction n generalizing ι with
  | zero =>
    refine ⟨k, K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, Fin.elim0, ?_, ?_, inferInstance, ?_, ?_, ?_, ?_,
      fun i => i.elim0⟩
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
    · simp
    · let f : Option ι → Option (Fin 0 ⊕ ι) := fun o => o.elim none fun j => some (Sum.inr j)
      have hf : Function.Injective f := by
        rintro (_ | _) (_ | _) <;> simp [f]
      convert hind.comp f hf using 1
      funext o
      rcases o with _ | _ <;> simp [f]
    · exact algebraicIndependent_empty_type
    · refine top_le_iff.mp fun z _ => ?_
      exact IntermediateField.algebraMap_mem _ z
  | succ n ih =>

    let w' : Option ι → K := fun o => o.elim (t (Fin.last n)) w
    let g : Option (Fin n ⊕ Option ι) → Option (Fin (n + 1) ⊕ ι) := fun o =>
      o.elim none (Sum.elim (fun i => some (Sum.inl i.castSucc))
        fun o' => o'.elim (some (Sum.inl (Fin.last n))) fun j => some (Sum.inr j))
    have hg : Function.Injective g := by
      rintro (_ | _ | _ | _) (_ | _ | _ | _) <;> simp [g, Fin.castSucc_ne_last, Fin.castSucc_inj,
        (Fin.castSucc_ne_last _).symm]
    have hind' : AlgebraicIndependent k fun o : Option (Fin n ⊕ Option ι) =>
        o.elim s (Sum.elim (t ∘ Fin.castSucc) w') := by
      convert hind.comp g hg using 1
      funext o
      rcases o with _ | _ | _ | _ <;> simp [g, w']
    obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hL, hLgen, hsw, hparind, hpargen, hrel⟩ :=
      ih (t ∘ Fin.castSucc) w' hind'
    clear ih hind hind' hg

    let Ω := FractionRing (MvPolynomial (Fin 2) L)
    let x : Fin 2 → Ω := fun i => algebraMap (MvPolynomial (Fin 2) L) Ω (X i)
    have hxgen : IntermediateField.adjoin L (Set.range x) = ⊤ :=
      adjoin_range_algebraMap_X_eq_top L Ω
    have hx : AlgebraicIndependent L x := algebraicIndependent_algebraMap_X L Ω
    have hLfg : (⊤ : IntermediateField E L).FG := fg_top_of_adjoin_range_eq_top hfg hLgen
    have hcut : AlgebraicIndependent E fun o : Option (Option ι) =>
        o.elim (algebraMap K L s) fun o' => o'.elim (algebraMap K L (t (Fin.last n)))
          (algebraMap K L ∘ w) := by
      convert hsw using 1
      funext o
      rcases o with _ | _ | _ <;> simp [w']
    set ξ : Ω := algebraMap L Ω (algebraMap K L (t (Fin.last n))) * x 0 -
      algebraMap L Ω (algebraMap K L s) * x 1 with hξ
    let F := IntermediateField.adjoin E (Set.range x ∪ {ξ})
    have hFgi : Algebra.IsGeometricallyIrreducible F Ω :=
      isGeometricallyIrreducible_lineCut hLfg hxgen hx hcut
    have hFind := algebraicIndependent_adjoin_lineCut (Ω := Ω) hx hcut
    have hAI := algebraicIndependent_lineCut (Ω := Ω) hx hcut
    have hxF : ∀ i, x i ∈ F := fun i =>
      IntermediateField.subset_adjoin E _ (Set.mem_union_left _ ⟨i, rfl⟩)
    have hξF : ξ ∈ F := IntermediateField.subset_adjoin E _ (Set.mem_union_right _ rfl)
    have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq fun c => rfl
    let newp : Fin 3 → F := ![⟨x 0, hxF 0⟩, ⟨x 1, hxF 1⟩, ⟨ξ, hξF⟩]
    let p' : Fin (n + 1) → Fin 3 → F :=
      Fin.lastCases newp fun i j => algebraMap E F (p i j)
    have hcomp : algebraMap F Ω ∘ newp = ![x 0, x 1, ξ] := by
      funext j
      fin_cases j <;> rfl
    have hparfun :
        (fun q : Fin (n + 1) × Fin 2 => algebraMap F Ω (p' q.1 q.2.castSucc)) =
        (fun q : Fin (n + 1) × Fin 2 =>
          Fin.lastCases (motive := fun _ => Fin 2 → Ω) x
            (fun i j => algebraMap L Ω (algebraMap E L (p i j.castSucc))) q.1 q.2) := by
      funext ⟨i, j⟩
      induction i using Fin.lastCases with
      | last =>
        simp only [p', Fin.lastCases_last]
        fin_cases j <;> rfl
      | cast i =>
        simp only [p', Fin.lastCases_castSucc]
        change algebraMap F Ω (algebraMap E F (p i j.castSucc)) =
          algebraMap L Ω (algebraMap E L (p i j.castSucc))
        rw [← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E L Ω]
    refine ⟨F, Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, this, inferInstance, p', ?_, ?_, hFgi, ?_, ?_, ?_, ?_, ?_⟩
    · have hold : AlgebraicIndependent k fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2) :=
        hpind.map' (f := IsScalarTower.toAlgHom k E F) (algebraMap E F).injective
      have hnew : AlgebraicIndependent E newp := by
        refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom E F Ω) ?_
        rw [show (⇑(IsScalarTower.toAlgHom E F Ω) ∘ newp) = algebraMap F Ω ∘ newp from rfl, hcomp]
        exact algebraicIndependent_three_of_option hAI
      have hrange : Set.range (fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)) ⊆
          Set.range (algebraMap E F) := fun _ ⟨q, hq⟩ => ⟨p q.1 q.2, hq⟩
      have hkEF : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun c =>
        Subtype.ext (IsScalarTower.algebraMap_apply k E Ω c)
      have hsum := hold.sumElim_of_tower (S := E) hrange hnew
      have hfin := algebraicIndependent_lastCases hsum
      exact hfin
    · refine adjoin_range_eq_top_of_restrictScalars F _ ?_
      rw [← adjoin_range_comp_union_eq_restrictScalars hpgen, ← range_three x ξ, Set.range_comp]
      have hr := range_lastCases newp fun q : Fin n × Fin 3 => algebraMap E F (p q.1 q.2)
      rw [show (fun q : Fin (n + 1) × Fin 3 => p' q.1 q.2) = _ from rfl, hr, Set.image_union,
        ← Set.range_comp, ← Set.range_comp, hcomp]
      rfl
    · exact adjoin_range_algebraMap_eq_top_of_subset hxgen hLgen F
        (by rintro _ ⟨i, rfl⟩; exact hxF i)
    · convert hFind using 1
      funext o
      rcases o with _ | _ <;> simp [IsScalarTower.algebraMap_apply K L Ω]
    · rw [hparfun]
      have hsum : AlgebraicIndependent K
          (Sum.elim x (algebraMap L Ω ∘
            (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))) :=
        AlgebraicIndependent.sumElim_comp (R := K) (S := L) (A := Ω)
          (x := fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc))
          (y := x) hparind hx
      exact algebraicIndependent_lastCases (R := K) (A := Ω) (β := Fin 2)
        (n := n) (a := x)
        (b := fun q : Fin n × Fin 2 =>
          algebraMap L Ω (algebraMap E L (p q.1 q.2.castSucc))) hsum
    · rw [hparfun, range_lastCases (α := Ω) (β := Fin 2) (n := n) x
        (fun q : Fin n × Fin 2 => algebraMap L Ω (algebraMap E L (p q.1 q.2.castSucc)))]
      change IntermediateField.adjoin K
        (Set.range (algebraMap L Ω ∘
          (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc))) ∪
          Set.range x) = ⊤
      rw [adjoin_range_comp_union_eq_restrictScalars (k := K) (E := L) (Ω := Ω)
        hpargen (Set.range x), hxgen, IntermediateField.restrictScalars_top]
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [p', newp, Fin.lastCases_last]
        show _ * x 0 = ξ + x 1 * _
        rw [hξ, IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s]
        ring
      | cast i =>
        have h := congrArg (algebraMap L Ω) (hrel i)
        simp only [p', Fin.lastCases_castSucc, map_mul, map_add, Function.comp_apply] at h ⊢
        rw [IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K L Ω s,
          ← IsScalarTower.algebraMap_apply E F Ω, ← IsScalarTower.algebraMap_apply E F Ω,
          ← IsScalarTower.algebraMap_apply E F Ω, IsScalarTower.algebraMap_apply E L Ω,
          IsScalarTower.algebraMap_apply E L Ω (p i 2),
          IsScalarTower.algebraMap_apply E L Ω (p i 1)]
        exact h

end Algebra





section MinimalPrimeHelpers
variable (R : Type*) [CommSemiring R]

noncomputable def localizationProdMap :
    R →+* (∀ p : minimalPrimes R, @Localization.AtPrime R _ p.1 p.2.isPrime) :=
  RingHom.pi (fun p =>
    haveI : p.val.IsPrime := p.property.isPrime
    algebraMap R (Localization.AtPrime (p.val : Ideal R)))

@[simp]
theorem localizationProdMap_apply (x : R) (p : minimalPrimes R) :
    haveI := p.2.isPrime
    localizationProdMap R x p = algebraMap R (Localization.AtPrime p.1) x :=
  rfl

def zeroDivisorSet : Set R := { x : R | ∃ y : R, y ≠ 0 ∧ x * y = 0 }

variable {R} in

theorem mem_zeroDivisorSet {x : R} : x ∈ zeroDivisorSet R ↔ ∃ y, y ≠ 0 ∧ x * y = 0 := Iff.rfl

lemma nilradical_eq_sInf_minimalPrimes :
    nilradical R = sInf (minimalPrimes R) := by
  rw [nilradical_eq_sInf]
  refine le_antisymm (le_sInf fun p hp ↦ sInf_le hp.isPrime) (le_sInf fun p hp ↦ ?_)
  have : p.IsPrime := hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  exact (sInf_le hq).trans hqp

lemma sInf_minimalPrimes_eq_bot [IsReduced R] :
    sInf (minimalPrimes R) = (⊥ : Ideal R) :=
  (nilradical_eq_sInf_minimalPrimes R).symm.trans (nilradical_eq_zero R)

lemma eq_zero_iff_mem_all_minimalPrimes [IsReduced R] (x : R) :
    x = 0 ↔ ∀ p ∈ minimalPrimes R, x ∈ p := by
  refine ⟨fun hx p _ ↦ hx ▸ p.zero_mem, fun hx ↦ ?_⟩
  have hmem : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
  rwa [sInf_minimalPrimes_eq_bot, Ideal.mem_bot] at hmem

lemma krullDimLE_localization_atPrime_minimal
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    Ring.KrullDimLE 0 (Localization.AtPrime p) :=
  have := hp.isPrime
  .of_isLocalization p hp _

lemma isField_localizationAtPrime_of_minimal (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    IsField (Localization.AtPrime p) := by
  have := hp.isPrime
  have := krullDimLE_localization_atPrime_minimal R p hp
  exact Ring.KrullDimLE.isField_of_isReduced

lemma algebraMap_eq_zero_iff_atPrime
    (p : Ideal R) [p.IsPrime] (x : R) :
    (algebraMap R (Localization.AtPrime p)) x = 0 ↔
      ∃ s : p.primeCompl, (s : R) * x = 0 :=
  IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x

lemma algebraMap_eq_zero_of_mem_minimalPrime (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (x : R) (hx : x ∈ p) :
    haveI : p.IsPrime := hp.isPrime
    (algebraMap R (Localization.AtPrime p)) x = 0 := by
  have := hp.isPrime
  have hField := isField_localizationAtPrime_of_minimal R p hp
  by_contra hne
  obtain ⟨b, hb⟩ := hField.mul_inv_cancel hne
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mp
    ⟨⟨_, b, hb, (hField.mul_comm _ _).trans hb⟩, rfl⟩ hx

lemma mem_prime_of_smul_eq_zero
    (p : Ideal R) [hp : p.IsPrime] (x s : R) (hs : s ∉ p) (h : s * x = 0) :
    x ∈ p :=
  (hp.mem_or_mem (h ▸ p.zero_mem : s * x ∈ p)).resolve_left hs

theorem localizationProdMap_injective (R : Type*) [CommRing R] [IsReduced R] :
    Function.Injective (localizationProdMap R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (eq_zero_iff_mem_all_minimalPrimes R x).mpr fun p hp ↦ ?_
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp (by simpa using congrFun hx ⟨p, hp⟩)
  exact mem_prime_of_smul_eq_zero R p x s s.property hs

theorem minimal_prime_reduced_localization_isField
    (R : Type*) [CommRing R] [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) :
    IsField (Localization.AtPrime p) := by
  exact isField_localizationAtPrime_of_minimal R p hp
end MinimalPrimeHelpers

section SeparableBaseChange
section

open scoped TensorProduct

namespace Stacks.GeometricallyReduced.SeparableBaseChange

theorem _root_.isReduced_congr {R : Type*} {S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : IsReduced R ↔ IsReduced S :=
  ⟨fun _ => isReduced_of_injective e.symm e.symm.injective,
    fun _ => isReduced_of_injective e e.injective⟩

private theorem isReduced_tensorProduct_comm {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] : IsReduced (A ⊗[R] B) ↔ IsReduced (B ⊗[R] A) :=
  isReduced_congr (Algebra.TensorProduct.comm R A B).toRingEquiv

theorem isReduced_tensorProduct_of_injective_left {R S A B : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (h : IsReduced (B ⊗[R] S)) :
    IsReduced (A ⊗[R] S) :=
  have := h
  isReduced_of_injective (Algebra.TensorProduct.map f (AlgHom.id R S))
    (Module.Flat.rTensor_preserves_injective_linearMap _ hf)

theorem isReduced_tensorProduct_of_injective_right {R A S B : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] [CommRing S] [CommRing B] [Algebra R S]
    [Algebra R B] (f : S →ₐ[R] B) (hf : Function.Injective f) (h : IsReduced (A ⊗[R] B)) :
    IsReduced (A ⊗[R] S) :=
  have := h
  isReduced_of_injective (Algebra.TensorProduct.map (AlgHom.id R A) f)
    (Module.Flat.lTensor_preserves_injective_linearMap _ hf)

theorem isReduced_tensorProduct_of_forall_fg_intermediateField
    {k L S : Type*} [Field k] [Field L] [Algebra k L] [CommRing S] [Algebra k S]
    (H : ∀ F : IntermediateField k L, F.FG → IsReduced (↥F ⊗[k] S)) :
    IsReduced (L ⊗[k] S) := by
  rw [isReduced_tensorProduct_comm]
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun B hB ↦ ?_
  obtain ⟨s, rfl⟩ := hB
  have hle : Algebra.adjoin k (s : Set L) ≤ (IntermediateField.adjoin k (s : Set L)).toSubalgebra :=
    IntermediateField.algebra_adjoin_le_adjoin k _
  refine isReduced_tensorProduct_of_injective_right (Subalgebra.inclusion hle)
    (Subalgebra.inclusion_injective hle) ?_
  rw [isReduced_tensorProduct_comm]
  exact H _ ⟨s, rfl⟩

theorem isReduced_tensorProduct_of_isNoetherianRing_of_finiteDimensional
    {F B C : Type*} [Field F] [Field B] [Algebra F B] [Algebra.IsSeparable F B]
    [FiniteDimensional F B] [CommRing C] [Algebra F C] [IsReduced C] [IsNoetherianRing C] :
    IsReduced (B ⊗[F] C) := by
  classical
  have : ∀ q : minimalPrimes C, (q : Ideal C).IsPrime := fun q ↦ q.2.1.1
  have : Fintype (minimalPrimes C) := (minimalPrimes.finite_of_isNoetherianRing C).fintype
  set L : minimalPrimes C → Type _ := fun q ↦ Localization.AtPrime (q : Ideal C)
  have hfac : ∀ q, IsReduced (B ⊗[F] L q) := fun q ↦ by
    let _ : Field (L q) := (minimal_prime_reduced_localization_isField C _ q.2).toField
    have : Algebra.FormallyUnramified F B := Algebra.FormallyUnramified.of_isSeparable F B
    rw [isReduced_tensorProduct_comm]
    exact Algebra.FormallyUnramified.isReduced_of_field (L q) _
  refine isReduced_tensorProduct_of_injective_right
    ((Algebra.ofId C (∀ q, L q)).restrictScalars F)
    (fun x y hxy ↦ localizationProdMap_injective C
      (funext fun q ↦ by simpa using congrFun hxy q)) ?_
  exact (isReduced_congr (Algebra.TensorProduct.piRight F F B L).toRingEquiv).2 inferInstance

theorem isReduced_tensorProduct_of_finiteDimensional
    {F B T : Type*} [Field F] [Field B] [Algebra F B] [Algebra.IsSeparable F B]
    [FiniteDimensional F B] [CommRing T] [Algebra F T] [IsReduced T] :
    IsReduced (B ⊗[F] T) := by
  refine IsReduced.tensorProduct_of_flat_of_forall_fg fun C hC ↦ ?_
  have : Algebra.FiniteType F ↥C := (Subalgebra.fg_iff_finiteType C).mp hC
  have : IsNoetherianRing ↥C := Algebra.FiniteType.isNoetherianRing F ↥C
  have : IsReduced ↥C := isReduced_of_injective C.val Subtype.val_injective
  exact isReduced_tensorProduct_of_isNoetherianRing_of_finiteDimensional

theorem isReduced_tensorProduct_of_isSeparable
    {F K T : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsSeparable F K]
    [CommRing T] [Algebra F T] [IsReduced T] :
    IsReduced (K ⊗[F] T) := by
  refine isReduced_tensorProduct_of_forall_fg_intermediateField fun M hM ↦ ?_
  obtain ⟨s, rfl⟩ := hM
  have : FiniteDimensional F ↥(IntermediateField.adjoin F (s : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  exact isReduced_tensorProduct_of_finiteDimensional

end Stacks.GeometricallyReduced.SeparableBaseChange
end
end SeparableBaseChange

section RationalFunctionReducedness
universe u v w
namespace Stacks.GeometricallyReduced.TestFields

open scoped TensorProduct
open Stacks.GeometricallyReduced.SeparableBaseChange

noncomputable local instance : type_of% @Algebra.TensorProduct.rightAlgebra := @Algebra.TensorProduct.rightAlgebra

private theorem isReduced_tensorProduct_of_isLocalization {k T : Type*} {R A : Type w} [Field k]
    [CommRing R] [CommRing A] [CommRing T] [Algebra k R] [Algebra k A] [Algebra k T] [Algebra R A]
    [IsScalarTower k R A] (M : Submonoid R) [IsLocalization M A] (h : IsReduced (R ⊗[k] T)) :
    IsReduced (A ⊗[k] T) := by
  rw [isReduced_congr (Algebra.TensorProduct.cancelBaseChange k R A A T).symm.toRingEquiv]
  exact isReduced_localizationPreserves (Algebra.algebraMapSubmonoid (R ⊗[k] T) M) _ h

theorem isReduced_tensorProduct_fractionRing_mvPolynomial (k : Type u) [Field k]
    (σ : Type v) (S : Type w) [CommRing S] [Algebra k S] [IsReduced S] :
    IsReduced (FractionRing (MvPolynomial σ k) ⊗[k] S) := by
  have h : IsReduced (MvPolynomial σ k ⊗[k] S) :=
    isReduced_of_injective
      ((Algebra.TensorProduct.comm k (MvPolynomial σ k) S).trans
        ((MvPolynomial.algebraTensorAlgEquiv k S).restrictScalars k)) (AlgEquiv.injective _)
  exact isReduced_tensorProduct_of_isLocalization (nonZeroDivisors (MvPolynomial σ k)) h

end Stacks.GeometricallyReduced.TestFields
end RationalFunctionReducedness

section HypersurfaceTensorEquiv
open scoped TensorProduct
namespace MvPolynomial
noncomputable def quotientSpanTensorRingEquiv (D : Type*) [CommRing D] (ι : Type*) (k : Type*)
    [CommRing k] [Algebra D k] (P : MvPolynomial ι D) :
    (MvPolynomial ι D ⧸ Ideal.span {P}) ⊗[D] k ≃+*
      MvPolynomial ι k ⧸ Ideal.span {P.map (algebraMap D k)} :=
  let e : MvPolynomial ι D ⊗[D] k ≃+* MvPolynomial ι k :=
    (Algebra.TensorProduct.comm D (MvPolynomial ι D) k).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv D k).toRingEquiv
  have hmap : Ideal.span {P.map (algebraMap D k)} =
      ((Ideal.span {P}).map
        (algebraMap (MvPolynomial ι D) (MvPolynomial ι D ⊗[D] k))).map (e : _ →+* _) := by
    rw [Ideal.map_map, Ideal.map_span]
    congr 1
    simp only [Set.image_singleton, Set.singleton_eq_singleton_iff]
    change _ = e (algebraMap (MvPolynomial ι D) (MvPolynomial ι D ⊗[D] k) P)
    simp [e, Algebra.TensorProduct.algebraMap_apply]
  (Algebra.TensorProduct.quotientTensorEquiv (R := D) D k (MvPolynomial ι D)
    (Ideal.span {P})).toRingEquiv.trans (Ideal.quotientEquiv _ _ e hmap)
end MvPolynomial
end HypersurfaceTensorEquiv

section MinpolyAbsoluteIrreducibility
section

open Polynomial TensorProduct

namespace Polynomial

variable {E L : Type*} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
  [IsScalarTower E E[X] L]

theorem aeval_equivMvPolynomial (η : L) (f : Polynomial E[X]) :
    MvPolynomial.aeval ![algebraMap E[X] L X, η] (Bivariate.equivMvPolynomial E f) =
      aeval η f := by
  have h : (MvPolynomial.aeval ![algebraMap E[X] L X, η]).comp
      (Bivariate.equivMvPolynomial E).toAlgHom = (aeval η).restrictScalars E := by
    ext <;> simp
  exact DFunLike.congr_fun h f

variable [Module.IsTorsionFree E[X] L]

theorem aeval_equivMvPolynomial_eq_zero_iff {η : L} (hη : IsIntegral E[X] η)
    (f : MvPolynomial (Fin 2) E) :
    MvPolynomial.aeval ![algebraMap E[X] L X, η] f = 0 ↔
      Bivariate.equivMvPolynomial E (minpoly E[X] η) ∣ f := by
  obtain ⟨f, rfl⟩ := (Bivariate.equivMvPolynomial E).surjective f
  rw [aeval_equivMvPolynomial, minpoly.isIntegrallyClosed_dvd_iff hη, map_dvd_iff]

theorem irreducible_map_equivMvPolynomial_minpoly (Ω : Type*) [Field Ω] [Algebra E Ω]
    [IsDomain (L ⊗[E] Ω)] {η : L} (hη : IsIntegral E[X] η) :
    Irreducible ((Bivariate.equivMvPolynomial E (minpoly E[X] η)).map (algebraMap E Ω)) := by
  set R := Bivariate.equivMvPolynomial E (minpoly E[X] η)
  let q : MvPolynomial (Fin 2) E →ₐ[E] L := MvPolynomial.aeval ![algebraMap E[X] L X, η]
  have hker : ∀ f, q f = 0 ↔ f ∈ Ideal.span {R} := fun f =>
    (aeval_equivMvPolynomial_eq_zero_iff hη f).trans Ideal.mem_span_singleton.symm
  let q' : (MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) →ₐ[E] L :=
    Ideal.Quotient.liftₐ (Ideal.span {R}) q fun f hf => (hker f).mpr hf
  have hq' : Function.Injective q' := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker f).mp ha)
  have : IsDomain ((MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) ⊗[E] Ω) :=
    (Module.Flat.rTensor_preserves_injective_linearMap q'.toLinearMap hq').isDomain
      (Algebra.TensorProduct.map q' (AlgHom.id E Ω)).toRingHom
  let e := MvPolynomial.quotientSpanTensorRingEquiv E (Fin 2) Ω R
  have : IsDomain (MvPolynomial (Fin 2) Ω ⧸ Ideal.span {R.map (algebraMap E Ω)}) :=
    e.symm.toMulEquiv.isDomain ((MvPolynomial (Fin 2) E ⧸ Ideal.span {R}) ⊗[E] Ω)
  have hprime : (Ideal.span {R.map (algebraMap E Ω)}).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hR : R ≠ 0 := by
    simpa [R] using minpoly.ne_zero hη
  have hne : R.map (algebraMap E Ω) ≠ 0 := fun h =>
    hR (MvPolynomial.map_injective _ (algebraMap E Ω).injective (by rw [h, map_zero]))
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

end Polynomial

namespace Polynomial

universe u

variable {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
  [IsScalarTower E E[X] L]

theorem isDomain_tensorProduct_algebraicClosure_of_separable_root
    [hL : Algebra.IsGeometricallyIrreducible E L] (hτ : Transcendental E (algebraMap E[X] L X))
    {η : L} (hgen : IntermediateField.adjoin E {algebraMap E[X] L X, η} = ⊤) {Q : E[X][X]}
    (hQ : aeval η Q = 0) (hQ' : aeval η (derivative Q) ≠ 0) :
    IsDomain (L ⊗[E] AlgebraicClosure E) := by
  set τ := algebraMap E[X] L X
  set N := IntermediateField.adjoin E {τ}
  let φ : E[X] →ₐ[E] N := aeval (⟨τ, IntermediateField.mem_adjoin_simple_self E τ⟩ : N)
  let : Algebra E[X] N := φ.toRingHom.toAlgebra
  have hsc : IsScalarTower.toAlgHom E E[X] L = aeval τ := by
    apply Polynomial.algHom_ext
    simp [τ]
  have h2 : ∀ p : E[X], algebraMap E[X] L p = aeval τ p := fun p => DFunLike.congr_fun hsc p
  have hcomp : ∀ p : E[X], algebraMap N L (φ p) = algebraMap E[X] L p := by
    intro p
    rw [h2, ← aeval_algebraMap_apply]
    rfl
  have : IsScalarTower E[X] N L := IsScalarTower.of_algebraMap_eq fun p => (hcomp p).symm
  have hφinj : Function.Injective (algebraMap E[X] N) := by
    intro a b hab
    have := congrArg (algebraMap N L) hab
    change algebraMap N L (φ a) = algebraMap N L (φ b) at this
    rw [hcomp, hcomp, h2, h2] at this
    exact (transcendental_iff_injective.mp hτ) this
  have hQ0 : Q ≠ 0 := fun h => hQ' (by simp [h])
  have hsepη : IsSeparable N η := by
    have hroot : aeval η (Q.map (algebraMap E[X] N)) = 0 := by
      rw [aeval_map_algebraMap, hQ]
    have hint : IsIntegral N η :=
      (IsAlgebraic.isIntegral ⟨_, (Polynomial.map_ne_zero_iff hφinj).mpr hQ0, hroot⟩)
    obtain ⟨h, hh⟩ := minpoly.dvd N η hroot
    have h1 : aeval η (derivative (Q.map (algebraMap E[X] N))) ≠ 0 := by
      rwa [derivative_map, aeval_map_algebraMap]
    rw [hh, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero] at h1
    have h2 : derivative (minpoly N η) ≠ 0 := fun h0 => h1 (by rw [h0, map_zero, zero_mul])
    exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr h2
  have htop : IntermediateField.adjoin N {η} = ⊤ := by
    apply IntermediateField.restrictScalars_injective E
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen,
      Set.singleton_union]
  have hsepL : Algebra.IsSeparable N L := by
    have h := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable N L).mpr hsepη
    rw [htop] at h
    exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv
  have hind : AlgebraicIndependent E ((↑) : ({τ} : Set L) → L) :=
    algebraicIndependent_unique_type_iff.mpr hτ
  let e : FractionRing (MvPolynomial (({τ} : Set L) : Type u) E) ≃ₐ[E] N :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq (by rw [Subtype.range_coe]))
  have hNR : IsReduced (N ⊗[E] AlgebraicClosure E) :=
    (isReduced_congr (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).toRingEquiv).2
      (Stacks.GeometricallyReduced.TestFields.isReduced_tensorProduct_fractionRing_mvPolynomial
        E (({τ} : Set L) : Type u) (AlgebraicClosure E))
  have hLR : IsReduced (L ⊗[E] AlgebraicClosure E) := by
    rw [isReduced_congr
      (Algebra.TensorProduct.cancelBaseChange E N L L (AlgebraicClosure E)).symm.toRingEquiv]
    exact Stacks.GeometricallyReduced.SeparableBaseChange.isReduced_tensorProduct_of_isSeparable
  have hbot : (⊥ : Ideal (L ⊗[E] AlgebraicClosure E)).IsPrime := by
    rw [← nilradical_eq_bot_iff.mpr hLR]
    exact PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp
      ((Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct E
        L).mp hL _)
  exact .of_bot_isPrime _

end Polynomial
end
end MinpolyAbsoluteIrreducibility



/-!
The tensor-domain prerequisite is copied unchanged from
AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125,
StacksFrontier/RingTheory/GeometricallyIrreducible/SeparableClosure/SeparableTensor.lean,
Apache-2.0. The subsequent irreducibility and minimal-polynomial preservation proofs
are new. Omit the prerequisite when appending to the compact Bertini packet.
This is an unverified candidate.
-/
open scoped TensorProduct

namespace Polynomial
open scoped TensorProduct

/-- Irreducibility survives an arbitrary purely transcendental scalar extension. -/
theorem irreducible_map_fractionRing_mvPolynomial
    (k : Type*) [Field k] (ι : Type*) {f : k[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap k (FractionRing (MvPolynomial ι k)))) := by
  classical
  let N := FractionRing (MvPolynomial ι k)
  letI : Fact (Irreducible f) := ⟨hf⟩
  haveI : IsDomain (AdjoinRoot f ⊗[k] N) :=
    finite_separableClosure_kernel_aux_domain k ι (AdjoinRoot f)
  haveI : IsDomain (N ⊗[k] AdjoinRoot f) :=
    (Algebra.TensorProduct.comm k N (AdjoinRoot f)).toMulEquiv.isDomain
      (AdjoinRoot f ⊗[k] N)
  let q : (N ⊗[k] k)[X] :=
    f.map (Algebra.TensorProduct.includeRight : k →ₐ[k] N ⊗[k] k).toRingHom
  let e : N ⊗[k] k ≃ₐ[N] N := Algebra.TensorProduct.rid k N N
  have hmap : q.map e.toRingHom = f.map (algebraMap k N) := by
    dsimp only [q]
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [e, Algebra.TensorProduct.includeRight_apply, Algebra.smul_def]
  let e1 : N ⊗[k] AdjoinRoot f ≃ₐ[N] AdjoinRoot q :=
    AdjoinRoot.tensorAlgEquiv (R := k) (S := k) (T := N) f q rfl
  let e2 : AdjoinRoot q ≃ₐ[N] AdjoinRoot (f.map (algebraMap k N)) :=
    AdjoinRoot.mapAlgEquiv e q _ (Associated.of_eq hmap)
  haveI : IsDomain (AdjoinRoot (f.map (algebraMap k N))) :=
    (e1.trans e2).symm.toMulEquiv.isDomain (N ⊗[k] AdjoinRoot f)
  have hprime : (Ideal.span {f.map (algebraMap k N)} : Ideal N[X]).IsPrime :=
    (Ideal.Quotient.isDomain_iff_prime _).mp
      (inferInstanceAs (IsDomain (AdjoinRoot (f.map (algebraMap k N)))))
  have hne : f.map (algebraMap k N) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k N).injective).mpr hf.ne_zero
  exact ((Ideal.span_singleton_prime hne).mp hprime).irreducible

/-- A field generated by algebraically independent elements preserves irreducibility. -/
theorem irreducible_map_adjoin_of_algebraicIndependent
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    {ι : Type*} {r : ι → L} (hr : AlgebraicIndependent k r)
    {f : k[X]} (hf : Irreducible f) :
    Irreducible (f.map (algebraMap k (IntermediateField.adjoin k (Set.range r)))) := by
  let N := FractionRing (MvPolynomial ι k)
  let e : N ≃ₐ[k] IntermediateField.adjoin k (Set.range r) := hr.aevalEquivField
  have hmap : (f.map (algebraMap k N)).map e.toRingHom =
      f.map (algebraMap k (IntermediateField.adjoin k (Set.range r))) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    exact congrArg
      (fun z : IntermediateField.adjoin k (Set.range r) => (z : L)) (e.commutes x)
  rw [← hmap]
  exact (irreducible_map_fractionRing_mvPolynomial k ι hf).map (Polynomial.mapAlgEquiv e)

/-- The whole monic polynomial remains the minimal polynomial after adjoining
independent parameters; this rules out replacing it by a proper generic factor. -/
theorem minpoly_eq_map_adjoin_of_algebraicIndependent
    {k L : Type*} [Field k] [Field L] [Algebra k L]
    {ι : Type*} {r : ι → L} (hr : AlgebraicIndependent k r)
    {f : k[X]} (hf : Irreducible f) (hm : f.Monic) {y : L} (hy : aeval y f = 0) :
    minpoly (IntermediateField.adjoin k (Set.range r)) y =
      f.map (algebraMap k (IntermediateField.adjoin k (Set.range r))) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
    (irreducible_map_adjoin_of_algebraicIndependent hr hf)
  · rwa [aeval_map_algebraMap]
  · exact hm.map _

end Polynomial


/-!
Exact coordinate-field identity for the generic-line minimal-polynomial bridge.
New proof using only pinned Mathlib. This is an unverified candidate.
-/

namespace ProfiniteDomain.GenericLine

/-- The generic line base field is exactly the original coordinate field with the
independent denominator and slope parameters adjoined. The intercepts contribute
no additional generators after the line variable is adjoined. -/
theorem coordinate_field_eq
    {k K E L : Type*} [Field k] [Field K] [Field E] [Field L]
    [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
    [IsScalarTower k K L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → K) (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0)) :
    (IntermediateField.adjoin E {algebraMap K L (t 0)}).restrictScalars k =
      IntermediateField.adjoin k
        (Set.range (algebraMap K L ∘ t) ∪
          Set.range (fun q : Fin n × Fin 2 =>
            algebraMap E L (p q.1 q.2.castSucc))) := by
  classical
  let τ := algebraMap K L (t 0)
  let N := IntermediateField.adjoin E {τ}
  let D := IntermediateField.adjoin k
    (Set.range (algebraMap K L ∘ t) ∪
      Set.range (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
  have htD (i : Fin (n + 1)) : algebraMap K L (t i) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_left _ ⟨i, rfl⟩)
  have hrD (q : Fin n × Fin 2) : algebraMap E L (p q.1 q.2.castSucc) ∈ D :=
    IntermediateField.subset_adjoin k _ (Set.mem_union_right _ ⟨q, rfl⟩)
  have hp0 (i : Fin n) : p i 0 ≠ 0 := by
    intro h
    have hX : (MvPolynomial.X (i, (0 : Fin 3)) : MvPolynomial (Fin n × Fin 3) k) = 0 :=
      hpind (by simp [h])
    exact MvPolynomial.X_ne_zero (i, (0 : Fin 3)) hX
  have hpD (q : Fin n × Fin 3) : algebraMap E L (p q.1 q.2) ∈ D := by
    rcases q with ⟨i, j⟩
    fin_cases j
    · exact hrD (i, 0)
    · exact hrD (i, 1)
    · have heq : algebraMap E L (p i 2) =
          algebraMap K L (t i.succ) * algebraMap E L (p i 0) -
            algebraMap E L (p i 1) * τ := by
        rw [hrel]
        dsimp only [τ]
        ring
      change algebraMap E L (p i 2) ∈ D
      rw [heq]
      exact D.sub_mem (D.mul_mem (htD i.succ) (hrD (i, 0)))
        (D.mul_mem (hrD (i, 1)) (htD 0))
  have hE : ∀ e : E, algebraMap E L e ∈ D := by
    have hp_le : IntermediateField.adjoin k
        (Set.range (algebraMap E L ∘ (fun q : Fin n × Fin 3 => p q.1 q.2))) ≤ D :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hpD q)
    intro e
    have he : e ∈ IntermediateField.adjoin k
        (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) :=
      hpgen ▸ IntermediateField.mem_top
    have hmap : IsScalarTower.toAlgHom k E L e ∈
        (IntermediateField.adjoin k
          (Set.range fun q : Fin n × Fin 3 => p q.1 q.2)).map
            (IsScalarTower.toAlgHom k E L) := ⟨e, he, rfl⟩
    rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
    exact hp_le hmap
  have hτN : τ ∈ N := IntermediateField.mem_adjoin_simple_self E τ
  have htN (i : Fin (n + 1)) : algebraMap K L (t i) ∈ N := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hτN
    · have h0 : algebraMap E L (p j 0) ≠ 0 := fun h =>
        hp0 j ((algebraMap E L).injective (h.trans (map_zero _).symm))
      have heq : algebraMap K L (t j.succ) =
          (algebraMap E L (p j 2) + algebraMap E L (p j 1) * τ) /
            algebraMap E L (p j 0) :=
        (eq_div_iff h0).mpr (hrel j)
      rw [heq]
      exact N.div_mem
        (N.add_mem (N.algebraMap_mem (p j 2))
          (N.mul_mem (N.algebraMap_mem (p j 1)) hτN))
        (N.algebraMap_mem (p j 0))
  change N.restrictScalars k = D
  refine le_antisymm ?_ ?_
  · have hND : N.toSubfield ≤ D.toSubfield :=
      IntermediateField.adjoin_le_subfield E {τ}
        (by rintro _ ⟨e, rfl⟩; exact hE e)
        (Set.singleton_subset_iff.mpr (htD 0))
    exact fun z hz => hND hz
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨q, rfl⟩)
    · exact htN i
    · exact N.algebraMap_mem (p q.1 q.2.castSucc)

end ProfiniteDomain.GenericLine



namespace ProfiniteDomain.GenericLine

open Polynomial

/-- The literal polynomial substitution defined by scaled affine lines. -/
noncomputable def genericLinePolynomialCoordinates {E : Type*} [Field E] {n : ℕ}
    (p : Fin n → Fin 3 → E) : Fin (n + 1) → E[X] :=
  Fin.cons X fun i => C (p i 2 / p i 0) + C (p i 1 / p i 0) * X

/-- The equality of the two fields generated by the original coordinates and the
line parameters, with the coefficient field restriction made explicit. -/
theorem adjoin_parameters_restrictScalars
    {k M L : Type*} [Field k] [Field M] [Field L]
    [Algebra k M] [Algebra k L] [Algebra M L] [IsScalarTower k M L]
    {ι : Type*} {t : ι → M}
    (ht : IntermediateField.adjoin k (Set.range t) = ⊤) (T : Set L) :
    IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ T) =
      (IntermediateField.adjoin M T).restrictScalars k := by
  set D := IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ T)
  refine le_antisymm ?_ fun z hz => ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | hT)
    · exact IntermediateField.algebraMap_mem _ (t i)
    · exact IntermediateField.subset_adjoin M T hT
  · have hM : ∀ e : M, algebraMap M L e ∈ D := by
      intro e
      have he : e ∈ IntermediateField.adjoin k (Set.range t) :=
        ht ▸ IntermediateField.mem_top
      have hmap : IsScalarTower.toAlgHom k M L e ∈
          (IntermediateField.adjoin k (Set.range t)).map
            (IsScalarTower.toAlgHom k M L) := ⟨e, he, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at hmap
      exact IntermediateField.adjoin.mono k _ _ Set.subset_union_left hmap
    have hle : (IntermediateField.adjoin M T).toSubfield ≤ D.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨e, rfl⟩ | hT)
      · exact hM e
      · exact IntermediateField.subset_adjoin k _ (Set.mem_union_right _ hT)
    exact hle hz

/-- Evaluating the generic substitution recovers every original coordinate. -/
theorem eval_genericLinePolynomialCoordinates
    {k M E L : Type*} [Field k] [Field M] [Field E] [Field L]
    [Algebra k M] [Algebra k E] [Algebra k L] [Algebra M L] [Algebra E L]
    [IsScalarTower k M L] [IsScalarTower k E L]
    {n : ℕ} {t : Fin (n + 1) → M} {p : Fin n → Fin 3 → E}
    (hp : ∀ i, p i 0 ≠ 0)
    (hrel : ∀ i, algebraMap M L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap M L (t 0))
    (f : MvPolynomial (Fin (n + 1)) k) :
    aeval (algebraMap M L (t 0))
        (MvPolynomial.aeval (genericLinePolynomialCoordinates p) f) =
      algebraMap M L (MvPolynomial.aeval t f) := by
  have key :
      ((aeval (algebraMap M L (t 0))).restrictScalars k).comp
          (MvPolynomial.aeval (genericLinePolynomialCoordinates p)) =
        (IsScalarTower.toAlgHom k M L).comp (MvPolynomial.aeval t) := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [genericLinePolynomialCoordinates]
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X,
        genericLinePolynomialCoordinates, Fin.cons_succ, AlgHom.restrictScalars_apply,
        map_add, map_mul, aeval_C, aeval_X, IsScalarTower.coe_toAlgHom', map_div₀]
      rw [div_mul_eq_mul_div, ← add_div,
        div_eq_iff ((map_ne_zero_iff _ (algebraMap E L).injective).mpr (hp j)), hrel j]
  exact DFunLike.congr_fun key f

/-- The entire generic line polynomial stays irreducible. The pure-transcendental
parameter field is identified with E(t₀), so no proper irreducible factor is selected. -/
theorem genericLine_wholePolynomial_irreducible
    {k M E L : Type*} [Field k] [Field M] [Field E] [Field L]
    [Algebra k M] [Algebra k E] [Algebra k L] [Algebra M L] [Algebra E L]
    [IsScalarTower k M L] [IsScalarTower k E L]
    {n : ℕ} (t : Fin (n + 1) → M) (p : Fin n → Fin 3 → E)
    (htgen : IntermediateField.adjoin k (Set.range t) = ⊤)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hrind : AlgebraicIndependent M
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
    (hrel : ∀ i, algebraMap M L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap M L (t 0))
    (hτ : Transcendental E (algebraMap M L (t 0)))
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hPm : P.Monic)
    (hPi : Irreducible (P.map (MvPolynomial.aeval t).toRingHom)) :
    Irreducible (P.map
      (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom) := by
  classical
  let τ := algebraMap M L (t 0)
  let r : Fin n × Fin 2 → L := fun q => algebraMap E L (p q.1 q.2.castSucc)
  let N := IntermediateField.adjoin M (Set.range r)
  let S := IntermediateField.adjoin E {τ}
  have hN :
      IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ Set.range r) =
        N.restrictScalars k :=
    adjoin_parameters_restrictScalars htgen (Set.range r)
  have hS : S.restrictScalars k =
      IntermediateField.adjoin k (Set.range (algebraMap M L ∘ t) ∪ Set.range r) :=
    coordinate_field_eq t p hpind hpgen hrel
  have hmem (z : L) : z ∈ N ↔ z ∈ S := by
    change z ∈ N.restrictScalars k ↔ z ∈ S.restrictScalars k
    rw [← hN, hS]
  let e : N ≃+* S :=
    { toFun := fun z => ⟨z, (hmem z).mp z.property⟩
      invFun := fun z => ⟨z, (hmem z).mpr z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let φ : E[X] →ₐ[E] S :=
    aeval (⟨τ, IntermediateField.mem_adjoin_simple_self E τ⟩ : S)
  have hφ (f : E[X]) : algebraMap S L (φ f) = aeval τ f := by
    rw [← aeval_algebraMap_apply]
    rfl
  have hφinj : Function.Injective φ := by
    intro a b hab
    apply transcendental_iff_injective.mp hτ
    have h := congrArg (algebraMap S L) hab
    rwa [hφ, hφ] at h
  let Q := P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom
  let f := P.map (MvPolynomial.aeval t).toRingHom
  have hi : Irreducible (f.map (algebraMap M N)) :=
    Polynomial.irreducible_map_adjoin_of_algebraicIndependent hrind hPi
  have hmap : Q.map φ.toRingHom = (f.map (algebraMap M N)).map e.toRingHom := by
    apply Polynomial.map_injective (algebraMap S L) (algebraMap S L).injective
    simp only [Q, f, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro a
    change algebraMap S L
        (φ (MvPolynomial.aeval (genericLinePolynomialCoordinates p) a)) =
      algebraMap S L (e (algebraMap M N (MvPolynomial.aeval t a)))
    rw [hφ]
    change aeval τ (MvPolynomial.aeval (genericLinePolynomialCoordinates p) a) =
      algebraMap M L (MvPolynomial.aeval t a)
    exact eval_genericLinePolynomialCoordinates (fun i => hpind.ne_zero (i, 0)) hrel a
  apply (hPm.map _).isPrimitive.irreducible_of_irreducible_map_of_injective hφinj
  rw [hmap]
  exact hi.map (Polynomial.mapEquiv e)

end ProfiniteDomain.GenericLine

namespace Polynomial

universe u

/-- Over an integrally closed domain, a monic irreducible polynomial vanishing at
an element of a torsion-free domain is its entire minimal polynomial. -/
theorem eq_minpoly_of_irreducible_monic_integrallyClosed
    {R A : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A]
    {p : R[X]} {y : A} (hi : Irreducible p) (hm : p.Monic)
    (hy : aeval y p = 0) : p = minpoly R y := by
  have hint : IsIntegral R y := ⟨p, hm, hy⟩
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hint hy
  exact eq_of_monic_of_associated hm (minpoly.monic hint) <|
    mul_one (minpoly R y) ▸ hq.symm ▸ Associated.mul_left _
      (associated_one_iff_isUnit.2 <|
        (hi.isUnit_or_isUnit hq).resolve_left (minpoly.not_isUnit R y))

/-- Joining whole-polynomial irreducibility with the verified geometric tensor
bridge gives absolute irreducibility of that same plane polynomial. -/
theorem absolutelyIrreducible_of_whole_monic_separable_root
    {E L : Type u} [Field E] [Field L] [Algebra E L] [Algebra E[X] L]
    [IsScalarTower E E[X] L] [Module.IsTorsionFree E[X] L]
    [Algebra.IsGeometricallyIrreducible E L]
    (hτ : Transcendental E (algebraMap E[X] L X))
    {y : L} (hgen : IntermediateField.adjoin E {algebraMap E[X] L X, y} = ⊤)
    {Q : E[X][X]} (hi : Irreducible Q) (hm : Q.Monic)
    (hy : aeval y Q = 0) (hsep : aeval y (derivative Q) ≠ 0) :
    Irreducible ((Bivariate.equivMvPolynomial E Q).map
      (algebraMap E (AlgebraicClosure E))) := by
  haveI : IsDomain (L ⊗[E] AlgebraicClosure E) :=
    isDomain_tensorProduct_algebraicClosure_of_separable_root hτ hgen hy hsep
  rw [eq_minpoly_of_irreducible_monic_integrallyClosed hi hm hy]
  exact irreducible_map_equivMvPolynomial_minpoly (AlgebraicClosure E) ⟨Q, hm, hy⟩

end Polynomial



/-! Coordinate-field inputs for the actual primitive generic-line construction.
The fraction-field setup follows PrimitiveHypersurfaceModel.lean from
AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125, Apache-2.0.
The generation and irreducibility declarations below are new. -/

namespace ProfiniteDomain.GenericLine
open Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}

/-- The original coordinates as elements of their generated field. -/
def coordinatesInAdjoin (t : ι → K) :
    ι → IntermediateField.adjoin k (Set.range t) :=
  fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩

theorem coordinatesInAdjoin_generate (t : ι → K) :
    IntermediateField.adjoin k (Set.range (coordinatesInAdjoin (k := k) t)) = ⊤ := by
  let M := IntermediateField.adjoin k (Set.range t)
  let N := IntermediateField.adjoin k (Set.range (coordinatesInAdjoin (k := k) t))
  have hmap : N.map M.val = M := by
    dsimp only [N]
    rw [IntermediateField.adjoin_map]
    have hrange : M.val '' Set.range (coordinatesInAdjoin (k := k) t) = Set.range t := by
      ext x
      constructor
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨coordinatesInAdjoin (k := k) t i, ⟨i, rfl⟩, rfl⟩
    rw [hrange]
  refine top_le_iff.mp fun z _ => ?_
  have hz : (z : K) ∈ N.map M.val := hmap.symm ▸ z.property
  obtain ⟨w, hw, hweq⟩ := hz
  have hwz : w = z := Subtype.ext hweq
  exact hwz ▸ hw

/-- The primitive polynomial is irreducible over the actual field generated by
its coordinates; the kernel equality fixes the whole polynomial. -/
theorem primitive_polynomial_irreducible_over_coordinateField
    (t : ι → K) (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial ι k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) :
    Irreducible (P.map
      (MvPolynomial.aeval (coordinatesInAdjoin (k := k) t)).toRingHom) := by
  classical
  let R := MvPolynomial ι k
  let M := IntermediateField.adjoin k (Set.range t)
  let tM : ι → M := coordinatesInAdjoin (k := k) t
  letI : Algebra R M := (MvPolynomial.aeval tM).toAlgebra
  have hval : ∀ f : R, (algebraMap R M f : K) = MvPolynomial.aeval t f := by
    intro f
    show (IsScalarTower.toAlgHom k M K) (MvPolynomial.aeval tM f) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hinj : Function.Injective (algebraMap R M) := fun a b hab =>
    ht (by rw [← hval, ← hval, hab])
  haveI : FaithfulSMul R M := (faithfulSMul_iff_algebraMap_injective R M).mpr hinj
  haveI : IsFractionRing R M := by
    refine IsFractionRing.of_field R M fun w => ?_
    obtain ⟨r, hr, q, hq, hw⟩ := IntermediateField.mem_adjoin_iff_div.mp w.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨a, rfl⟩ := hr
    obtain ⟨b, rfl⟩ := hq
    refine ⟨a, b, Subtype.ext ?_⟩
    rw [hw, IntermediateField.coe_div, hval, hval]
    rfl
  letI : Algebra R K := ((algebraMap M K).comp (algebraMap R M)).toAlgebra
  haveI : IsScalarTower R M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAeq : (MvPolynomial.aeval t).toRingHom = algebraMap R K :=
    RingHom.ext fun f => (hval f).symm
  haveI : Module.IsTorsionFree R K := by
    rwa [Module.isTorsionFree_iff_algebraMap_injective, ← hAeq]
  have hroot : aeval y P = 0 := by
    rw [aeval_def, ← hAeq]
    exact (hker P).mpr dvd_rfl
  have hint : IsIntegral R y := ⟨P, hP, hroot⟩
  have hPdiv : P ∣ minpoly R y := (hker _).mp (by
    rw [hAeq, ← aeval_def, minpoly.aeval])
  have hminDiv : minpoly R y ∣ P := minpoly.isIntegrallyClosed_dvd hint hroot
  have hmin : P = minpoly R y :=
    Polynomial.eq_of_monic_of_associated hP (minpoly.monic hint)
      (associated_of_dvd_dvd hPdiv hminDiv)
  have hintM : IsIntegral M y := ⟨P.map (algebraMap R M), hP.map _, by
    rw [eval₂_map]
    exact hroot⟩
  change Irreducible (P.map (algebraMap R M))
  rw [hmin, ← minpoly.isIntegrallyClosed_eq_field_fractions' M hint]
  exact minpoly.irreducible hintM

end ProfiniteDomain.GenericLine



/-! Primitive-model to whole generic plane equation.
The two adjoin-generation proofs below are adapted from
AxiomMath/Stacks@012108f61d7f92a6ffc35ec3f263b6da5d438125,
BertiniGenericLine.lean and PointsOfLargeDegree.lean, Apache-2.0.
The final theorem composes the verified whole-polynomial and coordinate-field
bridges with the exact primitive-model kernel and separability equations. -/

namespace ProfiniteDomain.GenericLine
universe u
open Polynomial

variable {k K E L : Type u} [Field k] [Field K] [Field E] [Field L]
  [Algebra k K] [Algebra k E] [Algebra k L] [Algebra K L] [Algebra E L]
  [IsScalarTower k K L] [IsScalarTower k E L]

theorem primitive_adjoin_top_of_image_subset
    {S : Set K} (hS : IntermediateField.adjoin k S = ⊤)
    (h : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {T : Set L}
    (hST : algebraMap K L '' S ⊆ IntermediateField.adjoin E T) :
    IntermediateField.adjoin E T = ⊤ := by
  refine top_le_iff.mp (h.symm.trans_le ?_)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨z, rfl⟩
  have hz : z ∈ IntermediateField.adjoin k S := hS ▸ IntermediateField.mem_top
  have hmap : IsScalarTower.toAlgHom k K L z ∈
      (IntermediateField.adjoin k S).map (IsScalarTower.toAlgHom k K L) := ⟨z, hz, rfl⟩
  rw [IntermediateField.adjoin_map] at hmap
  have hle : IntermediateField.adjoin k (IsScalarTower.toAlgHom k K L '' S) ≤
      (IntermediateField.adjoin E T).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    exact hST
  exact hle hmap

theorem primitive_adjoin_pair_top_of_coordinates
    {n : ℕ} {t : Fin n → K} {y : K}
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (hLgen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤) {τ : L}
    (hτ : ∀ i, ∃ q : E[X], algebraMap K L (t i) = aeval τ q) :
    IntermediateField.adjoin E {τ, algebraMap K L y} = ⊤ := by
  refine primitive_adjoin_top_of_image_subset hgen hLgen ?_
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with ⟨i, rfl⟩ | hw
  · obtain ⟨q, hq⟩ := hτ i
    rw [hq]
    exact IntermediateField.algebra_adjoin_le_adjoin E _
      (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
        (Polynomial.aeval_mem_adjoin_singleton E τ))
  · rw [Set.mem_singleton_iff.mp hw]
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ rfl)

/-- The entire generic plane equation of an exact primitive hypersurface model
is absolutely irreducible. Every hypothesis is supplied by the primitive-model
construction or the strengthened generic-Bertini construction. -/
theorem genericLine_absolutelyIrreducible_of_primitive_model
    [Algebra.IsGeometricallyIrreducible E L]
    {n : ℕ} (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hPm : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (p : Fin n → Fin 3 → E)
    (hpind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hpgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (hLgen : IntermediateField.adjoin E (Set.range (algebraMap K L)) = ⊤)
    (hrind : AlgebraicIndependent K
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)))
    (hrel : ∀ i, algebraMap K L (t i.succ) * algebraMap E L (p i 0) =
      algebraMap E L (p i 2) + algebraMap E L (p i 1) * algebraMap K L (t 0))
    (hτ : Transcendental E (algebraMap K L (t 0))) :
    Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))) := by
  classical
  let M := IntermediateField.adjoin k (Set.range t)
  let tM : Fin (n + 1) → M := coordinatesInAdjoin (k := k) t
  have hrindM : AlgebraicIndependent M
      (fun q : Fin n × Fin 2 => algebraMap E L (p q.1 q.2.castSucc)) :=
    AlgebraicIndependent.restrictScalars (R := M) (algebraMap M K).injective hrind
  have hQi : Irreducible (P.map
      (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom) :=
    genericLine_wholePolynomial_irreducible tM p
      (coordinatesInAdjoin_generate (k := k) t) hpind hpgen hrindM
      hrel hτ P hPm
      (primitive_polynomial_irreducible_over_coordinateField t ht hPm hker)
  let τ := algebraMap K L (t 0)
  let η := algebraMap K L y
  letI : Algebra E[X] L := (Polynomial.aeval τ).toRingHom.toAlgebra
  have hτX : algebraMap E[X] L X = τ := by simp [RingHom.algebraMap_toAlgebra]
  haveI : IsScalarTower E E[X] L := IsScalarTower.of_algebraMap_eq fun c => by
    simp [RingHom.algebraMap_toAlgebra]
  let Λ : Fin (n + 1) → E[X] := genericLinePolynomialCoordinates p
  have hΛ : ∀ f : MvPolynomial (Fin (n + 1)) k,
      aeval τ (MvPolynomial.aeval Λ f) = algebraMap K L (MvPolynomial.aeval t f) :=
    eval_genericLinePolynomialCoordinates (fun i => hpind.ne_zero (i, 0)) hrel
  have hev : ∀ f : Polynomial (MvPolynomial (Fin (n + 1)) k),
      aeval η (f.map (MvPolynomial.aeval Λ).toRingHom) =
        algebraMap K L (eval₂ (MvPolynomial.aeval t).toRingHom y f) := by
    intro f
    rw [aeval_def, eval₂_map, hom_eval₂]
    congr 1
    exact RingHom.ext hΛ
  let Q := P.map (MvPolynomial.aeval Λ).toRingHom
  have hQ : aeval η Q = 0 := by
    rw [hev, (hker P).mpr dvd_rfl, map_zero]
  have hQ' : aeval η (derivative Q) ≠ 0 := by
    rw [derivative_map, hev]
    exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hder
  have hgenL : IntermediateField.adjoin E {algebraMap E[X] L X, η} = ⊤ := by
    rw [hτX]
    exact primitive_adjoin_pair_top_of_coordinates hgen hLgen fun i =>
      ⟨Λ i, by simpa using (hΛ (MvPolynomial.X i)).symm⟩
  haveI : Module.IsTorsionFree E[X] L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective]
    exact transcendental_iff_injective.mp hτ
  have hτ' : Transcendental E (algebraMap E[X] L X) := by
    rw [hτX]
    exact hτ
  exact Polynomial.absolutelyIrreducible_of_whole_monic_separable_root
    hτ' hgenL hQi (hPm.map _) hQ hQ'

end ProfiniteDomain.GenericLine



namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

universe u
noncomputable section

/-- The irreducibility of the generic scaled section follows from the primitive
model and geometric irreducibility of its function field. The first primitive
coordinate parametrizes the line. All remaining coordinates are cut by the
Bertini construction. -/
theorem exists_generic_plane_of_primitive_model
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Algebra.IsGeometricallyIrreducible k K] {n : ℕ}
    (t : Fin (n + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hder : eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) := by
  classical
  have hfg : (⊤ : IntermediateField k K).FG :=
    IntermediateField.fg_def.mpr ⟨_, (Set.finite_range t).union (Set.finite_singleton y), hgen⟩
  let idx : Option (Fin n ⊕ PEmpty.{u+1}) → Fin (n + 1) :=
    fun o => o.elim 0 (Sum.elim Fin.succ PEmpty.elim)
  let back : Fin (n + 1) → Option (Fin n ⊕ PEmpty.{u+1}) :=
    Fin.cases none (fun i => some (Sum.inl i))
  have hleft : Function.LeftInverse back idx := by
    intro o
    cases o with
    | none => rfl
    | some z =>
      cases z with
      | inl i => rfl
      | inr a => exact a.elim
  let tail : Fin n → K := fun j => t j.succ
  let w : PEmpty.{u+1} → K := PEmpty.elim
  have hind : AlgebraicIndependent k
      (fun o : Option (Fin n ⊕ PEmpty.{u+1}) => o.elim (t 0) (Sum.elim tail w)) := by
    convert ht.comp idx hleft.injective using 1
    funext o
    cases o with
    | none => rfl
    | some z =>
      cases z with
      | inl i => rfl
      | inr a => exact a.elim
  obtain ⟨E, L, _, _, _, _, _, _, _, _, p, hpind, hpgen, hgeo, hLgen, hfree,
    hparam, _, hrel⟩ :=
    Algebra.exists_isGeometricallyIrreducible_genericLine_with_pureTranscendence
      k K hfg n (t 0) tail w hind
  have hτ : Transcendental E (algebraMap K L (t 0)) := hfree.transcendental none
  exact ⟨E, inferInstance, inferInstance, p, hpind, hpgen,
    genericLine_absolutelyIrreducible_of_primitive_model t ht y P hP hker hder hgen
      p hpind hpgen hLgen hparam hrel hτ⟩

/-- For a geometrically irreducible function field, a single primitive
hypersurface model and a single absolutely irreducible generic plane section
can be chosen simultaneously. -/
theorem exists_primitive_model_with_generic_plane
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    {z : K} (hz : Transcendental k z) :
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E))) := by
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen⟩ :=
    Field.exists_primitive_hypersurface_model k K hz
  exact ⟨n, t, y, P, ht, hP, hker, hder, hgen,
    exists_generic_plane_of_primitive_model t ht y P hP hker hder hgen⟩


end
end ProfiniteDomain.PointBounds


end

theorem OMA.solution : OMA.R_mo_361229_R1_H2_R1.H1 := by
  intro k K _ _ _ _ _ _ z hz
  exact ProfiniteDomain.PointBounds.exists_primitive_model_with_generic_plane k K hz
