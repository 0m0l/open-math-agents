import OMAReductions.R_mo_361229_R1_H2_R1
open Algebra renaming smul_def → 𝒴,algebraMapSubmonoid → 𝒵,adjoin → 𝒽,finite_of_essFiniteType_of_isAlgebraic → 𝓁,algebraMap_eq_smul_one → 𝓆,adjoin_le_iff → 𝓥,FinitePresentation → 𝓲,adjoin_induction → 𝓺,adjoin_le → 𝔁,ofId → 𝔥,subset_adjoin → 𝕢,self_mem_adjoin_singleton → 𝕣,linearMap → 𝕤,algebraMap_self_apply → 𝕥,algHom → 𝕦,adjoin_singleton_eq_range_aeval → 𝕧,HasGoingDown → 𝕨
open Algebra.EssFiniteType renaming of_isLocalization → 𝓂,comp → 𝓌,of_comp → 𝓜
open Algebra.FiniteType renaming isNoetherianRing → 𝒪,trans → 𝒹,out → 𝓈,of_restrictScalars_finiteType → 𝓍,of_surjective → 𝓛,of_finitePresentation → 𝔟,iff_quotient_mvPolynomial'' → 𝔡,adjoin_of_finite → 𝔢
open Algebra.IsIntegral renaming isIntegral → 𝓋,isField_iff_isField → 𝔛,isAlgebraic → 𝔜,finite → 𝔞
open Algebra.IsSeparable renaming isSeparable → 𝓊,of_equiv_equiv → 𝔘
open Algebra.IsStandardOpenImmersion renaming trans → 𝓳,exists_away → 𝓴
open Algebra.TensorProduct renaming map → 𝒜,comm → 𝒢,includeRight → 𝒥,cancelBaseChange → 𝒩,basis → 𝒬,map_tmul → 𝒰,rightAlgebra → 𝒳,tmul_mul_tmul → 𝒷,comm_tmul → 𝒸,map_comp → 𝒻,includeLeft_injective → 𝒾,congr → 𝓀,algebraMap_apply → 𝓅,basis_repr_tmul → 𝓇,tmul_pow → 𝓉,includeRight_apply → 𝓒,includeLeftRingHom → 𝓓,lift_tmul → 𝓘,lift → 𝓦,rid → 𝓩,toLinearMap_map → 𝔇,rid_tmul → 𝔈,map_ker → 𝔉,isField_of_isAlgebraic → 𝔊,includeLeftRingHom_apply → 𝔍,includeLeft → 𝔎,adjoin_tmul_eq_top → 𝔏
open Field renaming toIsField → 𝓨,powerBasisOfFiniteOfSeparable → 𝓬,isDomain → 𝓸
open Finite renaming of_injective → 𝒱,isField_of_domain → 𝕹
open Finset renaming range → 𝒶,sum_congr → 𝓏,coe_image → 𝓐,prod_ne_zero_iff → 𝓼,prod_erase_mul → 𝓽,card_image_le → 𝔀,sum_le_sum → 𝔅,sum_const → 𝔒,sum_apply → 𝔓,mem_range → 𝔔,mem_erase → 𝔖,card_univ → 𝔗,sum_mul → 𝔚,sum_sub_distrib → 𝕩,sum_ite_eq' → 𝕪,sum_div → 𝕫,self_mem_range_succ → 𝕬,rado_selection → 𝕭,mul_sum → 𝕮,mem_toRight → 𝕯,mem_insert_self → 𝕰,mem_insert_of_mem → 𝕱,mem_insert → 𝕲,mem_image → 𝕳,mem_coe → 𝕴,le_sup → 𝕵,induction_on → 𝕶,coe_singleton → 𝕷,abs_sum_le_sum_abs → 𝕸
open Fintype renaming ofFinite → 𝓎,card_eq_nat_card → 𝓹,one_lt_card → 𝕡
open Function renaming injective_id → 𝓢,Exact → 𝔑
open Function.Injective renaming isDomain → 𝓃
open Function.Surjective renaming irreducibleSpace → 𝓗
open MvPolynomial renaming aeval → 𝒦,eval → 𝒯,algebraMap_eq → 𝓑,ringKrullDim_of_isNoetherianRing → 𝓔,X → 𝓮,aeval_eq_eval → 𝓯,algHom_ext → 𝓱,isEmptyRingEquiv → 𝔰,funext → 𝔱,finSuccEquiv → 𝔲,eval_mul → 𝔳,eval_C → 𝔴,algebraTensorAlgEquiv → 𝔵,aeval_C → 𝔶,C → 𝔷
open Nat renaming card → 𝒞,card_congr → 𝒿,add_sub_cancel' → 𝓖,card_eq_fintype_card → 𝓠,card_le_card_of_injective → 𝓷,card_eq_one_iff_exists → 𝓻,le_mul_of_pos_right → 𝓿,mul_pos → 𝔂,mul_le_mul_right → 𝔄,card_of_isEmpty → 𝔐,succ_ne_zero → 𝔤,lt_succ_iff → 𝔧,card_sigma → 𝔪,ne_of_gt → 𝔭,card_sum → 𝔮,card_pos → 𝔯
open Polynomial renaming natDegree_map_eq_of_injective → 𝓚,natDegree_eq_zero_of_isUnit → 𝓣,lifts_iff_coeff_lifts → 𝓪,aeval_map_algebraMap → 𝓫,map_ne_zero_iff → 𝓰,X → 𝓵,C → 𝓶,lifts → 𝓾,natDegree_mul → 𝔾,monic_X_pow_sub_C → 𝕀,mem_roots → 𝕁,mem_lifts → 𝕂,map_sub → 𝕃,map_map → 𝕄,map_dvd_map → 𝕆,map_dvd → 𝕊,map_X → 𝕌,map_C → 𝕍,lifts_and_natDegree_eq_and_monic → 𝕎,isMaximal_comap_C_of_isJacobsonRing → 𝕏,height_eq_height_add_one → 𝕐,finsetSum_coeff → 𝕒,eval_map → 𝕓,degree_eq_natDegree → 𝕔,coeff_map → 𝕕,coeff_X_pow → 𝕖,coeff_C_mul → 𝕗,coeff → 𝕘,aeval_eq_sum_range → 𝕙,aeval_def → 𝕚,aeval_X → 𝕛,aeval_C → 𝕜,aeval → 𝕝,IsRoot → 𝕞
open Ring renaming krullDimLE_iff → 𝔃
open Set renaming range → 𝒲,mem_singleton → 𝓙
open ZMod renaming algebra → 𝓧


-- Portions adapted from AxiomMath/Stacks at 012108f61d7f92a6ffc35ec3f263b6da5d438125 (Apache-2.0).
namespace ProfiniteDomain.Registration
open Polynomial
abbrev ModelEstimate : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [AlgebraicGeometry.GeometricallyIrreducible
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))]
    {z : K} (hz : Transcendental k z),
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (𝒦                  t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (𝒦                  t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (𝒲         t ∪ {y}) = ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra k F],
        M ≤ 𝒞        F →
        |(𝒞        ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (𝒞        F : ℝ) ^ (n + 1) - 1| ≤ ε
end ProfiniteDomain.Registration

section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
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
end
end
end PortModule0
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
    have e2 : TensorProduct k k' P ≃ₐ[k'] MvPolynomial ι k' := 𝔵                                  k
        k'
    have : IsDomain (TensorProduct k k' P) := e2.toMulEquiv.isDomain (MvPolynomial ι k')
    have e1 : TensorProduct k P k' ≃ₐ[k] TensorProduct k k' P := 𝒢                          k _ _
    exact e1.toMulEquiv.isDomain (TensorProduct k k' P)
  have hinj : Function.Injective (algebraMap P S) := FaithfulSMul.algebraMap_injective P S
  have hloc : IsLocalization (𝒵                           S (nonZeroDivisors P)) (TensorProduct P
      S B) :=
    IsLocalization.tensor B (nonZeroDivisors P)
  have hsub : 𝒵                           S (nonZeroDivisors P) ≤ nonZeroDivisors S := by
    rintro x ⟨p, hp, rfl⟩
    have hp' : p ≠ 0 := by simpa [mem_nonZeroDivisors_iff_ne_zero] using hp
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact fun hh => hp' (hinj (by rw [hh]; simp))
  have hdom2 : IsDomain (TensorProduct P S B) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (TensorProduct P S B) hsub
  have ec : TensorProduct P B S ≃ₐ[B] TensorProduct k B k' :=
    𝒩                                      k P B B k'
  have e0 : TensorProduct P S B ≃ₐ[P] TensorProduct P B S := 𝒢                          P _ _
  have d1 : IsDomain (TensorProduct P B S) := e0.symm.toMulEquiv.isDomain (TensorProduct P S B)
  have d2 : IsDomain (TensorProduct k B k') := ec.symm.toMulEquiv.isDomain (TensorProduct P B S)
  have e2 : TensorProduct k B k' ≃ₐ[k] TensorProduct k k' B := 𝒢                          k _ _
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
    have hr : 𝒲         (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
    have hadj : IntermediateField.adjoin k (𝒲         (fun x : (s : Set K) => (x : K))) = F₀ := by
      rw [hF₀def, hr]
    have efield : FractionRing (MvPolynomial (s : Set K) k) ≃ₐ[k] ↥F₀ :=
      hai.aevalEquivField.trans (IntermediateField.equivOfEq hadj)
    have hdomFr : IsDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k))) :=
      finite_separableClosure_kernel_aux_domain k (s : Set K) ↥k'
    have tcongr : TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K) k)) ≃ₐ[k]
        TensorProduct k ↥k' ↥F₀ :=
      𝓀                           (AlgEquiv.refl) efield
    have hdomF₀ : IsDomain (TensorProduct k ↥k' ↥F₀) :=
      tcongr.symm.toMulEquiv.isDomain (TensorProduct k ↥k' (FractionRing (MvPolynomial (s : Set K)
          k)))
    have hisField : IsField (TensorProduct k ↥k' ↥F₀) :=
      𝔊                                            k ↥k' ↥F₀ (Or.inl halg)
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
      (↥(𝒽              k (𝒲         (fun x : (s : Set K) => (x : K))))) K := htb.isAlgebraic
  have hr : 𝒲         (fun x : (s : Set K) => (x : K)) = (s : Set K) := by ext y; simp
  rw [hr] at h1
  have halg : Algebra.IsAlgebraic F₀ K := by
    constructor; intro x; rw [IntermediateField.isAlgebraic_adjoin_iff]; exact h1.isAlgebraic x
  have hEFT : Algebra.EssFiniteType F₀ K :=
    𝓜                             k F₀ K
  have hfin : Module.Finite F₀ K :=
    @𝓁                                              _ _ _ _ _ hEFT halg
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
  exact 𝓁                                             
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
    rw [𝕄                 , ← IsScalarTower.algebraMap_eq F K Ω]
  have hpΩne : (minpoly F α).map (algebraMap F Ω) ≠ 0 := by
    rw [hpΩ]
    exact (𝓰                          (FaithfulSMul.algebraMap_injective K Ω)).mpr
      ((𝓰                          (FaithfulSMul.algebraMap_injective F K)).mpr hα0)
  have hfΩdvd : fΩ ∣ (minpoly F α).map (algebraMap F Ω) := by
    rw [hpΩ, hfΩ]; exact 𝕊                  _ hfd
  have hroots_mem : ∀ r ∈ fΩ.roots, r ∈ 𝒲         (algebraMap (separableClosure F Ω) Ω) := by
    intro r hr
    have hrp : r ∈ ((minpoly F α).map (algebraMap F Ω)).roots :=
      Multiset.mem_of_le (Polynomial.roots.le_of_dvd hpΩne hfΩdvd) hr
    rw [𝕁                    hpΩne] at hrp
    have hev : (minpoly F α).map (algebraMap F Ω) |>.IsRoot r := hrp
    rw [𝕞                , 𝕓                  , ← 𝕚                   ] at hev
    have hsepr : IsSeparable F r := hsα.of_dvd (minpoly.dvd F r hev)
    exact ⟨⟨r, mem_separableClosure_iff.mpr hsepr⟩, rfl⟩
  have hlift : fΩ ∈ 𝓾                (algebraMap (separableClosure F Ω) Ω) := by
    rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit hfΩmonic]
    apply Subsemiring.multiset_prod_mem
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, hs⟩ := hroots_mem r hr
    rw [𝕂                   ]
    refine ⟨(𝓵            : Polynomial (separableClosure F Ω)) - 𝓶            s, ?_⟩
    rw [𝕃                 , 𝕌               , 𝕍               , hs]
  obtain ⟨c, hc⟩ := (𝓪                                fΩ).mp hlift n
  have hcfΩ : fΩ.coeff n = algebraMap K Ω (f.coeff n) := by rw [hfΩ, 𝕕                   ]
  have hcsep : IsSeparable F (fΩ.coeff n) := by
    rw [← hc]
    have hcs : IsSeparable F c := 𝓊                               F c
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
    have hglift : g ∈ 𝓾                (algebraMap F K) := by
      rw [𝓪                               ]
      intro n
      have hsep : IsSeparable F (g.coeff n) :=
        coeff_isSeparable_of_factor F K α g hgm (by rw [← hpK]; exact hgdvd)
          (by rw [← hp]; exact hsα) (by rw [← hp]; exact hpne) n
      have hmem : g.coeff n ∈ separableClosure F K := mem_separableClosure_iff.mpr hsep
      rw [hsc] at hmem
      exact IntermediateField.mem_bot.mp hmem
    obtain ⟨g₀, hg₀map, hg₀deg, hg₀mon⟩ := 𝕎                                           hglift hgm
    have hg₀dvd : g₀ ∣ p := by
      rw [← 𝕆                      (algebraMap F K) hinjFK hg₀mon, hg₀map, ← hpK]
      exact hgdvd
    obtain ⟨e, he⟩ := hg₀dvd
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · left
      have hz : g₀.natDegree = 0 := 𝓣                                      hu
      omega
    · right
      have hez : e.natDegree = 0 := 𝓣                                      hu
      have hpdeg2 : p.natDegree = g₀.natDegree + e.natDegree := by
        rw [he]; exact 𝔾                        (hg₀mon.ne_zero)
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
  set pb : PowerBasis F L := 𝓬                                   F L with hpb
  set p : F[X] := minpoly F pb.gen with hp
  set pK : K[X] := p.map (algebraMap F K) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite F pb.gen)
  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible F K hsc pb.gen (IsIntegral.of_finite F pb.gen)
      (𝓊                               F pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional K (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite
  have hroot : (aeval (AdjoinRoot.root pK) (minpoly F pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← 𝓫                               K, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : L →ₐ[F] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg
  set φ := 𝓦                          (𝔥            K (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : K) ⊗ₜ[F] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, 𝓘                              ]; simp [hg, PowerBasis.lift_gen]
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, 𝓥                    ]
    rintro x rfl
    exact ⟨(1 : K) ⊗ₜ[F] pb.gen, hφgen⟩
  have hdimL : Module.finrank F L = p.natDegree := by
    rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank K (K ⊗[F] L) = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank K (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      𝓚                                        (FaithfulSMul.algebraMap_injective F K)]
  have hdimeq : Module.finrank K (K ⊗[F] L) = Module.finrank K (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj
  let e : (K ⊗[F] L) ≃ₐ[K] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (𝓨               (AdjoinRoot pK)) e.toMulEquiv
private theorem map_id_injective_of_injective (F K : Type*) [Field F] [Field K] [Algebra F K]
    {A B : Type*} [Field A] [Field B] [Algebra F A] [Algebra F B] (ι : A →ₐ[F] B)
    (hι : Function.Injective ι) :
    Function.Injective (𝒜                         (AlgHom.id K K) ι) :=
  Module.Flat.lTensor_preserves_injective_linearMap (R := F) (M := K) ι.toLinearMap hι
set_option synthInstance.maxHeartbeats 40000 in
theorem geomIrred_tensor_sep_isDomain (F K : Type*) [Field F] [Field K] [Algebra F K]
    (hsc : separableClosure F K = ⊥) :
    IsDomain (K ⊗[F] (SeparableClosure F)) := by
  set R := K ⊗[F] (SeparableClosure F) with hR
  let φ : (L : IntermediateField F (SeparableClosure F)) → (K ⊗[F] L →ₐ[K] R) :=
    fun L => 𝒜                         (AlgHom.id K K) L.val
  have hφinj : ∀ (L : IntermediateField F (SeparableClosure F)), Function.Injective (φ L) :=
    fun L => map_id_injective_of_injective F K L.val L.val.injective
  have hmono : ∀ (L₁ L₂ : IntermediateField F (SeparableClosure F)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (𝒜                         (AlgHom.id K K) (IntermediateField.inclusion h)) := by
      show 𝒜                         (AlgHom.id K K) (L₁.val) = _
      rw [← 𝒻                             ]; congr 1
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
        · exact IntermediateField.adjoin.finiteDimensional (𝓋                             s)
        · refine ⟨k ⊗ₜ[F] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin F {s} (𝓙                 s)
          · show 𝒜                         (AlgHom.id K K) _ _ = _
            rw [𝒰                             ]; rfl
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
      have : IsDomain (K ⊗[F] L) := 𝓸             
      let e : (K ⊗[F] L) ≃ₐ[K] (φ L).range := AlgEquiv.ofInjective (φ L) (hφinj L)
      have : IsDomain ((φ L).range) := e.symm.toMulEquiv.isDomain (K ⊗[F] L)
      exact (inferInstance : IsDomain ((φ L).range))
  exact NoZeroDivisors.to_isDomain R
end
end PortModule1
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
    simp [LinearMap.lsmul_apply, TensorProduct.rid_tmul, 𝒴               , mul_comm]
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
    rw [𝒴               ]; exact hy
  · apply hRinj
    simp only [LinearMap.lsmul_apply, map_zero]
    rw [𝒴               , mul_comm]; exact hy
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
  have hloc : IsLocalization (𝒵                           R (nonZeroDivisors B))
      (TensorProduct B R E) := IsLocalization.tensor E (nonZeroDivisors B)
  have hsub : 𝒵                           R (nonZeroDivisors B) ≤ nonZeroDivisors R := by
    rintro x ⟨p, hp, rfl⟩
    exact flat_algebraMap_mem_nonZeroDivisors B R p hp
  have hlocinj : Function.Injective (algebraMap R (TensorProduct B R E)) :=
    IsLocalization.injective (TensorProduct B R E) hsub
  have eRE : TensorProduct B R E ≃ₐ[B] E ⊗[Ls] L :=
    (𝒢                          B R E).trans
      ((𝒩                                      Ls B E E L).restrictScalars B)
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
    (𝒢                          E R0 Ebar).toRingEquiv.trans
      (𝒩                                      Ls E Ebar Ebar L).toRingEquiv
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
  exact 𝓗                                   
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
  set φ : B' →+* R := 𝓓                                        with hφ
  have hφinj : Function.Injective φ := by
    have hL : Function.Injective (algebraMap Ls' L) := (algebraMap Ls' L).injective
    exact 𝒾                                           (S := Ls') hL
  have hext : ∀ (z : R) (m : ℕ), z ^ (q ^ m) ∈ φ.range →
      ∀ N, m ≤ N → z ^ (q ^ N) ∈ φ.range := by
    intro z m hm N hN
    have hzz : z ^ (q ^ N) = (z ^ (q ^ m)) ^ (q ^ (N - m)) := by
      rw [← pow_mul, ← pow_add, 𝓖                   hN]
    rw [hzz]; exact Subring.pow_mem _ hm _
  have key : ∀ z : R, ∃ n : ℕ, z ^ (q ^ n) ∈ φ.range := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b x =>
        obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem Ls' q x
        refine ⟨n, ?_⟩
        have hpt : (b ⊗ₜ[Ls'] x : R) ^ (q ^ n) = φ (c • b ^ (q ^ n)) := by
          rw [𝓉                             , ← hc, hφ]
          show _ = 𝓓                                        (c • b ^ (q ^ n))
          rw [𝔍                                             ,
            𝓆                             , ← TensorProduct.smul_tmul]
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
    𝓀                           eΩ (AlgEquiv.refl)
  let e2 : ((SeparableClosure P) ⊗[P] L') ≃ₐ[P] (L' ⊗[P] (SeparableClosure P)) :=
    𝒢                          P (SeparableClosure P) L'
  let e : (Ω ⊗[P] L') ≃ₐ[P] (L' ⊗[P] (SeparableClosure P)) := e1.trans e2
  suffices h : IsField (L' ⊗[P] (SeparableClosure P)) by
    exact MulEquiv.isField h e.toMulEquiv
  set R := L' ⊗[P] (SeparableClosure P) with hR
  have : IsDomain R := geomIrred_tensor_sep_isDomain P L' hsc
  let φ : (L : IntermediateField P (SeparableClosure P)) → (L' ⊗[P] L →ₐ[L'] R) :=
    fun L => 𝒜                         (AlgHom.id L' L') L.val
  have hφinj : ∀ (L : IntermediateField P (SeparableClosure P)), Function.Injective (φ L) := by
    intro L
    have key : (φ L).toLinearMap = LinearMap.lTensor L' (L.val.toLinearMap) := by
      apply TensorProduct.ext'
      intro x y
      show (φ L) (x ⊗ₜ[P] y) = LinearMap.lTensor L' (L.val.toLinearMap) (x ⊗ₜ[P] y)
      rw [LinearMap.lTensor_tmul]
      show 𝒜                         (AlgHom.id L' L') L.val (x ⊗ₜ[P] y) = _
      rw [𝒰                             ]
      rfl
    rw [show ⇑(φ L) = ⇑(LinearMap.lTensor L' (L.val.toLinearMap)) from by rw [← key]; rfl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ L.val.injective
  have hmono : ∀ (L₁ L₂ : IntermediateField P (SeparableClosure P)), L₁ ≤ L₂ →
      (φ L₁).range ≤ (φ L₂).range := by
    intro L₁ L₂ h
    have hfac : φ L₁ = (φ L₂).comp
        (𝒜                         (AlgHom.id L' L') (IntermediateField.inclusion h)) := by
      show 𝒜                         (AlgHom.id L' L') (L₁.val) = _
      rw [← 𝒻                             ]; congr 1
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
        · exact IntermediateField.adjoin.finiteDimensional (𝓋                             s)
        · refine ⟨k ⊗ₜ[P] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin P {s} (𝓙                 s)
          · show 𝒜                         (AlgHom.id L' L') _ _ = _
            rw [𝒰                             ]; rfl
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
  have : IsDomain (L' ⊗[P] L) := 𝓸             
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
  refine ⟨hSfin.toFinset.image (𝒥                                  : L' →ₐ[P] _), ?_⟩
  rw [𝓐               , Set.Finite.coe_toFinset]
  set K : IntermediateField Ω (Ω ⊗[P] L') :=
    IntermediateField.adjoin Ω (𝒥                                  '' S) with hK
  have hmem : ∀ b : L', (𝒥                                  b : Ω ⊗[P] L') ∈ K := by
    have hsub : S ⊆ ((K.restrictScalars P).comap
        (𝒥                                 )) := by
      intro s hs
      show 𝒥                                  s ∈ K
      exact IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
    have hle : IntermediateField.adjoin P S ≤
        (K.restrictScalars P).comap (𝒥                                 ) :=
      IntermediateField.adjoin_le_iff.mpr hsub
    rw [hSadj] at hle
    intro b
    exact hle (by trivial)
  have hpure : ∀ x : Ω ⊗[P] L', x ∈ {t | ∃ a b, a ⊗ₜ[P] b = t} →
      x ∈ (K.toSubalgebra.restrictScalars P) := by
    rintro x ⟨a, b, rfl⟩
    have hx : a ⊗ₜ[P] b
        = algebraMap Ω (Ω ⊗[P] L') a * 𝒥                                  b := by
      rw [𝓒                                       , 𝓅                                     ,
        𝒷                                  ]; simp
    show a ⊗ₜ[P] b ∈ K.toSubalgebra
    rw [hx]
    exact mul_mem (K.algebraMap_mem a) (hmem b)
  rw [eq_top_iff]
  rintro x -
  have hxsub : x ∈ K.toSubalgebra.restrictScalars P := by
    have htop : 𝒽              P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t} = ⊤ :=
      𝔏                                        P Ω L'
    have hsub2 : 𝒽              P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t}
        ≤ K.toSubalgebra.restrictScalars P :=
      𝔁                 hpure
    have hx : x ∈ 𝒽              P {t : Ω ⊗[P] L' | ∃ a b, a ⊗ₜ[P] b = t} := by
      rw [htop]; trivial
    exact hsub2 hx
  exact hxsub
open Polynomial in
theorem tensorSep_finite_isField'
    (K₀ : Type*) [Field K₀] (M : Type*) [Field M] [Algebra K₀ M]
    (hsc : separableClosure K₀ M = ⊥)
    (F' : Type*) [Field F'] [Algebra K₀ F'] [Algebra.IsSeparable K₀ F'] [FiniteDimensional K₀ F'] :
    IsField (M ⊗[K₀] F') := by
  set pb : PowerBasis K₀ F' := 𝓬                                   K₀ F' with hpb
  set p : K₀[X] := minpoly K₀ pb.gen with hp
  set pK : M[X] := p.map (algebraMap K₀ M) with hpK
  have hp0 : p ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite K₀ pb.gen)
  have hirr : Irreducible pK :=
    tensorSep_minpoly_irreducible K₀ M hsc pb.gen (IsIntegral.of_finite K₀ pb.gen)
      (𝓊                               K₀ pb.gen)
  have : Fact (Irreducible pK) := ⟨hirr⟩
  have hpKne : pK ≠ 0 := hirr.ne_zero
  have : FiniteDimensional M (AdjoinRoot pK) := (AdjoinRoot.powerBasis hpKne).finite
  have hroot : (aeval (AdjoinRoot.root pK) (minpoly K₀ pb.gen) : AdjoinRoot pK) = 0 := by
    rw [← hp, ← 𝓫                               M, ← hpK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  set g : F' →ₐ[K₀] AdjoinRoot pK := pb.lift (AdjoinRoot.root pK) hroot with hg
  set φ := 𝓦                          (𝔥            M (AdjoinRoot pK)) g
    (fun x y => Commute.all _ _) with hφ
  have hφgen : φ ((1 : M) ⊗ₜ[K₀] pb.gen) = AdjoinRoot.root pK := by
    rw [hφ, 𝓘                              ]; simp [hg, PowerBasis.lift_gen]
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, 𝓥                    ]
    rintro x rfl
    exact ⟨(1 : M) ⊗ₜ[K₀] pb.gen, hφgen⟩
  have hdimL : Module.finrank K₀ F' = p.natDegree := by rw [pb.finrank, hp, pb.natDegree_minpoly]
  have hdimT : Module.finrank M (M ⊗[K₀] F') = p.natDegree := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hdimL]
  have hdimA : Module.finrank M (AdjoinRoot pK) = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hpKne).finrank, AdjoinRoot.powerBasis_dim, hpK,
      𝓚                                        (FaithfulSMul.algebraMap_injective K₀ M)]
  have hdimeq : Module.finrank M (M ⊗[K₀] F') = Module.finrank M (AdjoinRoot pK) := by
    rw [hdimT, hdimA]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimeq).mpr hsurj
  let ee : (M ⊗[K₀] F') ≃ₐ[M] AdjoinRoot pK := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  exact MulEquiv.isField (𝓨               (AdjoinRoot pK)) ee.toMulEquiv
end
end PortModule2
section PortModule3
section
open scoped TensorProduct
theorem algClosedBase_omega_alg_closed_in_Ebar
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (β : Ebar) (hβ : IsIntegral Ω β) :
    β ∈ 𝒲         (algebraMap Ω Ebar) := by
  have hirr : Irreducible (minpoly Ω β) := minpoly.irreducible hβ
  have hdeg : (minpoly Ω β).degree = 1 := IsAlgClosed.degree_eq_one_of_irreducible Ω hirr
  exact minpoly.mem_range_of_degree_eq_one Ω β hdeg
theorem algClosedBase_mvpoly_eq_zero_of_vanish
    (Ω : Type*) [Field Ω] [Infinite Ω] (ι : Type*) (a g : MvPolynomial ι Ω)
    (ha : a ≠ 0)
    (hvanish : ∀ x : ι → Ω, 𝒯                 x a ≠ 0 → 𝒯                 x g = 0) :
    g = 0 := by
  have hag : a * g = 0 := by
    apply 𝔱                  
    intro x
    rw [map_mul, map_zero]
    by_cases hx : 𝒯                 x a = 0
    · rw [hx, zero_mul]
    · rw [hvanish x hx, mul_zero]
  rcases mul_eq_zero.mp hag with h | h
  · exact absurd h ha
  · exact h
open MvPolynomial in
noncomputable def algClosedBase_myPhi (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (ι : Type*) (lam : ι → Ω) :
    (Ebar ⊗[Ω] MvPolynomial ι Ω) →ₐ[Ω] Ebar :=
  (𝓩                         Ω Ω Ebar).toAlgHom.comp
    (𝒜                         (AlgHom.id Ω Ebar) (𝒦                  lam))
open MvPolynomial in
theorem algClosedBase_myPhi_tmul (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (ι : Type*) (lam : ι → Ω) (a : Ebar) (h : MvPolynomial ι Ω) :
    algClosedBase_myPhi Ω Ebar ι lam (a ⊗ₜ[Ω] h)
      = a * algebraMap Ω Ebar (𝒦                  lam h) := by
  show (𝓩                         Ω Ω Ebar)
    (𝒜                         (AlgHom.id Ω Ebar) (𝒦                  lam) (a ⊗ₜ[Ω] h)) = _
  rw [𝒰                             , AlgHom.id_apply, 𝔈                             ,
    𝒴               , mul_comm]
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
  𝒜                         (AlgHom.id Ω Ebar) (algClosedBase_jK Ω K₀ ι e)
theorem algClosedBase_incl_tmul (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀) (x : Ebar) (a : MvPolynomial ι Ω) :
    algClosedBase_incl Ω Ebar K₀ ι e (x ⊗ₜ[Ω] a) = x ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e a := by
  rw [algClosedBase_incl, 𝒰                             , AlgHom.id_apply]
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
      rw [algClosedBase_incl_tmul, 𝒷                                  , one_mul, hck]
  | add x y hx hy =>
      obtain ⟨cx, bx, hcx, hbx⟩ := hx
      obtain ⟨cy, by', hcy, hby⟩ := hy
      refine ⟨cx * cy, ((1 : Ebar) ⊗ₜ[Ω] cy) * bx + ((1 : Ebar) ⊗ₜ[Ω] cx) * by',
        mul_ne_zero hcx hcy, ?_⟩
      have key : (1 : Ebar) ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e (cx * cy)
          = (1 ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e cx)
              * ((1 : Ebar) ⊗ₜ[Ω] algClosedBase_jK Ω K₀ ι e cy) := by
        rw [map_mul, 𝒷                                  , one_mul]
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
    (algClosedBase_jK Ω K₀ ι e).toLinearMap 𝓢                    
    (algClosedBase_jK_injective Ω K₀ ι e)
theorem algClosedBase_myPhi_repr (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (ι : Type*) (b : Module.Basis (Module.Free.ChooseBasisIndex Ω Ebar) Ω Ebar) (lam : ι → Ω)
    (w : Ebar ⊗[Ω] MvPolynomial ι Ω) (i : Module.Free.ChooseBasisIndex Ω Ebar) :
    b.repr (algClosedBase_myPhi Ω Ebar ι lam w) i
      = 𝒯                 lam
          ((𝒬                           (MvPolynomial ι Ω) b).repr
            (𝒢                          Ω Ebar (MvPolynomial ι Ω) w) i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x h =>
      rw [algClosedBase_myPhi_tmul, 𝒸                              ,
        𝓇                                    , 𝓯                         , mul_comm x,
        ← 𝒴               , map_smul]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
        𝓑                         , 𝔳                    , 𝔴                  ]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
theorem algClosedBase_incl_repr (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    (b : Module.Basis (Module.Free.ChooseBasisIndex Ω Ebar) Ω Ebar)
    (w : Ebar ⊗[Ω] MvPolynomial ι Ω) (i : Module.Free.ChooseBasisIndex Ω Ebar) :
    (𝒬                           K₀ b).repr
        (𝒢                          Ω Ebar K₀ (algClosedBase_incl Ω Ebar K₀ ι e w)) i
      = algClosedBase_jK Ω K₀ ι e
          ((𝒬                           (MvPolynomial ι Ω) b).repr
            (𝒢                          Ω Ebar (MvPolynomial ι Ω) w) i) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x h =>
      rw [algClosedBase_incl_tmul, 𝒸                              ,
        𝓇                                    , 𝒸                              ,
        𝓇                                    ]
      simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul]
      congr 1
      rw [𝓑                         ,
        show (𝔷              ((b.repr x) i) : MvPolynomial ι Ω)
          = algebraMap Ω (MvPolynomial ι Ω) ((b.repr x) i) from rfl,
        AlgHom.commutes]
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
theorem algClosedBase_isIntegral_of_relation (Ω : Type*) [Field Ω] (Ebar : Type*) [Field Ebar]
    [Algebra Ω Ebar] (d : ℕ) (c : ℕ → Ω) (hcd : c d ≠ 0) (β : Ebar)
    (hroot : ∑ j ∈ 𝒶            (d + 1), algebraMap Ω Ebar (c j) * β ^ j = 0) :
    IsIntegral Ω β := by
  rw [← isAlgebraic_iff_isIntegral]
  refine ⟨∑ j ∈ 𝒶            (d+1), 𝓶            (c j) * 𝓵            ^ j, ?_, ?_⟩
  · intro hp
    apply hcd
    have := congrArg (fun q => 𝕘                q d) hp
    simpa [𝕒                         , 𝕗                     , 𝕖                     ,
      𝕪                 ] using this
  · rw [map_sum, ← hroot]
    apply 𝓏                rfl
    intro j hj
    rw [map_mul, map_pow, 𝕜                 , 𝕛                 ]
theorem algClosedBase_specialization_slice
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    (Ebar : Type*) [Field Ebar] [Algebra Ω Ebar]
    (K₀ : Type*) [Field K₀] [Algebra Ω K₀] (ι : Type*)
    (e : FractionRing (MvPolynomial ι Ω) ≃ₐ[Ω] K₀)
    (u v : Ebar ⊗[Ω] MvPolynomial ι Ω) (hv : v ≠ 0)
    (d : ℕ) (a : ℕ → MvPolynomial ι Ω) (had : a d ≠ 0)
    (hrel : ∑ j ∈ 𝒶            (d + 1),
        (1 ⊗ₜ[Ω] a j) * u ^ j * v ^ (d - j) = 0) :
    ∃ r : K₀, algClosedBase_incl Ω Ebar K₀ ι e u
      = (1 ⊗ₜ[Ω] r) * algClosedBase_incl Ω Ebar K₀ ι e v := by
  classical
  have : Infinite Ω := inferInstance
  set κ := Module.Free.ChooseBasisIndex Ω Ebar with hκ
  set b : Module.Basis κ Ω Ebar := Module.Free.chooseBasis Ω Ebar with hb
  set co : (Ebar ⊗[Ω] MvPolynomial ι Ω) → κ → MvPolynomial ι Ω := fun w i =>
    (𝒬                           (MvPolynomial ι Ω) b).repr
      (𝒢                          Ω Ebar (MvPolynomial ι Ω) w) i with hco
  have hcop : ∀ w i, co w i = (𝒬                           (MvPolynomial ι Ω) b).repr
      (𝒢                          Ω Ebar (MvPolynomial ι Ω) w) i := fun w i => by rw [hco]
  have hvc_ne : ∃ i, co v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv
    have h0 : (𝒢                          Ω Ebar (MvPolynomial ι Ω) v) = 0 := by
      apply (𝒬                           (MvPolynomial ι Ω) b).repr.injective
      rw [map_zero]
      refine Finsupp.ext (fun i => ?_)
      rw [← hcop v i, hcon i, Finsupp.coe_zero, Pi.zero_apply]
    have hinj := (𝒢                          Ω Ebar (MvPolynomial ι Ω)).injective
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
      have hadlam : 𝒯                 lam (a d) ≠ 0 := fun h => hlam (by rw [h, zero_mul])
      have hvstarlam : 𝒯                 lam (co v istar) ≠ 0 := fun h => hlam (by rw [h, mul_zero])
      set Φ := algClosedBase_myPhi Ω Ebar ι lam with hΦ
      set pu := Φ u with hpu
      set pv := Φ v with hpv
      have hpv_ne : pv ≠ 0 := by
        intro h
        apply hvstarlam
        have hb2 := algClosedBase_myPhi_repr Ω Ebar ι b lam v istar
        rw [← hΦ, ← hpv, h, ← hcop v istar] at hb2
        simpa using hb2.symm
      have hΦrel : ∑ j ∈ 𝒶            (d + 1),
          algebraMap Ω Ebar (𝒯                 lam (a j)) * pu ^ j * pv ^ (d - j) = 0 := by
        have := congrArg Φ hrel
        rw [map_sum, map_zero] at this
        rw [← this]
        apply 𝓏                rfl
        intro j hj
        rw [map_mul, map_mul, map_pow, map_pow, ← hpu, ← hpv]
        congr 1
        congr 1
        rw [hΦ, algClosedBase_myPhi_tmul, one_mul, 𝓯                         ]
      set β := pu * pv⁻¹ with hβ
      have hβrel : ∑ j ∈ 𝒶            (d + 1),
          algebraMap Ω Ebar (𝒯                 lam (a j)) * β ^ j = 0 := by
        have hpvd : pv ^ d ≠ 0 := pow_ne_zero d hpv_ne
        apply mul_right_cancel₀ hpvd
        rw [zero_mul, ← hΦrel, 𝔚             ]
        apply 𝓏                rfl
        intro j hj
        rw [𝔔               , 𝔧              ] at hj
        have hk : pv⁻¹ ^ j * pv ^ d = pv ^ (d - j) := by
          have h2 : pv ^ d = pv ^ j * pv ^ (d - j) := by rw [← pow_add, 𝓖                   hj]
          rw [h2, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hpv_ne), one_mul]
        rw [hβ, mul_pow, mul_assoc, mul_assoc, hk, mul_assoc]
      have hβint : IsIntegral Ω β :=
        algClosedBase_isIntegral_of_relation Ω Ebar d (fun j => 𝒯                 lam (a j))
          hadlam β hβrel
      obtain ⟨cc, hcc⟩ := algClosedBase_omega_alg_closed_in_Ebar Ω Ebar β hβint
      have hpu_eq : pu = cc • pv := by
        rw [𝒴               , hcc, hβ, mul_assoc, inv_mul_cancel₀ hpv_ne, mul_one]
      have hslice : ∀ i, 𝒯                 lam (co u i) = cc * 𝒯                 lam (co v i) := by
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
  apply (𝒢                          Ω Ebar K₀).injective
  apply (𝒬                           K₀ b).repr.injective
  ext i
  rw [algClosedBase_incl_repr Ω Ebar K₀ ι e b u i, ← hcop u i]
  rw [map_mul]
  rw [𝒸                              ]
  rw [show (r ⊗ₜ[Ω] (1 : Ebar)) * (𝒢                          Ω Ebar K₀)
      (algClosedBase_incl Ω Ebar K₀ ι e v)
      = r • (𝒢                          Ω Ebar K₀) (algClosedBase_incl Ω Ebar K₀ ι e v) from by
    rw [𝒴               , 𝓅                                     , 𝕥                            ]]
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
      (∑ j ∈ 𝒶            (d + 1), (1 ⊗ₜ[Ω] a j) * u ^ j * v ^ (d - j) = 0) ∧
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
  set cc : MvPolynomial ι Ω := ∏ i ∈ 𝒶            (d + 1), cj i with hcc
  have hccne : cc ≠ 0 := by
    rw [hcc]; exact 𝓼.mpr                       (fun i _ => hcjne i)
  set a : ℕ → MvPolynomial ι Ω :=
    fun j => (∏ i ∈ (𝒶            (d + 1)).erase j, cj i) * aj j with ha
  have hkey : ∀ j ∈ 𝒶            (d + 1), jK cc * p.coeff j = jK (a j) := by
    intro j hj
    have hsplit : cc = (∏ i ∈ (𝒶            (d + 1)).erase j, cj i) * cj j := by
      rw [hcc, 𝓽                     _ _ hj]
    rw [hsplit, ha, map_mul, map_mul]
    rw [mul_assoc, hcjeq j]
  have had : a d ≠ 0 := by
    have hdmem : d ∈ 𝒶            (d + 1) := 𝕬                          d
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
  have haeval : ∑ j ∈ 𝒶            (d + 1),
      algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) * β ^ j = 0 := by
    have h0 : (𝕝                β) p = 0 := minpoly.aeval K₀ β
    rw [𝕙                            ] at h0
    rw [← h0]
    apply 𝓏                rfl
    intro j _
    rw [𝒴               ]
  have key : ∀ j ∈ 𝒶            (d + 1),
      aM (incl ((1 ⊗ₜ[Ω] a j) * u₀ ^ j * v ^ (d - j)))
        = aM ((1 : Ebar) ⊗ₜ[Ω] jK cc)
          * (algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀)) (p.coeff j) * β ^ j)
          * aM (incl v) ^ d := by
    intro j hj
    have hjle : j ≤ d := 𝔧.mp               (𝔔.mp                hj)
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
        rw [𝒷                                  , one_mul, ← (hkey j hj)]
      rw [hsplit2, map_mul, hbridge, hbridge]
    rw [hcoeff]
    have hpow : aM (incl v) ^ j * aM (incl v) ^ (d - j) = aM (incl v) ^ d := by
      rw [← pow_add, 𝓖                   hjle]
    rw [← hpow]
    ring
  rw [𝓏                rfl key]
  rw [← 𝔚             , ← 𝕮             ]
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
    β ∈ 𝒲         (algebraMap K₀ (FractionRing (Ebar ⊗[Ω] K₀))) := by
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
    rw [𝕔                              (minpoly.ne_zero hint), hdeg]; rfl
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
  let algKtB : Algebra Kt (Ebar ⊗[Ω] Kt) := 𝒳                                 
  set B := Ebar ⊗[Ω] Kt with hB
  have hsc : separableClosure Kt (FractionRing B) = ⊥ :=
    sepClosed_K0_in_M Ω Ebar Kt ι e (fun _ => rfl)
  have hMfield : IsField ((FractionRing B) ⊗[Kt] F') :=
    tensorSep_finite_isField' Kt (FractionRing B) hsc F'
  let : Field ((FractionRing B) ⊗[Kt] F') := hMfield.toField
  have hMdom : IsDomain ((FractionRing B) ⊗[Kt] F') := 𝓸             
  have hBF'dom : IsDomain (B ⊗[Kt] F') := by
    let ψ : B →ₐ[Kt] (FractionRing B) := IsScalarTower.toAlgHom Kt B (FractionRing B)
    have hψinj : Function.Injective ψ := IsFractionRing.injective B (FractionRing B)
    let Φ : (B ⊗[Kt] F') →ₐ[Kt] ((FractionRing B) ⊗[Kt] F') :=
      𝒜                         ψ (AlgHom.id Kt F')
    have hΦinj : Function.Injective Φ :=
      TensorProduct.map_injective_of_flat_flat ψ.toLinearMap (AlgHom.id Kt F').toLinearMap
        hψinj 𝓢                    
    exact 𝓃                           Φ.toRingHom hΦinj
  have eglue : (Ebar ⊗[Ω] Kt) ⊗[Kt] F' ≃+* Ebar ⊗[Ω] F' := by
    have hmap : ∀ x : Kt, (algebraMap Kt (Ebar ⊗[Ω] Kt)) x = 1 ⊗ₜ[Ω] x := fun x => rfl
    have einner : (Ebar ⊗[Ω] Kt) ≃ₐ[Kt] (Kt ⊗[Ω] Ebar) :=
      AlgEquiv.ofRingEquiv (f := (𝒢                          Ω Ebar Kt).toRingEquiv)
        (by intro x; rw [hmap]; simp)
    have e0 := 𝒢                          Kt (Ebar ⊗[Ω] Kt) F'
    have e1 := 𝓀                           (AlgEquiv.refl (R := Kt) (A₁ := F')) einner
    have e2 := 𝒩                                      Ω Kt Kt F' Ebar
    have e3 := 𝒢                          Ω F' Ebar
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
    have heq : 𝒲         (Subtype.val : (↑s:Set F')→F') = (↑s : Set F') := Subtype.range_coe
    exact heq ▸ hx
  have hEFTk : Algebra.EssFiniteType ↥K₀ F' := 𝓜                             Ω ↥K₀ F'
  have hfinK0 : Module.Finite ↥K₀ F' := 𝓁                                             
  have hai : AlgebraicIndependent Ω (Subtype.val : (↑s:Set F')→F') := htb.left
  have hadj : IntermediateField.adjoin Ω (𝒲         (Subtype.val : (↑s:Set F')→F')) = K₀ := by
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
    𝔘                                  efield.symm.toRingEquiv (RingEquiv.refl F')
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
        rw [𝒴               , 𝒴               , hKtmap, AlgEquiv.apply_symm_apply]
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
    𝒩                                      P Ω Ebar Ebar L'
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
  exact 𝓗                                    (PrimeSpectrum.continuous_comap _) hcomp
private theorem toLinearMap_map_id_eq_lTensor {R S A B D : Type*} [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [CommRing D] [Algebra R S] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] [Algebra R B] [Algebra R D] (g : B →ₐ[R] D) :
    (𝒜                         (AlgHom.id S A) g).toLinearMap = LinearMap.lTensor A g.toLinearMap :=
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
  have estar := 𝒩                                      Ls P Ebar Ebar L
  let gM := 𝒜                         (AlgHom.id Ebar Ebar) g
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
  have hExact : 𝔑              kL gL := LinearMap.exact_subtype_ker_map gL
  have hExactE : 𝔑              (LinearMap.lTensor Ebar kL) (LinearMap.lTensor Ebar gL) :=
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
        have hpow := 𝓉                             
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
    refine ⟨𝓵            ^ (q ^ n) - 𝓶            a, ?_, ?_⟩
    · apply 𝕀                           
      exact (Nat.one_le_iff_ne_zero).mp (Nat.one_le_pow _ _ hq)
    · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      have : (Ideal.Quotient.mk N) t ^ (q ^ n) = algebraMap L (T ⧸ N) a := by
        rw [← map_pow]
        show (Ideal.Quotient.mk N) (t ^ (q^n)) = (Ideal.Quotient.mk N) (algebraMap L T a)
        rw [ha]
      rw [this]; ring
  exact (𝔛                                      hinj).mp (𝓨               L)
theorem tensor_qpow_mem_rightRange
    (Ls : Type*) [Field Ls] (P : Type*) [Field P] [Algebra Ls P] [IsPurelyInseparable Ls P]
    (L : Type*) [Field L] [Algebra Ls L]
    (q : ℕ) [ExpChar Ls q] :
    letI : Algebra L (P ⊗[Ls] L) := 𝒳                                 
    ∀ z : P ⊗[Ls] L, ∃ n : ℕ, z ^ (q ^ n) ∈ (algebraMap L (P ⊗[Ls] L)).range := by
  let : Algebra L (P ⊗[Ls] L) := 𝒳                                 
  set R := P ⊗[Ls] L with hR
  have hqne : q ≠ 0 := (expChar_pos Ls q).ne'
  have e1 : ∀ (l : L), (algebraMap L R) l = 1 ⊗ₜ[Ls] l := fun l => rfl
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul b x =>
      obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem Ls q b
      refine ⟨n, c • x ^ (q ^ n), ?_⟩
      rw [𝓉                             , ← hc, e1,
        𝓆                             , TensorProduct.smul_tmul]
  | add z w hz hw =>
      obtain ⟨nz, hnz⟩ := hz
      obtain ⟨nw, hnw⟩ := hw
      refine ⟨max nz nw, ?_⟩
      have : ExpChar R q := expChar_of_injective_ringHom (algebraMap Ls R).injective q
      have hmono : ∀ (u : R) (k m : ℕ), u ^ (q ^ k) ∈ (algebraMap L R).range → k ≤ m →
          u ^ (q ^ m) ∈ (algebraMap L R).range := fun u k m hk hkm => by
        rw [show u ^ (q ^ m) = (u ^ (q ^ k)) ^ (q ^ (m - k)) by
          rw [← pow_mul, ← pow_add, 𝓖                   hkm]]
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
    (hLs : ∀ c : Ls, φ (algebraMap Ls L c) ∈ 𝒲         (algebraMap P L'))
    (hspan : Submodule.span P (𝒲         φ) = ⊤) :
    (⊤ : IntermediateField P L').FG := by
  classical
  refine ⟨s.image φ, ?_⟩
  set K := IntermediateField.adjoin P ((s.image φ : Finset L') : Set L') with hK
  have hsK : (φ '' (s : Set L)) ⊆ (K : Set L') := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    apply IntermediateField.subset_adjoin
    simp only [𝓐               , Set.mem_image, 𝕴             ]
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
  have hy : y ∈ Submodule.span P (𝒲         φ) := by rw [hspan]; trivial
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
    Submodule.span P (𝒲         (fun l : L => g (1 ⊗ₜ[Ls] l))) = ⊤ := by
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
  let instLalg : Algebra L (P ⊗[Ls] L) := 𝒳                                 
  let instLsL' : Algebra Ls L' := ((algebraMap P L').comp (algebraMap Ls P)).toAlgebra
  have : IsScalarTower Ls P L' := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  set ψ : L →ₐ[Ls] L' := (g.restrictScalars Ls).comp 𝒥                                  with hψ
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
    show (g.restrictScalars Ls) (𝒥                                  l) = g t ^ (q ^ a)
    rw [← map_pow]
    show g (𝒥                                  l) = g (t ^ (q ^ a))
    have hcast : (𝒥                                  l : P ⊗[Ls] L) = t ^ (q ^ a) := hl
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
  let instLalg : Algebra L (P ⊗[Ls] L) := 𝒳                                 
  obtain ⟨q, hq⟩ := ExpChar.exists Ls
  have : ExpChar Ls q := hq
  have hq1 : 1 ≤ q := expChar_pos Ls q
  have hprime : (nilradical (P ⊗[Ls] L)).IsPrime := by
    have hpB : (nilradical (L ⊗[Ls] P)).IsPrime :=
      (PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical).mp hirrLP
    exact nilradicalIsPrime_of_ringEquiv
      (𝒢                          Ls P L).toRingEquiv hpB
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
      (𝒥                                  : L →ₐ[Ls] (P ⊗[Ls] L)).toRingHom) s hs ?_ ?_
    · intro c
      refine ⟨algebraMap Ls P c, ?_⟩
      rw [RingHom.comp_apply]
      show algebraMap P ((P ⊗[Ls] L) ⧸ nilradical (P ⊗[Ls] L)) (algebraMap Ls P c)
        = g (𝒥                                  (algebraMap Ls L c))
      have h1 : (𝒥                                  (algebraMap Ls L c) : P ⊗[Ls] L)
          = algebraMap P (P ⊗[Ls] L) (algebraMap Ls P c) := by
        rw [𝓒                                       ,
          ← IsScalarTower.algebraMap_apply Ls P (P ⊗[Ls] L) c,
          𝓅                                     , 𝓆                             ,
          𝓆                             , ← TensorProduct.smul_tmul]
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
    fun M => 𝒜                         (AlgHom.id Ebar Ebar) M.val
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
        (𝒜                         (AlgHom.id Ebar Ebar) (IntermediateField.inclusion h)) := by
      show 𝒜                         (AlgHom.id Ebar Ebar) (M₁.val) = _
      rw [← 𝒻                             ]; congr 1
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
          rw [𝕷                   ] at h
          exact h
        · refine ⟨e ⊗ₜ[Ls] ⟨s, ?_⟩, ?_⟩
          · exact IntermediateField.subset_adjoin Ls {s} (𝓙                 s)
          · show 𝒜                         (AlgHom.id Ebar Ebar) _ _ = _
            rw [𝒰                             ]; rfl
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
end
end PortModule4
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
    Function.Injective (𝒜                         (AlgHom.id k R) f) := by
  have h : Function.Injective (TensorProduct.map (LinearMap.id : R →ₗ[k] R) f.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat' _ _ 𝓢                     hf
  intro x y hxy
  refine h (a₁ := x) (a₂ := y) ?_
  simpa [← AlgHom.toLinearMap_apply, 𝔇                                    ,
    TensorProduct.AlgebraTensorModule.map_eq] using hxy
variable {K : Type*} [Field K] [Algebra k K]
private theorem range_tensorProduct_map_val_mono {E₁ E₂ : IntermediateField k K} (h : E₁ ≤ E₂) :
    (𝒜                         (AlgHom.id k R) E₁.val).range ≤
      (𝒜                         (AlgHom.id k R) E₂.val).range := by
  have hcomp : (𝒜                         (AlgHom.id k R) E₂.val).comp
      (𝒜                         (AlgHom.id k R) (IntermediateField.inclusion h)) =
      𝒜                         (AlgHom.id k R) E₁.val := by
    rw [← 𝒻                             ]; rfl
  rw [← hcomp]
  exact AlgHom.range_comp_le_range _ _
private theorem exists_finiteDimensional_mem_range [Algebra.IsAlgebraic k K] (x : R ⊗[k] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      x ∈ (𝒜                         (AlgHom.id k R) E.val).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, zero_mem _⟩
  | tmul r a =>
      exact ⟨IntermediateField.adjoin k {a},
        IntermediateField.adjoin.finiteDimensional (𝓋                             a),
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
      (nilradical (R ⊗[k] K)).comap (𝒜                         (AlgHom.id k R) E.val) := fun E =>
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
    have hab : a * b ∈ Ideal.comap (𝒜                         (AlgHom.id k R) E.val)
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
    (𝒜                         (Ideal.Quotient.mkₐ K (nilradical A))
      (Ideal.Quotient.mkₐ K (nilradical B))) ?_ ?_
  · rw [𝔉                             _ _ (Ideal.Quotient.mkₐ_surjective K _)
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
    isPrime_nilradical_of_injective (𝒢                          k ksep R) (AlgEquiv.injective _) h
  have hRF : (nilradical (R ⊗[k] ((ksep ⊗[k] k') ⧸ m))).IsPrime :=
    isPrime_nilradical_of_injective
      (((𝒩                                      k ksep ksep ((ksep ⊗[k] k') ⧸ m)
            R).toRingEquiv.trans
          (𝒢                          k ((ksep ⊗[k] k') ⧸ m) R).toRingEquiv).symm)
      (RingEquiv.injective _)
      (isPrime_nilradical_tensorProduct_of_isSepClosed ksep _ _ hF hR)
  exact isPrime_nilradical_of_injective _
    (injective_tensorProduct_map_id (R := R)
      ((Ideal.Quotient.mkₐ k m).comp 𝒥                                 )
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
  have : Algebra.IsAlgebraic k ksep := 𝔜                             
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
end
end PortModule6
open scoped TensorProduct
end
end

section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R : Type} [CommRing R]
abbrev Stalk (m : MaximalSpectrum R) := Localization.AtPrime m.1
abbrev maximal (m : MaximalSpectrum R) := IsLocalRing.maximalIdeal (Stalk m)
abbrev Completed (m : MaximalSpectrum R) := AdicCompletion (maximal m) (Stalk m)
noncomputable def stageEquiv (m : MaximalSpectrum R) (n : ℕ) :
    (R ⧸ m.1 ^ n) ≃+* (Stalk m ⧸ maximal m ^ n) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdealPow m.1 (Stalk m) n).toRingEquiv
theorem stageEquiv_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b)
    (z : R ⧸ m.1 ^ b) :
    Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b z) =
      stageEquiv m a (Ideal.Quotient.factorPow m.1 h z) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl
theorem eval_natural {A : Type*} [CommRing A] (I : Ideal A) {a b : ℕ} (h : a ≤ b)
    (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I b x) =
      AdicCompletion.evalₐ I a x := by
  have hk (n : ℕ) : I^n • (⊤ : Ideal A) ≤ I^n := Ideal.mul_le_left
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (hk b),
      ← AdicCompletion.factor_eval_eq_evalₐ I x (hk a)]
  have hx := x.property h
  change Submodule.mapQ _ _ LinearMap.id _ (x.val b) = x.val a at hx
  change Ideal.Quotient.factorPow I h (Submodule.factor (hk b) (x.val b)) =
    Submodule.factor (hk a) (x.val a)
  rw [← hx]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val b)
  rw [← hr]
  rfl
noncomputable def stageValue (m : MaximalSpectrum R) (n : ℕ) (x : Completed m) : R ⧸ m.1 ^ n :=
  (stageEquiv m n).symm (AdicCompletion.evalₐ (maximal m) n x)
theorem stageValue_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) (x : Completed m) :
    Ideal.Quotient.factorPow m.1 h (stageValue m b x) = stageValue m a x := by
  apply (stageEquiv m a).injective
  rw [← stageEquiv_natural m h]
  simpa [stageValue] using eval_natural (maximal m) h x
variable [IsNoetherianRing R] (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
def powerIdeal (m : MaximalSpectrum R) (n : ℕ) : FinIdeal R :=
  letI := hres m
  ⟨m.1 ^ n, Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n⟩
def readFinite (I : FinIdeal R) : profCompl R →+* R ⧸ I.1 :=
  (Pi.evalRingHom (fun J : FinIdeal R => R ⧸ J.1) I).comp (profCompl R).subtype
noncomputable def localStage (m : MaximalSpectrum R) (n : ℕ) :
    profCompl R →+* (Stalk m ⧸ maximal m ^ n) :=
  (stageEquiv m n).toRingHom.comp (readFinite (powerIdeal hres m n))
theorem localStage_natural (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (maximal m) h).comp (localStage hres m b) = localStage hres m a := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow (maximal m) h (stageEquiv m b (x.val (powerIdeal hres m b))) =
    stageEquiv m a (x.val (powerIdeal hres m a))
  exact (stageEquiv_natural m h (x.val (powerIdeal hres m b))).trans
    (congrArg (stageEquiv m a) (x.property (powerIdeal hres m b) (powerIdeal hres m a)
      (Ideal.pow_le_pow_right h)))
noncomputable def toProduct : profCompl R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m => AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h)
theorem stageValue_toProduct (m : MaximalSpectrum R) (n : ℕ) (x : profCompl R) :
    stageValue m n (toProduct hres x m) = x.val (powerIdeal hres m n) := by
  change (stageEquiv m n).symm (AdicCompletion.evalₐ _ _ (AdicCompletion.liftRingHom (maximal m)
    (localStage hres m) (fun h => localStage_natural hres m h) x)) = _
  rw [AdicCompletion.evalₐ_liftRingHom]
  exact (stageEquiv m n).symm_apply_apply _
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
theorem finite_quotient_power_cover {R : Type} [CommRing R] (I : FinIdeal R) :
    ∃ (n : ℕ) (m : MaximalSpectrum (R ⧸ I.1) → MaximalSpectrum R),
      (⨅ j, (m j).1 ^ n) ≤ I.1 := by
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  let q : R →+* Q := Ideal.Quotient.mk I.1
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let m (j : MaximalSpectrum Q) : MaximalSpectrum R :=
    ⟨j.1.comap q, Ideal.comap_isMaximal_of_surjective q hq⟩
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := Q)
  refine ⟨n, m, ?_⟩
  intro x hx
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have h : q x ∈ ⨅ j : MaximalSpectrum Q, j.1 ^ n := by
    apply Ideal.mem_iInf.mpr
    intro j
    have hj := Ideal.mem_map_of_mem q (Ideal.mem_iInf.mp hx j)
    change q x ∈ Ideal.map q ((j.1.comap q) ^ n) at hj
    rwa [Ideal.map_pow, Ideal.map_comap_of_surjective q hq] at hj
  rw [← IsArtinianRing.nilradical_pow_eq_iInf Q n, hn] at h
  exact h
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
theorem lift_of_finite_approximation {R T : Type} [CommRing R]
    (J : T → FinIdeal R) (v : (i : T) → R ⧸ (J i).1)
    (approx : ∀ s : Finset T, ∃ r : R, ∀ i ∈ s, Ideal.Quotient.mk (J i).1 r = v i) :
    ∃ x : profCompl R, ∀ i, x.val (J i) = v i := by
  classical
  choose a ha using approx
  let β : FinIdeal R ⊕ T → Type := Sum.elim (fun I => R ⧸ I.1) (fun _ => PUnit)
  have (i : FinIdeal R ⊕ T) : Finite (β i) := by
    cases i with
    | inl I => exact I.prop
    | inr t => exact inferInstanceAs (Finite PUnit)
  let g (s : Finset (FinIdeal R ⊕ T)) : (i : FinIdeal R ⊕ T) → β i
    | .inl I => Ideal.Quotient.mk I.1 (a s.toRight)
    | .inr _ => PUnit.unit
  obtain ⟨χ, hχ⟩ := 𝕭                     g
  let x (I : FinIdeal R) : R ⧸ I.1 := χ (.inl I)
  have hx (I K : FinIdeal R) (hle : I.1 ≤ K.1) : Ideal.Quotient.factor hle (x I) = x K := by
    obtain ⟨t, _, ht⟩ := hχ {Sum.inl I, Sum.inl K}
    change Ideal.Quotient.factor hle (χ (.inl I)) = χ (.inl K)
    rw [ht _ (by simp), ht _ (by simp)]
    rfl
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i
  obtain ⟨t, hst, ht⟩ := hχ {Sum.inl (J i), Sum.inr i}
  change χ (.inl (J i)) = v i
  rw [ht _ (by simp)]
  exact ha _ i (𝕯.mpr                  (hst (by simp)))
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
theorem finite_power_approximation {R : Type} [CommRing R]
    (v : (m : MaximalSpectrum R) → (n : ℕ) → R ⧸ m.1 ^ n)
    (hv : ∀ (m : MaximalSpectrum R) {a b : ℕ} (h : a ≤ b),
      Ideal.Quotient.factorPow m.1 h (v m b) = v m a)
    (s : Finset (MaximalSpectrum R × ℕ)) :
    ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (p.1.1 ^ p.2) r = v p.1 p.2 := by
  classical
  let T := s.image Prod.fst
  let N := s.sup Prod.snd
  let J (m : T) : Ideal R := m.val.1 ^ N
  have hcop : Pairwise (fun i j : T => IsCoprime (J i) (J j)) := by
    intro i j hij
    exact (i.val.isCoprime_of_ne (Subtype.val_injective.ne hij)).pow
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := J) hcop (fun m => v m.val N)
  refine ⟨r, ?_⟩
  intro p hp
  have hm : p.1 ∈ T := 𝕳.mpr                ⟨p, hp, rfl⟩
  have hn : p.2 ≤ N := 𝕵             (f := Prod.snd) hp
  have htop : Ideal.Quotient.mk (p.1.1 ^ N) r = v p.1 N := hr ⟨p.1, hm⟩
  exact (congrArg (Ideal.Quotient.factorPow p.1.1 hn) htop).trans (hv _ hn)
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (hres : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
theorem toProduct_injective : Function.Injective (toProduct hres) := by
  classical
  intro x y h
  have hs (m : MaximalSpectrum R) (n : ℕ) :
      x.val (powerIdeal hres m n) = y.val (powerIdeal hres m n) := by
    change @Eq (R ⧸ m.1 ^ n) _ _
    exact (stageValue_toProduct hres m n x).symm.trans
      ((congrArg (stageValue m n) (congrFun h m)).trans (stageValue_toProduct hres m n y))
  apply Subtype.ext
  funext I
  let Q := R ⧸ I.1
  let : Finite Q := I.prop
  obtain ⟨n, m, hbelow⟩ := finite_quotient_power_cover I
  let F (j : MaximalSpectrum Q) : Ideal R := (m j).1 ^ n
  let : ∀ j : MaximalSpectrum Q, Finite (R ⧸ F j) := fun j => (powerIdeal hres (m j) n).prop
  let U : FinIdeal R := ⟨⨅ j, F j,
    𝒱                   (Ideal.quotientInfToPiQuotient F) (Ideal.quotientInfToPiQuotient_inj F)⟩
  have hU : x.val U = y.val U := by
    apply Ideal.quotientInfToPiQuotient_inj F
    funext j
    let J := powerIdeal hres (m j) n
    have hj : U.1 ≤ J.1 := iInf_le F j
    have hf (z : R ⧸ U.1) :
        Ideal.quotientInfToPiQuotient F z j = Ideal.Quotient.factor hj z := by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
      rfl
    rw [hf, hf, x.property U J hj, y.property U J hj]
    exact hs (m j) n
  exact (x.property U I hbelow).symm.trans ((congrArg (Ideal.Quotient.factor hbelow) hU).trans
    (y.property U I hbelow))
theorem toProduct_surjective : Function.Surjective (toProduct hres) := by
  intro y
  let J (p : MaximalSpectrum R × ℕ) := powerIdeal hres p.1 p.2
  let v (p : MaximalSpectrum R × ℕ) : R ⧸ (J p).1 := stageValue p.1 p.2 (y p.1)
  have happ (s : Finset (MaximalSpectrum R × ℕ)) :
      ∃ r : R, ∀ p ∈ s, Ideal.Quotient.mk (J p).1 r = v p :=
    finite_power_approximation (fun m n => stageValue m n (y m))
      (fun m _ _ h => stageValue_natural m h (y m)) s
  obtain ⟨x, hx⟩ := lift_of_finite_approximation J v happ
  refine ⟨x, ?_⟩
  funext m
  apply AdicCompletion.ext_evalₐ
  intro n
  apply (stageEquiv m n).symm.injective
  change stageValue m n (toProduct hres x m) = stageValue m n (y m)
  rw [stageValue_toProduct]
  exact hx (m, n)
noncomputable def profiniteEquivCompletedStalks :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m :=
  RingEquiv.ofBijective (toProduct hres) ⟨toProduct_injective hres, toProduct_surjective hres⟩
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
variable {R : Type} [CommRing R] [IsNoetherianRing R]
noncomputable def closedResidueEquiv (m : MaximalSpectrum R) :
    (R ⧸ m.1) ≃+* IsLocalRing.ResidueField (Completed m) :=
  (IsLocalization.AtPrime.equivQuotMaximalIdeal m.1 (Stalk m)).trans
    (RingEquiv.ofBijective (IsLocalRing.ResidueField.map (algebraMap (Stalk m) (Completed m)))
      (AdicCompletion.residueField_map_bijective (Stalk m)))
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Arithmetic
theorem int_jacobson_bot : Ideal.jacobson (⊥ : Ideal ℤ) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  have hu := (Ideal.mem_jacobson_bot.mp hx) x
  rcases Int.isUnit_iff.mp hu with h | h
  · nlinarith [sq_nonneg x]
  · nlinarith [sq_nonneg x]
theorem int_isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    exact int_jacobson_bot
  · let : P.IsMaximal := hP.isMaximal_of_ne_bot h
    exact Ideal.jacobson_eq_self_of_isMaximal
theorem finite_field_of_finite_int_module (K : Type*) [Field K] [Module.Finite ℤ K] :
    Finite K := by
  have hchar : ringChar K ≠ 0 := by
    intro h
    let : CharP K 0 := h ▸ (inferInstance : CharP K (ringChar K))
    let : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K)
        (𝓨               K))
  let : NeZero (ringChar K) := ⟨hchar⟩
  let : Algebra (ZMod (ringChar K)) K := 𝓧            K (ringChar K)
  let : Module.Finite (ZMod (ringChar K)) K :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
  exact Module.finite_of_finite (ZMod (ringChar K))
theorem finite_field_of_finiteType_int (K : Type*) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  let : IsJacobsonRing ℤ := int_isJacobsonRing
  let : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  exact finite_field_of_finite_int_module K
theorem finite_closed_residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R]
    (m : MaximalSpectrum R) : Finite (R ⧸ m.1) := by
  let := Ideal.Quotient.field m.1
  refine @finite_field_of_finiteType_int (R ⧸ m.1) (Ideal.Quotient.field m.1) ?_
  exact 𝓛                                (Ideal.Quotient.mk m.1).toIntAlgHom
    Ideal.Quotient.mk_surjective
end ProfiniteDomain.Arithmetic
namespace ProfiniteDomain.LocalFactors
def Primitive {A : Type*} [CommRing A] (e : A) : Prop :=
  e ≠ 0 ∧ IsIdempotentElem e ∧
    ∀ f : A, IsIdempotentElem f → e * f = f → f = 0 ∨ f = e
theorem local_idempotent_zero_or_one {A : Type*} [CommRing A] [IsLocalRing A]
    {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
  · left
    have hc := (IsIdempotentElem.iff_eq_one_of_isUnit h).mp he.one_sub
    simpa using hc
variable {ι κ : Type*}
variable (R : ι → Type*) (S : κ → Type*)
variable [∀ i, CommRing (R i)] [∀ j, CommRing (S j)]
noncomputable def coordinate (i : ι) : ∀ k, R k := by
  classical exact Pi.single i 1
@[simp] theorem coordinate_same (i : ι) : coordinate R i i = 1 := by
  classical simp [coordinate]
theorem coordinate_other {i k : ι} (h : k ≠ i) : coordinate R i k = 0 := by
  classical simp [coordinate, h]
theorem coordinate_idempotent (i : ι) : IsIdempotentElem (coordinate R i) := by
  classical
  change Pi.single i (1 : R i) * Pi.single i 1 = Pi.single i 1
  rw [← Pi.single_mul, one_mul]
variable [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)]
theorem coordinate_nonzero (i : ι) : coordinate R i ≠ 0 := by
  intro h
  simpa using congrFun h i
theorem coordinate_primitive (i : ι) : Primitive (coordinate R i) := by
  classical
  refine ⟨coordinate_nonzero R i, coordinate_idempotent R i, ?_⟩
  intro f hf h
  have hsingle : Pi.single i (f i) = f := by
    simpa [coordinate] using ((Pi.single_mul_left (f := f) (i := i) (1 : R i)).trans h)
  have hi : IsIdempotentElem (f i) := congrFun hf.eq i
  rcases local_idempotent_zero_or_one hi with hz | ho
  · exact Or.inl (by simpa [hz] using hsingle.symm)
  · exact Or.inr (by simpa [ho, coordinate] using hsingle.symm)
theorem primitive_iff_coordinate (e : ∀ i, R i) :
    Primitive e ↔ ∃ i, e = coordinate R i := by
  classical
  constructor
  · rintro ⟨hne, he, hmin⟩
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hoi : e i = 1 :=
      (local_idempotent_zero_or_one (show IsIdempotentElem (e i) from congrFun he.eq i)).resolve_left hi
    have hfix : e * coordinate R i = coordinate R i := by
      simpa [coordinate, hoi] using (Pi.single_mul_right (f := e) (i := i) (1 : R i)).symm
    exact ⟨i, ((hmin _ (coordinate_idempotent R i) hfix).resolve_left (coordinate_nonzero R i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact coordinate_primitive R i
theorem coordinate_injective : Function.Injective (coordinate R) := by
  intro i j h
  by_contra hne
  have h' := congrFun h i
  rw [coordinate_same, coordinate_other R hne] at h'
  exact one_ne_zero h'
noncomputable def coordinateEquiv : ι ≃ {e : ∀ i, R i // Primitive e} :=
  Equiv.ofBijective (fun i => ⟨coordinate R i, coordinate_primitive R i⟩)
    ⟨fun _ _ h => coordinate_injective R (congrArg Subtype.val h), by
      intro e
      obtain ⟨i, hi⟩ := (primitive_iff_coordinate R e.val).mp e.property
      exact ⟨i, Subtype.ext hi.symm⟩⟩
section Transport
variable {A B : Type*} [CommRing A] [CommRing B]
theorem Primitive.map (f : A ≃+* B) {e : A} (h : Primitive e) : Primitive (f e) := by
  refine ⟨fun hz => h.1 (f.injective (by simpa using hz)), ?_, ?_⟩
  · change f e * f e = f e
    rw [← map_mul, h.2.1.eq]
  · intro a ha hef
    have hpre : IsIdempotentElem (f.symm a) := by
      change f.symm a * f.symm a = f.symm a
      rw [← map_mul, ha.eq]
    have hfix : e * f.symm a = f.symm a := by
      apply f.injective
      simpa using hef
    rcases h.2.2 _ hpre hfix with hz | he
    · exact Or.inl (by simpa using congrArg f hz)
    · exact Or.inr (by simpa using congrArg f he)
def primitiveEquiv (f : A ≃+* B) : {e : A // Primitive e} ≃ {e : B // Primitive e} where
  toFun e := ⟨f e.val, e.property.map f⟩
  invFun e := ⟨f.symm e.val, e.property.map f.symm⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
end Transport
variable (φ : (∀ i, R i) ≃+* (∀ j, S j))
noncomputable def indexEquiv : ι ≃ κ :=
  (coordinateEquiv R).trans ((primitiveEquiv φ).trans (coordinateEquiv S).symm)
theorem map_coordinate (i : ι) :
    φ (coordinate R i) = coordinate S (indexEquiv R S φ i) :=
  congrArg Subtype.val ((coordinateEquiv S).apply_symm_apply
    (primitiveEquiv φ (coordinateEquiv R i))).symm
section Factor
omit [∀ i, IsLocalRing (R i)] [∀ j, IsLocalRing (S j)] in
open Classical in
theorem eval_single {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) (x : ∀ i, R i) :
    φ (Pi.single i (x i)) j = φ x j := by
  have heq : Pi.single i (x i) = coordinate R i * x := by
    simpa [coordinate] using (Pi.single_mul_left (f := x) (i := i) (1 : R i))
  simp [heq, map_mul, h]
noncomputable def factorEquivOfCoordinate {i : ι} {j : κ}
    (h : φ (coordinate R i) = coordinate S j) : R i ≃+* S j := by
  classical
  have hh : φ.symm (coordinate S j) = coordinate R i := by rw [← h, φ.symm_apply_apply]
  refine
    { toFun := fun a => φ (Pi.single i a) j
      invFun := fun b => φ.symm (Pi.single j b) i
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }
  · intro a
    simpa using eval_single S R φ.symm hh (φ (Pi.single i a))
  · intro b
    simpa using eval_single R S φ h (φ.symm (Pi.single j b))
  · intro a b
    simp [Pi.single_mul, map_mul]
  · intro a b
    simp [Pi.single_add, map_add]
noncomputable def factorEquiv (i : ι) : R i ≃+* S (indexEquiv R S φ i) :=
  factorEquivOfCoordinate R S φ (map_coordinate R S φ i)
end Factor
end ProfiniteDomain.LocalFactors
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R S : Type} [CommRing R] [CommRing S] [hNR : IsNoetherianRing R] [hNS : IsNoetherianRing S]
variable (hR : ∀ m : MaximalSpectrum R, Finite (R ⧸ m.1))
variable (hS : ∀ m : MaximalSpectrum S, Finite (S ⧸ m.1))
include hR hS hNR hNS
theorem exists_closedPointMatching_of_finiteResidues (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let f := ((profiniteEquivCompletedStalks hR).symm.trans e).trans (profiniteEquivCompletedStalks hS)
  let σ := LocalFactors.indexEquiv (Completed (R := R)) (Completed (R := S)) f
  refine ⟨σ, fun m => ?_⟩
  let g : Completed m ≃+* Completed (σ m) :=
    LocalFactors.factorEquiv (Completed (R := R)) (Completed (R := S)) f m
  exact ⟨⟨g⟩, ⟨((closedResidueEquiv m).trans
    (IsLocalRing.ResidueField.mapEquiv g)).trans (closedResidueEquiv (σ m)).symm⟩⟩
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
noncomputable def finiteTypeProfiniteEquiv (R : Type) [CommRing R] [Algebra.FiniteType ℤ R] :
    profCompl R ≃+* ∀ m : MaximalSpectrum R, Completed m := by
  let : IsNoetherianRing R := 𝒪                                   ℤ R
  exact profiniteEquivCompletedStalks (Arithmetic.finite_closed_residue R)
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem exists_closedPointMatching (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S, ∀ m,
      Nonempty (Completed m ≃+* Completed (σ m)) ∧
      Nonempty ((R ⧸ m.1) ≃+* (S ⧸ (σ m).1)) := by
  let : IsNoetherianRing R := 𝒪                                   ℤ R
  let : IsNoetherianRing S := 𝒪                                   ℤ S
  exact exists_closedPointMatching_of_finiteResidues (Arithmetic.finite_closed_residue R)
    (Arithmetic.finite_closed_residue S) e
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.PointBounds
open Module
theorem independent_restrictions {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (𝒲         t) = ⊤) :
    LinearIndependent K (fun f : A →ₐ[B] K => fun i => f (t i)) := by
  classical
  let u : (A →ₐ[B] K) → (A →* K) := fun f => f.toRingHom.toMonoidHom
  have hu : Function.Injective u := fun f g e => AlgHom.ext fun a => DFunLike.congr_fun e a
  have chars : LinearIndependent K (fun f : A →ₐ[B] K => fun a => f a) :=
    (linearIndependent_monoidHom A K).comp u hu
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  apply (linearIndependent_iff'.mp chars) s c _ i hi
  let L : A →ₗ[B] K := ∑ f ∈ s, c f • f.toLinearMap
  have hspan : Submodule.span B (𝒲         t) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change L (t j) = 0
    simpa [L, LinearMap.sum_apply, 𝔓               ] using congrFun h j
  funext a
  have ha : L a = 0 := hspan (by rw [ht]; trivial : a ∈ Submodule.span B (𝒲         t))
  simpa [L, LinearMap.sum_apply, 𝔓               ] using ha
theorem pointFiber_card_le {B A K : Type*} [CommRing B] [CommRing A] [Field K]
    [Algebra B A] [Algebra B K] {m : ℕ} (t : Fin m → A)
    (ht : Submodule.span B (𝒲         t) = ⊤) : 𝒞        (A →ₐ[B] K) ≤ m := by
  classical
  have h := independent_restrictions (K := K) t ht
  let : Finite (A →ₐ[B] K) := h.finite
  letI := 𝓎                (A →ₐ[B] K)
  simpa [𝓠                       ] using h.fintype_card_le_finrank
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem finite_polynomial_map_bound {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (d : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg : g.Finite) :
    ∃ m : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      𝒞        (A →ₐ[k] K) ≤ m * 𝒞        K ^ d := by
  classical
  let B := MvPolynomial (Fin d) k
  letI : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hg
  obtain ⟨m, t, ht⟩ := Module.Finite.exists_fin (R := B) (M := A)
  refine ⟨m, ?_⟩
  intro K _ _ _
  letI := 𝓎                K
  let r : (A →ₐ[k] K) → (Fin d → K) := fun f i => f (g (𝓮              i))
  let fiber (v : Fin d → K) := {f : A →ₐ[k] K // r f = v}
  have hfiber (v : Fin d → K) : Finite (fiber v) ∧ 𝒞        (fiber v) ≤ m := by
    let p : B →ₐ[k] K := 𝒦                  v
    letI : Algebra B K := p.toRingHom.toAlgebra
    let lift : fiber v → (A →ₐ[B] K) := fun x =>
      { x.1.toRingHom with
        commutes' := fun b => by
          have he : x.1.comp g = p := 𝓱                       fun i => by
            simpa [p, r] using congrFun x.2 i
          exact DFunLike.congr_fun he b }
    have hinj : Function.Injective lift := by
      intro x y h
      exact Subtype.ext (AlgHom.ext fun a => DFunLike.congr_fun h a)
    let : Finite (A →ₐ[B] K) := (independent_restrictions (K := K) t ht).finite
    exact ⟨𝒱                   lift hinj,
      (𝓷                             lift hinj).trans (pointFiber_card_le (K := K) t ht)⟩
  let (v : Fin d → K) : Finite (fiber v) := (hfiber v).1
  calc
    𝒞        (A →ₐ[k] K) = 𝒞        ((v : Fin d → K) × fiber v) :=
      𝒿              (Equiv.sigmaFiberEquiv r).symm
    _ = ∑ v : Fin d → K, 𝒞        (fiber v) := 𝔪             
    _ ≤ ∑ _v : Fin d → K, m := 𝔅                 fun v _ => (hfiber v).2
    _ = m * 𝒞        K ^ d := by simp [𝓠                       , Nat.mul_comm]
theorem finite_type_point_bound (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ (d m : ℕ) (g : MvPolynomial (Fin d) k →ₐ[k] A), Function.Injective g ∧ g.Finite ∧
      ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      𝒞        (A →ₐ[k] K) ≤ m * 𝒞        K ^ d := by
  obtain ⟨d, g, hg, hfinite⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨m, hm⟩ := finite_polynomial_map_bound d g hfinite
  exact ⟨d, m, g, hg, hfinite, hm⟩
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem ringKrullDim_eq_of_injective_integral (B A : Type*) [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) :
    ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hstrict : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have onto : Function.Surjective f := by
    intro b
    have hk : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp inj
    obtain ⟨Q, _, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal A)
        (by rw [← RingHom.ker_eq_comap_bot, hk]; exact bot_le)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr hcomap⟩
  have lift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum B,
      f a < b → ∃ a' : PrimeSpectrum A, a < a' ∧ f a' = b := by
    intro a b hab
    obtain ⟨Q, haQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    let q : PrimeSpectrum A := ⟨Q, hQ⟩
    have hq : f q = b := PrimeSpectrum.ext_iff.mpr hcomap
    refine ⟨q, lt_of_le_of_ne haQ ?_, hq⟩
    exact fun heq => hab.ne ((congrArg f heq).trans hq)
  change Order.krullDim (PrimeSpectrum A) = Order.krullDim (PrimeSpectrum B)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hstrict)
  rw [Order.krullDim_eq_iSup_coheight (α := PrimeSpectrum B)]
  apply iSup_le
  intro b
  obtain ⟨a, rfl⟩ := onto b
  rw [← Order.coheight_eq_of_strictMono f hstrict lift a]
  exact Order.coheight_le_krullDim a
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
theorem intrinsic_point_bound (k A : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ d m : ℕ, ringKrullDim A = d ∧ ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      𝒞        (A →ₐ[k] K) ≤ m * 𝒞        K ^ d := by
  obtain ⟨d, m, g, hinj, hfinite, bound⟩ := finite_type_point_bound k A
  let B := MvPolynomial (Fin d) k
  letI : Algebra B A := g.toRingHom.toAlgebra
  let : Module.Finite B A := hfinite
  refine ⟨d, m, (ringKrullDim_eq_of_injective_integral B A hinj).trans ?_, bound⟩
  change ringKrullDim (MvPolynomial (Fin d) k) = d
  simp only [𝓔                                            , ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
variable {k A K : Type*} [CommRing k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]
theorem finite_algHom_points [Algebra.FiniteType k A] [Finite K] : Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨s, hs⟩ := (𝓈                      : (⊤ : Subalgebra k A).FG)
  let values (f : A →ₐ[k] K) (i : s) := f i.1
  apply 𝒱                   values
  intro f g h
  apply AlgHom.ext_of_adjoin_eq_top hs
  intro x hx
  exact congrFun h ⟨x, hx⟩
noncomputable def principalClosedPoints (a : A) :
    ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a = 0} := by
  let I := Ideal.span ({a} : Set A)
  have kill (f : A →ₐ[k] K) (ha : f a = 0) : ∀ x ∈ I, f x = 0 := by
    have hker : I ≤ RingHom.ker f.toRingHom := Ideal.span_le.mpr <| by
      intro x hx
      obtain rfl : x = a := hx
      exact ha
    exact fun x hx => hker hx
  let incl (f : (A ⧸ I) →ₐ[k] K) : {f : A →ₐ[k] K // f a = 0} :=
    ⟨f.comp (Ideal.Quotient.mkₐ k I), by
      change f (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (𝓙                 a)), map_zero]⟩
  exact
    { toFun := incl
      invFun := fun f => Ideal.Quotient.liftₐ I f.1 (kill f.1 f.2)
      left_inv := fun f => Ideal.Quotient.algHom_ext k (Ideal.Quotient.liftₐ_comp _ _ _)
      right_inv := fun f => Subtype.ext (Ideal.Quotient.liftₐ_comp _ _ _) }
noncomputable def principalOpenPoints (a : A) :
    (Localization.Away a →ₐ[k] K) ≃ {f : A →ₐ[k] K // f a ≠ 0} := by
  let L := Localization.Away a
  let restrict (f : L →ₐ[k] K) : {f : A →ₐ[k] K // f a ≠ 0} :=
    ⟨f.comp (𝕦              k A L), ((IsLocalization.Away.algebraMap_isUnit (S := L) a).map
      f.toRingHom).ne_zero⟩
  let extend (f : {g : A →ₐ[k] K // g a ≠ 0}) : L →ₐ[k] K :=
    IsLocalization.Away.liftAlgHom a (isUnit_iff_ne_zero.mpr f.2)
  have hr (f : {g : A →ₐ[k] K // g a ≠ 0}) : (restrict (extend f)).1 = f.1 := by
    apply AlgHom.ext
    intro x
    exact IsLocalization.Away.lift_eq a (g := f.1.toRingHom) (isUnit_iff_ne_zero.mpr f.2) x
  exact
    { toFun := restrict
      invFun := extend
      left_inv := fun f => IsLocalization.algHom_ext (Submonoid.powers a) (hr (restrict f))
      right_inv := fun f => Subtype.ext (hr f) }
noncomputable def principalPointPartition (a : A) :
    (((A ⧸ Ideal.span {a}) →ₐ[k] K) ⊕ (Localization.Away a →ₐ[k] K)) ≃ (A →ₐ[k] K) := by
  classical
  exact (Equiv.sumCongr (principalClosedPoints a) (principalOpenPoints a)).trans
    (Equiv.sumCompl (fun f : A →ₐ[k] K => f a = 0))
theorem point_count_open_add_closed (a : A) [Algebra.FiniteType k A] [Finite K] :
    𝒞        (A →ₐ[k] K) =
      𝒞        ((A ⧸ Ideal.span {a}) →ₐ[k] K) + 𝒞        (Localization.Away a →ₐ[k] K) := by
  let : Finite (A →ₐ[k] K) := finite_algHom_points
  let : Finite ((A ⧸ Ideal.span {a}) →ₐ[k] K) :=
    𝒱                   (principalClosedPoints a) (principalClosedPoints a).injective
  let : Finite (Localization.Away a →ₐ[k] K) :=
    𝒱                   (principalOpenPoints a) (principalOpenPoints a).injective
  exact (𝒿              (principalPointPartition a).symm).trans 𝔮           
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped nonZeroDivisors
theorem principalBoundary_bound (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ∈ A⁰) (d : ℕ)
    (hd : ringKrullDim A = (d : WithBot ℕ∞) + 1) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      𝒞        ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≤ C * 𝒞        K ^ d := by
  let D := A ⧸ Ideal.span {a}
  rcases subsingleton_or_nontrivial D with htriv | hn
  · let : Subsingleton D := htriv
    refine ⟨0, ?_⟩
    intro K _ _ _
    let : IsEmpty (D →ₐ[k] K) := ⟨fun f => zero_ne_one
      (by simpa only [map_zero, map_one] using
        (congrArg f (Subsingleton.elim (0 : D) 1)) : (0 : K) = 1)⟩
    change 𝒞        (D →ₐ[k] K) ≤ 0 * 𝒞        K ^ d
    simp
  · let : Nontrivial D := hn
    obtain ⟨e, C, he, bound⟩ := intrinsic_point_bound k D
    have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor ha
    change ringKrullDim D + 1 ≤ ringKrullDim A at hdrop
    rw [he, hd] at hdrop
    have hnat : e + 1 ≤ d + 1 := by exact_mod_cast hdrop
    refine ⟨C, ?_⟩
    intro K _ _ _
    exact (bound K).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right 𝔯            (Nat.succ_le_succ_iff.mp hnat)))
private def pointsCongr {k A B K : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing K]
    [Algebra k A] [Algebra k B] [Algebra k K] (e : A ≃ₐ[k] B) :
    (A →ₐ[k] K) ≃ (B →ₐ[k] K) where
  toFun f := f.comp e.symm.toAlgHom
  invFun f := f.comp e.toAlgHom
  left_inv f := AlgHom.ext fun x => by simp
  right_inv f := AlgHom.ext fun x => by simp
theorem common_principal_open_point_bound (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ∈ A⁰) (hb : b ∈ B⁰) (d : ℕ)
    (da : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (db : ringKrullDim B = (d : WithBot ℕ∞) + 1)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      𝒞        (A →ₐ[k] K) ≤ 𝒞        (B →ₐ[k] K) + C * 𝒞        K ^ d ∧
      𝒞        (B →ₐ[k] K) ≤ 𝒞        (A →ₐ[k] K) + C * 𝒞        K ^ d := by
  obtain ⟨c, hc⟩ := principalBoundary_bound k A a ha d da
  obtain ⟨c', hc'⟩ := principalBoundary_bound k B b hb d db
  refine ⟨max c c', ?_⟩
  intro K _ _ _
  have hopen := 𝒿              (pointsCongr (K := K) e)
  have hleft := point_count_open_add_closed (k := k) (K := K) a
  have hright := point_count_open_add_closed (k := k) (K := K) b
  have lc := (hc K).trans (𝔄                    _ (le_max_left c c'))
  have rc := (hc' K).trans (𝔄                    _ (le_max_right c c'))
  exact ⟨by omega, by omega⟩
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped nonZeroDivisors
theorem exists_away_isLocalization_of_fraction_embedding
    (R T K : Type*) [CommRing R] [IsDomain R] [CommRing T] [Field K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsFractionRing R K] [Algebra.FiniteType R T]
    (hTK : Function.Injective (algebraMap T K)) :
    ∃ f : R, f ≠ 0 ∧
      IsLocalization.Away f (Localization.Away (algebraMap R T f)) := by
  classical
  have hRT : Function.Injective (algebraMap R T) := by
    intro a b hab
    apply IsFractionRing.injective R K
    simpa only [IsScalarTower.algebraMap_apply R T K] using
      congrArg (algebraMap T K) hab
  have : IsDomain T := hTK.isDomain (algebraMap T K)
  obtain ⟨s, hs⟩ := 𝓈                      (R := R) (A := T)
  obtain ⟨f, hf⟩ :=
    IsLocalization.exist_integer_multiples (nonZeroDivisors R) s (algebraMap T K)
  have hf0 : (f : R) ≠ 0 := nonZeroDivisors.ne_zero f.property
  have hfT : algebraMap R T (f : R) ≠ 0 := by
    intro h
    exact hf0 (hRT (h.trans (map_zero _).symm))
  have hden : ∀ x ∈ 𝒽              R (s : Set T),
      ∃ (m : ℕ) (a : R), algebraMap R T (f : R) ^ m * x = algebraMap R T a := by
    intro x hx
    induction hx using 𝓺                        with
    | mem x hx =>
      obtain ⟨a, ha⟩ := hf x hx
      refine ⟨1, a, ?_⟩
      apply hTK
      simpa only [pow_one, map_mul, ← IsScalarTower.algebraMap_apply R T K,
        𝒴               ] using ha.symm
    | algebraMap a =>
      exact ⟨0, a, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, a, ha⟩ := hx
      obtain ⟨n, b, hb⟩ := hy
      refine ⟨m + n, a * (f : R) ^ n + b * (f : R) ^ m, ?_⟩
      simp only [map_add, map_mul, map_pow, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨m, a, ha⟩ := hx
      obtain ⟨n, b, hb⟩ := hy
      refine ⟨m + n, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  have hall : ∀ x : T,
      ∃ (m : ℕ) (a : R), algebraMap R T (f : R) ^ m * x = algebraMap R T a :=
    fun x => hden x (by rw [hs]; trivial)
  let U := Localization.Away (algebraMap R T (f : R))
  have hTU : Function.Injective (algebraMap T U) :=
    IsLocalization.injective U (powers_le_nonZeroDivisors_of_noZeroDivisors hfT)
  have hRU : Function.Injective (algebraMap R U) := by
    intro a b hab
    apply hRT
    apply hTU
    simpa only [← IsScalarTower.algebraMap_apply R T U] using hab
  refine ⟨f, hf0, ?_⟩
  apply IsLocalization.Away.mk
  · rw [IsScalarTower.algebraMap_apply R T U]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap R T (f : R))
  · intro z
    let x := (IsLocalization.Away.sec (algebraMap R T (f : R)) z).1
    let n := (IsLocalization.Away.sec (algebraMap R T (f : R)) z).2
    have hx : z * algebraMap T U (algebraMap R T (f : R)) ^ n = algebraMap T U x := by
      simpa only [map_pow] using
        IsLocalization.Away.sec_spec (S := U) (algebraMap R T (f : R)) z
    obtain ⟨m, a, ha⟩ := hall x
    refine ⟨n + m, a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R T U, pow_add, ← mul_assoc, hx]
    calc
      _ = algebraMap T U (algebraMap R T (f : R) ^ m * x) := by
        simp only [map_mul, map_pow, mul_comm]
      _ = algebraMap T U (algebraMap R T a) := congrArg (algebraMap T U) ha
      _ = algebraMap R U a := (IsScalarTower.algebraMap_apply R T U a).symm
  · intro a b hab
    exact ⟨0, by simpa using hRU hab⟩
theorem exists_away_equiv_of_fraction_embedding
    (R T K : Type*) [CommRing R] [IsDomain R] [CommRing T] [Field K]
    [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsFractionRing R K] [Algebra.FiniteType R T]
    (hTK : Function.Injective (algebraMap T K)) :
    ∃ f : R, f ≠ 0 ∧
      Nonempty (Localization.Away f ≃ₐ[R] Localization.Away (algebraMap R T f)) := by
  obtain ⟨f, hf, hloc⟩ := exists_away_isLocalization_of_fraction_embedding R T K hTK
  letI := hloc
  exact ⟨f, hf, ⟨IsLocalization.algEquiv (Submonoid.powers f) _ _⟩⟩
end ProfiniteDomain.PointBounds
section PortModule13
section
universe u
open Polynomial
namespace Field
theorem exists_hypersurface_localization_embedding {k K : Type u} [Field k] [Field K]
    [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K} (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (𝒦                  t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (𝒲         t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] :
    ∃ g : MvPolynomial (Fin (n + 1)) k, 𝒦                  t g ≠ 0 ∧
      IsDomain (Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) ∧
      ∃ (ι : Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (C g)) →ₐ[k] K)
        (j : B →ₐ[k] Localization.Away (Ideal.Quotient.mk (Ideal.span {P}) (C g))),
        Function.Injective ι ∧ ∀ b : B, ι (j b) = (b : K) := by
  classical
  let R0 := MvPolynomial (Fin (n + 1)) k
  let : Algebra R0 K := (𝒦                  t).toAlgebra
  have hR0 : ∀ r : R0, algebraMap R0 K r = 𝒦                  t r := fun _ => rfl
  have hker' : ∀ f : R0[X], aeval y f = 0 ↔ P ∣ f := hker
  have hyint : IsIntegral R0 y := ⟨P, hP, (hker' P).mpr dvd_rfl⟩
  let S : Subalgebra R0 K := 𝒽              R0 {y}
  have hSmem : ∀ z ∈ S, ∃ f : R0[X], z = aeval y f := fun z hz => by
    obtain ⟨f, rfl⟩ := (𝕧                                       R0 y).le hz
    exact ⟨f, rfl⟩
  have hle : 𝒽              k (𝒲         t ∪ {y}) ≤ S.restrictScalars k := by
    rw [𝓥                    ]
    rintro z (⟨i, rfl⟩ | rfl)
    · have : algebraMap R0 K (𝓮              i) = t i := by simp [hR0]
      rw [← this]
      exact S.algebraMap_mem _
    · exact 𝕣                                 R0 _
  have hden : ∀ z : K, ∃ g : R0, 𝒦                  t g ≠ 0 ∧ ∃ f : R0[X],
      𝒦                  t g * z = aeval y f := by
    intro z
    have hz : z ∈ IntermediateField.adjoin k (𝒲         t ∪ {y}) :=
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
  obtain ⟨SB, hSB⟩ := 𝓈                      (R := k) (A := B)
  choose gs hgs fs hfs using fun b : B => hden b
  let g : R0 := ∏ b ∈ SB, gs b
  have hg : 𝒦                  t g ≠ 0 := by
    simp only [g, map_prod]
    exact 𝓼.mpr                       fun b _ => hgs b
  have hKden : ∀ z ∈ 𝒽              k (B.val '' (SB : Set B)),
      ∃ m : ℕ, ∃ f : R0[X], 𝒦                  t g ^ m * z = aeval y f := by
    intro z hz
    induction hz using 𝓺                        with
    | mem z hz =>
      obtain ⟨b, hb, rfl⟩ := hz
      refine ⟨1, C (∏ b' ∈ SB.erase b, gs b') * fs b, ?_⟩
      rw [pow_one, map_mul, aeval_C, ← hfs, hR0, ← mul_assoc, ← map_mul,
        𝓽                     _ _ hb]
      rfl
    | algebraMap c =>
      refine ⟨0, C (algebraMap k R0 c), ?_⟩
      rw [pow_zero, one_mul, aeval_C, hR0, 𝓑                         , 𝔶                   ]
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
  have hBden : ∀ b : B, ∃ m : ℕ, ∃ f : R0[X], 𝒦                  t g ^ m * b = aeval y f :=
    fun b => hKden b (by rw [← AlgHom.map_adjoin, hSB]; exact ⟨b, trivial, rfl⟩)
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
  have hqγ : qbar γ = 𝒦                  t g := by simp [qbar, γ, q, hR0]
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
  refine ⟨g, hg, 𝓃                           qbar hqbar, ι, toT, hι, ?_⟩
  intro b
  exact congrArg (fun z : ι.range => (z : K))
    ((AlgEquiv.ofInjective ι hι).apply_symm_apply (Subalgebra.inclusion hB b))
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_common_principal_open_of_hypersurface_model {k K : Type u}
    [Field k] [Field K] [Algebra k K] {n : ℕ} {t : Fin (n + 1) → K}
    (ht : AlgebraicIndependent k t) {y : K}
    {P : Polynomial (MvPolynomial (Fin (n + 1)) k)} (hP : P.Monic)
    (hker : ∀ f, eval₂ (𝒦                  t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (𝒲         t ∪ {y}) = ⊤)
    (B : Subalgebra k K) [Algebra.FiniteType k B] [IsFractionRing B K] :
    let Q := Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}
    IsDomain Q ∧ ∃ (a : B) (b : Q), a ≠ 0 ∧ b ≠ 0 ∧
      Nonempty (Localization.Away a ≃ₐ[k] Localization.Away b) := by
  classical
  obtain ⟨g, hg, hQ, ι, j, hι, hcomm⟩ :=
    exists_hypersurface_localization_embedding ht hP hker hgen B
  let Q := Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}
  let γ : Q := Ideal.Quotient.mk (Ideal.span {P}) (C g)
  let T := Localization.Away γ
  letI : IsDomain Q := hQ
  letI : Algebra B T := j.toRingHom.toAlgebra
  letI : Algebra T K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k B T :=
    IsScalarTower.of_algebraMap_eq fun r => (j.commutes r).symm
  haveI : IsScalarTower B T K :=
    IsScalarTower.of_algebraMap_eq fun b => (hcomm b).symm
  haveI : Algebra.FiniteType k Q := inferInstance
  haveI : 𝓲                          Q T := IsLocalization.Away.finitePresentation γ
  haveI : Algebra.FiniteType Q T :=
    𝔟                                        (R := Q) (A := T)
  haveI : Algebra.FiniteType k T :=
    𝒹                        (R := k) (S := Q) (A := T) inferInstance inferInstance
  haveI : Algebra.FiniteType B T :=
    𝓍                                                k B T
  obtain ⟨a, ha, hU⟩ :=
    ProfiniteDomain.PointBounds.exists_away_isLocalization_of_fraction_embedding B T K hι
  let U := Localization.Away (algebraMap B T a)
  letI : IsLocalization.Away a U := hU
  haveI : IsDomain U := IsLocalization.Away.isDomain U ha
  haveI : Algebra.IsStandardOpenImmersion Q T := ⟨γ, inferInstance⟩
  haveI : Algebra.IsStandardOpenImmersion T U := inferInstance
  haveI : Algebra.IsStandardOpenImmersion Q U :=
    𝓳                                     Q T U
  obtain ⟨b, hb⟩ := @𝓴                                           Q U
    (inferInstance : CommSemiring Q) (inferInstance : CommSemiring U)
    (inferInstance : Algebra Q U) (inferInstance : Algebra.IsStandardOpenImmersion Q U)
  letI : IsLocalization.Away b U := hb
  have hb0 : b ≠ 0 := by
    intro h
    have hunit : IsUnit (algebraMap Q U b) :=
      IsLocalization.Away.algebraMap_isUnit b
    exact hunit.ne_zero (by simp [h])
  let eB : Localization.Away a ≃ₐ[B] U :=
    IsLocalization.algEquiv (Submonoid.powers a) _ _
  let eQ : Localization.Away b ≃ₐ[Q] U :=
    IsLocalization.algEquiv (Submonoid.powers b) _ _
  exact ⟨hQ, a, b, ha, hb0,
    ⟨(eB.restrictScalars k).trans (eQ.restrictScalars k).symm⟩⟩
end Field
end
end PortModule13
namespace ProfiniteDomain.Components
theorem height_under_integral_goingDown {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [𝕨                    A B] (P : Ideal B) [P.IsPrime] :
    P.height = (P.under A).height := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hf : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have hlift : ∀ a : PrimeSpectrum B, ∀ b : PrimeSpectrum A,
      b < f a → ∃ a' : PrimeSpectrum B, a' < a ∧ f a' = b := by
    intro a b hb
    obtain ⟨Q, hQa, hQ, hlo⟩ := Ideal.exists_ideal_lt_liesOver_of_lt
      (p := b.asIdeal) (q := a.asIdeal.under A) a.asIdeal hb
    let : Q.LiesOver b.asIdeal := hlo
    exact ⟨⟨Q, hQ⟩, hQa, PrimeSpectrum.ext_iff.mpr (Q.over_def b.asIdeal).symm⟩
  let a : PrimeSpectrum B := ⟨P, inferInstance⟩
  exact a.height_eq_orderHeight.trans ((Order.height_eq_of_strictMono f hf hlift a).trans
    (f a).height_eq_orderHeight.symm)
private theorem maxHeight_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (n : ℕ) (h : ∀ P : Ideal B, P.IsMaximal → P.height = n)
    (P : Ideal A) (hP : P.IsMaximal) : P.height = n := by
  let : P.IsMaximal := hP
  exact (e.height_map P).symm.trans (h _ (Ideal.map_isMaximal_of_equiv e))
private theorem maxHeight_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A] [IsJacobsonRing A]
    (n : ℕ) (h : ∀ P : Ideal A, P.IsMaximal → P.height = n)
    (P : Ideal (Polynomial A)) (hP : P.IsMaximal) : P.height = n+1 := by
  let : P.IsMaximal := hP
  let p := P.under A
  have hp : p.IsMaximal := 𝕏                                              P
  rw [𝕐                                   p P, h p hp]
theorem height_maximal_mvPolynomial (K : Type*) [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) (hP : P.IsMaximal) : P.height = n := by
  induction n with
  | zero =>
    apply maxHeight_of_equiv (𝔰                             K (Fin 0)) 0 _ P hP
    intro J hJ
    simp only [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_right hJ.ne_top, Ideal.height_bot, Nat.cast_zero]
  | succ n ih =>
    apply maxHeight_of_equiv (𝔲                         K n).toRingEquiv (n+1) _ P hP
    intro J hJ
    exact_mod_cast maxHeight_polynomial n ih J hJ
theorem exists_uniform_maxHeight_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A] :
    ∃ n : ℕ, ∀ P : Ideal A, P.IsMaximal → P.height = n := by
  obtain ⟨n, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let C := MvPolynomial (Fin n) K
  let : Algebra C A := g.toRingHom.toAlgebra
  let : FaithfulSMul C A := (faithfulSMul_iff_algebraMap_injective C A).mpr hg
  let : Algebra.IsIntegral C A := ⟨hint⟩
  refine ⟨n, fun P hP => ?_⟩
  let : P.IsMaximal := hP
  exact (height_under_integral_goingDown (A := C) P).trans
    (height_maximal_mvPolynomial K n (P.under C) (Ideal.IsMaximal.under C P))
theorem localDimension_eq_global_of_finiteType_field (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] [IsDomain A]
    (m : Ideal A) [m.IsMaximal] : ringKrullDim (Localization.AtPrime m) = ringKrullDim A := by
  obtain ⟨n, hn⟩ := exists_uniform_maxHeight_of_finiteType_field K A
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  refine le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top') ?_
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro P hP
  rw [hn P hP, hn m inferInstance]
end ProfiniteDomain.Components
namespace ProfiniteDomain.PointBounds
theorem ringKrullDim_away_eq_of_affine_domain
    (k A : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ≠ 0) :
    ringKrullDim (Localization.Away a) = ringKrullDim A := by
  let T := Localization.Away a
  letI : IsDomain T := IsLocalization.Away.isDomain T ha
  letI : Algebra.FiniteType k T :=
    𝒹                        (R := k) (S := A) (A := T) inferInstance inferInstance
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := T)
  letI : m.IsMaximal := hm
  letI : (m.under A).IsMaximal :=
    ((IsLocalization.isMaximal_iff_isMaximal_disjoint T a m).mp hm).1
  calc
    ringKrullDim T = ringKrullDim (Localization.AtPrime m) :=
      (Components.localDimension_eq_global_of_finiteType_field k T m).symm
    _ = (m.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height m _
    _ = ((m.under A).height : WithBot ℕ∞) :=
      congrArg (fun h : ℕ∞ => (h : WithBot ℕ∞)) (IsLocalization.height_under (Submonoid.powers a) m).symm
    _ = ringKrullDim (Localization.AtPrime (m.under A)) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height _ _).symm
    _ = ringKrullDim A := Components.localDimension_eq_global_of_finiteType_field k A (m.under A)
theorem ringKrullDim_eq_of_common_principal_open
    (k A B : Type*) [Field k] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ringKrullDim A = ringKrullDim B :=
  (ringKrullDim_away_eq_of_affine_domain k A a ha).symm.trans
    ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans
      (ringKrullDim_away_eq_of_affine_domain k B b hb))
theorem ringKrullDim_monic_model (k : Type*) [Field k] (n : ℕ)
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    [Nontrivial (AdjoinRoot P)] :
    ringKrullDim (AdjoinRoot P) = ((n : WithBot ℕ∞) + 1) := by
  let C := MvPolynomial (Fin (n + 1)) k
  let Q := AdjoinRoot P
  letI : Module.Finite C Q := hP.finite_adjoinRoot
  letI : Module.Free C Q := hP.free_adjoinRoot
  have h : ringKrullDim Q = ringKrullDim C :=
    ringKrullDim_eq_of_injective_integral C Q (FaithfulSMul.algebraMap_injective C Q)
  rw [h]
  change ringKrullDim (MvPolynomial (Fin (n + 1)) k) = _
  simp [𝓔                                            , ringKrullDim_eq_zero_of_field]
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped nonZeroDivisors
theorem normalized_count_difference_le {x y q C d : ℕ} (hq : 0 < q)
    (hxy : x ≤ y + C * q ^ d) (hyx : y ≤ x + C * q ^ d) :
    |(x : ℝ) / (q : ℝ) ^ (d + 1) - (y : ℝ) / (q : ℝ) ^ (d + 1)| ≤
      (C : ℝ) / (q : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : (x : ℝ) ≤ (y : ℝ) + (C : ℝ) * (q : ℝ) ^ d := by exact_mod_cast hxy
  have hy : (y : ℝ) ≤ (x : ℝ) + (C : ℝ) * (q : ℝ) ^ d := by exact_mod_cast hyx
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hq' _), div_le_div_iff₀ (pow_pos hq' _) hq']
  have hdiff : |(x : ℝ) - y| ≤ C * (q : ℝ) ^ d := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [pow_succ, mul_assoc] using mul_le_mul_of_nonneg_right hdiff hq'.le
theorem point_threshold_of_common_principal_open
    {k A B : Type} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ∈ A⁰) (hb : b ∈ B⁰) (d : ℕ)
    (da : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (db : ringKrullDim B = (d : WithBot ℕ∞) + 1)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b)
    (L : (F : Type) → [Field F] → [Algebra k F] → ℝ)
    (hB : ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ 𝒞        F →
      |(𝒞        (B →ₐ[k] F) : ℝ) / (𝒞        F : ℝ) ^ (d + 1) - L F| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ 𝒞        F →
      |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ) ^ (d + 1) - L F| ≤ ε := by
  obtain ⟨C, hC⟩ := common_principal_open_point_bound k A B a b ha hb d da db e
  obtain ⟨M, hM⟩ := hB (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / (ε / 2))
  refine ⟨max M N, ?_⟩
  intro F _ _ _ hq
  have qpos : 0 < 𝒞        F := 𝔯           
  have qpos' : (0 : ℝ) < 𝒞        F := by exact_mod_cast qpos
  have large : (C : ℝ) / (ε / 2) ≤ 𝒞        F :=
    hN.le.trans (by exact_mod_cast (le_max_right M N).trans hq)
  have small : (C : ℝ) / 𝒞        F ≤ ε / 2 := by
    exact (div_le_iff₀ qpos').mpr (by simpa [mul_comm] using (div_le_iff₀ (half_pos hε)).mp large)
  have cmp := (normalized_count_difference_le qpos (hC F).1 (hC F).2).trans small
  have model := hM F ((le_max_left M N).trans hq)
  exact (abs_sub_le _ _ _).trans ((add_le_add cmp model).trans (by linarith))
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open Polynomial
open scoped nonZeroDivisors
theorem affine_point_threshold_of_monic_model
    (k K : Type) [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {d : ℕ} (t : Fin (d + 1) → K) (ht : AlgebraicIndependent k t)
    (y : K) (P : Polynomial (MvPolynomial (Fin (d + 1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (𝒦                  t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (𝒲         t ∪ {y}) = ⊤)
    (hpoints : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra k F],
      M ≤ 𝒞        F →
        |(𝒞        ((Polynomial (MvPolynomial (Fin (d + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (𝒞        F : ℝ) ^ (d + 1) - 1| ≤ ε) :
    ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ 𝒞        F →
        |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  let Q := Polynomial (MvPolynomial (Fin (d + 1)) k) ⧸ Ideal.span {P}
  obtain ⟨hQ, a, b, ha, hb, ⟨e⟩⟩ :=
    Field.exists_common_principal_open_of_hypersurface_model ht hP hker hgen A
  letI : IsDomain Q := hQ
  letI : Nontrivial (AdjoinRoot P) := (inferInstance : Nontrivial Q)
  have hdimQ : ringKrullDim Q = (d : WithBot ℕ∞) + 1 := ringKrullDim_monic_model k d P hP
  have hdimA := (ringKrullDim_eq_of_common_principal_open k A Q a b ha hb e).trans hdimQ
  refine ⟨hdimA, fun ε hε => ?_⟩
  apply point_threshold_of_common_principal_open a b (mem_nonZeroDivisors_of_ne_zero ha)
    (mem_nonZeroDivisors_of_ne_zero hb) d hdimA hdimQ e (fun _ _ _ => 1) _ hε
  intro δ hδ
  obtain ⟨M, hM⟩ := hpoints δ hδ
  refine ⟨M, fun F _ _ _ hF => ?_⟩
  letI := 𝓎                F
  exact hM F hF
end ProfiniteDomain.PointBounds
end
end

section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
namespace ProfiniteDomain.PointBounds
open Polynomial
open scoped nonZeroDivisors
theorem exists_affine_point_threshold_of_transcendental
    (modelEstimate : ProfiniteDomain.Registration.ModelEstimate)
    (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [Algebra.IsGeometricallyIrreducible k K]
    (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
    {z : K} (hz : Transcendental k z) :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) + 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
        M ≤ 𝒞        F →
        |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ) ^ (d + 1) - 1| ≤ ε := by
  classical
  obtain ⟨d, t, y, P, ht, hP, hker, _hder, hgen, hpoints⟩ :=
    modelEstimate k K hz
  exact ⟨d, affine_point_threshold_of_monic_model k K A t ht y P hP hker hgen hpoints⟩
end ProfiniteDomain.PointBounds
end
end

section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
open scoped TensorProduct
namespace ProfiniteDomain.FiniteConstants
open scoped nonZeroDivisors
theorem algebraicClosure_eq_separableClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    algebraicClosure k K = separableClosure k K := by
  ext x
  simp only [mem_algebraicClosure_iff', mem_separableClosure_iff]
  exact ⟨fun hx => PerfectField.separable_of_irreducible (minpoly.irreducible hx),
    IsSeparable.isIntegral⟩
theorem moduleFinite_algebraicClosure
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Module.Finite k (algebraicClosure k K) := by
  rw [algebraicClosure_eq_separableClosure]
  exact part2 k K (IntermediateField.fg_top k K)
theorem finite_algebraicClosure
    (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] : Finite (algebraicClosure k K) := by
  classical
  letI := moduleFinite_algebraicClosure k K
  let b := Module.finBasis k (algebraicClosure k K)
  exact 𝒱                   b.equivFun b.equivFun.injective
theorem separableClosure_over_constants_eq_bot
    (k K : Type*) [Field k] [Field K] [Algebra k K] :
    separableClosure (algebraicClosure k K) K = ⊥ := by
  apply bot_unique
  intro x hx
  rw [← algebraicClosure.algebraicClosure_eq_bot k K]
  exact (mem_separableClosure_iff.mp hx).isIntegral
theorem fractionRing_constants_finite
    (k A K : Type*) [Field k] [Finite k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    Module.Finite k (algebraicClosure k K) ∧ Finite (algebraicClosure k K) := by
  letI : Algebra.EssFiniteType A K :=
    𝓂                                       K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := 𝓌                          k A K
  exact ⟨moduleFinite_algebraicClosure k K, finite_algebraicClosure k K⟩
end ProfiniteDomain.FiniteConstants
namespace ProfiniteDomain.FiniteConstants
open scoped nonZeroDivisors TensorProduct
theorem isDomain_tensor_algebraicClosure_over_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K] :
    IsDomain (K ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  letI : PerfectField E := Algebra.IsAlgebraic.perfectField k
  letI : IsSepClosure E (AlgebraicClosure E) :=
    ⟨IsSepClosed.of_isAlgClosed (AlgebraicClosure E), inferInstance⟩
  have hsc : separableClosure E K = ⊥ := separableClosure_over_constants_eq_bot k K
  letI : IsDomain (K ⊗[E] SeparableClosure E) :=
    geomIrred_tensor_sep_isDomain E K hsc
  let e : AlgebraicClosure E ≃ₐ[E] SeparableClosure E :=
    IsSepClosure.equiv E (AlgebraicClosure E) (SeparableClosure E)
  let t : (K ⊗[E] AlgebraicClosure E) ≃ₐ[E] (K ⊗[E] SeparableClosure E) :=
    𝓀                           (AlgEquiv.refl) e
  exact t.toMulEquiv.isDomain (K ⊗[E] SeparableClosure E)
theorem isDomain_tensor_algebraicClosure_of_injective_constants
    (k K : Type*) [Field k] [PerfectField k] [Field K] [Algebra k K]
    (A : Type*) [CommRing A] [Algebra (algebraicClosure k K) A]
    (ι : A →ₐ[algebraicClosure k K] K) (hι : Function.Injective ι) :
    IsDomain (A ⊗[algebraicClosure k K]
      AlgebraicClosure (algebraicClosure k K)) := by
  let E := algebraicClosure k K
  let Ω := AlgebraicClosure E
  letI : IsDomain (K ⊗[E] Ω) :=
    isDomain_tensor_algebraicClosure_over_constants k K
  let eK : (Ω ⊗[E] K) ≃ₐ[E] (K ⊗[E] Ω) := 𝒢                          E Ω K
  letI : IsDomain (Ω ⊗[E] K) := eK.toMulEquiv.isDomain (K ⊗[E] Ω)
  let φ : (Ω ⊗[E] A) →ₐ[Ω] (Ω ⊗[E] K) :=
    𝒜                         (AlgHom.id Ω Ω) ι
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (R := E) (M := Ω) ι.toLinearMap hι
  letI : IsDomain (Ω ⊗[E] A) := 𝓃                           φ.toRingHom hφ
  exact (𝒢                          E A Ω).toMulEquiv.isDomain (Ω ⊗[E] A)
end ProfiniteDomain.FiniteConstants
namespace ProfiniteDomain.Spreading
open scoped nonZeroDivisors
section CanonicalMap
variable (A K : Type*) [CommRing A] [IsDomain A] [Field K]
variable [Algebra A K] [IsFractionRing A K]
noncomputable def awayToFraction (f : A) (hf : f ≠ 0) :
    Localization.Away f →ₐ[A] K :=
  Localization.mapToFractionRing K (Submonoid.powers f) (Localization.Away f)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
@[simp]
theorem awayToFraction_algebraMap (f : A) (hf : f ≠ 0) (a : A) :
    awayToFraction A K f hf (algebraMap A (Localization.Away f) a) =
      algebraMap A K a :=
  (awayToFraction A K f hf).commutes a
theorem awayToFraction_injective (f : A) (hf : f ≠ 0) :
    Function.Injective (awayToFraction A K f hf) := by
  let L := Localization.Away f
  have hL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers f) (awayToFraction A K f hf).toRingHom).mpr
  intro x y
  change algebraMap A L x = algebraMap A L y ↔
    awayToFraction A K f hf (algebraMap A L x) =
      awayToFraction A K f hf (algebraMap A L y)
  rw [awayToFraction_algebraMap, awayToFraction_algebraMap]
  exact hL.eq_iff.trans (IsFractionRing.injective A K).eq_iff.symm
end CanonicalMap
section FiniteTypeLift
variable (k A C K : Type*) [CommRing k] [CommRing A] [IsDomain A]
variable [CommRing C] [Field K] [Algebra k A] [Algebra k C] [Algebra k K]
variable [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
variable [Algebra.FiniteType k C]
theorem exists_away_lift_of_finiteType (φ : C →ₐ[k] K) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  classical
  obtain ⟨s, hs⟩ := 𝓈                      (R := k) (A := C)
  let T : Subalgebra A K := 𝒽              A (φ '' (s : Set C))
  let : Algebra.FiniteType A T :=
    𝔢                                   (s.finite_toSet.image φ)
  have htop : (⊤ : Subalgebra k C) ≤ (T.restrictScalars k).comap φ := by
    rw [← hs]
    apply 𝔁                
    intro c hc
    change φ c ∈ T
    exact 𝕢                     ⟨c, hc, rfl⟩
  let i : C →ₐ[k] T := φ.codRestrict (T.restrictScalars k)
    (fun c => htop (show c ∈ (⊤ : Subalgebra k C) from trivial))
  have hTK : Function.Injective (algebraMap T K) := Subtype.val_injective
  obtain ⟨f, hf, ⟨e⟩⟩ :=
    PointBounds.exists_away_equiv_of_fraction_embedding A T K hTK
  let U := Localization.Away (algebraMap A T f)
  have hu : IsUnit (T.val (algebraMap A T f)) := by
    change IsUnit (algebraMap A K f)
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply hf
    apply IsFractionRing.injective A K
    simpa only [map_zero] using h
  let uK : U →ₐ[A] K :=
    IsLocalization.Away.liftAlgHom (A := A) (R := T) (S := U) (P := K)
      (f := T.val) (algebraMap A T f) hu
  have huK (t : T) : uK (algebraMap T U t) = (t : K) :=
    IsLocalization.Away.lift_eq (S := U) (g := T.val.toRingHom)
      (algebraMap A T f) hu t
  have he : uK.comp e.toAlgHom = awayToFraction A K f hf :=
    (IsLocalization.algHom_subsingleton (Submonoid.powers f)).elim _ _
  let g : C →ₐ[k] Localization.Away f :=
    (e.symm.toAlgHom.restrictScalars k).comp ((IsScalarTower.toAlgHom k T U).comp i)
  refine ⟨f, hf, g, ?_⟩
  apply AlgHom.ext
  intro c
  change awayToFraction A K f hf (e.symm (algebraMap T U (i c))) = φ c
  rw [← he]
  change uK (e (e.symm (algebraMap T U (i c)))) = φ c
  rw [e.apply_symm_apply]
  exact huK (i c)
theorem exists_away_lift_of_finiteType_injective (φ : C →ₐ[k] K)
    (hφ : Function.Injective φ) :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : C →ₐ[k] Localization.Away f,
      Function.Injective g ∧ ((awayToFraction A K f hf).restrictScalars k).comp g = φ := by
  obtain ⟨f, hf, g, hg⟩ := exists_away_lift_of_finiteType k A C K φ
  refine ⟨f, hf, g, ?_, hg⟩
  intro c d h
  apply hφ
  rw [← DFunLike.congr_fun hg c, ← DFunLike.congr_fun hg d]
  exact congrArg (awayToFraction A K f hf) h
end FiniteTypeLift
end ProfiniteDomain.Spreading
namespace ProfiniteDomain.FiniteConstants
open scoped nonZeroDivisors TensorProduct
theorem exists_away_over_constants
    (k A K : Type*) [Field k] [PerfectField k] [CommRing A] [IsDomain A] [Field K]
    [Algebra k A] [Algebra A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] [IsFractionRing A K] :
    ∃ (f : A) (hf : f ≠ 0), ∃ g : algebraicClosure k K →ₐ[k] Localization.Away f,
      Function.Injective g ∧
      ((Spreading.awayToFraction A K f hf).restrictScalars k).comp g =
        (algebraicClosure k K).val ∧
      (letI : Algebra (algebraicClosure k K) (Localization.Away f) :=
        g.toRingHom.toAlgebra
       IsScalarTower k (algebraicClosure k K) (Localization.Away f) ∧
       Algebra.FiniteType (algebraicClosure k K) (Localization.Away f) ∧
       IsDomain ((Localization.Away f) ⊗[algebraicClosure k K]
         AlgebraicClosure (algebraicClosure k K))) := by
  let E := algebraicClosure k K
  letI : Algebra.EssFiniteType A K :=
    𝓂                                       K (nonZeroDivisors A)
  letI : Algebra.EssFiniteType k K := 𝓌                          k A K
  letI : Module.Finite k E := moduleFinite_algebraicClosure k K
  obtain ⟨f, hf, g, hginj, hg⟩ :=
    Spreading.exists_away_lift_of_finiteType_injective k A E K
      E.val E.val.injective
  refine ⟨f, hf, g, hginj, hg, ?_⟩
  let L := Localization.Away f
  letI : Algebra E L := g.toRingHom.toAlgebra
  letI : IsScalarTower k E L := IsScalarTower.of_algHom g
  letI : 𝓲                          A L := IsLocalization.Away.finitePresentation f
  letI : Algebra.FiniteType k L :=
    𝒹                        (inferInstance : Algebra.FiniteType k A)
      (inferInstance : Algebra.FiniteType A L)
  have hft : Algebra.FiniteType E L :=
    𝓍                                                k E L
  let ι : L →ₐ[E] K :=
    { (Spreading.awayToFraction A K f hf).toRingHom with
      commutes' := fun x => DFunLike.congr_fun hg x }
  have hι : Function.Injective ι := Spreading.awayToFraction_injective A K f hf
  exact ⟨inferInstance, hft,
    isDomain_tensor_algebraicClosure_of_injective_constants k K L ι hι⟩
end ProfiniteDomain.FiniteConstants
namespace ProfiniteDomain.ClosedPointDegree
theorem finite_algHom (k A K : Type*) [CommRing k] [CommRing A] [CommRing K]
    [Algebra k A] [Algebra k K] [Algebra.FiniteType k A] [Finite K] :
    Finite (A →ₐ[k] K) := by
  classical
  obtain ⟨n, g, hg⟩ := 𝔡.mp                                             
    (inferInstance : Algebra.FiniteType k A)
  let restriction : (A →ₐ[k] K) → (Fin n → K) :=
    fun f i => f (g (𝓮              i))
  apply 𝒱                   restriction
  intro f h he
  have hc : f.comp g = h.comp g := 𝓱                       fun i =>
    congrFun he i
  apply AlgHom.ext
  intro a
  obtain ⟨p, rfl⟩ := hg a
  exact DFunLike.congr_fun hc p
end ProfiniteDomain.ClosedPointDegree
namespace ProfiniteDomain.ConstantFieldPoints
section Restriction
variable {k E A F : Type*} [CommRing k] [CommRing E] [CommRing A] [CommRing F]
    [Algebra k E] [Algebra k A] [Algebra k F]
abbrev constantPointFiber (ι : E →ₐ[k] A) (η : E →ₐ[k] F) :=
  {f : A →ₐ[k] F // f.comp ι = η}
def pointRestrictionEquiv (ι : E →ₐ[k] A) :
    (A →ₐ[k] F) ≃ Σ η : E →ₐ[k] F, constantPointFiber ι η :=
  (Equiv.sigmaFiberEquiv fun f : A →ₐ[k] F => f.comp ι).symm
theorem natCard_points_eq_sum_fibers (ι : E →ₐ[k] A)
    [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)] :
    𝒞        (A →ₐ[k] F) =
      ∑ η : E →ₐ[k] F, 𝒞        (constantPointFiber ι η) := by
  classical
  rw [𝒿              (pointRestrictionEquiv ι), 𝔪             ]
def constantPointFiberEquiv
    [Algebra E A] [Algebra E F] [IsScalarTower k E A] [IsScalarTower k E F] :
    constantPointFiber (IsScalarTower.toAlgHom k E A) (IsScalarTower.toAlgHom k E F) ≃
      (A →ₐ[E] F) where
  toFun f :=
    { f.1.toRingHom with
      commutes' := fun x => DFunLike.congr_fun f.2 x }
  invFun g := ⟨g.restrictScalars k, by ext x; exact g.commutes x⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv g := by
    ext x
    rfl
theorem relative_error_le_embedding_count
    (ι : E →ₐ[k] A) [Fintype (E →ₐ[k] F)] [Finite (A →ₐ[k] F)]
    (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(𝒞        (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(𝒞        (A →ₐ[k] F) : ℝ) / Q - 𝒞        (E →ₐ[k] F)| ≤
      𝒞        (E →ₐ[k] F) * ε := by
  classical
  have hcard : (𝒞        (A →ₐ[k] F) : ℝ) =
      ∑ η : E →ₐ[k] F, (𝒞        (constantPointFiber ι η) : ℝ) := by
    exact_mod_cast natCard_points_eq_sum_fibers (F := F) ι
  calc
    _ = |∑ η : E →ₐ[k] F, ((𝒞        (constantPointFiber ι η) : ℝ) / Q - 1)| := by
      rw [hcard]
      simp only [𝕩                     , ← 𝕫             , 𝔒               ,
        𝔗               , nsmul_eq_mul, mul_one, 𝓹                       ]
    _ ≤ ∑ η : E →ₐ[k] F, |(𝒞        (constantPointFiber ι η) : ℝ) / Q - 1| :=
      𝕸                         _ _
    _ ≤ ∑ _η : E →ₐ[k] F, ε := 𝔅                 fun η _ => hfiber η
    _ = _ := by simp only [𝔒               , 𝔗               , nsmul_eq_mul,
      𝓹                       ]
end Restriction
theorem natCard_constantEmbeddings
    (k E F : Type*) [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] [Finite F] :
    𝒞        (E →ₐ[k] F) =
      if Module.finrank k E ∣ Module.finrank k F then Module.finrank k E else 0 := by
  classical
  split_ifs with h
  · exact FiniteField.natCard_algHom_of_finrank_dvd h
  · let : IsEmpty (E →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact 𝔐                  
theorem relative_error_periodic_of_fiber_bounds
    {k E A F : Type*} [Field k] [Field E] [CommRing A] [Field F]
    [Algebra k E] [Algebra k A] [Algebra k F]
    [Finite E] [Finite F] [Algebra.FiniteType k A]
    (ι : E →ₐ[k] A) (Q ε : ℝ)
    (hfiber : ∀ η : E →ₐ[k] F,
      |(𝒞        (constantPointFiber ι η) : ℝ) / Q - 1| ≤ ε) :
    |(𝒞        (A →ₐ[k] F) : ℝ) / Q -
        (if Module.finrank k E ∣ Module.finrank k F
         then (Module.finrank k E : ℝ) else 0)| ≤
      (if Module.finrank k E ∣ Module.finrank k F
       then (Module.finrank k E : ℝ) else 0) * ε := by
  classical
  let : Finite (A →ₐ[k] F) := ProfiniteDomain.ClosedPointDegree.finite_algHom k A F
  have h := relative_error_le_embedding_count ι Q ε hfiber
  rw [natCard_constantEmbeddings k E F] at h
  split_ifs at h ⊢ <;> simpa using h
end ProfiniteDomain.ConstantFieldPoints
namespace ProfiniteDomain.ConstantFieldPoints
theorem periodic_threshold_of_constant_field
    (k E A : Type) [Field k] [Field E] [CommRing A] [Finite k] [Finite E]
    [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
    [Algebra.FiniteType k A] (d : ℕ)
    (hgeom : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
      M ≤ 𝒞        F → |(𝒞        (A →ₐ[E] F) : ℝ) / (𝒞        F : ℝ)^d - 1| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ 𝒞        F →
      |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ)^d -
        (if Module.finrank k E ∣ Module.finrank k F then (Module.finrank k E : ℝ) else 0)| ≤ ε := by
  classical
  let r : ℝ := Module.finrank k E
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (Module.finrank_pos (R := k) (M := E))
  let δ := ε / r
  have hδ : 0 < δ := div_pos hε hr
  obtain ⟨M, hM⟩ := hgeom δ hδ
  refine ⟨M, ?_⟩
  intro F _ _ _ hF
  let ι := IsScalarTower.toAlgHom k E A
  have fibers (η : E →ₐ[k] F) :
      |(𝒞        (constantPointFiber ι η) : ℝ) / (𝒞        F : ℝ)^d - 1| ≤ δ := by
    letI : Algebra E F := η.toRingHom.toAlgebra
    letI : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun x => (η.commutes x).symm
    have heq : IsScalarTower.toAlgHom k E F = η := AlgHom.ext fun _ => rfl
    have hc := 𝒿              (constantPointFiberEquiv (k := k) (E := E) (A := A) (F := F))
    rw [heq] at hc
    simpa only [ι, hc] using hM F hF
  apply (relative_error_periodic_of_fiber_bounds ι ((𝒞        F : ℝ)^d) δ fibers).trans
  split_ifs
  · change r * (ε / r) ≤ ε
    exact le_of_eq (by field_simp)
  · simpa using hε.le
end ProfiniteDomain.ConstantFieldPoints
open scoped TensorProduct
namespace ProfiniteDomain.PointBounds
theorem natCard_points_of_domain_dim_zero
    (k A F : Type*) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hdim : Ring.KrullDimLE 0 A) [Field F] [Finite F]
    [Algebra k F] : 𝒞        (A →ₐ[k] F) =
      if Module.finrank k A ∣ Module.finrank k F then Module.finrank k A else 0 := by
  classical
  letI : Ring.KrullDimLE 0 A := hdim
  letI : Field A := (Ring.KrullDimLE.isField_of_isDomain (R := A)).toField
  by_cases h : Module.finrank k A ∣ Module.finrank k F
  · rw [if_pos h]
    exact FiniteField.natCard_algHom_of_finrank_dvd h
  · rw [if_neg h]
    letI : IsEmpty (A →ₐ[k] F) :=
      ⟨fun f => h (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩)⟩
    exact 𝔐                  
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped TensorProduct nonZeroDivisors
theorem integral_periodic_threshold_of_geometric
    (k A : Type) [Field k] [Finite k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) (hd : ringKrullDim A = d)
    (geom : ∀ (E B : Type) [Field E] [Finite E] [CommRing B] [Algebra E B]
      [Algebra.FiniteType E B] [IsDomain (B ⊗[E] AlgebraicClosure E)] (n : ℕ),
      ringKrullDim B = (n : WithBot ℕ∞) + 1 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
        M ≤ 𝒞        F → |(𝒞        (B →ₐ[E] F) : ℝ) / (𝒞        F : ℝ)^(n+1) - 1| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ 𝒞        F →
        |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ)^d -
          (if r ∣ Module.finrank k F then (r : ℝ) else 0)| ≤ ε := by
  classical
  cases d with
  | zero =>
    have hle : Ring.KrullDimLE 0 A := 𝔃.mpr                   hd.le
    letI : Module.Finite k A := (Module.finite_iff_krullDimLE_zero k A).mpr hle
    refine ⟨Module.finrank k A, Module.finrank_pos, fun ε hε => ⟨0, ?_⟩⟩
    intro F _ _ _ _
    rw [natCard_points_of_domain_dim_zero k A F hle]
    split_ifs <;> simpa using hε.le
  | succ n =>
    let K := FractionRing A
    let E := algebraicClosure k K
    letI : Finite E := (FiniteConstants.fractionRing_constants_finite k A K).2
    obtain ⟨f, hf, g, _, _, hL⟩ := FiniteConstants.exists_away_over_constants k A K
    let L := Localization.Away f
    letI : Algebra E L := g.toRingHom.toAlgebra
    obtain ⟨htower, hft, hdom⟩ := hL
    letI : IsScalarTower k E L := htower
    letI : Algebra.FiniteType E L := hft
    letI : IsDomain (L ⊗[E] AlgebraicClosure E) := hdom
    letI : Algebra.FiniteType k L :=
      𝒹                        (R := k) (S := A) (A := L) inferInstance inferInstance
    have da : ringKrullDim A = (n : WithBot ℕ∞) + 1 := by simpa using hd
    have dl : ringKrullDim L = (n : WithBot ℕ∞) + 1 :=
      (ringKrullDim_away_eq_of_affine_domain k A f hf).trans da
    let common := (IsLocalization.atOne L (Localization.Away (1 : L))).restrictScalars k
    let r := Module.finrank k E
    refine ⟨r, Module.finrank_pos, fun ε hε => ?_⟩
    apply point_threshold_of_common_principal_open f (1 : L)
      (mem_nonZeroDivisors_of_ne_zero hf) (one_mem _) n da dl common
      (fun F _ _ => if r ∣ Module.finrank k F then (r : ℝ) else 0) _ hε
    intro δ hδ
    exact ConstantFieldPoints.periodic_threshold_of_constant_field k E L (n+1)
      (geom E L n dl) hδ
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PointBounds
open scoped TensorProduct nonZeroDivisors
theorem fraction_tensor_domain (k B Ω : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Field Ω] [Algebra k Ω] [IsDomain (B ⊗[k] Ω)] :
    IsDomain ((FractionRing B) ⊗[k] Ω) := by
  let T := B ⊗[k] Ω
  let K := FractionRing B
  have hinj : Function.Injective (algebraMap B T) :=
    𝒾                                           (S := k) (algebraMap k Ω).injective
  have hsub : 𝒵                           T (nonZeroDivisors B) ≤ nonZeroDivisors T := by
    rintro x ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (fun h => nonZeroDivisors.ne_zero hb (hinj (h.trans (map_zero _).symm)))
  letI : IsLocalization (𝒵                           T (nonZeroDivisors B)) (T ⊗[B] K) :=
    IsLocalization.tensor K (nonZeroDivisors B)
  letI : IsDomain (T ⊗[B] K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hsub
  let e : T ⊗[B] K ≃ₐ[B] K ⊗[k] Ω := (𝒢                          B T K).trans
    ((𝒩                                      k B K K Ω).restrictScalars B)
  exact e.toMulEquiv.isDomain_iff.mp inferInstance
theorem exists_transcendental_fraction_of_positive_dim
    (k B : Type) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (d : ℕ) (hd : ringKrullDim B = (d : WithBot ℕ∞) + 1) :
    ∃ z : FractionRing B, Transcendental k z := by
  classical
  let K := FractionRing B
  by_contra h
  have ha (z : K) : IsAlgebraic k z := by
    by_contra hn
    exact h ⟨z, hn⟩
  let f := IsScalarTower.toAlgHom k B K
  letI : Algebra.IsIntegral k B := ⟨fun b =>
    (isIntegral_algHom_iff f (IsFractionRing.injective B K)).mp (ha (f b)).isIntegral⟩
  letI : Module.Finite k B := 𝔞                        
  have hle := 𝔃.mp                   ((Module.finite_iff_krullDimLE_zero k B).mp inferInstance)
  rw [hd] at hle
  have impossible : d+1 ≤ 0 := by exact_mod_cast hle
  omega
theorem geometric_point_threshold_of_generic_models
    (k B : Type) [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ) (hd : ringKrullDim B = (n : WithBot ℕ∞)+1)
    (model : ∀ (K : Type) [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
      [IsDomain (K ⊗[k] AlgebraicClosure k)]
      (A : Subalgebra k K) [Algebra.FiniteType k A] [IsFractionRing A K]
      (z : K), Transcendental k z → ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞)+1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ 𝒞        F → |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ)^(d+1) - 1| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ 𝒞        F → |(𝒞        (B →ₐ[k] F) : ℝ) / (𝒞        F : ℝ)^(n+1) - 1| ≤ ε := by
  classical
  let φ : B →ₐ[k] B ⊗[k] AlgebraicClosure k := 𝔎                                
  letI : IsDomain B := 𝓃                           φ.toRingHom
    (𝒾                                           (S := k) (algebraMap k (AlgebraicClosure k)).injective)
  let K := FractionRing B
  let f := IsScalarTower.toAlgHom k B K
  let A := f.range
  let e : B ≃ₐ[k] A := AlgEquiv.ofInjective f (IsFractionRing.injective B K)
  letI : Algebra.FiniteType k A := 𝓛                                e.toAlgHom e.surjective
  letI : IsFractionRing A K := IsFractionRing.of_field A K fun z => by
    obtain ⟨x,y,_,h⟩ := IsFractionRing.div_surjective B z
    exact ⟨e x, e y, h.symm⟩
  letI : Algebra.EssFiniteType B K := 𝓂                                       K (nonZeroDivisors B)
  letI : Algebra.EssFiniteType k K := 𝓌                          k B K
  letI : IsDomain (K ⊗[k] AlgebraicClosure k) := fraction_tensor_domain k B (AlgebraicClosure k)
  obtain ⟨z, hz⟩ := exists_transcendental_fraction_of_positive_dim k B n hd
  obtain ⟨d, hdim, hpoints⟩ := model K A z hz
  have hdim' := hd.symm.trans ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans hdim)
  have hnat : n + 1 = d + 1 := by exact_mod_cast hdim'
  intro ε hε
  obtain ⟨M,hM⟩ := hpoints ε hε
  refine ⟨M, fun F _ _ _ hF => ?_⟩
  rw [𝒿              (AlgEquiv.arrowCongr e (AlgEquiv.refl (R := k) (A₁ := F))), hnat]
  exact hM F hF
end ProfiniteDomain.PointBounds
end
end

section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
namespace ProfiniteDomain.Components
variable {A : Type*} [CommRing A]
private theorem exists_separator (P : Ideal A) (hp : P.IsPrime)
    (T : Finset (Ideal A)) (hT : ∀ Q ∈ T, ¬ Q ≤ P) :
    ∃ a : A, a ∉ P ∧ ∀ Q ∈ T, a ∈ Q := by
  classical
  induction T using 𝕶                   with
  | empty =>
    exact ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  | @insert Q T hQT ih =>
    have hQP := hT Q (𝕰                      Q T)
    have hex : ∃ x : A, x ∈ Q ∧ x ∉ P := by
      by_contra! h
      exact hQP (fun x hx => h x hx)
    obtain ⟨x, hxQ, hxP⟩ := hex
    obtain ⟨y, hyP, hy⟩ := ih (fun J hJ => hT J (𝕱                        hJ))
    refine ⟨x * y, fun h => (hp.mem_or_mem h).elim hxP hyP, ?_⟩
    intro J hJ
    rcases 𝕲.mp                 hJ with rfl | hJ
    · exact J.mul_mem_right y hxQ
    · exact J.mul_mem_left x (hy J hJ)
theorem exists_closedPoint_on_only_component [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ m : MaximalSpectrum A, P.1 ≤ m.1 ∧ f ∉ m.1 ∧
      ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P := by
  classical
  have hp : P.1.IsPrime := P.property.1.1
  let others := (minimalPrimes.finite_of_isNoetherianRing A).toFinset.erase P.1
  have hothers : ∀ Q ∈ others, ¬ Q ≤ P.1 := by
    intro Q hQ hle
    obtain ⟨hne, hmem⟩ := 𝔖.mp                hQ
    have hmin : Q ∈ minimalPrimes A := by simpa using hmem
    exact hne (le_antisymm hle (P.property.2 ⟨hmin.1.1, bot_le⟩ hle))
  obtain ⟨a, haP, ha⟩ := exists_separator P.1 hp others hothers
  have haf : a * f ∉ P.1 := fun h => (hp.mem_or_mem h).elim haP hf
  obtain ⟨M, hPM, hM, hafM⟩ : ∃ M : Ideal A, P.1 ≤ M ∧ M.IsMaximal ∧ a * f ∉ M := by
    by_contra! h
    apply haf
    rw [← isJacobsonRing_iff_prime_eq.mp (inferInstance : IsJacobsonRing A) P.1 hp]
    exact Ideal.mem_sInf.mpr fun J hJ => h J hJ.1 hJ.2
  refine ⟨⟨M, hM⟩, hPM, fun h => hafM (M.mul_mem_left a h), ?_⟩
  intro Q hQM
  apply Subtype.ext
  by_contra hne
  have hmem : Q.1 ∈ others := by
    apply 𝔖.mpr               
    exact ⟨hne, by simp⟩
  exact hafM (M.mul_mem_right f (hQM (ha Q.1 hmem)))
theorem le_every_prime_below_private_closedPoint
    (P : minimalPrimes A) (m : MaximalSpectrum A)
    (hprivate : ∀ Q : minimalPrimes A, Q.1 ≤ m.1 → Q = P)
    (J : Ideal A) (hJ : J.IsPrime) (hJm : J ≤ m.1) : P.1 ≤ J := by
  let : J.IsPrime := hJ
  obtain ⟨Q, hQ, hQJ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := J) bot_le
  have heq := hprivate ⟨Q, hQ⟩ (hQJ.trans hJm)
  exact (congrArg Subtype.val heq) ▸ hQJ
end ProfiniteDomain.Components
namespace ProfiniteDomain.Components
variable {A : Type*} [CommRing A]
def quotientPoint (I : Ideal A) (q : PrimeSpectrum A) (hIq : I ≤ q.asIdeal) :
    PrimeSpectrum (A ⧸ I) :=
  ⟨q.asIdeal.map (Ideal.Quotient.mk I), Ideal.isPrime_map_quotientMk_of_isPrime hIq⟩
set_option maxHeartbeats 1200000 in
def quotientPrimeInterval (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    Set.Iic m ≃o Set.Iic (quotientPoint I m (h m le_rfl)) where
  toFun q := ⟨quotientPoint I q.1 (h q.1 q.2), Ideal.map_mono q.2⟩
  invFun q := by
    let mk := Ideal.Quotient.mk I
    refine ⟨⟨q.1.asIdeal.comap mk, Ideal.comap_isPrime mk q.1.asIdeal⟩, ?_⟩
    have hle : q.1.asIdeal.comap mk ≤ (m.asIdeal.map mk).comap mk :=
      Ideal.comap_mono q.2
    exact hle.trans_eq (Ideal.comap_map_mk (h m le_rfl))
  left_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.comap_map_mk (h q.1 q.2)
  right_inv q := by
    apply Subtype.ext
    apply PrimeSpectrum.ext_iff.mpr
    change (q.1.asIdeal.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = q.1.asIdeal
    exact Ideal.map_comap_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q.1.asIdeal
  map_rel_iff' := by
    intro q r
    change q.1.asIdeal.map (Ideal.Quotient.mk I) ≤ r.1.asIdeal.map (Ideal.Quotient.mk I) ↔
      q.1.asIdeal ≤ r.1.asIdeal
    rw [Ideal.map_le_iff_le_comap, Ideal.comap_map_mk (h r.1 r.2)]
theorem localDimension_eq_quotient (I : Ideal A) (m : PrimeSpectrum A)
    (h : ∀ q : PrimeSpectrum A, q ≤ m → I ≤ q.asIdeal) :
    ringKrullDim (Localization.AtPrime m.asIdeal) =
      ringKrullDim (Localization.AtPrime (quotientPoint I m (h m le_rfl)).asIdeal) := by
  let q := quotientPoint I m (h m le_rfl)
  let ambient := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime m.asIdeal) m.asIdeal
  let component := IsLocalization.AtPrime.primeSpectrumOrderIso
    (Localization.AtPrime q.asIdeal) q.asIdeal
  exact Order.krullDim_eq_of_orderIso ((ambient.trans (quotientPrimeInterval I m h)).trans component.symm)
theorem exists_closedPoint_with_component_dimension [IsNoetherianRing A] [IsJacobsonRing A]
    (P : minimalPrimes A) (f : A) (hf : f ∉ P.1) :
    ∃ (m : MaximalSpectrum A) (hPm : P.1 ≤ m.asIdeal), f ∉ m.asIdeal ∧
      ringKrullDim (Localization.AtPrime m.toPrimeSpectrum.asIdeal) =
        ringKrullDim (Localization.AtPrime (quotientPoint P.1 m.toPrimeSpectrum hPm).asIdeal) := by
  obtain ⟨m, hPm, hfm, hprivate⟩ := exists_closedPoint_on_only_component P f hf
  refine ⟨m, hPm, hfm, localDimension_eq_quotient P.1 m.toPrimeSpectrum ?_⟩
  intro q hqm
  exact le_every_prime_below_private_closedPoint P m hprivate q.asIdeal q.isPrime hqm
end ProfiniteDomain.Components
namespace ProfiniteDomain.Components
open IsLocalRing
def ParameterCover (A : Type*) [CommRing A] [IsLocalRing A] (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ Ideal.span (s : Set A) ≤ maximalIdeal A ∧
    ∃ k : ℕ, maximalIdeal A ^ k ≤ Ideal.span (s : Set A)
theorem parameterCover_iff_height_le (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) : ParameterCover A n ↔ (maximalIdeal A).height ≤ n := by
  constructor
  · rintro ⟨s, hcard, hproper, k, hpower⟩
    have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
      refine ⟨⟨inferInstance, hproper⟩, ?_⟩
      intro J hJ _
      let : J.IsPrime := hJ.1
      exact Ideal.IsPrime.le_of_pow_le (hpower.trans hJ.2)
    exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans (by exact_mod_cast hcard)
  · intro h
    obtain ⟨s, hmin, hcard⟩ :=
      (maximalIdeal A).exists_finset_card_eq_height_of_isNoetherianRing
    have hrad : maximalIdeal A ≤ (Ideal.span (s : Set A)).radical := by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun J hJ => ?_
      exact hmin.2 ⟨hJ.2, hJ.1⟩ (le_maximalIdeal hJ.2.ne_top)
    obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad
      (IsNoetherian.noetherian (maximalIdeal A))
    refine ⟨s, ?_, hmin.le, k, hk⟩
    exact_mod_cast hcard.trans_le h
theorem ParameterCover.map {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B) {n : ℕ}
    (h : ParameterCover A n) : ParameterCover B n := by
  classical
  obtain ⟨s, hs, hsm, k, hk⟩ := h
  refine ⟨s.image f, 𝔀.trans                    hs, ?_, k, ?_⟩
  · simpa only [← hm, 𝓐               , ← Ideal.map_span] using Ideal.map_mono (f := f) hsm
  · simpa only [← hm, 𝓐               , ← Ideal.map_span, ← Ideal.map_pow] using
      Ideal.map_mono (f := f) hk
theorem ParameterCover.descend {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    (f : A →+* B) (hm : (maximalIdeal A).map f = maximalIdeal B)
    (truncation : ∀ k : ℕ, ∃ g : B →+* A ⧸ maximalIdeal A ^ k,
      g.comp f = Ideal.Quotient.mk (maximalIdeal A ^ k)) {n : ℕ} (h : ParameterCover B n) :
    ParameterCover A n := by
  classical
  obtain ⟨s, hcard, hproper, k, hpow⟩ := h
  let m := maximalIdeal A
  let mk := Ideal.Quotient.mk (m ^ (k + 1))
  obtain ⟨g, hg⟩ := truncation (k + 1)
  choose lift hlift using fun b : B => (Ideal.Quotient.mk_surjective (I := m ^ (k+1)) (g b))
  let t := s.image lift
  let I := Ideal.span (t : Set A)
  have hI : I.map mk = (Ideal.span (s : Set B)).map g := by
    change (Ideal.span ((s.image lift : Finset A) : Set A)).map mk = _
    rw [Ideal.map_span, Ideal.map_span, 𝓐               , Set.image_image]
    exact congrArg (fun v : B → A ⧸ m ^ (k + 1) => Ideal.span (v '' (s : Set B))) (funext hlift)
  have hm' : (maximalIdeal B).map g = m.map mk := by rw [← hm, Ideal.map_map, hg]
  have hIm : I ≤ m := by
    have himage : I.map mk ≤ m.map mk := by rw [hI, ← hm']; exact Ideal.map_mono hproper
    have hle := Ideal.map_le_iff_le_comap.mp himage
    exact hle.trans_eq (Ideal.comap_map_mk (Ideal.pow_le_self (𝔤                k)))
  have hpow' : (m ^ k).map mk ≤ I.map mk := by
    rw [Ideal.map_pow, ← hm', hI, ← Ideal.map_pow]
    exact Ideal.map_mono hpow
  have hlifted : m ^ k ≤ I ⊔ m ^ (k+1) := by
    have hh := Ideal.map_le_iff_le_comap.mp hpow'
    rw [Ideal.comap_map_of_surjective' mk Ideal.Quotient.mk_surjective I] at hh
    simpa only [mk, Ideal.mk_ker] using hh
  have hfinal : m ^ k ≤ I :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian (m ^ k))
      (maximalIdeal_le_jacobson (⊥ : Ideal A)) (by simpa only [m, Ideal.smul_eq_mul, pow_succ'] using hlifted)
  exact ⟨t, 𝔀.trans                    hcard, hIm, k, hfinal⟩
end ProfiniteDomain.Components
namespace ProfiniteDomain.Components
open IsLocalRing
theorem parameterCover_adicCompletion_iff (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ParameterCover (AdicCompletion (maximalIdeal A) A) n ↔ ParameterCover A n := by
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hm : (maximalIdeal A).map f = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  constructor
  · apply ParameterCover.descend f hm
    intro k
    refine ⟨(AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom, ?_⟩
    ext x
    exact (AdicCompletion.evalₐ (maximalIdeal A) k).commutes x
  · exact ParameterCover.map f hm
private theorem height_le_of_completionEquiv (C D : Type*) [CommRing C] [CommRing D] [IsLocalRing C] [IsLocalRing D]
    [IsNoetherianRing C] [IsNoetherianRing D]
    (g : AdicCompletion (maximalIdeal C) C ≃+* AdicCompletion (maximalIdeal D) D) :
    (maximalIdeal D).height ≤ (maximalIdeal C).height := by
  let n := (maximalIdeal C).height.toNat
  have hn : (n : ℕ∞) = (maximalIdeal C).height :=
    ENat.natCast_toNat_eq_self.mpr (Ideal.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hn, ← parameterCover_iff_height_le]
  apply (parameterCover_adicCompletion_iff D n).mp
  apply ParameterCover.map g.toRingHom
  · exact eq_maximalIdeal (Ideal.map_isMaximal_of_equiv g)
  · apply (parameterCover_adicCompletion_iff C n).mpr
    exact (parameterCover_iff_height_le C n).mpr hn.ge
theorem localDimension_eq_of_completionEquiv (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) :
    ringKrullDim A = ringKrullDim B := by
  have h : (maximalIdeal A).height = (maximalIdeal B).height :=
    le_antisymm (height_le_of_completionEquiv B A e.symm) (height_le_of_completionEquiv A B e)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B), h]
end ProfiniteDomain.Components
namespace ProfiniteDomain.Decomposition
open OMA.S_mo_361229
variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem exists_matching_localDimensions (e : profCompl R ≃+* profCompl S) :
    ∃ σ : MaximalSpectrum R ≃ MaximalSpectrum S,
      ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r)) := by
  let : IsNoetherianRing R := 𝒪                                   ℤ R
  let : IsNoetherianRing S := 𝒪                                   ℤ S
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  refine ⟨σ, fun r => ?_⟩
  obtain ⟨g⟩ := (hσ r).1
  exact Components.localDimension_eq_of_completionEquiv (Stalk r) (Stalk (σ r)) g
private theorem globalDimension_le_of_matching {A B : Type} [CommRing A] [CommRing B]
    (σ : MaximalSpectrum A → MaximalSpectrum B)
    (h : ∀ r, ringKrullDim (Stalk r) = ringKrullDim (Stalk (σ r))) :
    ringKrullDim A ≤ ringKrullDim B := by
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro M hm
  let r : MaximalSpectrum A := ⟨M, hm⟩
  let : M.IsPrime := hm.isPrime
  calc
    (M.height : WithBot ℕ∞) = ringKrullDim (Stalk r) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height M (Stalk r)).symm
    _ = ringKrullDim (Stalk (σ r)) := h r
    _ = (σ r).asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top (σ r).isMaximal.ne_top
theorem globalDimension_eq_of_profiniteEquiv (e : profCompl R ≃+* profCompl S) :
    ringKrullDim R = ringKrullDim S := by
  obtain ⟨σ, h⟩ := exists_matching_localDimensions e
  refine le_antisymm (globalDimension_le_of_matching σ h) (globalDimension_le_of_matching σ.symm ?_)
  intro s
  obtain ⟨r, rfl⟩ := σ.surjective s
  rw [Equiv.symm_apply_apply]
  exact (h r).symm
theorem componentDimension_eq_of_sourceClosedDimensions (e : profCompl R ≃+* profCompl S)
    (hd : ∀ r : MaximalSpectrum R, ringKrullDim (Stalk r) = ringKrullDim R)
    (P : minimalPrimes S) : ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  let : IsNoetherianRing S := 𝒪                                   ℤ S
  let : IsJacobsonRing ℤ := Arithmetic.int_isJacobsonRing
  let : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ) (B := S)
  refine le_antisymm ((ringKrullDim_quotient_le P.1).trans_eq (globalDimension_eq_of_profiniteEquiv e).symm) ?_
  have h1 : (1 : S) ∉ P.1 := fun h => P.property.1.1.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  obtain ⟨s, hPs, _, heq⟩ := Components.exists_closedPoint_with_component_dimension P 1 h1
  obtain ⟨σ, hσ⟩ := exists_matching_localDimensions e
  obtain ⟨r, rfl⟩ := σ.surjective s
  let q := Components.quotientPoint P.1 (σ r).toPrimeSpectrum hPs
  calc
    ringKrullDim R = ringKrullDim (Stalk r) := (hd r).symm
    _ = ringKrullDim (Stalk (σ r)) := hσ r
    _ = ringKrullDim (Localization.AtPrime q.asIdeal) := heq
    _ = q.asIdeal.height := IsLocalization.AtPrime.ringKrullDim_eq_height _ _
    _ ≤ ringKrullDim (S ⧸ P.1) := Ideal.height_le_ringKrullDim_of_ne_top q.isPrime.ne_top
end ProfiniteDomain.Decomposition
namespace ProfiniteDomain.Reducedness
open OMA.S_mo_361229 ProfiniteDomain.Decomposition
variable (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
noncomputable def stalkMap : R →+* ∀ m : MaximalSpectrum R, Completed m :=
  RingHom.pi fun m ↦ (algebraMap (Stalk m) (Completed m)).comp (algebraMap R (Stalk m))
theorem stalkMap_injective : Function.Injective (stalkMap R) := by
  letI : IsNoetherianRing R := 𝒪                                   ℤ R
  intro x y h
  apply MaximalSpectrum.toPiLocalization_injective R
  funext m
  apply AdicCompletion.of_injective (maximal m) (Stalk m)
  exact congrFun h m
noncomputable def faithfulCompletionMap : R →+* profCompl R :=
  (finiteTypeProfiniteEquiv R).symm.toRingHom.comp (stalkMap R)
theorem faithfulCompletionMap_injective : Function.Injective (faithfulCompletionMap R) :=
  (finiteTypeProfiniteEquiv R).symm.injective.comp (stalkMap_injective R)
variable {R} {S : Type} [CommRing S] [Algebra.FiniteType ℤ S]
theorem intCast_eq_iff (e : profCompl R ≃+* profCompl S) (i j : ℤ) :
    (i : R) = j ↔ (i : S) = j := by
  constructor
  · intro h
    apply faithfulCompletionMap_injective S
    simpa only [map_intCast] using congrArg (fun x : R ↦ e (faithfulCompletionMap R x)) h
  · intro h
    apply faithfulCompletionMap_injective R
    simpa only [map_intCast] using congrArg (fun x : S ↦ e.symm (faithfulCompletionMap S x)) h
end ProfiniteDomain.Reducedness
namespace ProfiniteDomain.Reducedness
open OMA.S_mo_361229 ProfiniteDomain.Decomposition
theorem finite_injection_contracts_power {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] (f : A →+* B) (hfin : f.Finite) (hinj : Function.Injective f)
    (I : Ideal A) : ∃ n : ℕ, ((I ^ n).map f).comap f ≤ I := by
  letI := f.toAlgebra
  letI : Module.Finite A B := hfin
  let g : A →ₗ[A] B := 𝕤                 A B
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range g)
  refine ⟨k + 1, ?_⟩
  intro x hx
  have hx' : g x ∈ I ^ (k + 1) • (⊤ : Submodule A B) ⊓ LinearMap.range g := by
    refine ⟨?_, ⟨x, rfl⟩⟩
    rw [Ideal.smul_top_eq_map]
    exact hx
  rw [hk (k + 1) (by omega), show k + 1 - k = 1 by omega, pow_one] at hx'
  have hle : I • (I ^ k • (⊤ : Submodule A B) ⊓ LinearMap.range g) ≤ I • LinearMap.range g :=
    smul_mono_right _ inf_le_right
  have hmem : g x ∈ I • LinearMap.range g := hle hx'
  have hm : Submodule.map g (I • (⊤ : Submodule A A)) = I • LinearMap.range g := by
    rw [Submodule.map_smul'', Submodule.map_top]
  rw [← hm, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
  obtain ⟨a, ha, heq⟩ := hmem
  exact hinj heq ▸ ha
theorem finite_frobenius (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
  let f := frobenius R p
  apply RingHom.IsIntegral.to_finite
  · intro x
    letI := f.toAlgebra
    change IsIntegral R x
    apply IsIntegral.of_pow (n := p) (Fact.out : p.Prime).pos
    exact f.isIntegralElem_map
  · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ R)
    rw [show (frobenius R p).comp (algebraMap ℤ R) = algebraMap ℤ R by
      exact Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
theorem reduced_completion_of_power_detection (R : Type) [CommRing R] (p : ℕ) (hp : 1 < p)
    (detect : ∀ I : FinIdeal R, ∃ J : FinIdeal R, J.1 ≤ I.1 ∧
      ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1) : IsReduced (profCompl R) := by
  apply Ideal.isRadical_bot_iff.mp
  apply (Ideal.isRadical_iff_pow_one_lt (I := (⊥ : Ideal (profCompl R))) p hp).mpr
  intro x hx
  change x ^ p = 0 at hx
  change x = 0
  apply Subtype.ext
  funext I
  obtain ⟨J, hJI, hj⟩ := detect I
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val J)
  have hpJ : (x.val J) ^ p = 0 := congrArg (fun y : profCompl R ↦ y.val J) hx
  have hav : a ^ p ∈ J.1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, ha, hpJ]
  change x.val I = 0
  rw [← x.property J I hJI, ← ha]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hj a hav)
theorem finite_ideal_frobenius_detection (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] (I : FinIdeal R) :
    ∃ J : FinIdeal R, J.1 ≤ I.1 ∧ ∀ x : R, x ^ p ∈ J.1 → x ∈ I.1 := by
  letI : IsNoetherianRing R := 𝒪                                   ℤ R
  letI : Finite (R ⧸ I.1) := I.2
  let f := frobenius R p
  have hi : Function.Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply IsReduced.eq_zero
    refine ⟨p, ?_⟩
    change f (x - y) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨k, hk⟩ := finite_injection_contracts_power f (finite_frobenius R p) hi I.1
  have hr : I.1 ≤ ((I.1 ^ k).map f).radical := by
    intro a ha
    refine ⟨k * p, ?_⟩
    rw [pow_mul]
    exact Ideal.mem_map_of_mem f (Ideal.pow_mem_pow ha k)
  obtain ⟨u, hu⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hr (IsNoetherian.noetherian _)
  let J : FinIdeal R := ⟨I.1 ^ (u + 1), Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _⟩
  refine ⟨J, Ideal.pow_le_self (𝔤                u), ?_⟩
  intro x hx
  apply hk
  exact hu ((Ideal.pow_le_pow_right (Nat.le_succ u) : I.1 ^ (u + 1) ≤ I.1 ^ u) hx)
theorem reduced_completion_of_charP (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
    [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p] : IsReduced (profCompl R) :=
  reduced_completion_of_power_detection R p (Fact.out : p.Prime).one_lt
    (finite_ideal_frobenius_detection R p)
theorem reduced_of_completion_equiv_charP {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (e : profCompl R ≃+* profCompl S) :
    IsReduced S := by
  letI : IsReduced (profCompl R) := reduced_completion_of_charP R p
  exact isReduced_of_injective (e.symm.toRingHom.comp (faithfulCompletionMap S))
    (e.symm.injective.comp (faithfulCompletionMap_injective S))
end ProfiniteDomain.Reducedness
namespace ProfiniteDomain.RealPointMass
open OMA.S_mo_361229 ProfiniteDomain.Decomposition Filter Topology
variable {R S : Type} [CommRing R] [CommRing S]
  [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem isDomain_iff_reduced_one_component (A : Type) [CommRing A] :
    IsDomain A ↔ IsReduced A ∧ 𝒞        (minimalPrimes A) = 1 := by
  classical
  constructor
  · intro hd
    let : IsDomain A := hd
    refine ⟨inferInstance, ?_⟩
    rw [IsDomain.minimalPrimes_eq_singleton_bot A]
    exact Nat.card_unique
  · rintro ⟨hr, h1⟩
    obtain ⟨P, hP⟩ := 𝓻.mp                          h1
    have hs : minimalPrimes A = {P.1} := by
      ext I
      exact ⟨fun h => congrArg Subtype.val (hP ⟨I,h⟩),
        fun h => (Set.mem_singleton_iff.mp h) ▸ P.2⟩
    have hi : sInf (minimalPrimes A) = nilradical A :=
      Ideal.sInf_minimalPrimes (I := (⊥ : Ideal A))
    rw [hs, sInf_singleton, nilradical_eq_bot_iff.mpr hr] at hi
    have hp : (⊥ : Ideal A).IsPrime := hi ▸ P.2.1.1
    exact (RingEquiv.quotientBot A).isDomain_iff.mp ((Ideal.Quotient.isDomain_iff_prime _).mpr hp)
end ProfiniteDomain.RealPointMass
namespace ProfiniteDomain.PrimeEndgame
open OMA.S_mo_361229 ProfiniteDomain.Decomposition ProfiniteDomain.RealPointMass Filter Topology
variable {R S : Type} [CommRing R] [CommRing S] [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
theorem components_same_dimension [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (P : minimalPrimes S) :
    ringKrullDim (S ⧸ P.1) = ringKrullDim R := by
  letI : Algebra (ZMod p) R := 𝓧            R p
  have hft : (algebraMap (ZMod p) R).FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
    rw [show (algebraMap (ZMod p) R).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ R from
      Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let : Algebra.FiniteType (ZMod p) R := RingHom.finiteType_algebraMap.mp hft
  apply componentDimension_eq_of_sourceClosedDimensions e _ P
  intro m
  exact Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m.1
end ProfiniteDomain.PrimeEndgame
namespace ProfiniteDomain.ArithmeticInvariants
open OMA.S_mo_361229 ProfiniteDomain.Decomposition
noncomputable def finiteFieldPointsFromResidues (A K : Type*) [CommRing A] [Field K] [Finite K] :
    ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) ≃ (A →+* K) := by
  classical
  let assemble : ((m : MaximalSpectrum A) × ((A ⧸ m.1) →+* K)) → (A →+* K) :=
    fun x => x.2.comp (Ideal.Quotient.mk x.1.1)
  have kernel (m : MaximalSpectrum A) (u : (A ⧸ m.1) →+* K) :
      RingHom.ker (assemble ⟨m, u⟩) = m.1 := by
    let := Ideal.Quotient.field m.1
    exact (RingHom.ker_comp_of_injective _ u.injective).trans Ideal.mk_ker
  apply Equiv.ofBijective assemble
  constructor
  · rintro ⟨m, u⟩ ⟨n, v⟩ h
    have hmn : m = n := MaximalSpectrum.ext
      ((kernel m u).symm.trans ((congrArg RingHom.ker h).trans (kernel n v)))
    subst n
    have huv : u = v := by
      apply RingHom.ext
      intro z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact DFunLike.congr_fun h x
    cases huv
    rfl
  · intro f
    let : Finite (A ⧸ (RingHom.ker f)) := 𝒱                   f.kerLift f.kerLift_injective
    let : IsDomain (A ⧸ (RingHom.ker f)) := (Ideal.Quotient.isDomain_iff_prime (RingHom.ker f)).mpr (RingHom.ker_isPrime f)
    let m : MaximalSpectrum A :=
      ⟨(RingHom.ker f), Ideal.Quotient.maximal_of_isField (RingHom.ker f) (𝕹                        _)⟩
    refine ⟨⟨m, f.kerLift⟩, ?_⟩
    exact RingHom.ext fun x => f.kerLift_mk x
private def precomposeFieldPoint {A B K : Type*} [CommRing A] [CommRing B] [CommRing K]
    (g : A ≃+* B) : (A →+* K) ≃ (B →+* K) where
  toFun f := f.comp g.symm.toRingHom
  invFun f := f.comp g.toRingHom
  left_inv f := RingHom.ext fun x => by simp
  right_inv f := RingHom.ext fun x => by simp
theorem finiteFieldPoints_equiv {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    Nonempty ((R →+* K) ≃ (S →+* K)) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  let h (m : MaximalSpectrum R) :
      ((R ⧸ m.1) →+* K) ≃ ((S ⧸ (σ m).1) →+* K) :=
    precomposeFieldPoint (Classical.choice (hσ m).2)
  exact ⟨((finiteFieldPointsFromResidues R K).symm.trans (σ.sigmaCongr h)).trans
    (finiteFieldPointsFromResidues S K)⟩
theorem finiteFieldPoints_card_eq {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S]
    (e : profCompl R ≃+* profCompl S) (K : Type*) [Field K] [Finite K] :
    𝒞        (R →+* K) = 𝒞        (S →+* K) := by
  obtain ⟨g⟩ := finiteFieldPoints_equiv e K
  exact 𝒿              g
end ProfiniteDomain.ArithmeticInvariants
namespace ProfiniteDomain.FrobeniusCounts
def orbitContribution (r n : ℕ) : ℕ := if r ∣ n then r else 0
theorem two_orbits_exceed_one (r s t N : ℕ) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    ∃ n : ℕ, N ≤ n ∧ orbitContribution r n < orbitContribution s n + orbitContribution t n := by
  by_cases h : r ∣ s
  · let n := (N + 1) * (r * s * t)
    have hprod : 0 < r * s * t := 𝔂           (𝔂           hr hs) ht
    have hn : N + 1 ≤ n := 𝓿                       _ hprod
    have hd : r * s * t ∣ n := dvd_mul_left _ _
    have dr : r ∣ n := (dvd_mul_right r s).trans ((dvd_mul_right (r * s) t).trans hd)
    have ds : s ∣ n := (dvd_mul_left s r).trans ((dvd_mul_right (r * s) t).trans hd)
    have dt : t ∣ n := (dvd_mul_left t (r * s)).trans hd
    refine ⟨n, by omega, ?_⟩
    simp only [orbitContribution, if_pos dr, if_pos ds, if_pos dt]
    have := Nat.le_of_dvd hs h
    omega
  · let k := (N + 1) * (r * s)
    have hk : N + 1 ≤ k := 𝓿                       _ (𝔂           hr hs)
    have hd : r * s ∣ k := dvd_mul_left _ _
    have dr : r ∣ k := (dvd_mul_right r s).trans hd
    have ds : s ∣ k := (dvd_mul_left s r).trans hd
    have dr' : ¬ r ∣ s + k := fun hx => h ((Nat.dvd_add_iff_left dr).mpr hx)
    have ds' : s ∣ s + k := dvd_add (dvd_refl _) ds
    refine ⟨s + k, by omega, ?_⟩
    simp only [orbitContribution, if_neg dr', if_pos ds']
    omega
end ProfiniteDomain.FrobeniusCounts
namespace ProfiniteDomain.PointBounds
theorem two_component_open_point_count_le
    {k A F : Type*} [CommRing k] [CommRing A] [Field F] [Algebra k A] [Algebra k F]
    [Algebra.FiniteType k A] [Finite F] (P Q : Ideal A) (b : A) (hb : b ∈ P) :
    𝒞        ((A ⧸ P) →ₐ[k] F) +
      𝒞        (Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F) ≤ 𝒞        (A →ₐ[k] F) := by
  classical
  let X := (A ⧸ P) →ₐ[k] F
  let Y := Localization.Away (Ideal.Quotient.mk Q b) →ₐ[k] F
  let U := principalOpenPoints (k := k) (K := F) (Ideal.Quotient.mk Q b)
  let i : X → (A →ₐ[k] F) := fun f => f.comp (Ideal.Quotient.mkₐ k P)
  let j : Y → (A →ₐ[k] F) := fun f => (U f).1.comp (Ideal.Quotient.mkₐ k Q)
  have hi : Function.Injective i := by
    intro f g h
    exact Ideal.Quotient.algHom_ext k h
  have hj : Function.Injective j := by
    intro f g h
    apply U.injective
    exact Subtype.ext (Ideal.Quotient.algHom_ext k h)
  have sep (f : X) (g : Y) : i f ≠ j g := by
    intro heq
    have h := DFunLike.congr_fun heq b
    change f (Ideal.Quotient.mk P b) = (U g).1 (Ideal.Quotient.mk Q b) at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at h
    exact (U g).2 h.symm
  have hinj : Function.Injective (Sum.elim i j) := by
    rintro (f | g) (f' | g') heq
    · exact congrArg Sum.inl (hi heq)
    · exact (sep f g' heq).elim
    · exact (sep f' g heq.symm).elim
    · exact congrArg Sum.inr (hj heq)
  letI : Finite (A →ₐ[k] F) := finite_algHom_points
  letI : Finite X := 𝒱                   i hi
  letI : Finite Y := 𝒱                   j hj
  simpa only [𝔮           ] using 𝓷                             (Sum.elim i j) hinj
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.FiniteExtensions
theorem exists_extension (k : Type) [Field k] [Finite k] (n : ℕ) (hn : 0 < n) :
    ∃ (K : Type) (_field : Field K) (_algebra : Algebra k K),
      Finite K ∧ Module.finrank k K = n ∧ 𝒞        K = 𝒞        k ^ n := by
  classical
  letI := 𝓎                k
  obtain ⟨p, hchar, _r, hp, _hc⟩ := FiniteField.card' k
  letI : CharP k p := hchar
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) k := 𝓧            k p
  let r := Module.finrank (ZMod p) k
  have hr : 0 < r := Module.finrank_pos
  let K := GaloisField p (r * n)
  have hK : Module.finrank (ZMod p) K = r * n :=
    GaloisField.finrank p (mul_ne_zero (𝔭            hr) (𝔭            hn))
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := k) (L := K) (by rw [hK]; exact dvd_mul_right r n)
  letI : Algebra k K := f.toRingHom.toAlgebra
  letI : IsScalarTower (ZMod p) k K :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  have hdegree : Module.finrank k K = n := by
    have hmul := Module.finrank_mul_finrank (ZMod p) k K
    rw [hK] at hmul
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  refine ⟨K, inferInstance, inferInstance, inferInstance, hdegree, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k), hdegree]
end ProfiniteDomain.FiniteExtensions
namespace ProfiniteDomain.PrimeEndgame
open FrobeniusCounts
theorem domain_of_equal_periodic_points
    (k R S : Type) [Field k] [Finite k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra.FiniteType k R] [Algebra.FiniteType k S]
    [IsDomain R] [Nontrivial S] [IsReduced S] (d : ℕ) (hd : ringKrullDim R = d)
    (dims : ∀ P : minimalPrimes S, ringKrullDim (S ⧸ P.1) = d)
    (same : ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      𝒞        (R →ₐ[k] F) = 𝒞        (S →ₐ[k] F))
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
      ringKrullDim A = d → ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ,
        ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ 𝒞        F →
        |(𝒞        (A →ₐ[k] F) : ℝ) / (𝒞        F : ℝ)^d -
          (orbitContribution r (Module.finrank k F) : ℝ)| ≤ 1/4) : IsDomain S := by
  classical
  apply (RealPointMass.isDomain_iff_reduced_one_component S).2
  obtain ⟨P⟩ : Nonempty (minimalPrimes S) := Ideal.nonempty_minimalPrimes bot_ne_top
  refine ⟨inferInstance, 𝓻.mpr                          ⟨P, ?_⟩⟩
  intro Q
  by_contra hne
  have hPQ : ¬ P.1 ≤ Q.1 := by
    intro hpq
    apply hne
    exact Subtype.ext (le_antisymm (Q.property.2 ⟨P.property.1.1, bot_le⟩ hpq) hpq)
  obtain ⟨b, hbP, hbQ⟩ : ∃ b : S, b ∈ P.1 ∧ b ∉ Q.1 := by
    by_contra! h
    exact hPQ h
  letI : P.1.IsPrime := P.property.1.1
  letI : Q.1.IsPrime := Q.property.1.1
  let c := Ideal.Quotient.mk Q.1 b
  have hc : c ≠ 0 := fun h => hbQ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let T := Localization.Away c
  letI : IsDomain T := IsLocalization.Away.isDomain T hc
  letI : Algebra.FiniteType k T := 𝒹                       
    (R := k) (S := S ⧸ Q.1) (A := T) inferInstance inferInstance
  obtain ⟨r, hr, U, hU⟩ := period R hd
  obtain ⟨s, hs, V, hV⟩ := period (S ⧸ P.1) (dims P)
  obtain ⟨t, ht, W, hW⟩ := period T
    ((PointBounds.ringKrullDim_away_eq_of_affine_domain k (S ⧸ Q.1) c hc).trans (dims Q))
  let N := max 1 (max U (max V W))
  obtain ⟨n, hn, gap⟩ := two_orbits_exceed_one r s t N hr hs ht
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hn)
  obtain ⟨F, iF, aF, finF, hdeg, hsize⟩ := FiniteExtensions.exists_extension k n hpos
  letI : Field F := iF
  letI : Algebra k F := aF
  letI : Finite F := finF
  have hlarge : N ≤ 𝒞        F := by
    rw [hsize]
    letI := 𝓎                k
    have hcard : 1 < 𝒞        k := by simpa only [𝓠                       ] using (𝕡                   (α := k))
    exact hn.trans (Nat.lt_pow_self hcard).le
  have hu := hU F (((le_max_left U _).trans (le_max_right 1 _)).trans hlarge)
  have hv := hV F ((((le_max_left V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  have hw := hW F ((((le_max_right V W).trans (le_max_right U _)).trans (le_max_right 1 _)).trans hlarge)
  rw [hdeg, same F] at hu
  rw [hdeg] at hv hw
  have hsplit := PointBounds.two_component_open_point_count_le (k := k) (F := F) P.1 Q.1 b hbP
  have hsplit' : (𝒞        ((S ⧸ P.1) →ₐ[k] F) : ℝ) + 𝒞        (T →ₐ[k] F) ≤
      𝒞        (S →ₐ[k] F) := by exact_mod_cast hsplit
  have sep := div_le_div_of_nonneg_right hsplit' (show 0 ≤ (𝒞        F : ℝ)^d by positivity)
  rw [add_div] at sep
  have gap' : (orbitContribution r n : ℝ) + 1 ≤
      (orbitContribution s n : ℝ) + orbitContribution t n := by exact_mod_cast gap
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1, (abs_le.mp hw).1]
end ProfiniteDomain.PrimeEndgame
namespace ProfiniteDomain.PrimeEndgame
open OMA.S_mo_361229
def primeFieldPointsEquiv (p : ℕ) (A F : Type*) [CommRing A] [CommRing F]
    [Algebra (ZMod p) A] [Algebra (ZMod p) F] :
    (A →+* F) ≃ (A →ₐ[ZMod p] F) where
  toFun f := { f with commutes' := fun x =>
    DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap (ZMod p) A))
      (algebraMap (ZMod p) F)) x }
  invFun g := g.toRingHom
  left_inv _ := rfl
  right_inv _ := rfl
private theorem finiteType_prime_subfield (p : ℕ) (A : Type*) [CommRing A]
    [Algebra.FiniteType ℤ A] [Algebra (ZMod p) A] : Algebra.FiniteType (ZMod p) A := by
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p))
  rw [show (algebraMap (ZMod p) A).comp (algebraMap ℤ (ZMod p)) = algebraMap ℤ A from
    Subsingleton.elim _ _]
  exact RingHom.finiteType_algebraMap.mpr inferInstance
theorem domain_of_prime_periodic_estimate
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p]
    (e : profCompl R ≃+* profCompl S)
    (period : ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra (ZMod p) A]
      [Algebra.FiniteType (ZMod p) A] (d : ℕ), ringKrullDim A = d →
        ∃ r : ℕ, 0 < r ∧ ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra (ZMod p) F] [Finite F],
          M ≤ 𝒞        F → |(𝒞        (A →ₐ[ZMod p] F) : ℝ) / (𝒞        F : ℝ)^d -
            (FrobeniusCounts.orbitContribution r (Module.finrank (ZMod p) F) : ℝ)| ≤ 1/4) :
    IsDomain S := by
  classical
  have h01 := Reducedness.intCast_eq_iff e 0 1
  simp only [Int.cast_zero, Int.cast_one] at h01
  letI : Nontrivial S := ⟨⟨0, 1, fun h => (zero_ne_one : (0 : R) ≠ 1) (h01.mpr h)⟩⟩
  have hzero := Reducedness.intCast_eq_iff e (p : ℤ) 0
  simp only [Int.cast_natCast, Int.cast_zero] at hzero
  letI : CharP S p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (hzero.mp (CharP.cast_eq_zero R p))
  letI : Algebra (ZMod p) R := 𝓧            R p
  letI : Algebra (ZMod p) S := 𝓧            S p
  letI : Algebra.FiniteType (ZMod p) R := finiteType_prime_subfield p R
  letI : Algebra.FiniteType (ZMod p) S := finiteType_prime_subfield p S
  letI : IsReduced S := Reducedness.reduced_of_completion_equiv_charP p e
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (α := R)
  letI : m.IsMaximal := hm
  obtain ⟨d, height⟩ := Components.exists_uniform_maxHeight_of_finiteType_field (ZMod p) R
  have hd : ringKrullDim R = (d : WithBot ℕ∞) := by
    rw [← Components.localDimension_eq_global_of_finiteType_field (ZMod p) R m,
      IsLocalization.AtPrime.ringKrullDim_eq_height m, height m hm] <;> rfl
  apply domain_of_equal_periodic_points (ZMod p) R S d hd (fun P => (components_same_dimension p e P).trans hd)
  · intro F _ _ _
    exact (𝒿              (primeFieldPointsEquiv p R F)).symm.trans
      ((ArithmeticInvariants.finiteFieldPoints_card_eq e F).trans (𝒿              (primeFieldPointsEquiv p S F)))
  · intro A _ _ _ _ hA
    exact period A d hA
end ProfiniteDomain.PrimeEndgame
end
end

section
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
section
namespace ProfiniteDomain.PointBounds
open scoped TensorProduct
theorem geometric_affine_point_threshold
    (modelEstimate : ProfiniteDomain.Registration.ModelEstimate)
    (k B : Type) [Field k] [Finite k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [IsDomain (B ⊗[k] AlgebraicClosure k)] (n : ℕ)
    (hd : ringKrullDim B = (n : WithBot ℕ∞) + 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F],
      M ≤ 𝒞        F → |(𝒞        (B →ₐ[k] F) : ℝ) / (𝒞        F : ℝ)^(n+1) - 1| ≤ ε := by
  apply geometric_point_threshold_of_generic_models k B n hd
  intro K _ _ _ _ A _ _ z hz
  letI : Algebra.IsGeometricallyIrreducible k K :=
    ((AlgebraicGeometry.geometricallyIrreducible_tfae k K
      (separableClosure k (AlgebraicClosure k)) (AlgebraicClosure k)).out 3 4).mp
        (inferInstance : IrreducibleSpace (PrimeSpectrum (K ⊗[k] AlgebraicClosure k)))
  exact exists_affine_point_threshold_of_transcendental modelEstimate k K A hz
end ProfiniteDomain.PointBounds
namespace ProfiniteDomain.PrimeEndgame
open OMA.S_mo_361229
theorem prime_characteristic_domain_transfer
    (modelEstimate : ProfiniteDomain.Registration.ModelEstimate)
    (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [CharP R p]
    (e : profCompl R ≃+* profCompl S) (domain : IsDomain R) : IsDomain S := by
  letI := domain
  apply domain_of_prime_periodic_estimate p R S e
  intro A _ _ _ _ d hd
  obtain ⟨r, hr, hp⟩ := PointBounds.integral_periodic_threshold_of_geometric (ZMod p) A d hd
    (fun E B _ _ _ _ _ _ n => PointBounds.geometric_affine_point_threshold modelEstimate E B n)
  obtain ⟨M, hM⟩ := hp (1/4) (by norm_num)
  refine ⟨r, hr, M, fun F _ _ _ hF => ?_⟩
  have h := hM F hF
  split_ifs at h <;> simpa [FrobeniusCounts.orbitContribution, *] using h
end ProfiniteDomain.PrimeEndgame
end
end

theorem OMA.solution : OMA.R_mo_361229_R1_H2_R1.H3 := by
  intro modelEstimate p _ R S _ _ _ _ hR _ e
  have hS := ProfiniteDomain.PrimeEndgame.prime_characteristic_domain_transfer modelEstimate p R S e hR
  exact ((OMA.R_mo_361229_R1.isDomain_iff_reduced_one_component S).mp hS).2
