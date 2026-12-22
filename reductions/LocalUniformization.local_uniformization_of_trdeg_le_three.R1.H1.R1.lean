import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.FunctionField

/-! Characteristic-zero local uniformization from modifications of monic hypersurfaces regular along the fiber over a singular ramified prime. -/

namespace OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H1_R1
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace IsLocalRing Polynomial

def H1 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [CharZero k],
    ∀ (S : Set F), S.Finite → Cardinal.mk S = 2 → IsTranscendenceBasis k (Subtype.val : S → F) →
      let R := Algebra.adjoin k S
      ∀ (b : F), IsIntegral R b →
      let C := Algebra.adjoin R ({b} : Set F)
      let A := C.restrictScalars k
      let z : C := ⟨b,Algebra.self_mem_adjoin_singleton R b⟩
      IsFractionRing A F → ∀ (q : Ideal A) [q.IsPrime],
      Polynomial.aeval z (minpoly R b).derivative ∈ q →
      ¬ IsRegularLocalRing (Localization.AtPrime q) →
      ∃ (X : Scheme) (f : X ⟶ Spec (.of A)) (_ : IsIntegral X) (_ : IsProper f)
        (e : X.functionField ≃+* F),
        CategoryStruct.comp
          (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
            (X.fromSpecStalk (genericPoint X))) f = Spec.map (CommRingCat.ofHom A.val.toRingHom) ∧
        ∀ x : X, f x = (⟨q,inferInstance⟩ : PrimeSpectrum A) →
          IsRegularLocalRing (X.presheaf.stalk x)

def H2 : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [CharZero k],
    ∀ (S : Set F), S.Finite → Cardinal.mk S = 3 → IsTranscendenceBasis k (Subtype.val : S → F) →
      let R := Algebra.adjoin k S
      ∀ (b : F), IsIntegral R b →
      let C := Algebra.adjoin R ({b} : Set F)
      let A := C.restrictScalars k
      let z : C := ⟨b,Algebra.self_mem_adjoin_singleton R b⟩
      IsFractionRing A F → ∀ (q : Ideal A) [q.IsPrime],
      Polynomial.aeval z (minpoly R b).derivative ∈ q →
      ¬ IsRegularLocalRing (Localization.AtPrime q) →
      ∃ (X : Scheme) (f : X ⟶ Spec (.of A)) (_ : IsIntegral X) (_ : IsProper f)
        (e : X.functionField ≃+* F),
        CategoryStruct.comp
          (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
            (X.fromSpecStalk (genericPoint X))) f = Spec.map (CommRingCat.ofHom A.val.toRingHom) ∧
        ∀ x : X, f x = (⟨q,inferInstance⟩ : PrimeSpectrum A) →
          IsRegularLocalRing (X.presheaf.stalk x)

theorem generators (k F : Type) [Field k] [Field F] [Algebra k F] [CharZero k]
    [Algebra.EssFiniteType k F] (d : ℕ) (hdeg : Algebra.trdeg k F ≤ d) :
    ∃ T : Finset F, T.card ≤ d+1 ∧ IntermediateField.adjoin k (T:Set F) = ⊤ := by
  classical
  obtain ⟨S,hS⟩ := exists_isTranscendenceBasis k F
  have bound : Cardinal.mk S ≤ d := hS.cardinalMk_eq_trdeg.trans_le hdeg
  have hSf : S.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (bound.trans_lt Cardinal.natCast_lt_aleph0)
  let _ := hSf.fintype
  have small : hSf.toFinset.card ≤ d := by
    rw [Cardinal.mk_fintype] at bound
    have : Fintype.card S ≤ d := by exact_mod_cast bound
    simpa using this
  let K := IntermediateField.adjoin k S
  let hkalg : Algebra.IsAlgebraic K F := by
    have h := hS.isAlgebraic_field
    rw [Subtype.range_coe_subtype] at h
    exact h
  let : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  obtain ⟨s,hs⟩ := IntermediateField.fg_top K F
  have hf := IntermediateField.finiteDimensional_adjoin (K:=K) (S:=(s:Set F))
    (fun x _ => (hkalg.isAlgebraic x).isIntegral)
  rw [hs] at hf
  let : FiniteDimensional K F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K F
  refine ⟨insert a hSf.toFinset,(Finset.card_insert_le ..).trans (by omega),?_⟩
  have hre := IntermediateField.adjoin_adjoin_left k S ({a} : Set F)
  change (IntermediateField.adjoin K {a}).restrictScalars k = _ at hre
  rw [ha,IntermediateField.restrictScalars_top] at hre
  simpa [Set.union_comm] using hre.symm

theorem model (k F : Type) [Field k] [Field F] [Algebra k F] [CharZero k]
    [Algebra.EssFiniteType k F] (V : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ V) (d : ℕ) (hdeg : Algebra.trdeg k F ≤ d) :
    ∃ T : Finset F, T.card ≤ d+1 ∧ (∀ t ∈ T, t ∈ V) ∧
      (∀ a : Algebra.adjoin k (T:Set F), (a:F) ∈ V) ∧
      Algebra.FiniteType k (Algebra.adjoin k (T:Set F)) ∧ IsFractionRing (Algebra.adjoin k (T:Set F)) F := by
  classical
  obtain ⟨s,hs,hgen⟩ := generators k F d hdeg
  let gen (z : F) := if z ∈ V then z else z⁻¹
  let T := s.image gen
  have hT : ∀ t ∈ T, t ∈ V := by
    intro t ht
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ht
    dsimp [gen]
    split_ifs with h
    · exact h
    · exact (V.mem_or_inv_mem x).resolve_left h
  let W : Subalgebra k F := { V.toSubring with algebraMap_mem' := hk }
  have incl : Algebra.adjoin k (T:Set F) ≤ W := Algebra.adjoin_le (fun x h => hT x h)
  have ht : IntermediateField.adjoin k (T:Set F) = ⊤ := by
    rw [eq_top_iff,← hgen,IntermediateField.adjoin_le_iff]
    intro x hx
    have hh := IntermediateField.subset_adjoin k (T:Set F) (Finset.mem_image_of_mem gen hx)
    by_cases h : x ∈ V
    · simpa [gen,h] using hh
    · simpa [gen,h] using (IntermediateField.adjoin k (T:Set F)).inv_mem hh
  refine ⟨T,(Finset.card_image_le).trans hs,hT,fun a => incl a.2,
    Algebra.FiniteType.adjoin_of_finite T.finite_toSet,IsFractionRing.of_field _ _ ?_⟩
  intro z
  have mem : z ∈ IntermediateField.adjoin k (T:Set F) := by rw [ht]; trivial
  obtain ⟨a,ha,b,hb,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp mem
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,eq⟩

theorem centered_monic_model (k F : Type) [Field k] [Field F] [Algebra k F]
    [CharZero k] [Algebra.EssFiniteType k F] (V : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ V) (d : ℕ) (hd : Algebra.trdeg k F = d) :
    ∃ (S : Set F) (b : F), S.Finite ∧ Cardinal.mk S = d ∧
      IsTranscendenceBasis k (Subtype.val : S → F) ∧ S ⊆ V ∧ b ∈ V ∧
      let R := Algebra.adjoin k S
      let A := Algebra.adjoin k (insert b S)
      IsIntegral R b ∧ (minpoly R b).Monic ∧ Irreducible (minpoly R b) ∧
      Nonempty (AdjoinRoot (minpoly R b) ≃ₐ[R] Algebra.adjoin R ({b} : Set F)) ∧
      (Algebra.adjoin R ({b} : Set F)).restrictScalars k = A ∧
      (∀ a : A, (a:F) ∈ V) ∧ Algebra.FiniteType k A ∧ IsFractionRing A F := by
  classical
  obtain ⟨T,_,htv,_,_,frac⟩ := model k F V hk d hd.le
  let : Algebra.IsAlgebraic (Algebra.adjoin k (T:Set F)) F :=
    IsLocalization.isAlgebraic F (nonZeroDivisors _)
  obtain ⟨S,hST,hS⟩ := exists_isTranscendenceBasis_subset (R:=k) (T:Set F)
  have hSf := T.finite_toSet.subset hST
  let _ := hSf.fintype
  have hsV : S ⊆ (V:Set F) := fun x hx => htv x (hST hx)
  let R := Algebra.adjoin k S
  let K := IntermediateField.adjoin k S
  let W : Subalgebra k F := {V.toSubring with algebraMap_mem' := hk}
  have rV : R ≤ W := Algebra.adjoin_le hsV
  have rK : R ≤ K.toSubalgebra := Algebra.adjoin_le (IntermediateField.subset_adjoin k S)
  have alg := hS.isAlgebraic
  rw [Subtype.range_coe] at alg
  have kAlg := hS.isAlgebraic_field
  rw [Subtype.range_coe] at kAlg
  let : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  obtain ⟨s,hs⟩ := IntermediateField.fg_top K F
  have hf := IntermediateField.finiteDimensional_adjoin (K:=K) (S:=(s:Set F))
    (fun x _ => (kAlg.isAlgebraic x).isIntegral)
  rw [hs] at hf
  let : FiniteDimensional K F := IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨a₀,ha₀⟩ := Field.exists_primitive_element K F
  obtain ⟨a,haV,ha⟩ : ∃ a ∈ V, IntermediateField.adjoin K {a} = ⊤ := by
    by_cases h : a₀ ∈ V
    · exact ⟨a₀,h,ha₀⟩
    · refine ⟨a₀⁻¹,(V.mem_or_inv_mem a₀).resolve_left h,?_⟩
      rw [eq_top_iff,← ha₀,IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
      simpa using (IntermediateField.adjoin K {a₀⁻¹}).inv_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton a₀⁻¹))
  obtain ⟨c,hc,hi⟩ := (alg.isAlgebraic a).exists_integral_multiple
  let b : F := (c:F) * a
  have hib : IsIntegral R b := by
    rw [Algebra.smul_def] at hi
    exact hi
  have hbV : b ∈ V := V.toSubring.mul_mem (rV c.2) haV
  have hgen : IntermediateField.adjoin K {b} = ⊤ := by
    rw [eq_top_iff,← ha,IntermediateField.adjoin_le_iff,Set.singleton_subset_iff]
    let D := IntermediateField.adjoin K {b}
    have bc : b ∈ D := IntermediateField.subset_adjoin K _ (Set.mem_singleton b)
    have cc : (c:F) ∈ D := D.algebraMap_mem ⟨c.val,rK c.2⟩
    have nz : (c:F) ≠ 0 := fun h => hc (Subtype.ext h)
    simpa [b,nz] using D.div_mem bc cc
  have ht : IntermediateField.adjoin k (insert b S) = ⊤ := by
    have he := IntermediateField.adjoin_adjoin_left k S ({b}:Set F)
    change (IntermediateField.adjoin K {b}).restrictScalars k = _ at he
    rw [hgen,IntermediateField.restrictScalars_top] at he
    simpa [Set.union_comm] using he.symm
  let A := Algebra.adjoin k (insert b S)
  have incl : A ≤ W := Algebra.adjoin_le (Set.insert_subset hbV hsV)
  have fr : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro z
    have mem : z ∈ IntermediateField.adjoin k (insert b S) := by rw [ht]; trivial
    obtain ⟨x,hx,y,hy,eq⟩ := IntermediateField.mem_adjoin_iff_div.mp mem
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,eq⟩
  have eqB : (Algebra.adjoin R ({b}:Set F)).restrictScalars k = A := by
    rw [Algebra.restrictScalars_adjoin,Algebra.adjoin_union,Algebra.adjoin_eq]
    change R ⊔ Algebra.adjoin k {b} = Algebra.adjoin k (insert b S)
    rw [← Set.singleton_union,Algebra.adjoin_union,sup_comm]
  let : IsIntegrallyClosed R := by
    change IsIntegrallyClosed (Algebra.adjoin k S)
    rw [← Subtype.range_coe (s:=S)]
    exact IsIntegrallyClosed.of_equiv hS.1.aevalEquiv.toRingEquiv
  exact ⟨S,b,hSf,hS.cardinalMk_eq_trdeg.trans hd,hS,hsV,hbV,hib,minpoly.monic hib,
    minpoly.irreducible hib,⟨minpoly.equivAdjoin hib⟩,eqB,fun a => incl a.2,
    Algebra.FiniteType.adjoin_of_finite (hSf.insert b),fr⟩

theorem regular_at_unramified (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    [IsRegularRing R] [IsNoetherianRing A] [Algebra.EssFiniteType R A]
    [Algebra.HasGoingDown R A] (q : Ideal A) [q.IsPrime] [Algebra.IsUnramifiedAt R q] :
    IsRegularLocalRing (Localization.AtPrime q) := by
  let p := q.under R
  let := Localization.AtPrime.algebraOfLiesOver p q
  let Rp := Localization.AtPrime p
  let Aq := Localization.AtPrime q
  let : Algebra.EssFiniteType Rp Aq := Algebra.EssFiniteType.of_comp R Rp Aq
  have eq : (maximalIdeal Rp).map (algebraMap Rp Aq) = maximalIdeal Aq :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have rank := Ideal.spanFinrank_map_le_of_fg (algebraMap Rp Aq) (IsNoetherian.noetherian (maximalIdeal Rp))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← eq]
  apply le_trans (Nat.cast_le.mpr rank)
  rw [IsRegularLocalRing.spanFinrank_maximalIdeal, IsLocalization.AtPrime.ringKrullDim_eq_height p Rp,
    IsLocalization.AtPrime.ringKrullDim_eq_height q Aq]
  exact WithBot.coe_le_coe.mpr ((Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q) ▸ le_self_add)

theorem unramified_of_simple_root (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (z : A) (gen : ∀ a : A, ∃ g : R[X], aeval z g = a) (f : R[X]) (hf : aeval z f = 0)
    (q : Ideal A) [q.IsPrime] (simple : aeval z f.derivative ∉ q) :
    Algebra.IsUnramifiedAt R q := by
  let L := Localization.AtPrime q
  let w := algebraMap A L z
  let D := KaehlerDifferential.D R L
  have ev (g : R[X]) : aeval w g = algebraMap A L (aeval z g) :=
    aeval_algHom_apply (IsScalarTower.toAlgHom R A L) z g
  have unit : IsUnit (aeval w f.derivative) := by
    rw [ev]
    exact IsLocalization.map_units L (⟨_,simple⟩ : q.primeCompl)
  have eq : D w = 0 := by
    apply unit.smul_eq_zero.mp
    rw [← D.comp_aeval_eq,ev,hf,map_zero,map_zero]
  have kill (a : A) : D (algebraMap A L a) = 0 := by
    obtain ⟨g,rfl⟩ := gen a
    rw [← ev,D.comp_aeval_eq,eq,smul_zero]
  constructor
  suffices h : (⊤ : Submodule L (KaehlerDifferential R L)) ≤ ⊥ from
    (subsingleton_iff_forall_eq 0).mpr fun y => h trivial
  rw [← KaehlerDifferential.span_range_derivation,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj q.primeCompl x
  have hd := congrArg D he
  rw [D.leibniz,kill,kill,smul_zero,zero_add] at hd
  exact (IsLocalization.map_units L b).smul_eq_zero.mp hd

theorem regular_center_of_derivative_unit {k F : Type} [Field k] [Field F] [Algebra k F]
    (V : ValuationSubring F) (R : Subalgebra k F) [IsRegularRing R] [IsIntegrallyClosed R]
    (b : F) (hi : IsIntegral R b)
    (hB : ∀ z : (Algebra.adjoin R ({b}:Set F)).restrictScalars k, (z:F) ∈ V)
    (hu : V.valuation (aeval b (minpoly R b).derivative) = 1) :
    IsRegularLocalRing (Localization.AtPrime
      (V.centerOn ((Algebra.adjoin R ({b}:Set F)).restrictScalars k) hB)) := by
  let A := Algebra.adjoin R ({b}:Set F)
  let B := A.restrictScalars k
  let q : Ideal A := V.centerOn B hB
  let pb := Algebra.adjoin.powerBasis' hi
  let : Module.Finite R A := Module.Finite.of_basis pb.basis
  let : Module.Free R A := Module.Free.of_basis pb.basis
  let : Module.Flat R A := Module.Flat.of_free
  let : Algebra.HasGoingDown R A := Algebra.HasGoingDown.of_flat
  let : Algebra.FiniteType R A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton b)
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  let : q.IsPrime := (inferInstance : (V.centerOn B hB).IsPrime)
  let z : A := ⟨b,Algebra.self_mem_adjoin_singleton R b⟩
  have simple : aeval z (minpoly R b).derivative ∉ q := by
    intro h
    have hlt := (V.mem_centerOn_iff B hB _).mp h
    change V.valuation (A.val (aeval z (minpoly R b).derivative)) < 1 at hlt
    rw [← aeval_algHom_apply A.val z,show A.val z = b from rfl,hu] at hlt
    exact (lt_irrefl _) hlt
  have gen (a : A) : ∃ g : Polynomial R, aeval z g = a := by
    obtain ⟨g,hg⟩ := pb.exists_eq_aeval' a
    exact ⟨g,by simpa [pb,Algebra.adjoin.powerBasis'_gen] using hg.symm⟩
  have root : aeval z (minpoly R b) = 0 := by
    apply Subtype.ext
    change A.val (aeval z (minpoly R b)) = 0
    rw [← aeval_algHom_apply A.val z,show A.val z = b from rfl,minpoly.aeval]
  let : Algebra.IsUnramifiedAt R q := unramified_of_simple_root R A z gen _ root q simple
  exact regular_at_unramified R A q

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem chart_at_center (V : ValuationSubring F) {X : Scheme.{0}}
    (l : Spec (.of V) ⟶ X) (A : Subalgebra k F)
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
    (hx : l (IsLocalRing.closedPoint V) ∈ Set.range j)
    (hg : CategoryStruct.comp (Spec.map (CommRingCat.ofHom (algebraMap V F))) (l) =
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (j)) :
    ∃ hA : ∀ a : A, (a:F) ∈ V,
      j (⟨V.centerOn A hA,inferInstance⟩ : PrimeSpectrum A) = l (IsLocalRing.closedPoint V) := by
  have incl : Set.range l ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map l.continuous).mem_open
      (IsOpenImmersion.isOpen_range j) hx
  let b := IsOpenImmersion.lift j l incl
  have hb : CategoryStruct.comp (b) (j) = l := IsOpenImmersion.lift_fac j l incl
  obtain ⟨φ,hφ⟩ := Spec.map_surjective b
  have eq : CategoryStruct.comp (φ) (CommRingCat.ofHom (algebraMap V F)) = CommRingCat.ofHom A.val.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, ← cancel_mono j, Category.assoc, hb]
    exact hg
  have hA (a : A) : (a:F) ∈ V := by
    have e : ((φ.hom a : V):F) = (a:F) :=
      congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of F => h.hom a) eq
    exact e ▸ (φ.hom a).property
  refine ⟨hA,?_⟩
  have eφ : φ = CommRingCat.ofHom (A.val.toRingHom.codRestrict V hA) := by
    ext a
    exact congrArg (fun h : CommRingCat.of A ⟶ CommRingCat.of F => h.hom a) eq
  have hmap : CategoryStruct.comp (Spec.map (CommRingCat.ofHom (A.val.toRingHom.codRestrict V hA))) j = l := by
    rw [← eφ,hφ,hb]
  exact congrArg (fun a : Spec (.of V) ⟶ X => a (IsLocalRing.closedPoint V)) hmap

theorem affine_coordinates_at {X : Scheme.{0}} [IsIntegral X] (s : X ⟶ Spec (.of k))
    [LocallyOfFiniteType s] (e : X.functionField ≃+* F)
    (hscalar : CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) s =
      Spec.map (CommRingCat.ofHom (algebraMap k F)))
    (x : X) :
    ∃ (A : Subalgebra k F) (j : Spec (.of A) ⟶ X),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom A.val.toRingHom)) j = (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) ∧
      Algebra.FiniteType k A ∧ IsFractionRing A F := by
  obtain ⟨U,hU,hx,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let := (show Nonempty U from ⟨⟨x,hx⟩⟩)
  let R := Γ(X,U)
  let j := hU.fromSpec
  let : IsOpenImmersion j := IsAffineOpen.isOpenImmersion_fromSpec hU
  let α : CommRingCat.of k ⟶ R := Spec.preimage (CategoryStruct.comp j s)
  have hα : Spec.map α = CategoryStruct.comp j s := Spec.map_preimage _
  let := α.hom.toAlgebra
  have hs : LocallyOfFiniteType (Spec.map α) := by rw [hα]; infer_instance
  have hft : RingHom.FiniteType α.hom := HasRingHomProperty.Spec_iff.mp hs
  let hR : Algebra.FiniteType k R := hft
  let m : R ⟶ CommRingCat.of F := CategoryStruct.comp (X.germToFunctionField U)
    (CommRingCat.ofHom e.toRingHom)
  have hm : CategoryStruct.comp (Spec.map m) j = (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) := by
    rw [show Spec.map m = CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
      (Spec.map (X.germToFunctionField U)) from Spec.map_comp .., Category.assoc]
    congr 1
    exact hU.fromSpecStalk_eq_fromSpecStalk _
  have hcomp : CategoryStruct.comp α m = CommRingCat.ofHom (algebraMap k F) := by
    apply Spec.map_injective
    rw [Spec.map_comp,hα,← Category.assoc,hm,hscalar]
  let alg : R →ₐ[k] F := { m.hom with
    commutes' := fun c => congrArg (fun γ : CommRingCat.of k ⟶ CommRingCat.of F => γ.hom c) hcomp }
  have hinj : Function.Injective alg := e.injective.comp (X.germToFunctionField_injective U)
  let A := alg.range
  let a : R ≃ₐ[k] A := AlgEquiv.ofInjective alg hinj
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let : Algebra R X.functionField := (X.germToFunctionField U).hom.toAlgebra
  let : IsFractionRing R X.functionField := functionField_isFractionRing_of_isAffineOpen X U hU
  let φ : R ⟶ CommRingCat.of A := CommRingCat.ofHom a.toRingEquiv.toRingHom
  let jA := CategoryStruct.comp (Spec.map φ) j
  have hφ : IsIso φ := by
    exact a.toRingEquiv.toCommRingCatIso.isIso_hom
  have hjA : IsOpenImmersion jA := by dsimp [jA]; infer_instance
  refine ⟨A,jA,hjA,?_,?_,hR.equiv a,?_⟩
  · have hxj : x ∈ Set.range j := by simpa [j,hU.range_fromSpec] using hx
    obtain ⟨r,hr⟩ := hxj
    obtain ⟨t,ht⟩ := (asIso (Spec.map φ)).hom.homeomorph.surjective r
    refine ⟨t,?_⟩
    change j ((Spec.map φ) t) = x
    rw [show (Spec.map φ) t = r from ht,hr]
  · have hc : CategoryStruct.comp φ (CommRingCat.ofHom A.val.toRingHom) = m := rfl
    change CategoryStruct.comp _ (CategoryStruct.comp _ j) = (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X)))
    rw [← Category.assoc, ← Spec.map_comp, hc, hm]
  · apply IsFractionRing.of_field
    intro z
    obtain ⟨p,q,_,h⟩ := IsFractionRing.div_surjective R (e.symm z)
    refine ⟨a p,a q,?_⟩
    change (X.germToFunctionField U).hom p / (X.germToFunctionField U).hom q = e.symm z at h
    change z = e ((X.germToFunctionField U).hom p) / e ((X.germToFunctionField U).hom q)
    rw [← map_div₀, h, RingEquiv.apply_symm_apply]

theorem of_regular_fiber (A : Subalgebra k F) [Algebra.FiniteType k A]
    (X : Scheme.{0}) [IsIntegral X] (f : X ⟶ Spec (.of A)) [IsProper f]
    (e : X.functionField ≃+* F)
    (overA : CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) f = Spec.map (CommRingCat.ofHom A.val.toRingHom))
    (V : ValuationSubring F) (hA : ∀ a : A, (a:F) ∈ V)
    (reg : ∀ x : X, f x = (⟨V.centerOn A hA,inferInstance⟩ : PrimeSpectrum A) →
      IsRegularLocalRing (X.presheaf.stalk x)) :
    ∃ (B : Subalgebra k F) (hB : ∀ b : B, (b:F) ∈ V), A ≤ B ∧
      Algebra.FiniteType k B ∧ IsFractionRing B F ∧
      IsRegularLocalRing (Localization.AtPrime (V.centerOn B hB)) := by
  let ak := CommRingCat.ofHom (algebraMap k A)
  let s := CategoryStruct.comp f (Spec.map ak)
  let : LocallyOfFiniteType (Spec.map ak) := HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType k A›)
  let : LocallyOfFiniteType s := by dsimp [s]; infer_instance
  have overk : CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) s = Spec.map (CommRingCat.ofHom (algebraMap k F)) := by
    dsimp only [s]
    rw [← Category.assoc,overA,← Spec.map_comp]
    rfl
  let av := CommRingCat.ofHom (A.val.toRingHom.codRestrict V hA)
  have comm : CategoryStruct.comp (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) f =
      CategoryStruct.comp (Spec.map (CommRingCat.ofHom (algebraMap V F))) (Spec.map av) := by
    rw [overA,← Spec.map_comp]
    rfl
  have hc : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hc
  have ex : ValuativeCriterion.Existence f := hc.1
  obtain ⟨l,hl,hbase⟩ := (ex {R:=V,K:=F,i₁:=(CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))),i₂:=Spec.map av,commSq:=⟨comm⟩}).exists_lift
  change CategoryStruct.comp (Spec.map (CommRingCat.ofHom (algebraMap V F))) l = (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom)) (X.fromSpecStalk (genericPoint X))) at hl
  change CategoryStruct.comp l f = Spec.map av at hbase
  let x := l (IsLocalRing.closedPoint V)
  have fx : f x = (⟨V.centerOn A hA,inferInstance⟩ : PrimeSpectrum A) :=
    congrArg (fun m : Spec (.of V) ⟶ Spec (.of A) => m (IsLocalRing.closedPoint V)) hbase
  obtain ⟨B,j,hj,hx,hg,hft,hfr⟩ := affine_coordinates_at s e overk x
  obtain ⟨hB,hcenter⟩ := chart_at_center V l B j hx (hl.trans hg.symm)
  let ab := Spec.preimage (CategoryStruct.comp j f)
  have hmap : CategoryStruct.comp ab (CommRingCat.ofHom B.val.toRingHom) =
      CommRingCat.ofHom A.val.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,show Spec.map ab = CategoryStruct.comp j f from Spec.map_preimage _,
      ← Category.assoc,hg,overA]
  have leB : A ≤ B := by
    intro z hz
    let a : A := ⟨z,hz⟩
    have eq : ((ab.hom a : B) : F) = z :=
      congrArg (fun ψ : CommRingCat.of A ⟶ CommRingCat.of F => ψ.hom a) hmap
    exact eq ▸ (ab.hom a).property
  let p : PrimeSpectrum B := ⟨V.centerOn B hB,inferInstance⟩
  have hr : IsRegularLocalRing (X.presheaf.stalk (j p)) := by
    rw [show j p = x from hcenter]
    exact reg x fx
  let : IsIso (j.stalkMap p) := (IsOpenImmersion.iff_isIso_stalkMap.mp hj).2 p
  have hp := IsRegularLocalRing.of_ringEquiv
    ((asIso (j.stalkMap p) ≪≫ Spec.stalkIso (.of B) p).commRingCatIsoToRingEquiv)
  exact ⟨B,hB,leB,hft,hfr,hp⟩

end


theorem uniformize_ramified (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] [CharZero k] (V : ValuationSubring F)
    (hk : ∀ c : k, algebraMap k F c ∈ V) (d : ℕ) (hd : Algebra.trdeg k F = d)
    (resolve : ∀ (S : Set F), S.Finite → Cardinal.mk S = d → IsTranscendenceBasis k (Subtype.val : S → F) →
      let R := Algebra.adjoin k S
      ∀ (b : F), IsIntegral R b →
      let C := Algebra.adjoin R ({b} : Set F)
      let A := C.restrictScalars k
      let z : C := ⟨b,Algebra.self_mem_adjoin_singleton R b⟩
      IsFractionRing A F → ∀ (q : Ideal A) [q.IsPrime],
      Polynomial.aeval z (minpoly R b).derivative ∈ q →
      ¬ IsRegularLocalRing (Localization.AtPrime q) →
      ∃ (X : Scheme) (f : X ⟶ Spec (.of A)) (_ : IsIntegral X) (_ : IsProper f)
        (e : X.functionField ≃+* F),
        CategoryStruct.comp
          (CategoryStruct.comp (Spec.map (CommRingCat.ofHom e.toRingHom))
            (X.fromSpecStalk (genericPoint X))) f = Spec.map (CommRingCat.ofHom A.val.toRingHom) ∧
        ∀ x : X, f x = (⟨q,inferInstance⟩ : PrimeSpectrum A) →
          IsRegularLocalRing (X.presheaf.stalk x)) : V.HasLocalUniformization k := by
  classical
  obtain ⟨S,b,fin,card,basis,_,_,hi,_,_,_,eqB,hA,ft,fr⟩ := centered_monic_model k F V hk d hd
  let _ := fin.fintype
  let R := Algebra.adjoin k S
  let C := Algebra.adjoin R ({b}:Set F)
  let B := C.restrictScalars k
  have he : B = Algebra.adjoin k (insert b S) := eqB
  have hB : ∀ a : B, (a:F) ∈ V := by rw [he]; exact hA
  let bft : Algebra.FiniteType k B := by rw [he]; exact ft
  let bfr : IsFractionRing B F := by rw [he]; exact fr
  let q := V.centerOn B hB
  by_cases reg : IsRegularLocalRing (Localization.AtPrime q)
  · exact ⟨B,hB,bft,bfr,reg⟩
  let : IsRegularRing R := by
    change IsRegularRing (Algebra.adjoin k S)
    rw [← Subtype.range_coe (s:=S)]
    exact IsRegularRing.of_ringEquiv basis.1.aevalEquiv.toRingEquiv
  let : IsIntegrallyClosed R := by
    change IsIntegrallyClosed (Algebra.adjoin k S)
    rw [← Subtype.range_coe (s:=S)]
    exact IsIntegrallyClosed.of_equiv basis.1.aevalEquiv.toRingEquiv
  let z : C := ⟨b,Algebra.self_mem_adjoin_singleton R b⟩
  let v : C := Polynomial.aeval z (minpoly R b).derivative
  have ram : v ∈ q := by
    by_contra outside
    have hge : ¬ V.valuation (v:F) < 1 := fun h => outside ((V.mem_centerOn_iff B hB v).mpr h)
    have hu := ((V.valuation_le_one_iff _).mpr (hB v)).antisymm (le_of_not_gt hge)
    have eqv : (v:F) = Polynomial.aeval b (minpoly R b).derivative :=
      (Polynomial.aeval_algHom_apply C.val z _).symm
    rw [eqv] at hu
    exact reg (regular_center_of_derivative_unit V R b hi hB hu)
  obtain ⟨X,f,_,_,e,hover,regular⟩ := resolve S fin card basis b hi bfr q ram reg
  obtain ⟨A,ha,_,fta,fra,rga⟩ := of_regular_fiber B X f e hover V hB regular
  exact ⟨A,ha,fta,fra,rga⟩
theorem main : H1 → H2 → OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1.H1 := by
  intro surface threefold k F _ _ _ _ _ V _ _ hres hdim
  have hk (c : k) : algebraMap k F c ∈ V := by
    rw [IsScalarTower.algebraMap_apply k V F]
    exact (algebraMap k V c).property
  have lo : 1 < Algebra.trdeg k F := (le_add_self : (1 : Cardinal) ≤ Algebra.trdeg k (IsLocalRing.ResidueField V) + 1).trans_lt hres
  by_cases h : Algebra.trdeg k F ≤ 2
  · have hd := h.antisymm (Cardinal.two_le_iff_one_lt.mpr lo)
    exact uniformize_ramified k F V hk 2 hd (surface k F)
  · have low : (2 : Cardinal) + 1 ≤ Algebra.trdeg k F :=
      (Cardinal.natCast_add_one_le_iff (n := 2)).mpr (lt_of_not_ge h)
    rw [show (2 : Cardinal) + 1 = 3 by norm_num] at low
    have hd := hdim.antisymm low
    exact uniformize_ramified k F V hk 3 hd (threefold k F)


end OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H1_R1
