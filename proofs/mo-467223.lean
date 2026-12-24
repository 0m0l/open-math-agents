import OMAStatements.S_mo_467223

/-!
The singular subdivision and excision arguments follow PoincareLib
(LehengChen/PoincareConjecture, 60de1a94ca7038d04ed123b490a3229f8aa5fa75).
Copyright (c) 2026 The PoincareLib contributors. Licensed under Apache-2.0.

In the product with a sphere, excision identifies the kernel of projection on
homology with the corresponding kernel for the equator, shifted by one degree.
For the limit, the two shifted binomial distributions concentrate at opposite points.
-/

noncomputable section

/-!
# Actual rational relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/

section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace OMA.Mo467223

abbrev rationalCoefficient : ModuleCat.{u} ℚ :=
  ModuleCat.of ℚ (ULift.{u} ℚ)

abbrev rationalChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℚ) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
    rationalCoefficient

abbrev rationalChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} ℚ) Nat :=
  rationalChainsFunctor.obj (TopCat.of X)

abbrev rationalHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} ℚ :=
  (rationalChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def rationalSubspaceChains (A : Set X) : rationalChains A ⟶ rationalChains X :=
  rationalChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem rationalSubspaceChains_mono (A : Set X) : Mono (rationalSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (rationalChainsFunctor.map i)
  infer_instance

abbrev rationalRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} ℚ) Nat :=
  cokernel (rationalSubspaceChains A)

abbrev rationalRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} ℚ :=
  (rationalRelativeChains A).homology n

abbrev rationalRelativeProjection (A : Set X) :
    rationalChains X ⟶ rationalRelativeChains A :=
  cokernel.π (rationalSubspaceChains A)

abbrev rationalToRelativeHomology (A : Set X) (n : Nat) :
    rationalHomology X n ⟶ rationalRelativeHomology A n :=
  HomologicalComplex.homologyMap (rationalRelativeProjection A) n

def rationalRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : rationalRelativeChains A ⟶ rationalRelativeChains B :=
  cokernel.map (rationalSubspaceChains A) (rationalSubspaceChains B)
    (rationalChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (rationalChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [rationalSubspaceChains, ← Functor.map_comp]
      rfl)

theorem rationalRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (rationalRelativeProjection A ) ( rationalRelativeMap f hf)) =
      (CategoryStruct.comp (rationalChainsFunctor.map (TopCat.ofHom f) ) ( rationalRelativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev rationalPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℚ) Nat) :=
  ShortComplex.cokernelSequence (rationalSubspaceChains A)

theorem rationalPairSequence_shortExact (A : Set X) :
    (rationalPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (rationalSubspaceChains A)
  mono_f := rationalSubspaceChains_mono A

end OMA.Mo467223
end

end

noncomputable section

/-!
# Coordinates of actual rational singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/

section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace OMA.Mo467223

abbrev rationalSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def rationalSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(rationalSimplex n, rationalSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def rationalSingularGenerator {n : Nat} (s : C(rationalSimplex n, X)) :
    rationalCoefficient.{u} ⟶ (rationalChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def rationalChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (rationalChains X).X n ≃ₗ[ℚ]
      (C(rationalSimplex n, X) →₀ ULift.{u} ℚ) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan rationalCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ (ULift.{u} ℚ) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem rationalChainCoordinates_generator {n : Nat}
    (s : C(rationalSimplex n, X)) (a : ULift.{u} ℚ) :
    rationalChainCoordinates X n (rationalSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan rationalCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ (ULift.{u} ℚ) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan rationalCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit ℚ (ULift.{u} ℚ) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (rationalSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := ℚ) (M := ULift.{u} ℚ) E
    (e.hom (rationalSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem rationalSingularGenerator_boundary {n : Nat}
    (s : C(rationalSimplex (n + 1), X)) :
    (CategoryStruct.comp (rationalSingularGenerator s ) ( (rationalChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : ℚ) ^ i.val) •
        rationalSingularGenerator (s.comp (rationalSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex rationalCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : ℚ) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (rationalSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  simp only [← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : ℚ) ^ i.val) • S.ιChainComplex (R := rationalCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (rationalSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem rationalSingularGenerator_map {n : Nat}
    (s : C(rationalSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (rationalSingularGenerator s ) (
      (rationalChainsFunctor.map (TopCat.ofHom f)).f n)) =
        rationalSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) rationalCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem rational_subspace_range_iff (A : Set X) (n : Nat)
    (c : (rationalChains X).X n) :
    c ∈ LinearMap.range ((rationalSubspaceChains A).f n).hom ↔
      ∀ s ∈ (rationalChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(rationalSimplex n, A) → C(rationalSimplex n, X) := fun s => v.comp s
  let i := (rationalSubspaceChains A).f n
  let EA := rationalChainCoordinates A n
  let EX := rationalChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(rationalSimplex n, X) => k z) h
  have hgen (s : C(rationalSimplex n, A)) :
      (CategoryStruct.comp (rationalSingularGenerator s ) ( i)) = rationalSingularGenerator (f s) :=
    rationalSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} ℚ) ℚ f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = rationalSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (rationalChainCoordinates_generator s a).symm
    have hg : i (rationalSingularGenerator s a) = rationalSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, rationalChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (rationalChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(rationalSimplex n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem rational_chain_finite_representation (n : Nat)
    (c : (rationalChains X).X n) :
    c = ∑ s ∈ (rationalChainCoordinates X n c).support,
      rationalSingularGenerator s (rationalChainCoordinates X n c s) := by
  apply (rationalChainCoordinates X n).injective
  simp only [map_sum]
  calc
    rationalChainCoordinates X n c =
        ∑ s ∈ (rationalChainCoordinates X n c).support,
          Finsupp.single s (rationalChainCoordinates X n c s) :=
      (Finsupp.sum_single (rationalChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (rationalChainCoordinates_generator s _).symm

end OMA.Mo467223
end

end

noncomputable section

/-!
# Small rational singular chains

Small chains are the rational span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.Mo467223

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def RationalSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(rationalSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def rationalSmallChains (U : I → Set X) (n : Nat) :
    Submodule ℚ ((rationalChains X).X n) :=
  Submodule.span ℚ (Set.range (fun s : {s : C(rationalSimplex n, X) //
    RationalSmallSimplex U s} => rationalSingularGenerator s.val (ULift.up 1)))

def rationalSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} ℚ) Nat := by
  have hpres (i j : Nat) (c : rationalSmallChains U i) :
      (rationalChains X).d i j c.val ∈ rationalSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : rationalSmallChains U (j + 1) ≤
          (rationalSmallChains U j).comap ((rationalChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (rationalChains X).d (j + 1) j
          (rationalSingularGenerator s.val (ULift.up 1)) ∈ rationalSmallChains U j
        let ev : (rationalCoefficient.{u} ⟶ (rationalChains X).X j) →ₗ[ℚ]
            (rationalChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have he := congrArg ev (rationalSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (rationalChains X).d (j + 1) j
          (rationalSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_smul]
        apply (rationalSmallChains U j).smul_mem _
        change rationalSingularGenerator (s.val.comp (rationalSimplexFace j k))
          (ULift.up 1) ∈ rationalSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (rationalSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨rationalSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(rationalChains X).shape i j hij]
      exact (rationalSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} ℚ := fun n =>
    letI : Module ℚ (rationalSmallChains U n) := (rationalSmallChains U n).module
    ModuleCat.of ℚ (rationalSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module ℚ (rationalSmallChains U i) := (rationalSmallChains U i).module
    letI : Module ℚ (rationalSmallChains U j) := (rationalSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (rationalSmallChains U j)
      (((rationalChains X).d i j).hom.domRestrict (rationalSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (rationalChains X).d i j c.val = 0
    rw [(rationalChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (rationalChains X).d j k ((rationalChains X).d i j c.val) = 0
    exact congrArg (fun f : (rationalChains X).X i ⟶ (rationalChains X).X k =>
      f c.val) ((rationalChains X).d_comp_d i j k)

def rationalSmallChainInclusion (U : I → Set X) :
    rationalSmallChainComplex U ⟶ rationalChains X where
  f n := by
    letI : Module ℚ (rationalSmallChains U n) := (rationalSmallChains U n).module
    exact ModuleCat.ofHom (rationalSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem rationalSmallChainInclusion_mono (U : I → Set X) :
    Mono (rationalSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end OMA.Mo467223
end

end

noncomputable section

/-!
# Support of rational singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.Mo467223

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem rationalChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (rationalChains X).X n) :
    rationalChainCoordinates Y n ((rationalChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (rationalChainCoordinates X n c) := by
  let EX := rationalChainCoordinates X n
  let EY := rationalChainCoordinates Y n
  let q := (rationalChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} ℚ) ℚ (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = rationalSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (rationalChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (rationalSingularGenerator s a) = rationalSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (rationalSingularGenerator_map s f)
    rw [hq, rationalChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem rationalSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(rationalSimplex n, X)) (hs : RationalSmallSimplex U s)
    (a : ULift.{u} ℚ) : rationalSingularGenerator s a ∈ rationalSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by
    apply ULift.ext
    simp
  rw [ha, map_smul]
  apply (rationalSmallChains U n).smul_mem _
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem rationalSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (rationalChains X).X n)
    (hc : ∀ s ∈ (rationalChainCoordinates X n c).support, RationalSmallSimplex U s) :
    c ∈ rationalSmallChains U n := by
  rw [rational_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact rationalSingularGenerator_mem_small U s (hc s hs) _

theorem rationalSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : rationalSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply rationalSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem rationalSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (rationalSmallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((rationalSmallChainInclusion U).f n) := by
    let : Mono ((rationalSmallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((rationalSmallChainInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [rationalSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem rationalSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((rationalSubspaceChains A).f n).hom ≤ rationalSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply rationalSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := rationalChainCoordinates_map v n c
  change rationalChainCoordinates X n ((rationalSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem rationalSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(rationalSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} ℚ) :
    rationalSingularGenerator s a ∈ LinearMap.range ((rationalSubspaceChains A).f n).hom := by
  classical
  apply (rational_subspace_range_iff A n _).mpr
  rw [rationalChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem rationalSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (rationalChains B).X n) :
    (rationalSubspaceChains B).f n c ∈ LinearMap.range ((rationalSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((rationalSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(rationalSimplex n, B) → C(rationalSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(rationalSimplex n, X) => q z) h
  rw [rational_subspace_range_iff, rational_subspace_range_iff]
  have hcoord := rationalChainCoordinates_map v n c
  change rationalChainCoordinates X n ((rationalSubspaceChains B).f n c) =
    Finsupp.mapDomain g (rationalChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (rationalChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (rationalChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem rationalSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    rationalSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((rationalSubspaceChains A).f n).hom ⊔
        LinearMap.range ((rationalSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (rationalSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (rationalSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact rationalSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact rationalSubspaceChains_range_le_small _ B false (fun _ h => h) n

end OMA.Mo467223
end

end

noncomputable section

/-!
# Rational chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/

section
open scoped BigOperators

universe u v w

namespace OMA.Mo467223

abbrev rationalOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ ℚ

def rationalOrderedBoundary (V : Type u) (k : Nat) :
    rationalOrderedChains V (k + 1) →ₗ[ℚ] rationalOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : ℚ) ^ i.val) •
    Finsupp.lmapDomain ℚ ℚ (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def rationalOrderedCone {V : Type u} (k : Nat) (b : V) :
    rationalOrderedChains V k →ₗ[ℚ] rationalOrderedChains V (k + 1) :=
  Finsupp.lmapDomain ℚ ℚ
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def rationalOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    rationalOrderedChains V k →ₗ[ℚ] rationalOrderedChains W k :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Fin k → V => f ∘ v)

theorem rationalOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : ℚ) :
    rationalOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : ℚ) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [rationalOrderedBoundary, Finsupp.lmapDomain_apply]

theorem rationalOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : ℚ) :
    rationalOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [rationalOrderedCone, Finsupp.lmapDomain_apply]

theorem rationalOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : ℚ) :
    rationalOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [rationalOrderedMap, Finsupp.lmapDomain_apply]

theorem rationalOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : rationalOrderedChains V 0) :
    rationalOrderedBoundary V 0 (rationalOrderedCone 0 b c) = c := by
  have h : (rationalOrderedBoundary V 0).comp (rationalOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change rationalOrderedBoundary V 0 (rationalOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [rationalOrderedCone_single, rationalOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem rationalOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : rationalOrderedChains V (k + 1)) :
    rationalOrderedBoundary V (k + 1) (rationalOrderedCone (k + 1) b c) =
      c - rationalOrderedCone k b (rationalOrderedBoundary V k c) := by
  have h : (rationalOrderedBoundary V (k + 1)).comp (rationalOrderedCone (k + 1) b) =
      LinearMap.id - (rationalOrderedCone k b).comp (rationalOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change rationalOrderedBoundary V (k + 1)
        (rationalOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - rationalOrderedCone k b
        (rationalOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [rationalOrderedCone_single, rationalOrderedBoundary_single,
      rationalOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, rationalOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem rationalOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : rationalOrderedChains V (k + 2)) :
    rationalOrderedBoundary V k (rationalOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (rationalOrderedBoundary V 0).comp (rationalOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change rationalOrderedBoundary V 0
          (rationalOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            rationalOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [rationalOrderedCone_single, Fin.cons_self_tail]
        rw [hv, rationalOrderedBoundary_cone_succ, map_sub,
          rationalOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (rationalOrderedBoundary V (k + 1)).comp
          (rationalOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change rationalOrderedBoundary V (k + 1)
          (rationalOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            rationalOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [rationalOrderedCone_single, Fin.cons_self_tail]
        rw [hv, rationalOrderedBoundary_cone_succ, map_sub,
          rationalOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem rationalOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : rationalOrderedChains V (k + 1)) :
    rationalOrderedMap k f (rationalOrderedBoundary V k c) =
      rationalOrderedBoundary W k (rationalOrderedMap (k + 1) f c) := by
  have h : (rationalOrderedMap k f).comp (rationalOrderedBoundary V k) =
      (rationalOrderedBoundary W k).comp (rationalOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change rationalOrderedMap k f (rationalOrderedBoundary V k (Finsupp.single v a)) =
      rationalOrderedBoundary W k (rationalOrderedMap (k + 1) f (Finsupp.single v a))
    rw [rationalOrderedBoundary_single, map_sum, rationalOrderedMap_single,
      rationalOrderedBoundary_single]
    simp only [map_smul, rationalOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem rationalOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : rationalOrderedChains V k) :
    rationalOrderedMap (k + 1) f (rationalOrderedCone k b c) =
      rationalOrderedCone k (f b) (rationalOrderedMap k f c) := by
  have h : (rationalOrderedMap (k + 1) f).comp (rationalOrderedCone k b) =
      (rationalOrderedCone k (f b)).comp (rationalOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change rationalOrderedMap (k + 1) f (rationalOrderedCone k b (Finsupp.single v a)) =
      rationalOrderedCone k (f b) (rationalOrderedMap k f (Finsupp.single v a))
    rw [rationalOrderedCone_single, rationalOrderedMap_single,
      rationalOrderedMap_single, rationalOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end OMA.Mo467223
end

end

noncomputable section

/-!
# Subdivision and prism on ordered rational chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/

section
open scoped BigOperators

universe u v

namespace OMA.Mo467223

def rationalOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    rationalOrderedChains V k →ₗ[ℚ] rationalOrderedChains V k :=
  Nat.rec (motive := fun k => rationalOrderedChains V k →ₗ[ℚ] rationalOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum ℚ (fun v : Fin (k + 1) → V =>
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
        (rationalOrderedCone k (b k v)
          (S (rationalOrderedBoundary V k (Finsupp.single v 1)))))) k

def rationalOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    rationalOrderedChains V k →ₗ[ℚ] rationalOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      rationalOrderedChains V k →ₗ[ℚ] rationalOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum ℚ (fun v : Fin (k + 1) → V =>
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight
        (rationalOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            rationalOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (rationalOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem rationalOrderedSubdivision_zero :
    rationalOrderedSubdivision b 0 = LinearMap.id := rfl

theorem rationalOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    rationalOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      rationalOrderedCone k (b k v)
        (rationalOrderedSubdivision b k
          (rationalOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [rationalOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem rationalOrderedPrism_zero : rationalOrderedPrism b 0 = 0 := rfl

theorem rationalOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    rationalOrderedPrism b (k + 1) (Finsupp.single v 1) =
      rationalOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          rationalOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          rationalOrderedPrism b k
            (rationalOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [rationalOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem rationalOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    rationalOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change rationalOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [rationalOrderedSubdivision_single_succ, rationalOrderedSubdivision_zero]
  change rationalOrderedCone 0 (b 0 v)
    (rationalOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [rationalOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, rationalOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : ℚ))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem rationalOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    rationalOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change rationalOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [rationalOrderedPrism_single_succ, rationalOrderedSubdivision_one b hb,
    rationalOrderedPrism_zero]
  simp

theorem rationalOrderedSubdivision_boundary (k : Nat)
    (c : rationalOrderedChains V (k + 1)) :
    rationalOrderedBoundary V k (rationalOrderedSubdivision b (k + 1) c) =
      rationalOrderedSubdivision b k (rationalOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (rationalOrderedBoundary V 0).comp (rationalOrderedSubdivision b 1) =
          (rationalOrderedSubdivision b 0).comp (rationalOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change rationalOrderedBoundary V 0
          (rationalOrderedSubdivision b 1 (Finsupp.single v 1)) =
            rationalOrderedSubdivision b 0
              (rationalOrderedBoundary V 0 (Finsupp.single v 1))
        rw [rationalOrderedSubdivision_single_succ, rationalOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (rationalOrderedBoundary V (k + 1)).comp
          (rationalOrderedSubdivision b (k + 2)) =
          (rationalOrderedSubdivision b (k + 1)).comp
            (rationalOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change rationalOrderedBoundary V (k + 1)
          (rationalOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            rationalOrderedSubdivision b (k + 1)
              (rationalOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [rationalOrderedSubdivision_single_succ, rationalOrderedBoundary_cone_succ,
          ih, rationalOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem rationalOrderedPrism_boundary (k : Nat)
    (c : rationalOrderedChains V (k + 1)) :
    rationalOrderedBoundary V (k + 1) (rationalOrderedPrism b (k + 1) c) +
      rationalOrderedPrism b k (rationalOrderedBoundary V k c) =
        c - rationalOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (rationalOrderedBoundary V 1).comp (rationalOrderedPrism b 1) +
          (rationalOrderedPrism b 0).comp (rationalOrderedBoundary V 0) =
          LinearMap.id - rationalOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change rationalOrderedBoundary V 1
            (rationalOrderedPrism b 1 (Finsupp.single v 1)) +
          rationalOrderedPrism b 0 (rationalOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - rationalOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [rationalOrderedPrism_single_succ, rationalOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : rationalOrderedBoundary V 0
            (Finsupp.single v 1 - rationalOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, rationalOrderedSubdivision_boundary, rationalOrderedSubdivision_zero]
          exact sub_self _
        rw [rationalOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (rationalOrderedBoundary V (k + 2)).comp
          (rationalOrderedPrism b (k + 2)) +
          (rationalOrderedPrism b (k + 1)).comp (rationalOrderedBoundary V (k + 1)) =
          LinearMap.id - rationalOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change rationalOrderedBoundary V (k + 2)
            (rationalOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          rationalOrderedPrism b (k + 1)
            (rationalOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - rationalOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (rationalOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [rationalOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : rationalOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - rationalOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              rationalOrderedPrism b (k + 1)
                (rationalOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, rationalOrderedSubdivision_boundary, ht, sub_self]
        rw [rationalOrderedPrism_single_succ, rationalOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem rationalOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : rationalOrderedChains V k) :
    rationalOrderedMap k f (rationalOrderedSubdivision b k c) =
      rationalOrderedSubdivision bW k (rationalOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (rationalOrderedMap (k + 1) f).comp (rationalOrderedSubdivision b (k + 1)) =
          (rationalOrderedSubdivision bW (k + 1)).comp (rationalOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change rationalOrderedMap (k + 1) f
            (rationalOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          rationalOrderedSubdivision bW (k + 1)
            (rationalOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [rationalOrderedSubdivision_single_succ, rationalOrderedMap_cone, ih,
          rationalOrderedMap_boundary, rationalOrderedMap_single,
          rationalOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem rationalOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : rationalOrderedChains V k) :
    rationalOrderedMap (k + 1) f (rationalOrderedPrism b k c) =
      rationalOrderedPrism bW k (rationalOrderedMap k f c) := by
  induction k with
  | zero => simp only [rationalOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (rationalOrderedMap (k + 2) f).comp (rationalOrderedPrism b (k + 1)) =
          (rationalOrderedPrism bW (k + 1)).comp (rationalOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change rationalOrderedMap (k + 2) f
            (rationalOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          rationalOrderedPrism bW (k + 1)
            (rationalOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [rationalOrderedPrism_single_succ, rationalOrderedMap_cone,
          (rationalOrderedMap (k + 1) f).map_sub,
          (rationalOrderedMap (k + 1) f).map_sub,
          rationalOrderedMap_single, rationalOrderedSubdivision_map b bW f hb,
          ih, rationalOrderedMap_boundary, rationalOrderedMap_single,
          rationalOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem rationalOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : rationalOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (rationalOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (rationalOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [rationalOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • rationalOrderedCone k (b k v)
        (rationalOrderedSubdivision b k
          (rationalOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (rationalOrderedSubdivision b k
          (rationalOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end OMA.Mo467223
end

end

noncomputable section

/-!
# Geometry of rational simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/

section
open scoped BigOperators

namespace OMA.Mo467223

def rationalSimplexVertices (n : Nat) : Fin (n + 1) → rationalSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def rationalSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → rationalSimplex d) : rationalSimplex d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def rationalSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → rationalSimplex d) :
    C(rationalSimplex n, rationalSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem rationalSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → rationalSimplex d) :
    (rationalSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem rationalSimplexBarycenter_one (d : Nat) (v : Fin 1 → rationalSimplex d) :
    rationalSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [rationalSimplexBarycenter_val]

theorem rationalSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → rationalSimplex d) (x : rationalSimplex n) :
    (rationalSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem rationalSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → rationalSimplex d) (i : Fin (n + 1)) :
    rationalSimplexAffine v (rationalSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [rationalSimplexAffine, rationalSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem rationalSimplexAffine_vertices (n : Nat) :
    rationalSimplexAffine (rationalSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [rationalSimplexAffine, rationalSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem rationalSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → rationalSimplex d)
    (w : Fin (k + 1) → rationalSimplex n) :
    (rationalSimplexAffine v).comp (rationalSimplexAffine w) =
      rationalSimplexAffine (fun i => rationalSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, rationalSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem rationalSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → rationalSimplex d)
    (w : Fin (k + 1) → rationalSimplex n) :
    rationalSimplexAffine v (rationalSimplexBarycenter n k w) =
      rationalSimplexBarycenter d k (fun i => rationalSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [rationalSimplexAffine_apply, rationalSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem rationalSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → rationalSimplex d) (i : Fin (n + 2)) :
    (rationalSimplexAffine v).comp (rationalSimplexFace n i) =
      rationalSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, rationalSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem rationalSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → rationalSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : rationalSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (rationalSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (rationalSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [rationalSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (rationalSimplexBarycenter d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (rationalSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (rationalSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem rationalSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → rationalSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : rationalSimplex n) : dist (rationalSimplexAffine v x)
      (rationalSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : rationalSimplex n) :
      (rationalSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [rationalSimplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem rationalSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → rationalSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → rationalSimplex d)
    (hw : w ∈ (rationalOrderedSubdivision (rationalSimplexBarycenter d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [rationalOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → rationalSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => rationalSimplex d)
            (rationalSimplexBarycenter d (n + 1) v) t)
        (rationalOrderedSubdivision (rationalSimplexBarycenter d) (n + 1)
          (rationalOrderedBoundary (rationalSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [rationalOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (rationalSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → rationalSimplex d)
          (hu : Set.range u ⊆ A) : rationalSimplexBarycenter d m u ∈ A := by
        change (rationalSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [rationalSimplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : ℚ)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        rationalOrderedSubdivision_support (rationalSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (rationalSimplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        rationalSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem rationalSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → rationalSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → rationalSimplex d)
    (hw : w ∈ (((rationalOrderedSubdivision (rationalSimplexBarycenter d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((rationalOrderedSubdivision (rationalSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • rationalOrderedCone n
        (rationalSimplexBarycenter d n u)
        (rationalOrderedSubdivision (rationalSimplexBarycenter d) n
          (rationalOrderedBoundary (rationalSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (rationalOrderedSubdivision (rationalSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [rationalOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := rationalSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end OMA.Mo467223
end

end

noncomputable section

/-!
# Realization of ordered tuples in actual rational singular chains

Each tuple realizes as its affine singular simplex. Linear extension over ℚ
preserves boundaries, affine changes of model and small support.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.Mo467223

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def rationalTupleRealization (d n : Nat) (s : C(rationalSimplex d, X)) :
    rationalOrderedChains (rationalSimplex d) (n + 1) →ₗ[ℚ]
      (rationalChains X).X n :=
  letI : MulAction ℚ ((rationalChains X).X n) :=
    ((rationalChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (rationalChains X).X n) ℚ
    (fun v : Fin (n + 1) → rationalSimplex d =>
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (M := (rationalChains X).X n)
        (rationalSingularGenerator (s.comp (rationalSimplexAffine v)) (ULift.up 1)))

theorem rationalTupleRealization_single (d n : Nat)
    (s : C(rationalSimplex d, X))
    (v : Fin (n + 1) → rationalSimplex d) (a : ℚ) :
    rationalTupleRealization d n s (Finsupp.single v a) =
      a • rationalSingularGenerator (s.comp (rationalSimplexAffine v)) (ULift.up 1) := by
  simp only [rationalTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]

theorem rationalTupleRealization_boundary (d n : Nat)
    (s : C(rationalSimplex d, X))
    (c : rationalOrderedChains (rationalSimplex d) (n + 2)) :
    (rationalChains X).d (n + 1) n (rationalTupleRealization d (n + 1) s c) =
      rationalTupleRealization d n s
        (rationalOrderedBoundary (rationalSimplex d) (n + 1) c) := by
  have h : ((rationalChains X).d (n + 1) n).hom.comp
        (rationalTupleRealization d (n + 1) s) =
      (rationalTupleRealization d n s).comp
        (rationalOrderedBoundary (rationalSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (rationalChains X).d (n + 1) n
        (rationalTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      rationalTupleRealization d n s
        (rationalOrderedBoundary (rationalSimplex d) (n + 1) (Finsupp.single v 1))
    rw [rationalTupleRealization_single, one_smul,
      rationalOrderedBoundary_single, map_sum]
    simp only [map_smul, rationalTupleRealization_single, one_smul]
    let ev : (rationalCoefficient.{u} ⟶ (rationalChains X).X n) →ₗ[ℚ]
        (rationalChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hg := congrArg ev
      (rationalSingularGenerator_boundary (s.comp (rationalSimplexAffine v)))
    rw [map_sum] at hg
    change (rationalChains X).d (n + 1) n
      (rationalSingularGenerator (s.comp (rationalSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    apply congrArg (fun x : (rationalChains X).X n => ((-1 : ℚ) ^ i.val) • x)
    change rationalSingularGenerator
        (s.comp ((rationalSimplexAffine v).comp (rationalSimplexFace n i)))
          (ULift.up 1) =
      rationalSingularGenerator (s.comp (rationalSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [rationalSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem rationalTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → rationalSimplex e) (s : C(rationalSimplex e, X))
    (c : rationalOrderedChains (rationalSimplex d) (n + 1)) :
    rationalTupleRealization d n (s.comp (rationalSimplexAffine v)) c =
      rationalTupleRealization e n s
        (rationalOrderedMap (n + 1) (rationalSimplexAffine v) c) := by
  have h : rationalTupleRealization d n (s.comp (rationalSimplexAffine v)) =
      (rationalTupleRealization e n s).comp
        (rationalOrderedMap (n + 1) (rationalSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change rationalTupleRealization d n (s.comp (rationalSimplexAffine v))
        (Finsupp.single w a) =
      rationalTupleRealization e n s
        (rationalOrderedMap (n + 1) (rationalSimplexAffine v) (Finsupp.single w a))
    rw [rationalOrderedMap_single, rationalTupleRealization_single,
      rationalTupleRealization_single]
    apply congrArg (fun x : (rationalChains X).X n => a • x)
    change rationalSingularGenerator
        (s.comp ((rationalSimplexAffine v).comp (rationalSimplexAffine w)))
          (ULift.up 1) =
      rationalSingularGenerator
        (s.comp (rationalSimplexAffine ((rationalSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [rationalSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem rationalTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(rationalSimplex d, X)) (hs : RationalSmallSimplex U s)
    (c : rationalOrderedChains (rationalSimplex d) (n + 1)) :
    rationalTupleRealization d n s c ∈ rationalSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → rationalSimplex d) (a : ℚ) :
      rationalTupleRealization d n s (Finsupp.single v a) ∈
        rationalSmallChains U n := by
    rw [rationalTupleRealization_single]
    apply (rationalSmallChains U n).smul_mem _
    apply Submodule.subset_span
    refine ⟨⟨s.comp (rationalSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨rationalSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change rationalTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ rationalSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end OMA.Mo467223
end

end

noncomputable section

/-!
# Barycentric subdivision of actual rational singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/

section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace OMA.Mo467223

def rationalBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    rationalChains X ⟶ rationalChains X := by
  classical
  let R (n : Nat) (s : C(rationalSimplex n, X)) :=
    rationalTupleRealization n n s
      (rationalOrderedSubdivision (rationalSimplexBarycenter n) (n + 1)
        (Finsupp.single (rationalSimplexVertices n) 1))
  let F (n : Nat) : (rationalChains X).X n ⟶ (rationalChains X).X n :=
    letI : MulAction ℚ ((rationalChains X).X n) :=
      ((rationalChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (rationalChains X).X n) ℚ
        (fun s : C(rationalSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
            (M := (rationalChains X).X n) (R n s))).comp
        (rationalChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(rationalSimplex n, X)) (a : ULift.{u} ℚ) :
      F n (rationalSingularGenerator s a) = a.down • R n s := by
    let : MulAction ℚ ((rationalChains X).X n) :=
      ((rationalChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (rationalChains X).X n) ℚ
      (fun t : C(rationalSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
          (M := (rationalChains X).X n) (R n t)))
      (rationalChainCoordinates X n (rationalSingularGenerator s a)) = _
    rw [rationalChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hface (n : Nat) (s : C(rationalSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (rationalSimplexFace n i)) =
        rationalTupleRealization (n + 1) n s
          (rationalOrderedSubdivision (rationalSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (rationalSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := rationalSimplexVertices (n + 1) ∘ i.succAbove
    have hw : rationalSimplexAffine w = rationalSimplexFace n i := by
      simpa only [w, rationalSimplexAffine_vertices, ContinuousMap.id_comp] using
        (rationalSimplexAffine_face (rationalSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → rationalSimplex n) :
        rationalSimplexAffine w (rationalSimplexBarycenter n k v) =
          rationalSimplexBarycenter (n + 1) k (rationalSimplexAffine w ∘ v) :=
      rationalSimplexAffine_barycenter w v
    have hvertex : rationalSimplexAffine w ∘ rationalSimplexVertices n = w := by
      funext j
      exact rationalSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, rationalTupleRealization_affine,
      rationalOrderedSubdivision_map (rationalSimplexBarycenter n)
        (rationalSimplexBarycenter (n + 1)) (rationalSimplexAffine w) hb,
      rationalOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(rationalSimplex (n + 1), X)) :
      (rationalChains X).d (n + 1) n
          (F (n + 1) (rationalSingularGenerator s (ULift.up 1))) =
        F n ((rationalChains X).d (n + 1) n
          (rationalSingularGenerator s (ULift.up 1))) := by
    let ev : (rationalCoefficient.{u} ⟶ (rationalChains X).X n) →ₗ[ℚ]
        (rationalChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hd := congrArg ev (rationalSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (rationalChains X).d (n + 1) n
      (rationalSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [rationalTupleRealization_boundary, rationalOrderedSubdivision_boundary,
      rationalOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul]
    have hFi : F n (ev (rationalSingularGenerator (s.comp (rationalSimplexFace n i)))) =
        R n (s.comp (rationalSimplexFace n i)) := by
      change F n (rationalSingularGenerator (s.comp (rationalSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_smul ℚ _)
    exact congrArg (fun c : (rationalChains X).X n => ((-1 : ℚ) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (rationalSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (rationalChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (rationalSingularGenerator s ) ( ((CategoryStruct.comp ((rationalChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by
    apply ULift.ext
    simp
  change (rationalChains X).d (j + 1) j (F (j + 1) (rationalSingularGenerator s a)) =
    F j ((rationalChains X).d (j + 1) j (rationalSingularGenerator s a))
  rw [ha]
  simp only [map_smul]
  exact congrArg (fun c : (rationalChains X).X j => a.down • c) (hunit j s)

def rationalSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (rationalChains X)) (rationalBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(rationalSimplex n, X)) :=
    rationalTupleRealization n (n + 1) s
      (rationalOrderedPrism (rationalSimplexBarycenter n) (n + 1)
        (Finsupp.single (rationalSimplexVertices n) 1))
  let T (n : Nat) : (rationalChains X).X n ⟶ (rationalChains X).X (n + 1) :=
    letI : MulAction ℚ ((rationalChains X).X (n + 1)) :=
      ((rationalChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (rationalChains X).X (n + 1)) ℚ
        (fun s : C(rationalSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
            (M := (rationalChains X).X (n + 1)) (R n s))).comp
        (rationalChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (rationalChains X).X i ⟶ (rationalChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (rationalChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(rationalSimplex n, X)) (a : ULift.{u} ℚ) :
      T n (rationalSingularGenerator s a) = a.down • R n s := by
    let : MulAction ℚ ((rationalChains X).X (n + 1)) :=
      ((rationalChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (rationalChains X).X (n + 1)) ℚ
      (fun t : C(rationalSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
          (M := (rationalChains X).X (n + 1)) (R n t)))
      (rationalChainCoordinates X n (rationalSingularGenerator s a)) = _
    rw [rationalChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hS (n : Nat) (s : C(rationalSimplex n, X)) :
      (rationalBarycentricSubdivision X).f n (rationalSingularGenerator s (ULift.up 1)) =
        rationalTupleRealization n n s
          (rationalOrderedSubdivision (rationalSimplexBarycenter n) (n + 1)
            (Finsupp.single (rationalSimplexVertices n) 1)) := by
    let Q (t : C(rationalSimplex n, X)) :=
      rationalTupleRealization n n t
        (rationalOrderedSubdivision (rationalSimplexBarycenter n) (n + 1)
          (Finsupp.single (rationalSimplexVertices n) 1))
    let : MulAction ℚ ((rationalChains X).X n) :=
      ((rationalChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (rationalChains X).X n) ℚ
      (fun t : C(rationalSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
          (M := (rationalChains X).X n) (Q t)))
      (rationalChainCoordinates X n (rationalSingularGenerator s (ULift.up 1))) = Q s
    rw [rationalChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact one_smul ℚ _
  have hface (n : Nat) (s : C(rationalSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (rationalSimplexFace n i)) =
        rationalTupleRealization (n + 1) (n + 1) s
          (rationalOrderedPrism (rationalSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (rationalSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := rationalSimplexVertices (n + 1) ∘ i.succAbove
    have hw : rationalSimplexAffine w = rationalSimplexFace n i := by
      simpa only [w, rationalSimplexAffine_vertices, ContinuousMap.id_comp] using
        (rationalSimplexAffine_face (rationalSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → rationalSimplex n) :
        rationalSimplexAffine w (rationalSimplexBarycenter n k v) =
          rationalSimplexBarycenter (n + 1) k (rationalSimplexAffine w ∘ v) :=
      rationalSimplexAffine_barycenter w v
    have hvertex : rationalSimplexAffine w ∘ rationalSimplexVertices n = w := by
      funext j
      exact rationalSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, rationalTupleRealization_affine,
      rationalOrderedPrism_map (rationalSimplexBarycenter n)
        (rationalSimplexBarycenter (n + 1)) (rationalSimplexAffine w) hb,
      rationalOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(rationalSimplex n, X)) :
      rationalSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (rationalBarycentricSubdivision X).f n)
          (rationalSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (rationalSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [rationalOrderedPrism_one _ (rationalSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_smul ℚ _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change rationalSingularGenerator s (ULift.up 1) =
          0 + (rationalChains X).d 1 0 (T 0 (rationalSingularGenerator s (ULift.up 1))) +
            (rationalBarycentricSubdivision X).f 0 (rationalSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [rationalOrderedSubdivision_one _ (rationalSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, rationalTupleRealization_single,
          one_smul, rationalSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (rationalCoefficient.{u} ⟶ (rationalChains X).X n) →ₗ[ℚ]
            (rationalChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hd := congrArg ev (rationalSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (rationalChains X).d (n + 1) n
          (rationalSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((rationalChains X).d (n + 1) n
            (rationalSingularGenerator s (ULift.up 1))) =
          rationalTupleRealization (n + 1) (n + 1) s
            (rationalOrderedPrism (rationalSimplexBarycenter (n + 1)) (n + 1)
              (rationalOrderedBoundary (rationalSimplex (n + 1)) (n + 1)
                (Finsupp.single (rationalSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, rationalOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_smul]
          have hTi : T n (ev (rationalSingularGenerator (s.comp (rationalSimplexFace n i)))) =
              R n (s.comp (rationalSimplexFace n i)) := by
            change T n
              (rationalSingularGenerator (s.comp (rationalSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_smul ℚ _)
          exact congrArg (fun c : (rationalChains X).X (n + 1) =>
            ((-1 : ℚ) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (rationalTupleRealization (n + 1) (n + 1) s)
          (rationalOrderedPrism_boundary (rationalSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (rationalSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, rationalTupleRealization_single, one_smul,
          rationalSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change rationalSingularGenerator s (ULift.up 1) =
          T n ((rationalChains X).d (n + 1) n (rationalSingularGenerator s (ULift.up 1))) +
            (rationalChains X).d (n + 2) (n + 1)
              (T (n + 1) (rationalSingularGenerator s (ULift.up 1))) +
            (rationalBarycentricSubdivision X).f (n + 1)
              (rationalSingularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [rationalTupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (rationalSingularGenerator s ) ( 𝟙 ((rationalChains X).X n))) =
      (CategoryStruct.comp (rationalSingularGenerator s ) (
        (dNext n P + prevD n P + (rationalBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by
      apply ULift.ext
      simp
    change rationalSingularGenerator s a =
      (dNext n P + prevD n P + (rationalBarycentricSubdivision X).f n)
        (rationalSingularGenerator s a)
    rw [ha]
    simp only [map_smul]
    exact congrArg (fun c : (rationalChains X).X n => a.down • c) (hunit n s)

def rationalSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    rationalChains X ⟶ rationalChains X :=
  let S : CategoryTheory.End (rationalChains X) :=
    CategoryTheory.End.of (rationalBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def rationalIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (rationalChains X)) (rationalSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (rationalChains X) :=
    CategoryTheory.End.of (rationalBarycentricSubdivision X)
  let T := rationalSubdivisionPrism X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((rationalChains X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem rationalSubdivision_small (U : I → Set X) (n : Nat)
    (c : (rationalChains X).X n) (hc : c ∈ rationalSmallChains U n) :
    (rationalBarycentricSubdivision X).f n c ∈ rationalSmallChains U n := by
  have hle : rationalSmallChains U n ≤
      (rationalSmallChains U n).comap ((rationalBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (rationalBarycentricSubdivision X).f n
      (rationalSingularGenerator s.val (ULift.up 1)) ∈ rationalSmallChains U n
    have hS : (rationalBarycentricSubdivision X).f n
        (rationalSingularGenerator s.val (ULift.up 1)) =
      rationalTupleRealization n n s.val
        (rationalOrderedSubdivision (rationalSimplexBarycenter n) (n + 1)
          (Finsupp.single (rationalSimplexVertices n) 1)) := by
      let Q (t : C(rationalSimplex n, X)) :=
        rationalTupleRealization n n t
          (rationalOrderedSubdivision (rationalSimplexBarycenter n) (n + 1)
            (Finsupp.single (rationalSimplexVertices n) 1))
      let : MulAction ℚ ((rationalChains X).X n) :=
        ((rationalChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (rationalChains X).X n) ℚ
        (fun t : C(rationalSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
            (M := (rationalChains X).X n) (Q t)))
        (rationalChainCoordinates X n (rationalSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [rationalChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact one_smul ℚ _
    rw [hS]
    exact rationalTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem rationalIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (rationalChains X).X i) (hc : c ∈ rationalSmallChains U i) :
    (rationalIteratedSubdivisionPrism X k).hom i j c ∈ rationalSmallChains U j := by
  let S : CategoryTheory.End (rationalChains X) :=
    CategoryTheory.End.of (rationalBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (rationalChains X).X n)
      (hc : c ∈ rationalSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ rationalSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact rationalSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (rationalChains X).X a)
      (hc : c ∈ rationalSmallChains U a) :
      (rationalSubdivisionPrism X).hom a b c ∈ rationalSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : rationalSmallChains U a ≤ (rationalSmallChains U (a + 1)).comap
          ((rationalSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (rationalSubdivisionPrism X).hom a (a + 1)
          (rationalSingularGenerator s.val (ULift.up 1)) ∈ rationalSmallChains U (a + 1)
        have hgen : (rationalSubdivisionPrism X).hom a (a + 1)
            (rationalSingularGenerator s.val (ULift.up 1)) =
          rationalTupleRealization a (a + 1) s.val
            (rationalOrderedPrism (rationalSimplexBarycenter a) (a + 1)
              (Finsupp.single (rationalSimplexVertices a) 1)) := by
          let Q (t : C(rationalSimplex a, X)) :=
            rationalTupleRealization a (a + 1) t
              (rationalOrderedPrism (rationalSimplexBarycenter a) (a + 1)
                (Finsupp.single (rationalSimplexVertices a) 1))
          let : MulAction ℚ ((rationalChains X).X (a + 1)) :=
            ((rationalChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [rationalSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (rationalChains X).X (a + 1)) ℚ
            (fun t : C(rationalSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
                (M := (rationalChains X).X (a + 1)) (Q t)))
            (rationalChainCoordinates X a (rationalSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [rationalChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact one_smul ℚ _
        rw [hgen]
        exact rationalTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(rationalSubdivisionPrism X).zero a b hab]
      exact (rationalSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (rationalSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem rational_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (rationalChains X).X n) :
    ∃ k : Nat, (rationalSubdivisionIterate X k).f n c ∈ rationalSmallChains U n := by
  let S : CategoryTheory.End (rationalChains X) :=
    CategoryTheory.End.of (rationalBarycentricSubdivision X)
  have hS (m : Nat) (s : C(rationalSimplex m, X)) :
      (rationalBarycentricSubdivision X).f m (rationalSingularGenerator s (ULift.up 1)) =
        rationalTupleRealization m m s
          (rationalOrderedSubdivision (rationalSimplexBarycenter m) (m + 1)
            (Finsupp.single (rationalSimplexVertices m) 1)) := by
    let Q (t : C(rationalSimplex m, X)) :=
      rationalTupleRealization m m t
        (rationalOrderedSubdivision (rationalSimplexBarycenter m) (m + 1)
          (Finsupp.single (rationalSimplexVertices m) 1))
    let : MulAction ℚ ((rationalChains X).X m) :=
      ((rationalChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (rationalChains X).X m) ℚ
      (fun t : C(rationalSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight
          (M := (rationalChains X).X m) (Q t)))
      (rationalChainCoordinates X m (rationalSingularGenerator s (ULift.up 1))) = Q s
    rw [rationalChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact one_smul ℚ _
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(rationalSimplex d, X))
      (b : rationalOrderedChains (rationalSimplex d) (m + 1)) :
      (rationalBarycentricSubdivision X).f m (rationalTupleRealization d m s b) =
        rationalTupleRealization d m s
          (rationalOrderedSubdivision (rationalSimplexBarycenter d) (m + 1) b) := by
    have he : ((rationalBarycentricSubdivision X).f m).hom.comp
          (rationalTupleRealization d m s) =
        (rationalTupleRealization d m s).comp
          (rationalOrderedSubdivision (rationalSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (rationalBarycentricSubdivision X).f m
          (rationalTupleRealization d m s (Finsupp.single w 1)) =
        rationalTupleRealization d m s
          (rationalOrderedSubdivision (rationalSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → rationalSimplex m) :
          rationalSimplexAffine w (rationalSimplexBarycenter m k v) =
            rationalSimplexBarycenter d k (rationalSimplexAffine w ∘ v) :=
        rationalSimplexAffine_barycenter w v
      have hvertex : rationalSimplexAffine w ∘ rationalSimplexVertices m = w := by
        funext i
        exact rationalSimplexAffine_vertex w i
      rw [rationalTupleRealization_single, one_smul, hS,
        rationalTupleRealization_affine,
        rationalOrderedSubdivision_map (rationalSimplexBarycenter m)
          (rationalSimplexBarycenter d) (rationalSimplexAffine w) hb,
        rationalOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(rationalSimplex d, X))
      (b : rationalOrderedChains (rationalSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (rationalTupleRealization d m s b) =
        rationalTupleRealization d m s
          ((rationalOrderedSubdivision (rationalSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (rationalBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (rationalTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (rationalChains X).X m)
      (hb : b ∈ rationalSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ rationalSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact rationalSubdivision_small U m _ ih
  have hgen (s : C(rationalSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (rationalSingularGenerator s (ULift.up 1)) ∈ rationalSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (rationalSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : RationalSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (rationalSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change rationalSingularGenerator s (ULift.up 1) ∈ rationalSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (rationalSimplex (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (rationalOrderedSubdivision (rationalSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (rationalSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (rationalSimplexVertices (m + 1) i)
              (rationalSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (rationalSimplexVertices (m + 1) i).property
            (rationalSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → rationalSimplex (m + 1)) (hw : w ∈ b.support) :
            RationalSmallSimplex U (s.comp (rationalSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              rationalSimplexSubdivision_iterate_mesh r (rationalSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (rationalSimplexAffine w z) (w 0) < δ
          have hd := rationalSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (rationalSimplexVertices (m + 1) 0)
          rw [rationalSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : rationalTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (rationalSimplexVertices (m + 1)) 1) =
              rationalSingularGenerator s (ULift.up 1) := by
          rw [rationalTupleRealization_single, one_smul,
            rationalSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change rationalTupleRealization (m + 1) (m + 1) s b ∈ rationalSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change rationalTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ rationalSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [rationalTupleRealization_single]
        apply (rationalSmallChains U (m + 1)).smul_mem _
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (rationalChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ rationalSmallChains U n
  rw [rational_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := rationalChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (rationalSingularGenerator s a) ∈ _
  rw [ha]
  simp only [map_smul]
  apply (rationalSmallChains U n).smul_mem _
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end OMA.Mo467223
end

end

noncomputable section

/-!
# Small chains compute rational singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/

section
open CategoryTheory Limits

universe u v

namespace OMA.Mo467223

private theorem rationalHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} ℚ) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem rationalSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (rationalChains X).X n)
    (hc : (rationalChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ rationalSmallChains U n)
    (b : (rationalChains X).X (n + 1))
    (hb : (rationalChains X).d (n + 1) n b = c) :
    ∃ b' : (rationalChains X).X (n + 1),
      b' ∈ rationalSmallChains U (n + 1) ∧
      (rationalChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := rational_subdivision_eventually_small U hU hcover (n + 1) b
  let K := rationalChains X
  let S := rationalSubdivisionIterate X k
  let H := rationalIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (rationalSmallChains U (n + 1)).add_mem hk
      (rationalIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small rational chains induces an isomorphism in every degree. -/
theorem rationalSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (rationalSmallChainInclusion U) n) := by
  let K := rationalChains X
  let L := rationalSmallChainComplex U
  let f := rationalSmallChainInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (rationalHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := rationalSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (rationalHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := rational_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := rationalSubdivisionIterate X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (rationalIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same rational homology. -/
theorem rationalSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (rationalSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact rationalSmallChainInclusion_homology_isIso U hU hcover n

end OMA.Mo467223
end

end

noncomputable section

/-!
# Small relative rational chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/

section
open CategoryTheory Limits

universe u v

namespace OMA.Mo467223

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem rationalSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (rationalChains A).X n)
    (hc : c ∈ rationalSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (rationalSubspaceChains A).f n c ∈ rationalSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : rationalSmallChains V n ≤
      (rationalSmallChains U n).comap ((rationalSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (rationalSingularGenerator_map s.val v)
    change (rationalSubspaceChains A).f n (rationalSingularGenerator s.val (ULift.up 1)) =
      rationalSingularGenerator (v.comp s.val) (ULift.up 1) at he
    change (rationalSubspaceChains A).f n (rationalSingularGenerator s.val (ULift.up 1))
      ∈ rationalSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def rationalSmallSubspaceChains (U : I → Set X) (A : Set X) :
    rationalSmallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      rationalSmallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module ℚ (rationalSmallChains V n) := (rationalSmallChains V n).module
    letI : Module ℚ (rationalSmallChains U n) := (rationalSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (rationalSmallChains U n)
      (((rationalSubspaceChains A).f n).hom.domRestrict (rationalSmallChains V n))
      (fun c => rationalSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((rationalSubspaceChains A).comm i j)

theorem rationalSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (rationalSmallSubspaceChains U A ) ( rationalSmallChainInclusion U)) =
      (CategoryStruct.comp (rationalSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        rationalSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem rationalSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (rationalSmallSubspaceChains U A) := by
  let : Mono (rationalSubspaceChains A) := rationalSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((rationalSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev rationalSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} ℚ) Nat :=
  cokernel (rationalSmallSubspaceChains U A)

abbrev rationalSmallRelativeProjection (U : I → Set X) (A : Set X) :
    rationalSmallChainComplex U ⟶ rationalSmallRelativeChains U A :=
  cokernel.π (rationalSmallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def rationalSmallRelativeComparison (U : I → Set X) (A : Set X) :
    rationalSmallRelativeChains U A ⟶ rationalRelativeChains A :=
  cokernel.map (rationalSmallSubspaceChains U A) (rationalSubspaceChains A)
    (rationalSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (rationalSmallChainInclusion U) (rationalSmallSubspaceChains_inclusion U A)

theorem rationalSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (rationalSmallRelativeProjection U A ) ( rationalSmallRelativeComparison U A)) =
      (CategoryStruct.comp (rationalSmallChainInclusion U ) ( rationalRelativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative rational homology for every open cover. -/
theorem rationalSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (rationalSmallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (rationalSmallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := rationalSmallSubspaceChains_mono U A }
  let φ : S ⟶ rationalPairSequence A :=
    { τ₁ := rationalSmallChainInclusion V
      τ₂ := rationalSmallChainInclusion U
      τ₃ := rationalSmallRelativeComparison U A
      comm₁₂ := rationalSmallSubspaceChains_inclusion U A
      comm₂₃ := (rationalSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (rationalPairSequence_shortExact A)
    (rationalSmallChainInclusion_quasiIso V hV hcoverV)
    (rationalSmallChainInclusion_quasiIso U hU hcover)

theorem rationalSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (rationalSmallRelativeComparison U A) n) := by
  let := rationalSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end OMA.Mo467223
end

end

noncomputable section

/-!
# Rational singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.Mo467223

private theorem rationalCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} ℚ) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} ℚ) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} ℚ) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is a rational
homology isomorphism, including degree zero. -/
theorem rational_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (rationalRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := rationalSmallChainInclusion UA
  let jB := rationalSmallChainInclusion UB
  let j := rationalSmallChainInclusion U
  let : IsIso jA := rationalSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := rationalSmallChainInclusion_isIso_of_univ UB false hUB
  let f := rationalSubspaceChains AB
  let g := rationalSmallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( rationalSmallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := rationalChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( rationalSubspaceChains A)) :=
    rationalSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = rationalSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, rationalSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( rationalSubspaceChains B)) = (CategoryStruct.comp (t ) ( rationalSubspaceChains A)) := by
    change (CategoryStruct.comp (rationalChainsFunctor.map _ ) ( rationalChainsFunctor.map _)) =
      (CategoryStruct.comp (rationalChainsFunctor.map _ ) ( rationalChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := rationalSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (rationalChains B).X m) :
      j.f m (q.f m b) = (rationalSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (rationalSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (rationalSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (rationalSmallChainComplex U).X m) :
      ∃ (b : (rationalChains B).X m) (c : (rationalSmallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((rationalSubspaceChains A).f m).hom ⊔
        LinearMap.range ((rationalSubspaceChains B).f m).hom := by
      rw [← rationalSmallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (rationalChains B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (rationalSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := rationalCokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := rationalSmallRelativeComparison U A
  have hr : (CategoryStruct.comp (rationalRelativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( rationalSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = rationalRelativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (rationalRelativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      rationalSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (rationalRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    rationalSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end OMA.Mo467223
end

end
noncomputable section

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/

section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace OMA.Mo467223

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem exists_sphere_puncture_homeomorph
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem exists_sphere_contractible_open_cover (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end OMA.Mo467223
end

end
noncomputable section

/-!
# Rational homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/

section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace OMA.Mo467223

def rationalHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : rationalHomology X n ≅ rationalHomology Y n where
  hom := HomologicalComplex.homologyMap
    (rationalChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (rationalChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor rationalCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor rationalCoefficient n

end OMA.Mo467223
end

end

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped ContinuousMap Topology

namespace OMA.Mo467223

open OMA.S_mo_467223

noncomputable section

private abbrev homMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (i : ℕ) : rationalHomology X i ⟶ rationalHomology Y i :=
  HomologicalComplex.homologyMap (rationalChainsFunctor.map (TopCat.ofHom f)) i

private lemma homMap_comp {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (i : ℕ) :
    homMap (g.comp f) i = homMap f i ≫ homMap g i := by
  change HomologicalComplex.homologyMap (rationalChainsFunctor.map
    (TopCat.ofHom f ≫ TopCat.ofHom g)) i = _
  rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]

private lemma homMap_id (X : Type) [TopologicalSpace X] (i : ℕ) :
    homMap (ContinuousMap.id X) i = 𝟙 _ := by
  change HomologicalComplex.homologyMap (rationalChainsFunctor.map (𝟙 _)) i = _
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]

private lemma homMap_epi_of_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (h : f.comp g = ContinuousMap.id Y) (i : ℕ) :
    Epi (homMap f i) := by
  apply epi_of_epi_fac (f := homMap g i) (h := 𝟙 _)
  rw [← homMap_comp, h, homMap_id]

private lemma homMap_iso_of_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (i : ℕ) : IsIso (homMap e.toFun i) :=
  inferInstanceAs (IsIso (rationalHomologyIsoOfHomotopyEquiv e i).hom)

private abbrev firstProjection (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩

private def insertPoint (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    (y : Y) : C(X, X × Y) :=
  (ContinuousMap.id X).prodMk (ContinuousMap.const X y)

private lemma projection_epi (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty Y] (i : ℕ) : Epi (homMap (firstProjection X Y) i) :=
  homMap_epi_of_section _ (insertPoint X (Classical.choice ‹Nonempty Y›)) rfl i

private def projectionEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] : X × Y ≃ₕ X where
  toFun := firstProjection X Y
  invFun := insertPoint X (Classical.choose (id_nullhomotopic Y))
  left_inv := ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id X)).prodMap
    (Classical.choice (Classical.choose_spec (id_nullhomotopic Y))).symm⟩
  right_inv := .refl _

private def preimageProdHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set Y) : ↥(Prod.snd ⁻¹' A : Set (X × Y)) ≃ₜ X × A where
  toFun x := (x.val.1, ⟨x.val.2, x.property⟩)
  invFun x := ⟨(x.1, x.2.val), x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def overlapHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (A B : Set Y) :
    ↥((Subtype.val : (Prod.snd ⁻¹' B : Set (X × Y)) → X × Y) ⁻¹'
      (Prod.snd ⁻¹' A)) ≃ₜ X × ↥(A ∩ B) where
  toFun x := (x.val.val.1, ⟨x.val.val.2, x.property, x.val.property⟩)
  invFun x := ⟨⟨(x.1, x.2.val), x.2.property.2⟩, x.2.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def kernelCongr {M N P Q : ModuleCat ℚ} (p : M ⟶ P) (q : N ⟶ Q)
    (e : M ≅ N) (d : P ≅ Q) (h : p ≫ d.hom = e.hom ≫ q) :
    LinearMap.ker p.hom ≃ₗ[ℚ] LinearMap.ker q.hom := by
  let f : LinearMap.ker p.hom →ₗ[ℚ] LinearMap.ker q.hom :=
    (e.hom.hom.comp (LinearMap.ker p.hom).subtype).codRestrict _ (fun x => by
      have hx : p x.val = 0 := x.property
      change q (e.hom x.val) = 0
      rw [← show d.hom (p x.val) = q (e.hom x.val) from congrArg (fun k => k x.val) h,
        hx, map_zero])
  apply LinearEquiv.ofBijective f
  refine ⟨fun x y hxy => Subtype.ext (e.toLinearEquiv.injective (congrArg Subtype.val hxy)), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := e.toLinearEquiv.surjective y.val
  have he : e.hom x = y.val := hx
  have hy : q y.val = 0 := y.property
  have hh : d.hom (p x) = q (e.hom x) := congrArg (fun k => k x) h
  have hp : p x = 0 := d.toLinearEquiv.injective (by simpa [he, hy] using hh)
  exact ⟨⟨x, hp⟩, Subtype.ext he⟩

private def imageKernelIso {M N P : ModuleCat ℚ} (f : M ⟶ N) (p : N ⟶ P)
    (hz : f ≫ p = 0) (he : (ShortComplex.mk f p hz).Exact) [Mono f] :
    M ≃ₗ[ℚ] LinearMap.ker p.hom := by
  let g : M →ₗ[ℚ] LinearMap.ker p.hom := f.hom.codRestrict _ (fun x => by
    change p (f x) = 0
    exact congrArg (fun k : M ⟶ P => k x) hz)
  apply LinearEquiv.ofBijective g
  exact ⟨fun x y h => (ModuleCat.mono_iff_injective f).mp inferInstance
    (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp he y.val y.property
      exact ⟨x, Subtype.ext hx⟩⟩

private def kernelQuotientIso {A M X Q : ModuleCat ℚ} (f : A ⟶ M) (g : M ⟶ Q)
    (p : M ⟶ X) (hz : f ≫ g = 0) (he : (ShortComplex.mk f g hz).Exact)
    [IsIso (f ≫ p)] [Epi g] : LinearMap.ker p.hom ≃ₗ[ℚ] Q := by
  let r := asIso (f ≫ p)
  let k := g.hom.comp (LinearMap.ker p.hom).subtype
  apply LinearEquiv.ofBijective k
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp he x.val hx
    have hz' : p x.val = 0 := x.property
    have hpa : r.hom a = 0 := by
      change p (f a) = 0
      rwa [ha]
    have ha' : a = 0 := r.toLinearEquiv.injective (hpa.trans (map_zero r.hom.hom).symm)
    exact Subtype.ext (by rw [← ha, ha', map_zero]; rfl)
  · intro y
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective g).mp inferInstance y
    let a := r.inv (p x)
    have ha : p (f a) = p x := r.toLinearEquiv.apply_symm_apply (p x)
    have hg : g (f a) = 0 := congrArg (fun k => k a) hz
    refine ⟨⟨x - f a, ?_⟩, ?_⟩
    · change p (x - f a) = 0
      rw [map_sub, ha, sub_self]
    · change g (x - f a) = y
      rw [map_sub, hg, sub_zero, hx]

/-- A homological section from a subspace identifies the projection kernel with relative homology. -/
private def pairProjectionIso {M X : Type} [TopologicalSpace M] [TopologicalSpace X]
    (A : Set M) (p : C(M, X)) (i : ℕ)
    (ha : ∀ j, IsIso (homMap (p.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M))) j)) :
    LinearMap.ker (homMap p i).hom ≃ₗ[ℚ] rationalRelativeHomology A i := by
  let S := rationalPairSequence_shortExact A
  let : ∀ j, IsIso (HomologicalComplex.homologyMap (rationalSubspaceChains A) j ≫
      homMap p j) := fun j => by
    change IsIso (homMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)) j ≫ homMap p j)
    rw [← homMap_comp]
    exact ha j
  let : ∀ j, Mono (HomologicalComplex.homologyMap (rationalSubspaceChains A) j) :=
    fun j => mono_of_mono_fac
      (rfl : HomologicalComplex.homologyMap (rationalSubspaceChains A) j ≫ homMap p j = _)
  let : Epi (rationalToRelativeHomology A i) := by
    cases i with
    | zero =>
      apply HomologicalComplex.epi_homologyMap_of_epi_of_not_rel
      simp [ComplexShape.down]
    | succ j =>
      have hδ : S.δ (j + 1) j rfl = 0 := by
        apply (cancel_mono (HomologicalComplex.homologyMap (rationalSubspaceChains A) j)).mp
        exact (S.δ_comp (j + 1) j rfl).trans zero_comp.symm
      exact (S.homology_exact₃ (j + 1) j rfl).epi_f hδ
  have hex := S.homology_exact₂ i
  change (ShortComplex.mk (HomologicalComplex.homologyMap (rationalSubspaceChains A) i)
    (rationalToRelativeHomology A i) _).Exact at hex
  exact kernelQuotientIso _ _ _ _ hex

private def pairBoundaryIso {M : Type} [TopologicalSpace M]
    (A : Set M) (i : ℕ)
    [Epi (HomologicalComplex.homologyMap (rationalSubspaceChains A) (i + 1))] :
    rationalRelativeHomology A (i + 1) ≃ₗ[ℚ]
      LinearMap.ker (HomologicalComplex.homologyMap (rationalSubspaceChains A) i).hom := by
  let S := rationalPairSequence_shortExact A
  have hg : rationalToRelativeHomology A (i + 1) = 0 := by
    apply (cancel_epi (HomologicalComplex.homologyMap (rationalSubspaceChains A) (i + 1))).mp
    rw [comp_zero, ← HomologicalComplex.homologyMap_comp, cokernel.condition,
      HomologicalComplex.homologyMap_zero]
  let hmono : Mono (S.δ (i + 1) i rfl) := (S.homology_exact₃ (i + 1) i rfl).mono_g hg
  have hex := S.homology_exact₁ (i + 1) i rfl
  change (ShortComplex.mk (S.δ (i + 1) i rfl)
    (HomologicalComplex.homologyMap (rationalSubspaceChains A) i) _).Exact at hex
  exact @imageKernelIso _ _ _ (S.δ (i + 1) i rfl)
    (HomologicalComplex.homologyMap (rationalSubspaceChains A) i) _ hex hmono

private def openCoverIso {M : Type} [TopologicalSpace M] (A B : Set M)
    (hA : IsOpen A) (hB : IsOpen B) (h : A ∪ B = Set.univ) (i : ℕ) :
    rationalRelativeHomology ((Subtype.val : B → M) ⁻¹' A) i ≅
      rationalRelativeHomology A i := by
  let e := HomologicalComplex.homologyMap
    (rationalRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M))
      (A := (Subtype.val : B → M) ⁻¹' A) (B := A) (fun _ hx => hx)) i
  let : IsIso e := rational_open_cover_excision A B hA hB h i
  exact asIso e

private instance (d : ℕ) : Nonempty (Sphere d) :=
  NormedSpace.sphere_nonempty.mpr zero_le_one |>.to_subtype

private abbrev sphereProjection (X : Type) [TopologicalSpace X] (d i : ℕ) :
    rationalHomology (X × Sphere d) i ⟶ rationalHomology X i :=
  homMap (firstProjection X (Sphere d)) i

/-- Excision across the two punctured charts shifts the projection kernel by one degree. -/
private lemma sphereStep (X : Type) [TopologicalSpace X] (d i : ℕ) :
    Nonempty (LinearMap.ker (sphereProjection X (d + 1) (i + 1)).hom ≃ₗ[ℚ]
      LinearMap.ker (sphereProjection X d i).hom) := by
  obtain ⟨U, V, hU, hV, hcover, hUc, hVc, ⟨hUV⟩⟩ :=
    exists_sphere_contractible_open_cover d
  let : ContractibleSpace U := hUc
  let : ContractibleSpace V := hVc
  let M := X × Sphere (d + 1)
  let A : Set M := Prod.snd ⁻¹' U
  let B : Set M := Prod.snd ⁻¹' V
  let AB : Set B := (Subtype.val : B → M) ⁻¹' A
  let p := firstProjection X (Sphere (d + 1))
  let eA : A ≃ₕ X := (preimageProdHomeomorph U).toHomotopyEquiv.trans
    (projectionEquiv X U)
  let eB : B ≃ₕ X := (preimageProdHomeomorph V).toHomotopyEquiv.trans
    (projectionEquiv X V)
  let eAB : AB ≃ₕ X × Sphere d := (overlapHomeomorph (X := X) U V).toHomotopyEquiv.trans
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr hUV)
  let j : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
  have hw : eB.toFun.comp j = (firstProjection X (Sphere d)).comp eAB.toFun := rfl
  let : Epi (homMap (firstProjection X (Sphere d)) (i + 1)) := projection_epi _ _ _
  let : IsIso (homMap eAB.toFun (i + 1)) := homMap_iso_of_equiv eAB _
  let hEpi : Epi (HomologicalComplex.homologyMap (rationalSubspaceChains AB) (i + 1)) := by
    change Epi (homMap j (i + 1))
    have he : homMap j (i + 1) ≫ homMap eB.toFun (i + 1) =
        homMap eAB.toFun (i + 1) ≫ sphereProjection X d (i + 1) := by
      change homMap j _ ≫ homMap eB.toFun _ = homMap eAB.toFun _ ≫ homMap (firstProjection X (Sphere d)) _
      rw [← homMap_comp, hw, homMap_comp]
    let : Epi (homMap j (i + 1) ≫ homMap eB.toFun (i + 1)) := by
      rw [he]
      infer_instance
    let : IsIso (homMap eB.toFun (i + 1)) := homMap_iso_of_equiv eB _
    apply epi_of_epi_fac (f := 𝟙 _) (h :=
      (homMap j (i + 1) ≫ homMap eB.toFun (i + 1)) ≫ inv (homMap eB.toFun (i + 1)))
    simp
  have hcov : A ∪ B = Set.univ := by
    change Prod.snd ⁻¹' U ∪ Prod.snd ⁻¹' V = _
    rw [← Set.preimage_union, hcover, Set.preimage_univ]
  let e₁ := pairProjectionIso A p (i + 1) (homMap_iso_of_equiv eA)
  let e₂ := (openCoverIso A B (hU.preimage continuous_snd) (hV.preimage continuous_snd)
    hcov (i + 1)).symm.toLinearEquiv
  let e₃ := @pairBoundaryIso B _ AB i hEpi
  let e₄ := kernelCongr (homMap j i) (sphereProjection X d i)
    (rationalHomologyIsoOfHomotopyEquiv eAB i) (rationalHomologyIsoOfHomotopyEquiv eB i)
    (by
      change homMap j i ≫ homMap eB.toFun i =
        homMap eAB.toFun i ≫ homMap (firstProjection X (Sphere d)) i
      rw [← homMap_comp, ← homMap_comp, hw])
  exact ⟨e₁.trans (e₂.trans (e₃.trans e₄))⟩

private def relativeEmptyIso {M : Type} [TopologicalSpace M] (A : Set M) [IsEmpty A] (i : ℕ) :
    rationalRelativeHomology A i ≅ rationalHomology M i := by
  have hz : IsZero (rationalChains A) := by
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    ext x
    change x = 0
    apply (rationalChainCoordinates A n).injective
    ext f
    exact isEmptyElim (f (Classical.choice inferInstance))
  change (cokernel (rationalSubspaceChains A)).homology i ≅ _
  refine (HomologicalComplex.homologyFunctor _ _ i).mapIso ?_
  rw [hz.eq_of_src (rationalSubspaceChains A) 0]
  exact cokernelZeroIsoTarget

private lemma sphereZeroBase (X : Type) [TopologicalSpace X] (i : ℕ) :
    Nonempty (LinearMap.ker (sphereProjection X 0 i).hom ≃ₗ[ℚ] rationalHomology X i) := by
  let S := Sphere 0
  let a : S := Classical.choice inferInstance
  have hne : a ≠ -a := ne_neg_of_mem_unit_sphere ℝ a
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 0 + 1) := ⟨by simp⟩
  obtain ⟨e, _⟩ := exists_sphere_puncture_homeomorph 0 a
  have hp (x : S) : x = a ∨ x = -a := by
    by_cases h : x = a
    · exact Or.inl h
    · right
      have hh : (⟨x, h⟩ : ↥({a}ᶜ : Set S)) = ⟨-a, hne.symm⟩ :=
        e.injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val hh
  have ha : ({a} : Set S) = {-a}ᶜ := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun h => h ▸ hne, fun h => (hp x).resolve_right h⟩
  have hb : ({-a} : Set S) = {a}ᶜ := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
    exact ⟨fun h => h ▸ hne.symm, fun h => (hp x).resolve_left h⟩
  let A : Set (X × S) := Prod.snd ⁻¹' ({a} : Set S)
  let B : Set (X × S) := Prod.snd ⁻¹' ({-a} : Set S)
  let AB : Set B := (Subtype.val : B → X × S) ⁻¹' A
  let : IsEmpty AB := ⟨fun x => hne (x.property.symm.trans x.val.property)⟩
  have hcov : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun x => hp x.2
  have hA : IsOpen A := by
    change IsOpen (Prod.snd ⁻¹' ({a} : Set S))
    rw [ha]
    exact isOpen_compl_singleton.preimage continuous_snd
  have hB : IsOpen B := by
    change IsOpen (Prod.snd ⁻¹' ({-a} : Set S))
    rw [hb]
    exact isOpen_compl_singleton.preimage continuous_snd
  let eA : A ≃ₕ X := (preimageProdHomeomorph ({a} : Set S)).toHomotopyEquiv.trans
    (projectionEquiv X ({a} : Set S))
  let eB : B ≃ₕ X := (preimageProdHomeomorph ({-a} : Set S)).toHomotopyEquiv.trans
    (projectionEquiv X ({-a} : Set S))
  exact ⟨(pairProjectionIso A (firstProjection X S) i (homMap_iso_of_equiv eA)).trans
    ((openCoverIso A B hA hB hcov i).symm ≪≫ relativeEmptyIso AB i ≪≫
      rationalHomologyIsoOfHomotopyEquiv eB i).toLinearEquiv⟩

private lemma homologyZeroRank (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Module.Finite ℚ (rationalHomology X 0) ∧ Module.finrank ℚ (rationalHomology X 0) = 1 := by
  let e := (asIso ((TopCat.of X).singularHomology₀ε rationalCoefficient)).toLinearEquiv.trans
    (ULift.moduleEquiv : ULift.{0} ℚ ≃ₗ[ℚ] ℚ)
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (Module.finrank_self ℚ)⟩

private lemma spherePathConnected (d : ℕ) (hd : 0 < d) : PathConnectedSpace (Sphere d) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) by
    simpa using hd)

private lemma sphereKernelRank (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (hX : ∀ i, Module.Finite ℚ (rationalHomology X i)) (d i : ℕ) :
    Module.Finite ℚ (LinearMap.ker (sphereProjection X d i).hom) ∧
      Module.finrank ℚ (LinearMap.ker (sphereProjection X d i).hom) =
        if d ≤ i then Module.finrank ℚ (rationalHomology X (i - d)) else 0 := by
  induction d generalizing i with
  | zero =>
    obtain ⟨e⟩ := sphereZeroBase X i
    exact ⟨Module.Finite.equiv e.symm, by simpa using e.finrank_eq⟩
  | succ d ih =>
    cases i with
    | zero =>
      let : PathConnectedSpace (Sphere (d + 1)) := spherePathConnected _ (by omega)
      obtain ⟨hF, h₁⟩ := homologyZeroRank (X × Sphere (d + 1))
      have h₂ := (homologyZeroRank X).2
      let f := sphereProjection X (d + 1) 0
      let : Epi f := projection_epi X (Sphere (d + 1)) 0
      have hr : LinearMap.range f.hom = ⊤ :=
        LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective f).mp inferInstance)
      have h := f.hom.finrank_range_add_finrank_ker
      rw [hr, finrank_top, h₁, h₂] at h
      exact ⟨inferInstance, by simpa [f] using (show Module.finrank ℚ f.hom.ker = 0 by omega)⟩
    | succ i =>
      obtain ⟨e⟩ := sphereStep X d i
      obtain ⟨hF, hR⟩ := ih i
      refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans ?_⟩
      rw [hR]
      have hsub : i + 1 - (d + 1) = i - d := by omega
      by_cases h : d ≤ i
      · rw [if_pos h, if_pos (show d + 1 ≤ i + 1 by omega)]
        exact congrArg (fun k : ℕ => Module.finrank ℚ (rationalHomology X k)) hsub.symm
      · rw [if_neg h, if_neg (show ¬d + 1 ≤ i + 1 by omega)]

private def linearSplit {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] (f : M →ₗ[ℚ] N) (s : N →ₗ[ℚ] M)
    (h : f.comp s = LinearMap.id) : M ≃ₗ[ℚ] N × f.ker := by
  have hs (x : N) : f (s x) = x := LinearMap.congr_fun h x
  let g := LinearMap.id - s.comp f
  have hg (x : M) : g x = x - s (f x) := rfl
  let p := f.prod (g.codRestrict f.ker (fun x => by
    change f (g x) = 0
    rw [hg, map_sub, hs, sub_self]))
  apply LinearEquiv.ofBijective p
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    have hfx : f x = 0 := congrArg Prod.fst hx
    have hgx : g x = 0 := congrArg (fun y : N × f.ker => y.2.val) hx
    rwa [hg, hfx, map_zero, sub_zero] at hgx
  · rintro ⟨y, z⟩
    have hz : f z.val = 0 := z.property
    have hy : f (s y + z) = y := by rw [map_add, hs, hz, add_zero]
    refine ⟨s y + z, Prod.ext hy (Subtype.ext ?_)⟩
    change g (s y + z.val) = z.val
    rw [hg, hy, add_comm, add_sub_cancel_right]

private lemma sphereProductRank (X : Type) [TopologicalSpace X] [PathConnectedSpace X]
    (hX : ∀ i, Module.Finite ℚ (rationalHomology X i)) (d i : ℕ) :
    Module.Finite ℚ (rationalHomology (X × Sphere d) i) ∧
      Module.finrank ℚ (rationalHomology (X × Sphere d) i) =
        Module.finrank ℚ (rationalHomology X i) +
        if d ≤ i then Module.finrank ℚ (rationalHomology X (i - d)) else 0 := by
  let f := sphereProjection X d i
  let s := homMap (insertPoint X (Classical.choice (inferInstance : Nonempty (Sphere d)))) i
  have hs : f.hom.comp s.hom = LinearMap.id := by
    have h : s ≫ f = 𝟙 _ := by
      rw [← homMap_comp]
      exact homMap_id X i
    exact congrArg ModuleCat.Hom.hom h
  let e := linearSplit f.hom s.hom hs
  obtain ⟨hF, hR⟩ := sphereKernelRank X hX d i
  let : Module.Finite ℚ (rationalHomology X i) := hX i
  exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans (by rw [Module.finrank_prod, hR])⟩

private abbrev Torus (m : ℕ) := Fin m → Sphere 1

private def torusSucc (m : ℕ) : Torus (m + 1) ≃ₜ Torus m × Sphere 1 where
  toFun x := (fun j => x j.succ, x 0)
  invFun x := Fin.cons x.2 x.1
  left_inv x := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  right_inv x := by simp
  continuous_toFun := (continuous_pi fun j => continuous_apply j.succ).prodMk
    (continuous_apply 0)
  continuous_invFun := by
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [Fin.cons_zero] using
        (continuous_snd : Continuous (Prod.snd : Torus m × Sphere 1 → Sphere 1))
    · simp only [Fin.cons_succ]
      fun_prop

private lemma torusRank (m i : ℕ) :
    Module.Finite ℚ (rationalHomology (Torus m) i) ∧
      Module.finrank ℚ (rationalHomology (Torus m) i) = m.choose i := by
  induction m generalizing i with
  | zero =>
    cases i with
    | zero =>
      simpa using homologyZeroRank (Torus 0)
    | succ i =>
      have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat ℚ) (i + 1) rationalCoefficient (TopCat.of (Torus 0)) (by omega)
      have hs : Subsingleton (rationalHomology (Torus 0) (i + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mp hz
      exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ m ih =>
    let : PathConnectedSpace (Sphere 1) := spherePathConnected 1 (by decide)
    obtain ⟨hF, hR⟩ := sphereProductRank (Torus m) (fun j => (ih j).1) 1 i
    let e := (rationalHomologyIsoOfHomotopyEquiv (torusSucc m).toHomotopyEquiv i).toLinearEquiv
    refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans ?_⟩
    rw [hR, (ih i).2]
    cases i with
    | zero => simp
    | succ i =>
      have hsub : i + 1 - 1 = i := by omega
      rw [if_pos (by omega), hsub, (ih _).2, Nat.choose_succ_succ, add_comm]

private theorem bettiFormula (n i : ℕ) (_hn : 0 < n) :
    betti n i = coefficient n i := by
  let : PathConnectedSpace (Sphere 1) := spherePathConnected 1 (by decide)
  have h := (sphereProductRank (Torus (n ^ 4)) (fun j => (torusRank _ j).1) (n ^ 3) i).2
  have hc : rationalCoefficient.{0} ≅ ModuleCat.of ℚ ℚ :=
    (ULift.moduleEquiv : ULift.{0} ℚ ≃ₗ[ℚ] ℚ).toModuleIso
  let e := ((singularHomologyFunctor (ModuleCat ℚ) i).mapIso hc).app (TopCat.of (Manifold n))
  unfold betti coefficient
  rw [← e.toLinearEquiv.finrank_eq]
  change Module.finrank ℚ (rationalHomology (Torus (n ^ 4) × Sphere (n ^ 3)) i) = _
  rw [h, (torusRank _ i).2]
  split
  · exact congrArg (_ + ·) (torusRank _ _).2
  · rfl

end
end OMA.Mo467223

open Filter Finset
open scoped Topology

namespace OMA.Mo467223

open OMA.S_mo_467223

private theorem dimensionRatio :
    Tendsto (fun n : ℕ => ((n ^ 3 : ℕ) : ℝ) / ((n ^ 4 + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => by positivity) _
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  push_cast
  rw [div_le_iff₀ (by positivity), ← one_div, div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
  linarith [show (n : ℝ) ^ 3 * n = (n : ℝ) ^ 4 by ring]

private lemma binomialWeight_sum (m : ℕ) :
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) / 2 ^ m = 1 := by
  rw [← sum_div]
  have h : (∑ i ∈ range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [h, div_self (by positivity)]

/-- Pascal’s identity adds one unit to the centered second moment after normalization. -/
private lemma binomialSecondMoment (m : ℕ) :
    ∑ i ∈ range (m + 1), (m.choose i : ℝ) * (2 * i - m) ^ 2 = (2 : ℝ) ^ m * (m : ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show (∑ i ∈ range (m + 1 + 1), ((m + 1).choose i : ℝ) *
          (2 * i - ((m + 1 : ℕ) : ℝ)) ^ 2) =
        (∑ i ∈ range (m + 1), (m.choose i : ℝ) * (2 * i - ((m + 1 : ℕ) : ℝ)) ^ 2) +
        ∑ i ∈ range (m + 1), (m.choose i : ℝ) * (2 * ((i + 1 : ℕ) : ℝ) -
          ((m + 1 : ℕ) : ℝ)) ^ 2 from
      Finset.sum_choose_succ_mul (R := ℝ) (fun k _ => (2 * k - ((m + 1 : ℕ) : ℝ)) ^ 2) m]
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ range (m + 1), (2 * ((m.choose i : ℝ) * (2 * i - m) ^ 2) +
          2 * (m.choose i : ℝ)) := by
        apply sum_congr rfl
        intro i _
        push_cast
        ring
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih, pow_succ]
        have h : (∑ i ∈ range (m + 1), (m.choose i : ℝ)) = 2 ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [h]
        push_cast
        ring

private noncomputable def scale (n : ℕ) : ℝ :=
    Real.sqrt ((n : ℝ) ^ 4 + ((n : ℝ) ^ 3) ^ 2)

private noncomputable def center (n : ℕ) : ℝ := (n : ℝ) ^ 3 / scale n

private noncomputable def deviation (n i : ℕ) : ℝ :=
    (2 * (i : ℝ) - (n : ℝ) ^ 4) / scale n

private lemma scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ) ^ 4 + ((n : ℝ) ^ 3) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma scale_pos {n : ℕ} (h : 0 < n) : 0 < scale n := by
  have : (0 : ℝ) < n := by exact_mod_cast h
  exact Real.sqrt_pos.2 (by positivity)

private lemma center_tendsto : Tendsto center atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + ((n : ℝ)⁻¹) ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_add 1
  have hs : Tendsto (fun n : ℕ => (Real.sqrt (1 + ((n : ℝ)⁻¹) ^ 2))⁻¹)
      atTop (𝓝 1) := by
    simpa using (h.sqrt.inv₀ (by simp : Real.sqrt 1 ≠ 0))
  apply hs.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : Real.sqrt (1 + ((n : ℝ)⁻¹) ^ 2) = scale n / (n : ℝ) ^ 3 := by
    calc
      _ = Real.sqrt (((n : ℝ) ^ 4 + ((n : ℝ) ^ 3) ^ 2) / ((n : ℝ) ^ 3) ^ 2) := by
        congr 1
        field_simp
        ring
      _ = _ := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), scale]
  rw [he, inv_div, center]

private lemma deviationMoment {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) / 2 ^ (n ^ 4) *
      deviation n i ^ 2 = (1 + (n : ℝ) ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsc := (scale_pos hn).ne'
  calc
    _ = (∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) *
          (2 * (i : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2) / ((2 : ℝ) ^ (n ^ 4) * scale n ^ 2) := by
      rw [sum_div]
      apply sum_congr rfl
      intro i _
      simp only [deviation, Nat.cast_pow, div_pow]
      rw [div_mul_div_comm]
    _ = _ := by
      rw [binomialSecondMoment, mul_div_mul_left _ _ (by positivity), scale_sq]
      push_cast
      field_simp

private lemma moment_tendsto :
    Tendsto (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => by positivity) _
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply inv_anti₀ (by positivity)
  nlinarith

private lemma weightedLimit (f : ℝ → ℝ) {a : ℝ} (hf : ContinuousAt f a)
    (C : ℝ) (hb : ∀ x, |f x| ≤ C) (b : ℕ → ℝ)
    (hb' : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => ∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) /
      2 ^ (n ^ 4) * f (deviation n i + b n)) atTop (𝓝 (f a)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (by positivity)
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb a)
  have hbδ : ∀ᶠ n in atTop, |b n - a| < δ / 2 := by
    have : ∀ᶠ n in atTop, b n ∈ Metric.ball a (δ / 2) :=
      hb' (Metric.ball_mem_nhds a (show 0 < δ / 2 by positivity))
    simpa only [Metric.mem_ball, Real.dist_eq] using this
  have hsmall : Tendsto (fun n : ℕ => (2 * C / (δ / 2) ^ 2) *
      (1 + (n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using moment_tendsto.const_mul (2 * C / (δ / 2) ^ 2)
  have hsm : ∀ᶠ n : ℕ in atTop,
      (2 * C / (δ / 2) ^ 2) * (1 + (n : ℝ) ^ 2)⁻¹ < ε / 2 :=
    hsmall (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  rw [← eventually_atTop]
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbδ, hsm] with n hn hbn hsn
  let w (i : ℕ) : ℝ := ((n ^ 4).choose i : ℝ) / 2 ^ (n ^ 4)
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
  have ha (i : ℕ) : |f (deviation n i + b n) - f a| ≤
      ε / 2 + (2 * C / (δ / 2) ^ 2) * deviation n i ^ 2 := by
    by_cases hi : |deviation n i| < δ / 2
    · have hdist : dist (deviation n i + b n) a < δ := by
        rw [Real.dist_eq, add_sub_assoc]
        exact (abs_add_le ..).trans_lt (by linarith)
      have hh := hcont hdist
      rw [Real.dist_eq] at hh
      exact hh.le.trans (le_add_of_nonneg_right (by positivity))
    · have hsq : (δ / 2) ^ 2 ≤ deviation n i ^ 2 := by
        rw [← sq_abs (deviation n i)]
        exact pow_le_pow_left₀ (by positivity) (le_of_not_gt hi) 2
      have hh : (2 * C / (δ / 2) ^ 2) * (δ / 2) ^ 2 = 2 * C :=
        div_mul_cancel₀ _ (by positivity)
      calc
        _ ≤ |f (deviation n i + b n)| + |f a| := abs_sub _ _
        _ ≤ 2 * C := by linarith [hb (deviation n i + b n), hb a]
        _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * C / (δ / 2) ^ 2 by positivity)
          rw [hh] at this
          linarith
  have hs : ∑ i ∈ range (n ^ 4 + 1), w i = 1 := binomialWeight_sum _
  have hm : ∑ i ∈ range (n ^ 4 + 1), w i * deviation n i ^ 2 = _ :=
    deviationMoment (show 0 < n by omega)
  change dist (∑ i ∈ range (n ^ 4 + 1), w i * f (deviation n i + b n)) (f a) < ε
  rw [Real.dist_eq, ← one_mul (f a), ← hs, sum_mul, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range (n ^ 4 + 1), |w i * f (deviation n i + b n) - w i * f a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (n ^ 4 + 1), w i *
        (ε / 2 + (2 * C / (δ / 2) ^ 2) * deviation n i ^ 2) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (ha i) (hw i)
    _ = ε / 2 + (2 * C / (δ / 2) ^ 2) * (1 + (n : ℝ) ^ 2)⁻¹ := by
      simp only [mul_add, sum_add_distrib, ← mul_assoc, mul_right_comm (w _) (_ / _) (_ ^ 2)]
      rw [← sum_mul, hs, one_mul]
      rw [← sum_mul, hm, mul_comm ((1 + (n : ℝ) ^ 2)⁻¹)]
    _ < ε := by linarith

private lemma coefficientSum (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (n ^ 4 + n ^ 3 + 1), (coefficient n i : ℝ) * g i =
      (∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) * g i) +
      ∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) * g (n ^ 3 + i) := by
  let m := n ^ 4
  let s := n ^ 3
  have hc (i : ℕ) : (coefficient n i : ℝ) * g i =
      (m.choose i : ℝ) * g i + (if s ≤ i then (m.choose (i - s) : ℝ) * g i else 0) := by
    unfold coefficient
    change ((m.choose i + if s ≤ i then m.choose (i - s) else 0 : ℕ) : ℝ) * g i = _
    split <;> push_cast <;> ring
  simp_rw [hc, sum_add_distrib]
  congr 1
  · rw [show n ^ 4 + n ^ 3 + 1 = (m + 1) + s by dsimp [m, s]; omega, sum_range_add]
    refine add_eq_left.mpr (sum_eq_zero fun j _ => ?_)
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · rw [show n ^ 4 + n ^ 3 + 1 = s + (m + 1) by dsimp [m, s]; omega, sum_range_add]
    have hzero : (∑ i ∈ range s, if s ≤ i then (m.choose (i - s) : ℝ) * g i else 0) = 0 := by
      exact sum_eq_zero fun i hi => if_neg (not_le_of_gt (mem_range.mp hi))
    rw [hzero, zero_add]
    exact sum_congr rfl fun i _ => by rw [if_pos (by omega), Nat.add_sub_cancel_left]

private lemma normalizedSum (n : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ range (n ^ 4 + n ^ 3 + 1),
      (coefficient n i : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i) =
      ((∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) / 2 ^ (n ^ 4) *
          f (deviation n i + -center n)) +
        ∑ i ∈ range (n ^ 4 + 1), ((n ^ 4).choose i : ℝ) / 2 ^ (n ^ 4) *
          f (deviation n i + center n)) / 2 := by
  have hminus (i : ℕ) : standardizedDegree n i = deviation n i + -center n := by
    unfold standardizedDegree deviation center scale
    push_cast
    rw [← neg_div, ← add_div]
    congr 1
    ring
  have hplus (i : ℕ) : standardizedDegree n (n ^ 3 + i) = deviation n i + center n := by
    unfold standardizedDegree deviation center scale
    push_cast
    rw [← add_div]
    congr 1
    ring
  simp_rw [div_mul_eq_mul_div, ← sum_div, coefficientSum]
  simp_rw [hplus, hminus, add_div, pow_succ, ← div_div]

private theorem coefficientLimit (f : ℝ → ℝ) (hf : Continuous f)
    (C : ℝ) (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ => ∑ i ∈ range (n ^ 4 + n ^ 3 + 1),
      (coefficient n i : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i))
      atTop (𝓝 ((f (-1) + f 1) / 2)) := by
  simpa only [normalizedSum] using
    ((weightedLimit f hf.continuousAt C hb _ center_tendsto.neg).add
      (weightedLimit f hf.continuousAt C hb _ center_tendsto)).div_const 2

end OMA.Mo467223

open OMA.Mo467223 OMA.S_mo_467223

theorem OMA.solution : type_of% @OMA.S_mo_467223.main := by
  refine ⟨bettiFormula, dimensionRatio, ?_⟩
  intro f hf ⟨C, hC⟩
  apply (coefficientLimit f hf C hC).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply Finset.sum_congr rfl
  intro i _
  rw [bettiFormula n i hn]
