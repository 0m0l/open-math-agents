import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Integral sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
This adaptation changes the coefficients to ZMod 2, computes the required sphere
groups, and identifies the opposite-category cohomology via vector space duality.
-/

noncomputable section ModTwoRelativeChains

/-!

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/

section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace OMA.OssermanSphereHomology

abbrev modTwoCoefficient : ModuleCat.{u} (ZMod 2) :=
  ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))

abbrev modTwoChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
    modTwoCoefficient

abbrev modTwoChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  modTwoChainsFunctor.obj (TopCat.of X)

abbrev sphereSingularHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} (ZMod 2) :=
  (modTwoChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoSubspaceChains (A : Set X) : modTwoChains A ⟶ modTwoChains X :=
  modTwoChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem subspaceChains_mono (A : Set X) : Mono (modTwoSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (modTwoChainsFunctor.map i)
  infer_instance

abbrev relativeChains (A : Set X) : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  cokernel (modTwoSubspaceChains A)

abbrev modTwoRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} (ZMod 2) :=
  (relativeChains A).homology n

abbrev relativeProjection (A : Set X) :
    modTwoChains X ⟶ relativeChains A :=
  cokernel.π (modTwoSubspaceChains A)

abbrev toRelativeHomology (A : Set X) (n : Nat) :
    sphereSingularHomology X n ⟶ modTwoRelativeHomology A n :=
  HomologicalComplex.homologyMap (relativeProjection A) n

def relativeChainsMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : relativeChains A ⟶ relativeChains B :=
  cokernel.map (modTwoSubspaceChains A) (modTwoSubspaceChains B)
    (modTwoChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (modTwoChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [modTwoSubspaceChains, ← Functor.map_comp]
      rfl)

theorem modTwoRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (relativeProjection A ) ( relativeChainsMap f hf)) =
      (CategoryStruct.comp (modTwoChainsFunctor.map (TopCat.ofHom f) ) ( relativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev relativeChainSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} (ZMod 2)) Nat) :=
  ShortComplex.cokernelSequence (modTwoSubspaceChains A)

theorem relativeChainSequence_shortExact (A : Set X) :
    (relativeChainSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (modTwoSubspaceChains A)
  mono_f := subspaceChains_mono A

theorem contractible_homology_zero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (sphereSingularHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (sphereSingularHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} (ZMod 2)) n modTwoCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (modTwoChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (modTwoChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (modTwoChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end OMA.OssermanSphereHomology
end

end ModTwoRelativeChains

noncomputable section ModTwoChainCoordinates

/-!

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/

section
open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace OMA.OssermanSphereHomology

abbrev modTwoSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def simplexFace (n : Nat) (i : Fin (n + 2)) :
    C(modTwoSimplex n, modTwoSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoSingularGenerator {n : Nat} (s : C(modTwoSimplex n, X)) :
    modTwoCoefficient.{u} ⟶ (modTwoChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def modTwoChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (modTwoChains X).X n ≃ₗ[(ZMod 2)]
      (C(modTwoSimplex n, X) →₀ ULift.{u} (ZMod 2)) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan modTwoCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem coordinates_generator {n : Nat}
    (s : C(modTwoSimplex n, X)) (a : ULift.{u} (ZMod 2)) :
    modTwoChainCoordinates X n (modTwoSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan modTwoCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan modTwoCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (modTwoSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) E
    (e.hom (modTwoSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem generator_comp_d {n : Nat}
    (s : C(modTwoSimplex (n + 1), X)) :
    (CategoryStruct.comp (modTwoSingularGenerator s ) ( (modTwoChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        modTwoSingularGenerator (s.comp (simplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex modTwoCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (simplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := modTwoCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (simplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem generator_comp_map {n : Nat}
    (s : C(modTwoSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (modTwoSingularGenerator s ) (
      (modTwoChainsFunctor.map (TopCat.ofHom f)).f n)) =
        modTwoSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) modTwoCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem mem_subspaceChains_range_iff (A : Set X) (n : Nat)
    (c : (modTwoChains X).X n) :
    c ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom ↔
      ∀ s ∈ (modTwoChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(modTwoSimplex n, A) → C(modTwoSimplex n, X) := fun s => v.comp s
  let i := (modTwoSubspaceChains A).f n
  let EA := modTwoChainCoordinates A n
  let EX := modTwoChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(modTwoSimplex n, X) => k z) h
  have hgen (s : C(modTwoSimplex n, A)) :
      (CategoryStruct.comp (modTwoSingularGenerator s ) ( i)) = modTwoSingularGenerator (f s) :=
    generator_comp_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} (ZMod 2)) (ZMod 2) f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = modTwoSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (coordinates_generator s a).symm
    have hg : i (modTwoSingularGenerator s a) = modTwoSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, coordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (modTwoChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(modTwoSimplex n, X)) :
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

theorem chain_eq_sum_generators (n : Nat)
    (c : (modTwoChains X).X n) :
    c = ∑ s ∈ (modTwoChainCoordinates X n c).support,
      modTwoSingularGenerator s (modTwoChainCoordinates X n c s) := by
  apply (modTwoChainCoordinates X n).injective
  simp only [map_sum]
  calc
    modTwoChainCoordinates X n c =
        ∑ s ∈ (modTwoChainCoordinates X n c).support,
          Finsupp.single s (modTwoChainCoordinates X n c s) :=
      (Finsupp.sum_single (modTwoChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (coordinates_generator s _).symm

end OMA.OssermanSphereHomology
end

end ModTwoChainCoordinates

noncomputable section ModTwoHomologyZero

/-!

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/

section
open CategoryTheory Limits
open scoped Simplicial

universe u

namespace OMA.OssermanSphereHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def modTwoHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    sphereSingularHomology X 0 ⟶ modTwoCoefficient :=
  (TopCat.of X).singularHomology₀ε modTwoCoefficient

def pointClass (x : X) : modTwoCoefficient ⟶ sphereSingularHomology X 0 :=
  (CategoryStruct.comp ((modTwoChains X).liftCycles
    (modTwoSingularGenerator (ContinuousMap.const (modTwoSimplex 0) x))
    0 (by simp) (by simp) ) ( (modTwoChains X).homologyπ 0))

theorem pointClass_augmentation (x : X) :
    (CategoryStruct.comp (pointClass x ) ( modTwoHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    modTwoCoefficient _

theorem modTwoHomologyZero_hom_ext {M : ModuleCat.{u} (ZMod 2)}
    (f g : sphereSingularHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (pointClass x ) ( f)) = (CategoryStruct.comp (pointClass x ) ( g))) : f = g := by
  let K := modTwoChains X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (modTwoSimplex 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (modTwoSingularGenerator s ) ( e.inv)) =
      K.liftCycles (modTwoSingularGenerator s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (modTwoSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (modTwoSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (modTwoSingularGenerator s), hl,
    ← Category.assoc (modTwoSingularGenerator s), hl, hs]
  exact h (s default)

theorem modTwoPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (pointClass x ) ( HomologicalComplex.homologyMap
        (modTwoChainsFunctor.map (TopCat.ofHom f)) 0)) = pointClass (f x) := by
  let F := modTwoChainsFunctor.map (TopCat.ofHom f)
  let sx := modTwoSingularGenerator (ContinuousMap.const (modTwoSimplex 0) x)
  let sy := modTwoSingularGenerator (ContinuousMap.const (modTwoSimplex 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact generator_comp_map (ContinuousMap.const (modTwoSimplex 0) x) f
  have hl : (modTwoChains Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (modTwoChains Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((modTwoChains Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((modTwoChains X).liftCycles sx 0 (by simp) (by simp) ) (
      (modTwoChains X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((modTwoChains Y).liftCycles sy 0 (by simp) (by simp) ) (
      (modTwoChains Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem augmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      modTwoHomologyZeroAugmentation Y)) = modTwoHomologyZeroAugmentation X := by
  apply modTwoHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, modTwoPointClass_map,
    pointClass_augmentation, pointClass_augmentation]

theorem modTwoHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (modTwoHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε modTwoCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def modTwoHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (modTwoHomologyZeroAugmentation X) := by
  let := modTwoHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (modTwoHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (augmentation_natural f)

end OMA.OssermanSphereHomology
end

end ModTwoHomologyZero

noncomputable section ModTwoZeroSphere

/-!

The two point classes give two free mod-two coordinates. Augmentation is
their sum, whose kernel is the mod-two module generated by their difference.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.OssermanSphereHomology

private def boolPairSum :
    ModuleCat.of (ZMod 2) (Bool → ULift.{u} (ZMod 2)) ⟶ modTwoCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} (ZMod 2)) →ₗ[(ZMod 2)] ULift.{u} (ZMod 2)) +
      LinearMap.proj true)

private def modTwoPairSumKernelIso : kernel boolPairSum.{u} ≅ modTwoCoefficient := by
  let e : LinearMap.ker boolPairSum.{u}.hom ≃ₗ[(ZMod 2)] ULift.{u} (ZMod 2) :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer boolPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel isomorphic to the coefficient module. -/
def modTwoTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (modTwoHomologyZeroAugmentation X) ≅ modTwoCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} (ZMod 2) := fun _ => modTwoCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of (ZMod 2) (ZerothHomotopy X →₀ ULift.{u} (ZMod 2)) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ULift.{u} (ZMod 2)) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of (ZMod 2) (ZerothHomotopy X →₀ ULift.{u} (ZMod 2)) ≅
      ModuleCat.of (ZMod 2) (Bool → ULift.{u} (ZMod 2)) :=
    ((Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) e).trans
      (Finsupp.linearEquivFunOnFinite (ZMod 2) (ULift.{u} (ZMod 2)) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso modTwoCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( boolPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 modTwoCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := (ZMod 2)) (M := ULift.{u} (ZMod 2))) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ULift.{u} (ZMod 2)) Bool)
        ((Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite (ZMod 2) (ULift.{u} (ZMod 2)) Bool)
        ((Finsupp.domLCongr (R := (ZMod 2)) (M := ULift.{u} (ZMod 2)) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (modTwoHomologyZeroAugmentation X ) ( (Iso.refl modTwoCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( boolPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change modTwoHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( boolPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id modTwoCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ modTwoPairSumKernelIso

private def modTwoZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

private def modTwoRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

private def zeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans modTwoRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit mod-two base of sphere homology. -/
def modTwoZeroSphereAugmentationKernelIso :
    kernel (modTwoHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ modTwoCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool zeroSphereEquivBool.symm
  exact modTwoTwoComponentsAugmentationKernelIso S
    ((modTwoZerothHomotopyEquivOfTotallyDisconnected S).trans zeroSphereEquivBool)

end OMA.OssermanSphereHomology
end

end ModTwoZeroSphere

noncomputable section ModTwoSmallChains

/-!

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IsSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(modTwoSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def modTwoSmallChains (U : I → Set X) (n : Nat) :
    Submodule (ZMod 2) ((modTwoChains X).X n) :=
  Submodule.span (ZMod 2) (Set.range (fun s : {s : C(modTwoSimplex n, X) //
    IsSmallSimplex U s} => modTwoSingularGenerator s.val (ULift.up 1)))

def smallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) Nat := by
  have hpres (i j : Nat) (c : modTwoSmallChains U i) :
      (modTwoChains X).d i j c.val ∈ modTwoSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : modTwoSmallChains U (j + 1) ≤
          (modTwoSmallChains U j).comap ((modTwoChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (modTwoChains X).d (j + 1) j
          (modTwoSingularGenerator s.val (ULift.up 1)) ∈ modTwoSmallChains U j
        let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X j) →+
            (modTwoChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (generator_comp_d s.val)
        rw [map_sum] at he
        change (modTwoChains X).d (j + 1) j
          (modTwoSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (modTwoSmallChains U j).toAddSubgroup.zsmul_mem
        change modTwoSingularGenerator (s.val.comp (simplexFace j k))
          (ULift.up 1) ∈ modTwoSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (simplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨simplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(modTwoChains X).shape i j hij]
      exact (modTwoSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} (ZMod 2) := fun n =>
    letI : Module (ZMod 2) (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    ModuleCat.of (ZMod 2) (modTwoSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module (ZMod 2) (modTwoSmallChains U i) := (modTwoSmallChains U i).module
    letI : Module (ZMod 2) (modTwoSmallChains U j) := (modTwoSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (modTwoSmallChains U j)
      (((modTwoChains X).d i j).hom.domRestrict (modTwoSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (modTwoChains X).d i j c.val = 0
    rw [(modTwoChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (modTwoChains X).d j k ((modTwoChains X).d i j c.val) = 0
    exact congrArg (fun f : (modTwoChains X).X i ⟶ (modTwoChains X).X k =>
      f c.val) ((modTwoChains X).d_comp_d i j k)

def smallInclusion (U : I → Set X) :
    smallChainComplex U ⟶ modTwoChains X where
  f n := by
    letI : Module (ZMod 2) (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    exact ModuleCat.ofHom (modTwoSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem modTwoSmallChainInclusion_mono (U : I → Set X) :
    Mono (smallInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end OMA.OssermanSphereHomology
end

end ModTwoSmallChains

noncomputable section ModTwoChainSupport

/-!

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem coordinates_map (f : C(X, Y)) (n : Nat)
    (c : (modTwoChains X).X n) :
    modTwoChainCoordinates Y n ((modTwoChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (modTwoChainCoordinates X n c) := by
  let EX := modTwoChainCoordinates X n
  let EY := modTwoChainCoordinates Y n
  let q := (modTwoChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} (ZMod 2)) (ZMod 2) (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = modTwoSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (coordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (modTwoSingularGenerator s a) = modTwoSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (generator_comp_map s f)
    rw [hq, coordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem modTwoSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(modTwoSimplex n, X)) (hs : IsSmallSimplex U s)
    (a : ULift.{u} (ZMod 2)) : modTwoSingularGenerator s a ∈ modTwoSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    apply ULift.ext
    simp
  rw [ha, LinearMap.map_smul]
  apply (modTwoSmallChains U n).smul_mem _
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem mem_small_of_support (U : I → Set X) (n : Nat)
    (c : (modTwoChains X).X n)
    (hc : ∀ s ∈ (modTwoChainCoordinates X n c).support, IsSmallSimplex U s) :
    c ∈ modTwoSmallChains U n := by
  rw [chain_eq_sum_generators n c]
  apply Submodule.sum_mem
  intro s hs
  exact modTwoSingularGenerator_mem_small U s (hc s hs) _

theorem modTwoSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : modTwoSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply mem_small_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem smallInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (smallInclusion U) := by
  have hdeg (n : Nat) : IsIso ((smallInclusion U).f n) := by
    let : Mono ((smallInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((smallInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [modTwoSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem subspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((modTwoSubspaceChains A).f n).hom ≤ modTwoSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply mem_small_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := coordinates_map v n c
  change modTwoChainCoordinates X n ((modTwoSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem generator_mem_subspaceChains_range (A : Set X) {n : Nat}
    (s : C(modTwoSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} (ZMod 2)) :
    modTwoSingularGenerator s a ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom := by
  classical
  apply (mem_subspaceChains_range_iff A n _).mpr
  rw [coordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem modTwoSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (modTwoChains B).X n) :
    (modTwoSubspaceChains B).f n c ∈ LinearMap.range ((modTwoSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((modTwoSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(modTwoSimplex n, B) → C(modTwoSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(modTwoSimplex n, X) => q z) h
  rw [mem_subspaceChains_range_iff, mem_subspaceChains_range_iff]
  have hcoord := coordinates_map v n c
  change modTwoChainCoordinates X n ((modTwoSubspaceChains B).f n c) =
    Finsupp.mapDomain g (modTwoChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (modTwoChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (modTwoChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem modTwoSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    modTwoSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((modTwoSubspaceChains A).f n).hom ⊔
        LinearMap.range ((modTwoSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (generator_mem_subspaceChains_range B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (generator_mem_subspaceChains_range A s.val hb _)
  · apply sup_le
    · exact subspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact subspaceChains_range_le_small _ B false (fun _ h => h) n

end OMA.OssermanSphereHomology
end

end ModTwoChainSupport

noncomputable section ModTwoOrderedChains

/-!

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/

section
open scoped BigOperators

universe u v w

namespace OMA.OssermanSphereHomology

abbrev modTwoOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ (ZMod 2)

def modTwoOrderedBoundary (V : Type u) (k : Nat) :
    modTwoOrderedChains V (k + 1) →ₗ[(ZMod 2)] modTwoOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def orderedCone {V : Type u} (k : Nat) (b : V) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V (k + 1) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2)
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def modTwoOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains W k :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun v : Fin k → V => f ∘ v)

theorem orderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : (ZMod 2)) :
    modTwoOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [modTwoOrderedBoundary, Finsupp.lmapDomain_apply]

theorem orderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : (ZMod 2)) :
    orderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [orderedCone, Finsupp.lmapDomain_apply]

theorem orderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : (ZMod 2)) :
    modTwoOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [modTwoOrderedMap, Finsupp.lmapDomain_apply]

theorem orderedBoundary_cone_zero {V : Type u} (b : V)
    (c : modTwoOrderedChains V 0) :
    modTwoOrderedBoundary V 0 (orderedCone 0 b c) = c := by
  have h : (modTwoOrderedBoundary V 0).comp (orderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedBoundary V 0 (orderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [orderedCone_single, orderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem orderedBoundary_cone {V : Type u} (k : Nat) (b : V)
    (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedBoundary V (k + 1) (orderedCone (k + 1) b c) =
      c - orderedCone k b (modTwoOrderedBoundary V k c) := by
  have h : (modTwoOrderedBoundary V (k + 1)).comp (orderedCone (k + 1) b) =
      LinearMap.id - (orderedCone k b).comp (modTwoOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedBoundary V (k + 1)
        (orderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - orderedCone k b
        (modTwoOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [orderedCone_single, orderedBoundary_single,
      orderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_zsmul, orderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem orderedBoundary_squared {V : Type u} (k : Nat)
    (c : modTwoOrderedChains V (k + 2)) :
    modTwoOrderedBoundary V k (modTwoOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (modTwoOrderedBoundary V 0).comp (modTwoOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change modTwoOrderedBoundary V 0
          (modTwoOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            orderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [orderedCone_single, Fin.cons_self_tail]
        rw [hv, orderedBoundary_cone, map_sub,
          orderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (modTwoOrderedBoundary V (k + 1)).comp
          (modTwoOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change modTwoOrderedBoundary V (k + 1)
          (modTwoOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            orderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [orderedCone_single, Fin.cons_self_tail]
        rw [hv, orderedBoundary_cone, map_sub,
          orderedBoundary_cone, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem orderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedMap k f (modTwoOrderedBoundary V k c) =
      modTwoOrderedBoundary W k (modTwoOrderedMap (k + 1) f c) := by
  have h : (modTwoOrderedMap k f).comp (modTwoOrderedBoundary V k) =
      (modTwoOrderedBoundary W k).comp (modTwoOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedMap k f (modTwoOrderedBoundary V k (Finsupp.single v a)) =
      modTwoOrderedBoundary W k (modTwoOrderedMap (k + 1) f (Finsupp.single v a))
    rw [orderedBoundary_single, map_sum, orderedMap_single,
      orderedBoundary_single]
    simp only [map_zsmul, orderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem orderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap (k + 1) f (orderedCone k b c) =
      orderedCone k (f b) (modTwoOrderedMap k f c) := by
  have h : (modTwoOrderedMap (k + 1) f).comp (orderedCone k b) =
      (orderedCone k (f b)).comp (modTwoOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change modTwoOrderedMap (k + 1) f (orderedCone k b (Finsupp.single v a)) =
      orderedCone k (f b) (modTwoOrderedMap k f (Finsupp.single v a))
    rw [orderedCone_single, orderedMap_single,
      orderedMap_single, orderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end OMA.OssermanSphereHomology
end

end ModTwoOrderedChains

noncomputable section ModTwoOrderedSubdivision

/-!

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/

section
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

def modTwoOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V k :=
  Nat.rec (motive := fun k => modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum (ZMod 2) (fun v : Fin (k + 1) → V =>
      (LinearMap.id : (ZMod 2) →ₗ[(ZMod 2)] (ZMod 2)).smulRight
        (orderedCone k (b k v)
          (S (modTwoOrderedBoundary V k (Finsupp.single v 1)))))) k

def modTwoOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      modTwoOrderedChains V k →ₗ[(ZMod 2)] modTwoOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum (ZMod 2) (fun v : Fin (k + 1) → V =>
      (LinearMap.id : (ZMod 2) →ₗ[(ZMod 2)] (ZMod 2)).smulRight
        (orderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (modTwoOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem subdivision_zero :
    modTwoOrderedSubdivision b 0 = LinearMap.id := rfl

theorem orderedSubdivision_single (k : Nat)
    (v : Fin (k + 1) → V) :
    modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      orderedCone k (b k v)
        (modTwoOrderedSubdivision b k
          (modTwoOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [modTwoOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem orderedPrism_zero : modTwoOrderedPrism b 0 = 0 := rfl

theorem orderedPrism_single (k : Nat)
    (v : Fin (k + 1) → V) :
    modTwoOrderedPrism b (k + 1) (Finsupp.single v 1) =
      orderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          modTwoOrderedPrism b k
            (modTwoOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [modTwoOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem subdivision_singleton_eq_id
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    modTwoOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change modTwoOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [orderedSubdivision_single, subdivision_zero]
  change orderedCone 0 (b 0 v)
    (modTwoOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [orderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, orderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : (ZMod 2)))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem modTwoOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    modTwoOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change modTwoOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [orderedPrism_single, subdivision_singleton_eq_id b hb,
    orderedPrism_zero]
  simp

theorem orderedBoundary_subdivision (k : Nat)
    (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedBoundary V k (modTwoOrderedSubdivision b (k + 1) c) =
      modTwoOrderedSubdivision b k (modTwoOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (modTwoOrderedBoundary V 0).comp (modTwoOrderedSubdivision b 1) =
          (modTwoOrderedSubdivision b 0).comp (modTwoOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V 0
          (modTwoOrderedSubdivision b 1 (Finsupp.single v 1)) =
            modTwoOrderedSubdivision b 0
              (modTwoOrderedBoundary V 0 (Finsupp.single v 1))
        rw [orderedSubdivision_single, orderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (modTwoOrderedBoundary V (k + 1)).comp
          (modTwoOrderedSubdivision b (k + 2)) =
          (modTwoOrderedSubdivision b (k + 1)).comp
            (modTwoOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V (k + 1)
          (modTwoOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            modTwoOrderedSubdivision b (k + 1)
              (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [orderedSubdivision_single, orderedBoundary_cone,
          ih, orderedBoundary_squared, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedPrism_boundary (k : Nat)
    (c : modTwoOrderedChains V (k + 1)) :
    modTwoOrderedBoundary V (k + 1) (modTwoOrderedPrism b (k + 1) c) +
      modTwoOrderedPrism b k (modTwoOrderedBoundary V k c) =
        c - modTwoOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (modTwoOrderedBoundary V 1).comp (modTwoOrderedPrism b 1) +
          (modTwoOrderedPrism b 0).comp (modTwoOrderedBoundary V 0) =
          LinearMap.id - modTwoOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V 1
            (modTwoOrderedPrism b 1 (Finsupp.single v 1)) +
          modTwoOrderedPrism b 0 (modTwoOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - modTwoOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [orderedPrism_single, orderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : modTwoOrderedBoundary V 0
            (Finsupp.single v 1 - modTwoOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, orderedBoundary_subdivision, subdivision_zero]
          exact sub_self _
        rw [orderedBoundary_cone, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (modTwoOrderedBoundary V (k + 2)).comp
          (modTwoOrderedPrism b (k + 2)) +
          (modTwoOrderedPrism b (k + 1)).comp (modTwoOrderedBoundary V (k + 1)) =
          LinearMap.id - modTwoOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedBoundary V (k + 2)
            (modTwoOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          modTwoOrderedPrism b (k + 1)
            (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - modTwoOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [orderedBoundary_squared, map_zero, add_zero] at ht
        have hz : modTwoOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - modTwoOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              modTwoOrderedPrism b (k + 1)
                (modTwoOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, orderedBoundary_subdivision, ht, sub_self]
        rw [orderedPrism_single, orderedBoundary_cone,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem orderedMap_subdivision {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap k f (modTwoOrderedSubdivision b k c) =
      modTwoOrderedSubdivision bW k (modTwoOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (modTwoOrderedMap (k + 1) f).comp (modTwoOrderedSubdivision b (k + 1)) =
          (modTwoOrderedSubdivision bW (k + 1)).comp (modTwoOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedMap (k + 1) f
            (modTwoOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          modTwoOrderedSubdivision bW (k + 1)
            (modTwoOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [orderedSubdivision_single, orderedMap_cone, ih,
          orderedMap_boundary, orderedMap_single,
          orderedSubdivision_single, hb]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : modTwoOrderedChains V k) :
    modTwoOrderedMap (k + 1) f (modTwoOrderedPrism b k c) =
      modTwoOrderedPrism bW k (modTwoOrderedMap k f c) := by
  induction k with
  | zero => simp only [orderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (modTwoOrderedMap (k + 2) f).comp (modTwoOrderedPrism b (k + 1)) =
          (modTwoOrderedPrism bW (k + 1)).comp (modTwoOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change modTwoOrderedMap (k + 2) f
            (modTwoOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          modTwoOrderedPrism bW (k + 1)
            (modTwoOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [orderedPrism_single, orderedMap_cone,
          (modTwoOrderedMap (k + 1) f).map_sub,
          (modTwoOrderedMap (k + 1) f).map_sub,
          orderedMap_single, orderedMap_subdivision b bW f hb,
          ih, orderedMap_boundary, orderedMap_single,
          orderedPrism_single, hb]
      exact LinearMap.congr_fun h c

theorem modTwoOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : modTwoOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (modTwoOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (modTwoOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [orderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • orderedCone k (b k v)
        (modTwoOrderedSubdivision b k
          (modTwoOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (modTwoOrderedSubdivision b k
          (modTwoOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end OMA.OssermanSphereHomology
end

end ModTwoOrderedSubdivision

noncomputable section ModTwoSimplexSubdivisionGeometry

/-!

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/

section
open scoped BigOperators

namespace OMA.OssermanSphereHomology

def modTwoSimplexVertices (n : Nat) : Fin (n + 1) → modTwoSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def modTwoSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → modTwoSimplex d) : modTwoSimplex d := by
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

def modTwoSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) :
    C(modTwoSimplex n, modTwoSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem barycenter_apply (d n : Nat)
    (v : Fin (n + 1) → modTwoSimplex d) :
    (modTwoSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem barycenter_singleton (d : Nat) (v : Fin 1 → modTwoSimplex d) :
    modTwoSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [barycenter_apply]

theorem simplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (x : modTwoSimplex n) :
    (modTwoSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem simplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (i : Fin (n + 1)) :
    modTwoSimplexAffine v (modTwoSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [modTwoSimplexAffine, modTwoSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem simplexAffine_vertices (n : Nat) :
    modTwoSimplexAffine (modTwoSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [modTwoSimplexAffine, modTwoSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem modTwoSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → modTwoSimplex d)
    (w : Fin (k + 1) → modTwoSimplex n) :
    (modTwoSimplexAffine v).comp (modTwoSimplexAffine w) =
      modTwoSimplexAffine (fun i => modTwoSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, simplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem simplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → modTwoSimplex d)
    (w : Fin (k + 1) → modTwoSimplex n) :
    modTwoSimplexAffine v (modTwoSimplexBarycenter n k w) =
      modTwoSimplexBarycenter d k (fun i => modTwoSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [simplexAffine_apply, barycenter_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem simplexAffine_comp_face {d n : Nat}
    (v : Fin (n + 2) → modTwoSimplex d) (i : Fin (n + 2)) :
    (modTwoSimplexAffine v).comp (simplexFace n i) =
      modTwoSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, simplexAffine_apply]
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

theorem modTwoSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : modTwoSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (modTwoSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (modTwoSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [barycenter_apply]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (modTwoSimplexBarycenter d n v).val (v j).val ≤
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
      Metric.closedBall (modTwoSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (modTwoSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem modTwoSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : modTwoSimplex n) : dist (modTwoSimplexAffine v x)
      (modTwoSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : modTwoSimplex n) :
      (modTwoSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [simplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem modTwoSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → modTwoSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → modTwoSimplex d)
    (hw : w ∈ (modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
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
      rw [orderedSubdivision_single] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → modTwoSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => modTwoSimplex d)
            (modTwoSimplexBarycenter d (n + 1) v) t)
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (n + 1)
          (modTwoOrderedBoundary (modTwoSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [orderedBoundary_single, map_sum] at ht
      simp only [map_zsmul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (modTwoSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → modTwoSimplex d)
          (hu : Set.range u ⊆ A) : modTwoSimplexBarycenter d m u ∈ A := by
        change (modTwoSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [barycenter_apply, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : (ZMod 2))).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        modTwoOrderedSubdivision_support (modTwoSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (modTwoSimplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        modTwoSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem modTwoSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → modTwoSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → modTwoSimplex d)
    (hw : w ∈ (((modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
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
      let c := ((modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • orderedCone n
        (modTwoSimplexBarycenter d n u)
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) n
          (modTwoOrderedBoundary (modTwoSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (modTwoOrderedSubdivision (modTwoSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [orderedSubdivision_single]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := modTwoSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end OMA.OssermanSphereHomology
end

end ModTwoSimplexSubdivisionGeometry

noncomputable section ModTwoTupleRealization

/-!

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/

section
open CategoryTheory
open scoped BigOperators

universe u v

namespace OMA.OssermanSphereHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def modTwoTupleRealization (d n : Nat) (s : C(modTwoSimplex d, X)) :
    modTwoOrderedChains (modTwoSimplex d) (n + 1) →ₗ[(ZMod 2)]
      (modTwoChains X).X n :=
  letI : MulAction (ZMod 2) ((modTwoChains X).X n) :=
    ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
    (fun v : Fin (n + 1) → modTwoSimplex d =>
      (LinearMap.id : (ZMod 2) →ₗ[(ZMod 2)] (ZMod 2)).smulRight (M := (modTwoChains X).X n)
        (modTwoSingularGenerator (s.comp (modTwoSimplexAffine v)) (ULift.up 1)))

theorem tupleRealization_single (d n : Nat)
    (s : C(modTwoSimplex d, X))
    (v : Fin (n + 1) → modTwoSimplex d) (a : (ZMod 2)) :
    modTwoTupleRealization d n s (Finsupp.single v a) =
      a • modTwoSingularGenerator (s.comp (modTwoSimplexAffine v)) (ULift.up 1) := by
  simp only [modTwoTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]

theorem tupleRealization_boundary (d n : Nat)
    (s : C(modTwoSimplex d, X))
    (c : modTwoOrderedChains (modTwoSimplex d) (n + 2)) :
    (modTwoChains X).d (n + 1) n (modTwoTupleRealization d (n + 1) s c) =
      modTwoTupleRealization d n s
        (modTwoOrderedBoundary (modTwoSimplex d) (n + 1) c) := by
  have h : ((modTwoChains X).d (n + 1) n).hom.comp
        (modTwoTupleRealization d (n + 1) s) =
      (modTwoTupleRealization d n s).comp
        (modTwoOrderedBoundary (modTwoSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (modTwoChains X).d (n + 1) n
        (modTwoTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      modTwoTupleRealization d n s
        (modTwoOrderedBoundary (modTwoSimplex d) (n + 1) (Finsupp.single v 1))
    rw [tupleRealization_single, one_smul,
      orderedBoundary_single, map_sum]
    simp only [map_zsmul, tupleRealization_single, one_smul]
    let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X n) →+
        (modTwoChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (generator_comp_d (s.comp (modTwoSimplexAffine v)))
    rw [map_sum] at hg
    change (modTwoChains X).d (n + 1) n
      (modTwoSingularGenerator (s.comp (modTwoSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (modTwoChains X).X n => ((-1 : Int) ^ i.val) • x)
    change modTwoSingularGenerator
        (s.comp ((modTwoSimplexAffine v).comp (simplexFace n i)))
          (ULift.up 1) =
      modTwoSingularGenerator (s.comp (modTwoSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [simplexAffine_comp_face]
  exact LinearMap.congr_fun h c

theorem tupleRealization_comp_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → modTwoSimplex e) (s : C(modTwoSimplex e, X))
    (c : modTwoOrderedChains (modTwoSimplex d) (n + 1)) :
    modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v)) c =
      modTwoTupleRealization e n s
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v) c) := by
  have h : modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v)) =
      (modTwoTupleRealization e n s).comp
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change modTwoTupleRealization d n (s.comp (modTwoSimplexAffine v))
        (Finsupp.single w a) =
      modTwoTupleRealization e n s
        (modTwoOrderedMap (n + 1) (modTwoSimplexAffine v) (Finsupp.single w a))
    rw [orderedMap_single, tupleRealization_single,
      tupleRealization_single]
    apply congrArg (fun x : (modTwoChains X).X n => a • x)
    change modTwoSingularGenerator
        (s.comp ((modTwoSimplexAffine v).comp (modTwoSimplexAffine w)))
          (ULift.up 1) =
      modTwoSingularGenerator
        (s.comp (modTwoSimplexAffine ((modTwoSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [modTwoSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem tupleRealization_mem_small (U : I → Set X) (d n : Nat)
    (s : C(modTwoSimplex d, X)) (hs : IsSmallSimplex U s)
    (c : modTwoOrderedChains (modTwoSimplex d) (n + 1)) :
    modTwoTupleRealization d n s c ∈ modTwoSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → modTwoSimplex d) (a : (ZMod 2)) :
      modTwoTupleRealization d n s (Finsupp.single v a) ∈
        modTwoSmallChains U n := by
    rw [tupleRealization_single]
    apply (modTwoSmallChains U n).smul_mem _
    apply Submodule.subset_span
    refine ⟨⟨s.comp (modTwoSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨modTwoSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change modTwoTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ modTwoSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end OMA.OssermanSphereHomology
end

end ModTwoTupleRealization

noncomputable section ModTwoSubdivision

/-!

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/

section
open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace OMA.OssermanSphereHomology

def modTwoBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    modTwoChains X ⟶ modTwoChains X := by
  classical
  let R (n : Nat) (s : C(modTwoSimplex n, X)) :=
    modTwoTupleRealization n n s
      (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
        (Finsupp.single (modTwoSimplexVertices n) 1))
  let F (n : Nat) : (modTwoChains X).X n ⟶ (modTwoChains X).X n :=
    letI : MulAction (ZMod 2) ((modTwoChains X).X n) :=
      ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
        (fun s : C(modTwoSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
            (M := (modTwoChains X).X n) (R n s))).comp
        (modTwoChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(modTwoSimplex n, X)) (a : ULift.{u} (ZMod 2)) :
      F n (modTwoSingularGenerator s a) = a.down • R n s := by
    let : MulAction (ZMod 2) ((modTwoChains X).X n) :=
      ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
      (fun t : C(modTwoSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X n) (R n t)))
      (modTwoChainCoordinates X n (modTwoSingularGenerator s a)) = _
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hface (n : Nat) (s : C(modTwoSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (simplexFace n i)) =
        modTwoTupleRealization (n + 1) n s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (modTwoSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := modTwoSimplexVertices (n + 1) ∘ i.succAbove
    have hw : modTwoSimplexAffine w = simplexFace n i := by
      simpa only [w, simplexAffine_vertices, ContinuousMap.id_comp] using
        (simplexAffine_comp_face (modTwoSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → modTwoSimplex n) :
        modTwoSimplexAffine w (modTwoSimplexBarycenter n k v) =
          modTwoSimplexBarycenter (n + 1) k (modTwoSimplexAffine w ∘ v) :=
      simplexAffine_barycenter w v
    have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices n = w := by
      funext j
      exact simplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, tupleRealization_comp_affine,
      orderedMap_subdivision (modTwoSimplexBarycenter n)
        (modTwoSimplexBarycenter (n + 1)) (modTwoSimplexAffine w) hb,
      orderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(modTwoSimplex (n + 1), X)) :
      (modTwoChains X).d (n + 1) n
          (F (n + 1) (modTwoSingularGenerator s (ULift.up 1))) =
        F n ((modTwoChains X).d (n + 1) n
          (modTwoSingularGenerator s (ULift.up 1))) := by
    let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X n) →+
        (modTwoChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (generator_comp_d s)
    rw [map_sum] at hd
    change (modTwoChains X).d (n + 1) n
      (modTwoSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [tupleRealization_boundary, orderedBoundary_subdivision,
      orderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (modTwoSingularGenerator (s.comp (simplexFace n i)))) =
        R n (s.comp (simplexFace n i)) := by
      change F n (modTwoSingularGenerator (s.comp (simplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_smul (ZMod 2) _)
    exact congrArg (fun c : (modTwoChains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (modTwoSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (modTwoChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (modTwoSingularGenerator s ) ( ((CategoryStruct.comp ((modTwoChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    apply ULift.ext
    simp
  change (modTwoChains X).d (j + 1) j (F (j + 1) (modTwoSingularGenerator s a)) =
    F j ((modTwoChains X).d (j + 1) j (modTwoSingularGenerator s a))
  rw [ha]
  simp only [LinearMap.map_smul]
  exact congrArg (fun c : (modTwoChains X).X j => a.down • c) (hunit j s)

def subdivision_homotopy (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (modTwoChains X)) (modTwoBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(modTwoSimplex n, X)) :=
    modTwoTupleRealization n (n + 1) s
      (modTwoOrderedPrism (modTwoSimplexBarycenter n) (n + 1)
        (Finsupp.single (modTwoSimplexVertices n) 1))
  let T (n : Nat) : (modTwoChains X).X n ⟶ (modTwoChains X).X (n + 1) :=
    letI : MulAction (ZMod 2) ((modTwoChains X).X (n + 1)) :=
      ((modTwoChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (modTwoChains X).X (n + 1)) (ZMod 2)
        (fun s : C(modTwoSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
            (M := (modTwoChains X).X (n + 1)) (R n s))).comp
        (modTwoChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (modTwoChains X).X i ⟶ (modTwoChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (modTwoChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(modTwoSimplex n, X)) (a : ULift.{u} (ZMod 2)) :
      T n (modTwoSingularGenerator s a) = a.down • R n s := by
    let : MulAction (ZMod 2) ((modTwoChains X).X (n + 1)) :=
      ((modTwoChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X (n + 1)) (ZMod 2)
      (fun t : C(modTwoSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X (n + 1)) (R n t)))
      (modTwoChainCoordinates X n (modTwoSingularGenerator s a)) = _
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    rfl
  have hS (n : Nat) (s : C(modTwoSimplex n, X)) :
      (modTwoBarycentricSubdivision X).f n (modTwoSingularGenerator s (ULift.up 1)) =
        modTwoTupleRealization n n s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
            (Finsupp.single (modTwoSimplexVertices n) 1)) := by
    let Q (t : C(modTwoSimplex n, X)) :=
      modTwoTupleRealization n n t
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
          (Finsupp.single (modTwoSimplexVertices n) 1))
    let : MulAction (ZMod 2) ((modTwoChains X).X n) :=
      ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
      (fun t : C(modTwoSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X n) (Q t)))
      (modTwoChainCoordinates X n (modTwoSingularGenerator s (ULift.up 1))) = Q s
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    simp
  have hface (n : Nat) (s : C(modTwoSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (simplexFace n i)) =
        modTwoTupleRealization (n + 1) (n + 1) s
          (modTwoOrderedPrism (modTwoSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (modTwoSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := modTwoSimplexVertices (n + 1) ∘ i.succAbove
    have hw : modTwoSimplexAffine w = simplexFace n i := by
      simpa only [w, simplexAffine_vertices, ContinuousMap.id_comp] using
        (simplexAffine_comp_face (modTwoSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → modTwoSimplex n) :
        modTwoSimplexAffine w (modTwoSimplexBarycenter n k v) =
          modTwoSimplexBarycenter (n + 1) k (modTwoSimplexAffine w ∘ v) :=
      simplexAffine_barycenter w v
    have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices n = w := by
      funext j
      exact simplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, tupleRealization_comp_affine,
      modTwoOrderedPrism_map (modTwoSimplexBarycenter n)
        (modTwoSimplexBarycenter (n + 1)) (modTwoSimplexAffine w) hb,
      orderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(modTwoSimplex n, X)) :
      modTwoSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)
          (modTwoSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (modTwoSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [modTwoOrderedPrism_one _ (barycenter_singleton 0),
            LinearMap.zero_apply, map_zero]
          exact one_smul (ZMod 2) _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change modTwoSingularGenerator s (ULift.up 1) =
          0 + (modTwoChains X).d 1 0 (T 0 (modTwoSingularGenerator s (ULift.up 1))) +
            (modTwoBarycentricSubdivision X).f 0 (modTwoSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [subdivision_singleton_eq_id _ (barycenter_singleton 0)]
        simp only [LinearMap.id_apply, tupleRealization_single,
          one_smul, simplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (modTwoCoefficient.{u} ⟶ (modTwoChains X).X n) →+
            (modTwoChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (generator_comp_d s)
        rw [map_sum] at hd
        change (modTwoChains X).d (n + 1) n
          (modTwoSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((modTwoChains X).d (n + 1) n
            (modTwoSingularGenerator s (ULift.up 1))) =
          modTwoTupleRealization (n + 1) (n + 1) s
            (modTwoOrderedPrism (modTwoSimplexBarycenter (n + 1)) (n + 1)
              (modTwoOrderedBoundary (modTwoSimplex (n + 1)) (n + 1)
                (Finsupp.single (modTwoSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, orderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (modTwoSingularGenerator (s.comp (simplexFace n i)))) =
              R n (s.comp (simplexFace n i)) := by
            change T n
              (modTwoSingularGenerator (s.comp (simplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_smul (ZMod 2) _)
          exact congrArg (fun c : (modTwoChains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (modTwoTupleRealization (n + 1) (n + 1) s)
          (modTwoOrderedPrism_boundary (modTwoSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (modTwoSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, tupleRealization_single, one_smul,
          simplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change modTwoSingularGenerator s (ULift.up 1) =
          T n ((modTwoChains X).d (n + 1) n (modTwoSingularGenerator s (ULift.up 1))) +
            (modTwoChains X).d (n + 2) (n + 1)
              (T (n + 1) (modTwoSingularGenerator s (ULift.up 1))) +
            (modTwoBarycentricSubdivision X).f (n + 1)
              (modTwoSingularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [tupleRealization_boundary]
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
    change (CategoryStruct.comp (modTwoSingularGenerator s ) ( 𝟙 ((modTwoChains X).X n))) =
      (CategoryStruct.comp (modTwoSingularGenerator s ) (
        (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
      apply ULift.ext
      simp
    change modTwoSingularGenerator s a =
      (dNext n P + prevD n P + (modTwoBarycentricSubdivision X).f n)
        (modTwoSingularGenerator s a)
    rw [ha]
    simp only [LinearMap.map_smul]
    exact congrArg (fun c : (modTwoChains X).X n => a.down • c) (hunit n s)

def iteratedSubdivision (X : Type u) [TopologicalSpace X] (k : Nat) :
    modTwoChains X ⟶ modTwoChains X :=
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def iteratedSubdivision_homotopy (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (modTwoChains X)) (iteratedSubdivision X k) := by
  classical
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  let T := subdivision_homotopy X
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
  have hc (r i : Nat) : 𝟙 ((modTwoChains X).X i) =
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

theorem subdivision_preserves_small (U : I → Set X) (n : Nat)
    (c : (modTwoChains X).X n) (hc : c ∈ modTwoSmallChains U n) :
    (modTwoBarycentricSubdivision X).f n c ∈ modTwoSmallChains U n := by
  have hle : modTwoSmallChains U n ≤
      (modTwoSmallChains U n).comap ((modTwoBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (modTwoBarycentricSubdivision X).f n
      (modTwoSingularGenerator s.val (ULift.up 1)) ∈ modTwoSmallChains U n
    have hS : (modTwoBarycentricSubdivision X).f n
        (modTwoSingularGenerator s.val (ULift.up 1)) =
      modTwoTupleRealization n n s.val
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
          (Finsupp.single (modTwoSimplexVertices n) 1)) := by
      let Q (t : C(modTwoSimplex n, X)) :=
        modTwoTupleRealization n n t
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter n) (n + 1)
            (Finsupp.single (modTwoSimplexVertices n) 1))
      let : MulAction (ZMod 2) ((modTwoChains X).X n) :=
        ((modTwoChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (modTwoChains X).X n) (ZMod 2)
        (fun t : C(modTwoSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
            (M := (modTwoChains X).X n) (Q t)))
        (modTwoChainCoordinates X n (modTwoSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [coordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      simp
    rw [hS]
    exact tupleRealization_mem_small U n n s.val s.property _
  exact hle hc

theorem modTwoIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (modTwoChains X).X i) (hc : c ∈ modTwoSmallChains U i) :
    (iteratedSubdivision_homotopy X k).hom i j c ∈ modTwoSmallChains U j := by
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (modTwoChains X).X n)
      (hc : c ∈ modTwoSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ modTwoSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact subdivision_preserves_small U n _ ih
  have hT (a b : Nat) (c : (modTwoChains X).X a)
      (hc : c ∈ modTwoSmallChains U a) :
      (subdivision_homotopy X).hom a b c ∈ modTwoSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : modTwoSmallChains U a ≤ (modTwoSmallChains U (a + 1)).comap
          ((subdivision_homotopy X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (subdivision_homotopy X).hom a (a + 1)
          (modTwoSingularGenerator s.val (ULift.up 1)) ∈ modTwoSmallChains U (a + 1)
        have hgen : (subdivision_homotopy X).hom a (a + 1)
            (modTwoSingularGenerator s.val (ULift.up 1)) =
          modTwoTupleRealization a (a + 1) s.val
            (modTwoOrderedPrism (modTwoSimplexBarycenter a) (a + 1)
              (Finsupp.single (modTwoSimplexVertices a) 1)) := by
          let Q (t : C(modTwoSimplex a, X)) :=
            modTwoTupleRealization a (a + 1) t
              (modTwoOrderedPrism (modTwoSimplexBarycenter a) (a + 1)
                (Finsupp.single (modTwoSimplexVertices a) 1))
          let : MulAction (ZMod 2) ((modTwoChains X).X (a + 1)) :=
            ((modTwoChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [subdivision_homotopy, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (modTwoChains X).X (a + 1)) (ZMod 2)
            (fun t : C(modTwoSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
                (M := (modTwoChains X).X (a + 1)) (Q t)))
            (modTwoChainCoordinates X a (modTwoSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [coordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          simp
        rw [hgen]
        exact tupleRealization_mem_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(subdivision_homotopy X).zero a b hab]
      exact (modTwoSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (subdivision_homotopy X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem exists_small_iterate (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (modTwoChains X).X n) :
    ∃ k : Nat, (iteratedSubdivision X k).f n c ∈ modTwoSmallChains U n := by
  let S : CategoryTheory.End (modTwoChains X) :=
    CategoryTheory.End.of (modTwoBarycentricSubdivision X)
  have hS (m : Nat) (s : C(modTwoSimplex m, X)) :
      (modTwoBarycentricSubdivision X).f m (modTwoSingularGenerator s (ULift.up 1)) =
        modTwoTupleRealization m m s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter m) (m + 1)
            (Finsupp.single (modTwoSimplexVertices m) 1)) := by
    let Q (t : C(modTwoSimplex m, X)) :=
      modTwoTupleRealization m m t
        (modTwoOrderedSubdivision (modTwoSimplexBarycenter m) (m + 1)
          (Finsupp.single (modTwoSimplexVertices m) 1))
    let : MulAction (ZMod 2) ((modTwoChains X).X m) :=
      ((modTwoChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (modTwoChains X).X m) (ZMod 2)
      (fun t : C(modTwoSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[(ZMod 2)] (ZMod 2)).toLinearMap.smulRight
          (M := (modTwoChains X).X m) (Q t)))
      (modTwoChainCoordinates X m (modTwoSingularGenerator s (ULift.up 1))) = Q s
    rw [coordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    simp
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(modTwoSimplex d, X))
      (b : modTwoOrderedChains (modTwoSimplex d) (m + 1)) :
      (modTwoBarycentricSubdivision X).f m (modTwoTupleRealization d m s b) =
        modTwoTupleRealization d m s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1) b) := by
    have he : ((modTwoBarycentricSubdivision X).f m).hom.comp
          (modTwoTupleRealization d m s) =
        (modTwoTupleRealization d m s).comp
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (modTwoBarycentricSubdivision X).f m
          (modTwoTupleRealization d m s (Finsupp.single w 1)) =
        modTwoTupleRealization d m s
          (modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → modTwoSimplex m) :
          modTwoSimplexAffine w (modTwoSimplexBarycenter m k v) =
            modTwoSimplexBarycenter d k (modTwoSimplexAffine w ∘ v) :=
        simplexAffine_barycenter w v
      have hvertex : modTwoSimplexAffine w ∘ modTwoSimplexVertices m = w := by
        funext i
        exact simplexAffine_vertex w i
      rw [tupleRealization_single, one_smul, hS,
        tupleRealization_comp_affine,
        orderedMap_subdivision (modTwoSimplexBarycenter m)
          (modTwoSimplexBarycenter d) (modTwoSimplexAffine w) hb,
        orderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(modTwoSimplex d, X))
      (b : modTwoOrderedChains (modTwoSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (modTwoTupleRealization d m s b) =
        modTwoTupleRealization d m s
          ((modTwoOrderedSubdivision (modTwoSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (modTwoBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (modTwoTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (modTwoChains X).X m)
      (hb : b ∈ modTwoSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ modTwoSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact subdivision_preserves_small U m _ ih
  have hgen (s : C(modTwoSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (modTwoSingularGenerator s (ULift.up 1)) ∈ modTwoSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (modTwoSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IsSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (modTwoSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change modTwoSingularGenerator s (ULift.up 1) ∈ modTwoSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (modTwoSimplex (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (modTwoOrderedSubdivision (modTwoSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (modTwoSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (modTwoSimplexVertices (m + 1) i)
              (modTwoSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (modTwoSimplexVertices (m + 1) i).property
            (modTwoSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → modTwoSimplex (m + 1)) (hw : w ∈ b.support) :
            IsSmallSimplex U (s.comp (modTwoSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              modTwoSimplexSubdivision_iterate_mesh r (modTwoSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (modTwoSimplexAffine w z) (w 0) < δ
          have hd := modTwoSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (modTwoSimplexVertices (m + 1) 0)
          rw [simplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : modTwoTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (modTwoSimplexVertices (m + 1)) 1) =
              modTwoSingularGenerator s (ULift.up 1) := by
          rw [tupleRealization_single, one_smul,
            simplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change modTwoTupleRealization (m + 1) (m + 1) s b ∈ modTwoSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change modTwoTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ modTwoSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [tupleRealization_single]
        apply (modTwoSmallChains U (m + 1)).smul_mem _
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (modTwoChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ modTwoSmallChains U n
  rw [chain_eq_sum_generators n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := modTwoChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (modTwoSingularGenerator s a) ∈ _
  rw [ha]
  simp only [LinearMap.map_smul]
  apply (modTwoSmallChains U n).smul_mem _
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end OMA.OssermanSphereHomology
end

end ModTwoSubdivision

noncomputable section ModTwoSmallHomology

/-!

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/

section
open CategoryTheory Limits

universe u v

namespace OMA.OssermanSphereHomology

private theorem homologyClass_zero_iff_boundary
    (K : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat) (n : Nat) (z : K.cycles n) :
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

private theorem modTwoSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (modTwoChains X).X n)
    (hc : (modTwoChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ modTwoSmallChains U n)
    (b : (modTwoChains X).X (n + 1))
    (hb : (modTwoChains X).d (n + 1) n b = c) :
    ∃ b' : (modTwoChains X).X (n + 1),
      b' ∈ modTwoSmallChains U (n + 1) ∧
      (modTwoChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := exists_small_iterate U hU hcover (n + 1) b
  let K := modTwoChains X
  let S := iteratedSubdivision X k
  let H := iteratedSubdivision_homotopy X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (modTwoSmallChains U (n + 1)).add_mem hk
      (modTwoIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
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

/-- The inclusion of small mod-two chains induces an isomorphism in every degree. -/
theorem modTwoSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (smallInclusion U) n) := by
  let K := modTwoChains X
  let L := smallChainComplex U
  let f := smallInclusion U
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
    obtain ⟨b, hb⟩ := (homologyClass_zero_iff_boundary K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := modTwoSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (homologyClass_zero_iff_boundary L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := exists_small_iterate U hU hcover n (K.iCycles n z)
    let S := iteratedSubdivision X k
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
        (iteratedSubdivision_homotopy X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same mod-two homology. -/
theorem smallInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (smallInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact modTwoSmallChainInclusion_homology_isIso U hU hcover n

end OMA.OssermanSphereHomology
end

end ModTwoSmallHomology

noncomputable section ModTwoSmallRelativeChains

/-!

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/

section
open CategoryTheory Limits

universe u v

namespace OMA.OssermanSphereHomology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem modTwoSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (modTwoChains A).X n)
    (hc : c ∈ modTwoSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (modTwoSubspaceChains A).f n c ∈ modTwoSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : modTwoSmallChains V n ≤
      (modTwoSmallChains U n).comap ((modTwoSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (generator_comp_map s.val v)
    change (modTwoSubspaceChains A).f n (modTwoSingularGenerator s.val (ULift.up 1)) =
      modTwoSingularGenerator (v.comp s.val) (ULift.up 1) at he
    change (modTwoSubspaceChains A).f n (modTwoSingularGenerator s.val (ULift.up 1))
      ∈ modTwoSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def smallSubspaceInclusion (U : I → Set X) (A : Set X) :
    smallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      smallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module (ZMod 2) (modTwoSmallChains V n) := (modTwoSmallChains V n).module
    letI : Module (ZMod 2) (modTwoSmallChains U n) := (modTwoSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (modTwoSmallChains U n)
      (((modTwoSubspaceChains A).f n).hom.domRestrict (modTwoSmallChains V n))
      (fun c => modTwoSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((modTwoSubspaceChains A).comm i j)

theorem smallSubspaceInclusion_compare (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (smallSubspaceInclusion U A ) ( smallInclusion U)) =
      (CategoryStruct.comp (smallInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        modTwoSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem modTwoSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (smallSubspaceInclusion U A) := by
  let : Mono (modTwoSubspaceChains A) := subspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((modTwoSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev smallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} (ZMod 2)) Nat :=
  cokernel (smallSubspaceInclusion U A)

abbrev smallRelativeProjection (U : I → Set X) (A : Set X) :
    smallChainComplex U ⟶ smallRelativeChains U A :=
  cokernel.π (smallSubspaceInclusion U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def smallRelativeComparison (U : I → Set X) (A : Set X) :
    smallRelativeChains U A ⟶ relativeChains A :=
  cokernel.map (smallSubspaceInclusion U A) (modTwoSubspaceChains A)
    (smallInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (smallInclusion U) (smallSubspaceInclusion_compare U A)

theorem smallRelativeProjection_compare (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (smallRelativeProjection U A ) ( smallRelativeComparison U A)) =
      (CategoryStruct.comp (smallInclusion U ) ( relativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative mod-two homology for every open cover. -/
theorem modTwoSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (smallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (smallSubspaceInclusion U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := modTwoSmallSubspaceChains_mono U A }
  let φ : S ⟶ relativeChainSequence A :=
    { τ₁ := smallInclusion V
      τ₂ := smallInclusion U
      τ₃ := smallRelativeComparison U A
      comm₁₂ := smallSubspaceInclusion_compare U A
      comm₂₃ := (smallRelativeProjection_compare U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (relativeChainSequence_shortExact A)
    (smallInclusion_quasiIso V hV hcoverV)
    (smallInclusion_quasiIso U hU hcover)

theorem modTwoSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (smallRelativeComparison U A) n) := by
  let := modTwoSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end OMA.OssermanSphereHomology
end

end ModTwoSmallRelativeChains

noncomputable section ModTwoExcision

/-!

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.OssermanSphereHomology

private theorem modTwoCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat}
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
  have hker {C D : ChainComplex (ModuleCat.{u} (ZMod 2)) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} (ZMod 2)) (ComplexShape.down Nat) n)) d hd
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

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem modTwo_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := smallInclusion UA
  let jB := smallInclusion UB
  let j := smallInclusion U
  let : IsIso jA := smallInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := smallInclusion_isIso_of_univ UB false hUB
  let f := modTwoSubspaceChains AB
  let g := smallSubspaceInclusion U A
  let q := (CategoryStruct.comp (inv jB ) ( smallSubspaceInclusion U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := modTwoChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( modTwoSubspaceChains A)) :=
    smallSubspaceInclusion_compare U A
  have hq : (CategoryStruct.comp (q ) ( j)) = modTwoSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, smallSubspaceInclusion_compare U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( modTwoSubspaceChains B)) = (CategoryStruct.comp (t ) ( modTwoSubspaceChains A)) := by
    change (CategoryStruct.comp (modTwoChainsFunctor.map _ ) ( modTwoChainsFunctor.map _)) =
      (CategoryStruct.comp (modTwoChainsFunctor.map _ ) ( modTwoChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := modTwoSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (modTwoChains B).X m) :
      j.f m (q.f m b) = (modTwoSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (smallChainComplex UA).X m) :
      j.f m (g.f m a') = (modTwoSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (smallChainComplex U).X m) :
      ∃ (b : (modTwoChains B).X m) (c : (smallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((modTwoSubspaceChains A).f m).hom ⊔
        LinearMap.range ((modTwoSubspaceChains B).f m).hom := by
      rw [← modTwoSmallChains_two_eq_sup A B m]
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
  have hinter (m : Nat) (b : (modTwoChains B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (modTwoSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := modTwoCokernelMap_isIso f g p q w hspan hinter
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
  let c := smallRelativeComparison U A
  have hr : (CategoryStruct.comp (relativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( smallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = relativeChainsMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (relativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      smallRelativeProjection_compare, ← Category.assoc, hq]
    exact (modTwoRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    modTwoSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end OMA.OssermanSphereHomology
end

end ModTwoExcision

noncomputable section ModTwoCoverHomology

/-!

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/

section
open CategoryTheory Limits

universe u

namespace OMA.OssermanSphereHomology

variable {X : Type u} [TopologicalSpace X]

theorem modTwoSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  change HomologicalComplex.homologyMap (modTwoChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (modTwoChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive mod-two homology. -/
theorem modTwoToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (toRelativeHomology A (n + 1)) := by
  let S := relativeChainSequence_shortExact A
  have hA := contractible_homology_zero A (n + 1) (by omega)
  let : Mono (toRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n) :=
    modTwoSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (modTwoSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (toRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def coverHomologySuccIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    sphereSingularHomology X (n + 2) ≅
      sphereSingularHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (toRelativeHomology A (n + 2)) :=
    modTwoToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    modTwo_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (toRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (relativeChainSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (contractible_homology_zero B (n + 2) (by omega))
      (contractible_homology_zero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero mod-two homology. -/
def modTwoContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    sphereSingularHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (modTwoSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (toRelativeHomology A 1) :=
    modTwoToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    modTwo_open_cover_excision A B hA hB hcover 1
  let S := relativeChainSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (contractible_homology_zero B 1 (by omega))
  exact asIso (toRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end OMA.OssermanSphereHomology
end

end ModTwoCoverHomology

noncomputable section ModTwoHomologyEquiv

/-!

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/

section
open CategoryTheory
open scoped ContinuousMap

universe u

namespace OMA.OssermanSphereHomology

def modTwoHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : sphereSingularHomology X n ≅ sphereSingularHomology Y n where
  hom := HomologicalComplex.homologyMap
    (modTwoChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (modTwoChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n

end OMA.OssermanSphereHomology
end

end ModTwoHomologyEquiv

noncomputable section SphereOpenCover

/-!

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/

section
open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace OMA.OssermanSphereHomology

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
theorem puncturedSphereChart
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
  obtain ⟨hA, hz⟩ := puncturedSphereChart (n + 1) p
  obtain ⟨hB, _⟩ := puncturedSphereChart (n + 1) (-p)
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

end OMA.OssermanSphereHomology
end

end SphereOpenCover

noncomputable section ModTwoSphereHomology

/-!

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/

section
open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace OMA.OssermanSphereHomology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OMA.OssermanSphereHomology
end

end ModTwoSphereHomology

noncomputable section ModTwoSphereBase

/-!

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/

section
open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace OMA.OssermanSphereHomology

def modTwoSphereH1Iso :
    sphereSingularHomology (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      modTwoCoefficient := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := modTwoContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := modTwoHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := modTwoHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (modTwoHomologyZeroAugmentation AB) ≅
        kernel (modTwoHomologyZeroAugmentation
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (modTwoHomologyZeroAugmentation AB)
      (modTwoHomologyZeroAugmentation
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (modTwoHomologyZeroAugmentation AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (augmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    modTwoZeroSphereAugmentationKernelIso⟩

end OMA.OssermanSphereHomology
end

end ModTwoSphereBase

namespace OMA.OssermanSphereDual

open CategoryTheory Limits AlgebraicTopology Opposite

noncomputable section

abbrev F := ZMod 2
abbrev V := ModuleCat.{0} F
abbrev R : V := ModuleCat.of F F
abbrev D : Vᵒᵖ ⥤ V := (linearYoneda F V).obj R

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance : PreservesLimitsOfSize.{0, 0} D := by
  let G := forget V
  let : PreservesLimitsOfSize.{0, 0} (D ⋙ G) :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0} (yoneda.obj R))
  exact preservesLimits_of_reflects_of_preserves D G

local instance : PreservesFiniteColimits D := by
  let G := forget₂ V AddCommGrpCat.{0}
  let : Injective R := ⟨fun g f hf => by
    obtain ⟨l, hl⟩ := LinearMap.dualMap_surjective_of_injective
      ((ModuleCat.mono_iff_injective f).mp hf) g.hom
    refine ⟨ModuleCat.ofHom l, ModuleCat.hom_ext ?_⟩
    exact hl⟩
  let : PreservesFiniteColimits (D ⋙ G) :=
    inferInstanceAs (PreservesFiniteColimits
      (preadditiveYonedaObj R ⋙ forget₂ _ AddCommGrpCat.{0}))
  exact preservesFiniteColimits_of_reflects_of_preserves D G

local instance : PreservesColimitsOfSize.{0, 0} D.rightOp :=
  preservesColimitsOfSize_rightOp D

local instance : D.rightOp.PreservesHomology := by
  let := preservesFiniteLimits_rightOp D
  let := preservesFiniteColimits_rightOp D
  infer_instance

def selfDual : D.obj (op R) ≅ R :=
  ({ toFun := fun f => f.hom
     invFun := ModuleCat.ofHom
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } :
     (R ⟶ R) ≃ₗ[F] (F →ₗ[F] F)).trans
      (LinearMap.ringLmapEquivSelf F F F) |>.toModuleIso

def freeIso : sigmaConst.{0}.obj (D.rightOp.obj R) ≅ sigmaConst.obj R ⋙ D.rightOp := by
  refine NatIso.ofComponents (fun I => (PreservesCoproduct.iso D.rightOp (fun _ : I => R)).symm) ?_
  intro I J f
  apply Sigma.hom_ext
  intro i
  change (Sigma.ι _ i ≫ Sigma.map' f (fun _ => 𝟙 _)) ≫
      sigmaComparison D.rightOp (fun _ : J => R) =
    Sigma.ι _ i ≫ (sigmaComparison D.rightOp (fun _ : I => R) ≫
      D.rightOp.map (Sigma.map' f (fun _ => 𝟙 _)))
  rw [Sigma.ι_comp_map', Category.id_comp, ι_comp_sigmaComparison,
    ι_comp_sigmaComparison_assoc, ← D.rightOp.map_comp, Sigma.ι_comp_map', Category.id_comp]

def chainIso (X : TopCat.{0}) :
    ((singularChainComplexFunctor Vᵒᵖ).obj (op R)).obj X ≅
    (D.rightOp.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((singularChainComplexFunctor V).obj R).obj X) := by
  let S := TopCat.toSSet.obj X
  let A := S ⋙ sigmaConst.obj R
  let e := (alternatingFaceMapComplex Vᵒᵖ).mapIso (Functor.isoWhiskerLeft S freeIso)
  have q := Functor.congr_obj (map_alternatingFaceMapComplex D.rightOp) A
  exact ((singularChainComplexFunctor Vᵒᵖ).mapIso selfDual.op).app X ≪≫
    e ≪≫ (eqToIso q).symm

abbrev Cohom (d : ℕ) (X : TopCat.{0}) :=
   (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).leftOp).obj (op X)

abbrev Homol (d : ℕ) (X : TopCat.{0}) :=
   ((singularHomologyFunctor V d).obj R).obj X

def duality (d : ℕ) (X : TopCat.{0}) :
    D.obj (op (Homol d X)) ≅ Cohom d X := by
  let C := ((singularChainComplexFunctor V).obj R).obj X
  exact (((HomologicalComplex.homologyFunctor Vᵒᵖ _ d).mapIso (chainIso X)) ≪≫
    (C.sc d).mapHomologyIso D.rightOp).unop

def chainNat : (singularChainComplexFunctor Vᵒᵖ).obj (op R) ≅
    (singularChainComplexFunctor V).obj R ⋙ D.rightOp.mapHomologicalComplex (ComplexShape.down ℕ) :=
  (singularChainComplexFunctor Vᵒᵖ).mapIso selfDual.op ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft TopCat.toSSet
      ((SimplicialObject.whiskering _ _).mapIso freeIso)) (alternatingFaceMapComplex Vᵒᵖ) ≪≫
    Functor.isoWhiskerLeft (TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj (sigmaConst.obj R))
      (eqToIso (map_alternatingFaceMapComplex D.rightOp).symm)

def exactNat (d : ℕ) : D.rightOp.mapHomologicalComplex (ComplexShape.down ℕ) ⋙
      HomologicalComplex.homologyFunctor Vᵒᵖ _ d ≅
    HomologicalComplex.homologyFunctor V (ComplexShape.down ℕ) d ⋙ D.rightOp :=
  NatIso.ofComponents (fun K => (K.sc d).mapHomologyIso D.rightOp) (fun {K L} f =>
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor V _ d).map f) D.rightOp)

def cohomNat (d : ℕ) : (singularHomologyFunctor Vᵒᵖ d).obj (op R) ≅
    (singularHomologyFunctor V d).obj R ⋙ D.rightOp :=
  Functor.isoWhiskerRight chainNat (HomologicalComplex.homologyFunctor Vᵒᵖ _ d) ≪≫
    Functor.isoWhiskerLeft ((singularChainComplexFunctor V).obj R) (exactNat d)

theorem cohom_epi (d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y)
    (h : Mono (((singularHomologyFunctor V d).obj R).map f)) :
    Epi (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).leftOp.map f.op) := by
  have h1 : Mono (((singularHomologyFunctor V d).obj R ⋙ D.rightOp).map f) := by
    let := preservesFiniteLimits_rightOp D
    change Mono (D.rightOp.map (((singularHomologyFunctor V d).obj R).map f))
    infer_instance
  have h2 : Mono (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).map f) := by
    have e := (cohomNat d).hom.naturality f
    have : Mono (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).map f ≫ (cohomNat d).hom.app Y) := by
      rw [e]
      exact mono_comp _ _
    exact mono_of_mono _ ((cohomNat d).hom.app Y)
  change Epi (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).map f).unop
  infer_instance

theorem cohom_iso (d : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y)
    (h : IsIso (((singularHomologyFunctor V d).obj R).map f)) :
    IsIso (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).leftOp.map f.op) := by
  have h1 : IsIso (((singularHomologyFunctor V d).obj R ⋙ D.rightOp).map f) := by
    change IsIso (D.rightOp.map (((singularHomologyFunctor V d).obj R).map f))
    infer_instance
  have h2 : IsIso (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).map f) :=
    (NatIso.isIso_map_iff (cohomNat d) f).mpr h1
  change IsIso (((singularHomologyFunctor Vᵒᵖ d).obj (op R)).map f).unop
  infer_instance

end

end OMA.OssermanSphereDual

namespace OMA.OssermanSphereHomology

open CategoryTheory Limits AlgebraicTopology Metric
open scoped ContinuousMap

noncomputable section

abbrev Sphere (d : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

def sphereHomologyStep (m k : ℕ) :
    sphereSingularHomology (Sphere (m + 2)) (k + 2) ≅ sphereSingularHomology (Sphere (m + 1)) (k + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (m + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨coverHomologySuccIso A B hA hB hcover k ≪≫
    modTwoHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (k + 1)⟩

def sphereHomologyOne (m : ℕ) :
    sphereSingularHomology (Sphere (m + 1)) 1 ≅ kernel (modTwoHomologyZeroAugmentation (Sphere m)) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover m
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → Sphere (m + 1)) ⁻¹' A
  let eInter : AB ≃ₕ Sphere m :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := modTwoHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
  have he : kernel (modTwoHomologyZeroAugmentation AB) ≅
      kernel (modTwoHomologyZeroAugmentation (Sphere m)) := by
    apply kernel.mapIso _ _ eH0 (Iso.refl _)
    rw [Iso.refl_hom, Category.comp_id]
    exact (augmentation_natural eInter.toFun).symm
  exact ⟨modTwoContractibleCoverHomologyOneIso A B hA hB hcover ≪≫
    modTwoHomologyZeroMapKernelIso iAB ≪≫ he⟩

def sphereTop (m : ℕ) : sphereSingularHomology (Sphere (m + 1)) (m + 1) ≅ modTwoCoefficient := by
  induction m with
  | zero => exact modTwoSphereH1Iso
  | succ m ih => exact sphereHomologyStep m m ≪≫ ih

theorem sphereBelow (k m : ℕ) (h : k < m) :
    IsZero (sphereSingularHomology (Sphere (m + 1)) (k + 1)) := by
  induction k generalizing m with
  | zero =>
    let : PathConnectedSpace (Sphere m) := isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (show 1 < m + 1 by omega)) _ zero_le_one)
    let : IsIso (modTwoHomologyZeroAugmentation (Sphere m)) :=
      modTwoHomologyZeroAugmentation_isIso _
    exact (isZero_kernel_of_mono _).of_iso (sphereHomologyOne m)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact (ih m (by omega)).of_iso (sphereHomologyStep m k)

def homologySphereIso (n d : ℕ) :
    OMA.OssermanSphereDual.Homol d (TopCat.sphere n) ≅ sphereSingularHomology (Sphere n) d := by
  let H := singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) d
  let e : OMA.OssermanSphereDual.R ≅ modTwoCoefficient :=
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm.toModuleIso
  let s : TopCat.sphere n ≅ TopCat.of (Sphere n) := TopCat.isoOfHomeo Homeomorph.ulift
  exact (H.obj _).mapIso s ≪≫ (H.mapIso e).app _

end
end OMA.OssermanSphereHomology

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H3

open CategoryTheory Limits
open OssermanSphereDual OssermanSphereHomology

theorem sphereCohomology (n : ℕ) (hn : 12 ≤ n) :
    IsZero (Cohom (n - 5) (TopCat.sphere (n - 1))) ∧
      ¬ IsZero (Cohom (n - 1) (TopCat.sphere (n - 1))) := by
  have hdim : n - 1 = (n - 2) + 1 := by omega
  have hdeg : n - 5 = (n - 6) + 1 := by omega
  have hv : IsZero (Homol (n - 5) (TopCat.sphere (n - 1))) := by
    rw [hdim, hdeg]
    exact (sphereBelow (n - 6) (n - 2) (by omega)).of_iso (homologySphereIso _ _)
  let e : Homol (n - 1) (TopCat.sphere (n - 1)) ≅ R := by
    rw [hdim]
    exact homologySphereIso _ _ ≪≫ sphereTop _ ≪≫
      (ULift.moduleEquiv : ULift.{0} F ≃ₗ[F] F).toModuleIso
  refine ⟨(D.map_isZero hv.op).of_iso (duality _ _).symm, ?_⟩
  intro hz
  have hzero : IsZero R := hz.of_iso (selfDual.symm ≪≫ D.mapIso e.op ≪≫ duality _ _)
  exact (zero_ne_one : (0 : F) ≠ 1) ((ModuleCat.isZero_iff_subsingleton.mp hzero).elim 0 1)

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H3

namespace OMA.CollapseHomology

open CategoryTheory Limits Set
open OMA.OssermanSphereHomology

noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev hmap (f : C(X, Y)) (d : ℕ) : sphereSingularHomology X d ⟶ sphereSingularHomology Y d :=
  HomologicalComplex.homologyMap (modTwoChainsFunctor.map (TopCat.ofHom f)) d

/-- Homology vanishing of a subset. -/
def Hz (S : Set X) (d : ℕ) : Prop := IsZero (sphereSingularHomology S d)

theorem isZero_of_homeo (e : X ≃ₜ Y) (d : ℕ) (h : IsZero (sphereSingularHomology Y d)) :
    IsZero (sphereSingularHomology X d) :=
  h.of_iso (modTwoHomologyIsoOfHomotopyEquiv e.toHomotopyEquiv d)

theorem isZero_of_isEmpty [IsEmpty X] (d : ℕ) : IsZero (sphereSingularHomology X d) := by
  have hX : IsZero ((modTwoChains X).X d) := by
    rw [IsZero.iff_id_eq_zero]
    refine SSet.chainComplex_hom_ext (fun x => ?_)
    let s : C(stdSimplex ℝ (Fin (d + 1)), X) := TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op (SimplexCategory.mk d)) x
    exact (IsEmpty.false (s (stdSimplex.vertex 0))).elim
  exact (HomologicalComplex.ExactAt.of_isZero hX).isZero_homology

/-- A space on which the identity is homotopic to a map through a totally disconnected space. -/
theorem isZero_of_factor {T : Type} [TopologicalSpace T] [TotallyDisconnectedSpace T]
    (f : C(X, T)) (g : C(T, X)) (H : (ContinuousMap.id X).Homotopic (g.comp f))
    (n : ℕ) (hn : n ≠ 0) : IsZero (sphereSingularHomology X n) := by
  obtain ⟨H⟩ := H
  let a : TopCat.of X ⟶ TopCat.of T := TopCat.ofHom f
  let b : TopCat.of T ⟶ TopCat.of X := TopCat.ofHom g
  have hz : IsZero (sphereSingularHomology T n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} (ZMod 2)) n modTwoCoefficient (TopCat.of T) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) (a ≫ b) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor modTwoCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (modTwoChainsFunctor.map (a ≫ b)) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (modTwoChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (modTwoChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

theorem isZero_union_aux (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (hc : A ∪ B = univ)
    (d : ℕ) (h1 : Hz A (d + 1)) (h2 : Hz B (d + 1)) (h3 : Hz ((Subtype.val : B → X) ⁻¹' A) d) :
    IsZero (sphereSingularHomology X (d + 1)) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hr : IsZero (modTwoRelativeHomology AB (d + 1)) :=
    ((relativeChainSequence_shortExact AB).homology_exact₃ (d + 1) d rfl).isZero_of_both_zeros
      (h2.eq_of_src _ _) (h3.eq_of_tgt _ _)
  let := modTwo_open_cover_excision A B hA hB hc (d + 1)
  have hr' : IsZero (modTwoRelativeHomology A (d + 1)) :=
    hr.of_iso (asIso (HomologicalComplex.homologyMap
      (relativeChainsMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) (d + 1))).symm
  exact ((relativeChainSequence_shortExact A).homology_exact₂ (d + 1)).isZero_of_both_zeros
      (h1.eq_of_src _ _) (hr'.eq_of_tgt _ _)

def subPre (S T : Set X) (h : S ⊆ T) : ((Subtype.val : T → X) ⁻¹' S) ≃ₜ S where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem hz_union (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (d : ℕ)
    (h1 : Hz A (d + 1)) (h2 : Hz B (d + 1)) (h3 : Hz (A ∩ B) d) : Hz (A ∪ B) (d + 1) := by
  let T : Set X := A ∪ B
  let A' : Set T := (Subtype.val : T → X) ⁻¹' A
  let B' : Set T := (Subtype.val : T → X) ⁻¹' B
  have eA : A' ≃ₜ A := subPre A T subset_union_left
  have eB : B' ≃ₜ B := subPre B T subset_union_right
  have eAB : ((Subtype.val : B' → T) ⁻¹' A') ≃ₜ ↥(A ∩ B) :=
    { toFun := fun x => ⟨x.val.val.val, x.property, x.val.property⟩
      invFun := fun x => ⟨⟨⟨x.val, Or.inl x.property.1⟩, x.property.2⟩, x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine isZero_union_aux A' B' (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) ?_ d (isZero_of_homeo eA _ h1) (isZero_of_homeo eB _ h2)
    (isZero_of_homeo eAB _ h3)
  exact eq_univ_of_forall fun x => x.property

/-- A cover by open sets with acyclic intersections bounds the homological dimension. -/
theorem hz_cover {ι : Type} [DecidableEq ι] (t : Finset ι) :
    ∀ (U : ι → Set X), (∀ i, IsOpen (U i)) →
      (∀ s ⊆ t, s.Nonempty → ∀ d, d ≠ 0 → Hz (⋂ i ∈ s, U i) d) →
      ∀ d, t.card ≤ d → Hz (⋃ i ∈ t, U i) d := by
  induction t using Finset.induction_on with
  | empty =>
    intro U _ _ d _
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), U i) := by simp
    exact isZero_of_isEmpty d
  | insert a t ha ih =>
    intro U hU hs d hd
    rw [Finset.card_insert_of_notMem ha] at hd
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [Finset.set_biUnion_insert, union_comm]
    refine hz_union _ _ (isOpen_biUnion fun i _ => hU i) (hU a) e ?_ ?_ ?_
    · exact ih U hU (fun s hst => hs s (hst.trans (Finset.subset_insert _ _))) _ (by omega)
    · simpa using hs {a} (by simp) (by simp) (e + 1) (by omega)
    · rw [iUnion₂_inter]
      refine ih (fun i => U i ∩ U a) (fun i => (hU i).inter (hU a)) ?_ e (by omega)
      intro s hst hne k hk
      have := hs (insert a s) (Finset.insert_subset_insert a hst) (by simp) k hk
      have e : (⋂ i ∈ insert a s, U i) = ⋂ i ∈ s, (U i ∩ U a) := by
        ext x
        simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff, mem_iInter]
        constructor
        · exact fun h i hi => ⟨h.2 i hi, h.1⟩
        · obtain ⟨j, hj⟩ := hne
          exact fun h => ⟨(h j hj).2, fun i hi => (h i hi).1⟩
      rwa [e] at this

theorem relMap_comp (f : C(X, Y)) (g : C(Y, Z)) {A : Set X} {B : Set Y} {C' : Set Z}
    (hf : MapsTo f A B) (hg : MapsTo g B C') :
    relativeChainsMap f hf ≫ relativeChainsMap g hg = relativeChainsMap (g.comp f) (hg.comp hf) := by
  apply (cancel_epi (relativeProjection A)).mp
  rw [← Category.assoc, modTwoRelativeMap_projection, Category.assoc,
    modTwoRelativeMap_projection, modTwoRelativeMap_projection, ← Category.assoc, ← Functor.map_comp]
  rfl

theorem relMap_id (A : Set X) (h : MapsTo (ContinuousMap.id X) A A) :
    relativeChainsMap (ContinuousMap.id X) h = 𝟙 _ := by
  apply (cancel_epi (relativeProjection A)).mp
  rw [modTwoRelativeMap_projection, Category.comp_id]
  have : modTwoChainsFunctor.map (TopCat.ofHom (ContinuousMap.id X)) = 𝟙 _ :=
    modTwoChainsFunctor.map_id _
  rw [this, Category.id_comp]

theorem relMap_homeo (e : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (h1 : MapsTo (e : C(X, Y)) A B) (h2 : MapsTo (e.symm : C(Y, X)) B A) :
    IsIso (relativeChainsMap (e : C(X, Y)) h1) := by
  refine ⟨relativeChainsMap (e.symm : C(Y, X)) h2, ?_, ?_⟩
  · rw [relMap_comp]
    have : (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X := by ext x; simp
    simp only [this]
    exact relMap_id A _
  · rw [relMap_comp]
    have : (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y := by ext x; simp
    simp only [this]
    exact relMap_id B _

/-- Relative homology is unchanged by a map that is a homeomorphism off the collapsed part. -/
theorem rel_collapse (q : C(X, Y)) (V' U' : Set Y) (hV : IsOpen V') (hU : IsOpen U')
    (hc : V' ∪ U' = univ) (e : ↥(q ⁻¹' U') ≃ₜ U') (he : ∀ x, (e x).val = q x.val)
    (d : ℕ) : IsIso (HomologicalComplex.homologyMap
      (relativeChainsMap q (mapsTo_preimage q V')) d) := by
  let U : Set X := q ⁻¹' U'
  let V : Set X := q ⁻¹' V'
  let iU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let iU' : C(U', Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let a := relativeChainsMap iU (A := (Subtype.val : U → X) ⁻¹' V) (B := V) (fun _ h => h)
  let b := relativeChainsMap iU' (A := (Subtype.val : U' → Y) ⁻¹' V') (B := V') (fun _ h => h)
  let r := relativeChainsMap q (mapsTo_preimage q V')
  have h1 : MapsTo (e : C(U, U')) ((Subtype.val : U → X) ⁻¹' V) ((Subtype.val : U' → Y) ⁻¹' V') := by
    intro x hx
    change (e x).val ∈ V'
    rw [he]
    exact hx
  have h2 : MapsTo (e.symm : C(U', U)) ((Subtype.val : U' → Y) ⁻¹' V') ((Subtype.val : U → X) ⁻¹' V) := by
    intro x hx
    change q (e.symm x).val ∈ V'
    rw [← he, e.apply_symm_apply]
    exact hx
  let c := relativeChainsMap (e : C(U, U')) h1
  have hcI : IsIso c := relMap_homeo e h1 h2
  have hsq : a ≫ r = c ≫ b := by
    refine (relMap_comp _ _ _ _).trans (Eq.trans ?_ (relMap_comp _ _ _ _).symm)
    have : q.comp iU = iU'.comp (e : C(U, U')) := by
      ext x
      exact (he x).symm
    congr 1
  have ha : IsIso (HomologicalComplex.homologyMap a d) :=
    modTwo_open_cover_excision V U (hV.preimage q.continuous) (hU.preimage q.continuous)
      (by rw [← preimage_union, hc, preimage_univ]) d
  have hb : IsIso (HomologicalComplex.homologyMap b d) :=
    modTwo_open_cover_excision V' U' hV hU hc d
  have hs : HomologicalComplex.homologyMap a d ≫ HomologicalComplex.homologyMap r d =
      HomologicalComplex.homologyMap c d ≫ HomologicalComplex.homologyMap b d := by
    rw [← HomologicalComplex.homologyMap_comp, hsq, HomologicalComplex.homologyMap_comp]
  have : IsIso (HomologicalComplex.homologyMap a d ≫ HomologicalComplex.homologyMap r d) := by
    rw [hs]
    infer_instance
  exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap a d) _

theorem collapse_mono (q : C(X, Y)) (V' U' : Set Y) (hV : IsOpen V') (hU : IsOpen U')
    (hc : V' ∪ U' = univ) (e : ↥(q ⁻¹' U') ≃ₜ U') (he : ∀ x, (e x).val = q x.val)
    (d : ℕ) (h : Hz (q ⁻¹' V') d) : Mono (hmap q d) := by
  let V : Set X := q ⁻¹' V'
  let := rel_collapse q V' U' hV hU hc e he d
  have hm : Mono (toRelativeHomology V d) :=
    ((relativeChainSequence_shortExact V).homology_exact₂ d).mono_g (h.eq_of_src _ _)
  have hs : toRelativeHomology V d ≫ HomologicalComplex.homologyMap
      (relativeChainsMap q (mapsTo_preimage q V')) d =
      hmap q d ≫ toRelativeHomology V' d := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun z => HomologicalComplex.homologyMap z d)
      (modTwoRelativeMap_projection q (mapsTo_preimage q V'))
  have : Mono (hmap q d ≫ toRelativeHomology V' d) := by
    rw [← hs]
    exact mono_comp _ _
  exact mono_of_mono _ (toRelativeHomology V' d)

theorem collapse_iso (q : C(X, Y)) (V' U' : Set Y) (hV : IsOpen V') (hU : IsOpen U')
    (hc : V' ∪ U' = univ) (e : ↥(q ⁻¹' U') ≃ₜ U') (he : ∀ x, (e x).val = q x.val)
    [ContractibleSpace V'] (d : ℕ) (h : Hz (q ⁻¹' V') (d + 1)) (h' : Hz (q ⁻¹' V') d) :
    IsIso (hmap q (d + 1)) := by
  let V : Set X := q ⁻¹' V'
  let := rel_collapse q V' U' hV hU hc e he (d + 1)
  have hm : Mono (toRelativeHomology V (d + 1)) :=
    ((relativeChainSequence_shortExact V).homology_exact₂ (d + 1)).mono_g (h.eq_of_src _ _)
  have hp : Epi (toRelativeHomology V (d + 1)) :=
    ((relativeChainSequence_shortExact V).homology_exact₃ (d + 1) d rfl).epi_f (h'.eq_of_tgt _ _)
  have hi : IsIso (toRelativeHomology V (d + 1)) := isIso_of_mono_of_epi _
  have hi' : IsIso (toRelativeHomology V' (d + 1)) :=
    modTwoToRelativeHomology_isIso_of_contractible V' d
  have hs : toRelativeHomology V (d + 1) ≫ HomologicalComplex.homologyMap
      (relativeChainsMap q (mapsTo_preimage q V')) (d + 1) =
      hmap q (d + 1) ≫ toRelativeHomology V' (d + 1) := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun z => HomologicalComplex.homologyMap z (d + 1))
      (modTwoRelativeMap_projection q (mapsTo_preimage q V'))
  have : IsIso (hmap q (d + 1) ≫ toRelativeHomology V' (d + 1)) := by
    rw [← hs]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toRelativeHomology V' (d + 1))

end

end OMA.CollapseHomology

namespace OMA.CollapseHomology

open Set Topology
open scoped unitInterval

noncomputable section

abbrev Sph (n : ℕ) := {u : Fin n → ℝ // dotProduct u u = 1}

def PA (n : ℕ) : Sph n → Sph n → Prop := fun x y => x.val = y.val ∨ x.val = -y.val

def PR (n : ℕ) : Sph n → Sph n → Prop := fun x y =>
  x.val = y.val ∨ x.val = -y.val ∨ ∀ j : Fin n, (j : ℕ) < 5 → x.val j = 0 ∧ y.val j = 0

variable {n : ℕ}

theorem PA_equiv : Equivalence (PA n) where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  trans := by
    rintro x y z (h | h) (k | k)
    · exact Or.inl (h.trans k)
    · exact Or.inr (h.trans k)
    · exact Or.inr (by rw [h, k])
    · exact Or.inl (by rw [h, k, neg_neg])

theorem PR_iff (x y : Sph n) : PR n x y ↔ PA n x y ∨
    ((∀ j : Fin n, (j : ℕ) < 5 → x.val j = 0) ∧ ∀ j : Fin n, (j : ℕ) < 5 → y.val j = 0) := by
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr fun j hj => ⟨h.1 j hj, h.2 j hj⟩)

theorem PA_zero {x y : Sph n} (h : PA n x y) (j : Fin n) : x.val j = 0 ↔ y.val j = 0 := by
  rcases h with h | h <;> simp [h]

theorem PR_equiv : Equivalence (PR n) where
  refl _ := Or.inl rfl
  symm := by
    intro x y h
    rw [PR_iff] at *
    exact h.imp PA_equiv.symm And.symm
  trans := by
    intro x y z h k
    rw [PR_iff] at *
    rcases h with h | h <;> rcases k with k | k
    · exact Or.inl (PA_equiv.trans h k)
    · exact Or.inr ⟨fun j hj => (PA_zero h j).2 (k.1 j hj), k.2⟩
    · exact Or.inr ⟨h.1, fun j hj => (PA_zero k j).1 (h.2 j hj)⟩
    · exact Or.inr ⟨h.1, k.2⟩

abbrev P (n : ℕ) := Quot (PA n)
abbrev Q (n : ℕ) := Quot (PR n)

def mkP (x : Sph n) : P n := Quot.mk _ x
def mkQ (x : Sph n) : Q n := Quot.mk _ x

theorem mkP_eq {x y : Sph n} : mkP x = mkP y ↔ PA n x y := PA_equiv.quot_mk_eq_iff x y
theorem mkQ_eq {x y : Sph n} : mkQ x = mkQ y ↔ PR n x y := PR_equiv.quot_mk_eq_iff x y

theorem mkP_quot : IsQuotientMap (mkP (n := n)) := isQuotientMap_quot_mk
theorem mkQ_quot : IsQuotientMap (mkQ (n := n)) := isQuotientMap_quot_mk

def col (n : ℕ) : C(P n, Q n) :=
  ⟨Quot.lift (Quot.mk (PR n)) (fun _ _ h => Quot.sound (h.imp_right Or.inl)),
    continuous_quot_lift _ continuous_quot_mk⟩

theorem col_mk (x : Sph n) : col n (mkP x) = mkQ x := rfl

theorem col_quot : IsQuotientMap (col n) :=
  IsQuotientMap.of_comp mkP_quot.continuous (col n).continuous mkQ_quot

/-! Normalisation -/

theorem dot_pos {v : Fin n → ℝ} (h : v ≠ 0) : 0 < dotProduct v v := by
  have h0 : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h0 (fun e => h (dotProduct_self_eq_zero.1 e.symm))

def nrm (v : {v : Fin n → ℝ // v ≠ 0}) : Sph n :=
  ⟨(Real.sqrt (dotProduct v.val v.val))⁻¹ • v.val, by
    have h := dot_pos v.property
    have hs := Real.sqrt_pos.2 h
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    exact (Real.sq_sqrt h.le).symm⟩

theorem nrm_cont : Continuous (nrm (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun v : {v : Fin n → ℝ // v ≠ 0} => dotProduct v.val v.val := by
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul
        ((continuous_apply i).comp continuous_subtype_val)
  exact ((Real.continuous_sqrt.comp h).inv₀
    (fun v => (Real.sqrt_pos.2 (dot_pos v.property)).ne')).smul continuous_subtype_val

theorem nrm_zero (v : {v : Fin n → ℝ // v ≠ 0}) (i : Fin n) : (nrm v).val i = 0 ↔ v.val i = 0 := by
  have h := (Real.sqrt_pos.2 (dot_pos v.property)).ne'
  simp [nrm, h]

theorem nrm_smul (x : Sph n) (c : ℝ) (hc : c ≠ 0) (h : c • x.val ≠ 0) :
    PA n (nrm ⟨c • x.val, h⟩) x := by
  have e : dotProduct (c • x.val) (c • x.val) = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, x.property]; ring
  have e' : (nrm ⟨c • x.val, h⟩).val = (|c|⁻¹ * c) • x.val := by
    change (Real.sqrt (dotProduct (c • x.val) (c • x.val)))⁻¹ • (c • x.val) = _
    rw [e, Real.sqrt_sq_eq_abs, smul_smul]
  rcases lt_or_gt_of_ne hc with h1 | h1
  · right
    rw [e', abs_of_neg h1, inv_neg, neg_mul, inv_mul_cancel₀ hc, neg_one_smul]
  · left
    rw [e', abs_of_pos h1, inv_mul_cancel₀ hc, one_smul]

theorem nrm_self (x : Sph n) (v : {v : Fin n → ℝ // v ≠ 0}) (h : v.val = x.val) :
    PA n (nrm v) x := by
  obtain ⟨v, hv⟩ := v
  have h' : v = (1 : ℝ) • x.val := by rw [one_smul]; exact h
  subst h'
  exact nrm_smul x 1 one_ne_zero hv

theorem nrm_neg (v w : {v : Fin n → ℝ // v ≠ 0}) (h : v.val = -w.val) : PA n (nrm v) (nrm w) := by
  right
  simp [nrm, h]

/-! Charts -/

def Ch (i : Fin n) : Set (P n) := mkP '' {x | x.val i ≠ 0}

theorem mem_Ch (x : Sph n) (i : Fin n) : mkP x ∈ Ch i ↔ x.val i ≠ 0 := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact fun e => hy ((PA_zero (mkP_eq.1 h) i).2 e)
  · exact fun h => ⟨x, h, rfl⟩

theorem Ch_open (i : Fin n) : IsOpen (Ch i) := by
  rw [← mkP_quot.isOpen_preimage]
  have : mkP ⁻¹' (Ch i) = {x : Sph n | x.val i ≠ 0} := by ext x; exact mem_Ch x i
  rw [this]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

def phi (i₀ : Fin n) : P n → (Fin n → ℝ) :=
  Quot.lift (fun x => x.val i₀ • x.val) (by
    rintro x y (h | h)
    · simp only [h]
    · simp only [h, Pi.neg_apply, smul_neg, neg_smul, neg_neg])

theorem phi_cont (i₀ : Fin n) : Continuous (phi i₀) :=
  continuous_quot_lift _
    (((continuous_apply i₀).comp continuous_subtype_val).smul continuous_subtype_val)

theorem interp_ne {a t : ℝ} (ha : a ≠ 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * (if 0 < a then 1 else -1) ≠ 0 := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [if_neg h.not_gt]
    rcases h0.eq_or_lt with rfl | h0
    · simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_pos.2 h).le]
  · rw [if_pos h]
    rcases h0.eq_or_lt with rfl | h0
    · simpa using ha
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) h.le]

/-- Every nonempty intersection of charts is a finite union of cells. -/
theorem chart_acyclic (s : Finset (Fin n)) (hs : s.Nonempty) (d : ℕ) (hd : d ≠ 0) :
    Hz (⋂ i ∈ s, Ch i) d := by
  classical
  obtain ⟨i₀, hi₀⟩ := hs
  let W : Set (P n) := ⋂ i ∈ s, Ch i
  have hphi : ∀ p : W, ∀ i ∈ s, phi i₀ p.val i ≠ 0 := by
    rintro ⟨p, hp⟩ i hi
    obtain ⟨x, rfl⟩ := mkP_quot.surjective p
    have hx : ∀ i ∈ s, x.val i ≠ 0 := fun i hi => (mem_Ch x i).1 (mem_iInter₂.1 hp i hi)
    exact mul_ne_zero (hx i₀ hi₀) (hx i hi)
  have hmem : ∀ v : {v : Fin n → ℝ // v ≠ 0}, (∀ i ∈ s, v.val i ≠ 0) → mkP (nrm v) ∈ W := by
    intro v hv
    exact mem_iInter₂.2 fun i hi => (mem_Ch _ i).2 fun e => hv i hi ((nrm_zero v i).1 e)
  let e : (Fin n → Bool) → (Fin n → ℝ) := fun b i => if i ∈ s then (if b i then 1 else -1) else 0
  have he : ∀ b, ∀ i ∈ s, e b i ≠ 0 := by
    intro b i hi
    simp only [e, if_pos hi]
    split_ifs <;> norm_num
  have hne : ∀ v : Fin n → ℝ, (∀ i ∈ s, v i ≠ 0) → v ≠ 0 := fun v hv h => hv i₀ hi₀ (by rw [h]; rfl)
  let f : C(W, Fin n → Bool) := ⟨fun p i => if i ∈ s then decide (0 < phi i₀ p.val i) else false, by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      have hc : Continuous fun p : W => phi i₀ p.val i :=
        (continuous_apply i).comp ((phi_cont i₀).comp continuous_subtype_val)
      rw [continuous_bool_rng true]
      have e1 : (fun p : W => decide (0 < phi i₀ p.val i)) ⁻¹' {true} = {p | 0 < phi i₀ p.val i} := by
        ext p; simp
      rw [e1]
      refine ⟨?_, isOpen_lt continuous_const hc⟩
      have e2 : {p : W | 0 < phi i₀ p.val i} = {p | 0 ≤ phi i₀ p.val i} := by
        ext p
        exact ⟨fun (h : 0 < phi i₀ p.val i) => h.le,
          fun (h : 0 ≤ phi i₀ p.val i) => lt_of_le_of_ne h (hphi p i hi).symm⟩
      rw [e2]
      exact isClosed_le continuous_const hc
    · simp only [if_neg hi]
      exact continuous_const⟩
  let g : C(Fin n → Bool, W) := ⟨fun b => ⟨mkP (nrm ⟨e b, hne _ (he b)⟩), hmem _ (he b)⟩,
    continuous_of_discreteTopology⟩
  let w : I × W → (Fin n → ℝ) := fun z i =>
    (1 - (z.1 : ℝ)) * phi i₀ z.2.val i + (z.1 : ℝ) * e (f z.2) i
  have hw : ∀ z, ∀ i ∈ s, w z i ≠ 0 := by
    intro z i hi
    have h := interp_ne (hphi z.2 i hi) z.1.property.1 z.1.property.2
    simpa [w, e, f, hi] using h
  have hwc : Continuous w := by
    refine continuous_pi fun i => ?_
    have h1 : Continuous fun z : I × W => phi i₀ z.2.val i :=
      (continuous_apply i).comp ((phi_cont i₀).comp (continuous_subtype_val.comp continuous_snd))
    have h2 : Continuous fun z : I × W => e (f z.2) i :=
      (continuous_of_discreteTopology (f := fun b => e b i)).comp (f.continuous.comp continuous_snd)
    have h3 : Continuous fun z : I × W => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
  refine isZero_of_factor f g ⟨{
    toFun := fun z => ⟨mkP (nrm ⟨w z, hne _ (hw z)⟩), hmem _ (hw z)⟩
    continuous_toFun :=
      (mkP_quot.continuous.comp (nrm_cont.comp (hwc.subtype_mk _))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩ d hd
  · rintro ⟨p, hp⟩
    apply Subtype.ext
    obtain ⟨x, rfl⟩ := mkP_quot.surjective p
    have hx : x.val i₀ ≠ 0 := (mem_Ch x i₀).1 (mem_iInter₂.1 hp i₀ hi₀)
    have hw0 : w (0, ⟨mkP x, hp⟩) = x.val i₀ • x.val := by
      funext i
      simp [w, phi, mkP]
    change mkP (nrm ⟨w (0, ⟨mkP x, hp⟩), _⟩) = mkP x
    rw [mkP_eq]
    simp only [hw0]
    exact nrm_smul x _ hx _
  · intro p
    apply Subtype.ext
    have hw1 : w (1, p) = e (f p) := by
      funext i
      simp [w]
    change mkP (nrm ⟨w (1, p), _⟩) = mkP (nrm ⟨e (f p), _⟩)
    simp only [hw1]

/-! The collapsed part -/

def Vq (n : ℕ) : Set (Q n) := mkQ '' {x | ∃ j : Fin n, 5 ≤ (j : ℕ) ∧ x.val j ≠ 0}
def Uq (n : ℕ) : Set (Q n) := mkQ '' {x | ∃ j : Fin n, (j : ℕ) < 5 ∧ x.val j ≠ 0}

theorem exists_ne (x : Sph n) : ∃ j, x.val j ≠ 0 := by
  by_contra! h
  have := x.property
  have e : x.val = 0 := funext h
  rw [e] at this
  simp at this

theorem mem_Vq (x : Sph n) : mkQ x ∈ Vq n ↔ ∃ j : Fin n, 5 ≤ (j : ℕ) ∧ x.val j ≠ 0 := by
  constructor
  · rintro ⟨y, ⟨j, hj, hy⟩, h⟩
    rcases (PR_iff y x).1 (mkQ_eq.1 h) with h | h
    · exact ⟨j, hj, fun e => hy ((PA_zero h j).2 e)⟩
    · obtain ⟨k, hk⟩ := exists_ne x
      exact ⟨k, not_lt.1 fun hl => hk (h.2 k hl), hk⟩
  · exact fun h => ⟨x, h, rfl⟩

theorem mem_Uq (x : Sph n) : mkQ x ∈ Uq n ↔ ∃ j : Fin n, (j : ℕ) < 5 ∧ x.val j ≠ 0 := by
  constructor
  · rintro ⟨y, ⟨j, hj, hy⟩, h⟩
    rcases (PR_iff y x).1 (mkQ_eq.1 h) with h | h
    · exact ⟨j, hj, fun e => hy ((PA_zero h j).2 e)⟩
    · exact (hy (h.1 j hj)).elim
  · exact fun h => ⟨x, h, rfl⟩

theorem open_ex (p : Fin n → Prop) : IsOpen {x : Sph n | ∃ j : Fin n, p j ∧ x.val j ≠ 0} := by
  have : {x : Sph n | ∃ j : Fin n, p j ∧ x.val j ≠ 0} = ⋃ j, ⋃ (_ : p j), {x | x.val j ≠ 0} := by
    ext x; simp
  rw [this]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    isOpen_ne_fun ((continuous_apply j).comp continuous_subtype_val) continuous_const

theorem Vq_open : IsOpen (Vq n) := by
  rw [← mkQ_quot.isOpen_preimage]
  have : mkQ ⁻¹' (Vq n) = {x : Sph n | ∃ j : Fin n, 5 ≤ (j : ℕ) ∧ x.val j ≠ 0} := by
    ext x; exact mem_Vq x
  rw [this]
  exact open_ex _

theorem Uq_open : IsOpen (Uq n) := by
  rw [← mkQ_quot.isOpen_preimage]
  have : mkQ ⁻¹' (Uq n) = {x : Sph n | ∃ j : Fin n, (j : ℕ) < 5 ∧ x.val j ≠ 0} := by
    ext x; exact mem_Uq x
  rw [this]
  exact open_ex _

theorem VU_cover : Vq n ∪ Uq n = univ := by
  refine eq_univ_of_forall fun q => ?_
  obtain ⟨x, rfl⟩ := mkQ_quot.surjective q
  obtain ⟨j, hj⟩ := exists_ne x
  rcases le_or_gt 5 (j : ℕ) with h | h
  · exact Or.inl ((mem_Vq x).2 ⟨j, h, hj⟩)
  · exact Or.inr ((mem_Uq x).2 ⟨j, h, hj⟩)

theorem U_homeo : ∃ e : ↥(col n ⁻¹' Uq n) ≃ₜ Uq n, ∀ x, (e x).val = col n x.val := by
  have hq : IsQuotientMap ((Uq n).restrictPreimage (col n)) :=
    col_quot.restrictPreimage_isOpen Uq_open
  have hi : Function.Injective ((Uq n).restrictPreimage (col n)) := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    apply Subtype.ext
    have h' : col n p = col n p' := congrArg Subtype.val h
    obtain ⟨x, rfl⟩ := mkP_quot.surjective p
    obtain ⟨y, rfl⟩ := mkP_quot.surjective p'
    rcases (PR_iff x y).1 (mkQ_eq.1 h') with k | k
    · exact mkP_eq.2 k
    · obtain ⟨j, hj, hx⟩ := (mem_Uq x).1 hp
      exact (hx (k.1 j hj)).elim
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq, hi⟩).homeomorph _, fun _ => rfl⟩

theorem V_pre : col n ⁻¹' Vq n = ⋃ i ∈ Finset.univ.filter (fun i : Fin n => 5 ≤ (i : ℕ)), Ch i := by
  ext p
  obtain ⟨x, rfl⟩ := mkP_quot.surjective p
  change mkQ x ∈ Vq n ↔ _
  rw [mem_Vq]
  simp [mem_Ch]

theorem V_hz (d : ℕ) (hd : n - 5 ≤ d) : Hz (col n ⁻¹' Vq n) d := by
  classical
  rw [V_pre]
  refine hz_cover _ Ch Ch_open (fun s _ hs d hd => chart_acyclic s hs d hd) d (le_trans ?_ hd)
  have : (Finset.univ.filter (fun i : Fin n => 5 ≤ (i : ℕ))).card ≤ (Finset.Ico 5 n).card := by
    refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) ?_ (fun _ _ _ _ h => Fin.ext h)
    intro i hi
    simp at hi ⊢
    exact hi
  simpa using this

def shr (t : I) (x : Fin n → ℝ) : Fin n → ℝ := fun i =>
  if (i : ℕ) < 5 then (1 - (t : ℝ)) * x i else x i

theorem V_contractible (hn : 6 ≤ n) : ContractibleSpace (Vq n) := by
  let T : Set (Sph n) := mkQ ⁻¹' Vq n
  let π : T → Vq n := (Vq n).restrictPreimage mkQ
  have hπ : IsQuotientMap π := mkQ_quot.restrictPreimage_isOpen Vq_open
  have hsh : ∀ (t : I) (x : T), ∃ j : Fin n, 5 ≤ (j : ℕ) ∧ shr t x.val.val j ≠ 0 := by
    intro t x
    obtain ⟨j, hj, h⟩ := (mem_Vq x.val).1 x.property
    exact ⟨j, hj, by simpa [shr, not_lt.2 hj] using h⟩
  have hne : ∀ (t : I) (x : T), shr t x.val.val ≠ 0 := by
    intro t x h
    obtain ⟨j, _, hj⟩ := hsh t x
    exact hj (by rw [h]; rfl)
  let G : I × T → Vq n := fun z => ⟨mkQ (nrm ⟨shr z.1 z.2.val.val, hne _ _⟩), by
    obtain ⟨j, hj, h⟩ := hsh z.1 z.2
    exact (mem_Vq _).2 ⟨j, hj, fun e => h ((nrm_zero _ j).1 e)⟩⟩
  have hGc : Continuous G := by
    refine Continuous.subtype_mk (mkQ_quot.continuous.comp (nrm_cont.comp
      (Continuous.subtype_mk ?_ _))) _
    refine continuous_pi fun i => ?_
    have h1 : Continuous fun z : I × T => z.2.val.val i :=
      (continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
    have h3 : Continuous fun z : I × T => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    unfold shr
    split_ifs
    · exact (continuous_const.sub h3).mul h1
    · exact h1
  have shr_fix : ∀ (t : I) (x : T), (∀ j : Fin n, (j : ℕ) < 5 → x.val.val j = 0) →
      shr t x.val.val = x.val.val := by
    intro t x h
    funext i
    unfold shr
    split_ifs with hi
    · rw [h i hi, mul_zero]
    · rfl
  have hGf : ∀ t x y, π x = π y → G (t, x) = G (t, y) := by
    intro t x y h
    apply Subtype.ext
    have h' : PR n x.val y.val := mkQ_eq.1 (congrArg Subtype.val h)
    refine mkQ_eq.2 ((PR_iff _ _).2 ?_)
    rcases (PR_iff _ _).1 h' with (k | k) | k
    · left; left
      simp only [k]
    · left
      refine nrm_neg _ _ ?_
      funext i
      simp only [shr, k, Pi.neg_apply]
      split_ifs <;> ring
    · right
      refine ⟨fun j hj => (nrm_zero _ j).2 ?_, fun j hj => (nrm_zero _ j).2 ?_⟩
      · simp only [shr_fix t x k.1]
        exact k.1 j hj
      · simp only [shr_fix t y k.2]
        exact k.2 j hj
  let F : I × Vq n → Vq n := fun z => G (z.1, Function.surjInv hπ.surjective z.2)
  have hF : ∀ t x, F (t, π x) = G (t, x) := fun t x =>
    hGf t _ _ (Function.surjInv_eq hπ.surjective _)
  have hFc : Continuous F := by
    refine hπ.continuous_lift_prod_right (g := F) ?_
    have : (fun p : I × T => F (p.1, π p.2)) = G := funext fun p => hF p.1 p.2
    rw [this]
    exact hGc
  let j₃ : Fin n := ⟨5, by omega⟩
  let x₀ : Sph n := ⟨Pi.single j₃ 1, by simp⟩
  have hx₀ : mkQ x₀ ∈ Vq n := (mem_Vq x₀).2 ⟨j₃, le_refl 5, by simp [x₀]⟩
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨mkQ x₀, hx₀⟩, ⟨{
    toFun := F
    continuous_toFun := hFc
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro p
    obtain ⟨x, rfl⟩ := hπ.surjective p
    rw [hF]
    apply Subtype.ext
    refine mkQ_eq.2 ((PR_iff _ _).2 (Or.inl (nrm_self _ _ ?_)))
    funext i
    simp [shr]
  · intro p
    obtain ⟨x, rfl⟩ := hπ.surjective p
    rw [hF]
    apply Subtype.ext
    refine mkQ_eq.2 ((PR_iff _ _).2 (Or.inr ⟨fun j hj => (nrm_zero _ j).2 ?_, fun j hj => ?_⟩))
    · simp [shr, hj]
    · have : j ≠ j₃ := fun h => by rw [h] at hj; exact lt_irrefl 5 hj
      simp [x₀, this]

theorem col_low (hn : 12 ≤ n) : CategoryTheory.Mono (hmap (col n) (n - 5)) := by
  obtain ⟨e, he⟩ := U_homeo (n := n)
  exact collapse_mono (col n) (Vq n) (Uq n) Vq_open Uq_open VU_cover e he _
    (V_hz _ le_rfl)

theorem col_top (hn : 12 ≤ n) : CategoryTheory.IsIso (hmap (col n) (n - 1)) := by
  obtain ⟨e, he⟩ := U_homeo (n := n)
  let := V_contractible (n := n) (by omega)
  have h : n - 1 = (n - 2) + 1 := by omega
  rw [h]
  exact collapse_iso (col n) (Vq n) (Uq n) Vq_open Uq_open VU_cover e he _
    (V_hz _ (by omega)) (V_hz _ (by omega))

end

end OMA.CollapseHomology

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H3

open CategoryTheory Limits AlgebraicTopology Opposite
open OMA.OssermanSphereDual OMA.OssermanSphereHomology OMA.CollapseHomology

theorem coeff_square (d : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ∃ (a : ((singularHomologyFunctor V d).obj R).obj (TopCat.of X) ≅ sphereSingularHomology X d)
      (b : ((singularHomologyFunctor V d).obj R).obj (TopCat.of Y) ≅ sphereSingularHomology Y d),
      ((singularHomologyFunctor V d).obj R).map (TopCat.ofHom f) = a.hom ≫ hmap f d ≫ b.inv := by
  let e : R ≅ modTwoCoefficient :=
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).symm.toModuleIso
  let E := (singularHomologyFunctor V d).mapIso e
  refine ⟨E.app (TopCat.of X), E.app (TopCat.of Y), ?_⟩
  have h := E.hom.naturality (TopCat.ofHom f)
  exact ((Iso.eq_comp_inv (E.app (TopCat.of Y))).2 h).trans (Category.assoc _ _ _)

theorem collapse (n : ℕ) (hn : 12 ≤ n) :
    Epi (((singularHomologyFunctor Vᵒᵖ (n - 5)).obj (op R)).leftOp.map (TopCat.ofHom (col n)).op) ∧
    IsIso (((singularHomologyFunctor Vᵒᵖ (n - 1)).obj (op R)).leftOp.map
      (TopCat.ofHom (col n)).op) := by
  constructor
  · apply cohom_epi
    obtain ⟨a, b, h⟩ := coeff_square (n - 5) (col n)
    have := col_low hn
    rw [h]
    infer_instance
  · apply cohom_iso
    obtain ⟨a, b, h⟩ := coeff_square (n - 1) (col n)
    have := col_top hn
    rw [h]
    infer_instance

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H3

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2.H3 := fun n hn =>
  ⟨OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H3.sphereCohomology n hn, OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R2_H3.collapse n hn⟩
