import OMAStatements.S_mo_401520
import Mathlib

-- Problem: Fibrations whose total spaces are more highly connected than their fibers
-- Upstream: formal-conjectures statements/mo-401520.lean:0 (declaration OMA.S_mo_401520.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94672f7a6406da3ab0f41e19a9051817e8974e9d/proofs/mo-442154.lean (via LTS Wiki)
-- Integral singular chains, relative chains, small chains, subdivision and excision
-- for open covers, copied unchanged.

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev integralCoefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev integralChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    integralCoefficient

abbrev integralChains (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  integralChainsFunctor.obj (TopCat.of X)

abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (integralChains X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSubspaceChains (A : Set X) : integralChains A ⟶ integralChains X :=
  integralChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (integralSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (integralChainsFunctor.map i)
  infer_instance

abbrev integralRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSubspaceChains A)

abbrev integralRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (integralRelativeChains A).homology n

abbrev integralRelativeProjection (A : Set X) :
    integralChains X ⟶ integralRelativeChains A :=
  cokernel.π (integralSubspaceChains A)

abbrev integralToRelativeHomology (A : Set X) (n : Nat) :
    integralHomology X n ⟶ integralRelativeHomology A n :=
  HomologicalComplex.homologyMap (integralRelativeProjection A) n

def integralRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : integralRelativeChains A ⟶ integralRelativeChains B :=
  cokernel.map (integralSubspaceChains A) (integralSubspaceChains B)
    (integralChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (integralChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [integralSubspaceChains, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( integralRelativeMap f hf)) =
      (CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom f) ) ( integralRelativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (integralSubspaceChains A)

theorem integralPairSequence_shortExact (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (integralSubspaceChains A)
  mono_f := integralSubspaceChains_mono A

theorem integral_contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (integralHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (integralHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n integralCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (integralChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (integralChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev integralSimplex (n : Nat) := stdSimplex Real (Fin (n + 1))

def integralSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(integralSimplex n, integralSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSingularGenerator {n : Nat} (s : C(integralSimplex n, X)) :
    integralCoefficient.{u} ⟶ (integralChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def integralChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (integralChains X).X n ≃ₗ[Int]
      (C(integralSimplex n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
    integralChainCoordinates X n (integralSingularGenerator s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan integralCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (integralSingularGenerator s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (integralSingularGenerator s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(integralSimplex (n + 1), X)) :
    (CategoryStruct.comp (integralSingularGenerator s ) ( (integralChains X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        integralSingularGenerator (s.comp (integralSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex integralCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (integralSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := integralCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (integralSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(integralSimplex n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (integralSingularGenerator s ) (
      (integralChainsFunctor.map (TopCat.ofHom f)).f n)) =
        integralSingularGenerator (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (integralChains X).X n) :
    c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      ∀ s ∈ (integralChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(integralSimplex n, A) → C(integralSimplex n, X) := fun s => v.comp s
  let i := (integralSubspaceChains A).f n
  let EA := integralChainCoordinates A n
  let EX := integralChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(integralSimplex n, X) => k z) h
  have hgen (s : C(integralSimplex n, A)) :
      (CategoryStruct.comp (integralSingularGenerator s ) ( i)) = integralSingularGenerator (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (integralSingularGenerator s a) = integralSingularGenerator (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (integralChains A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(integralSimplex n, X)) :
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

theorem integral_chain_finite_representation (n : Nat)
    (c : (integralChains X).X n) :
    c = ∑ s ∈ (integralChainCoordinates X n c).support,
      integralSingularGenerator s (integralChainCoordinates X n c s) := by
  apply (integralChainCoordinates X n).injective
  simp only [map_sum]
  calc
    integralChainCoordinates X n c =
        ∑ s ∈ (integralChainCoordinates X n c).support,
          Finsupp.single s (integralChainCoordinates X n c s) :=
      (Finsupp.sum_single (integralChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

end Poincare.Topology

end FzIntegralChainCoordinates

noncomputable section FzIntegralHomologyZero

/-!
# The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    integralHomology X 0 ⟶ integralCoefficient :=
  (TopCat.of X).singularHomology₀ε integralCoefficient

def integralPointClass (x : X) : integralCoefficient ⟶ integralHomology X 0 :=
  (CategoryStruct.comp ((integralChains X).liftCycles
    (integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x))
    0 (by simp) (by simp) ) ( (integralChains X).homologyπ 0))

theorem integralPointClass_augmentation (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( integralHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    integralCoefficient _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : integralHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (integralPointClass x ) ( f)) = (CategoryStruct.comp (integralPointClass x ) ( g))) : f = g := by
  let K := integralChains X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (integralSimplex 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (integralSingularGenerator s ) ( e.inv)) =
      K.liftCycles (integralSingularGenerator s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (integralSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (integralSingularGenerator s), hl,
    ← Category.assoc (integralSingularGenerator s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( HomologicalComplex.homologyMap
        (integralChainsFunctor.map (TopCat.ofHom f)) 0)) = integralPointClass (f x) := by
  let F := integralChainsFunctor.map (TopCat.ofHom f)
  let sx := integralSingularGenerator (ContinuousMap.const (integralSimplex 0) x)
  let sy := integralSingularGenerator (ContinuousMap.const (integralSimplex 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact integralSingularGenerator_map (ContinuousMap.const (integralSimplex 0) x) f
  have hl : (integralChains Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (integralChains Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((integralChains Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((integralChains X).liftCycles sx 0 (by simp) (by simp) ) (
      (integralChains X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((integralChains Y).liftCycles sy 0 (by simp) (by simp) ) (
      (integralChains Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem integralHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      integralHomologyZeroAugmentation Y)) = integralHomologyZeroAugmentation X := by
  apply integralHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, integralPointClass_map,
    integralPointClass_augmentation, integralPointClass_augmentation]

theorem integralHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (integralHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε integralCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def integralHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (integralHomologyZeroAugmentation X) := by
  let := integralHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (integralHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (integralHomologyZeroAugmentation_natural f)

end Poincare.Topology

end FzIntegralHomologyZero

noncomputable section FzIntegralZeroSphere

/-!
# The integral reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private def integralPairSum :
    ModuleCat.of Int (Bool → ULift.{u} Int) ⟶ integralCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} Int) →ₗ[Int] ULift.{u} Int) +
      LinearMap.proj true)

private def integralPairSumKernelIso : kernel integralPairSum.{u} ≅ integralCoefficient := by
  let e : LinearMap.ker integralPairSum.{u}.hom ≃ₗ[Int] ULift.{u} Int :=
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
  exact ModuleCat.kernelIsoKer integralPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel `Z`. -/
def integralTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (integralHomologyZeroAugmentation X) ≅ integralCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} Int := fun _ => integralCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) ≅
      ModuleCat.of Int (Bool → ULift.{u} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso integralCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( integralPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 integralCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{u} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (integralHomologyZeroAugmentation X ) ( (Iso.refl integralCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( integralPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change integralHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( integralPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id integralCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ integralPairSumKernelIso

private def integralZerothHomotopyEquivOfTotallyDisconnected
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

private def integralRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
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

private def integralZeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans integralRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit integral base of sphere homology. -/
def integralZeroSphereAugmentationKernelIso :
    kernel (integralHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ integralCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool integralZeroSphereEquivBool.symm
  exact integralTwoComponentsAugmentationKernelIso S
    ((integralZerothHomotopyEquivOfTotallyDisconnected S).trans integralZeroSphereEquivBool)

end Poincare.Topology

end FzIntegralZeroSphere

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def integralSmallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((integralChains X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(integralSimplex n, X) //
    IntegralSmallSimplex U s} => integralSingularGenerator s.val (ULift.up 1)))

def integralSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : integralSmallChains U i) :
      (integralChains X).d i j c.val ∈ integralSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : integralSmallChains U (j + 1) ≤
          (integralSmallChains U j).comap ((integralChains X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U j
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X j) →+
            (integralChains X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (integralChains X).d (j + 1) j
          (integralSingularGenerator s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (integralSmallChains U j).toAddSubgroup.zsmul_mem
        change integralSingularGenerator (s.val.comp (integralSimplexFace j k))
          (ULift.up 1) ∈ integralSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (integralSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨integralSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(integralChains X).shape i j hij]
      exact (integralSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    ModuleCat.of Int (integralSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (integralSmallChains U i) := (integralSmallChains U i).module
    letI : Module Int (integralSmallChains U j) := (integralSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U j)
      (((integralChains X).d i j).hom.domRestrict (integralSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d i j c.val = 0
    rw [(integralChains X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (integralChains X).d j k ((integralChains X).d i j c.val) = 0
    exact congrArg (fun f : (integralChains X).X i ⟶ (integralChains X).X k =>
      f c.val) ((integralChains X).d_comp_d i j k)

def integralSmallChainInclusion (U : I → Set X) :
    integralSmallChainComplex U ⟶ integralChains X where
  f n := by
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (integralSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (integralSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (integralChains X).X n) :
    integralChainCoordinates Y n ((integralChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (integralChainCoordinates X n c) := by
  let EX := integralChainCoordinates X n
  let EY := integralChainCoordinates Y n
  let q := (integralChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = integralSingularGenerator s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (integralSingularGenerator s a) = integralSingularGenerator (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : integralSingularGenerator s a ∈ integralSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n)
    (hc : ∀ s ∈ (integralChainCoordinates X n c).support, IntegralSmallSimplex U s) :
    c ∈ integralSmallChains U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : integralSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem integralSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (integralSmallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((integralSmallChainInclusion U).f n) := by
    let : Mono ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((integralSubspaceChains A).f n).hom ≤ integralSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(integralSimplex n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    integralSingularGenerator s a ∈ LinearMap.range ((integralSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (integralChains B).X n) :
    (integralSubspaceChains B).f n c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(integralSimplex n, B) → C(integralSimplex n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(integralSimplex n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains B).f n c) =
    Finsupp.mapDomain g (integralChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (integralChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (integralChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    integralSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((integralSubspaceChains A).f n).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

end Poincare.Topology

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev integralOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def integralOrderedBoundary (V : Type u) (k : Nat) :
    integralOrderedChains V (k + 1) →ₗ[Int] integralOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def integralOrderedCone {V : Type u} (k : Nat) (b : V) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def integralOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    integralOrderedBoundary V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [integralOrderedBoundary, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    integralOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [integralOrderedCone, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    integralOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [integralOrderedMap, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : integralOrderedChains V 0) :
    integralOrderedBoundary V 0 (integralOrderedCone 0 b c) = c := by
  have h : (integralOrderedBoundary V 0).comp (integralOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V 0 (integralOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedCone (k + 1) b c) =
      c - integralOrderedCone k b (integralOrderedBoundary V k c) := by
  have h : (integralOrderedBoundary V (k + 1)).comp (integralOrderedCone (k + 1) b) =
      LinearMap.id - (integralOrderedCone k b).comp (integralOrderedBoundary V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedBoundary V (k + 1)
        (integralOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - integralOrderedCone k b
        (integralOrderedBoundary V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [integralOrderedCone_single, integralOrderedBoundary_single,
      integralOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, integralOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : integralOrderedChains V (k + 2)) :
    integralOrderedBoundary V k (integralOrderedBoundary V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedBoundary V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V 0
          (integralOrderedBoundary V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedBoundary V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change integralOrderedBoundary V (k + 1)
          (integralOrderedBoundary V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : integralOrderedChains V (k + 1)) :
    integralOrderedMap k f (integralOrderedBoundary V k c) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f c) := by
  have h : (integralOrderedMap k f).comp (integralOrderedBoundary V k) =
      (integralOrderedBoundary W k).comp (integralOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap k f (integralOrderedBoundary V k (Finsupp.single v a)) =
      integralOrderedBoundary W k (integralOrderedMap (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedCone k b c) =
      integralOrderedCone k (f b) (integralOrderedMap k f c) := by
  have h : (integralOrderedMap (k + 1) f).comp (integralOrderedCone k b) =
      (integralOrderedCone k (f b)).comp (integralOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap (k + 1) f (integralOrderedCone k b (Finsupp.single v a)) =
      integralOrderedCone k (f b) (integralOrderedMap k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


open scoped BigOperators

universe u v

namespace Poincare.Topology

def integralOrderedSubdivision {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V k :=
  Nat.rec (motive := fun k => integralOrderedChains V k →ₗ[Int] integralOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone k (b k v)
          (S (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

def integralOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
            T (integralOrderedBoundary V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    integralOrderedSubdivision b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedSubdivision, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : integralOrderedPrism b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedPrism b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          integralOrderedSubdivision b (k + 1) (Finsupp.single v 1) -
          integralOrderedPrism b k
            (integralOrderedBoundary V k (Finsupp.single v 1))) := by
  simp [integralOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedSubdivision b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedSubdivision b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change integralOrderedCone 0 (b 0 v)
    (integralOrderedBoundary V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V k (integralOrderedSubdivision b (k + 1) c) =
      integralOrderedSubdivision b k (integralOrderedBoundary V k c) := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 0).comp (integralOrderedSubdivision b 1) =
          (integralOrderedSubdivision b 0).comp (integralOrderedBoundary V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 0
          (integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            integralOrderedSubdivision b 0
              (integralOrderedBoundary V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 1)).comp
          (integralOrderedSubdivision b (k + 2)) =
          (integralOrderedSubdivision b (k + 1)).comp
            (integralOrderedBoundary V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 1)
          (integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)) =
            integralOrderedSubdivision b (k + 1)
              (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    integralOrderedBoundary V (k + 1) (integralOrderedPrism b (k + 1) c) +
      integralOrderedPrism b k (integralOrderedBoundary V k c) =
        c - integralOrderedSubdivision b (k + 1) c := by
  induction k with
  | zero =>
      have h : (integralOrderedBoundary V 1).comp (integralOrderedPrism b 1) +
          (integralOrderedPrism b 0).comp (integralOrderedBoundary V 0) =
          LinearMap.id - integralOrderedSubdivision b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V 1
            (integralOrderedPrism b 1 (Finsupp.single v 1)) +
          integralOrderedPrism b 0 (integralOrderedBoundary V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : integralOrderedBoundary V 0
            (Finsupp.single v 1 - integralOrderedSubdivision b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (integralOrderedBoundary V (k + 2)).comp
          (integralOrderedPrism b (k + 2)) +
          (integralOrderedPrism b (k + 1)).comp (integralOrderedBoundary V (k + 1)) =
          LinearMap.id - integralOrderedSubdivision b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedBoundary V (k + 2)
            (integralOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          integralOrderedPrism b (k + 1)
            (integralOrderedBoundary V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1)
        have ht := ih (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : integralOrderedBoundary V (k + 1)
            (Finsupp.single v 1 - integralOrderedSubdivision b (k + 2) (Finsupp.single v 1) -
              integralOrderedPrism b (k + 1)
                (integralOrderedBoundary V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap k f (integralOrderedSubdivision b k c) =
      integralOrderedSubdivision bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (integralOrderedMap (k + 1) f).comp (integralOrderedSubdivision b (k + 1)) =
          (integralOrderedSubdivision bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 1) f
            (integralOrderedSubdivision b (k + 1) (Finsupp.single v 1)) =
          integralOrderedSubdivision bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedPrism b k c) =
      integralOrderedPrism bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (integralOrderedMap (k + 2) f).comp (integralOrderedPrism b (k + 1)) =
          (integralOrderedPrism bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 2) f
            (integralOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          integralOrderedPrism bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (integralOrderedMap (k + 1) f).map_sub,
          (integralOrderedMap (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : integralOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (integralOrderedSubdivision b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (integralOrderedBoundary V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [integralOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • integralOrderedCone k (b k v)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (integralOrderedSubdivision b k
          (integralOrderedBoundary V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


open scoped BigOperators

namespace Poincare.Topology

def integralSimplexVertices (n : Nat) : Fin (n + 1) → integralSimplex n :=
  fun i => stdSimplex.vertex (S := Real) i

def integralSimplexBarycenter (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) : integralSimplex d := by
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

def integralSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) :
    C(integralSimplex n, integralSimplex d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → integralSimplex d) :
    (integralSimplexBarycenter d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → integralSimplex d) :
    integralSimplexBarycenter d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (x : integralSimplex n) :
    (integralSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (i : Fin (n + 1)) :
    integralSimplexAffine v (integralSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    integralSimplexAffine (integralSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    (integralSimplexAffine v).comp (integralSimplexAffine w) =
      integralSimplexAffine (fun i => integralSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → integralSimplex d)
    (w : Fin (k + 1) → integralSimplex n) :
    integralSimplexAffine v (integralSimplexBarycenter n k w) =
      integralSimplexBarycenter d k (fun i => integralSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → integralSimplex d) (i : Fin (n + 2)) :
    (integralSimplexAffine v).comp (integralSimplexFace n i) =
      integralSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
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

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : integralSimplex d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (integralSimplexBarycenter d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (integralSimplexBarycenter d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (integralSimplexBarycenter d n v).val (v j).val ≤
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
      Metric.closedBall (integralSimplexBarycenter d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (integralSimplexBarycenter d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : integralSimplex n) : dist (integralSimplexAffine v x)
      (integralSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : integralSimplex n) :
      (integralSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [integralSimplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → integralSimplex d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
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
      rw [integralOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → integralSimplex d =>
          Fin.cons (α := fun _ : Fin (n + 2) => integralSimplex d)
            (integralSimplexBarycenter d (n + 1) v) t)
        (integralOrderedSubdivision (integralSimplexBarycenter d) (n + 1)
          (integralOrderedBoundary (integralSimplex d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [integralOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (integralSimplex d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → integralSimplex d)
          (hu : Set.range u ⊆ A) : integralSimplexBarycenter d m u ∈ A := by
        change (integralSimplexBarycenter d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [integralSimplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        integralOrderedSubdivision_support (integralSimplexBarycenter d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (integralSimplexBarycenter d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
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

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → integralSimplex d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → integralSimplex d)
    (hw : w ∈ (((integralOrderedSubdivision (integralSimplexBarycenter d)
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
      let c := ((integralOrderedSubdivision (integralSimplexBarycenter d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • integralOrderedCone n
        (integralSimplexBarycenter d n u)
        (integralOrderedSubdivision (integralSimplexBarycenter d) n
          (integralOrderedBoundary (integralSimplex d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (integralOrderedSubdivision (integralSimplexBarycenter d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def integralTupleRealization (d n : Nat) (s : C(integralSimplex d, X)) :
    integralOrderedChains (integralSimplex d) (n + 1) →ₗ[Int]
      (integralChains X).X n :=
  letI : MulAction Int ((integralChains X).X n) :=
    ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (integralChains X).X n) Int
    (fun v : Fin (n + 1) → integralSimplex d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (integralChains X).X n)
        (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(integralSimplex d, X))
    (v : Fin (n + 1) → integralSimplex d) (a : Int) :
    integralTupleRealization d n s (Finsupp.single v a) =
      a • integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1) := by
  simp only [integralTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((integralChains X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(integralSimplex d, X))
    (c : integralOrderedChains (integralSimplex d) (n + 2)) :
    (integralChains X).d (n + 1) n (integralTupleRealization d (n + 1) s c) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) c) := by
  have h : ((integralChains X).d (n + 1) n).hom.comp
        (integralTupleRealization d (n + 1) s) =
      (integralTupleRealization d n s).comp
        (integralOrderedBoundary (integralSimplex d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (integralChains X).d (n + 1) n
        (integralTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      integralTupleRealization d n s
        (integralOrderedBoundary (integralSimplex d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (integralSimplexAffine v)))
    rw [map_sum] at hg
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator (s.comp (integralSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (integralChains X).X n => ((-1 : Int) ^ i.val) • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexFace n i)))
          (ULift.up 1) =
      integralSingularGenerator (s.comp (integralSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → integralSimplex e) (s : C(integralSimplex e, X))
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n (s.comp (integralSimplexAffine v)) c =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) c) := by
  have h : integralTupleRealization d n (s.comp (integralSimplexAffine v)) =
      (integralTupleRealization e n s).comp
        (integralOrderedMap (n + 1) (integralSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change integralTupleRealization d n (s.comp (integralSimplexAffine v))
        (Finsupp.single w a) =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (integralChains X).X n => a • x)
    change integralSingularGenerator
        (s.comp ((integralSimplexAffine v).comp (integralSimplexAffine w)))
          (ULift.up 1) =
      integralSingularGenerator
        (s.comp (integralSimplexAffine ((integralSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(integralSimplex d, X)) (hs : IntegralSmallSimplex U s)
    (c : integralOrderedChains (integralSimplex d) (n + 1)) :
    integralTupleRealization d n s c ∈ integralSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → integralSimplex d) (a : Int) :
      integralTupleRealization d n s (Finsupp.single v a) ∈
        integralSmallChains U n := by
    rw [integralTupleRealization_single]
    apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (integralSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨integralSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change integralTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ integralSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def integralBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    integralChains X ⟶ integralChains X := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n n s
      (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let F (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X n :=
    letI : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X n) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      F n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X n).isModule a.down _
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) n s
          (integralOrderedSubdivision (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex (n + 1), X)) :
      (integralChains X).d (n + 1) n
          (F (n + 1) (integralSingularGenerator s (ULift.up 1))) =
        F n ((integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1))) := by
    let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
        (integralChains X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (integralChains X).d (n + 1) n
      (integralSingularGenerator s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
        R n (s.comp (integralSimplexFace n i)) := by
      change F n (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (integralChains X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (integralChains X).d (j + 1) j))))) =
    (CategoryStruct.comp (integralSingularGenerator s ) ( ((CategoryStruct.comp ((integralChains X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (integralChains X).d (j + 1) j (F (j + 1) (integralSingularGenerator s a)) =
    F j ((integralChains X).d (j + 1) j (integralSingularGenerator s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (integralChains X).X j => a.down • c) (hunit j s)

def integralSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (integralChains X)) (integralBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(integralSimplex n, X)) :=
    integralTupleRealization n (n + 1) s
      (integralOrderedPrism (integralSimplexBarycenter n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let T (n : Nat) : (integralChains X).X n ⟶ (integralChains X).X (n + 1) :=
    letI : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
        (fun s : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X (n + 1)) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (integralChains X).X i ⟶ (integralChains X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (integralChains X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(integralSimplex n, X)) (a : ULift.{u} Int) :
      T n (integralSingularGenerator s a) = a.down • R n s := by
    let : MulAction Int ((integralChains X).X (n + 1)) :=
      ((integralChains X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X (n + 1)) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X (n + 1)) (R n t)))
      (integralChainCoordinates X n (integralSingularGenerator s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((integralChains X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(integralSimplex n, X)) :
      (integralBarycentricSubdivision X).f n (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization n n s
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1)) := by
    let Q (t : C(integralSimplex n, X)) :=
      integralTupleRealization n n t
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1))
    let : MulAction Int ((integralChains X).X n) :=
      ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X n) Int
      (fun t : C(integralSimplex n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X n) (Q t)))
      (integralChainCoordinates X n (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(integralSimplex (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) (n + 1) s
          (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → integralSimplex n) :
        integralSimplexAffine w (integralSimplexBarycenter n k v) =
          integralSimplexBarycenter (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (integralSimplexBarycenter n)
        (integralSimplexBarycenter (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(integralSimplex n, X)) :
      integralSingularGenerator s (ULift.up 1) =
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
          (integralSingularGenerator s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (integralSingularGenerator s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          0 + (integralChains X).d 1 0 (T 0 (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f 0 (integralSingularGenerator s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (integralCoefficient.{u} ⟶ (integralChains X).X n) →+
            (integralChains X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (integralChains X).d (n + 1) n
          (integralSingularGenerator s (ULift.up 1)) = _ at hd
        have htd : T n ((integralChains X).d (n + 1) n
            (integralSingularGenerator s (ULift.up 1))) =
          integralTupleRealization (n + 1) (n + 1) s
            (integralOrderedPrism (integralSimplexBarycenter (n + 1)) (n + 1)
              (integralOrderedBoundary (integralSimplex (n + 1)) (n + 1)
                (Finsupp.single (integralSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (integralSingularGenerator (s.comp (integralSimplexFace n i)))) =
              R n (s.comp (integralSimplexFace n i)) := by
            change T n
              (integralSingularGenerator (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (integralChains X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (integralTupleRealization (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (integralSimplexBarycenter (n + 1))
            (n + 1) (Finsupp.single (integralSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change integralSingularGenerator s (ULift.up 1) =
          T n ((integralChains X).d (n + 1) n (integralSingularGenerator s (ULift.up 1))) +
            (integralChains X).d (n + 2) (n + 1)
              (T (n + 1) (integralSingularGenerator s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f (n + 1)
              (integralSingularGenerator s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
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
    change (CategoryStruct.comp (integralSingularGenerator s ) ( 𝟙 ((integralChains X).X n))) =
      (CategoryStruct.comp (integralSingularGenerator s ) (
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change integralSingularGenerator s a =
      (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
        (integralSingularGenerator s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (integralChains X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    integralChains X ⟶ integralChains X :=
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (integralChains X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  let T := integralSubdivisionPrism X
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
  have hc (r i : Nat) : 𝟙 ((integralChains X).X i) =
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

theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (integralChains X).X n) (hc : c ∈ integralSmallChains U n) :
    (integralBarycentricSubdivision X).f n c ∈ integralSmallChains U n := by
  have hle : integralSmallChains U n ≤
      (integralSmallChains U n).comap ((integralBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (integralBarycentricSubdivision X).f n
      (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U n
    have hS : (integralBarycentricSubdivision X).f n
        (integralSingularGenerator s.val (ULift.up 1)) =
      integralTupleRealization n n s.val
        (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1)) := by
      let Q (t : C(integralSimplex n, X)) :=
        integralTupleRealization n n t
          (integralOrderedSubdivision (integralSimplexBarycenter n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1))
      let : MulAction Int ((integralChains X).X n) :=
        ((integralChains X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (integralChains X).X n) Int
        (fun t : C(integralSimplex n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (integralChains X).X n) (Q t)))
        (integralChainCoordinates X n (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((integralChains X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (integralChains X).X i) (hc : c ∈ integralSmallChains U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ integralSmallChains U j := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (integralChains X).X n)
      (hc : c ∈ integralSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ integralSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (integralChains X).X a)
      (hc : c ∈ integralSmallChains U a) :
      (integralSubdivisionPrism X).hom a b c ∈ integralSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : integralSmallChains U a ≤ (integralSmallChains U (a + 1)).comap
          ((integralSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralSubdivisionPrism X).hom a (a + 1)
          (integralSingularGenerator s.val (ULift.up 1)) ∈ integralSmallChains U (a + 1)
        have hgen : (integralSubdivisionPrism X).hom a (a + 1)
            (integralSingularGenerator s.val (ULift.up 1)) =
          integralTupleRealization a (a + 1) s.val
            (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
              (Finsupp.single (integralSimplexVertices a) 1)) := by
          let Q (t : C(integralSimplex a, X)) :=
            integralTupleRealization a (a + 1) t
              (integralOrderedPrism (integralSimplexBarycenter a) (a + 1)
                (Finsupp.single (integralSimplexVertices a) 1))
          let : MulAction Int ((integralChains X).X (a + 1)) :=
            ((integralChains X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [integralSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (integralChains X).X (a + 1)) Int
            (fun t : C(integralSimplex a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (integralChains X).X (a + 1)) (Q t)))
            (integralChainCoordinates X a (integralSingularGenerator s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((integralChains X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(integralSubdivisionPrism X).zero a b hab]
      exact (integralSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (integralSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (integralChains X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ integralSmallChains U n := by
  let S : CategoryTheory.End (integralChains X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hS (m : Nat) (s : C(integralSimplex m, X)) :
      (integralBarycentricSubdivision X).f m (integralSingularGenerator s (ULift.up 1)) =
        integralTupleRealization m m s
          (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
            (Finsupp.single (integralSimplexVertices m) 1)) := by
    let Q (t : C(integralSimplex m, X)) :=
      integralTupleRealization m m t
        (integralOrderedSubdivision (integralSimplexBarycenter m) (m + 1)
          (Finsupp.single (integralSimplexVertices m) 1))
    let : MulAction Int ((integralChains X).X m) :=
      ((integralChains X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (integralChains X).X m) Int
      (fun t : C(integralSimplex m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (integralChains X).X m) (Q t)))
      (integralChainCoordinates X m (integralSingularGenerator s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((integralChains X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (integralBarycentricSubdivision X).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) b) := by
    have he : ((integralBarycentricSubdivision X).f m).hom.comp
          (integralTupleRealization d m s) =
        (integralTupleRealization d m s).comp
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (integralBarycentricSubdivision X).f m
          (integralTupleRealization d m s (Finsupp.single w 1)) =
        integralTupleRealization d m s
          (integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → integralSimplex m) :
          integralSimplexAffine w (integralSimplexBarycenter m k v) =
            integralSimplexBarycenter d k (integralSimplexAffine w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : integralSimplexAffine w ∘ integralSimplexVertices m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (integralSimplexBarycenter m)
          (integralSimplexBarycenter d) (integralSimplexAffine w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(integralSimplex d, X))
      (b : integralOrderedChains (integralSimplex d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          ((integralOrderedSubdivision (integralSimplexBarycenter d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (integralBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (integralChains X).X m)
      (hb : b ∈ integralSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ integralSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(integralSimplex n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (integralSingularGenerator s (ULift.up 1)) ∈ integralSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (integralSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IntegralSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (integralSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change integralSingularGenerator s (ULift.up 1) ∈ integralSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (integralSimplex (m + 1)) := fun i => s ⁻¹' U i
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
        let b := (integralOrderedSubdivision (integralSimplexBarycenter (m + 1))
          (m + 2) ^ r) (Finsupp.single (integralSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (integralSimplexVertices (m + 1) i)
              (integralSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (integralSimplexVertices (m + 1) i).property
            (integralSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → integralSimplex (m + 1)) (hw : w ∈ b.support) :
            IntegralSmallSimplex U (s.comp (integralSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (integralSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (integralSimplexAffine w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (integralSimplexVertices (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : integralTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (integralSimplexVertices (m + 1)) 1) =
              integralSingularGenerator s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change integralTupleRealization (m + 1) (m + 1) s b ∈ integralSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change integralTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ integralSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (integralSmallChains U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (integralChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ integralSmallChains U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := integralChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (integralSingularGenerator s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

private theorem integralHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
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

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (integralChains X).X n)
    (hc : (integralChains X).d n (n - 1) c = 0)
    (hsmall : c ∈ integralSmallChains U n)
    (b : (integralChains X).X (n + 1))
    (hb : (integralChains X).d (n + 1) n b = c) :
    ∃ b' : (integralChains X).X (n + 1),
      b' ∈ integralSmallChains U (n + 1) ∧
      (integralChains X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := integralChains X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (integralSmallChains U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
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

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallChainInclusion U) n) := by
  let K := integralChains X
  let L := integralSmallChainComplex U
  let f := integralSmallChainInclusion U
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
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := integralSubdivisionIterate X k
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
        (integralIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (integralSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (integralChains A).X n)
    (hc : c ∈ integralSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (integralSubspaceChains A).f n c ∈ integralSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : integralSmallChains V n ≤
      (integralSmallChains U n).comap ((integralSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (integralSubspaceChains A).f n (integralSingularGenerator s.val (ULift.up 1)) =
      integralSingularGenerator (v.comp s.val) (ULift.up 1) at he
    change (integralSubspaceChains A).f n (integralSingularGenerator s.val (ULift.up 1))
      ∈ integralSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def integralSmallSubspaceChains (U : I → Set X) (A : Set X) :
    integralSmallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      integralSmallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (integralSmallChains V n) := (integralSmallChains V n).module
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U n)
      (((integralSubspaceChains A).f n).hom.domRestrict (integralSmallChains V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((integralSubspaceChains A).comm i j)

theorem integralSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallSubspaceChains U A ) ( integralSmallChainInclusion U)) =
      (CategoryStruct.comp (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        integralSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (integralSmallSubspaceChains U A) := by
  let : Mono (integralSubspaceChains A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((integralSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSmallSubspaceChains U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    integralSmallChainComplex U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (integralSmallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def integralSmallRelativeComparison (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ integralRelativeChains A :=
  cokernel.map (integralSmallSubspaceChains U A) (integralSubspaceChains A)
    (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (integralSmallChainInclusion U) (integralSmallSubspaceChains_inclusion U A)

theorem integralSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( integralSmallRelativeComparison U A)) =
      (CategoryStruct.comp (integralSmallChainInclusion U ) ( integralRelativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (integralSmallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (integralSmallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := integralSmallChainInclusion V
      τ₂ := integralSmallChainInclusion U
      τ₃ := integralSmallRelativeComparison U A
      comm₁₂ := integralSmallSubspaceChains_inclusion U A
      comm₂₃ := (integralSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallRelativeComparison U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end Poincare.Topology

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem integralCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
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
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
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
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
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
  let jA := integralSmallChainInclusion UA
  let jB := integralSmallChainInclusion UB
  let j := integralSmallChainInclusion U
  let : IsIso jA := integralSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := integralSmallChainInclusion_isIso_of_univ UB false hUB
  let f := integralSubspaceChains AB
  let g := integralSmallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( integralSmallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := integralChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( integralSubspaceChains A)) :=
    integralSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = integralSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, integralSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( integralSubspaceChains B)) = (CategoryStruct.comp (t ) ( integralSubspaceChains A)) := by
    change (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _)) =
      (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := integralSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (integralChains B).X m) :
      j.f m (q.f m b) = (integralSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (integralSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (integralSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (integralSmallChainComplex U).X m) :
      ∃ (b : (integralChains B).X m) (c : (integralSmallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((integralSubspaceChains A).f m).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f m).hom := by
      rw [← integralSmallChains_two_eq_sup A B m]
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
  have hinter (m : Nat) (b : (integralChains B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (integralSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := integralCokernelMap_isIso f g p q w hspan hinter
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
  let c := integralSmallRelativeComparison U A
  have hr : (CategoryStruct.comp (integralRelativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = integralRelativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (integralRelativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      integralSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (integralRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  change HomologicalComplex.homologyMap (integralChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem integralToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (integralToRelativeHomology A (n + 1)) := by
  let S := integralPairSequence_shortExact A
  have hA := integral_contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    integralHomology X (n + 2) ≅
      integralHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A (n + 2)) :=
    integralToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (integralToRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (integralPairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (integral_contractible_homology_isZero B (n + 2) (by omega))
      (integral_contractible_homology_isZero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero integral homology. -/
def integralContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    integralHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A 1) :=
    integralToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    integral_open_cover_excision A B hA hB hcover 1
  let S := integralPairSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (integral_contractible_homology_isZero B 1 (by omega))
  exact asIso (integralToRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end Poincare.Topology

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def integralHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : integralHomology X n ≅ integralHomology Y n where
  hom := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n

end Poincare.Topology

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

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

end Poincare.Topology

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def integralSphereHomologySuccIso (n : Nat) :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology

end FzIntegralSphereHomology

noncomputable section FzIntegralSphereBase

/-!
# The first integral sphere homology groups

The contractible two-chart cover of the circle reduces its degree-one group
to the reduced degree-zero group of the zero-sphere. The higher displayed
groups then follow by the closed sphere recurrence.
-/


open CategoryTheory Limits Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def integralSphereH1Iso :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin 2)) 1) 1 ≅
      integralCoefficient := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover 0
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → sphere (0 : EuclideanSpace Real (Fin 2)) 1) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ sphere (0 : EuclideanSpace Real (Fin 1)) 1 :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (integralHomologyZeroAugmentation AB) ≅
        kernel (integralHomologyZeroAugmentation
          (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) := by
    apply kernel.mapIso (integralHomologyZeroAugmentation AB)
      (integralHomologyZeroAugmentation
      (sphere (0 : EuclideanSpace Real (Fin 1)) 1)) eH0 (Iso.refl _)
    change (CategoryStruct.comp (integralHomologyZeroAugmentation AB ) ( 𝟙 _)) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  exact ⟨eCover ≪≫ eKernelB ≪≫ eKernelS ≪≫
    integralZeroSphereAugmentationKernelIso⟩

def integralSphereH2Iso :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin 3)) 1) 2 ≅
      integralCoefficient :=
  integralSphereHomologySuccIso 0 ≪≫ integralSphereH1Iso

def integralSphereH3Iso :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin 4)) 1) 3 ≅
      integralCoefficient :=
  integralSphereHomologySuccIso 1 ≪≫ integralSphereH2Iso

end Poincare.Topology

end FzIntegralSphereBase

open OMA.S_mo_401520 MeasureTheory

namespace M401520

/-- Restrictions along `ι` of differentiable functions on `Fin m → ℝ`. -/
def smoothAlg {X : Type*} [TopologicalSpace X] {m : ℕ} (ι : C(X, Fin m → ℝ)) :
    Subalgebra ℝ C(X, ℝ) where
  carrier := {a | ∃ G : (Fin m → ℝ) → ℝ, Differentiable ℝ G ∧ ∀ x, a x = G (ι x)}
  mul_mem' := by
    rintro a b ⟨G, hG, ha⟩ ⟨G', hG', hb⟩
    exact ⟨fun v => G v * G' v, hG.mul hG', fun x => by simp [ha, hb]⟩
  add_mem' := by
    rintro a b ⟨G, hG, ha⟩ ⟨G', hG', hb⟩
    exact ⟨fun v => G v + G' v, hG.add hG', fun x => by simp [ha, hb]⟩
  one_mem' := ⟨fun _ => 1, differentiable_const _, fun x => rfl⟩
  zero_mem' := ⟨fun _ => 0, differentiable_const _, fun x => rfl⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiable_const _, fun x => rfl⟩

lemma smoothAlg_sep {X : Type*} [TopologicalSpace X] {m : ℕ} (ι : C(X, Fin m → ℝ))
    (hinj : Function.Injective ι) : (smoothAlg ι).SeparatesPoints := by
  intro x y hxy
  have hne : ι x ≠ ι y := fun h => hxy (hinj h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨fun z => ι z i, ⟨⟨fun z => ι z i, by fun_prop⟩, ⟨fun v => v i, differentiable_apply i,
    fun z => rfl⟩, rfl⟩, hi⟩

/-- Push-off: a map from a compact space that embeds as a null set of `ℝ^m` into `ℝ^m` can be
moved off the origin by an arbitrarily small perturbation. -/
lemma push_off {X : Type*} [TopologicalSpace X] [CompactSpace X] {m : ℕ} (ι : C(X, Fin m → ℝ))
    (hinj : Function.Injective ι) (hnull : volume (Set.range ι) = 0)
    (f : C(X, Fin m → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, Fin m → ℝ), (∀ x, ‖g x - f x‖ < ε) ∧ ∀ x, g x ≠ 0 := by
  have hA := smoothAlg_sep ι hinj
  have happ : ∀ i : Fin m, ∃ G : (Fin m → ℝ) → ℝ, Differentiable ℝ G ∧
      ∀ x, |G (ι x) - f x i| < ε / 2 := by
    intro i
    obtain ⟨a, ha⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      _ hA ⟨fun x => f x i, by fun_prop⟩ (ε / 2) (by positivity)
    obtain ⟨G, hG, hGa⟩ := a.2
    refine ⟨G, hG, fun x => ?_⟩
    have h1 := ContinuousMap.norm_coe_le_norm ((a : C(X, ℝ)) - ⟨fun x => f x i, by fun_prop⟩) x
    rw [← hGa x]
    exact lt_of_le_of_lt h1 ha
  choose G hG hGf using happ
  let P : (Fin m → ℝ) → (Fin m → ℝ) := fun v i => G i v
  have hP : Differentiable ℝ P := differentiable_pi.mpr hG
  have hPnull : volume (P '' Set.range ι) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hP.differentiableOn hnull
  have hball : volume (Metric.ball (0 : Fin m → ℝ) (ε / 2)) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity))).ne'
  obtain ⟨y, hy, hyP⟩ : ∃ y ∈ Metric.ball (0 : Fin m → ℝ) (ε / 2), y ∉ P '' Set.range ι := by
    by_contra h
    have h' : Metric.ball (0 : Fin m → ℝ) (ε / 2) ⊆ P '' Set.range ι :=
      fun y hy => by_contra fun hn => h ⟨y, hy, hn⟩
    exact hball (measure_mono_null h' hPnull)
  refine ⟨⟨fun x => P (ι x) - y, (hP.continuous.comp ι.continuous).sub continuous_const⟩, ?_, ?_⟩
  · intro x
    have h1 : ‖P (ι x) - f x‖ < ε / 2 := by
      rw [pi_norm_lt_iff (by positivity)]
      intro i
      exact hGf i x
    have h2 : ‖y‖ < ε / 2 := by simpa using hy
    calc ‖(P (ι x) - y) - f x‖ = ‖(P (ι x) - f x) - y‖ := by congr 1; abel
      _ ≤ ‖P (ι x) - f x‖ + ‖y‖ := norm_sub_le _ _
      _ < ε := by linarith
  · intro x hx
    apply hyP
    refine ⟨ι x, ⟨x, rfl⟩, ?_⟩
    have : P (ι x) - y = 0 := hx
    exact sub_eq_zero.mp this

lemma sphere_norm {n : ℕ} (x : Sphere n) : ‖x.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.2

/-- The cone map `(x, t) ↦ (1 - t) x` from the cylinder over the sphere onto the disk. -/
noncomputable def coneMap (d : ℕ) : C(Sphere (d + 1) × unitInterval, Disk (d + 1)) where
  toFun z := ⟨(1 - (z.2 : ℝ)) • z.1.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, sphere_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [z.2.2.2])]
    linarith [z.2.2.1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)

lemma coneMap_val (d : ℕ) (x : Sphere (d + 1)) (t : unitInterval) :
    (coneMap d (x, t)).1 = (1 - (t : ℝ)) • x.1 := rfl

lemma coneMap_surj (d : ℕ) : Function.Surjective (coneMap d) := by
  intro v
  by_cases hv : v.1 = 0
  · refine ⟨(⟨fun _ => 1, by simp⟩, 1), ?_⟩
    apply Subtype.ext
    rw [coneMap_val, hv]
    simp
  · have hpos : 0 < ‖v.1‖ := norm_pos_iff.mpr hv
    have hle : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    refine ⟨(⟨‖v.1‖⁻¹ • v.1, by simp [norm_smul, hpos.ne']⟩,
      ⟨1 - ‖v.1‖, by constructor <;> linarith⟩), ?_⟩
    apply Subtype.ext
    rw [coneMap_val]
    simp [smul_smul, hpos.ne']

/-- Brick 1: a homotopy from `f` to a constant map gives an extension of `f` over the disk. -/
lemma extend_of_homotopy {Y : Type*} [TopologicalSpace Y] (d : ℕ)
    (H : C(Sphere (d + 1) × unitInterval, Y)) (y0 : Y) (h1 : ∀ x, H (x, 1) = y0) :
    ∃ F : C(Disk (d + 1), Y), ∀ x, F (bdry x) = H (x, 0) := by
  have hq : Topology.IsQuotientMap (coneMap d) :=
    (coneMap d).continuous.isClosedMap.isQuotientMap (coneMap d).continuous (coneMap_surj d)
  have hfac : Function.FactorsThrough H (coneMap d) := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ h
    have hv : (1 - (t : ℝ)) • x.1 = (1 - (t' : ℝ)) • x'.1 := congrArg Subtype.val h
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, sphere_norm, sphere_norm, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2]), abs_of_nonneg (by linarith [t'.2.2])]
      at hn
    have htt : t = t' := Subtype.ext (by linarith)
    subst htt
    by_cases ht : (t : ℝ) = 1
    · have ht1 : t = 1 := Subtype.ext ht
      rw [ht1, h1, h1]
    · have hne : (1 - (t : ℝ)) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
      have hxx : x = x' := Subtype.ext (smul_right_injective _ hne hv)
      rw [hxx]
  refine ⟨hq.lift H hfac, fun x => ?_⟩
  have h := congrArg (fun G : C(Sphere (d + 1) × unitInterval, Y) => G (x, 0))
    (hq.lift_comp H hfac)
  have hb : coneMap d (x, 0) = bdry x := by
    apply Subtype.ext
    rw [coneMap_val]
    simp [bdry]
  simp only [ContinuousMap.comp_apply] at h
  rw [← hb]
  exact h

/-- `ConnectedThrough` from null-homotopies. -/
lemma connectedThrough_of_homotopies {Y : Type} [TopologicalSpace Y] (hY : PathConnectedSpace Y)
    (k : ℕ)
    (h : ∀ d, 1 ≤ d → d ≤ k → ∀ f : C(Sphere (d + 1), Y),
      ∃ (H : C(Sphere (d + 1) × unitInterval, Y)) (y0 : Y),
        (∀ x, H (x, 0) = f x) ∧ ∀ x, H (x, 1) = y0) :
    ConnectedThrough k Y := by
  refine ⟨hY, fun d hd hdk f => ?_⟩
  obtain ⟨H, y0, h0, h1⟩ := h d hd hdk f
  obtain ⟨F, hF⟩ := extend_of_homotopy d H y0 h1
  exact ⟨F, fun x => by rw [hF, h0]⟩

/-- The sup-norm sphere, included into `ℝ^c` by padding with zeros. -/
def padIncl (c d : ℕ) : C(Sphere (d + 1), Fin c → ℝ) where
  toFun x i := if h : i.val < d + 1 then x.1 ⟨i.val, h⟩ else 0
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    by_cases h : i.val < d + 1
    · simp only [h, dite_true]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [h, dite_false]
      exact continuous_const

lemma padIncl_apply (c d : ℕ) (x : Sphere (d + 1)) (j : Fin (d + 1)) (hj : j.val < c) :
    padIncl c d x ⟨j.val, hj⟩ = x.1 j := by
  have h : (⟨j.val, hj⟩ : Fin c).val < d + 1 := j.2
  show (if h : (⟨j.val, hj⟩ : Fin c).val < d + 1 then x.1 ⟨_, h⟩ else 0) = x.1 j
  rw [dif_pos h]

lemma padIncl_inj (c d : ℕ) (hd : d + 1 ≤ c) : Function.Injective (padIncl c d) := by
  intro x x' h
  apply Subtype.ext
  funext j
  have h1 := congrFun h ⟨j.val, lt_of_lt_of_le j.2 hd⟩
  rw [padIncl_apply, padIncl_apply] at h1
  exact h1

lemma sphere_coord (n : ℕ) (x : Sphere (n + 1)) : ∃ i, |x.1 i| = 1 := by
  by_contra hcon
  have h1 : ∀ i, ‖x.1 i‖ < 1 := by
    intro i
    have h2 := norm_le_pi_norm x.1 i
    rw [sphere_norm] at h2
    rw [Real.norm_eq_abs] at h2 ⊢
    exact lt_of_le_of_ne h2 (not_exists.mp hcon i)
  have h3 := (pi_norm_lt_iff one_pos).mpr h1
  rw [sphere_norm] at h3
  exact lt_irrefl _ h3

lemma padIncl_null (c d : ℕ) (hd : d + 1 ≤ c) : volume (Set.range (padIncl c d)) = 0 := by
  have hsub : Set.range (padIncl c d) ⊆
      ⋃ i : Fin c, ({v : Fin c → ℝ | v i = 1} ∪ {v : Fin c → ℝ | v i = -1}) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨j, hj⟩ := sphere_coord d x
    refine Set.mem_iUnion.mpr ⟨⟨j.val, lt_of_lt_of_le j.2 hd⟩, ?_⟩
    have hval := padIncl_apply c d x j (lt_of_lt_of_le j.2 hd)
    rcases (abs_eq zero_le_one).mp hj with h | h
    · left
      show padIncl c d x _ = 1
      rw [hval, h]
    · right
      show padIncl c d x _ = -1
      rw [hval, h]
  refine measure_mono_null hsub ?_
  refine (measure_iUnion_null_iff).mpr fun i => ?_
  rw [volume_pi]
  exact measure_union_null (Measure.pi_hyperplane _ i 1) (Measure.pi_hyperplane _ i (-1))

abbrev W (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Brick 2: a map of the `d`-dimensional sup-norm sphere into the unit sphere of the coordinate
subspace `ℝ^(c+1)` of `ℝ^N` is null-homotopic inside that sphere when `d < c`. -/
lemma lowdim_null {N c d : ℕ} (hc : c < N) (hd : d + 1 ≤ c) (y : C(Sphere (d + 1), W N))
    (hy : ∀ k, ‖y k‖ = 1) (hz : ∀ k (i : Fin N), c < i.val → y k i = 0) :
    ∃ H : C(Sphere (d + 1) × unitInterval, W N), (∀ z, ‖H z‖ = 1) ∧
      (∀ z (i : Fin N), c < i.val → H z i = 0) ∧ (∀ k, H (k, 0) = y k) ∧
      ∀ k, H (k, 1) = EuclideanSpace.single ⟨c, hc⟩ (1 : ℝ) := by
  have hycont : ∀ i : Fin N, Continuous fun k : Sphere (d + 1) => y k i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp y.continuous
  let f : C(Sphere (d + 1), Fin c → ℝ) :=
    ⟨fun k j => y k ⟨j.val, lt_trans j.2 hc⟩, continuous_pi fun j => hycont _⟩
  have hεpos : (0 : ℝ) < 1 / (N + 1) := by positivity
  obtain ⟨g, hgf, hg0⟩ :=
    push_off (padIncl c d) (padIncl_inj c d hd) (padIncl_null c d hd) f hεpos
  have hgc : ∀ k (j : Fin c), |g k j - y k ⟨j.val, lt_trans j.2 hc⟩| < 1 / (N + 1) := by
    intro k j
    have h1 := norm_le_pi_norm (g k - f k) j
    rw [Real.norm_eq_abs] at h1
    exact lt_of_le_of_lt h1 (hgf k)
  let yh : Sphere (d + 1) → Fin N → ℝ := fun k i =>
    if h : i.val < c then g k ⟨i.val, h⟩ else y k i
  let Q : Sphere (d + 1) → ℝ → ℝ → Fin N → ℝ := fun k a b i =>
    (1 - a) * y k i + a * ((1 - b) * yh k i + b * (if i.val = c then 1 else 0))
  have hQne : ∀ k a b, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (b = 0 ∨ a = 1) → Q k a b ≠ 0 := by
    intro k a b ha0 ha1 hb0 hb1 hab hQ
    have hQi : ∀ i : Fin N,
        (1 - a) * y k i + a * ((1 - b) * yh k i + b * (if i.val = c then 1 else 0)) = 0 :=
      fun i => congrFun hQ i
    rcases hab with hb | ha
    · subst hb
      have hsmall : ∀ i : Fin N, (y k i) ^ 2 ≤ (1 / (N + 1 : ℝ)) ^ 2 := by
        intro i
        have hi := hQi i
        by_cases hic : i.val < c
        · have hyh : yh k i = g k ⟨i.val, hic⟩ := dif_pos hic
          rw [hyh] at hi
          have hgi : |g k ⟨i.val, hic⟩ - y k i| < 1 / (N + 1) := hgc k ⟨i.val, hic⟩
          have habs : |y k i| ≤ 1 / (N + 1 : ℝ) := by
            have e : y k i = - a * (g k ⟨i.val, hic⟩ - y k i) := by linear_combination hi
            rw [e, abs_mul, abs_neg, abs_of_nonneg ha0]
            calc a * |g k ⟨i.val, hic⟩ - y k i| ≤ 1 * (1 / (N + 1 : ℝ)) :=
                  mul_le_mul ha1 hgi.le (abs_nonneg _) zero_le_one
              _ = 1 / (N + 1 : ℝ) := one_mul _
          calc (y k i) ^ 2 = |y k i| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / (N + 1 : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have hyh : yh k i = y k i := dif_neg hic
          rw [hyh] at hi
          have h0 : y k i = 0 := by linear_combination hi
          rw [h0, zero_pow two_ne_zero]
          positivity
      have hsum : ‖y k‖ ^ 2 = ∑ i, (y k i) ^ 2 := EuclideanSpace.real_norm_sq_eq (y k)
      have hle : ∑ i : Fin N, (y k i) ^ 2 ≤ ∑ i : Fin N, (1 / (N + 1 : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun i _ => hsmall i
      rw [← hsum, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        one_pow] at hle
      have hN : (N : ℝ) * (1 / (N + 1 : ℝ)) ^ 2 < 1 := by
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
        nlinarith
      linarith
    · subst ha
      by_cases hb : b = 1
      · subst hb
        have hi := hQi ⟨c, hc⟩
        simp at hi
      · have hb' : (1 - b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
        apply hg0 k
        funext j
        have hi := hQi ⟨j.val, lt_trans j.2 hc⟩
        have hyh : yh k ⟨j.val, lt_trans j.2 hc⟩ = g k j := dif_pos j.2
        have hne : ¬ ((⟨j.val, lt_trans j.2 hc⟩ : Fin N).val = c) := ne_of_lt j.2
        rw [hyh, if_neg hne] at hi
        have h0 : (1 - b) * g k j = 0 := by linear_combination hi
        exact (mul_eq_zero.mp h0).resolve_left hb'
  let s1 : unitInterval → ℝ := fun t => min (2 * (t : ℝ)) 1
  let s2 : unitInterval → ℝ := fun t => max (2 * (t : ℝ) - 1) 0
  have hs : ∀ t : unitInterval,
      0 ≤ s1 t ∧ s1 t ≤ 1 ∧ 0 ≤ s2 t ∧ s2 t ≤ 1 ∧ (s2 t = 0 ∨ s1 t = 1) := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    refine ⟨le_min (by linarith) zero_le_one, min_le_right _ _, le_max_right _ _,
      max_le (by linarith) zero_le_one, ?_⟩
    rcases le_total (2 * (t : ℝ)) 1 with h | h
    · left
      exact max_eq_right (by linarith)
    · right
      exact min_eq_right h
  let L : Sphere (d + 1) × unitInterval → W N := fun z =>
    WithLp.toLp 2 (Q z.1 (s1 z.2) (s2 z.2))
  have hLi : ∀ z i, (L z) i = Q z.1 (s1 z.2) (s2 z.2) i := fun z i => rfl
  have hLne : ∀ z, L z ≠ 0 := by
    intro z hz0
    obtain ⟨a0, a1, b0, b1, hab⟩ := hs z.2
    apply hQne z.1 _ _ a0 a1 b0 b1 hab
    funext i
    rw [← hLi, hz0]
    rfl
  have hLcont : Continuous L := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have hy' : Continuous fun z : Sphere (d + 1) × unitInterval => y z.1 i :=
      (hycont i).comp continuous_fst
    have hyh : Continuous fun z : Sphere (d + 1) × unitInterval => yh z.1 i := by
      by_cases hic : i.val < c
      · have e : (fun z : Sphere (d + 1) × unitInterval => yh z.1 i) =
            fun z => g z.1 ⟨i.val, hic⟩ := by
          funext z
          exact dif_pos hic
        rw [e]
        exact (continuous_apply _).comp (g.continuous.comp continuous_fst)
      · have e : (fun z : Sphere (d + 1) × unitInterval => yh z.1 i) = fun z => y z.1 i := by
          funext z
          exact dif_neg hic
        rw [e]
        exact hy'
    have h1 : Continuous fun z : Sphere (d + 1) × unitInterval => s1 z.2 :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).min continuous_const
    have h2 : Continuous fun z : Sphere (d + 1) × unitInterval => s2 z.2 :=
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const).max continuous_const
    exact ((continuous_const.sub h1).mul hy').add
      (h1.mul (((continuous_const.sub h2).mul hyh).add (h2.mul continuous_const)))
  refine ⟨⟨fun z => ‖L z‖⁻¹ • L z,
    (hLcont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hLne z)).smul hLcont⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    show ‖‖L z‖⁻¹ • L z‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hLne z))]
  · intro z i hi
    show (‖L z‖⁻¹ • L z) i = 0
    have h1 : ¬ i.val < c := not_lt.mpr hi.le
    have h2 : ¬ i.val = c := ne_of_gt hi
    have hyh : yh z.1 i = y z.1 i := dif_neg h1
    have hL0 : (L z) i = 0 := by
      rw [hLi]
      show (1 - s1 z.2) * y z.1 i + s1 z.2 * ((1 - s2 z.2) * yh z.1 i +
        s2 z.2 * (if i.val = c then 1 else 0)) = 0
      rw [hyh, if_neg h2, hz z.1 i hi]
      ring
    rw [PiLp.smul_apply, hL0, smul_zero]
  · intro k
    have e1 : s1 0 = 0 := by simp [s1]
    have e2 : s2 0 = 0 := by simp [s2]
    have hL : L (k, 0) = y k := by
      ext i
      rw [hLi]
      show (1 - s1 0) * y k i + s1 0 * ((1 - s2 0) * yh k i +
        s2 0 * (if i.val = c then 1 else 0)) = y k i
      rw [e1, e2]
      ring
    show ‖L (k, 0)‖⁻¹ • L (k, 0) = y k
    rw [hL, hy]
    simp
  · intro k
    have e1 : s1 1 = 1 := by simp [s1]
    have e2 : s2 1 = 1 := by
      simp only [s2, Set.Icc.coe_one]
      norm_num
    have hL : L (k, 1) = EuclideanSpace.single ⟨c, hc⟩ (1 : ℝ) := by
      ext i
      rw [hLi]
      show (1 - s1 1) * y k i + s1 1 * ((1 - s2 1) * yh k i +
        s2 1 * (if i.val = c then 1 else 0)) = _
      rw [e1, e2]
      simp [Fin.ext_iff]
    show ‖L (k, 1)‖⁻¹ • L (k, 1) = _
    rw [hL]
    simp

end M401520

open OMA.S_mo_401520 MeasureTheory

namespace M401520

/-- The coefficient module of integral homology, in the form used by the wiki homology file of
mo-442154 (there it is called `integralCoefficient`), so that its lemmas apply verbatim. -/
abbrev ZCoef : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

open CategoryTheory in
/-- Integral singular homology in degree `n`, as a functor on spaces. On objects it is the
`integralHomology X n` of the wiki homology file. -/
noncomputable abbrev HZ (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj ZCoef

open CategoryTheory in
/-- Positive-degree integral homology of a contractible space vanishes. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/94672f7a6406da3ab0f41e19a9051817e8974e9d/proofs/mo-442154.lean (via LTS Wiki)
lemma HZ_isZero_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ)
    (hn : n ≠ 0) : Limits.IsZero ((HZ n).obj (TopCat.of X)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let b : TopCat.of PUnit.{1} ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const PUnit.{1} x)
  have hz : Limits.IsZero ((HZ n).obj (TopCat.of PUnit.{1})) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) n ZCoef (TopCat.of PUnit.{1}) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) (a ≫ b) := H
  have heq : (HZ n).map (𝟙 (TopCat.of X)) = (HZ n).map (a ≫ b) :=
    H'.congr_homologyMap_singularChainComplexFunctor ZCoef n
  rw [Limits.IsZero.iff_id_eq_zero, ← (HZ n).map_id, heq, Functor.map_comp,
    hz.eq_of_tgt ((HZ n).map a) 0, Limits.zero_comp]

/-- The inclusion of the boundary sphere into the disk, as a continuous map. -/
def bdryMap (n : ℕ) : C(Sphere n, Disk n) where
  toFun := bdry
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

instance disk_contractible (n : ℕ) : ContractibleSpace (Disk n) :=
  (convex_closedBall (0 : Coord n) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

open CategoryTheory in
/-- A sphere map that is not zero on homology in a positive degree does not extend over the
disk. -/
lemma no_extension_of_homology {Y : Type} [TopologicalSpace Y] {m : ℕ} (f : C(Sphere m, Y))
    (n : ℕ) (hn : n ≠ 0) (h : (HZ n).map (TopCat.ofHom f) ≠ 0) :
    ¬ ∃ N : C(Disk m, Y), ∀ x, N (bdry x) = f x := by
  rintro ⟨N, hN⟩
  apply h
  have hf : TopCat.ofHom f = TopCat.ofHom (bdryMap m) ≫ TopCat.ofHom N := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (hN x).symm
  rw [hf, Functor.map_comp,
    (HZ_isZero_of_contractible (Disk m) n hn).eq_of_tgt ((HZ n).map (TopCat.ofHom (bdryMap m))) 0,
    Limits.zero_comp]

open CategoryTheory in
lemma HZ_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (g : C(X, Y)) (n : ℕ) (z : (HZ n).obj (TopCat.of X)) :
    ((HZ n).map (TopCat.ofHom (f.comp g))).hom z =
      ((HZ n).map (TopCat.ofHom f)).hom (((HZ n).map (TopCat.ofHom g)).hom z) := by
  have h : TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f := rfl
  rw [h, Functor.map_comp]
  rfl

open CategoryTheory in
lemma HZ_id {X : Type} [TopologicalSpace X] (n : ℕ) (z : (HZ n).obj (TopCat.of X)) :
    ((HZ n).map (TopCat.ofHom (ContinuousMap.id X))).hom z = z := by
  have h : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- Inclusion of a subset. -/
def inclSub {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Inclusion of the intersection of two subsets into the first one. -/
def inclInter {X : Type} [TopologicalSpace X] (A B : Set X) : C((A ∩ B : Set X), A) :=
  ⟨fun e => ⟨e.1, e.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩

end M401520

namespace M401520

open CategoryTheory Poincare.Topology in
/-- Mayer-Vietoris exactness in degree 5: for an open cover `X = A ∪ B`, a class of `A` that
dies in `X` comes from `A ∩ B`. From excision for open covers and the long exact sequence of a
pair (both from the homology file of mo-442154). -/
theorem MV_five (X : Type) [TopologicalSpace X] (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcov : A ∪ B = Set.univ) (z : (HZ 5).obj (TopCat.of A))
    (hz : ((HZ 5).map (TopCat.ofHom (inclSub A))).hom z = 0) :
    ∃ w : (HZ 5).obj (TopCat.of (A ∩ B : Set X)),
      ((HZ 5).map (TopCat.ofHom (inclInter A B))).hom w = z := by
  let AB : Set A := (Subtype.val : A → X) ⁻¹' B
  let ι : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmaps : Set.MapsTo ι AB B := fun _ hb => hb
  have hiso : IsIso (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5) :=
    integral_open_cover_excision B A hB hA (by rw [Set.union_comm]; exact hcov) 5
  have hproj := integralRelativeMap_projection ι hmaps
  have hsq : HomologicalComplex.homologyMap (integralRelativeProjection AB) 5 ≫
      HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5 =
      HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom ι)) 5 ≫
        HomologicalComplex.homologyMap (integralRelativeProjection B) 5 := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun k => HomologicalComplex.homologyMap k 5) hproj
  have hz' : (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom ι)) 5).hom z = 0 := hz
  have h1 : (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5).hom
      ((HomologicalComplex.homologyMap (integralRelativeProjection AB) 5).hom z) = 0 := by
    have h := congrArg (fun k => k.hom z) hsq
    have h' : (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5).hom
        ((HomologicalComplex.homologyMap (integralRelativeProjection AB) 5).hom z) =
        (HomologicalComplex.homologyMap (integralRelativeProjection B) 5).hom
          ((HomologicalComplex.homologyMap
            (integralChainsFunctor.map (TopCat.ofHom ι)) 5).hom z) := h
    rw [h', hz', map_zero]
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h2 : (HomologicalComplex.homologyMap (integralRelativeProjection AB) 5).hom z = 0 :=
    hinj (h1.trans
      (map_zero (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5).hom).symm)
  have hex := (integralPairSequence_shortExact AB).homology_exact₂ 5
  obtain ⟨w0, hw0⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex z h2
  let h : C(AB, (A ∩ B : Set X)) :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val)
        (fun x => ⟨x.1.2, x.2⟩)⟩
  have hw1 : ((HZ 5).map (TopCat.ofHom ((inclInter A B).comp h))).hom w0 = z := hw0
  exact ⟨((HZ 5).map (TopCat.ofHom h)).hom w0, (HZ_comp (inclInter A B) h 5 w0).symm.trans hw1⟩

end M401520

namespace M401520

open CategoryTheory in
/-- A constant map is zero in positive-degree homology. -/
lemma HZ_const {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] (g : C(Z, Y)) (y : Y)
    (hg : ∀ x, g x = y) (n : ℕ) (hn : n ≠ 0) (w : (HZ n).obj (TopCat.of Z)) :
    ((HZ n).map (TopCat.ofHom g)).hom w = 0 := by
  have hfac : g = (ContinuousMap.const PUnit.{1} y).comp (ContinuousMap.const Z PUnit.unit) :=
    ContinuousMap.ext fun x => hg x
  have hz : Limits.IsZero ((HZ n).obj (TopCat.of PUnit.{1})) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) n ZCoef (TopCat.of PUnit.{1}) hn
  have h0 : (HZ n).map (TopCat.ofHom (ContinuousMap.const Z PUnit.unit)) = 0 :=
    hz.eq_of_tgt _ 0
  rw [hfac, HZ_comp, h0]
  simp

open CategoryTheory Poincare.Topology in
/-- Mayer-Vietoris, generation: if `X = A ∪ B` is an open cover with contractible intersection,
every class of `H_5(X)` is a sum of a class of `A` and a class of `B`. -/
theorem MV_gen (X : Type) [TopologicalSpace X] (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcov : A ∪ B = Set.univ) (hc : ContractibleSpace (A ∩ B : Set X))
    (z : (HZ 5).obj (TopCat.of X)) :
    ∃ (a : (HZ 5).obj (TopCat.of A)) (b : (HZ 5).obj (TopCat.of B)),
      z = ((HZ 5).map (TopCat.ofHom (inclSub A))).hom a +
        ((HZ 5).map (TopCat.ofHom (inclSub B))).hom b := by
  let BA : Set B := (Subtype.val : B → X) ⁻¹' A
  let ι : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmaps : Set.MapsTo ι BA A := fun _ hb => hb
  have hiso : IsIso (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5) :=
    integral_open_cover_excision A B hA hB hcov 5
  have hsurj : Function.Surjective
      (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨r, hr⟩ := hsurj ((HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom z)
  have hsub : ∀ x : (HZ 4).obj (TopCat.of BA), x = 0 := by
    intro x
    let e := intersectionPreimageHomeomorph A B
    let u : C(BA, (A ∩ B : Set X)) := ⟨e.symm, e.symm.continuous⟩
    let v : C((A ∩ B : Set X), BA) := ⟨e, e.continuous⟩
    have hvu : v.comp u = ContinuousMap.id BA := by
      apply ContinuousMap.ext
      intro y
      exact e.apply_symm_apply y
    have hz4 : (HZ 4).map (TopCat.ofHom u) = 0 :=
      (HZ_isZero_of_contractible (A ∩ B : Set X) 4 (by norm_num)).eq_of_tgt _ 0
    have h1 : ((HZ 4).map (TopCat.ofHom (v.comp u))).hom x = 0 := by
      rw [HZ_comp, hz4]
      simp
    rw [hvu] at h1
    exact (HZ_id 4 x).symm.trans h1
  have hex3 := (integralPairSequence_shortExact BA).homology_exact₃ 5 4 rfl
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex3 r (hsub _)
  have hproj := integralRelativeMap_projection ι hmaps
  have hsq : HomologicalComplex.homologyMap (integralRelativeProjection BA) 5 ≫
      HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5 =
      HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom ι)) 5 ≫
        HomologicalComplex.homologyMap (integralRelativeProjection A) 5 := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun k => HomologicalComplex.homologyMap k 5) hproj
  have hb' : (HomologicalComplex.homologyMap (integralRelativeProjection BA) 5).hom b = r := hb
  have h1 : (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom
      ((HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom ι)) 5).hom b) =
      (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom z := by
    have h := congrArg (fun k => k.hom b) hsq
    have h' : (HomologicalComplex.homologyMap (integralRelativeMap ι hmaps) 5).hom
        ((HomologicalComplex.homologyMap (integralRelativeProjection BA) 5).hom b) =
        (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom
          ((HomologicalComplex.homologyMap
            (integralChainsFunctor.map (TopCat.ofHom ι)) 5).hom b) := h
    rw [← h', hb']
    exact hr
  obtain ⟨yb, hyb⟩ : ∃ yb : (HZ 5).obj (TopCat.of X),
      yb = ((HZ 5).map (TopCat.ofHom (inclSub B))).hom b := ⟨_, rfl⟩
  have h1' : (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom yb =
      (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom z := by
    rw [hyb]
    exact h1
  have h2 : (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom (z - yb) = 0 :=
    (map_sub (HomologicalComplex.homologyMap (integralRelativeProjection A) 5).hom z yb).trans
      (sub_eq_zero.mpr h1'.symm)
  have hex2 := (integralPairSequence_shortExact A).homology_exact₂ 5
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex2 (z - yb) h2
  have ha' : ((HZ 5).map (TopCat.ofHom (inclSub A))).hom a = z - yb := ha
  refine ⟨a, b, ?_⟩
  have hfin : z = ((HZ 5).map (TopCat.ofHom (inclSub A))).hom a + yb :=
    eq_add_of_sub_eq ha'.symm
  rw [hyb] at hfin
  exact hfin

/-- Additivity: if `m` agrees with `p1` on `A` and with `p2` on `B`, while `p2` is constant on
`A` and `p1` is constant on `B`, then `m = p1 + p2` in `H_5`. -/
theorem additivity {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcov : A ∪ B = Set.univ)
    (hc : ContractibleSpace (A ∩ B : Set X)) (m p1 p2 : C(X, Y)) (y1 y2 : Y)
    (hA1 : ∀ x ∈ A, m x = p1 x) (hA2 : ∀ x ∈ A, p2 x = y2)
    (hB2 : ∀ x ∈ B, m x = p2 x) (hB1 : ∀ x ∈ B, p1 x = y1)
    (z : (HZ 5).obj (TopCat.of X)) :
    ((HZ 5).map (TopCat.ofHom m)).hom z =
      ((HZ 5).map (TopCat.ofHom p1)).hom z + ((HZ 5).map (TopCat.ofHom p2)).hom z := by
  obtain ⟨a, b, rfl⟩ := MV_gen X A B hA hB hcov hc z
  have e1 : m.comp (inclSub A) = p1.comp (inclSub A) :=
    ContinuousMap.ext fun x => hA1 x.1 x.2
  have e2 : m.comp (inclSub B) = p2.comp (inclSub B) :=
    ContinuousMap.ext fun x => hB2 x.1 x.2
  have z1 : ((HZ 5).map (TopCat.ofHom (p2.comp (inclSub A)))).hom a = 0 :=
    HZ_const _ y2 (fun x => hA2 x.1 x.2) 5 (by norm_num) a
  have z2 : ((HZ 5).map (TopCat.ofHom (p1.comp (inclSub B)))).hom b = 0 :=
    HZ_const _ y1 (fun x => hB1 x.1 x.2) 5 (by norm_num) b
  rw [map_add, map_add, map_add, ← HZ_comp, ← HZ_comp, ← HZ_comp, ← HZ_comp, ← HZ_comp,
    ← HZ_comp, e1, e2, z1, z2, add_zero, zero_add]

end M401520

open OMA.S_mo_401520

namespace M401520

abbrev V := EuclideanSpace ℝ (Fin 7)

/-- The gluing map: triples the polar angle of `u` about `x`. -/
noncomputable def F (x u : V) : V :=
  (4 * (inner ℝ x u) ^ 2 - 1) • u - (2 * inner ℝ x u) • x

/-- The point of the total space with base point `b`, pole `x` and disk coordinate `u`. The last
component makes the radial deformation of the fibre a polynomial formula. -/
noncomputable def Phi (b x u : V) : V × V × V × V × V :=
  (b, F x u, (1 - ‖u‖ ^ 2) • x, (1 - ‖u‖ ^ 2) • u, ((1 - ‖u‖ ^ 2) * (inner ℝ x u) ^ 2) • u)

def ESet : Set (V × V × V × V × V) :=
  {e | ∃ b x u : V, ‖b‖ = 1 ∧ ‖x‖ = 1 ∧ ‖u‖ ≤ 1 ∧ inner ℝ b x = (0 : ℝ) ∧ inner ℝ b u = (0 : ℝ) ∧
        e = Phi b x u}

abbrev E : Type := ESet
abbrev B : Type := Metric.sphere (0 : V) 1

lemma E_fst_norm (e : E) : ‖e.1.1‖ = 1 := by
  obtain ⟨b, x, u, hb, -, -, -, -, he⟩ := e.2
  rw [he]; exact hb

lemma Phi_mem {b x u : V} (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1)
    (hbx : inner ℝ b x = (0 : ℝ)) (hbu : inner ℝ b u = (0 : ℝ)) : Phi b x u ∈ ESet :=
  ⟨b, x, u, hb, hx, hu, hbx, hbu, rfl⟩

noncomputable def p : C(E, B) where
  toFun e := ⟨e.1.1, by simp [E_fst_norm e]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_fst.comp continuous_subtype_val

lemma p_val (e : E) : (p e).1 = e.1.1 := rfl

lemma F_map (Q : V ≃ₗᵢ[ℝ] V) (x u : V) : Q (F x u) = F (Q x) (Q u) := by
  simp [F, LinearIsometryEquiv.inner_map_map]

noncomputable def mapE (Q : V ≃ₗᵢ[ℝ] V) (e : V × V × V × V × V) : V × V × V × V × V :=
  (Q e.1, Q e.2.1, Q e.2.2.1, Q e.2.2.2.1, Q e.2.2.2.2)

lemma mapE_mem (Q : V ≃ₗᵢ[ℝ] V) {e : V × V × V × V × V} (he : e ∈ ESet) : mapE Q e ∈ ESet := by
  obtain ⟨b, x, u, hb, hx, hu, hbx, hbu, rfl⟩ := he
  refine ⟨Q b, Q x, Q u, by simpa using hb, by simpa using hx, by simpa using hu,
    by simpa [LinearIsometryEquiv.inner_map_map] using hbx,
    by simpa [LinearIsometryEquiv.inner_map_map] using hbu, ?_⟩
  simp [mapE, Phi, F_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.inner_map_map]

/-- Rotation taking the unit vector `a` to the unit vector `b` (when `a + b ≠ 0`). -/
noncomputable def rot (a b : V) : V ≃ₗᵢ[ℝ] V :=
  ((ℝ ∙ a).reflection).trans ((ℝ ∙ (a + b)).reflection)

lemma rot_apply (a b w : V) : rot a b w = (ℝ ∙ (a + b)).reflection ((ℝ ∙ a).reflection w) := rfl

lemma refl_congr {K K' : Submodule ℝ V} [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection]
    (h : K = K') (v : V) : K.reflection v = K'.reflection v := by
  subst h; rfl

lemma rot_self (a w : V) : rot a a w = w := by
  rw [rot_apply]
  have h : (ℝ ∙ (a + a)) = (ℝ ∙ a) := by
    rw [← two_smul ℝ a]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) two_ne_zero) a
  rw [refl_congr h, Submodule.reflection_reflection]

lemma rot_left (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) : rot a b a = b := by
  rw [rot_apply, Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a),
    Submodule.reflection_singleton_apply]
  have h1 : (inner ℝ (a + b) a : ℝ) = 1 + inner ℝ a b := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm]; ring
  have h2 : ‖a + b‖ ^ 2 = 2 * (1 + inner ℝ a b) := by
    rw [norm_add_sq_real, ha, hb]; ring
  have h3 : ‖a + b‖ ^ 2 ≠ 0 := by
    have : ‖a + b‖ ≠ 0 := norm_ne_zero_iff.mpr hab
    positivity
  have hc : (1 + inner ℝ a b : ℝ) ≠ 0 := by
    intro h; apply h3; rw [h2, h]; ring
  have h5 : (inner ℝ (a + b) a : ℝ) / ‖a + b‖ ^ 2 = 1 / 2 := by
    rw [h1, h2]; field_simp
  change 2 • ((inner ℝ (a + b) a / ‖a + b‖ ^ 2) • (a + b)) - a = b
  rw [h5, two_nsmul]
  module

lemma continuous_refl {X : Type*} [TopologicalSpace X] {u v : X → V} (hu : Continuous u)
    (hv : Continuous v) (h0 : ∀ x, u x ≠ 0) :
    Continuous fun x => (ℝ ∙ u x).reflection (v x) := by
  have h : (fun x => (ℝ ∙ u x).reflection (v x)) =
      fun x => (2 : ℕ) • ((inner ℝ (u x) (v x) / ‖u x‖ ^ 2) • u x) - v x := by
    funext x
    rw [Submodule.reflection_singleton_apply]
    rfl
  rw [h]
  have hdiv : Continuous fun x => (inner ℝ (u x) (v x) : ℝ) / ‖u x‖ ^ 2 :=
    Continuous.div (hu.inner hv) (hu.norm.pow 2) (fun x => by
      have : ‖u x‖ ≠ 0 := norm_ne_zero_iff.mpr (h0 x)
      positivity)
  exact ((hdiv.smul hu).const_smul (2 : ℕ)).sub hv

lemma continuous_rot {X : Type*} [TopologicalSpace X] {a b w : X → V} (ha : Continuous a)
    (hb : Continuous b) (hw : Continuous w) (ha0 : ∀ x, a x ≠ 0) (hab : ∀ x, a x + b x ≠ 0) :
    Continuous fun x => rot (a x) (b x) (w x) := by
  simp only [rot_apply]
  exact continuous_refl (ha.add hb) (continuous_refl ha hw ha0) hab

lemma lift_step {X : Type*} [TopologicalSpace X] (f : C(X, E)) (H : C(X × unitInterval, B))
    (c c' : unitInterval) (hcc : c ≤ c')
    (hsmall : ∀ x (s : unitInterval), c ≤ s → s ≤ c' → (H (x, c)).1 + (H (x, s)).1 ≠ 0)
    (G : C(X × unitInterval, E)) (hG0 : ∀ x, G (x, 0) = f x)
    (hG : ∀ x t, p (G (x, t)) = H (x, min t c)) :
    ∃ G' : C(X × unitInterval, E), (∀ x, G' (x, 0) = f x) ∧
      ∀ x t, p (G' (x, t)) = H (x, min t c') := by
  let a : X × unitInterval → V := fun z => (H (z.1, c)).1
  let b : X × unitInterval → V := fun z => (H (z.1, max c (min z.2 c'))).1
  have hab : ∀ z, a z + b z ≠ 0 := fun z =>
    hsmall z.1 _ (le_max_left _ _) (max_le hcc (min_le_right _ _))
  have hnorm : ∀ y : B, ‖y.1‖ = 1 := fun y => by simpa using y.2
  have ha0 : ∀ z, a z ≠ 0 := fun z => by
    intro h
    have := hnorm (H (z.1, c))
    simp only [a] at h
    rw [h] at this
    simp at this
  have hac : Continuous a :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_fst.prodMk continuous_const))
  have hbc : Continuous b :=
    continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (continuous_const.max (continuous_snd.min continuous_const))))
  let G' : X × unitInterval → E := fun z =>
    ⟨mapE (rot (a z) (b z)) (G z).1, mapE_mem _ (G z).2⟩
  have hGc : Continuous fun z => (G z).1 := continuous_subtype_val.comp G.continuous
  have hcont : Continuous G' := by
    refine Continuous.subtype_mk ?_ _
    simp only [mapE]
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_
      (Continuous.prodMk ?_ ?_)))
    · exact continuous_rot hac hbc (continuous_fst.comp hGc) ha0 hab
    · exact continuous_rot hac hbc (continuous_fst.comp (continuous_snd.comp hGc)) ha0 hab
    · exact continuous_rot hac hbc
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hGc))) ha0 hab
    · exact continuous_rot hac hbc
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp hGc)))) ha0 hab
    · exact continuous_rot hac hbc
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_snd.comp hGc)))) ha0 hab
  refine ⟨⟨G', hcont⟩, ?_, ?_⟩
  · intro x
    have hb0 : b (x, 0) = a (x, 0) := by
      simp only [a, b]
      have : max c (min (0 : unitInterval) c') = c := by
        rw [min_eq_left (unitInterval.nonneg' ), max_eq_left (unitInterval.nonneg')]
      rw [this]
    apply Subtype.ext
    show mapE (rot (a (x, 0)) (b (x, 0))) (G (x, 0)).1 = (f x).1
    rw [hb0, ← hG0 x]
    simp [mapE, rot_self]
  · intro x t
    apply Subtype.ext
    show rot (a (x, t)) (b (x, t)) (G (x, t)).1.1 = (H (x, min t c')).1
    have hp : (G (x, t)).1.1 = (H (x, min t c)).1 := by
      rw [← hG x t]; rfl
    rw [hp]
    by_cases h : t ≤ c
    · have h1 : b (x, t) = a (x, t) := by
        simp only [a, b]
        have : max c (min t c') = c := by
          rw [min_eq_left (h.trans hcc), max_eq_left h]
        rw [this]
      rw [h1, rot_self, min_eq_left h, min_eq_left (h.trans hcc)]
    · have h' : c ≤ t := le_of_not_ge h
      have h1 : (H (x, min t c)).1 = a (x, t) := by
        simp only [a]; rw [min_eq_right h']
      have h2 : b (x, t) = (H (x, min t c')).1 := by
        simp only [b]
        rw [max_eq_right (le_min h' hcc)]
      rw [h1, rot_left _ _ (hnorm _) (hnorm _) (hab (x, t))]
      exact h2

/-- Homotopy lifting for `p` over any compact metric space. -/
theorem lift_gen {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (f : C(X, E))
    (H : C(X × unitInterval, B)) (h0 : ∀ x, H (x, 0) = p (f x)) :
    ∃ L : C(X × unitInterval, E), (∀ x, L (x, 0) = f x) ∧ ∀ xt, p (L xt) = H xt := by
  have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨δ, hδ, hH⟩ := Metric.uniformContinuous_iff.mp huc 2 (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsm : ∀ x (c s : unitInterval), |(s : ℝ) - c| ≤ 1 / ((N : ℝ) + 1) →
      (H (x, c)).1 + (H (x, s)).1 ≠ 0 := by
    intro x c s hcs hsum
    have hd : dist ((x, c) : X × unitInterval) (x, s) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq,
        abs_sub_comm]
      exact lt_of_le_of_lt hcs hN
    have h2 := hH hd
    rw [Subtype.dist_eq, dist_eq_norm] at h2
    have hn : ‖(H (x, c)).1‖ = 1 := by simpa using (H (x, c)).2
    have : (H (x, s)).1 = -(H (x, c)).1 := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum
    rw [this, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hn] at h2
    norm_num at h2
  have key : ∀ k : ℕ, ∀ c : unitInterval, (c : ℝ) ≤ k / ((N : ℝ) + 1) →
      ∃ G : C(X × unitInterval, E), (∀ x, G (x, 0) = f x) ∧
        ∀ x t, p (G (x, t)) = H (x, min t c) := by
    intro k
    induction k with
    | zero =>
      intro c hc
      have hc0 : c = 0 := by
        apply le_antisymm _ unitInterval.nonneg'
        apply Subtype.coe_le_coe.mp
        simpa using hc
      refine ⟨⟨fun z => f z.1, f.continuous.comp continuous_fst⟩, fun x => rfl, fun x t => ?_⟩
      rw [hc0, min_eq_right unitInterval.nonneg']
      exact (h0 x).symm
    | succ k ih =>
      intro c hc
      have hc1 : (c : ℝ) ≤ 1 := c.2.2
      have hc0' : (0 : ℝ) ≤ c := c.2.1
      let c0 : unitInterval := ⟨max 0 ((c : ℝ) - 1 / ((N : ℝ) + 1)),
        ⟨le_max_left _ _, max_le zero_le_one (by
          have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
          linarith)⟩⟩
      have hc0k : (c0 : ℝ) ≤ k / ((N : ℝ) + 1) := by
        show max 0 ((c : ℝ) - 1 / ((N : ℝ) + 1)) ≤ k / ((N : ℝ) + 1)
        apply max_le (by positivity)
        have : ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = k / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
          push_cast; ring
        linarith
      have hc0c : c0 ≤ c := by
        apply Subtype.coe_le_coe.mp
        show max 0 ((c : ℝ) - 1 / ((N : ℝ) + 1)) ≤ c
        apply max_le hc0'
        have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith
      obtain ⟨G, hG0, hG⟩ := ih c0 hc0k
      refine lift_step f H c0 c hc0c (fun x s hs1 hs2 => hsm x c0 s ?_) G hG0 hG
      have hs1' : (c0 : ℝ) ≤ s := Subtype.coe_le_coe.mpr hs1
      have hs2' : (s : ℝ) ≤ c := Subtype.coe_le_coe.mpr hs2
      have hc0ge : (c : ℝ) - 1 / ((N : ℝ) + 1) ≤ c0 := le_max_right _ _
      rw [abs_of_nonneg (by linarith)]
      linarith
  obtain ⟨G, hG0, hG⟩ := key (N + 1) 1 (by
    have : ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 := by
      push_cast; field_simp
    rw [this]; rfl)
  refine ⟨G, hG0, fun xt => ?_⟩
  obtain ⟨x, t⟩ := xt
  rw [hG x t, min_eq_left unitInterval.le_one']

theorem serre : SerreFibration p := by
  intro n f H h0
  haveI : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact lift_gen f H h0

/-- The height `1 - |u|^2` of a point: `0` on the bottom sphere, `1` on the core. -/
noncomputable def hgt (e : V × V × V × V × V) : ℝ := ‖e.2.2.1‖

lemma hgt_Phi {b x u : V} (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1) : hgt (Phi b x u) = 1 - ‖u‖ ^ 2 := by
  have h : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  show ‖(1 - ‖u‖ ^ 2) • x‖ = 1 - ‖u‖ ^ 2
  rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_nonneg h]

noncomputable def mu (σ s : ℝ) : ℝ := Real.sqrt ((1 - σ * s) / (1 - s))

/-- Radial deformation: multiplies the disk coordinate `u` by `mu`, so that the height `s`
becomes `σ s`. Defined where the height is less than `1`. -/
noncomputable def Rad (σ : ℝ) (e : V × V × V × V × V) : V × V × V × V × V :=
  (e.1, mu σ (hgt e) • (e.2.1 + (4 * (1 - σ) / (1 - hgt e)) • e.2.2.2.2), σ • e.2.2.1,
    (σ * mu σ (hgt e)) • e.2.2.2.1, (σ * mu σ (hgt e) ^ 3) • e.2.2.2.2)

lemma Rad_Phi {b x u : V} (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1) (hu0 : u ≠ 0) {σ : ℝ} (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) :
    Rad σ (Phi b x u) = Phi b x (mu σ (1 - ‖u‖ ^ 2) • u) ∧ ‖mu σ (1 - ‖u‖ ^ 2) • u‖ ≤ 1 := by
  have hh : hgt (Phi b x u) = 1 - ‖u‖ ^ 2 := hgt_Phi hx hu
  have hq : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu0) 2
  have hq1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  generalize hqdef : ‖u‖ ^ 2 = q at hh hq hq1 ⊢
  generalize hm : mu σ (1 - q) = m
  have hm2 : m ^ 2 * q = 1 - σ * (1 - q) := by
    rw [← hm, mu, Real.sq_sqrt, sub_sub_cancel, div_mul_cancel₀ _ hq.ne']
    rw [sub_sub_cancel]
    apply div_nonneg _ hq.le
    nlinarith
  have hm2' : m ^ 2 = (1 - σ * (1 - q)) / q := (eq_div_iff hq.ne').mpr hm2
  have hnorm : ‖m • u‖ ^ 2 = 1 - σ * (1 - q) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hqdef, hm2]
  have hle : ‖m • u‖ ≤ 1 := by
    have h2 : ‖m • u‖ ^ 2 ≤ 1 := by
      rw [hnorm]
      nlinarith
    nlinarith [norm_nonneg (m • u)]
  refine ⟨?_, hle⟩
  have hA : 4 * (1 - σ) / q * ((1 - q) * (inner ℝ x u) ^ 2) =
      4 * (inner ℝ x u) ^ 2 * (m ^ 2 - 1) := by
    rw [hm2']
    field_simp
    ring
  unfold Rad
  rw [hh, hm]
  unfold Phi
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · show m • (F x u + (4 * (1 - σ) / (1 - (1 - q))) • ((1 - ‖u‖ ^ 2) * (inner ℝ x u) ^ 2) • u) =
      F x (m • u)
    rw [hqdef, sub_sub_cancel, smul_smul, hA]
    unfold F
    rw [inner_smul_right]
    module
  · show σ • (1 - ‖u‖ ^ 2) • x = (1 - ‖m • u‖ ^ 2) • x
    rw [hnorm, hqdef]
    module
  · show (σ * m) • (1 - ‖u‖ ^ 2) • u = (1 - ‖m • u‖ ^ 2) • m • u
    rw [hnorm, hqdef]
    module
  · show (σ * m ^ 3) • ((1 - ‖u‖ ^ 2) * (inner ℝ x u) ^ 2) • u =
      ((1 - ‖m • u‖ ^ 2) * (inner ℝ x (m • u)) ^ 2) • m • u
    rw [hnorm, hqdef, inner_smul_right]
    module

lemma Rad_one (e : V × V × V × V × V) (h : hgt e < 1) : Rad 1 e = e := by
  have hm : mu 1 (hgt e) = 1 := by
    unfold mu
    rw [one_mul, div_self (by linarith : (1 - hgt e) ≠ 0)]
    exact Real.sqrt_one
  simp [Rad, hm]

lemma continuous_Rad {Z : Type*} [TopologicalSpace Z] {σ : Z → ℝ} {w : Z → V × V × V × V × V}
    (hσ : Continuous σ) (hw : Continuous w) (h : ∀ z, hgt (w z) < 1) :
    Continuous fun z => Rad (σ z) (w z) := by
  have w1 : Continuous fun z => (w z).1 := continuous_fst.comp hw
  have w2 : Continuous fun z => (w z).2.1 := continuous_fst.comp (continuous_snd.comp hw)
  have w3 : Continuous fun z => (w z).2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hw))
  have w4 : Continuous fun z => (w z).2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hw)))
  have w5 : Continuous fun z => (w z).2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hw)))
  have hh : Continuous fun z => hgt (w z) := w3.norm
  have hden : ∀ z, 1 - hgt (w z) ≠ 0 := fun z => by linarith [h z]
  have hmu : Continuous fun z => mu (σ z) (hgt (w z)) :=
    Real.continuous_sqrt.comp
      ((continuous_const.sub (hσ.mul hh)).div (continuous_const.sub hh) hden)
  have hsc : Continuous fun z => 4 * (1 - σ z) / (1 - hgt (w z)) :=
    (continuous_const.mul (continuous_const.sub hσ)).div (continuous_const.sub hh) hden
  unfold Rad
  exact w1.prodMk ((hmu.smul (w2.add (hsc.smul w5))).prodMk ((hσ.smul w3).prodMk
    (((hσ.mul hmu).smul w4).prodMk ((hσ.mul (hmu.pow 3)).smul w5))))

/-- Brick 3, second half: a map into the total space that misses the core is homotopic, over the
base, to a map into the bottom spheres. -/
lemma radial {K : Type*} [TopologicalSpace K] (φ : C(K, E)) (hφ : ∀ k, hgt (φ k).1 < 1) :
    ∃ H : C(K × unitInterval, E), (∀ k, H (k, 0) = φ k) ∧
      (∀ k t, (H (k, t)).1.1 = (φ k).1.1) ∧ ∀ k, hgt (H (k, 1)).1 = 0 := by
  have hmem : ∀ z : K × unitInterval, Rad (1 - (z.2 : ℝ)) (φ z.1).1 ∈ ESet := by
    intro z
    obtain ⟨b, x, u, hb, hx, hu, hbx, hbu, he⟩ := (φ z.1).2
    have hlt := hφ z.1
    rw [he, hgt_Phi hx hu] at hlt
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hlt
    obtain ⟨h1, h2⟩ := Rad_Phi (b := b) (x := x) hx hu hu0 (σ := 1 - (z.2 : ℝ))
      (by linarith [z.2.2.2]) (by linarith [z.2.2.1])
    rw [he, h1]
    exact Phi_mem hb hx h2 hbx (by rw [inner_smul_right, hbu, mul_zero])
  refine ⟨⟨fun z => ⟨Rad (1 - (z.2 : ℝ)) (φ z.1).1, hmem z⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact continuous_Rad (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
      (continuous_subtype_val.comp (φ.continuous.comp continuous_fst)) (fun z => hφ z.1)
  · intro k
    apply Subtype.ext
    show Rad (1 - ((0 : unitInterval) : ℝ)) (φ k).1 = (φ k).1
    rw [Set.Icc.coe_zero, sub_zero]
    exact Rad_one _ (hφ k)
  · intro k t
    rfl
  · intro k
    show hgt (Rad (1 - ((1 : unitInterval) : ℝ)) (φ k).1) = 0
    simp [hgt, Rad]

/-- The base point: the last coordinate vector. -/
noncomputable def b0 : B := ⟨EuclideanSpace.single 6 1, by simp⟩

abbrev Fib : Type := {x : E // p x = b0}

lemma b0_inner (v : V) : inner ℝ b0.1 v = v 6 := by
  show inner ℝ (EuclideanSpace.single (6 : Fin 7) (1 : ℝ)) v = v 6
  rw [EuclideanSpace.inner_single_left]
  simp

lemma b0_norm : ‖b0.1‖ = 1 := mem_sphere_zero_iff_norm.mp b0.2

lemma E_decomp (e : E) (he : e.1.1 = b0.1) :
    ∃ x u : V, ‖x‖ = 1 ∧ ‖u‖ ≤ 1 ∧ x 6 = 0 ∧ u 6 = 0 ∧ e.1 = Phi b0.1 x u := by
  obtain ⟨b, x, u, hb, hx, hu, hbx, hbu, he'⟩ := e.2
  have hbb : b = b0.1 := by
    have h1 : e.1.1 = b := by rw [he']; rfl
    rw [← h1, he]
  rw [hbb] at hbx hbu he'
  exact ⟨x, u, hx, hu, by rw [← b0_inner]; exact hbx, by rw [← b0_inner]; exact hbu, he'⟩

lemma continuous_Phi {Z : Type*} [TopologicalSpace Z] {b x u : Z → V} (hb : Continuous b)
    (hx : Continuous x) (hu : Continuous u) : Continuous fun z => Phi (b z) (x z) (u z) := by
  have hin : Continuous fun z => (inner ℝ (x z) (u z) : ℝ) := hx.inner hu
  have hF : Continuous fun z => F (x z) (u z) := by
    unfold F
    exact (((continuous_const.mul (hin.pow 2)).sub continuous_const).smul hu).sub
      ((continuous_const.mul hin).smul hx)
  have hs : Continuous fun z => 1 - ‖u z‖ ^ 2 := continuous_const.sub (hu.norm.pow 2)
  unfold Phi
  exact hb.prodMk (hF.prodMk ((hs.smul hx).prodMk ((hs.smul hu).prodMk
    ((hs.mul (hin.pow 2)).smul hu))))

/-- Brick 3, first half: a map of a sphere of dimension at most `5` into the fibre is homotopic
in the fibre to a map that misses the core. -/
lemma perturb {d : ℕ} (hd : d + 1 ≤ 6) (φ : C(Sphere (d + 1), E)) (hφ : ∀ k, (φ k).1.1 = b0.1) :
    ∃ H : C(Sphere (d + 1) × unitInterval, E), (∀ k, H (k, 0) = φ k) ∧
      (∀ z, (H z).1.1 = b0.1) ∧ ∀ k, hgt (H (k, 1)).1 < 1 := by
  have hec : Continuous fun k : Sphere (d + 1) => (φ k).1 :=
    continuous_subtype_val.comp φ.continuous
  have e3c : Continuous fun k : Sphere (d + 1) => (φ k).1.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hec))
  have e4c : Continuous fun k : Sphere (d + 1) => (φ k).1.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hec)))
  let s : Sphere (d + 1) → ℝ := fun k => hgt (φ k).1
  have hsc : Continuous s := e3c.norm
  let m : Sphere (d + 1) → ℝ := fun k => max (s k) (1 / 2)
  have hmpos : ∀ k, 0 < m k := fun k => lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hmc : Continuous m := hsc.max continuous_const
  let X : Sphere (d + 1) → V := fun k => (m k)⁻¹ • (φ k).1.2.2.1
  let U : Sphere (d + 1) → V := fun k => (m k)⁻¹ • (φ k).1.2.2.2.1
  have hXc : Continuous X := (hmc.inv₀ fun k => (hmpos k).ne').smul e3c
  have hUc : Continuous U := (hmc.inv₀ fun k => (hmpos k).ne').smul e4c
  have hst : ∀ k, ∃ x u : V, ‖x‖ = 1 ∧ ‖u‖ ≤ 1 ∧ x 6 = 0 ∧ u 6 = 0 ∧ (φ k).1 = Phi b0.1 x u ∧
      s k = 1 - ‖u‖ ^ 2 ∧ U k 6 = 0 ∧ (1 / 2 ≤ s k → X k = x ∧ U k = u) := by
    intro k
    obtain ⟨x, u, hx, hu, hx6, hu6, he⟩ := E_decomp (φ k) (hφ k)
    have hs : s k = 1 - ‖u‖ ^ 2 := by
      show hgt (φ k).1 = _
      rw [he, hgt_Phi hx hu]
    have h3 : (φ k).1.2.2.1 = (1 - ‖u‖ ^ 2) • x := by rw [he]; rfl
    have h4 : (φ k).1.2.2.2.1 = (1 - ‖u‖ ^ 2) • u := by rw [he]; rfl
    refine ⟨x, u, hx, hu, hx6, hu6, he, hs, ?_, ?_⟩
    · show ((m k)⁻¹ • (φ k).1.2.2.2.1) 6 = 0
      rw [h4, PiLp.smul_apply, PiLp.smul_apply, hu6, smul_zero, smul_zero]
    · intro hk
      have hmk : m k = 1 - ‖u‖ ^ 2 := by
        show max (s k) (1 / 2) = _
        rw [max_eq_left hk, hs]
      have hne : (1 - ‖u‖ ^ 2) ≠ 0 := by
        rw [← hs]
        linarith
      constructor
      · show (m k)⁻¹ • (φ k).1.2.2.1 = x
        rw [h3, hmk, smul_smul, inv_mul_cancel₀ hne, one_smul]
      · show (m k)⁻¹ • (φ k).1.2.2.2.1 = u
        rw [h4, hmk, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hUcoord : ∀ i : Fin 7, Continuous fun k : Sphere (d + 1) => U k i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hUc
  let f : C(Sphere (d + 1), Fin 6 → ℝ) :=
    ⟨fun k j => U k ⟨j.val, lt_trans j.2 (by norm_num)⟩, continuous_pi fun j => hUcoord _⟩
  obtain ⟨g, hgf, hg0⟩ := push_off (padIncl 6 d) (padIncl_inj 6 d hd) (padIncl_null 6 d hd) f
    (by norm_num : (0 : ℝ) < 1 / 20)
  let gh : Sphere (d + 1) → V := fun k =>
    WithLp.toLp 2 (fun i : Fin 7 => if h : i.val < 6 then g k ⟨i.val, h⟩ else 0)
  have hghi : ∀ k (i : Fin 7), gh k i = if h : i.val < 6 then g k ⟨i.val, h⟩ else 0 :=
    fun k i => rfl
  have hghc : Continuous gh := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases h : i.val < 6
    · simp only [h, dite_true]
      exact (continuous_apply _).comp g.continuous
    · simp only [h, dite_false]
      exact continuous_const
  let D : Sphere (d + 1) → V := fun k => gh k - U k
  have hDc : Continuous D := hghc.sub hUc
  have hD6 : ∀ k, D k 6 = 0 := by
    intro k
    obtain ⟨x, u, -, -, -, -, -, -, hU6, -⟩ := hst k
    show (gh k - U k) 6 = 0
    rw [PiLp.sub_apply, hU6, sub_zero, hghi, dif_neg (by decide)]
  have hDn : ∀ k, ‖D k‖ ≤ 1 / 4 := by
    intro k
    have hcoord : ∀ i : Fin 7, (D k i) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      intro i
      by_cases h : i.val < 6
      · have h1 := norm_le_pi_norm (g k - f k) ⟨i.val, h⟩
        rw [Real.norm_eq_abs] at h1
        have h2 : D k i = g k ⟨i.val, h⟩ - U k i := by
          show (gh k - U k) i = _
          rw [PiLp.sub_apply, hghi, dif_pos h]
        have h3 : |D k i| ≤ 1 / 20 := by
          rw [h2]
          exact (lt_of_le_of_lt h1 (hgf k)).le
        calc (D k i) ^ 2 = |D k i| ^ 2 := (sq_abs _).symm
          _ ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      · have hi : i = 6 := by
          apply Fin.ext
          show i.val = 6
          have := i.2
          omega
        rw [hi, hD6 k]
        norm_num
    have hsum : ‖D k‖ ^ 2 ≤ 7 * (1 / 20 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i : Fin 7, (D k i) ^ 2 ≤ ∑ i : Fin 7, (1 / 20 : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = 7 * (1 / 20 : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num
    nlinarith [norm_nonneg (D k)]
  let θ : Sphere (d + 1) → ℝ := fun k => max 0 (min 1 (4 * s k - 2))
  have hθc : Continuous θ :=
    continuous_const.max (continuous_const.min ((continuous_const.mul hsc).sub continuous_const))
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => le_max_left _ _
  have hθ1 : ∀ k, θ k ≤ 1 := fun k => max_le zero_le_one (min_le_left _ _)
  let u' : Sphere (d + 1) × unitInterval → V := fun z => U z.1 + ((z.2 : ℝ) * θ z.1) • D z.1
  have hu'c : Continuous u' := (hUc.comp continuous_fst).add
    ((((continuous_subtype_val.comp continuous_snd).mul (hθc.comp continuous_fst))).smul
      (hDc.comp continuous_fst))
  let Hraw : Sphere (d + 1) × unitInterval → V × V × V × V × V := fun z =>
    if s z.1 ≤ 1 / 2 then (φ z.1).1 else Phi b0.1 (X z.1) (u' z)
  have hu'n : ∀ z : Sphere (d + 1) × unitInterval, 1 / 2 ≤ s z.1 → ‖u' z‖ ≤ 1 ∧ u' z 6 = 0 := by
    intro z hz
    obtain ⟨x, u, hx, hu, hx6, hu6, he, hs, hU6, hXU⟩ := hst z.1
    obtain ⟨hXx, hUu⟩ := hXU hz
    constructor
    · have hun : ‖u‖ ≤ 3 / 4 := by
        have h2 : ‖u‖ ^ 2 ≤ 1 / 2 := by linarith
        nlinarith [norm_nonneg u]
      have hc0 : 0 ≤ (z.2 : ℝ) * θ z.1 := mul_nonneg z.2.2.1 (hθ0 _)
      have hc1 : (z.2 : ℝ) * θ z.1 ≤ 1 := mul_le_one₀ z.2.2.2 (hθ0 _) (hθ1 _)
      calc ‖u' z‖ ≤ ‖U z.1‖ + ‖((z.2 : ℝ) * θ z.1) • D z.1‖ := norm_add_le _ _
        _ = ‖u‖ + ((z.2 : ℝ) * θ z.1) * ‖D z.1‖ := by
            rw [hUu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
        _ ≤ 3 / 4 + 1 * (1 / 4) :=
            add_le_add hun (mul_le_mul hc1 (hDn _) (norm_nonneg _) zero_le_one)
        _ = 1 := by norm_num
    · show (U z.1 + ((z.2 : ℝ) * θ z.1) • D z.1) 6 = 0
      rw [PiLp.add_apply, hU6, PiLp.smul_apply, hD6, smul_zero, add_zero]
  have hmem : ∀ z, Hraw z ∈ ESet := by
    intro z
    show (if s z.1 ≤ 1 / 2 then (φ z.1).1 else Phi b0.1 (X z.1) (u' z)) ∈ ESet
    split_ifs with h
    · exact (φ z.1).2
    · have hz : 1 / 2 ≤ s z.1 := (not_le.mp h).le
      obtain ⟨x, u, hx, hu, hx6, hu6, he, hs, hU6, hXU⟩ := hst z.1
      obtain ⟨hXx, hUu⟩ := hXU hz
      obtain ⟨h1, h2⟩ := hu'n z hz
      rw [hXx]
      exact Phi_mem b0_norm hx h1 (by rw [b0_inner]; exact hx6) (by rw [b0_inner]; exact h2)
  have hcont : Continuous Hraw := by
    refine Continuous.if_le (hec.comp continuous_fst)
      (continuous_Phi continuous_const (hXc.comp continuous_fst) hu'c)
      (hsc.comp continuous_fst) continuous_const ?_
    intro z hz
    have hz' : s z.1 = 1 / 2 := hz
    show (φ z.1).1 = Phi b0.1 (X z.1) (u' z)
    obtain ⟨x, u, hx, hu, hx6, hu6, he, hs, hU6, hXU⟩ := hst z.1
    obtain ⟨hXx, hUu⟩ := hXU hz'.ge
    have hθ : θ z.1 = 0 := by
      show max 0 (min 1 (4 * s z.1 - 2)) = 0
      rw [hz']
      norm_num
    have hu' : u' z = u := by
      show U z.1 + ((z.2 : ℝ) * θ z.1) • D z.1 = u
      rw [hθ, mul_zero, zero_smul, add_zero, hUu]
    rw [he, hXx, hu']
  refine ⟨⟨fun z => ⟨Hraw z, hmem z⟩, hcont.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro k
    apply Subtype.ext
    show (if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (X k) (u' (k, 0))) = (φ k).1
    split_ifs with h
    · rfl
    · have hz : 1 / 2 ≤ s k := (not_le.mp h).le
      obtain ⟨x, u, hx, hu, hx6, hu6, he, hs, hU6, hXU⟩ := hst k
      obtain ⟨hXx, hUu⟩ := hXU hz
      have hu' : u' (k, 0) = u := by
        show U k + (((0 : unitInterval) : ℝ) * θ k) • D k = u
        rw [Set.Icc.coe_zero, zero_mul, zero_smul, add_zero, hUu]
      rw [hXx, hu', he]
  · intro z
    show (if s z.1 ≤ 1 / 2 then (φ z.1).1 else Phi b0.1 (X z.1) (u' z)).1 = b0.1
    split_ifs with h
    · exact hφ z.1
    · rfl
  · intro k
    show hgt (if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (X k) (u' (k, 1))) < 1
    split_ifs with h
    · show s k < 1
      linarith
    · have hz : 1 / 2 ≤ s k := (not_le.mp h).le
      obtain ⟨x, u, hx, hu, hx6, hu6, he, hs, hU6, hXU⟩ := hst k
      obtain ⟨hXx, hUu⟩ := hXU hz
      obtain ⟨h1, h2⟩ := hu'n (k, 1) hz
      rw [hXx, hgt_Phi hx h1]
      have hne : u' (k, 1) ≠ 0 := by
        intro h0
        have hu'eq : u' (k, 1) = u + θ k • D k := by
          show U k + (((1 : unitInterval) : ℝ) * θ k) • D k = _
          rw [Set.Icc.coe_one, one_mul, hUu]
        rw [hu'eq] at h0
        by_cases h34 : 3 / 4 ≤ s k
        · have hθ : θ k = 1 := by
            show max 0 (min 1 (4 * s k - 2)) = 1
            rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [hθ, one_smul] at h0
          have hgh : gh k = 0 := by
            have h5 : gh k = u + D k := by
              show gh k = u + (gh k - U k)
              rw [hUu]
              abel
            rw [h5, h0]
          apply hg0 k
          funext j
          have h6 := hghi k ⟨j.val, lt_trans j.2 (by norm_num)⟩
          rw [dif_pos j.2, hgh] at h6
          exact h6.symm
        · have hun : 1 / 2 < ‖u‖ := by
            have h2 : 1 / 4 < ‖u‖ ^ 2 := by linarith
            nlinarith [norm_nonneg u]
          have hu_eq : u = -(θ k • D k) := eq_neg_of_add_eq_zero_left h0
          have h7 : ‖u‖ ≤ 1 / 4 := by
            rw [hu_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 k)]
            calc θ k * ‖D k‖ ≤ 1 * (1 / 4) :=
                  mul_le_mul (hθ1 k) (hDn k) (norm_nonneg _) zero_le_one
              _ = 1 / 4 := one_mul _
          linarith
      have hpos : 0 < ‖u' (k, 1)‖ := norm_pos_iff.mpr hne
      nlinarith

lemma F_norm {x u : V} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) : ‖F x u‖ = 1 := by
  have hxu : inner ℝ u x = inner ℝ x u := real_inner_comm _ _
  have h : ‖F x u‖ ^ 2 = 1 := by
    unfold F
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hxu,
      hx, hu, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

lemma bot_mem {w : V} (hw : ‖w‖ = 1) (hw6 : w 6 = 0) :
    (b0.1, w, (0 : V), (0 : V), (0 : V)) ∈ ESet := by
  refine ⟨b0.1, w, w, b0_norm, hw, hw.le, by rw [b0_inner]; exact hw6,
    by rw [b0_inner]; exact hw6, ?_⟩
  have hF : F w w = w := by
    unfold F
    rw [real_inner_self_eq_norm_sq, hw]
    module
  unfold Phi
  rw [hF, hw]
  simp

lemma bot_form (e : E) (he : e.1.1 = b0.1) (h0 : hgt e.1 = 0) :
    ‖e.1.2.1‖ = 1 ∧ e.1.2.1 6 = 0 ∧ e.1 = (b0.1, e.1.2.1, 0, 0, 0) := by
  obtain ⟨x, u, hx, hu, hx6, hu6, hePhi⟩ := E_decomp e he
  rw [hePhi, hgt_Phi hx hu] at h0
  have hu1 : ‖u‖ ^ 2 = 1 := by linarith
  have hun : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hu1
  have h2 : e.1.2.1 = F x u := by rw [hePhi]; rfl
  have hF6 : F x u 6 = 0 := by
    unfold F
    rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, hx6, hu6, smul_zero, smul_zero,
      sub_zero]
  refine ⟨by rw [h2]; exact F_norm hx hun, by rw [h2]; exact hF6, ?_⟩
  rw [hePhi]
  unfold Phi
  rw [hu1]
  simp

/-- The base point of the fibre, on the bottom sphere. -/
noncomputable def e0 : Fib :=
  ⟨⟨(b0.1, EuclideanSpace.single ⟨5, by norm_num⟩ (1 : ℝ), 0, 0, 0),
    bot_mem (by simp) (by simp [Fin.ext_iff])⟩, Subtype.ext rfl⟩

/-- Maps into the total space that lie over the base point are maps into the fibre. -/
noncomputable def toFib {Z : Type*} [TopologicalSpace Z] (G : C(Z, E))
    (h : ∀ z, (G z).1.1 = b0.1) : C(Z, Fib) where
  toFun z := ⟨G z, Subtype.ext (h z)⟩
  continuous_toFun := Continuous.subtype_mk G.continuous _

lemma homotopic_of {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f0 f1 : C(X, Y)}
    (H : C(X × unitInterval, Y)) (h0 : ∀ x, H (x, 0) = f0 x) (h1 : ∀ x, H (x, 1) = f1 x) :
    f0.Homotopic f1 :=
  ⟨{ toContinuousMap := H.comp ⟨Prod.swap, continuous_swap⟩
     map_zero_left := fun x => h0 x
     map_one_left := fun x => h1 x }⟩

/-- Brick 3 assembled: every map of a sphere of dimension at most `4` into the fibre is
homotopic to the constant map at `e0`. -/
lemma fib_null {d : ℕ} (hd : d + 1 ≤ 5) (f : C(Sphere (d + 1), Fib)) :
    f.Homotopic (ContinuousMap.const _ e0) := by
  let φ : C(Sphere (d + 1), E) := ⟨fun k => (f k).1, continuous_subtype_val.comp f.continuous⟩
  have hφ : ∀ k, (φ k).1.1 = b0.1 := fun k => congrArg Subtype.val (f k).2
  obtain ⟨H1, h10, h1b, h1h⟩ := perturb (le_trans hd (by norm_num)) φ hφ
  let φ1 : C(Sphere (d + 1), E) :=
    ⟨fun k => H1 (k, 1), H1.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨H2, h20, h2b, h2h⟩ := radial φ1 h1h
  have h2b' : ∀ z, (H2 z).1.1 = b0.1 := fun z => (h2b z.1 z.2).trans (h1b (z.1, 1))
  let φ2 : C(Sphere (d + 1), E) :=
    ⟨fun k => H2 (k, 1), H2.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hbot : ∀ k, ‖(φ2 k).1.2.1‖ = 1 ∧ (φ2 k).1.2.1 6 = 0 ∧
      (φ2 k).1 = (b0.1, (φ2 k).1.2.1, 0, 0, 0) :=
    fun k => bot_form (φ2 k) (h2b' (k, 1)) (h2h k)
  let y : C(Sphere (d + 1), W 7) := ⟨fun k => (φ2 k).1.2.1,
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp φ2.continuous))⟩
  obtain ⟨H3, h3n, h3z, h30, h31⟩ := lowdim_null (N := 7) (c := 5) (by norm_num) hd y
    (fun k => (hbot k).1)
    (fun k i hi => by
      have hi6 : i = 6 := by
        apply Fin.ext
        show i.val = 6
        have := i.2
        omega
      rw [hi6]
      exact (hbot k).2.1)
  have h3z6 : ∀ z, H3 z 6 = 0 := fun z => h3z z 6 (by decide)
  let H3E : C(Sphere (d + 1) × unitInterval, E) :=
    ⟨fun z => ⟨(b0.1, H3 z, 0, 0, 0), bot_mem (h3n z) (h3z6 z)⟩,
      Continuous.subtype_mk (continuous_const.prodMk (H3.continuous.prodMk
        (continuous_const.prodMk (continuous_const.prodMk continuous_const)))) _⟩
  have hA : f.Homotopic (toFib φ1 (fun k => h1b (k, 1))) :=
    homotopic_of (toFib H1 h1b) (fun k => Subtype.ext (h10 k)) (fun k => rfl)
  have hB : (toFib φ1 (fun k => h1b (k, 1))).Homotopic (toFib φ2 (fun k => h2b' (k, 1))) :=
    homotopic_of (toFib H2 h2b') (fun k => Subtype.ext (h20 k)) (fun k => rfl)
  have hC : (toFib φ2 (fun k => h2b' (k, 1))).Homotopic (ContinuousMap.const _ e0) := by
    refine homotopic_of (toFib H3E (fun z => rfl)) (fun k => Subtype.ext (Subtype.ext ?_))
      (fun k => Subtype.ext (Subtype.ext ?_))
    · show (b0.1, H3 (k, 0), (0 : V), (0 : V), (0 : V)) = (φ2 k).1
      rw [h30]
      exact (hbot k).2.2.symm
    · show (b0.1, H3 (k, 1), (0 : V), (0 : V), (0 : V)) =
        (b0.1, EuclideanSpace.single ⟨5, by norm_num⟩ (1 : ℝ), 0, 0, 0)
      rw [h31]
  exact (hA.trans hB).trans hC

/-- L2: the fibre is 4-connected. -/
theorem fib_conn4 : ConnectedThrough 4 Fib := by
  have hj : ∀ e : Fib, Joined e e0 := by
    intro e
    obtain ⟨h⟩ := fib_null (d := 0) (by norm_num) (ContinuousMap.const _ e)
    exact ⟨h.evalAt ⟨fun _ => 1, by simp⟩⟩
  have hpc : PathConnectedSpace Fib := ⟨⟨e0⟩, fun x y => (hj x).trans (hj y).symm⟩
  refine connectedThrough_of_homotopies hpc 4 fun d hd1 hd4 f => ?_
  obtain ⟨h⟩ := fib_null (d := d) (by omega) f
  exact ⟨h.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩, e0, fun x => h.apply_zero x,
    fun x => h.apply_one x⟩

/-- The reference pole on the bottom sphere. -/
noncomputable def x0 : V := EuclideanSpace.single ⟨5, by norm_num⟩ (1 : ℝ)

lemma x0_norm : ‖x0‖ = 1 := by simp [x0]

lemma x0_six : x0 6 = 0 := by simp [x0, Fin.ext_iff]

lemma Phi_unit (b x : V) {u : V} (hu : ‖u‖ = 1) : Phi b x u = (b, F x u, 0, 0, 0) := by
  unfold Phi
  rw [hu]
  simp

lemma F_self {w : V} (hw : ‖w‖ = 1) : F w w = w := by
  unfold F
  rw [real_inner_self_eq_norm_sq, hw]
  module

lemma tan_mem {b x : V} (hb : ‖b‖ = 1) (hx : ‖x‖ = 1) (hbx : inner ℝ b x = (0 : ℝ)) :
    (b, x, (0 : V), (0 : V), (0 : V)) ∈ ESet := by
  have h := Phi_mem hb hx hx.le hbx hbx
  rw [Phi_unit b x hx, F_self hx] at h
  exact h

/-- In the fibre, the bottom sphere `w ↦ (b0, w, 0, 0, 0)` is homotopic to its composite with
the degree `-2` map `w ↦ F w x0`: slide the disk coordinate from `w` to `x0`. -/
lemma bottom_shift {K : Type*} [TopologicalSpace K] (w : C(K, V)) (hw : ∀ k, ‖w k‖ = 1)
    (hw6 : ∀ k, w k 6 = 0) :
    ∃ H : C(K × unitInterval, E), (∀ k, (H (k, 0)).1 = (b0.1, w k, 0, 0, 0)) ∧
      ∀ k, (H (k, 1)).1 = (b0.1, F (w k) x0, 0, 0, 0) := by
  let u : K × unitInterval → V := fun z => (1 - (z.2 : ℝ)) • w z.1 + (z.2 : ℝ) • x0
  have hun : ∀ z, ‖u z‖ ≤ 1 := by
    intro z
    calc ‖u z‖ ≤ ‖(1 - (z.2 : ℝ)) • w z.1‖ + ‖(z.2 : ℝ) • x0‖ := norm_add_le _ _
      _ = 1 := by
        rw [norm_smul, norm_smul, hw, x0_norm, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [z.2.2.2]), abs_of_nonneg z.2.2.1]
        ring
  have hu6 : ∀ z, u z 6 = 0 := by
    intro z
    show ((1 - (z.2 : ℝ)) • w z.1 + (z.2 : ℝ) • x0) 6 = 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hw6, x0_six, smul_zero, smul_zero,
      add_zero]
  have huc : Continuous u :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (w.continuous.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
  refine ⟨⟨fun z => ⟨Phi b0.1 (w z.1) (u z), Phi_mem b0_norm (hw _) (hun z)
      (by rw [b0_inner]; exact hw6 _) (by rw [b0_inner]; exact hu6 z)⟩,
    Continuous.subtype_mk
      (continuous_Phi continuous_const (w.continuous.comp continuous_fst) huc) _⟩, ?_, ?_⟩
  · intro k
    show Phi b0.1 (w k) (u (k, 0)) = _
    have hu0 : u (k, 0) = w k := by
      show (1 - ((0 : unitInterval) : ℝ)) • w k + ((0 : unitInterval) : ℝ) • x0 = w k
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    rw [hu0, Phi_unit _ _ (hw k), F_self (hw k)]
  · intro k
    show Phi b0.1 (w k) (u (k, 1)) = _
    have hu1 : u (k, 1) = x0 := by
      show (1 - ((1 : unitInterval) : ℝ)) • w k + ((1 : unitInterval) : ℝ) • x0 = x0
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    rw [hu1, Phi_unit _ _ x0_norm]

/-- Base point of the sweep: from `b0` towards `w - 2<w,x0> x0`. -/
noncomputable def swB (w : V) (θ : ℝ) : V :=
  Real.cos θ • b0.1 + (-(2 * inner ℝ w x0 * Real.sin θ)) • x0 + Real.sin θ • w

/-- Tangent vector of the sweep: `F w x0` rotated along with the base point. -/
noncomputable def swS (w : V) (θ : ℝ) : V :=
  (inner ℝ w x0 * Real.sin θ) • b0.1 +
    (4 * (inner ℝ w x0) ^ 2 - 1 - 2 * (inner ℝ w x0) ^ 2 * (1 - Real.cos θ)) • x0 +
    (-(2 * inner ℝ w x0) + inner ℝ w x0 * (1 - Real.cos θ)) • w

lemma gram3 {w : V} (hw : ‖w‖ = 1) (hw6 : w 6 = 0) (a1 a2 a3 c1 c2 c3 : ℝ) :
    inner ℝ (a1 • b0.1 + a2 • x0 + a3 • w) (c1 • b0.1 + c2 • x0 + c3 • w) =
      a1 * c1 + a2 * c2 + a3 * c3 + inner ℝ w x0 * (a2 * c3 + a3 * c2) := by
  have h11 : inner ℝ b0.1 b0.1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, b0_norm]
    norm_num
  have h22 : inner ℝ x0 x0 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, x0_norm]
    norm_num
  have h33 : inner ℝ w w = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hw]
    norm_num
  have h12 : inner ℝ b0.1 x0 = (0 : ℝ) := by
    rw [b0_inner]
    exact x0_six
  have h21 : inner ℝ x0 b0.1 = (0 : ℝ) := (real_inner_comm _ _).trans h12
  have h13 : inner ℝ b0.1 w = (0 : ℝ) := by
    rw [b0_inner]
    exact hw6
  have h31 : inner ℝ w b0.1 = (0 : ℝ) := (real_inner_comm _ _).trans h13
  have h23 : inner ℝ x0 w = inner ℝ w x0 := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11,
    h22, h33, h12, h21, h13, h31, h23]
  ring

lemma sweep_facts {w : V} (hw : ‖w‖ = 1) (hw6 : w 6 = 0) (θ : ℝ) :
    ‖swB w θ‖ = 1 ∧ ‖swS w θ‖ = 1 ∧ inner ℝ (swB w θ) (swS w θ) = (0 : ℝ) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hB : ‖swB w θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold swB
    rw [gram3 hw hw6]
    linear_combination hcs
  have hS : ‖swS w θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold swS
    rw [gram3 hw hw6]
    linear_combination (inner ℝ w x0) ^ 2 * hcs
  refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hB,
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hS, ?_⟩
  unfold swB swS
  rw [gram3 hw hw6]
  ring

lemma swB_zero (w : V) : swB w 0 = b0.1 := by
  unfold swB
  rw [Real.sin_zero, Real.cos_zero]
  module

lemma swS_zero (w : V) : swS w 0 = F w x0 := by
  unfold swS F
  rw [Real.sin_zero, Real.cos_zero]
  module

lemma swB_pi (w : V) : swB w Real.pi = -b0.1 := by
  unfold swB
  rw [Real.sin_pi, Real.cos_pi]
  module

lemma swS_pi (w : V) : swS w Real.pi = -x0 := by
  unfold swS
  rw [Real.sin_pi, Real.cos_pi]
  module

lemma continuous_sw {Z : Type*} [TopologicalSpace Z] {w : Z → V} {θ : Z → ℝ}
    (hw : Continuous w) (hθ : Continuous θ) :
    Continuous (fun z => swB (w z) (θ z)) ∧ Continuous (fun z => swS (w z) (θ z)) := by
  have hc : Continuous fun z => (inner ℝ (w z) x0 : ℝ) := hw.inner continuous_const
  have hsin : Continuous fun z => Real.sin (θ z) := Real.continuous_sin.comp hθ
  have hcos : Continuous fun z => Real.cos (θ z) := Real.continuous_cos.comp hθ
  constructor
  · unfold swB
    exact ((hcos.smul continuous_const).add
      (((continuous_const.mul hc).mul hsin).neg.smul continuous_const)).add (hsin.smul hw)
  · unfold swS
    exact (((hc.mul hsin).smul continuous_const).add
      ((((continuous_const.mul (hc.pow 2)).sub continuous_const).sub
        ((continuous_const.mul (hc.pow 2)).mul (continuous_const.sub hcos))).smul
          continuous_const)).add
      ((((continuous_const.mul hc).neg).add (hc.mul (continuous_const.sub hcos))).smul hw)

/-- In the total space, `w ↦ (b0, F w x0, 0, 0, 0)` is null-homotopic: move the base point along
the meridian through `w - 2<w,x0> x0` to the antipode and rotate the tangent vector along. -/
lemma bottom_sweep {K : Type*} [TopologicalSpace K] (w : C(K, V)) (hw : ∀ k, ‖w k‖ = 1)
    (hw6 : ∀ k, w k 6 = 0) :
    ∃ H : C(K × unitInterval, E), (∀ k, (H (k, 0)).1 = (b0.1, F (w k) x0, 0, 0, 0)) ∧
      ∀ k, (H (k, 1)).1 = (-b0.1, -x0, 0, 0, 0) := by
  have hc := continuous_sw (w := fun z : K × unitInterval => w z.1)
    (θ := fun z => Real.pi * (z.2 : ℝ)) (w.continuous.comp continuous_fst)
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hmem : ∀ z : K × unitInterval, (swB (w z.1) (Real.pi * (z.2 : ℝ)),
      swS (w z.1) (Real.pi * (z.2 : ℝ)), (0 : V), (0 : V), (0 : V)) ∈ ESet := by
    intro z
    obtain ⟨h1, h2, h3⟩ := sweep_facts (hw z.1) (hw6 z.1) (Real.pi * (z.2 : ℝ))
    exact tan_mem h1 h2 h3
  refine ⟨⟨fun z => ⟨_, hmem z⟩, Continuous.subtype_mk (hc.1.prodMk (hc.2.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_const)))) _⟩, ?_, ?_⟩
  · intro k
    show (swB (w k) (Real.pi * ((0 : unitInterval) : ℝ)),
      swS (w k) (Real.pi * ((0 : unitInterval) : ℝ)), (0 : V), (0 : V), (0 : V)) = _
    rw [Set.Icc.coe_zero, mul_zero, swB_zero, swS_zero]
  · intro k
    show (swB (w k) (Real.pi * ((1 : unitInterval) : ℝ)),
      swS (w k) (Real.pi * ((1 : unitInterval) : ℝ)), (0 : V), (0 : V), (0 : V)) = _
    rw [Set.Icc.coe_one, mul_one, swB_pi, swS_pi]

/-- The point to which all spheres of dimension at most `5` contract in the total space. -/
noncomputable def eInf : E :=
  ⟨(-b0.1, -x0, 0, 0, 0), tan_mem (by rw [norm_neg]; exact b0_norm)
    (by rw [norm_neg]; exact x0_norm) (by rw [inner_neg_neg, b0_inner]; exact x0_six)⟩

/-- Every map of a sphere of dimension at most `5` into the total space is null-homotopic. -/
lemma E_null {d : ℕ} (hd : d + 1 ≤ 6) (f : C(Sphere (d + 1), E)) :
    f.Homotopic (ContinuousMap.const _ eInf) := by
  let y : C(Sphere (d + 1), W 7) :=
    ⟨fun k => (f k).1.1, continuous_fst.comp (continuous_subtype_val.comp f.continuous)⟩
  obtain ⟨Hb, hbn, -, hb0, hb1⟩ := lowdim_null (N := 7) (c := 6) (by norm_num) hd y
    (fun k => E_fst_norm (f k))
    (fun k i hi => by
      exfalso
      have := i.2
      omega)
  let HB : C(Sphere (d + 1) × unitInterval, B) :=
    ⟨fun z => ⟨Hb z, mem_sphere_zero_iff_norm.mpr (hbn z)⟩,
      Continuous.subtype_mk Hb.continuous _⟩
  obtain ⟨L, hL0, hLp⟩ := lift_gen f HB (fun x => Subtype.ext (hb0 x))
  let f1 : C(Sphere (d + 1), E) :=
    ⟨fun k => L (k, 1), L.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hf1 : ∀ k, (f1 k).1.1 = b0.1 := by
    intro k
    have h : (p (L (k, 1))).1 = Hb (k, 1) := congrArg Subtype.val (hLp (k, 1))
    exact h.trans (hb1 k)
  obtain ⟨H1, h10, h1b, h1h⟩ := perturb hd f1 hf1
  let φ1 : C(Sphere (d + 1), E) :=
    ⟨fun k => H1 (k, 1), H1.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨H2, h20, h2b, h2h⟩ := radial φ1 h1h
  let φ2 : C(Sphere (d + 1), E) :=
    ⟨fun k => H2 (k, 1), H2.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hbot : ∀ k, ‖(φ2 k).1.2.1‖ = 1 ∧ (φ2 k).1.2.1 6 = 0 ∧
      (φ2 k).1 = (b0.1, (φ2 k).1.2.1, 0, 0, 0) :=
    fun k => bot_form (φ2 k) ((h2b k 1).trans (h1b (k, 1))) (h2h k)
  let w : C(Sphere (d + 1), V) := ⟨fun k => (φ2 k).1.2.1,
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp φ2.continuous))⟩
  obtain ⟨H3, h30, h31⟩ := bottom_shift w (fun k => (hbot k).1) (fun k => (hbot k).2.1)
  let φ3 : C(Sphere (d + 1), E) :=
    ⟨fun k => H3 (k, 1), H3.continuous.comp (continuous_id.prodMk continuous_const)⟩
  obtain ⟨H4, h40, h41⟩ := bottom_sweep w (fun k => (hbot k).1) (fun k => (hbot k).2.1)
  have hA : f.Homotopic f1 := homotopic_of L hL0 (fun k => rfl)
  have hB : f1.Homotopic φ1 := homotopic_of H1 h10 (fun k => rfl)
  have hC : φ1.Homotopic φ2 := homotopic_of H2 h20 (fun k => rfl)
  have hD : φ2.Homotopic φ3 :=
    homotopic_of H3 (fun k => Subtype.ext ((h30 k).trans (hbot k).2.2.symm)) (fun k => rfl)
  have hE : φ3.Homotopic (ContinuousMap.const _ eInf) :=
    homotopic_of H4 (fun k => Subtype.ext ((h40 k).trans (h31 k).symm))
      (fun k => Subtype.ext (h41 k))
  exact (((hA.trans hB).trans hC).trans hD).trans hE

/-- L5: the total space is 5-connected. -/
theorem total_conn5 : ConnectedThrough 5 E := by
  have hj : ∀ e : E, Joined e eInf := by
    intro e
    obtain ⟨h⟩ := E_null (d := 0) (by norm_num) (ContinuousMap.const _ e)
    exact ⟨h.evalAt ⟨fun _ => 1, by simp⟩⟩
  have hpc : PathConnectedSpace E := ⟨⟨eInf⟩, fun x y => (hj x).trans (hj y).symm⟩
  refine connectedThrough_of_homotopies hpc 5 fun d hd1 hd5 f => ?_
  obtain ⟨h⟩ := E_null (d := d) (by omega) f
  exact ⟨h.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩, eInf, fun x => h.apply_zero x,
    fun x => h.apply_one x⟩

/-- Zero-padded inclusion of `ℝ^k` into `V`. -/
noncomputable def emb (k : ℕ) (a : Fin k → ℝ) : V :=
  WithLp.toLp 2 (fun i : Fin 7 => if h : i.val < k then a ⟨i.val, h⟩ else 0)

lemma emb_apply (k : ℕ) (a : Fin k → ℝ) (i : Fin 7) :
    emb k a i = if h : i.val < k then a ⟨i.val, h⟩ else 0 := rfl

lemma emb_high (k : ℕ) (a : Fin k → ℝ) (i : Fin 7) (h : k ≤ i.val) : emb k a i = 0 := by
  rw [emb_apply, dif_neg (not_lt.mpr h)]

lemma emb_low (k : ℕ) (a : Fin k → ℝ) (j : Fin k) (h : j.val < 7) :
    emb k a ⟨j.val, h⟩ = a j := by
  rw [emb_apply, dif_pos j.2]

lemma emb_smul (k : ℕ) (c : ℝ) (a : Fin k → ℝ) : emb k (c • a) = c • emb k a := by
  ext i
  rw [PiLp.smul_apply, emb_apply, emb_apply]
  split_ifs with h
  · rfl
  · simp

lemma emb_zero (k : ℕ) : emb k 0 = 0 := by
  ext i
  rw [emb_apply]
  split_ifs <;> simp

/-- The first `k` coordinates of a vector of `V`. -/
def res (k : ℕ) (y : V) : Fin k → ℝ := fun j => if h : j.val < 7 then y ⟨j.val, h⟩ else 0

lemma res_apply (k : ℕ) (y : V) (j : Fin k) :
    res k y j = if h : j.val < 7 then y ⟨j.val, h⟩ else 0 := rfl

lemma res_emb (k : ℕ) (hk : k ≤ 7) (a : Fin k → ℝ) : res k (emb k a) = a := by
  funext j
  have h : j.val < 7 := lt_of_lt_of_le j.2 hk
  rw [res_apply, dif_pos h, emb_low]

lemma emb_res (k : ℕ) (y : V) (hy : ∀ i : Fin 7, k ≤ i.val → y i = 0) :
    emb k (res k y) = y := by
  ext i
  rw [emb_apply]
  split_ifs with h
  · rw [res_apply, dif_pos i.2]
  · exact (hy i (not_lt.mp h)).symm

lemma res_smul (k : ℕ) (c : ℝ) (y : V) : res k (c • y) = c • res k y := by
  funext j
  rw [Pi.smul_apply, res_apply, res_apply]
  split_ifs with h
  · rfl
  · simp

lemma emb_inj (k : ℕ) (hk : k ≤ 7) {a a' : Fin k → ℝ} (h : emb k a = emb k a') : a = a' := by
  rw [← res_emb k hk a, h, res_emb k hk a']

lemma emb_ne_zero (k : ℕ) (hk : k ≤ 7) {a : Fin k → ℝ} (h : a ≠ 0) : emb k a ≠ 0 :=
  fun h0 => h (emb_inj k hk (h0.trans (emb_zero k).symm))

lemma continuous_emb (k : ℕ) : Continuous (emb k) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : i.val < k
  · simp only [h, dite_true]
    exact continuous_apply _
  · simp only [h, dite_false]
    exact continuous_const

lemma x0_apply (i : Fin 7) : x0 i = if i.val = 5 then 1 else 0 := by
  simp [x0, Fin.ext_iff]

lemma inner_x0 (v : V) : inner ℝ v x0 = v ⟨5, by norm_num⟩ := by
  unfold x0
  rw [EuclideanSpace.inner_single_right]
  simp

lemma inner_emb5_x0 (a : Fin 5 → ℝ) : inner ℝ (emb 5 a) x0 = (0 : ℝ) := by
  rw [inner_x0]
  exact emb_high 5 a _ (le_refl 5)

lemma cube_scale_inj {k : ℕ} {a a' : Fin k → ℝ} (ha : ‖a‖ < 1) (ha' : ‖a'‖ < 1)
    (h : (1 - ‖a‖)⁻¹ • a = (1 - ‖a'‖)⁻¹ • a') : a = a' := by
  have h1 : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have h1' : 0 < 1 - ‖a'‖ := sub_pos.mpr ha'
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1),
    abs_of_pos (inv_pos.mpr h1')] at hn
  have ht : ‖a‖ = ‖a'‖ := by
    field_simp at hn
    nlinarith
  rw [ht] at h
  exact smul_right_injective _ (inv_pos.mpr h1').ne' h

/-- Denominator of the 5-cell map. -/
noncomputable def D5 (a : Fin 5 → ℝ) : ℝ := ‖emb 5 a‖ ^ 2 + (1 - ‖a‖) ^ 2

/-- Numerator of the 5-cell map. -/
noncomputable def N5 (a : Fin 5 → ℝ) : V :=
  (2 * (1 - ‖a‖)) • emb 5 a + (‖emb 5 a‖ ^ 2 - (1 - ‖a‖) ^ 2) • x0

/-- The 5-cell: the cube is scaled to all of `ℝ^5` and then mapped by inverse stereographic
projection; the boundary of the cube goes to the pole `x0`. -/
noncomputable def g5 (a : Fin 5 → ℝ) : V := (D5 a)⁻¹ • N5 a

lemma D5_pos (a : Fin 5 → ℝ) : 0 < D5 a := by
  unfold D5
  by_cases h : a = 0
  · rw [h, emb_zero]
    norm_num
  · have h2 := norm_pos_iff.mpr (emb_ne_zero 5 (by norm_num) h)
    positivity

lemma N5_norm (a : Fin 5 → ℝ) : ‖N5 a‖ = D5 a := by
  have h : ‖N5 a‖ ^ 2 = D5 a ^ 2 := by
    unfold N5 D5
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      inner_emb5_x0, x0_norm, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (D5_pos a).le).mp h

lemma g5_norm (a : Fin 5 → ℝ) : ‖g5 a‖ = 1 := by
  have hD := D5_pos a
  unfold g5
  rw [norm_smul, N5_norm, norm_inv, Real.norm_eq_abs, abs_of_pos hD, inv_mul_cancel₀ hD.ne']

lemma g5_six (a : Fin 5 → ℝ) : g5 a 6 = 0 := by
  unfold g5 N5
  rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    emb_high 5 a 6 (by decide), x0_six, smul_zero, smul_zero, add_zero, smul_zero]

lemma inner_g5_x0 (a : Fin 5 → ℝ) :
    inner ℝ (g5 a) x0 = (D5 a)⁻¹ * (‖emb 5 a‖ ^ 2 - (1 - ‖a‖) ^ 2) := by
  unfold g5 N5
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_emb5_x0, real_inner_self_eq_norm_sq, x0_norm]
  ring

lemma res5_x0 : res 5 x0 = 0 := by
  funext j
  have h : j.val < 7 := lt_trans j.2 (by norm_num)
  rw [res_apply, dif_pos h, x0_apply, if_neg (ne_of_lt j.2)]
  rfl

lemma res5_g5 (a : Fin 5 → ℝ) : res 5 (g5 a) = ((D5 a)⁻¹ * (2 * (1 - ‖a‖))) • a := by
  have hadd : ∀ y z : V, res 5 (y + z) = res 5 y + res 5 z := by
    intro y z
    funext j
    have h : j.val < 7 := lt_trans j.2 (by norm_num)
    rw [Pi.add_apply, res_apply, res_apply, res_apply, dif_pos h, dif_pos h, dif_pos h]
    rfl
  unfold g5 N5
  rw [res_smul, hadd, res_smul, res_smul, res5_x0, smul_zero, add_zero,
    res_emb 5 (by norm_num), smul_smul]

lemma g5_bdry {a : Fin 5 → ℝ} (ha : ‖a‖ = 1) : g5 a = x0 := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    exact zero_ne_one ha
  have hq : ‖emb 5 a‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr (emb_ne_zero 5 (by norm_num) ha0)) 2).ne'
  have h : g5 a = (‖emb 5 a‖ ^ 2)⁻¹ • (‖emb 5 a‖ ^ 2 • x0) := by
    unfold g5 N5 D5
    rw [ha]
    simp
  rw [h, smul_smul, inv_mul_cancel₀ hq, one_smul]

lemma g5_ne {a : Fin 5 → ℝ} (ha : ‖a‖ < 1) : g5 a ≠ x0 := by
  intro h
  have hD := D5_pos a
  have h1 : inner ℝ (g5 a) x0 = (1 : ℝ) := by
    rw [h, real_inner_self_eq_norm_sq, x0_norm]
    norm_num
  rw [inner_g5_x0] at h1
  have h2 : ‖emb 5 a‖ ^ 2 - (1 - ‖a‖) ^ 2 = D5 a := by
    have h3 : D5 a * ((D5 a)⁻¹ * (‖emb 5 a‖ ^ 2 - (1 - ‖a‖) ^ 2)) = D5 a * 1 :=
      congrArg (fun z => D5 a * z) h1
    rw [mul_inv_cancel_left₀ hD.ne', mul_one] at h3
    exact h3
  unfold D5 at h2
  have h4 : 0 < (1 - ‖a‖) ^ 2 := pow_pos (sub_pos.mpr ha) 2
  linarith

lemma st_g5 {a : Fin 5 → ℝ} (ha : ‖a‖ < 1) :
    (1 - inner ℝ (g5 a) x0)⁻¹ • res 5 (g5 a) = (1 - ‖a‖)⁻¹ • a := by
  have hD := D5_pos a
  have hm : (1 - ‖a‖) ≠ 0 := (sub_pos.mpr ha).ne'
  have h1 : 1 - inner ℝ (g5 a) x0 = (D5 a)⁻¹ * (2 * (1 - ‖a‖) ^ 2) := by
    rw [inner_g5_x0]
    have h2 : (1 : ℝ) = (D5 a)⁻¹ * D5 a := (inv_mul_cancel₀ hD.ne').symm
    nth_rewrite 1 [h2]
    unfold D5
    ring
  rw [h1, res5_g5, smul_smul]
  congr 1
  field_simp

lemma g5_inj {a a' : Fin 5 → ℝ} (ha : ‖a‖ < 1) (ha' : ‖a'‖ ≤ 1) (h : g5 a = g5 a') :
    a = a' := by
  rcases lt_or_eq_of_le ha' with hlt | heq
  · apply cube_scale_inj ha hlt
    rw [← st_g5 ha, ← st_g5 hlt, h]
  · exfalso
    rw [g5_bdry heq] at h
    exact g5_ne ha h

lemma g5_surj {w : V} (hw : ‖w‖ = 1) (hw6 : w 6 = 0) (hne : w ≠ x0) :
    ∃ a : Fin 5 → ℝ, ‖a‖ < 1 ∧ g5 a = w := by
  have hlt : inner ℝ w x0 < (1 : ℝ) := by
    by_contra hge
    have h1 : ‖w - x0‖ ^ 2 = 2 - 2 * inner ℝ w x0 := by
      rw [norm_sub_sq_real, hw, x0_norm]
      ring
    have h0 : ‖w - x0‖ ^ 2 = 0 := le_antisymm (by rw [h1]; linarith [not_lt.mp hge]) (sq_nonneg _)
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0)))
  have hdec : w = emb 5 (res 5 w) + inner ℝ w x0 • x0 := by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, emb_apply, x0_apply, inner_x0]
    by_cases h5 : i.val < 5
    · rw [dif_pos h5, if_neg (ne_of_lt h5), res_apply, dif_pos i.2]
      simp
    · rw [dif_neg h5]
      by_cases h55 : i.val = 5
      · have hi : i = ⟨5, by norm_num⟩ := Fin.ext h55
        rw [if_pos h55, hi]
        simp
      · have hi : i = 6 := by
          apply Fin.ext
          show i.val = 6
          have := i.2
          omega
        rw [if_neg h55, hi, hw6]
        simp
  generalize hhdef : inner ℝ w x0 = h at hlt hdec
  generalize hrdef : res 5 w = r at hdec
  have hq : ‖emb 5 r‖ ^ 2 = 1 - h ^ 2 := by
    have h2 : ‖w‖ ^ 2 = ‖emb 5 r + h • x0‖ ^ 2 := by rw [← hdec]
    rw [hw, norm_add_sq_real, real_inner_smul_right, inner_emb5_x0, norm_smul, x0_norm,
      Real.norm_eq_abs, mul_one, sq_abs] at h2
    linarith
  have hden : 0 < (1 - h) + ‖r‖ := by
    have := norm_nonneg r
    linarith
  have hh1 : 0 < 1 - h := sub_pos.mpr hlt
  generalize hρdef : ((1 - h) + ‖r‖)⁻¹ = ρ
  have hρpos : 0 < ρ := by
    rw [← hρdef]
    exact inv_pos.mpr hden
  have hρ1 : ρ * ((1 - h) + ‖r‖) = 1 := by
    rw [← hρdef]
    exact inv_mul_cancel₀ hden.ne'
  have hna : ‖ρ • r‖ = ρ * ‖r‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos]
  have h1 : 1 - ‖ρ • r‖ = ρ * (1 - h) := by
    rw [hna]
    linarith
  refine ⟨ρ • r, ?_, ?_⟩
  · have : 0 < ρ * (1 - h) := mul_pos hρpos hh1
    linarith
  · have he : emb 5 (ρ • r) = ρ • emb 5 r := emb_smul 5 ρ r
    have hne2 : ‖emb 5 (ρ • r)‖ ^ 2 = ρ ^ 2 * (1 - h ^ 2) := by
      rw [he, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hq]
    have hD : D5 (ρ • r) = 2 * ρ ^ 2 * (1 - h) := by
      unfold D5
      rw [hne2, h1]
      ring
    have hc : (2 * ρ ^ 2 * (1 - h)) ≠ 0 := by positivity
    unfold g5 N5
    rw [hD, hne2, h1, he, inv_smul_eq_iff₀ hc, hdec]
    module

/-- The 6-cell coordinate: the cube is mapped onto the round unit ball of `ℝ^6`. -/
noncomputable def c6 (a : Fin 6 → ℝ) : V := ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ • emb 6 a

/-- The inverse of `c6`. -/
noncomputable def c6inv (y : V) : Fin 6 → ℝ := ((1 - ‖y‖) + ‖res 6 y‖)⁻¹ • res 6 y

lemma c6_den_pos {a : Fin 6 → ℝ} (ha : ‖a‖ ≤ 1) : 0 < (1 - ‖a‖) + ‖emb 6 a‖ := by
  by_cases h : a = 0
  · rw [h, emb_zero]
    norm_num
  · have h2 := norm_pos_iff.mpr (emb_ne_zero 6 (by norm_num) h)
    linarith

lemma c6_norm {a : Fin 6 → ℝ} (ha : ‖a‖ ≤ 1) :
    ‖c6 a‖ = ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ * ‖emb 6 a‖ := by
  unfold c6
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (c6_den_pos ha))]

lemma c6_norm_le {a : Fin 6 → ℝ} (ha : ‖a‖ ≤ 1) : ‖c6 a‖ ≤ 1 := by
  rw [c6_norm ha, inv_mul_le_iff₀ (c6_den_pos ha)]
  linarith

lemma c6_norm_lt {a : Fin 6 → ℝ} (ha : ‖a‖ < 1) : ‖c6 a‖ < 1 := by
  rw [c6_norm ha.le, inv_mul_lt_iff₀ (c6_den_pos ha.le)]
  linarith

lemma c6_norm_one {a : Fin 6 → ℝ} (ha : ‖a‖ = 1) : ‖c6 a‖ = 1 := by
  have h := c6_den_pos ha.le
  rw [c6_norm ha.le]
  rw [ha, sub_self, zero_add] at h ⊢
  exact inv_mul_cancel₀ h.ne'

lemma c6_six (a : Fin 6 → ℝ) : c6 a 6 = 0 := by
  unfold c6
  rw [PiLp.smul_apply, emb_high 6 a 6 (by decide), smul_zero]

lemma c6inv_c6 {a : Fin 6 → ℝ} (ha : ‖a‖ ≤ 1) : c6inv (c6 a) = a := by
  have hd := c6_den_pos ha
  have hn := c6_norm ha
  have hres : res 6 (c6 a) = ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ • a := by
    unfold c6
    rw [res_smul, res_emb 6 (by norm_num)]
  have hrn : ‖res 6 (c6 a)‖ = ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ * ‖a‖ := by
    rw [hres, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd)]
  unfold c6inv
  rw [hrn, hn, hres, smul_smul]
  have hd' : (1 - ‖a‖) + ‖emb 6 a‖ ≠ 0 := hd.ne'
  have h0 : 1 - ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ * ‖emb 6 a‖ + ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ * ‖a‖ =
      ((1 - ‖a‖) + ‖emb 6 a‖)⁻¹ := by
    field_simp
    ring
  rw [h0, inv_inv, mul_inv_cancel₀ hd', one_smul]

lemma c6_c6inv {u : V} (hu : ‖u‖ ≤ 1) (hu6 : u 6 = 0) :
    c6 (c6inv u) = u ∧ ‖c6inv u‖ ≤ 1 ∧ (‖u‖ < 1 → ‖c6inv u‖ < 1) := by
  have hemb : emb 6 (res 6 u) = u := by
    apply emb_res
    intro i hi
    have hi6 : i = 6 := by
      apply Fin.ext
      show i.val = 6
      have := i.2
      omega
    rw [hi6]
    exact hu6
  have hden : 0 < (1 - ‖u‖) + ‖res 6 u‖ := by
    by_cases h : res 6 u = 0
    · have hu0 : u = 0 := by rw [← hemb, h, emb_zero]
      rw [h, hu0]
      norm_num
    · have := norm_pos_iff.mpr h
      linarith
  unfold c6inv
  generalize hrdef : res 6 u = r at hemb hden
  generalize hρdef : ((1 - ‖u‖) + ‖r‖)⁻¹ = ρ
  have hρpos : 0 < ρ := by
    rw [← hρdef]
    exact inv_pos.mpr hden
  have hρ1 : ρ * ((1 - ‖u‖) + ‖r‖) = 1 := by
    rw [← hρdef]
    exact inv_mul_cancel₀ hden.ne'
  have hna : ‖ρ • r‖ = ρ * ‖r‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos]
  have h1 : 1 - ‖ρ • r‖ = ρ * (1 - ‖u‖) := by
    rw [hna]
    linarith
  have hnn : 0 ≤ ρ * (1 - ‖u‖) := mul_nonneg hρpos.le (by linarith)
  refine ⟨?_, by linarith, fun hlt => ?_⟩
  · have he : emb 6 (ρ • r) = ρ • u := by rw [emb_smul, hemb]
    unfold c6
    rw [h1, he, norm_smul, Real.norm_eq_abs, abs_of_pos hρpos, smul_smul]
    have h2 : (ρ * (1 - ‖u‖) + ρ * ‖u‖)⁻¹ * ρ = 1 := by
      have h3 : ρ * (1 - ‖u‖) + ρ * ‖u‖ = ρ := by ring
      rw [h3]
      exact inv_mul_cancel₀ hρpos.ne'
    rw [h2, one_smul]
  · have : 0 < ρ * (1 - ‖u‖) := mul_pos hρpos (by linarith)
    linarith

lemma disk_norm {n : ℕ} (d : Disk n) : ‖d.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2

lemma int_norm {n : ℕ} (p : InteriorDisk n) : ‖p.1.1‖ < 1 := by
  have h := p.2
  rwa [dist_zero_right] at h

/-- Zero-padded window of `k` coordinates starting at `off`. -/
def win (n off k : ℕ) (d : Fin n → ℝ) : Fin k → ℝ :=
  fun j => if h : j.val + off < n then d ⟨j.val + off, h⟩ else 0

lemma win_apply (n off k : ℕ) (d : Fin n → ℝ) (j : Fin k) :
    win n off k d j = if h : j.val + off < n then d ⟨j.val + off, h⟩ else 0 := rfl

lemma win_norm_le (n off k : ℕ) (d : Fin n → ℝ) : ‖win n off k d‖ ≤ ‖d‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg d)]
  intro j
  rw [win_apply]
  split_ifs with h
  · exact norm_le_pi_norm d _
  · rw [norm_zero]
    exact norm_nonneg d

lemma continuous_win (n off k : ℕ) : Continuous (win n off k) := by
  refine continuous_pi fun j => ?_
  by_cases h : j.val + off < n
  · simp only [win, h, dite_true]
    exact continuous_apply _
  · simp only [win, h, dite_false]
    exact continuous_const

/-- The window as a map of cubes. -/
def winD (n off k : ℕ) (d : Disk n) : Disk k :=
  ⟨win n off k d.1, mem_closedBall_zero_iff.mpr ((win_norm_le n off k d.1).trans (disk_norm d))⟩

lemma continuous_winD (n off k : ℕ) : Continuous (winD n off k) :=
  Continuous.subtype_mk ((continuous_win n off k).comp continuous_subtype_val) _

lemma win_low (n k : ℕ) (d : Fin n → ℝ) (i : Fin n) (h : i.val < k) :
    win n 0 k d ⟨i.val, h⟩ = d i := by
  rw [win_apply, dif_pos (show i.val + 0 < n from i.2)]
  rfl

lemma win_high (n off k : ℕ) (d : Fin n → ℝ) (i : Fin n) (h1 : off ≤ i.val)
    (h2 : i.val - off < k) : win n off k d ⟨i.val - off, h2⟩ = d i := by
  have h3 : i.val - off + off = i.val := Nat.sub_add_cancel h1
  rw [win_apply, dif_pos (show i.val - off + off < n by rw [h3]; exact i.2)]
  congr 1
  exact Fin.ext h3

lemma winD_self (n : ℕ) (d : Disk n) : winD n 0 n d = d := by
  apply Subtype.ext
  funext j
  exact win_low n n d.1 j j.2

/-- The 5-cell: the bottom sphere. -/
noncomputable def cell5 (a : Disk 5) : Fib :=
  ⟨⟨(b0.1, g5 a.1, 0, 0, 0), bot_mem (g5_norm a.1) (g5_six a.1)⟩, Subtype.ext rfl⟩

/-- The 11-cell: all of `S^5 × D^6`. -/
noncomputable def cell11 (a : Disk 5) (c : Disk 6) : Fib :=
  ⟨⟨Phi b0.1 (g5 a.1) (c6 c.1), Phi_mem b0_norm (g5_norm a.1) (c6_norm_le (disk_norm c))
    (by rw [b0_inner]; exact g5_six a.1) (by rw [b0_inner]; exact c6_six c.1)⟩, Subtype.ext rfl⟩

/-- The 6-cell: the disk over the pole `x0`. -/
noncomputable def cell6 (c : Disk 6) : Fib :=
  ⟨⟨Phi b0.1 x0 (c6 c.1), Phi_mem b0_norm x0_norm (c6_norm_le (disk_norm c))
    (by rw [b0_inner]; exact x0_six) (by rw [b0_inner]; exact c6_six c.1)⟩, Subtype.ext rfl⟩

/-- All cells at once; only dimensions `0`, `5`, `6`, `11` are used. -/
noncomputable def cellAll (n : ℕ) (d : Disk n) : Fib :=
  if n = 5 then cell5 (winD n 0 5 d) else if n = 6 then cell6 (winD n 0 6 d)
  else if n = 11 then cell11 (winD n 0 5 d) (winD n 5 6 d) else e0

lemma cellAll_zero (d : Disk 0) : cellAll 0 d = e0 := by
  unfold cellAll
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]

lemma cellAll_five (d : Disk 5) : cellAll 5 d = cell5 d := by
  unfold cellAll
  rw [if_pos rfl, winD_self]

lemma cellAll_six (d : Disk 6) : cellAll 6 d = cell6 d := by
  unfold cellAll
  rw [if_neg (by norm_num), if_pos rfl, winD_self]

lemma cellAll_eleven (d : Disk 11) :
    cellAll 11 d = cell11 (winD 11 0 5 d) (winD 11 5 6 d) := by
  unfold cellAll
  rw [if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]

lemma continuous_g5 : Continuous g5 := by
  have hD : Continuous fun a : Fin 5 → ℝ => D5 a := by
    show Continuous fun a : Fin 5 → ℝ => ‖emb 5 a‖ ^ 2 + (1 - ‖a‖) ^ 2
    exact (((continuous_emb 5).norm).pow 2).add ((continuous_const.sub continuous_norm).pow 2)
  have hN : Continuous fun a : Fin 5 → ℝ => N5 a := by
    show Continuous fun a : Fin 5 → ℝ =>
      (2 * (1 - ‖a‖)) • emb 5 a + (‖emb 5 a‖ ^ 2 - (1 - ‖a‖) ^ 2) • x0
    exact ((continuous_const.mul (continuous_const.sub continuous_norm)).smul
      (continuous_emb 5)).add
      (((((continuous_emb 5).norm).pow 2).sub ((continuous_const.sub continuous_norm).pow 2)).smul
        continuous_const)
  show Continuous fun a : Fin 5 → ℝ => (D5 a)⁻¹ • N5 a
  exact (hD.inv₀ fun a => (D5_pos a).ne').smul hN

lemma continuous_c6D : Continuous fun c : Disk 6 => c6 c.1 := by
  show Continuous fun c : Disk 6 => ((1 - ‖c.1‖) + ‖emb 6 c.1‖)⁻¹ • emb 6 c.1
  have he : Continuous fun c : Disk 6 => emb 6 c.1 :=
    (continuous_emb 6).comp continuous_subtype_val
  have hn : Continuous fun c : Disk 6 => ‖c.1‖ := continuous_norm.comp continuous_subtype_val
  exact (((continuous_const.sub hn).add he.norm).inv₀
    fun c => (c6_den_pos (disk_norm c)).ne').smul he

lemma continuous_cellAll (n : ℕ) : Continuous (cellAll n) := by
  have h5 : Continuous fun d : Disk n => g5 (winD n 0 5 d).1 :=
    continuous_g5.comp (continuous_subtype_val.comp (continuous_winD n 0 5))
  have h6 : ∀ off, Continuous fun d : Disk n => c6 (winD n off 6 d).1 := fun off =>
    continuous_c6D.comp (continuous_winD n off 6)
  show Continuous fun d : Disk n => cellAll n d
  unfold cellAll
  split_ifs
  · unfold cell5
    exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk (h5.prodMk
      (continuous_const.prodMk (continuous_const.prodMk continuous_const)))) _) _
  · unfold cell6
    exact Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_Phi continuous_const continuous_const (h6 0)) _) _
  · unfold cell11
    exact Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_Phi continuous_const h5 (h6 5)) _) _
  · exact continuous_const

/-- A cell map that is injective on the open cube, and never takes a value of the open cube
again on the boundary, restricts to an embedding of the open cube. -/
lemma cell_embedding {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] (c : Disk n → Y)
    (hc : Continuous c) (hsat : ∀ p q : Disk n, ‖p.1‖ < 1 → c p = c q → p = q) :
    Topology.IsEmbedding (fun p : InteriorDisk n => c p.val) := by
  have hcomp : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcl : IsClosedMap c := hc.isClosedMap
  have hinj : Function.Injective (fun p : InteriorDisk n => c p.val) := by
    intro p q h
    exact Subtype.ext (hsat p.1 q.1 (int_norm p) h)
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp (hc.comp continuous_subtype_val))
    (fun s hs => ?_)⟩, hinj⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hs
  refine isOpen_induced_iff.mpr ⟨(c '' Oᶜ)ᶜ, (hcl _ hO.isClosed_compl).isOpen_compl, ?_⟩
  ext p
  constructor
  · intro hp
    by_contra hpO
    exact hp ⟨p.1, hpO, rfl⟩
  · rintro hp ⟨q, hq, hqp⟩
    have hpq := hsat p.1 q (int_norm p) hqp.symm
    exact hq (hpq ▸ hp)

lemma Phi_inj {x x' u u' : V} (hx : ‖x‖ = 1) (hx' : ‖x'‖ = 1) (hu : ‖u‖ < 1) (hu' : ‖u'‖ ≤ 1)
    (h : Phi b0.1 x u = Phi b0.1 x' u') : x = x' ∧ u = u' := by
  have h3 : (1 - ‖u‖ ^ 2) • x = (1 - ‖u'‖ ^ 2) • x' := congrArg (fun e => e.2.2.1) h
  have h4 : (1 - ‖u‖ ^ 2) • u = (1 - ‖u'‖ ^ 2) • u' := congrArg (fun e => e.2.2.2.1) h
  have hs : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hs' : 0 ≤ 1 - ‖u'‖ ^ 2 := by nlinarith [norm_nonneg u']
  have hn := congrArg norm h3
  rw [norm_smul, norm_smul, hx, hx', mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_nonneg hs'] at hn
  rw [← hn] at h3 h4
  exact ⟨smul_right_injective _ hs.ne' h3, smul_right_injective _ hs.ne' h4⟩

/-- The number of cells in each dimension. -/
def cnt (n : ℕ) : ℕ := if n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11 then 1 else 0

lemma cnt_pos {n : ℕ} (i : Fin (cnt n)) : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11 := by
  by_contra h
  have h0 : cnt n = 0 := if_neg h
  have h1 := i.2
  omega

lemma cnt_one {n : ℕ} (h : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11) : cnt n = 1 := if_pos h

/-- The index of the unique cell in a dimension that has one. -/
def cntFin {n : ℕ} (h : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11) : Fin (cnt n) :=
  ⟨0, by rw [cnt_one h]; exact one_pos⟩

/-- Saturation: the value at an interior point of a cell is taken only there. -/
lemma cell_sat {n : ℕ} (hn : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11) (p q : Disk n) (hp : ‖p.1‖ < 1)
    (h : cellAll n p = cellAll n q) : p = q := by
  rcases hn with rfl | rfl | rfl | rfl
  · exact Subtype.ext (funext fun i => i.elim0)
  · rw [cellAll_five, cellAll_five] at h
    have h2 : g5 p.1 = g5 q.1 := congrArg (fun e : Fib => e.1.1.2.1) h
    exact Subtype.ext (g5_inj hp (disk_norm q) h2)
  · rw [cellAll_six, cellAll_six] at h
    have h2 : Phi b0.1 x0 (c6 p.1) = Phi b0.1 x0 (c6 q.1) := congrArg (fun e : Fib => e.1.1) h
    have h3 := (Phi_inj x0_norm x0_norm (c6_norm_lt hp) (c6_norm_le (disk_norm q)) h2).2
    apply Subtype.ext
    rw [← c6inv_c6 (disk_norm p), ← c6inv_c6 (disk_norm q), h3]
  · rw [cellAll_eleven, cellAll_eleven] at h
    have h2 : Phi b0.1 (g5 (win 11 0 5 p.1)) (c6 (win 11 5 6 p.1)) =
        Phi b0.1 (g5 (win 11 0 5 q.1)) (c6 (win 11 5 6 q.1)) :=
      congrArg (fun e : Fib => e.1.1) h
    have hA : ‖win 11 0 5 p.1‖ < 1 := lt_of_le_of_lt (win_norm_le _ _ _ _) hp
    have hB : ‖win 11 5 6 p.1‖ < 1 := lt_of_le_of_lt (win_norm_le _ _ _ _) hp
    have hA' : ‖win 11 0 5 q.1‖ ≤ 1 := (win_norm_le _ _ _ _).trans (disk_norm q)
    have hB' : ‖win 11 5 6 q.1‖ ≤ 1 := (win_norm_le _ _ _ _).trans (disk_norm q)
    obtain ⟨h3, h4⟩ := Phi_inj (g5_norm _) (g5_norm _) (c6_norm_lt hB) (c6_norm_le hB') h2
    have h5 : win 11 0 5 p.1 = win 11 0 5 q.1 := g5_inj hA hA' h3
    have h6 : win 11 5 6 p.1 = win 11 5 6 q.1 := by
      rw [← c6inv_c6 hB.le, ← c6inv_c6 hB', h4]
    apply Subtype.ext
    funext i
    by_cases hi : i.val < 5
    · rw [← win_low 11 5 p.1 i hi, ← win_low 11 5 q.1 i hi, h5]
    · have h7 : i.val - 5 < 6 := by
        have := i.2
        omega
      rw [← win_high 11 5 6 p.1 i (not_lt.mp hi) h7, ← win_high 11 5 6 q.1 i (not_lt.mp hi) h7,
        h6]

/-- Which open cell a point of the fibre lies in. -/
noncomputable def kind (e : Fib) : ℕ := by
  classical
  exact if hgt e.1.1 = 0 then (if e.1.1.2.1 = x0 then 0 else 5)
    else (if e.1.1.2.2.1 = hgt e.1.1 • x0 then 6 else 11)

lemma kind_cell {n : ℕ} (hn : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11) (p : Disk n) (hp : ‖p.1‖ < 1) :
    kind (cellAll n p) = n := by
  rcases hn with rfl | rfl | rfl | rfl
  · rw [cellAll_zero]
    have h1 : hgt e0.1.1 = 0 := by
      show ‖(0 : V)‖ = 0
      exact norm_zero
    have h2 : e0.1.1.2.1 = x0 := rfl
    unfold kind
    rw [if_pos h1, if_pos h2]
  · rw [cellAll_five]
    have h1 : hgt (cell5 p).1.1 = 0 := by
      show ‖(0 : V)‖ = 0
      exact norm_zero
    have h2 : (cell5 p).1.1.2.1 ≠ x0 := g5_ne hp
    unfold kind
    rw [if_pos h1, if_neg h2]
  · rw [cellAll_six]
    have hu := c6_norm_lt hp
    have h0 : hgt (cell6 p).1.1 = 1 - ‖c6 p.1‖ ^ 2 := hgt_Phi x0_norm hu.le
    have h1 : hgt (cell6 p).1.1 ≠ 0 := by
      rw [h0]
      nlinarith [norm_nonneg (c6 p.1)]
    have h2 : (cell6 p).1.1.2.2.1 = hgt (cell6 p).1.1 • x0 := by
      rw [h0]
      rfl
    unfold kind
    rw [if_neg h1, if_pos h2]
  · rw [cellAll_eleven]
    have hA : ‖win 11 0 5 p.1‖ < 1 := lt_of_le_of_lt (win_norm_le _ _ _ _) hp
    have hB : ‖win 11 5 6 p.1‖ < 1 := lt_of_le_of_lt (win_norm_le _ _ _ _) hp
    have hu := c6_norm_lt hB
    have h0 : hgt (cell11 (winD 11 0 5 p) (winD 11 5 6 p)).1.1 =
        1 - ‖c6 (win 11 5 6 p.1)‖ ^ 2 := hgt_Phi (g5_norm _) hu.le
    have hpos : 0 < 1 - ‖c6 (win 11 5 6 p.1)‖ ^ 2 := by
      nlinarith [norm_nonneg (c6 (win 11 5 6 p.1))]
    have h1 : hgt (cell11 (winD 11 0 5 p) (winD 11 5 6 p)).1.1 ≠ 0 := by
      rw [h0]
      exact hpos.ne'
    have h2 : (cell11 (winD 11 0 5 p) (winD 11 5 6 p)).1.1.2.2.1 ≠
        hgt (cell11 (winD 11 0 5 p) (winD 11 5 6 p)).1.1 • x0 := by
      rw [h0]
      intro h
      have h3 : (1 - ‖c6 (win 11 5 6 p.1)‖ ^ 2) • g5 (win 11 0 5 p.1) =
          (1 - ‖c6 (win 11 5 6 p.1)‖ ^ 2) • x0 := h
      exact g5_ne hA (smul_right_injective _ hpos.ne' h3)
    unfold kind
    rw [if_neg h1, if_neg h2]

/-- The point of the open 0-cube. -/
def pt0 : InteriorDisk 0 := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, by simp⟩

/-- A point of the bottom sphere lies in the 0-cell or in the open 5-cell. -/
lemma bottom_cover (e : Fib) {w : V} (hw : ‖w‖ = 1) (hw6 : w 6 = 0)
    (he : e.1.1 = (b0.1, w, 0, 0, 0)) :
    ∃ m, m < 6 ∧ ∃ (_ : m = 0 ∨ m = 5 ∨ m = 6 ∨ m = 11) (q : InteriorDisk m),
      cellAll m q.1 = e := by
  by_cases hwx : w = x0
  · refine ⟨0, by norm_num, Or.inl rfl, pt0, ?_⟩
    rw [cellAll_zero]
    apply Subtype.ext
    apply Subtype.ext
    rw [he, hwx]
    rfl
  · obtain ⟨a, ha, hga⟩ := g5_surj hw hw6 hwx
    have had : a ∈ Metric.closedBall (0 : Coord 5) 1 := mem_closedBall_zero_iff.mpr ha.le
    refine ⟨5, by norm_num, Or.inr (Or.inl rfl),
      ⟨⟨a, had⟩, by rw [dist_zero_right]; exact ha⟩, ?_⟩
    rw [cellAll_five]
    apply Subtype.ext
    apply Subtype.ext
    rw [he, ← hga]
    rfl

/-- A point of the 11-cube from a point of the 5-cube and a point of the 6-cube. -/
def join (a : Fin 5 → ℝ) (c : Fin 6 → ℝ) : Fin 11 → ℝ :=
  fun i => if h : i.val < 5 then a ⟨i.val, h⟩ else c ⟨i.val - 5, by have := i.2; omega⟩

lemma join_apply (a : Fin 5 → ℝ) (c : Fin 6 → ℝ) (i : Fin 11) :
    join a c i = if h : i.val < 5 then a ⟨i.val, h⟩
      else c ⟨i.val - 5, by have := i.2; omega⟩ := rfl

lemma join_win1 (a : Fin 5 → ℝ) (c : Fin 6 → ℝ) : win 11 0 5 (join a c) = a := by
  funext j
  have h1 : j.val + 0 < 11 := by
    have := j.2
    omega
  rw [win_apply, dif_pos h1, join_apply, dif_pos (show j.val + 0 < 5 from j.2)]
  rfl

lemma join_win2 (a : Fin 5 → ℝ) (c : Fin 6 → ℝ) : win 11 5 6 (join a c) = c := by
  funext j
  have h1 : j.val + 5 < 11 := by
    have := j.2
    omega
  rw [win_apply, dif_pos h1, join_apply, dif_neg (show ¬ (j.val + 5 < 5) by omega)]
  congr 1

lemma join_norm_lt {a : Fin 5 → ℝ} {c : Fin 6 → ℝ} (ha : ‖a‖ < 1) (hc : ‖c‖ < 1) :
    ‖join a c‖ < 1 := by
  rw [pi_norm_lt_iff one_pos]
  intro i
  rw [join_apply]
  split_ifs with h
  · exact lt_of_le_of_lt (norm_le_pi_norm a _) ha
  · exact lt_of_le_of_lt (norm_le_pi_norm c _) hc

lemma F_six {x u : V} (hx6 : x 6 = 0) (hu6 : u 6 = 0) : F x u 6 = 0 := by
  unfold F
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, hx6, hu6, smul_zero, smul_zero,
    sub_zero]

/-- Every point of the fibre lies in an open cell. -/
lemma cover_all (e : Fib) :
    ∃ m, ∃ (_ : m = 0 ∨ m = 5 ∨ m = 6 ∨ m = 11) (q : InteriorDisk m), cellAll m q.1 = e := by
  obtain ⟨x, u, hx, hu, hx6, hu6, he⟩ := E_decomp e.1 (congrArg Subtype.val e.2)
  rcases lt_or_eq_of_le hu with hlt | heq
  · obtain ⟨hc, hle, hlt'⟩ := c6_c6inv hu hu6
    have hlt6 := hlt' hlt
    have h6d : c6inv u ∈ Metric.closedBall (0 : Coord 6) 1 := mem_closedBall_zero_iff.mpr hle
    by_cases hxx : x = x0
    · refine ⟨6, Or.inr (Or.inr (Or.inl rfl)),
        ⟨⟨c6inv u, h6d⟩, by rw [dist_zero_right]; exact hlt6⟩, ?_⟩
      rw [cellAll_six]
      apply Subtype.ext
      apply Subtype.ext
      rw [he, hxx]
      show Phi b0.1 x0 (c6 (c6inv u)) = Phi b0.1 x0 u
      rw [hc]
    · obtain ⟨a, ha, hga⟩ := g5_surj hx hx6 hxx
      have hj : ‖join a (c6inv u)‖ < 1 := join_norm_lt ha hlt6
      have hjd : join a (c6inv u) ∈ Metric.closedBall (0 : Coord 11) 1 :=
        mem_closedBall_zero_iff.mpr hj.le
      refine ⟨11, Or.inr (Or.inr (Or.inr rfl)),
        ⟨⟨join a (c6inv u), hjd⟩, by rw [dist_zero_right]; exact hj⟩, ?_⟩
      rw [cellAll_eleven]
      apply Subtype.ext
      apply Subtype.ext
      rw [he]
      show Phi b0.1 (g5 (win 11 0 5 (join a (c6inv u)))) (c6 (win 11 5 6 (join a (c6inv u)))) =
        Phi b0.1 x u
      rw [join_win1, join_win2, hga, hc]
  · obtain ⟨m, -, hm, q, hq⟩ := bottom_cover e (F_norm hx heq) (F_six hx6 hu6)
      (by rw [he, Phi_unit _ _ heq])
    exact ⟨m, hm, q, hq⟩

/-- The boundary of each cell lies in open cells of lower dimension. -/
lemma attach_all {n : ℕ} (hn : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 11) (p : Sphere n) :
    ∃ m, m < n ∧ ∃ (_ : m = 0 ∨ m = 5 ∨ m = 6 ∨ m = 11) (q : InteriorDisk m),
      cellAll n (bdry p) = cellAll m q.1 := by
  have hp : ‖p.1‖ = 1 := sphere_norm p
  rcases hn with rfl | rfl | rfl | rfl
  · exfalso
    have h0 : p.1 = 0 := funext fun i => i.elim0
    rw [h0, norm_zero] at hp
    exact zero_ne_one hp
  · refine ⟨0, by norm_num, Or.inl rfl, pt0, ?_⟩
    rw [cellAll_five, cellAll_zero]
    apply Subtype.ext
    apply Subtype.ext
    show (b0.1, g5 p.1, (0 : V), (0 : V), (0 : V)) = e0.1.1
    rw [g5_bdry hp]
    rfl
  · have hu : ‖c6 p.1‖ = 1 := c6_norm_one hp
    obtain ⟨m, hm6, hm, q, hq⟩ := bottom_cover (cellAll 6 (bdry p)) (F_norm x0_norm hu)
      (F_six x0_six (c6_six p.1)) (by
        rw [cellAll_six]
        show Phi b0.1 x0 (c6 p.1) = _
        rw [Phi_unit _ _ hu])
    exact ⟨m, hm6, hm, q, hq.symm⟩
  · by_cases hB : ‖win 11 5 6 p.1‖ = 1
    · have hu : ‖c6 (win 11 5 6 p.1)‖ = 1 := c6_norm_one hB
      obtain ⟨m, hm6, hm, q, hq⟩ := bottom_cover (cellAll 11 (bdry p))
        (F_norm (g5_norm (win 11 0 5 p.1)) hu) (F_six (g5_six _) (c6_six _)) (by
          rw [cellAll_eleven]
          show Phi b0.1 (g5 (win 11 0 5 p.1)) (c6 (win 11 5 6 p.1)) = _
          rw [Phi_unit _ _ hu])
      exact ⟨m, by omega, hm, q, hq.symm⟩
    · have hBle : ‖win 11 5 6 p.1‖ ≤ 1 := (win_norm_le _ _ _ _).trans hp.le
      have hBlt : ‖win 11 5 6 p.1‖ < 1 := lt_of_le_of_ne hBle hB
      have hA : ‖win 11 0 5 p.1‖ = 1 := by
        obtain ⟨i, hi⟩ := sphere_coord 10 p
        by_cases h5 : i.val < 5
        · apply le_antisymm ((win_norm_le _ _ _ _).trans hp.le)
          have h1 := norm_le_pi_norm (win 11 0 5 p.1) ⟨i.val, h5⟩
          rw [win_low 11 5 p.1 i h5, Real.norm_eq_abs, hi] at h1
          exact h1
        · exfalso
          have h7 : i.val - 5 < 6 := by
            have := i.2
            omega
          have h1 := norm_le_pi_norm (win 11 5 6 p.1) ⟨i.val - 5, h7⟩
          rw [win_high 11 5 6 p.1 i (not_lt.mp h5) h7, Real.norm_eq_abs, hi] at h1
          exact hB (le_antisymm hBle h1)
      have hBd : win 11 5 6 p.1 ∈ Metric.closedBall (0 : Coord 6) 1 :=
        mem_closedBall_zero_iff.mpr hBle
      refine ⟨6, by norm_num, Or.inr (Or.inr (Or.inl rfl)),
        ⟨⟨win 11 5 6 p.1, hBd⟩, by rw [dist_zero_right]; exact hBlt⟩, ?_⟩
      rw [cellAll_eleven, cellAll_six]
      apply Subtype.ext
      apply Subtype.ext
      show Phi b0.1 (g5 (win 11 0 5 p.1)) (c6 (win 11 5 6 p.1)) =
        Phi b0.1 x0 (c6 (win 11 5 6 p.1))
      rw [g5_bdry hA]

/-- The inclusion of one summand of the disjoint union of all cubes. -/
def sigIn (n : ℕ) (x : Fin (cnt n) × Disk n) : Σ n, Fin (cnt n) × Disk n := ⟨n, x⟩

lemma continuous_sigIn (n : ℕ) : Continuous (sigIn n) :=
  show Continuous (@Sigma.mk ℕ (fun n => Fin (cnt n) × Disk n) n) from continuous_sigmaMk

/-- L1: the fibre is the four-cell complex `S^5 ∪ e^6 ∪ e^11`. -/
theorem fib_finiteCW : Nonempty (FiniteCW Fib) := by
  have hT2 : T2Space Fib := inferInstance
  refine ⟨{
    hausdorff := hT2
    count := cnt
    eventuallyZero := ⟨12, fun n hn => if_neg (by omega)⟩
    cell := fun n _ d => cellAll n d
    cellEmbedding := fun n i =>
      cell_embedding (cellAll n) (continuous_cellAll n) (cell_sat (cnt_pos i))
    disjoint := ?_
    cover := ?_
    attaching := ?_
    weakTopology := ?_ }⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    apply hab
    have h1 := kind_cell (cnt_pos a.2) p.1 (int_norm p)
    have h2 := kind_cell (cnt_pos b.2) q.1 (int_norm q)
    have hq' : cellAll b.1 q.1 = cellAll a.1 p.1 := hq
    rw [hq', h1] at h2
    obtain ⟨n, i⟩ := a
    obtain ⟨m, j⟩ := b
    have hnm : n = m := h2
    subst hnm
    have hij : i = j := Fin.ext (by
      have := i.2
      have := j.2
      have := cnt_one (cnt_pos i)
      omega)
    rw [hij]
  · intro e
    obtain ⟨m, hm, q, hq⟩ := cover_all e
    exact ⟨m, cntFin hm, q, hq⟩
  · intro n i p
    obtain ⟨m, hmn, hm, q, hq⟩ := attach_all (cnt_pos i) p
    exact ⟨m, hmn, cntFin hm, q, hq⟩
  · have hcont : Continuous (fun z : Σ n, Fin (cnt n) × Disk n => cellAll z.1 z.2.2) :=
      continuous_sigma fun n => (continuous_cellAll n).comp continuous_snd
    have hsurj : Function.Surjective
        (fun z : Σ n, Fin (cnt n) × Disk n => cellAll z.1 z.2.2) := by
      intro e
      obtain ⟨m, hm, q, hq⟩ := cover_all e
      exact ⟨⟨m, cntFin hm, q.1⟩, hq⟩
    have hcl : IsClosedMap (fun z : Σ n, Fin (cnt n) × Disk n => cellAll z.1 z.2.2) := by
      intro C hC
      have hn : ∀ n, IsClosed ((fun x : Fin (cnt n) × Disk n => cellAll n x.2) ''
          (sigIn n ⁻¹' C)) := by
        intro n
        have hcomp : CompactSpace (Disk n) :=
          isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        exact ((continuous_cellAll n).comp continuous_snd).isClosedMap _
          (hC.preimage (continuous_sigIn n))
      have himg : (fun z : Σ n, Fin (cnt n) × Disk n => cellAll z.1 z.2.2) '' C =
          ⋃ n ∈ Finset.range 12, (fun x : Fin (cnt n) × Disk n => cellAll n x.2) ''
            (sigIn n ⁻¹' C) := by
        ext e
        simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Finset.mem_range,
          exists_prop]
        constructor
        · rintro ⟨⟨n, x⟩, hx, rfl⟩
          have h12 : n < 12 := by
            have := cnt_pos x.1
            omega
          exact ⟨n, h12, x, hx, rfl⟩
        · rintro ⟨n, -, x, hx, rfl⟩
          exact ⟨⟨n, x⟩, hx, rfl⟩
      rw [himg]
      exact isClosed_biUnion_finset fun n _ => hn n
    exact hcl.isQuotientMap hcont hsurj

/-- The bottom sphere of the fibre, parametrised by the boundary of the 6-cube:
`z ↦ (b0, z / |z|, 0, 0, 0)` with `z` padded by a zero seventh coordinate. -/
noncomputable def botSphere : C(Sphere 6, Fib) where
  toFun z := ⟨⟨(b0.1, ‖emb 6 z.1‖⁻¹ • emb 6 z.1, 0, 0, 0), bot_mem
    (by
      have hz : z.1 ≠ 0 := by
        intro h0
        have h1 := sphere_norm z
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      have hne : ‖emb 6 z.1‖ ≠ 0 := norm_ne_zero_iff.mpr (emb_ne_zero 6 (by norm_num) hz)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne])
    (by
      rw [PiLp.smul_apply, emb_high 6 z.1 6 (le_refl 6), smul_zero])⟩, Subtype.ext rfl⟩
  continuous_toFun := by
    have hemb : Continuous fun z : Sphere 6 => emb 6 z.1 :=
      (continuous_emb 6).comp continuous_subtype_val
    have hne : ∀ z : Sphere 6, ‖emb 6 z.1‖ ≠ 0 := by
      intro z
      have hz : z.1 ≠ 0 := by
        intro h0
        have h1 := sphere_norm z
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      exact norm_ne_zero_iff.mpr (emb_ne_zero 6 (by norm_num) hz)
    have hw : Continuous fun z : Sphere 6 => ‖emb 6 z.1‖⁻¹ • emb 6 z.1 :=
      (Continuous.inv₀ (continuous_norm.comp hemb) hne).smul hemb
    exact Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_const.prodMk (hw.prodMk (continuous_const.prodMk
        (continuous_const.prodMk continuous_const)))) _) _

end M401520

open OMA.S_mo_401520 MeasureTheory

namespace M401520

/-! ### Reduction of the fibre to its 6-skeleton, the mod 3 Moore space -/

/-- The inclusion of the 6-cube into `ℝ^11`, padded by zeros. -/
def padDisk : C(Disk 6, Fin 11 → ℝ) where
  toFun x i := if h : i.val < 6 then x.1 ⟨i.val, h⟩ else 0
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    by_cases h : i.val < 6
    · simp only [h, dite_true]
      exact (continuous_apply _).comp continuous_subtype_val
    · simp only [h, dite_false]
      exact continuous_const

lemma padDisk_apply (x : Disk 6) (j : Fin 6) (hj : j.val < 11) :
    padDisk x ⟨j.val, hj⟩ = x.1 j := by
  have h : (⟨j.val, hj⟩ : Fin 11).val < 6 := j.2
  show (if h : (⟨j.val, hj⟩ : Fin 11).val < 6 then x.1 ⟨_, h⟩ else 0) = x.1 j
  rw [dif_pos h]

lemma padDisk_inj : Function.Injective padDisk := by
  intro x x' h
  apply Subtype.ext
  funext j
  have hj : j.val < 11 := lt_trans j.2 (by norm_num)
  have h1 := congrFun h ⟨j.val, hj⟩
  rw [padDisk_apply, padDisk_apply] at h1
  exact h1

lemma padDisk_null : volume (Set.range padDisk) = 0 := by
  have hsub : Set.range padDisk ⊆ {v : Fin 11 → ℝ | v ⟨10, by norm_num⟩ = 0} := by
    rintro _ ⟨x, rfl⟩
    show (if h : (10 : ℕ) < 6 then x.1 ⟨10, h⟩ else 0) = 0
    rw [dif_neg (by norm_num)]
  refine measure_mono_null hsub ?_
  rw [volume_pi]
  exact Measure.pi_hyperplane _ _ 0

lemma norm_le_quarter (D : V) (h : ∀ i : Fin 7, |D i| ≤ 1 / 20) : ‖D‖ ≤ 1 / 4 := by
  have hsum : ‖D‖ ^ 2 ≤ 7 * (1 / 20 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin 7, (D i) ^ 2 ≤ ∑ i : Fin 7, (1 / 20 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            calc (D i) ^ 2 = |D i| ^ 2 := (sq_abs _).symm
              _ ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = 7 * (1 / 20 : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  nlinarith [norm_nonneg D]

/-- The centre of the 11-cell. -/
noncomputable def cstar : V × V × V × V × V := Phi b0.1 (-x0) 0

lemma hgt_cstar : hgt cstar = 1 := by
  have h : hgt (Phi b0.1 (-x0) (0 : V)) = 1 - ‖(0 : V)‖ ^ 2 :=
    hgt_Phi (by rw [norm_neg]; exact x0_norm) (by rw [norm_zero]; exact zero_le_one)
  rw [norm_zero] at h
  show hgt (Phi b0.1 (-x0) (0 : V)) = 1
  rw [h]
  norm_num

/-- A 6-disk in the fibre can be moved off the centre of the 11-cell without changing it near
the bottom sphere: the pair of coordinates `(x, u)` has eleven degrees of freedom. -/
lemma perturb11 (φ : C(Disk 6, E)) (hφ : ∀ k, (φ k).1.1 = b0.1) :
    ∃ ψ : C(Disk 6, E), (∀ k, (ψ k).1.1 = b0.1) ∧
      (∀ k, hgt (φ k).1 ≤ 1 / 2 → ψ k = φ k) ∧ ∀ k, (ψ k).1 ≠ cstar := by
  haveI : CompactSpace (Disk 6) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hec : Continuous fun k : Disk 6 => (φ k).1 := continuous_subtype_val.comp φ.continuous
  have e3c : Continuous fun k : Disk 6 => (φ k).1.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hec))
  have e4c : Continuous fun k : Disk 6 => (φ k).1.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hec)))
  let s : Disk 6 → ℝ := fun k => hgt (φ k).1
  have hsc : Continuous s := e3c.norm
  let m : Disk 6 → ℝ := fun k => max (s k) (1 / 2)
  have hmpos : ∀ k, 0 < m k := fun k => lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hmc : Continuous m := hsc.max continuous_const
  let X : Disk 6 → V := fun k => (m k)⁻¹ • (φ k).1.2.2.1
  let U : Disk 6 → V := fun k => (m k)⁻¹ • (φ k).1.2.2.2.1
  have hXc : Continuous X := (hmc.inv₀ fun k => (hmpos k).ne').smul e3c
  have hUc : Continuous U := (hmc.inv₀ fun k => (hmpos k).ne').smul e4c
  have hst : ∀ k, ∃ x u : V, ‖x‖ = 1 ∧ ‖u‖ ≤ 1 ∧ x 6 = 0 ∧ u 6 = 0 ∧ (φ k).1 = Phi b0.1 x u ∧
      s k = 1 - ‖u‖ ^ 2 ∧ U k 6 = 0 ∧ X k 6 = 0 ∧ (1 / 2 ≤ s k → X k = x ∧ U k = u) := by
    intro k
    obtain ⟨x, u, hx, hu, hx6, hu6, he⟩ := E_decomp (φ k) (hφ k)
    have hs : s k = 1 - ‖u‖ ^ 2 := by
      show hgt (φ k).1 = _
      rw [he, hgt_Phi hx hu]
    have h3 : (φ k).1.2.2.1 = (1 - ‖u‖ ^ 2) • x := by rw [he]; rfl
    have h4 : (φ k).1.2.2.2.1 = (1 - ‖u‖ ^ 2) • u := by rw [he]; rfl
    refine ⟨x, u, hx, hu, hx6, hu6, he, hs, ?_, ?_, ?_⟩
    · show ((m k)⁻¹ • (φ k).1.2.2.2.1) 6 = 0
      rw [h4, PiLp.smul_apply, PiLp.smul_apply, hu6, smul_zero, smul_zero]
    · show ((m k)⁻¹ • (φ k).1.2.2.1) 6 = 0
      rw [h3, PiLp.smul_apply, PiLp.smul_apply, hx6, smul_zero, smul_zero]
    · intro hk
      have hmk : m k = 1 - ‖u‖ ^ 2 := by
        show max (s k) (1 / 2) = _
        rw [max_eq_left hk, hs]
      have hne : (1 - ‖u‖ ^ 2) ≠ 0 := by
        rw [← hs]
        linarith
      constructor
      · show (m k)⁻¹ • (φ k).1.2.2.1 = x
        rw [h3, hmk, smul_smul, inv_mul_cancel₀ hne, one_smul]
      · show (m k)⁻¹ • (φ k).1.2.2.2.1 = u
        rw [h4, hmk, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hXcoord : ∀ i : Fin 7, Continuous fun k : Disk 6 => X k i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hXc
  have hUcoord : ∀ i : Fin 7, Continuous fun k : Disk 6 => U k i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hUc
  let f : C(Disk 6, Fin 11 → ℝ) :=
    ⟨fun k j => if h : j.val < 5 then X k ⟨j.val, by omega⟩
        else U k ⟨j.val - 5, by have := j.2; omega⟩,
      continuous_pi fun j => by
        by_cases h : j.val < 5
        · simp only [h, dite_true]
          exact hXcoord _
        · simp only [h, dite_false]
          exact hUcoord _⟩
  obtain ⟨g, hgf, hg0⟩ := push_off padDisk padDisk_inj padDisk_null f
    (by norm_num : (0 : ℝ) < 1 / 20)
  have hgfj : ∀ k (j : Fin 11), |g k j - f k j| ≤ 1 / 20 := by
    intro k j
    have h1 := norm_le_pi_norm (g k - f k) j
    rw [Real.norm_eq_abs] at h1
    exact (lt_of_le_of_lt h1 (hgf k)).le
  let Dx : Disk 6 → V := fun k =>
    WithLp.toLp 2 (fun i : Fin 7 => if h : i.val < 5 then g k ⟨i.val, by omega⟩ - X k i else 0)
  let Du : Disk 6 → V := fun k =>
    WithLp.toLp 2 (fun i : Fin 7 => if h : i.val < 6 then g k ⟨i.val + 5, by omega⟩ - U k i else 0)
  have hDxi : ∀ k (i : Fin 7),
      Dx k i = if h : i.val < 5 then g k ⟨i.val, by omega⟩ - X k i else 0 := fun k i => rfl
  have hDui : ∀ k (i : Fin 7),
      Du k i = if h : i.val < 6 then g k ⟨i.val + 5, by omega⟩ - U k i else 0 := fun k i => rfl
  have hDxc : Continuous Dx := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases h : i.val < 5
    · simp only [h, dite_true]
      exact ((continuous_apply _).comp g.continuous).sub (hXcoord i)
    · simp only [h, dite_false]
      exact continuous_const
  have hDuc : Continuous Du := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    by_cases h : i.val < 6
    · simp only [h, dite_true]
      exact ((continuous_apply _).comp g.continuous).sub (hUcoord i)
    · simp only [h, dite_false]
      exact continuous_const
  have hfx : ∀ k (i : Fin 7) (h : i.val < 5), f k ⟨i.val, by omega⟩ = X k i := by
    intro k i h
    show (if h' : i.val < 5 then X k ⟨i.val, by omega⟩ else U k ⟨i.val - 5, by omega⟩) = X k i
    rw [dif_pos h]
  have hfu : ∀ k (i : Fin 7) (h : i.val < 6), f k ⟨i.val + 5, by omega⟩ = U k i := by
    intro k i h
    show (if h' : i.val + 5 < 5 then X k ⟨i.val + 5, by omega⟩
      else U k ⟨i.val + 5 - 5, by omega⟩) = U k i
    rw [dif_neg (by omega)]
    exact congrArg (fun t : Fin 7 => U k t)
      (Fin.ext (show i.val + 5 - 5 = i.val by omega))
  have hDxn : ∀ k, ‖Dx k‖ ≤ 1 / 4 := by
    intro k
    apply norm_le_quarter
    intro i
    rw [hDxi]
    split_ifs with h
    · rw [← hfx k i h]
      exact hgfj k _
    · rw [abs_zero]
      norm_num
  have hDun : ∀ k, ‖Du k‖ ≤ 1 / 4 := by
    intro k
    apply norm_le_quarter
    intro i
    rw [hDui]
    split_ifs with h
    · rw [← hfu k i h]
      exact hgfj k _
    · rw [abs_zero]
      norm_num
  have hDx6 : ∀ k, Dx k 6 = 0 := fun k => by
    rw [hDxi, dif_neg (by decide)]
  have hDu6 : ∀ k, Du k 6 = 0 := fun k => by
    rw [hDui, dif_neg (by decide)]
  let θ : Disk 6 → ℝ := fun k => max 0 (min 1 (4 * s k - 2))
  have hθc : Continuous θ :=
    continuous_const.max (continuous_const.min ((continuous_const.mul hsc).sub continuous_const))
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => le_max_left _ _
  have hθ1 : ∀ k, θ k ≤ 1 := fun k => max_le zero_le_one (min_le_left _ _)
  let x2 : Disk 6 → V := fun k => X k + θ k • Dx k
  let nx : Disk 6 → ℝ := fun k => max ‖x2 k‖ (1 / 2)
  let x' : Disk 6 → V := fun k => (nx k)⁻¹ • x2 k
  let u' : Disk 6 → V := fun k => U k + θ k • Du k
  have hx2c : Continuous x2 := hXc.add (hθc.smul hDxc)
  have hnxpos : ∀ k, 0 < nx k := fun k => lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hnxc : Continuous nx := hx2c.norm.max continuous_const
  have hx'c : Continuous x' := (hnxc.inv₀ fun k => (hnxpos k).ne').smul hx2c
  have hu'c : Continuous u' := hUc.add (hθc.smul hDuc)
  have hkey : ∀ k, 1 / 2 ≤ s k → ∃ x u : V, ‖x‖ = 1 ∧ ‖u‖ ≤ 1 ∧ (φ k).1 = Phi b0.1 x u ∧
      s k = 1 - ‖u‖ ^ 2 ∧ X k = x ∧ U k = u ∧ ‖x' k‖ = 1 ∧ x' k 6 = 0 ∧ ‖u' k‖ ≤ 1 ∧
      u' k 6 = 0 ∧ nx k = ‖x2 k‖ := by
    intro k hk
    obtain ⟨x, u, hx, hu, hx6, hu6, he, hs, hU6, hX6, hXU⟩ := hst k
    obtain ⟨hXx, hUu⟩ := hXU hk
    have hθD : ‖θ k • Dx k‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 k)]
      calc θ k * ‖Dx k‖ ≤ 1 * (1 / 4) := mul_le_mul (hθ1 k) (hDxn k) (norm_nonneg _) zero_le_one
        _ = 1 / 4 := one_mul _
    have hθDu : ‖θ k • Du k‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 k)]
      calc θ k * ‖Du k‖ ≤ 1 * (1 / 4) := mul_le_mul (hθ1 k) (hDun k) (norm_nonneg _) zero_le_one
        _ = 1 / 4 := one_mul _
    have hx2low : 3 / 4 ≤ ‖x2 k‖ := by
      have h1 : x = x2 k - θ k • Dx k := by
        show x = X k + θ k • Dx k - θ k • Dx k
        rw [add_sub_cancel_right, hXx]
      have h2 : ‖x‖ ≤ ‖x2 k‖ + ‖θ k • Dx k‖ := by
        rw [h1]
        exact norm_sub_le _ _
      linarith
    have hnx : nx k = ‖x2 k‖ := max_eq_left (by linarith)
    have hx2pos : 0 < ‖x2 k‖ := by linarith
    refine ⟨x, u, hx, hu, he, hs, hXx, hUu, ?_, ?_, ?_, ?_, hnx⟩
    · show ‖(nx k)⁻¹ • x2 k‖ = 1
      rw [hnx, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx2pos.ne']
    · show ((nx k)⁻¹ • (X k + θ k • Dx k)) 6 = 0
      rw [PiLp.smul_apply, PiLp.add_apply, hX6, PiLp.smul_apply, hDx6, smul_zero, add_zero,
        smul_zero]
    · have hun : ‖u‖ ≤ 3 / 4 := by
        have h2 : ‖u‖ ^ 2 ≤ 1 / 2 := by linarith
        nlinarith [norm_nonneg u]
      calc ‖u' k‖ ≤ ‖U k‖ + ‖θ k • Du k‖ := norm_add_le _ _
        _ ≤ 3 / 4 + 1 / 4 := by
            rw [hUu]
            exact add_le_add hun hθDu
        _ = 1 := by norm_num
    · show (U k + θ k • Du k) 6 = 0
      rw [PiLp.add_apply, hU6, PiLp.smul_apply, hDu6, smul_zero, add_zero]
  let Hraw : Disk 6 → V × V × V × V × V := fun k =>
    if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (x' k) (u' k)
  have hmem : ∀ k, Hraw k ∈ ESet := by
    intro k
    show (if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (x' k) (u' k)) ∈ ESet
    split_ifs with h
    · exact (φ k).2
    · obtain ⟨x, u, hx, hu, he, hs, hXx, hUu, h1, h2, h3, h4, hnx⟩ := hkey k (not_le.mp h).le
      exact Phi_mem b0_norm h1 h3 (by rw [b0_inner]; exact h2) (by rw [b0_inner]; exact h4)
  have hcont : Continuous Hraw := by
    refine Continuous.if_le hec (continuous_Phi continuous_const hx'c hu'c) hsc continuous_const ?_
    intro k hk
    have hk' : s k = 1 / 2 := hk
    show (φ k).1 = Phi b0.1 (x' k) (u' k)
    obtain ⟨x, u, hx, hu, he, hs, hXx, hUu, h1, h2, h3, h4, hnx⟩ := hkey k hk'.ge
    have hθ : θ k = 0 := by
      show max 0 (min 1 (4 * s k - 2)) = 0
      rw [hk']
      norm_num
    have hx2 : x2 k = x := by
      show X k + θ k • Dx k = x
      rw [hθ, zero_smul, add_zero, hXx]
    have hxe : x' k = x := by
      show (nx k)⁻¹ • x2 k = x
      rw [hnx, hx2, hx, inv_one, one_smul]
    have hue : u' k = u := by
      show U k + θ k • Du k = u
      rw [hθ, zero_smul, add_zero, hUu]
    rw [he, hxe, hue]
  refine ⟨⟨fun k => ⟨Hraw k, hmem k⟩, hcont.subtype_mk _⟩, ?_, ?_, ?_⟩
  · intro k
    show (if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (x' k) (u' k)).1 = b0.1
    split_ifs with h
    · exact hφ k
    · rfl
  · intro k hk
    apply Subtype.ext
    show (if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (x' k) (u' k)) = (φ k).1
    rw [if_pos hk]
  · intro k hk
    have hk' : (if s k ≤ 1 / 2 then (φ k).1 else Phi b0.1 (x' k) (u' k)) = cstar := hk
    by_cases h : s k ≤ 1 / 2
    · rw [if_pos h] at hk'
      have h1 : s k = 1 := by
        show hgt (φ k).1 = 1
        rw [hk', hgt_cstar]
      linarith
    · rw [if_neg h] at hk'
      have hz : 1 / 2 ≤ s k := (not_le.mp h).le
      obtain ⟨x, u, hx, hu, he, hs, hXx, hUu, h1, h2, h3, h4, hnx⟩ := hkey k hz
      have hP : Phi b0.1 (-x0) 0 = Phi b0.1 (x' k) (u' k) := hk'.symm
      obtain ⟨hxe, hue⟩ := Phi_inj (by rw [norm_neg]; exact x0_norm) h1
        (by rw [norm_zero]; exact one_pos) h3 hP
      have hu'eq : u + θ k • Du k = 0 := by
        have h5 : u' k = u + θ k • Du k := by
          show U k + θ k • Du k = _
          rw [hUu]
        rw [← h5, ← hue]
      by_cases h34 : 3 / 4 ≤ s k
      · have hθ : θ k = 1 := by
          show max 0 (min 1 (4 * s k - 2)) = 1
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [hθ, one_smul] at hu'eq
        have hgu : ∀ i : Fin 7, ∀ h : i.val < 6, g k ⟨i.val + 5, by omega⟩ = 0 := by
          intro i h
          have h6 : (u + Du k) i = 0 := by
            rw [hu'eq]
            rfl
          rw [PiLp.add_apply, hDui, dif_pos h, hUu] at h6
          linarith
        have hx2 : x2 k = (-‖x2 k‖) • x0 := by
          have h7 : x' k = (nx k)⁻¹ • x2 k := rfl
          have hpos : 0 < ‖x2 k‖ := by
            rw [← hnx]
            exact hnxpos k
          rw [hnx] at h7
          have h8 : x2 k = ‖x2 k‖ • x' k := by
            rw [h7, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
          rw [← hxe] at h8
          rw [neg_smul, ← smul_neg]
          exact h8
        have hgx : ∀ i : Fin 7, ∀ h : i.val < 5, g k ⟨i.val, by omega⟩ = 0 := by
          intro i h
          have h6 : x2 k i = 0 := by
            rw [hx2, PiLp.smul_apply, x0_apply, if_neg (by omega), smul_zero]
          have h7 : x2 k i = X k i + θ k * Dx k i := rfl
          rw [h7, hθ, one_mul, hDxi, dif_pos h] at h6
          linarith
        apply hg0 k
        funext j
        by_cases hj : j.val < 5
        · exact hgx ⟨j.val, by omega⟩ hj
        · have hj2 : j.val - 5 < 6 := by
            have := j.2
            omega
          have h9 := hgu ⟨j.val - 5, by omega⟩ hj2
          have h10 : (⟨j.val - 5 + 5, by omega⟩ : Fin 11) = j :=
            Fin.ext (Nat.sub_add_cancel (not_lt.mp hj))
          rw [h10] at h9
          exact h9
      · have hun : 1 / 2 < ‖u‖ := by
          have h2' : 1 / 4 < ‖u‖ ^ 2 := by linarith
          nlinarith [norm_nonneg u]
        have hu_eq : u = -(θ k • Du k) := eq_neg_of_add_eq_zero_left hu'eq
        have h7 : ‖u‖ ≤ 1 / 4 := by
          rw [hu_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 k)]
          calc θ k * ‖Du k‖ ≤ 1 * (1 / 4) :=
                mul_le_mul (hθ1 k) (hDun k) (norm_nonneg _) zero_le_one
            _ = 1 / 4 := one_mul _
        linarith

/-! ### The radial retraction of the punctured fibre onto the 6-skeleton -/

lemma continuous_cell11 : Continuous fun q : Disk 5 × Disk 6 => cell11 q.1 q.2 := by
  have h5 : Continuous fun q : Disk 5 × Disk 6 => g5 q.1.1 :=
    continuous_g5.comp (continuous_subtype_val.comp continuous_fst)
  have h6 : Continuous fun q : Disk 5 × Disk 6 => c6 q.2.1 := continuous_c6D.comp continuous_snd
  unfold cell11
  exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_Phi continuous_const h5 h6) _) _

/-- The closed 11-cell covers the whole fibre. -/
noncomputable def Qmap : C(Disk 5 × Disk 6, Fib) :=
  ⟨fun q => cell11 q.1 q.2, continuous_cell11⟩

lemma Qmap_surj : Function.Surjective Qmap := by
  intro e
  obtain ⟨x, u, hx, hu, hx6, hu6, he⟩ := E_decomp e.1 (congrArg Subtype.val e.2)
  obtain ⟨hc, hle, -⟩ := c6_c6inv hu hu6
  have h6d : c6inv u ∈ Metric.closedBall (0 : Coord 6) 1 := mem_closedBall_zero_iff.mpr hle
  have ha : ∃ a : Disk 5, g5 a.1 = x := by
    by_cases hxx : x = x0
    · have h1 : ‖(fun _ : Fin 5 => (1 : ℝ))‖ = 1 := by
        rw [pi_norm_const, norm_one]
      refine ⟨⟨fun _ => 1, mem_closedBall_zero_iff.mpr h1.le⟩, ?_⟩
      rw [hxx]
      exact g5_bdry h1
    · obtain ⟨a, ha, hga⟩ := g5_surj hx hx6 hxx
      exact ⟨⟨a, mem_closedBall_zero_iff.mpr ha.le⟩, hga⟩
  obtain ⟨a, hga⟩ := ha
  refine ⟨(a, ⟨c6inv u, h6d⟩), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  show Phi b0.1 (g5 a.1) (c6 (c6inv u)) = e.1.1
  rw [hga, hc, he]

lemma Qmap_quot : Topology.IsQuotientMap Qmap := by
  haveI : CompactSpace (Disk 5) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  haveI : CompactSpace (Disk 6) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact Qmap.continuous.isClosedMap.isQuotientMap Qmap.continuous Qmap_surj

/-- The sup norm on the product of the two cubes. -/
noncomputable def Mx (q : Disk 5 × Disk 6) : ℝ := max ‖q.1.1‖ ‖q.2.1‖

lemma Mx_one_of (r : Disk 5 × Disk 6) (hr : ‖r.1.1‖ = 1 ∨ ‖r.2.1‖ = 1) : Mx r = 1 := by
  unfold Mx
  rcases hr with hr | hr
  · rw [hr]
    exact max_eq_left (disk_norm r.2)
  · rw [hr]
    exact max_eq_right (disk_norm r.1)

lemma Mx_lt_of (r : Disk 5 × Disk 6) (hr : Mx r ≠ 1) : ‖r.1.1‖ < 1 ∧ ‖r.2.1‖ < 1 := by
  constructor
  · by_contra hcon
    exact hr (Mx_one_of r (Or.inl (le_antisymm (disk_norm r.1) (not_lt.mp hcon))))
  · by_contra hcon
    exact hr (Mx_one_of r (Or.inr (le_antisymm (disk_norm r.2) (not_lt.mp hcon))))

/-- The closed 11-cell is injective away from the boundary of the cube. -/
lemma Qmap_sat {q q' : Disk 5 × Disk 6} (h : Qmap q = Qmap q') :
    q = q' ∨ (Mx q = 1 ∧ Mx q' = 1) := by
  have hP : Phi b0.1 (g5 q.1.1) (c6 q.2.1) = Phi b0.1 (g5 q'.1.1) (c6 q'.2.1) :=
    congrArg (fun e : Fib => e.1.1) h
  have main : ∀ r r' : Disk 5 × Disk 6,
      Phi b0.1 (g5 r.1.1) (c6 r.2.1) = Phi b0.1 (g5 r'.1.1) (c6 r'.2.1) →
      ‖r.2.1‖ < 1 → ‖r.1.1‖ < 1 → r = r' := by
    intro r r' hrr hc ha
    obtain ⟨hg, hcc⟩ := Phi_inj (g5_norm _) (g5_norm _) (c6_norm_lt hc)
      (c6_norm_le (disk_norm r'.2)) hrr
    have h2 : r.2 = r'.2 := by
      apply Subtype.ext
      rw [← c6inv_c6 (disk_norm r.2), ← c6inv_c6 (disk_norm r'.2), hcc]
    have h1 : r.1 = r'.1 := Subtype.ext (g5_inj ha (disk_norm r'.1) hg)
    exact Prod.ext h1 h2
  by_cases h1 : Mx q = 1
  · by_cases h2 : Mx q' = 1
    · exact Or.inr ⟨h1, h2⟩
    · left
      obtain ⟨ha', hc'⟩ := Mx_lt_of q' h2
      exact (main q' q hP.symm hc' ha').symm
  · left
    obtain ⟨ha, hc⟩ := Mx_lt_of q h1
    exact main q q' hP hc ha

lemma g5_zero : g5 (0 : Fin 5 → ℝ) = -x0 := by
  unfold g5 N5 D5
  rw [emb_zero]
  simp

lemma c6_zero : c6 (0 : Fin 6 → ℝ) = 0 := by
  unfold c6
  rw [emb_zero, smul_zero]

/-- The fibre without the centre of the 11-cell. -/
def Sset : Set Fib := {e | e.1.1 ≠ cstar}

lemma Sset_open : IsOpen Sset :=
  isOpen_ne.preimage (continuous_subtype_val.comp continuous_subtype_val)

lemma Mx_pos (q : Disk 5 × Disk 6) (hq : Qmap q ∈ Sset) : 0 < Mx q := by
  by_contra hcon
  have h0 : Mx q ≤ 0 := not_lt.mp hcon
  have h1 : ‖q.1.1‖ ≤ 0 := le_trans (le_max_left _ _) h0
  have h2 : ‖q.2.1‖ ≤ 0 := le_trans (le_max_right _ _) h0
  have h1' : q.1.1 = 0 := norm_le_zero_iff.mp h1
  have h2' : q.2.1 = 0 := norm_le_zero_iff.mp h2
  have hq' : (Qmap q).1.1 ≠ cstar := hq
  apply hq'
  show Phi b0.1 (g5 q.1.1) (c6 q.2.1) = cstar
  rw [h1', h2', g5_zero, c6_zero]
  rfl

lemma scale_mem {n : ℕ} (v : Fin n → ℝ) {M : ℝ} (hM : 0 < M) (hv : ‖v‖ ≤ M) :
    M⁻¹ • v ∈ Metric.closedBall (0 : Coord n) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM),
    inv_mul_le_iff₀ hM, mul_one]
  exact hv

lemma Mx_ge1 (q : Disk 5 × Disk 6) : ‖q.1.1‖ ≤ Mx q := le_max_left _ _

lemma Mx_ge2 (q : Disk 5 × Disk 6) : ‖q.2.1‖ ≤ Mx q := le_max_right _ _

/-- The domain of the radial projection: the 11-cube without its centre. -/
abbrev PDom : Type := (Qmap ⁻¹' Sset : Set (Disk 5 × Disk 6))

/-- Radial projection of the punctured 11-cube onto its boundary. -/
noncomputable def radPt (q : PDom) : Disk 5 × Disk 6 :=
  (⟨(Mx q.1)⁻¹ • q.1.1.1, scale_mem q.1.1.1 (Mx_pos q.1 q.2) (Mx_ge1 q.1)⟩,
    ⟨(Mx q.1)⁻¹ • q.1.2.1, scale_mem q.1.2.1 (Mx_pos q.1 q.2) (Mx_ge2 q.1)⟩)

lemma radPt_fst (q : PDom) : (radPt q).1.1 = (Mx q.1)⁻¹ • q.1.1.1 := rfl

lemma radPt_snd (q : PDom) : (radPt q).2.1 = (Mx q.1)⁻¹ • q.1.2.1 := rfl

lemma continuous_radPt : Continuous radPt := by
  have ha : Continuous fun q : PDom => q.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hc : Continuous fun q : PDom => q.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hM : Continuous fun q : PDom => Mx q.1 := by
    show Continuous fun q : PDom => max ‖q.1.1.1‖ ‖q.1.2.1‖
    exact ha.norm.max hc.norm
  have hinv : Continuous fun q : PDom => (Mx q.1)⁻¹ :=
    hM.inv₀ fun q => (Mx_pos q.1 q.2).ne'
  have h1v : Continuous fun q : PDom => (radPt q).1.1 := hinv.smul ha
  have h2v : Continuous fun q : PDom => (radPt q).2.1 := hinv.smul hc
  have h1 : Continuous fun q : PDom => (radPt q).1 := continuous_induced_rng.mpr h1v
  have h2 : Continuous fun q : PDom => (radPt q).2 := continuous_induced_rng.mpr h2v
  exact h1.prodMk h2

/-- Radial projection followed by the cell map. -/
noncomputable def radMap : C(PDom, Fib) :=
  ⟨fun q => Qmap (radPt q), Qmap.continuous.comp continuous_radPt⟩

lemma rad_of_one (q : PDom) (h : Mx q.1 = 1) : radMap q = Qmap q.1 := by
  have hq : radPt q = q.1 := by
    apply Prod.ext
    · apply Subtype.ext
      rw [radPt_fst, h, inv_one, one_smul]
    · apply Subtype.ext
      rw [radPt_snd, h, inv_one, one_smul]
  show Qmap (radPt q) = Qmap q.1
  rw [hq]

/-- The 6-skeleton of the fibre: the bottom sphere and the 6-disk over the pole `x0`. -/
def X6set : Set Fib := {e | e.1.1.2.2.1 = hgt e.1.1 • x0}

lemma cell11_mem (a : Disk 5) (c : Disk 6) (h : ‖a.1‖ = 1 ∨ ‖c.1‖ = 1) :
    cell11 a c ∈ X6set := by
  show (1 - ‖c6 c.1‖ ^ 2) • g5 a.1 = hgt (Phi b0.1 (g5 a.1) (c6 c.1)) • x0
  rw [hgt_Phi (g5_norm a.1) (c6_norm_le (disk_norm c))]
  rcases h with h | h
  · rw [g5_bdry h]
  · rw [c6_norm_one h]
    simp

lemma rad_mem (q : PDom) : radMap q ∈ X6set := by
  have hM := Mx_pos q.1 q.2
  show cell11 (radPt q).1 (radPt q).2 ∈ X6set
  apply cell11_mem
  rcases max_choice ‖q.1.1.1‖ ‖q.1.2.1‖ with h | h
  · left
    have hval : ‖q.1.1.1‖ = Mx q.1 := h.symm
    rw [radPt_fst, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), hval,
      inv_mul_cancel₀ hM.ne']
  · right
    have hval : ‖q.1.2.1‖ = Mx q.1 := h.symm
    rw [radPt_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM), hval,
      inv_mul_cancel₀ hM.ne']

/-- The cell map over the punctured fibre. -/
noncomputable def QS : C(PDom, Sset) :=
  ⟨Sset.restrictPreimage Qmap, Qmap.continuous.restrictPreimage⟩

lemma QS_quot : Topology.IsQuotientMap QS := Qmap_quot.restrictPreimage_isOpen Sset_open

lemma rad_factors : Function.FactorsThrough radMap QS := by
  intro q q' h
  have h' : Qmap q.1 = Qmap q'.1 := congrArg Subtype.val h
  rcases Qmap_sat h' with heq | ⟨h1, h2⟩
  · have hqq : q = q' := Subtype.ext heq
    rw [hqq]
  · rw [rad_of_one q h1, rad_of_one q' h2]
    exact h'

/-- The retraction of the punctured fibre onto the 6-skeleton. -/
noncomputable def retr : C(Sset, Fib) := QS_quot.lift radMap rad_factors

lemma retr_QS (q : PDom) : retr (QS q) = radMap q :=
  congrArg (fun G : C(PDom, Fib) => G q) (QS_quot.lift_comp radMap rad_factors)

lemma retr_mem (e : Sset) : retr e ∈ X6set := by
  obtain ⟨q, rfl⟩ := QS_quot.surjective e
  rw [retr_QS]
  exact rad_mem q

lemma retr_bot (e : Sset) (h : hgt e.1.1.1 = 0) : retr e = e.1 := by
  obtain ⟨q, rfl⟩ := QS_quot.surjective e
  rw [retr_QS]
  have hc : ‖q.1.2.1‖ = 1 := by
    by_contra hne
    have hlt : ‖q.1.2.1‖ < 1 := lt_of_le_of_ne (disk_norm q.1.2) hne
    have h1 : hgt (Phi b0.1 (g5 q.1.1.1) (c6 q.1.2.1)) = 0 := h
    rw [hgt_Phi (g5_norm _) (c6_norm_le (disk_norm q.1.2))] at h1
    have h2 := c6_norm_lt hlt
    nlinarith [norm_nonneg (c6 q.1.2.1)]
  exact rad_of_one q (Mx_one_of q.1 (Or.inr hc))

lemma hgt_botSphere (z : Sphere 6) : hgt (botSphere z).1.1 = 0 := by
  show ‖(0 : V)‖ = 0
  exact norm_zero

/-- A 6-disk in the fibre bounding the bottom sphere can be moved into the 6-skeleton. -/
lemma into_X6 (N : C(Disk 6, Fib)) (hN : ∀ z, N (bdry z) = botSphere z) :
    ∃ N' : C(Disk 6, Fib), (∀ z, N' (bdry z) = botSphere z) ∧ ∀ k, N' k ∈ X6set := by
  let φ : C(Disk 6, E) := ⟨fun k => (N k).1, continuous_subtype_val.comp N.continuous⟩
  have hφ : ∀ k, (φ k).1.1 = b0.1 := fun k => congrArg Subtype.val (N k).2
  obtain ⟨ψ, hψb, hψe, hψc⟩ := perturb11 φ hφ
  let ψS : C(Disk 6, Sset) :=
    ⟨fun k => ⟨toFib ψ hψb k, hψc k⟩, Continuous.subtype_mk (toFib ψ hψb).continuous _⟩
  refine ⟨retr.comp ψS, fun z => ?_, fun k => retr_mem _⟩
  have hφz : φ (bdry z) = (botSphere z).1 := congrArg Subtype.val (hN z)
  have h1 : hgt (φ (bdry z)).1 ≤ 1 / 2 := by
    rw [hφz, hgt_botSphere]
    norm_num
  have h2 : ψ (bdry z) = (botSphere z).1 := by rw [hψe _ h1, hφz]
  have h3 : (ψS (bdry z)).1 = botSphere z := Subtype.ext h2
  show retr (ψS (bdry z)) = botSphere z
  rw [retr_bot _ (by rw [h3]; exact hgt_botSphere z), h3]

end M401520

open OMA.S_mo_401520

namespace M401520

/-! ### The Moore space `X6` and what its homology needs -/

/-- The 6-skeleton of the fibre as a space: `S^5` with one 6-cell attached by the map
`u ↦ F x0 u` of degree 3 (the mod 3 Moore space). -/
abbrev X6 : Type := {e : Fib // e ∈ X6set}

lemma botSphere_mem (z : Sphere 6) : botSphere z ∈ X6set := by
  show (0 : V) = hgt (botSphere z).1.1 • x0
  rw [hgt_botSphere, zero_smul]

/-- The bottom sphere as a map into the 6-skeleton. -/
noncomputable def botSphere6 : C(Sphere 6, X6) :=
  ⟨fun z => ⟨botSphere z, botSphere_mem z⟩, Continuous.subtype_mk botSphere.continuous _⟩

/-- The round bottom sphere: unit vectors of `V` with last coordinate zero. -/
abbrev SB : Type := {w : V // ‖w‖ = 1 ∧ w 6 = 0}

/-- The attaching map of the 6-cell: the polar angle about `x0` is tripled. -/
noncomputable def tripleB : C(SB, SB) where
  toFun w := ⟨F x0 w.1, F_norm x0_norm w.2.1, F_six x0_six w.2.2⟩
  continuous_toFun := by
    have h : Continuous fun w : SB => (Phi b0.1 x0 w.1).2.1 :=
      continuous_fst.comp (continuous_snd.comp
        (continuous_Phi continuous_const continuous_const continuous_subtype_val))
    exact Continuous.subtype_mk h _

/-- The underlying point of `V^5`. -/
def raw6 (e : X6) : V × V × V × V × V := e.1.1.1

lemma continuous_raw6 : Continuous raw6 :=
  continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)

lemma raw6_decomp (e : X6) :
    ∃ x u : V, ‖x‖ = 1 ∧ ‖u‖ ≤ 1 ∧ x 6 = 0 ∧ u 6 = 0 ∧ raw6 e = Phi b0.1 x u :=
  E_decomp e.1.1 (congrArg Subtype.val e.1.2)

lemma mu_zero (u : V) : mu 0 (1 - ‖u‖ ^ 2) = ‖u‖⁻¹ := by
  unfold mu
  rw [zero_mul, sub_zero, sub_sub_cancel, one_div, ← inv_pow,
    Real.sqrt_sq (inv_nonneg.mpr (norm_nonneg u))]

/-- The radial deformation at time zero sends `Phi b x u` to the bottom point `F x (u/|u|)`. -/
lemma Rad_zero_Phi {b x u : V} (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1) (hu0 : u ≠ 0) :
    Rad 0 (Phi b x u) = (b, F x (‖u‖⁻¹ • u), 0, 0, 0) ∧ ‖‖u‖⁻¹ • u‖ = 1 := by
  obtain ⟨h1, -⟩ := Rad_Phi (b := b) hx hu hu0 (σ := 0) le_rfl zero_le_one
  have hn : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]
  rw [mu_zero] at h1
  rw [h1, Phi_unit b x hn]
  exact ⟨rfl, hn⟩

/-- The two open sets of the cover of `X6`: away from the centre of the cell, and the open
cell. -/
def A6 : Set X6 := {e | hgt (raw6 e) < 1}

def B6 : Set X6 := {e | 0 < hgt (raw6 e)}

lemma continuous_hgt6 : Continuous fun e : X6 => hgt (raw6 e) := by
  show Continuous fun e : X6 => ‖(raw6 e).2.2.1‖
  exact (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_raw6))).norm

lemma A6_open : IsOpen A6 := isOpen_lt continuous_hgt6 continuous_const

lemma B6_open : IsOpen B6 := isOpen_lt continuous_const continuous_hgt6

lemma A6_union : A6 ∪ B6 = Set.univ := by
  ext e
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : hgt (raw6 e) < 1
  · exact Or.inl h
  · right
    show 0 < hgt (raw6 e)
    linarith [not_lt.mp h]

lemma rad0_mem (e : X6) (h : hgt (raw6 e) < 1) :
    ‖(Rad 0 (raw6 e)).2.1‖ = 1 ∧ (Rad 0 (raw6 e)).2.1 6 = 0 := by
  obtain ⟨x, u, hx, hu, hx6, hu6, he⟩ := raw6_decomp e
  rw [he, hgt_Phi hx hu] at h
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨h1, h2⟩ := Rad_zero_Phi (b := b0.1) hx hu hu0
  rw [he, h1]
  exact ⟨F_norm hx h2, F_six hx6 (by rw [PiLp.smul_apply, hu6, smul_zero])⟩

/-- The retraction of `X6` minus the centre of the cell onto the bottom sphere. -/
noncomputable def rA : C(A6, SB) where
  toFun e := ⟨(Rad 0 (raw6 e.1)).2.1, rad0_mem e.1 e.2⟩
  continuous_toFun := by
    have h : Continuous fun e : A6 => Rad 0 (raw6 e.1) :=
      continuous_Rad (σ := fun _ : A6 => (0 : ℝ)) continuous_const
        (continuous_raw6.comp continuous_subtype_val) (fun e => e.2)
    exact Continuous.subtype_mk (continuous_fst.comp (continuous_snd.comp h)) _

/-- The bottom sphere inside the first open set. -/
lemma bA_mem (z : Sphere 6) : botSphere6 z ∈ A6 := by
  show hgt (botSphere z).1.1 < 1
  rw [hgt_botSphere]
  exact one_pos

noncomputable def bA : C(Sphere 6, A6) :=
  ⟨fun z => ⟨botSphere6 z, bA_mem z⟩, Continuous.subtype_mk botSphere6.continuous bA_mem⟩

/-- The cube boundary as the round sphere. -/
noncomputable def rhoB : C(Sphere 6, SB) :=
  ⟨fun z => ⟨c6 z.1, c6_norm_one (sphere_norm z), c6_six z.1⟩,
    Continuous.subtype_mk (continuous_c6D.comp (bdryMap 6).continuous) _⟩

lemma res6_ne (w : SB) : res 6 w.1 ≠ 0 := by
  intro h0
  have hemb : emb 6 (res 6 w.1) = w.1 := by
    apply emb_res
    intro i hi
    have hi6 : i = 6 := by
      apply Fin.ext
      show i.val = 6
      have := i.2
      omega
    rw [hi6]
    exact w.2.2
  rw [h0, emb_zero] at hemb
  have h1 := w.2.1
  rw [← hemb, norm_zero] at h1
  exact zero_ne_one h1

lemma c6inv_norm (w : SB) : ‖c6inv w.1‖ = 1 := by
  obtain ⟨hc, hle, -⟩ := c6_c6inv w.2.1.le w.2.2
  by_contra hne
  have hlt : ‖c6inv w.1‖ < 1 := lt_of_le_of_ne hle hne
  have h2 := c6_norm_lt hlt
  rw [hc, w.2.1] at h2
  exact lt_irrefl _ h2

/-- The round sphere as the cube boundary. -/
noncomputable def rhoBinv : C(SB, Sphere 6) where
  toFun w := ⟨c6inv w.1, mem_sphere_zero_iff_norm.mpr (c6inv_norm w)⟩
  continuous_toFun := by
    have hres : Continuous fun w : SB => res 6 w.1 := by
      refine continuous_pi fun j => ?_
      have h7 : j.val < 7 := lt_trans j.2 (by norm_num)
      have he : (fun w : SB => res 6 w.1 j) = fun w : SB => w.1 ⟨j.val, h7⟩ := by
        funext w
        rw [res_apply, dif_pos h7]
      rw [he]
      exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous.comp continuous_subtype_val
    have hden : ∀ w : SB, (1 - ‖w.1‖) + ‖res 6 w.1‖ ≠ 0 := by
      intro w
      rw [w.2.1, sub_self, zero_add]
      exact norm_ne_zero_iff.mpr (res6_ne w)
    have hc : Continuous fun w : SB => c6inv w.1 := by
      show Continuous fun w : SB => ((1 - ‖w.1‖) + ‖res 6 w.1‖)⁻¹ • res 6 w.1
      exact (((continuous_const.sub (continuous_norm.comp continuous_subtype_val)).add
        hres.norm).inv₀ hden).smul hres
    exact Continuous.subtype_mk hc _

lemma rho_inv : rhoB.comp rhoBinv = ContinuousMap.id SB := by
  apply ContinuousMap.ext
  intro w
  apply Subtype.ext
  show c6 (c6inv w.1) = w.1
  exact (c6_c6inv w.2.1.le w.2.2).1

lemma rA_bA : rA.comp bA = rhoB := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  show (Rad 0 (b0.1, ‖emb 6 z.1‖⁻¹ • emb 6 z.1, (0 : V), (0 : V), (0 : V))).2.1 = c6 z.1
  have h1 : (Rad 0 (b0.1, ‖emb 6 z.1‖⁻¹ • emb 6 z.1, (0 : V), (0 : V), (0 : V))).2.1 =
      ‖emb 6 z.1‖⁻¹ • emb 6 z.1 := by
    simp [Rad, mu, hgt]
  rw [h1]
  unfold c6
  rw [sphere_norm z, sub_self, zero_add]

lemma inter_facts (e : (A6 ∩ B6 : Set X6)) :
    ∃ u : V, ‖u‖ ≤ 1 ∧ u ≠ 0 ∧ u 6 = 0 ∧ 0 < 1 - ‖u‖ ^ 2 ∧ raw6 e.1 = Phi b0.1 x0 u := by
  obtain ⟨x, u, hx, hu, hx6, hu6, he⟩ := raw6_decomp e.1
  have hA : hgt (raw6 e.1) < 1 := e.2.1
  have hB : 0 < hgt (raw6 e.1) := e.2.2
  rw [he, hgt_Phi hx hu] at hA hB
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hA
  have hX : (raw6 e.1).2.2.1 = hgt (raw6 e.1) • x0 := e.1.2
  rw [he, hgt_Phi hx hu] at hX
  have hX' : (1 - ‖u‖ ^ 2) • x = (1 - ‖u‖ ^ 2) • x0 := hX
  have hxx : x = x0 := smul_right_injective V hB.ne' hX'
  rw [hxx] at he
  exact ⟨u, hu, hu0, hu6, hB, he⟩

lemma e4_ne (e : (A6 ∩ B6 : Set X6)) : (raw6 e.1).2.2.2.1 ≠ 0 := by
  obtain ⟨u, hu, hu0, hu6, hs, he⟩ := inter_facts e
  rw [he]
  show (1 - ‖u‖ ^ 2) • u ≠ 0
  exact smul_ne_zero hs.ne' hu0

/-- The direction of the disk coordinate on the punctured open cell. -/
noncomputable def uhat : C((A6 ∩ B6 : Set X6), SB) where
  toFun e := ⟨‖(raw6 e.1).2.2.2.1‖⁻¹ • (raw6 e.1).2.2.2.1, by
    constructor
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (e4_ne e))]
    · obtain ⟨u, hu, hu0, hu6, hs, he⟩ := inter_facts e
      rw [he]
      show (‖(1 - ‖u‖ ^ 2) • u‖⁻¹ • (1 - ‖u‖ ^ 2) • u) 6 = 0
      rw [PiLp.smul_apply, PiLp.smul_apply, hu6, smul_zero, smul_zero]⟩
  continuous_toFun := by
    have h4 : Continuous fun e : (A6 ∩ B6 : Set X6) => (raw6 e.1).2.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_raw6.comp continuous_subtype_val))))
    exact Continuous.subtype_mk
      ((h4.norm.inv₀ fun e => norm_ne_zero_iff.mpr (e4_ne e)).smul h4) _

lemma rA_incl : rA.comp (inclInter A6 B6) = tripleB.comp uhat := by
  apply ContinuousMap.ext
  intro e
  apply Subtype.ext
  show (Rad 0 (raw6 e.1)).2.1 = F x0 (‖(raw6 e.1).2.2.2.1‖⁻¹ • (raw6 e.1).2.2.2.1)
  obtain ⟨u, hu, hu0, hu6, hs, he⟩ := inter_facts e
  obtain ⟨h1, -⟩ := Rad_zero_Phi (b := b0.1) x0_norm hu hu0
  have h4 : (raw6 e.1).2.2.2.1 = (1 - ‖u‖ ^ 2) • u := by rw [he]; rfl
  have hdir : ‖(1 - ‖u‖ ^ 2) • u‖⁻¹ • (1 - ‖u‖ ^ 2) • u = ‖u‖⁻¹ • u := by
    have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
    congr 1
    field_simp
  rw [h4, hdir, he, h1]

/-- The homology of the Moore space, reduced by Mayer-Vietoris to the statement that the
tripling map of the 5-sphere is not onto in `H_5` (its degree is 3). -/
theorem bot6_homology_of
    (hdeg : ¬ Function.Surjective ((HZ 5).map (TopCat.ofHom tripleB)).hom) :
    (HZ 5).map (TopCat.ofHom botSphere6) ≠ 0 := by
  intro h0
  apply hdeg
  intro g'
  obtain ⟨g, hg⟩ : ∃ g, g = ((HZ 5).map (TopCat.ofHom rhoBinv)).hom g' := ⟨_, rfl⟩
  have hbot : (inclSub A6).comp bA = botSphere6 := rfl
  have hz0 : ((HZ 5).map (TopCat.ofHom (inclSub A6))).hom
      (((HZ 5).map (TopCat.ofHom bA)).hom g) = 0 := by
    rw [← HZ_comp, hbot, h0]
    rfl
  obtain ⟨w, hw⟩ := MV_five X6 A6 B6 A6_open B6_open A6_union _ hz0
  refine ⟨((HZ 5).map (TopCat.ofHom uhat)).hom w, ?_⟩
  calc ((HZ 5).map (TopCat.ofHom tripleB)).hom (((HZ 5).map (TopCat.ofHom uhat)).hom w)
      = ((HZ 5).map (TopCat.ofHom (tripleB.comp uhat))).hom w := (HZ_comp tripleB uhat 5 w).symm
    _ = ((HZ 5).map (TopCat.ofHom (rA.comp (inclInter A6 B6)))).hom w := by rw [rA_incl]
    _ = ((HZ 5).map (TopCat.ofHom rA)).hom
          (((HZ 5).map (TopCat.ofHom (inclInter A6 B6))).hom w) := HZ_comp _ _ 5 w
    _ = ((HZ 5).map (TopCat.ofHom rA)).hom (((HZ 5).map (TopCat.ofHom bA)).hom g) := by rw [hw]
    _ = ((HZ 5).map (TopCat.ofHom (rA.comp bA))).hom g := (HZ_comp rA bA 5 g).symm
    _ = ((HZ 5).map (TopCat.ofHom rhoB)).hom g := by rw [rA_bA]
    _ = ((HZ 5).map (TopCat.ofHom (rhoB.comp rhoBinv))).hom g' := by
        rw [hg]
        exact (HZ_comp rhoB rhoBinv 5 g').symm
    _ = g' := by
        rw [rho_inv]
        exact HZ_id 5 g'

end M401520

open OMA.S_mo_401520

namespace M401520

/-! ### The fifth homology of the round bottom sphere is infinite cyclic -/

/-- The standard round 5-sphere, in the form used by the homology file of mo-442154. -/
abbrev S6 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1

/-- A vector of `ℝ^6` as a vector of `V` with last coordinate zero. -/
noncomputable def pad6 (y : EuclideanSpace ℝ (Fin 6)) : V := emb 6 (WithLp.ofLp y)

/-- The first six coordinates of a vector of `V`. -/
noncomputable def cut6 (w : V) : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (res 6 w)

lemma pad6_cast (y : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) : pad6 y (Fin.castSucc i) = y i := by
  show emb 6 (WithLp.ofLp y) (Fin.castSucc i) = y i
  rw [emb_apply, dif_pos (show (Fin.castSucc i).val < 6 from i.2)]
  rfl

lemma pad6_last (y : EuclideanSpace ℝ (Fin 6)) : pad6 y (Fin.last 6) = 0 :=
  emb_high 6 _ _ (le_refl 6)

lemma cut6_apply (w : V) (i : Fin 6) : cut6 w i = w (Fin.castSucc i) := by
  show res 6 w i = w (Fin.castSucc i)
  rw [res_apply, dif_pos (lt_trans i.2 (by norm_num))]
  rfl

lemma pad6_norm (y : EuclideanSpace ℝ (Fin 6)) : ‖pad6 y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp only [pad6_cast, pad6_last, norm_zero]
  simp

lemma cut6_norm (w : V) (h : w 6 = 0) : ‖cut6 w‖ = ‖w‖ := by
  have h2 : w (Fin.last 6) = 0 := h
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc (n := 6)]
  simp only [cut6_apply, h2, norm_zero]
  simp

lemma cut6_pad6 (y : EuclideanSpace ℝ (Fin 6)) : cut6 (pad6 y) = y := by
  ext i
  rw [cut6_apply, pad6_cast]

lemma continuous_cut6 : Continuous cut6 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  have h7 : j.val < 7 := lt_trans j.2 (by norm_num)
  have he : (fun w : V => res 6 w j) = fun w : V => w ⟨j.val, h7⟩ := by
    funext w
    rw [res_apply, dif_pos h7]
  rw [he]
  exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous

lemma continuous_pad6 : Continuous pad6 :=
  (continuous_emb 6).comp (PiLp.continuous_ofLp 2 _)

lemma sbTo_mem (w : SB) : cut6 w.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 := by
  rw [mem_sphere_zero_iff_norm, cut6_norm w.1 w.2.2]
  exact w.2.1

lemma sbFrom_mem (y : S6) : ‖pad6 y.1‖ = 1 ∧ pad6 y.1 6 = 0 := by
  constructor
  · rw [pad6_norm]
    exact mem_sphere_zero_iff_norm.mp y.2
  · exact pad6_last y.1

/-- The round bottom sphere as the standard sphere. -/
noncomputable def sbTo : C(SB, S6) :=
  ⟨fun w => ⟨cut6 w.1, sbTo_mem w⟩,
    Continuous.subtype_mk (continuous_cut6.comp continuous_subtype_val) sbTo_mem⟩

/-- The standard sphere as the round bottom sphere. -/
noncomputable def sbFrom : C(S6, SB) :=
  ⟨fun y => ⟨pad6 y.1, sbFrom_mem y⟩,
    Continuous.subtype_mk (continuous_pad6.comp continuous_subtype_val) sbFrom_mem⟩

lemma sbTo_sbFrom : sbTo.comp sbFrom = ContinuousMap.id S6 := by
  apply ContinuousMap.ext
  intro y
  apply Subtype.ext
  show cut6 (pad6 y.1) = y.1
  exact cut6_pad6 y.1

open CategoryTheory Poincare.Topology in
/-- `H_5(S^5) = ℤ`, from the sphere recurrence of the homology file of mo-442154. -/
noncomputable def h5iso : integralHomology S6 5 ≅ integralCoefficient.{0} :=
  integralSphereHomologySuccIso 3 ≪≫ integralSphereHomologySuccIso 2 ≪≫ integralSphereH3Iso

open CategoryTheory Poincare.Topology in
/-- A self-map of the bottom sphere whose image in `H_5` consists of multiples of 3 is not onto
in `H_5`. -/
theorem triple_not_onto_of
    (hdiv : ∀ z : (HZ 5).obj (TopCat.of SB), ∃ y : (HZ 5).obj (TopCat.of SB),
      ((HZ 5).map (TopCat.ofHom tripleB)).hom z = y + y + y) :
    ¬ Function.Surjective ((HZ 5).map (TopCat.ofHom tripleB)).hom := by
  intro hsurj
  obtain ⟨g, hg⟩ : ∃ g : (HZ 5).obj (TopCat.of S6), g = h5iso.inv.hom (ULift.up 1) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := hsurj (((HZ 5).map (TopCat.ofHom sbFrom)).hom g)
  obtain ⟨y, hy⟩ := hdiv z
  have h1 : ((HZ 5).map (TopCat.ofHom sbFrom)).hom g = y + y + y := hz.symm.trans hy
  have h3 : ((HZ 5).map (TopCat.ofHom sbTo)).hom (((HZ 5).map (TopCat.ofHom sbFrom)).hom g) = g :=
    (HZ_comp sbTo sbFrom 5 g).symm.trans (by rw [sbTo_sbFrom]; exact HZ_id 5 g)
  obtain ⟨y', hy'⟩ : ∃ y' : (HZ 5).obj (TopCat.of S6),
      y' = ((HZ 5).map (TopCat.ofHom sbTo)).hom y := ⟨_, rfl⟩
  have h4 : g = y' + y' + y' := by
    rw [← h3, h1, map_add, map_add, hy']
  have h6 : h5iso.hom.hom g = ULift.up 1 := by
    rw [hg]
    exact congrArg (fun k => k.hom (ULift.up (1 : ℤ))) h5iso.inv_hom_id
  obtain ⟨x, hx⟩ : ∃ x : ULift.{0} ℤ, x = h5iso.hom.hom y' := ⟨_, rfl⟩
  have h7 : (ULift.up 1 : ULift.{0} ℤ) = x + x + x := by
    rw [← h6, h4, hx]
    exact (map_add _ _ _).trans (congrArg (· + h5iso.hom.hom y') (map_add _ _ _))
  have h8 : (1 : ℤ) = x.down + x.down + x.down := congrArg ULift.down h7
  omega

end M401520

open OMA.S_mo_401520

namespace M401520

/-! ### The tripling map is a sum of three pinch maps -/

lemma seg_ne {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hi : (-1 : ℝ) < inner ℝ a b) (t : ℝ) :
    (1 - t) • a + t • b ≠ 0 := by
  intro h0
  have e1 : (inner ℝ a ((1 - t) • a + t • b) : ℝ) = 0 := by rw [h0, inner_zero_right]
  have e2 : (inner ℝ b ((1 - t) • a + t • b) : ℝ) = 0 := by rw [h0, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ha] at e1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hb, real_inner_comm a b] at e2
  nlinarith

/-- The segment between the values of two maps of the bottom sphere. -/
noncomputable def segW (g h : C(SB, SB)) (p : unitInterval × SB) : V :=
  (1 - (p.1 : ℝ)) • (g p.2).1 + (p.1 : ℝ) • (h p.2).1

/-- Two maps of the bottom sphere whose values are never antipodal are homotopic. -/
lemma seg_homotopic (g h : C(SB, SB)) (hgh : ∀ u, (-1 : ℝ) < inner ℝ (g u).1 (h u).1) :
    ContinuousMap.Homotopic g h := by
  have hne : ∀ p, segW g h p ≠ 0 := fun p => seg_ne (g p.2).2.1 (h p.2).2.1 (hgh p.2) p.1
  have hcont : Continuous (segW g h) := by
    have ht : Continuous fun p : unitInterval × SB => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hg : Continuous fun p : unitInterval × SB => (g p.2).1 :=
      continuous_subtype_val.comp (g.continuous.comp continuous_snd)
    have hh : Continuous fun p : unitInterval × SB => (h p.2).1 :=
      continuous_subtype_val.comp (h.continuous.comp continuous_snd)
    exact ((continuous_const.sub ht).smul hg).add (ht.smul hh)
  have hmem : ∀ p, ‖‖segW g h p‖⁻¹ • segW g h p‖ = 1 ∧ (‖segW g h p‖⁻¹ • segW g h p) 6 = 0 := by
    intro p
    constructor
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne p))]
    · have h6 : segW g h p 6 = 0 := by
        show ((1 - (p.1 : ℝ)) • (g p.2).1 + (p.1 : ℝ) • (h p.2).1) 6 = 0
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, (g p.2).2.2, (h p.2).2.2,
          smul_zero, smul_zero, add_zero]
      rw [PiLp.smul_apply, h6, smul_zero]
  refine ⟨{ toFun := fun p => ⟨‖segW g h p‖⁻¹ • segW g h p, hmem p⟩
            continuous_toFun := Continuous.subtype_mk
              ((hcont.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hne p)).smul hcont) hmem
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro u
    apply Subtype.ext
    show ‖segW g h (0, u)‖⁻¹ • segW g h (0, u) = (g u).1
    have h0 : segW g h (0, u) = (g u).1 := by simp [segW]
    rw [h0, (g u).2.1, inv_one, one_smul]
  · intro u
    apply Subtype.ext
    show ‖segW g h (1, u)‖⁻¹ • segW g h (1, u) = (h u).1
    have h0 : segW g h (1, u) = (h u).1 := by simp [segW]
    rw [h0, (h u).2.1, inv_one, one_smul]

open CategoryTheory in
lemma HZ_congr_of_inner (g h : C(SB, SB)) (hgh : ∀ u, (-1 : ℝ) < inner ℝ (g u).1 (h u).1)
    (n : ℕ) (z : (HZ n).obj (TopCat.of SB)) :
    ((HZ n).map (TopCat.ofHom g)).hom z = ((HZ n).map (TopCat.ofHom h)).hom z := by
  obtain ⟨H⟩ := seg_homotopic g h hgh
  have H' : TopCat.Homotopy (TopCat.ofHom g) (TopCat.ofHom h) := H
  have heq : (HZ n).map (TopCat.ofHom g) = (HZ n).map (TopCat.ofHom h) :=
    H'.congr_homologyMap_singularChainComplexFunctor ZCoef n
  rw [heq]

lemma mem_x0 : ‖x0‖ = 1 ∧ x0 6 = 0 := ⟨x0_norm, x0_six⟩

lemma mem_negx0 : ‖-x0‖ = 1 ∧ (-x0) 6 = 0 :=
  ⟨by rw [norm_neg]; exact x0_norm, by rw [PiLp.neg_apply, x0_six, neg_zero]⟩

lemma mem_F (u : SB) : ‖F x0 u.1‖ = 1 ∧ F x0 u.1 6 = 0 :=
  ⟨F_norm x0_norm u.2.1, F_six x0_six u.2.2⟩

lemma F_half {u : V} (h : inner ℝ x0 u = (1 / 2 : ℝ)) : F x0 u = -x0 := by
  unfold F
  rw [h]
  norm_num

lemma F_neg_half {u : V} (h : inner ℝ x0 u = (-1 / 2 : ℝ)) : F x0 u = x0 := by
  unfold F
  rw [h]
  norm_num

lemma continuous_cx0 : Continuous fun u : V => (inner ℝ x0 u : ℝ) :=
  continuous_const.inner continuous_id

lemma continuous_Fx0 : Continuous fun u : V => F x0 u := by
  unfold F
  exact (((continuous_const.mul (continuous_cx0.pow 2)).sub continuous_const).smul
    continuous_id).sub ((continuous_const.mul continuous_cx0).smul continuous_const)

lemma inner_F_self {u : V} (hu : ‖u‖ = 1) :
    inner ℝ (F x0 u) u = 2 * (inner ℝ x0 u) ^ 2 - 1 := by
  unfold F
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
  ring

/-- The pinch maps: the tripling map on one of the three bands, constant on the rest. -/
noncomputable def s1v (u : V) : V := if (1 / 2 : ℝ) ≤ inner ℝ x0 u then F x0 u else -x0

noncomputable def s3v (u : V) : V := if inner ℝ x0 u ≤ (-1 / 2 : ℝ) then F x0 u else x0

noncomputable def rv (u : V) : V := if (1 / 2 : ℝ) ≤ inner ℝ x0 u then -x0 else F x0 u

noncomputable def s2w (u : V) : V := if inner ℝ x0 u ≤ (-1 / 2 : ℝ) then x0 else F x0 u

noncomputable def s2v (u : V) : V := if (1 / 2 : ℝ) ≤ inner ℝ x0 u then -x0 else s2w u

lemma continuous_s1v : Continuous s1v :=
  Continuous.if_le continuous_Fx0 continuous_const continuous_const continuous_cx0
    (fun _ h => F_half h.symm)

lemma continuous_s3v : Continuous s3v :=
  Continuous.if_le continuous_Fx0 continuous_const continuous_cx0 continuous_const
    (fun _ h => F_neg_half h)

lemma continuous_rv : Continuous rv :=
  Continuous.if_le continuous_const continuous_Fx0 continuous_const continuous_cx0
    (fun _ h => (F_half h.symm).symm)

lemma continuous_s2w : Continuous s2w :=
  Continuous.if_le continuous_const continuous_Fx0 continuous_cx0 continuous_const
    (fun _ h => (F_neg_half h).symm)

lemma continuous_s2v : Continuous s2v :=
  Continuous.if_le continuous_const continuous_s2w continuous_const continuous_cx0
    (fun u h => by
      have h' : inner ℝ x0 u = (1 / 2 : ℝ) := h.symm
      show -x0 = s2w u
      unfold s2w
      rw [if_neg (by rw [h']; norm_num)]
      exact (F_half h').symm)

lemma s1v_mem (u : SB) : ‖s1v u.1‖ = 1 ∧ s1v u.1 6 = 0 := by
  unfold s1v
  split_ifs
  · exact mem_F u
  · exact mem_negx0

lemma s3v_mem (u : SB) : ‖s3v u.1‖ = 1 ∧ s3v u.1 6 = 0 := by
  unfold s3v
  split_ifs
  · exact mem_F u
  · exact mem_x0

lemma rv_mem (u : SB) : ‖rv u.1‖ = 1 ∧ rv u.1 6 = 0 := by
  unfold rv
  split_ifs
  · exact mem_negx0
  · exact mem_F u

lemma s2v_mem (u : SB) : ‖s2v u.1‖ = 1 ∧ s2v u.1 6 = 0 := by
  unfold s2v s2w
  split_ifs
  · exact mem_negx0
  · exact mem_x0
  · exact mem_F u

lemma anti_mem (u : SB) : ‖-u.1‖ = 1 ∧ (-u.1) 6 = 0 :=
  ⟨by rw [norm_neg]; exact u.2.1, by rw [PiLp.neg_apply, u.2.2, neg_zero]⟩

/-- The two base points. -/
noncomputable def pm : SB := ⟨-x0, mem_negx0⟩

noncomputable def pp : SB := ⟨x0, mem_x0⟩

noncomputable def s1 : C(SB, SB) :=
  ⟨fun u => ⟨s1v u.1, s1v_mem u⟩,
    Continuous.subtype_mk (continuous_s1v.comp continuous_subtype_val) s1v_mem⟩

noncomputable def s2 : C(SB, SB) :=
  ⟨fun u => ⟨s2v u.1, s2v_mem u⟩,
    Continuous.subtype_mk (continuous_s2v.comp continuous_subtype_val) s2v_mem⟩

noncomputable def s3 : C(SB, SB) :=
  ⟨fun u => ⟨s3v u.1, s3v_mem u⟩,
    Continuous.subtype_mk (continuous_s3v.comp continuous_subtype_val) s3v_mem⟩

noncomputable def rr : C(SB, SB) :=
  ⟨fun u => ⟨rv u.1, rv_mem u⟩,
    Continuous.subtype_mk (continuous_rv.comp continuous_subtype_val) rv_mem⟩

/-- The antipodal map of the bottom sphere. -/
noncomputable def anti : C(SB, SB) :=
  ⟨fun u => ⟨-u.1, anti_mem u⟩, Continuous.subtype_mk continuous_subtype_val.neg anti_mem⟩

lemma s1_inner (u : SB) : (-1 : ℝ) < inner ℝ (s1 u).1 ((ContinuousMap.id SB) u).1 := by
  show (-1 : ℝ) < inner ℝ (s1v u.1) u.1
  unfold s1v
  split_ifs with h
  · rw [inner_F_self u.2.1]
    nlinarith
  · rw [inner_neg_left]
    linarith [not_le.mp h]

lemma s3_inner (u : SB) : (-1 : ℝ) < inner ℝ (s3 u).1 ((ContinuousMap.id SB) u).1 := by
  show (-1 : ℝ) < inner ℝ (s3v u.1) u.1
  unfold s3v
  split_ifs with h
  · rw [inner_F_self u.2.1]
    nlinarith
  · linarith [not_le.mp h]

lemma s2_inner (u : SB) : (-1 : ℝ) < inner ℝ (s2 u).1 (anti u).1 := by
  show (-1 : ℝ) < inner ℝ (s2v u.1) (-u.1)
  rw [inner_neg_right]
  unfold s2v s2w
  split_ifs with h1 h2
  · rw [inner_neg_left]
    linarith
  · linarith
  · rw [inner_F_self u.2.1]
    nlinarith [mul_pos (sub_pos.mpr (not_le.mp h1)) (sub_pos.mpr (not_le.mp h2))]

lemma s1_star (y : (HZ 5).obj (TopCat.of SB)) : ((HZ 5).map (TopCat.ofHom s1)).hom y = y :=
  (HZ_congr_of_inner s1 (ContinuousMap.id SB) s1_inner 5 y).trans (HZ_id 5 y)

lemma s3_star (y : (HZ 5).obj (TopCat.of SB)) : ((HZ 5).map (TopCat.ofHom s3)).hom y = y :=
  (HZ_congr_of_inner s3 (ContinuousMap.id SB) s3_inner 5 y).trans (HZ_id 5 y)

lemma s2_star (y : (HZ 5).obj (TopCat.of SB)) :
    ((HZ 5).map (TopCat.ofHom s2)).hom y = ((HZ 5).map (TopCat.ofHom anti)).hom y :=
  HZ_congr_of_inner s2 anti s2_inner 5 y

/-! ### The wedge of two copies of the bottom sphere at a base point -/

/-- Pairs with one entry equal to the base point. -/
def Wd (p : SB) : Set (SB × SB) := {q | q.1 = p ∨ q.2 = p}

lemma wsum_fst (p : SB) (q : Wd p) (h : q.1.1 = p) : q.1.1.1 + q.1.2.1 - p.1 = q.1.2.1 := by
  rw [h]
  exact add_sub_cancel_left _ _

lemma wsum_snd (p : SB) (q : Wd p) (h : q.1.2 = p) : q.1.1.1 + q.1.2.1 - p.1 = q.1.1.1 := by
  rw [h]
  exact add_sub_cancel_right _ _

lemma wsum_mem (p : SB) (q : Wd p) :
    ‖q.1.1.1 + q.1.2.1 - p.1‖ = 1 ∧ (q.1.1.1 + q.1.2.1 - p.1) 6 = 0 := by
  rcases q.2 with h | h
  · rw [wsum_fst p q h]
    exact q.1.2.2
  · rw [wsum_snd p q h]
    exact q.1.1.2

/-- The fold map of the wedge: the entry that is not the base point. -/
noncomputable def wsum (p : SB) : C(Wd p, SB) :=
  ⟨fun q => ⟨q.1.1.1 + q.1.2.1 - p.1, wsum_mem p q⟩,
    Continuous.subtype_mk
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).add
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).sub
          continuous_const) (wsum_mem p)⟩

def wpr1 (p : SB) : C(Wd p, SB) := ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

def wpr2 (p : SB) : C(Wd p, SB) := ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩

lemma wsum_of_fst (p : SB) (q : Wd p) (h : q.1.1 = p) : wsum p q = q.1.2 :=
  Subtype.ext (wsum_fst p q h)

lemma wsum_of_snd (p : SB) (q : Wd p) (h : q.1.2 = p) : wsum p q = q.1.1 :=
  Subtype.ext (wsum_snd p q h)

/-- The two open sets of the wedge: the second, respectively the first entry is near the base
point. -/
def WA (p : SB) : Set (Wd p) := {q | (1 / 2 : ℝ) < inner ℝ q.1.2.1 p.1}

def WB (p : SB) : Set (Wd p) := {q | (1 / 2 : ℝ) < inner ℝ q.1.1.1 p.1}

lemma WA_open (p : SB) : IsOpen (WA p) :=
  isOpen_lt continuous_const
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).inner
      continuous_const)

lemma WB_open (p : SB) : IsOpen (WB p) :=
  isOpen_lt continuous_const
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).inner
      continuous_const)

lemma inner_self_half (p : SB) : (1 / 2 : ℝ) < inner ℝ p.1 p.1 := by
  rw [real_inner_self_eq_norm_sq, p.2.1]
  norm_num

lemma W_cover (p : SB) : WA p ∪ WB p = Set.univ := by
  ext q
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases q.2 with h | h
  · right
    show (1 / 2 : ℝ) < inner ℝ q.1.1.1 p.1
    rw [h]
    exact inner_self_half p
  · left
    show (1 / 2 : ℝ) < inner ℝ q.1.2.1 p.1
    rw [h]
    exact inner_self_half p

/-- The normalised segment from `a` to `p`. -/
noncomputable def nsegV (p : V) (t : ℝ) (a : V) : V :=
  ‖(1 - t) • a + t • p‖⁻¹ • ((1 - t) • a + t • p)

lemma nseg_facts {p a : V} (hp : ‖p‖ = 1) (hp6 : p 6 = 0) (ha : ‖a‖ = 1) (ha6 : a 6 = 0)
    (hi : (1 / 2 : ℝ) < inner ℝ a p) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (‖nsegV p t a‖ = 1 ∧ nsegV p t a 6 = 0) ∧ (1 / 2 : ℝ) < inner ℝ (nsegV p t a) p := by
  have hne : (1 - t) • a + t • p ≠ 0 := seg_ne ha hp (by linarith) t
  have hpos : 0 < ‖(1 - t) • a + t • p‖ := norm_pos_iff.mpr hne
  have hle : ‖(1 - t) • a + t • p‖ ≤ 1 := by
    calc ‖(1 - t) • a + t • p‖ ≤ ‖(1 - t) • a‖ + ‖t • p‖ := norm_add_le _ _
      _ = 1 := by
        rw [norm_smul, norm_smul, ha, hp, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
        ring
  have hi1 : (inner ℝ a p : ℝ) ≤ 1 := by
    have h := real_inner_le_norm a p
    rw [ha, hp] at h
    linarith
  have hA : (1 / 2 : ℝ) < inner ℝ ((1 - t) • a + t • p) p := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hp]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hi1)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold nsegV
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  · unfold nsegV
    rw [PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, ha6, hp6, smul_zero,
      smul_zero, add_zero, smul_zero]
  · unfold nsegV
    rw [real_inner_smul_left]
    have hinv : 1 ≤ ‖(1 - t) • a + t • p‖⁻¹ := (one_le_inv₀ hpos).mpr hle
    have hA0 : (0 : ℝ) ≤ inner ℝ ((1 - t) • a + t • p) p := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hinv hA0]

lemma nseg_zero (p : V) {a : V} (ha : ‖a‖ = 1) : nsegV p 0 a = a := by
  unfold nsegV
  rw [sub_zero, one_smul, zero_smul, add_zero, ha, inv_one, one_smul]

lemma nseg_one {p : V} (a : V) (hp : ‖p‖ = 1) : nsegV p 1 a = p := by
  unfold nsegV
  rw [sub_self, zero_smul, one_smul, zero_add, hp, inv_one, one_smul]

lemma nseg_self {p : V} (hp : ‖p‖ = 1) (t : ℝ) : nsegV p t p = p := by
  unfold nsegV
  rw [← add_smul, sub_add_cancel, one_smul, hp, inv_one, one_smul]

/-- The intersection of the two open sets of the wedge. -/
abbrev WK (p : SB) : Type := (WA p ∩ WB p : Set (Wd p))

lemma wkA (p : SB) (k : WK p) : (1 / 2 : ℝ) < inner ℝ k.1.1.2.1 p.1 := k.2.1

lemma wkB (p : SB) (k : WK p) : (1 / 2 : ℝ) < inner ℝ k.1.1.1.1 p.1 := k.2.2

lemma wk1 (p : SB) (x : unitInterval × WK p) :
    ‖nsegV p.1 x.1 x.2.1.1.1.1‖ = 1 ∧ nsegV p.1 x.1 x.2.1.1.1.1 6 = 0 :=
  (nseg_facts p.2.1 p.2.2 x.2.1.1.1.2.1 x.2.1.1.1.2.2 (wkB p x.2) x.1.2.1 x.1.2.2).1

lemma wk2 (p : SB) (x : unitInterval × WK p) :
    ‖nsegV p.1 x.1 x.2.1.1.2.1‖ = 1 ∧ nsegV p.1 x.1 x.2.1.1.2.1 6 = 0 :=
  (nseg_facts p.2.1 p.2.2 x.2.1.1.2.2.1 x.2.1.1.2.2.2 (wkA p x.2) x.1.2.1 x.1.2.2).1

lemma wk3 (p : SB) (x : unitInterval × WK p) :
    ((⟨nsegV p.1 x.1 x.2.1.1.1.1, wk1 p x⟩ : SB), (⟨nsegV p.1 x.1 x.2.1.1.2.1, wk2 p x⟩ : SB)) ∈
      Wd p := by
  rcases x.2.1.2 with h | h
  · left
    apply Subtype.ext
    show nsegV p.1 x.1 x.2.1.1.1.1 = p.1
    rw [h]
    exact nseg_self p.2.1 _
  · right
    apply Subtype.ext
    show nsegV p.1 x.1 x.2.1.1.2.1 = p.1
    rw [h]
    exact nseg_self p.2.1 _

lemma wk4 (p : SB) (x : unitInterval × WK p) :
    (⟨((⟨nsegV p.1 x.1 x.2.1.1.1.1, wk1 p x⟩ : SB), (⟨nsegV p.1 x.1 x.2.1.1.2.1, wk2 p x⟩ : SB)),
      wk3 p x⟩ : Wd p) ∈ WA p ∩ WB p :=
  ⟨(nseg_facts p.2.1 p.2.2 x.2.1.1.2.2.1 x.2.1.1.2.2.2 (wkA p x.2) x.1.2.1 x.1.2.2).2,
    (nseg_facts p.2.1 p.2.2 x.2.1.1.1.2.1 x.2.1.1.1.2.2 (wkB p x.2) x.1.2.1 x.1.2.2).2⟩

/-- The contraction of the intersection onto the base point. -/
noncomputable def gK (p : SB) (x : unitInterval × WK p) : WK p :=
  ⟨⟨((⟨nsegV p.1 x.1 x.2.1.1.1.1, wk1 p x⟩ : SB), (⟨nsegV p.1 x.1 x.2.1.1.2.1, wk2 p x⟩ : SB)),
    wk3 p x⟩, wk4 p x⟩

lemma continuous_gK (p : SB) : Continuous (gK p) := by
  have ht : Continuous fun x : unitInterval × WK p => (x.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have ha : Continuous fun x : unitInterval × WK p => x.2.1.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hb : Continuous fun x : unitInterval × WK p => x.2.1.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hw : ∀ c : unitInterval × WK p → V, Continuous c →
      (∀ x, (1 - (x.1 : ℝ)) • c x + (x.1 : ℝ) • p.1 ≠ 0) →
      Continuous fun x : unitInterval × WK p => nsegV p.1 x.1 (c x) := by
    intro c hc hne
    have hlin : Continuous fun x : unitInterval × WK p =>
        (1 - (x.1 : ℝ)) • c x + (x.1 : ℝ) • p.1 :=
      ((continuous_const.sub ht).smul hc).add (ht.smul continuous_const)
    exact (hlin.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hlin
  have hna := hw _ ha (fun x => seg_ne x.2.1.1.1.2.1 p.2.1
    (lt_trans (by norm_num) (wkB p x.2)) _)
  have hnb := hw _ hb (fun x => seg_ne x.2.1.1.2.2.1 p.2.1
    (lt_trans (by norm_num) (wkA p x.2)) _)
  exact Continuous.subtype_mk (Continuous.subtype_mk
    ((Continuous.subtype_mk hna (wk1 p)).prodMk (Continuous.subtype_mk hnb (wk2 p))) (wk3 p))
    (wk4 p)

lemma W_contr (p : SB) : ContractibleSpace (WA p ∩ WB p : Set (Wd p)) := by
  let pt : WK p := ⟨⟨(p, p), Or.inl rfl⟩, ⟨inner_self_half p, inner_self_half p⟩⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨pt, ⟨{
    toFun := gK p
    continuous_toFun := continuous_gK p
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro k
    show gK p (0, k) = k
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact nseg_zero p.1 k.1.1.1.2.1
    · apply Subtype.ext
      exact nseg_zero p.1 k.1.1.2.2.1
  · intro k
    show gK p (1, k) = pt
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact nseg_one _ p.2.1
    · apply Subtype.ext
      exact nseg_one _ p.2.1

/-- Additivity on the wedge, after composing with a map `k` that collapses a neighbourhood of
the base point. -/
theorem wedge_add (p : SB) (k : C(SB, SB))
    (hk : ∀ s : SB, (1 / 2 : ℝ) < inner ℝ s.1 p.1 → k s = p)
    (w : (HZ 5).obj (TopCat.of (Wd p))) :
    ((HZ 5).map (TopCat.ofHom (k.comp (wsum p)))).hom w =
      ((HZ 5).map (TopCat.ofHom (k.comp (wpr1 p)))).hom w +
        ((HZ 5).map (TopCat.ofHom (k.comp (wpr2 p)))).hom w := by
  have kp : k p = p := hk p (inner_self_half p)
  refine additivity (WA p) (WB p) (WA_open p) (WB_open p) (W_cover p) (W_contr p)
    (k.comp (wsum p)) (k.comp (wpr1 p)) (k.comp (wpr2 p)) p p ?_ ?_ ?_ ?_ w
  · intro q hq
    show k (wsum p q) = k q.1.1
    rcases q.2 with h | h
    · rw [wsum_of_fst p q h, h, kp]
      exact hk q.1.2 hq
    · rw [wsum_of_snd p q h]
  · intro q hq
    exact hk q.1.2 hq
  · intro q hq
    show k (wsum p q) = k q.1.2
    rcases q.2 with h | h
    · rw [wsum_of_fst p q h]
    · rw [wsum_of_snd p q h, h, kp]
      exact hk q.1.1 hq
  · intro q hq
    exact hk q.1.1 hq

/-! ### The two splittings -/

lemma q1_mem (u : SB) : (s1 u, rr u) ∈ Wd pm := by
  by_cases h : (1 / 2 : ℝ) ≤ inner ℝ x0 u.1
  · right
    apply Subtype.ext
    show rv u.1 = -x0
    unfold rv
    rw [if_pos h]
  · left
    apply Subtype.ext
    show s1v u.1 = -x0
    unfold s1v
    rw [if_neg h]

lemma q2_mem (u : SB) : (s2 u, s3 u) ∈ Wd pp := by
  by_cases h : inner ℝ x0 u.1 ≤ (-1 / 2 : ℝ)
  · left
    apply Subtype.ext
    show s2v u.1 = x0
    unfold s2v s2w
    rw [if_neg (not_le.mpr (by linarith)), if_pos h]
  · right
    apply Subtype.ext
    show s3v u.1 = x0
    unfold s3v
    rw [if_neg h]

noncomputable def q1 : C(SB, Wd pm) :=
  ⟨fun u => ⟨(s1 u, rr u), q1_mem u⟩,
    Continuous.subtype_mk (s1.continuous.prodMk rr.continuous) q1_mem⟩

noncomputable def q2 : C(SB, Wd pp) :=
  ⟨fun u => ⟨(s2 u, s3 u), q2_mem u⟩,
    Continuous.subtype_mk (s2.continuous.prodMk s3.continuous) q2_mem⟩

lemma wsum_q1 : (wsum pm).comp q1 = tripleB := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  show s1v u.1 + rv u.1 - -x0 = F x0 u.1
  unfold s1v rv
  split_ifs <;>
    first
      | exact add_sub_cancel_right _ _
      | exact add_sub_cancel_left _ _

lemma wsum_q2 : (wsum pp).comp q2 = rr := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  show s2v u.1 + s3v u.1 - x0 = rv u.1
  unfold s2v s2w s3v rv
  split_ifs <;>
    first
      | exact add_sub_cancel_right _ _
      | exact add_sub_cancel_left _ _
      | (exfalso; linarith)

lemma hk1 (s : SB) (h : (1 / 2 : ℝ) < inner ℝ s.1 pm.1) : s1 s = pm := by
  apply Subtype.ext
  show s1v s.1 = -x0
  have h' : (1 / 2 : ℝ) < inner ℝ s.1 (-x0) := h
  rw [inner_neg_right, real_inner_comm] at h'
  unfold s1v
  rw [if_neg (not_le.mpr (by linarith))]

lemma hk3 (s : SB) (h : (1 / 2 : ℝ) < inner ℝ s.1 pp.1) : s3 s = pp := by
  apply Subtype.ext
  show s3v s.1 = x0
  have h' : (1 / 2 : ℝ) < inner ℝ s.1 x0 := h
  rw [real_inner_comm] at h'
  unfold s3v
  rw [if_neg (not_le.mpr (by linarith))]

/-- First splitting: the tripling map is the first pinch map plus the rest. -/
lemma split1 (z : (HZ 5).obj (TopCat.of SB)) :
    ((HZ 5).map (TopCat.ofHom tripleB)).hom z = z + ((HZ 5).map (TopCat.ofHom rr)).hom z := by
  have h := wedge_add pm s1 hk1 (((HZ 5).map (TopCat.ofHom q1)).hom z)
  rw [← HZ_comp, ← HZ_comp, ← HZ_comp] at h
  have e0 : (s1.comp (wsum pm)).comp q1 = s1.comp tripleB := by
    rw [ContinuousMap.comp_assoc, wsum_q1]
  have e1 : (s1.comp (wpr1 pm)).comp q1 = s1.comp s1 := ContinuousMap.ext fun _ => rfl
  have e2 : (s1.comp (wpr2 pm)).comp q1 = s1.comp rr := ContinuousMap.ext fun _ => rfl
  rw [e0, e1, e2, HZ_comp, HZ_comp, HZ_comp] at h
  simp only [s1_star] at h
  exact h

/-- Second splitting: the rest is the second pinch map plus the third. -/
lemma split2 (z : (HZ 5).obj (TopCat.of SB)) :
    ((HZ 5).map (TopCat.ofHom rr)).hom z = ((HZ 5).map (TopCat.ofHom s2)).hom z + z := by
  have h := wedge_add pp s3 hk3 (((HZ 5).map (TopCat.ofHom q2)).hom z)
  rw [← HZ_comp, ← HZ_comp, ← HZ_comp] at h
  have e0 : (s3.comp (wsum pp)).comp q2 = s3.comp rr := by
    rw [ContinuousMap.comp_assoc, wsum_q2]
  have e1 : (s3.comp (wpr1 pp)).comp q2 = s3.comp s2 := ContinuousMap.ext fun _ => rfl
  have e2 : (s3.comp (wpr2 pp)).comp q2 = s3.comp s3 := ContinuousMap.ext fun _ => rfl
  rw [e0, e1, e2, HZ_comp, HZ_comp, HZ_comp] at h
  simp only [s3_star] at h
  exact h

/-- The tripling map sends `H_5` into the multiples of 3, provided the antipodal map acts
trivially on `H_5` of the 5-sphere. -/
theorem triple_div3_of
    (hanti : ∀ y : (HZ 5).obj (TopCat.of SB), ((HZ 5).map (TopCat.ofHom anti)).hom y = y)
    (z : (HZ 5).obj (TopCat.of SB)) : ∃ y : (HZ 5).obj (TopCat.of SB),
      ((HZ 5).map (TopCat.ofHom tripleB)).hom z = y + y + y := by
  refine ⟨z, ?_⟩
  rw [split1, split2, s2_star, hanti, add_assoc]

end M401520

open OMA.S_mo_401520

namespace M401520

/-! ### The antipodal map of the 5-sphere acts trivially on `H_5` -/

/-- A quarter turn in the three coordinate planes (0,1), (2,3), (4,5). -/
noncomputable def Jv (u : V) : V :=
  (-(u 1)) • EuclideanSpace.single (0 : Fin 7) (1 : ℝ) +
    (u 0) • EuclideanSpace.single (1 : Fin 7) (1 : ℝ) +
    (-(u 3)) • EuclideanSpace.single (2 : Fin 7) (1 : ℝ) +
    (u 2) • EuclideanSpace.single (3 : Fin 7) (1 : ℝ) +
    (-(u 5)) • EuclideanSpace.single (4 : Fin 7) (1 : ℝ) +
    (u 4) • EuclideanSpace.single (5 : Fin 7) (1 : ℝ)

lemma Jv_c (u : V) : Jv u 0 = -(u 1) ∧ Jv u 1 = u 0 ∧ Jv u 2 = -(u 3) ∧ Jv u 3 = u 2 ∧
    Jv u 4 = -(u 5) ∧ Jv u 5 = u 4 ∧ Jv u 6 = 0 := by
  unfold Jv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

lemma Jv_inner_self (u : V) : inner ℝ (Jv u) u = (0 : ℝ) := by
  have h : inner ℝ (Jv u) u =
      -(u 1) * u 0 + u 0 * u 1 + -(u 3) * u 2 + u 2 * u 3 + -(u 5) * u 4 + u 4 * u 5 := by
    unfold Jv
    simp [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  rw [h]
  ring

lemma Jv_norm (u : V) (h6 : u 6 = 0) : ‖Jv u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := Jv_c u
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_seven,
    Fin.sum_univ_seven, c0, c1, c2, c3, c4, c5, c6, h6]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

lemma continuous_Jv : Continuous Jv := by
  have hc : ∀ i : Fin 7, Continuous fun u : V => u i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  unfold Jv
  exact ((((((hc 1).neg.smul continuous_const).add ((hc 0).smul continuous_const)).add
    ((hc 3).neg.smul continuous_const)).add ((hc 2).smul continuous_const)).add
    ((hc 5).neg.smul continuous_const)).add ((hc 4).smul continuous_const)

lemma Jv_mem (u : SB) : ‖Jv u.1‖ = 1 ∧ Jv u.1 6 = 0 :=
  ⟨by rw [Jv_norm u.1 u.2.2]; exact u.2.1, (Jv_c u.1).2.2.2.2.2.2⟩

/-- The quarter turn as a map of the bottom sphere. -/
noncomputable def Jq : C(SB, SB) :=
  ⟨fun u => ⟨Jv u.1, Jv_mem u⟩,
    Continuous.subtype_mk (continuous_Jv.comp continuous_subtype_val) Jv_mem⟩

lemma anti_Jq (u : SB) : (-1 : ℝ) < inner ℝ (anti u).1 (Jq u).1 := by
  show (-1 : ℝ) < inner ℝ (-u.1) (Jv u.1)
  rw [inner_neg_left, real_inner_comm, Jv_inner_self]
  norm_num

lemma Jq_id (u : SB) : (-1 : ℝ) < inner ℝ (Jq u).1 ((ContinuousMap.id SB) u).1 := by
  show (-1 : ℝ) < inner ℝ (Jv u.1) u.1
  rw [Jv_inner_self]
  norm_num

/-- The antipodal map of the round 5-sphere acts trivially on `H_5`: it is homotopic to the
quarter turn, which is homotopic to the identity. -/
lemma anti_star (y : (HZ 5).obj (TopCat.of SB)) :
    ((HZ 5).map (TopCat.ofHom anti)).hom y = y :=
  (HZ_congr_of_inner anti Jq anti_Jq 5 y).trans
    ((HZ_congr_of_inner Jq (ContinuousMap.id SB) Jq_id 5 y).trans (HZ_id 5 y))

end M401520

open OMA.S_mo_401520

namespace M401520

/-- The bottom sphere is not zero in the fifth homology of the 6-skeleton. -/
lemma bot6_homology : (HZ 5).map (TopCat.ofHom botSphere6) ≠ 0 :=
  bot6_homology_of (triple_not_onto_of (triple_div3_of anti_star))

/-- L3: the fibre is not 5-connected, because the bottom sphere does not bound a disk. -/
theorem fib_not_conn5 : ¬ ConnectedThrough 5 Fib := by
  intro h
  obtain ⟨N, hN⟩ := h.2 5 (by norm_num) le_rfl botSphere
  obtain ⟨N', hN', hmem⟩ := into_X6 N hN
  exact no_extension_of_homology botSphere6 5 (by norm_num) bot6_homology
    ⟨⟨fun k => ⟨N' k, hmem k⟩, Continuous.subtype_mk N'.continuous _⟩,
      fun z => Subtype.ext (hN' z)⟩

end M401520

theorem OMA.solution : type_of% @OMA.S_mo_401520.main :=
  ⟨M401520.E, M401520.B, inferInstance, inferInstance, M401520.p, M401520.b0, 5,
    by norm_num, by norm_num, by norm_num, by norm_num, M401520.serre, M401520.fib_finiteCW,
    M401520.fib_conn4, M401520.fib_not_conn5, M401520.total_conn5⟩
