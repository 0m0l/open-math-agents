import OMAStatements.S_mo_442154

/- The geometric crux is the existence of a homotopy equivalence
between P and Quotient (wedgeSetoid ℤ), where
P := ↥((Set.range (fun n : ℤ => (n : ℝ)) ×ˢ ({0} : Set (ℝ × ℝ)))ᶜ).
Precisely, the claim is Nonempty (ContinuousMap.HomotopyEquiv P (WedgeOfSpheres ℤ)).
The punctured space deforms onto an upper graph with one closed lower disk
for each integer. Collapsing the upper graph and the disk rims gives the wedge.
Local excision for the integral relative chains is established below.
-/


/-!
Integral sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and applies the sphere recurrence in all positive degrees.
-/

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


/- Compact-support lemmas from the merged dimension-four Poincare proof. -/


noncomputable section
open CategoryTheory Limits HomologicalComplex Set

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

def integralRelativeRestriction {A B : Set X} (h : A ⊆ B) :
    integralRelativeChains A ⟶ integralRelativeChains B :=
  integralRelativeMap (ContinuousMap.id X) (show Set.MapsTo (ContinuousMap.id X) A B from
    fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)

theorem integralRelativeRestriction_projection {A B : Set X} (h : A ⊆ B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( integralRelativeRestriction h)) =
      integralRelativeProjection B := by
  change (CategoryStruct.comp (integralRelativeProjection A ) (
    integralRelativeMap (ContinuousMap.id X) _)) = integralRelativeProjection B
  have hm := integralRelativeMap_projection (ContinuousMap.id X)
    (A := A) (B := B)
    (show Set.MapsTo (ContinuousMap.id X) A B from
      fun ⦃x⦄ hx => by rw [ContinuousMap.id_apply]; exact h hx)
  rw [hm]
  change (CategoryStruct.comp (integralChainsFunctor.map (𝟙 (TopCat.of X)) ) ( integralRelativeProjection B)) = _
  simp


theorem integralProjection_surjective {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) :
    Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem integralProjection_eq_zero_iff
    {C D : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : C ⟶ D) (n : Nat) (x : D.X n) :
    (cokernel.π f).f n x = 0 ↔ ∃ y, f.f n y = x := by
  have h := (ShortComplex.cokernelSequence_exact f).map
    (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h x
  · rintro ⟨y, rfl⟩
    exact congrArg (fun q => q.f n y) (cokernel.condition f)


theorem integralRelativeRestriction_comp {A B D : Set X}
    (hAB : A ⊆ B) (hBD : B ⊆ D) :
    (CategoryStruct.comp (integralRelativeRestriction hAB ) ( integralRelativeRestriction hBD)) =
      integralRelativeRestriction (hAB.trans hBD) := by
  apply (cancel_epi (integralRelativeProjection A)).mp
  rw [← Category.assoc, integralRelativeRestriction_projection,
    integralRelativeRestriction_projection, integralRelativeRestriction_projection]


theorem exists_open_integralRelativeProjection_support [T2Space X]
    (K : Set X) (n : Nat) (c : (integralChains X).X n)
    (hc : (integralRelativeProjection Kᶜ).f n c = 0) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧
      (integralRelativeProjection Uᶜ).f n c = 0 := by
  classical
  let F := (integralChainCoordinates X n c).support
  let S : Set X := ⋃ s ∈ F, Set.range s
  have hS : IsCompact S :=
    F.isCompact_biUnion (fun s _ => isCompact_range s.continuous)
  have hr : c ∈ LinearMap.range ((integralSubspaceChains Kᶜ).f n).hom :=
    (integralProjection_eq_zero_iff (integralSubspaceChains Kᶜ) n c).mp hc
  have hs := (integral_subspace_range_iff Kᶜ n c).mp hr
  refine ⟨Sᶜ, hS.isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx hxS
    obtain ⟨s, hsf, hxs⟩ := Set.mem_iUnion₂.mp hxS
    exact hs s hsf hxs hx
  · rw [compl_compl]
    apply (integralProjection_eq_zero_iff (integralSubspaceChains S) n c).mpr
    apply (integral_subspace_range_iff S n c).mpr
    intro s hsf y hy
    exact Set.mem_iUnion₂.mpr ⟨s, hsf, hy⟩

/-- A relative class is the restriction of a class with open support. -/
theorem exists_open_integralRelativeHomology_lift [T2Space X]
    (K : Set X) (n : Nat) (a : integralRelativeHomology Kᶜ n) :
    ∃ U : Set X, IsOpen U ∧ ∃ hKU : K ⊆ U,
      ∃ b : integralRelativeHomology Uᶜ n,
        homologyMap (integralRelativeRestriction (Set.compl_subset_compl.mpr hKU)) n b = a := by
  let C := integralChains X
  let R := integralRelativeChains Kᶜ
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (R.homologyπ n)).mp inferInstance a
  obtain ⟨c, hc⟩ := integralProjection_surjective (integralSubspaceChains Kᶜ) n
    (R.iCycles n z)
  let m := (ComplexShape.down Nat).next n
  have hdc : (integralRelativeProjection Kᶜ).f m (C.d n m c) = 0 := by
    have he := congrArg (fun g => g c) ((integralRelativeProjection Kᶜ).comm n m)
    change R.d n m ((integralRelativeProjection Kᶜ).f n c) =
      (integralRelativeProjection Kᶜ).f m (C.d n m c) at he
    rw [hc] at he
    exact he.symm.trans (congrArg (fun g => g z) (R.iCycles_d n m))
  obtain ⟨U, hU, hKU, hdU⟩ :=
    exists_open_integralRelativeProjection_support K m (C.d n m c) hdc
  let Q := integralRelativeChains Uᶜ
  let f : Q ⟶ R := integralRelativeRestriction (Set.compl_subset_compl.mpr hKU)
  let q : Q.X n := (integralRelativeProjection Uᶜ).f n c
  have hq : (Q.sc n).g q = 0 := by
    have he := congrArg (fun g => g c) ((integralRelativeProjection Uᶜ).comm n m)
    change Q.d n m q = (integralRelativeProjection Uᶜ).f m (C.d n m c) at he
    exact he.trans hdU
  let w : Q.cycles n := (Q.sc n).cyclesMk q hq
  have hw : Q.iCycles n w = q := (Q.sc n).i_cyclesMk q hq
  have hwz : cyclesMap f n w = z := by
    apply (ModuleCat.mono_iff_injective (R.iCycles n)).mp inferInstance
    have hi := congrArg (fun g => g w) (cyclesMap_i f n)
    change R.iCycles n (cyclesMap f n w) = f.f n (Q.iCycles n w) at hi
    rw [hi, hw]
    have hp := congrArg (fun g => g.f n c)
      (integralRelativeRestriction_projection (Set.compl_subset_compl.mpr hKU))
    change f.f n q = (integralRelativeProjection Kᶜ).f n c at hp
    exact hp.trans hc
  refine ⟨U, hU, hKU, Q.homologyπ n w, ?_⟩
  have he := congrArg (fun g => g w) (homologyπ_naturality (φ := f) (i := n))
  change homologyMap f n (Q.homologyπ n w) = R.homologyπ n (cyclesMap f n w) at he
  rw [hwz, hz] at he
  exact he


def integralContractibleAmbientRelativeBoundaryIso
    (A : Set X) [ContractibleSpace X] (n : Nat) :
    integralRelativeHomology A (n + 2) ≅ integralHomology A (n + 1) := by
  let S := integralPairSequence_shortExact A
  exact S.δIso (n + 2) (n + 1) rfl
    (integral_contractible_homology_isZero X (n + 2) (by omega))
    (integral_contractible_homology_isZero X (n + 1) (by omega))



end Poincare.Topology
end


namespace OMA.MO442154

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Topology
open OMA.S_mo_442154

universe w

private noncomputable def pairChains : TopPair.{w} ⥤ ChainComplex (ModuleCat.{w} ℤ) ℕ where
  obj B := cokernel (integralChains.map B.map)
  map f := cokernel.map _ _ (integralChains.map (TopPair.Hom.snd f))
    (integralChains.map (TopPair.Hom.fst f)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])
  map_id B := by
    change cokernel.map _ _ _ (integralChains.map (𝟙 B.fst)) _ = 𝟙 _
    apply (cancel_epi (cokernel.π _)).mp
    simp only [cokernel.π_desc, Category.comp_id]
    rw [integralChains.map_id, Category.id_comp]
  map_comp f g := by
    apply (cancel_epi (cokernel.π _)).mp
    simp only [cokernel.π_desc, cokernel.π_desc_assoc, Category.assoc]
    change integralChains.map (TopPair.Hom.fst f ≫ TopPair.Hom.fst g) ≫ _ =
      integralChains.map (TopPair.Hom.fst f) ≫ integralChains.map (TopPair.Hom.fst g) ≫ _
    rw [Functor.map_comp, Category.assoc]

private theorem pairChains_π_map {A B : TopPair.{w}} (f : A ⟶ B) :
    cokernel.π (integralChains.map A.map) ≫ pairChains.map f =
      integralChains.map (TopPair.Hom.fst f) ≫ cokernel.π (integralChains.map B.map) :=
  cokernel.π_desc _ _ _

private noncomputable abbrev pairHomology (n : ℕ) : TopPair.{w} ⥤ ModuleCat.{w} ℤ :=
  pairChains ⋙ HomologicalComplex.homologyFunctor _ _ n

private def pairMap {B C : Type w} [TopologicalSpace B] [TopologicalSpace C]
    {A : Set B} {D : Set C} (f : C(B, C)) (hf : MapsTo f A D) :
    TopPair.ofSubset (X := TopCat.of B) A ⟶ TopPair.ofSubset (X := TopCat.of C) D :=
  TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun x : A => ⟨f x, hf x.2⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩) (by rfl)

private theorem pairMap_ext {B C : Type w} [TopologicalSpace B] [TopologicalSpace C]
    {A : Set B} {D : Set C} {f g : TopPair.ofSubset (X := TopCat.of B) A ⟶
      TopPair.ofSubset (X := TopCat.of C) D} (h : ∀ b : B, TopPair.Hom.fst f b =
        TopPair.Hom.fst g b) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext a
    change A at a
    apply Subtype.ext
    exact (TopPair.Hom.w_apply f a).trans ((h a.val).trans (TopPair.Hom.w_apply g a).symm)
  · ext b
    change B at b
    exact h b

private def restrictionToOpenPair {B : Type w} [TopologicalSpace B]
    (U K : Set B) :
    TopPair.ofSubset (X := TopCat.of U) (Subtype.val ⁻¹' Kᶜ) ⟶
      TopPair.ofSubset (X := TopCat.of B) Kᶜ :=
  pairMap ⟨Subtype.val, continuous_subtype_val⟩ fun _ hx => hx

private theorem local_excision {B : Type w} [TopologicalSpace B]
    (K U : Set B) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (n : ℕ) :
    IsIso ((pairHomology n).map (restrictionToOpenPair U K)) := by
  apply Poincare.Topology.integral_open_cover_excision Kᶜ U hK.isOpen_compl hU _ n
  apply Set.eq_univ_iff_forall.mpr
  intro x
  by_cases hx : x ∈ K
  · exact Or.inr (hKU hx)
  · exact Or.inl hx

section
open Poincare.Topology HomologicalComplex
open scoped unitInterval

private theorem relativeMap_comp {B C D : Type w}
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    {A : Set B} {S : Set C} {T : Set D} (f : C(B, C)) (g : C(C, D))
    (hf : MapsTo f A S) (hg : MapsTo g S T) :
    integralRelativeMap f hf ≫ integralRelativeMap g hg =
      integralRelativeMap (g.comp f) (hg.comp hf) := by
  apply (cancel_epi (integralRelativeProjection A)).mp
  rw [← Category.assoc, integralRelativeMap_projection, Category.assoc,
    integralRelativeMap_projection, ← Category.assoc, ← Functor.map_comp,
    integralRelativeMap_projection]
  rfl

private theorem relativeMap_id {B : Type w} [TopologicalSpace B] (A : Set B) :
    integralRelativeMap (ContinuousMap.id B) (A := A) (B := A) (fun _ hx => hx) =
      𝟙 (integralRelativeChains A) := by
  apply (cancel_epi (integralRelativeProjection A)).mp
  erw [integralRelativeMap_projection, Category.comp_id]
  change integralChainsFunctor.map (𝟙 (TopCat.of B)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id integralChainsFunctor, Category.id_comp]

private noncomputable def relativeHomeomorphIso {B C : Type w}
    [TopologicalSpace B] [TopologicalSpace C] (e : B ≃ₜ C)
    {A : Set B} {S : Set C} (h : ∀ x, x ∈ A ↔ e x ∈ S) :
    integralRelativeChains A ≅ integralRelativeChains S where
  hom := integralRelativeMap ⟨e, e.continuous⟩ fun x hx => (h x).mp hx
  inv := integralRelativeMap ⟨e.symm, e.symm.continuous⟩ fun x hx =>
    (h _).mpr (by simpa using hx)
  hom_inv_id := by
    erw [relativeMap_comp, ← relativeMap_id A]
    congr 1
    ext x
    exact e.left_inv x
  inv_hom_id := by
    erw [relativeMap_comp, ← relativeMap_id S]
    congr 1
    ext x
    exact e.right_inv x

private def subspaceMap {B C : Type w} [TopologicalSpace B] [TopologicalSpace C]
    {A : Set B} {S : Set C} (f : C(B, C)) (hf : MapsTo f A S) : C(A, S) :=
  ⟨fun x => ⟨f x.val, hf x.prop⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

private noncomputable def relativeSequenceMap
    {B C : Type w} [TopologicalSpace B] [TopologicalSpace C] {A : Set B} {S : Set C}
    (f : C(B, C)) (hf : MapsTo f A S) : integralPairSequence A ⟶ integralPairSequence S where
  τ₁ := integralChainsFunctor.map (TopCat.ofHom (subspaceMap f hf))
  τ₂ := integralChainsFunctor.map (TopCat.ofHom f)
  τ₃ := integralRelativeMap f hf
  comm₁₂ := by
    change integralChainsFunctor.map (TopCat.ofHom (subspaceMap f hf)) ≫ integralSubspaceChains S =
      integralSubspaceChains A ≫ integralChainsFunctor.map (TopCat.ofHom f)
    unfold integralSubspaceChains
    erw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  comm₂₃ := (integralRelativeMap_projection f hf).symm

private theorem restriction_eq_relative {B : Type w} [TopologicalSpace B]
    {A S : Set B} (n : ℕ) (h : A ⊆ S) :
    relativeHomologyMap n h = homologyMap (integralRelativeRestriction h) n := by
  have he : cokernel.map
      (OMA.S_mo_442154.integralChains.map (subspaceInclusion A))
      (OMA.S_mo_442154.integralChains.map (subspaceInclusion S))
      (integralChainsFunctor.map (TopCat.ofHom
        ⟨Set.inclusion h, continuous_subtype_val.subtype_mk _⟩))
      (𝟙 (Poincare.Topology.integralChains B))
      (by erw [Category.comp_id, ← Functor.map_comp]; rfl) =
      integralRelativeRestriction h := by
    apply (cancel_epi (integralRelativeProjection A)).mp
    have hR := integralRelativeRestriction_projection h
    erw [hR, cokernel.π_desc, Category.id_comp]
    rfl
  exact congrArg (fun f => homologyMap f n) he

private noncomputable def projectionHomotopyEquiv (J : Type) (B : Type w)
    [TopologicalSpace J] [TopologicalSpace B] [ContractibleSpace J] :
    ContinuousMap.HomotopyEquiv (J × B) B :=
  let e := Classical.choice (ContractibleSpace.hequiv (X := J) (Y := Unit))
  (e.prodCongr (ContinuousMap.HomotopyEquiv.refl B)).trans
    (Homeomorph.uniqueProd Unit B).toHomotopyEquiv

private theorem relativeHomology_homotopy {B C : Type w}
    [TopologicalSpace B] [TopologicalSpace C] {A : Set B} {S : Set C}
    {f g : C(B, C)} (hf : MapsTo f A S) (hg : MapsTo g A S)
    (H : ContinuousMap.Homotopy f g) (hH : ∀ t x, x ∈ A → H (t, x) ∈ S) (n : ℕ) :
    homologyMap (integralRelativeMap f hf) n = homologyMap (integralRelativeMap g hg) n := by
  let T : Set (unitInterval × B) := Prod.snd ⁻¹' A
  let p : C(unitInterval × B, B) := ⟨Prod.snd, continuous_snd⟩
  let hp : MapsTo p T A := fun _ hx => hx
  let pm := integralRelativeMap p hp
  let j (t : unitInterval) : integralRelativeChains A ⟶ integralRelativeChains T :=
    integralRelativeMap ⟨fun x => (t, x), continuous_const.prodMk continuous_id⟩ fun _ hx => hx
  let k := integralRelativeMap H.toContinuousMap (A := T) (B := S) fun x hx => hH x.1 x.2 hx
  let φ := relativeSequenceMap p hp
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  have h₂ : QuasiIso φ.τ₂ := by
    erw [quasiIso_iff]
    intro m
    erw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (integralHomologyIsoOfHomotopyEquiv
      (projectionHomotopyEquiv unitInterval B) m).hom
    infer_instance
  let e : T ≃ₜ unitInterval × A := {
    toFun := fun x : T => (x.val.1, ⟨x.val.2, x.prop⟩)
    invFun := fun x : unitInterval × A => ⟨(x.1, x.2.val), x.2.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
  have h₁ : QuasiIso φ.τ₁ := by
    erw [quasiIso_iff]
    intro m
    erw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (integralHomologyIsoOfHomotopyEquiv
      (e.toHomotopyEquiv.trans (projectionHomotopyEquiv unitInterval A)) m).hom
    infer_instance
  have hi : IsIso (homologyMap pm n) := by
    have h := HomologySequence.quasiIso_τ₃ φ (integralPairSequence_shortExact T)
      (integralPairSequence_shortExact A) h₁ h₂
    erw [quasiIso_iff] at h
    exact (quasiIsoAt_iff_isIso_homologyMap φ.τ₃ n).mp (h n)
  have hleft (t : unitInterval) : j t ≫ pm = 𝟙 (integralRelativeChains A) := by
    dsimp only [j, pm]
    erw [relativeMap_comp]
    exact relativeMap_id A
  have hj : homologyMap (j 0) n = homologyMap (j 1) n := by
    apply (cancel_mono (homologyMap pm n)).mp
    erw [← homologyMap_comp, ← homologyMap_comp, hleft, hleft]
  have h0 : j 0 ≫ k = integralRelativeMap f hf := by
    dsimp only [j, k]
    erw [relativeMap_comp]
    congr 1
    ext x
    exact H.map_zero_left x
  have h1 : j 1 ≫ k = integralRelativeMap g hg := by
    dsimp only [j, k]
    erw [relativeMap_comp]
    congr 1
    ext x
    exact H.map_one_left x
  calc
    _ = homologyMap (j 0 ≫ k) n := congrArg (fun f => homologyMap f n) h0.symm
    _ = homologyMap (j 0) n ≫ homologyMap k n := homologyMap_comp _ _ _
    _ = homologyMap (j 1) n ≫ homologyMap k n := congrArg (· ≫ homologyMap k n) hj
    _ = homologyMap (j 1 ≫ k) n := (homologyMap_comp _ _ _).symm
    _ = _ := congrArg (fun f => homologyMap f n) h1
end

section
open Poincare.Topology HomologicalComplex

private abbrev liftModule := ModuleCat.uliftFunctor.{w, 0} ℤ

private abbrev liftComplex :=
  (liftModule.{w}).mapHomologicalComplex (ComplexShape.down ℕ)

private def liftSimplex (B : Type) [TopologicalSpace B] (n : ℕ) :
    C(integralSimplex n, B) ≃ C(integralSimplex n, ULift.{w} B) where
  toFun s := ⟨fun x => ULift.up (s x), continuous_uliftUp.comp s.continuous⟩
  invFun s := ⟨fun x => (s x).down, continuous_uliftDown.comp s.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def liftCoeffs : ULift.{0} ℤ ≃ₗ[ℤ] ULift.{w} ℤ :=
  ULift.moduleEquiv.trans ULift.moduleEquiv.symm

private noncomputable def liftChainsDegree (B : Type) [TopologicalSpace B] (n : ℕ) :
    ((liftComplex.{w}).obj (Poincare.Topology.integralChains B)).X n ≅
      (Poincare.Topology.integralChains (ULift.{w} B)).X n :=
  (ULift.moduleEquiv.trans ((integralChainCoordinates B n).trans
    ((Finsupp.domLCongr (liftSimplex B n)).trans
      ((Finsupp.mapRange.linearEquiv liftCoeffs).trans
        (integralChainCoordinates (ULift.{w} B) n).symm)))).toModuleIso

private theorem liftChainsDegree_generator {B : Type} [TopologicalSpace B] (n : ℕ)
    (s : C(integralSimplex n, B)) (a : ULift.{0} ℤ) :
    (liftChainsDegree.{w} B n).hom (ULift.up (integralSingularGenerator s a)) =
      integralSingularGenerator (liftSimplex B n s) (liftCoeffs a) := by
  apply (integralChainCoordinates (ULift.{w} B) n).injective
  rw [integralChainCoordinates_generator]
  change (integralChainCoordinates (ULift.{w} B) n)
    ((integralChainCoordinates (ULift.{w} B) n).symm
      (Finsupp.mapRange.linearEquiv liftCoeffs (Finsupp.domLCongr (liftSimplex B n)
        (integralChainCoordinates B n (integralSingularGenerator s a))))) = _
  rw [LinearEquiv.apply_symm_apply, integralChainCoordinates_generator,
    Finsupp.domLCongr_single]
  simp [Finsupp.mapRange.linearEquiv_apply]

private theorem lifted_chain_hom_ext {B : Type} [TopologicalSpace B] (n : ℕ)
    {D : ModuleCat.{w} ℤ}
    {f g : ((liftComplex.{w}).obj (Poincare.Topology.integralChains B)).X n ⟶ D}
    (h : ∀ (s : C(integralSimplex n, B)) (a : ULift.{0} ℤ),
      f (ULift.up (integralSingularGenerator s a)) = g (ULift.up (integralSingularGenerator s a))) :
    f = g := by
  ext ⟨c⟩
  change f (ULift.up c) = g (ULift.up c)
  have hc := integral_chain_finite_representation n c
  conv_lhs => rw [hc]
  conv_rhs => rw [hc]
  let up : (Poincare.Topology.integralChains B).X n →+
      ((liftComplex.{w}).obj (Poincare.Topology.integralChains B)).X n :=
    AddEquiv.ulift.symm.toAddMonoidHom
  change f.hom (up (∑ s ∈ _, _)) = g.hom (up (∑ s ∈ _, _))
  simp only [map_sum]
  exact Finset.sum_congr rfl fun s _ => h s _

private noncomputable def liftChainsIso (B : Type) [TopologicalSpace B] :
    (liftComplex.{w}).obj (Poincare.Topology.integralChains B) ≅
      Poincare.Topology.integralChains (ULift.{w} B) :=
  HomologicalComplex.Hom.isoOfComponents (liftChainsDegree B) (by
    intro i j hij
    change j + 1 = i at hij
    subst i
    apply lifted_chain_hom_ext
    intro s a
    change (Poincare.Topology.integralChains (ULift.{w} B)).d (j + 1) j
      ((liftChainsDegree B (j + 1)).hom (ULift.up (integralSingularGenerator s a))) =
      (liftChainsDegree B j).hom
        (ULift.up ((Poincare.Topology.integralChains B).d (j + 1) j (integralSingularGenerator s a)))
    rw [liftChainsDegree_generator]
    rw [← ModuleCat.comp_apply, integralSingularGenerator_boundary]
    have h := congrArg (fun f => f a) (integralSingularGenerator_boundary s)
    change (Poincare.Topology.integralChains B).d (j + 1) j (integralSingularGenerator s a) = _ at h
    rw [h]
    let e := liftChainsDegree.{w} B j
    let up : (Poincare.Topology.integralChains B).X j →+
        ((liftComplex.{w}).obj (Poincare.Topology.integralChains B)).X j :=
      AddEquiv.ulift.symm.toAddMonoidHom
    change _ = e.hom.hom (up _)
    simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, Pi.smul_apply,
      LinearMap.smul_apply, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    change ((-1 : ℤ) ^ k.val) • integralSingularGenerator
      ((liftSimplex B (j + 1) s).comp (integralSimplexFace j k)) (liftCoeffs a) =
      e.hom.hom (up (((-1 : ℤ) ^ k.val) • integralSingularGenerator
        (s.comp (integralSimplexFace j k)) a))
    simp only [map_zsmul]
    apply congrArg (fun x => ((-1 : ℤ) ^ k.val) • x)
    exact (liftChainsDegree_generator j (s.comp (integralSimplexFace j k)) a).symm)

private def liftContinuous {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B, C)) : C(ULift.{w} B, ULift.{w} C) :=
  ⟨ULift.map f, continuous_uliftMap f f.continuous⟩

private theorem liftChainsIso_natural {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    (f : C(B, C)) :
    (liftChainsIso B).hom ≫ integralChainsFunctor.map (TopCat.ofHom (liftContinuous f)) =
      (liftComplex.{w}).map (integralChainsFunctor.map (TopCat.ofHom f)) ≫ (liftChainsIso C).hom := by
  ext n : 1
  apply lifted_chain_hom_ext
  intro s a
  change (integralChainsFunctor.map (TopCat.ofHom (liftContinuous f))).f n
    ((liftChainsDegree.{w} B n).hom (ULift.up (integralSingularGenerator s a))) =
    (liftChainsDegree C n).hom (ULift.up ((integralChainsFunctor.map (TopCat.ofHom f)).f n
      (integralSingularGenerator s a)))
  rw [liftChainsDegree_generator, ← ModuleCat.comp_apply, integralSingularGenerator_map,
    ← ModuleCat.comp_apply, integralSingularGenerator_map, liftChainsDegree_generator]
  rfl
end

section
open Poincare.Topology HomologicalComplex

private noncomputable abbrev singularH (n : ℕ) : TopCat.{w} ⥤ ModuleCat.{w} ℤ :=
  integralChainsFunctor ⋙ homologyFunctor _ _ n

private def wedgeInclusion {ι : Type} (i : ι) : C(SphereTwo, WedgeOfSpheres ι) :=
  ⟨fun a => Quotient.mk _ ⟨i, a⟩,
    continuous_quotient_mk'.comp (continuous_sigmaMk (σ := fun _ : ι => SphereTwo) (i := i))⟩

private noncomputable def wedgeProjection {ι : Type} (i : ι) : C(WedgeOfSpheres ι, SphereTwo) := by
  classical
  let f (a : Σ _ : ι, SphereTwo) : SphereTwo := if a.1 = i then a.2 else sphereBasepoint
  let g : WedgeOfSpheres ι → SphereTwo := Quotient.lift f (by
    intro a b hab
    change a = b ∨ (a.2 = sphereBasepoint ∧ b.2 = sphereBasepoint) at hab
    rcases hab with rfl | ⟨ha, hb⟩
    · rfl
    · simp [f, ha, hb])
  refine ⟨g, isQuotientMap_quotient_mk'.continuous_iff.mpr ?_⟩
  apply continuous_sigma
  intro j
  change Continuous (fun x : SphereTwo => if j = i then x else sphereBasepoint)
  split_ifs
  · exact continuous_id
  · exact continuous_const

private theorem wedge_homology_not_finite {ι : Type} [Infinite ι] :
    ¬ Module.Finite ℤ (integralHomology (WedgeOfSpheres ι) 2) := by
  classical
  let e : ℤ ≃ₗ[ℤ] integralHomology SphereTwo 2 :=
    ULift.moduleEquiv.symm.trans integralSphereH2Iso.symm.toLinearEquiv
  let gen := e 1
  let F := singularH 2
  let c (i : ι) := F.map (TopCat.ofHom (wedgeInclusion i)) gen
  let p (i : ι) := F.map (TopCat.ofHom (wedgeProjection i))
  have hdiag (i : ι) : p i (c i) = gen := by
    have h : TopCat.ofHom (wedgeInclusion i) ≫ TopCat.ofHom (wedgeProjection i)
        = 𝟙 (TopCat.of SphereTwo) := by
      ext a : 1
      change (if i = i then a else sphereBasepoint) = a
      simp
    change (F.map (TopCat.ofHom (wedgeInclusion i)) ≫ F.map (TopCat.ofHom (wedgeProjection i))) gen = gen
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
    rfl
  have hoff (i j : ι) (hij : i ≠ j) : p i (c j) = 0 := by
    let a := TopCat.ofHom (ContinuousMap.const SphereTwo ())
    let b := TopCat.ofHom (ContinuousMap.const Unit sphereBasepoint)
    have h : TopCat.ofHom (wedgeInclusion j) ≫ TopCat.ofHom (wedgeProjection i) = a ≫ b := by
      ext x : 1
      change (if j = i then x else sphereBasepoint) = sphereBasepoint
      exact if_neg hij.symm
    have hz := integral_contractible_homology_isZero Unit 2 (by decide)
    have hza : F.map a = 0 := hz.eq_of_tgt _ _
    change (F.map (TopCat.ofHom (wedgeInclusion j)) ≫ F.map (TopCat.ofHom (wedgeProjection i))) gen = 0
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp, hza, zero_comp]
    rfl
  have hind : LinearIndependent ℤ c := by
    apply linearIndependent_iff'.mpr
    intro s k hk i hi
    let q : F.obj (TopCat.of (WedgeOfSpheres ι)) →ₗ[ℤ] ℤ :=
      e.symm.toLinearMap.comp (p i).hom
    have h : ∑ j ∈ s, k j • q (c j) = 0 := by
      simpa only [map_sum, map_smul, map_zero] using congrArg q hk
    have hq (j : ι) (hij : i ≠ j) : q (c j) = 0 := by
      change e.symm (p i (c j)) = 0
      rw [hoff i j hij]
      exact e.symm.map_zero
    have hiq : q (c i) = 1 := by
      change e.symm (p i (c i)) = 1
      rw [hdiag]
      exact e.symm_apply_apply 1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hq j hj.symm, smul_zero])
      (fun hn => (hn hi).elim), hiq, zsmul_eq_mul, mul_one] at h
    exact h
  intro h
  letI : Module.Finite ℤ (F.obj (TopCat.of (WedgeOfSpheres ι))) := h
  exact Module.Finite.not_linearIndependent_of_infinite c hind
end

section
open Poincare.Topology HomologicalComplex

private noncomputable def homologyOfLiftComplex (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    C.homology n ≃ₗ[ℤ] ((liftComplex.{w}).obj C).homology n :=
  ULift.moduleEquiv.symm.trans (((C.sc n).mapHomologyIso (liftModule.{w})).symm.toLinearEquiv)

private noncomputable def liftHomologyEquiv (B : Type) [TopologicalSpace B] (n : ℕ) :
    integralHomology B n ≃ₗ[ℤ] integralHomology (ULift.{w} B) n :=
  (homologyOfLiftComplex (Poincare.Topology.integralChains B) n).trans
    (((homologyFunctor _ _ n).mapIso (liftChainsIso B)).toLinearEquiv)

private abbrev liftSet {B : Type} (A : Set B) : Set (ULift.{w} B) := ULift.down ⁻¹' A

private def liftSetHomeomorph {B : Type} [TopologicalSpace B] (A : Set B) :
    ULift.{w} A ≃ₜ liftSet.{w} A where
  toFun x := ⟨ULift.up x.down.val, x.down.prop⟩
  invFun x := ULift.up ⟨x.val.down, x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _
  continuous_invFun := continuous_uliftUp.comp ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _)

private noncomputable def liftRelativeChainsIso {B : Type} [TopologicalSpace B] (A : Set B) :
    (liftComplex.{w}).obj (Poincare.Topology.integralRelativeChains A) ≅
      Poincare.Topology.integralRelativeChains (liftSet.{w} A) := by
  let f := integralSubspaceChains A
  let g := integralSubspaceChains (liftSet.{w} A)
  let i := liftChainsIso.{w} A ≪≫ integralChainsFunctor.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of (ULift.{w} A)) (Y := TopCat.of (liftSet.{w} A))
      (liftSetHomeomorph.{w} A))
  let j := liftChainsIso.{w} B
  have h : (liftComplex.{w}).map f ≫ j.hom = i.hom ≫ g := by
    have hn := liftChainsIso_natural.{w} (⟨Subtype.val, continuous_subtype_val⟩ : C(A,B))
    change (liftComplex.{w}).map f ≫ j.hom =
      (liftChainsIso.{w} A).hom ≫ integralChainsFunctor.map (TopCat.ofHom
        ⟨liftSetHomeomorph.{w} A, (liftSetHomeomorph.{w} A).continuous⟩) ≫ g
    dsimp only [f, j, integralSubspaceChains]
    calc
      _ = _ := hn.symm
      _ = _ := by
        congr 1
        dsimp only [g, integralSubspaceChains]
        rw [← CategoryTheory.Functor.map_comp]
        rfl
  exact (PreservesCokernel.iso (liftComplex.{w}) f) ≪≫
    (cokernel.mapIso _ _ i j h)

private noncomputable def liftRelativeHomologyEquiv {B : Type} [TopologicalSpace B]
    (A : Set B) (n : ℕ) : integralRelativeHomology A n ≃ₗ[ℤ]
      integralRelativeHomology (liftSet.{w} A) n :=
  (homologyOfLiftComplex (Poincare.Topology.integralRelativeChains A) n).trans
    (((homologyFunctor _ _ n).mapIso (liftRelativeChainsIso A)).toLinearEquiv)
end

section
open Poincare.Topology HomologicalComplex

private noncomputable abbrev absHomology (n : ℕ) : TopCat.{w} ⥤ ModuleCat.{w} ℤ :=
  integralChainsFunctor ⋙ homologyFunctor _ _ n

private theorem cover_homology_surjects
    {B Z : Type w} [TopologicalSpace B] [TopologicalSpace Z]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ)
    (p : C(((Subtype.val : V → B) ⁻¹' U), Z))
    (a b : C(Z, ((Subtype.val : V → B) ⁻¹' U)))
    (c : Z) (h₁ : ∀ z, p (a z) = z) (h₂ : ∀ z, p (b z) = c)
    (hA : let f : C(((Subtype.val : V → B) ⁻¹' U), U) :=
        ⟨fun x => ⟨x.val.val, x.prop⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      (f.comp a).Homotopic (f.comp b))
    (hB : let f : C(((Subtype.val : V → B) ⁻¹' U), V) :=
        ⟨Subtype.val, continuous_subtype_val⟩
      (f.comp a).Homotopic (f.comp b)) :
    ∃ f : integralHomology B 3 ⟶ integralHomology Z 2, Function.Surjective f := by
  let T : Set V := (Subtype.val : V → B) ⁻¹' U
  let i : C(V, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let fV : C(T, V) := ⟨Subtype.val, continuous_subtype_val⟩
  let fU : C(T, U) := subspaceMap i (fun _ hx => hx)
  let m := relativeSequenceMap (A := T) (S := U) i (fun _ hx => hx)
  let s := integralPairSequence_shortExact T
  let t := integralPairSequence_shortExact U
  let em : integralRelativeHomology T 3 ⟶ integralRelativeHomology U 3 := homologyMap m.τ₃ 3
  letI : IsIso em := integral_open_cover_excision U V hU hV hcov 3
  let F := absHomology 2
  refine ⟨integralToRelativeHomology U 3 ≫ inv em ≫ s.δ 3 2 rfl ≫ F.map (TopCat.ofHom p), ?_⟩
  intro z
  let x : integralHomology T 2 := F.map (TopCat.ofHom a) z - F.map (TopCat.ofHom b) z
  have hdiff₀ {D : Type w} [TopologicalSpace D] (f : TopCat.of T ⟶ TopCat.of D)
      (h : TopCat.Homotopy (TopCat.ofHom a ≫ f) (TopCat.ofHom b ≫ f)) :
      F.map f x = 0 := by
    have he := h.congr_homologyMap_singularChainComplexFunctor integralCoefficient 2
    change F.map (TopCat.ofHom a ≫ f) = F.map (TopCat.ofHom b ≫ f) at he
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at he
    have hx := congrArg (fun k => k z) he
    change F.map f (F.map (TopCat.ofHom a) z) = F.map f (F.map (TopCat.ofHom b) z) at hx
    change (F.map f).hom (_ - _) = 0
    rw [map_sub, hx, sub_self]
  obtain ⟨r, hr⟩ := (ShortComplex.moduleCat_exact_iff _).mp (s.homology_exact₁ 3 2 rfl)
    x (hdiff₀ (TopCat.ofHom fV) (Classical.choice hB))
  have hn := HomologySequence.δ_naturality m s t 3 2 rfl
  have hn' := congrArg (fun k => k r) hn.symm
  change t.δ 3 2 rfl (em r) = F.map (TopCat.ofHom fU) (s.δ 3 2 rfl r) at hn'
  rw [hr] at hn'
  have hzero : t.δ 3 2 rfl (em r) = 0 := by
    rw [hn']
    exact hdiff₀ (TopCat.ofHom fU) (Classical.choice hA)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (t.homology_exact₃ 3 2 rfl) (em r) hzero
  refine ⟨y, ?_⟩
  change F.map (TopCat.ofHom p) (s.δ 3 2 rfl (inv em (integralToRelativeHomology U 3 y))) = z
  change integralToRelativeHomology U 3 y = em r at hy
  have hinv : inv em (em r) = r := (asIso em).toLinearEquiv.symm_apply_apply _
  rw [hy, hinv, hr]
  change (F.map (TopCat.ofHom p)).hom (_ - _) = z
  rw [map_sub]
  change (F.map (TopCat.ofHom a) ≫ F.map (TopCat.ofHom p)) z -
    (F.map (TopCat.ofHom b) ≫ F.map (TopCat.ofHom p)) z = z
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have he₁ : TopCat.ofHom a ≫ TopCat.ofHom p = 𝟙 (TopCat.of Z) := by
    ext y
    exact h₁ y
  let k : TopCat.of Z ⟶ TopCat.of (ULift.{w} Unit) :=
    TopCat.ofHom (ContinuousMap.const Z (ULift.up ()))
  let l : TopCat.of (ULift.{w} Unit) ⟶ TopCat.of Z :=
    TopCat.ofHom (ContinuousMap.const (ULift.{w} Unit) c)
  have he₂ : TopCat.ofHom b ≫ TopCat.ofHom p = k ≫ l := by
    ext y
    exact h₂ y
  have hz := integral_contractible_homology_isZero (ULift.{w} Unit) 2 (by decide)
  have hk : F.map k = 0 := hz.eq_of_tgt _ _
  rw [he₁, he₂, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp, hk, zero_comp]
  change z - 0 = z
  exact sub_zero z
end
section
open Poincare.Topology HomologicalComplex
open scoped unitInterval

private abbrev Circle := AddCircle (1 : ℝ)

private noncomputable def circleChart (d : ℝ) : OpenPartialHomeomorph ℝ Circle :=
  AddCircle.openPartialHomeomorphCoe 1 d

private theorem circle_arc_homotopic {Z : Type} [TopologicalSpace Z] (d a b : ℝ)
    (ha : a ∈ (circleChart d).source) (hb : b ∈ (circleChart d).source) :
    let U : Set (Circle × Z) := (circleChart d).target ×ˢ univ
    let i (t : ℝ) (ht : t ∈ (circleChart d).source) : C(Z, U) :=
      ⟨fun z => ⟨((t : Circle), z), (circleChart d).map_source ht, mem_univ z⟩,
        (continuous_const.prodMk continuous_id).subtype_mk _⟩
    (i a ha).Homotopic (i b hb) := by
  dsimp only
  let v (r : unitInterval × Z) : ℝ := (1 - (r.1 : ℝ)) * a + (r.1 : ℝ) * b
  have hv (r : unitInterval × Z) : v r ∈ (circleChart d).source :=
    convex_Ioo d (d + 1) ha hb (sub_nonneg.mpr r.1.prop.2) r.1.prop.1 (sub_add_cancel _ _)
  refine ⟨{toFun := fun r => ⟨((v r : Circle), r.2), (circleChart d).map_source (hv r), mem_univ r.2⟩
           continuous_toFun := (((AddCircle.continuous_mk' 1).comp
             (by unfold v; fun_prop)).prodMk continuous_snd).subtype_mk _
           map_zero_left := fun z => Subtype.ext (by simp [v])
           map_one_left := fun z => Subtype.ext (by simp [v])}⟩

private theorem circle_product_homology_surjects {Z : Type} [TopologicalSpace Z] (z₀ : Z) :
    ∃ f : integralHomology (Circle × Z) 3 ⟶ integralHomology Z 2, Function.Surjective f := by
  let e := circleChart 0
  let e' := circleChart (1/2)
  let U : Set (Circle × Z) := e.target ×ˢ univ
  let V : Set (Circle × Z) := e'.target ×ˢ univ
  let T : Set V := Subtype.val ⁻¹' U
  let l : ℝ := 1/4
  let r : ℝ := 3/4
  have hl₀ : l ∈ e.source := ⟨by norm_num [l], by norm_num [l]⟩
  have hr₀ : r ∈ e.source := ⟨by norm_num [r], by norm_num [r]⟩
  have hl₁ : l+1 ∈ e'.source := ⟨by norm_num [l], by norm_num [l]⟩
  have hr₁ : r ∈ e'.source := ⟨by norm_num [r], by norm_num [r]⟩
  have hl : ((l + 1 : ℝ) : Circle) = l := by
    rw [AddCircle.coe_add]
    simp
  have hcirc : (0 : Circle) ≠ ((1/2 : ℝ) : Circle) := by
    change ((0 : ℝ) : Circle) ≠ ((1/2 : ℝ) : Circle)
    intro he
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := 1)
      (show (0 : ℝ) ∈ Ico 0 (0+1) by norm_num)
      (show (1/2 : ℝ) ∈ Ico 0 (0+1) by norm_num)).mp he
    norm_num at h
  have hcov : U ∪ V = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases h : x.1 = (0 : Circle)
    · exact Or.inr ⟨show x.1 ≠ ((1/2 : ℝ) : Circle) from h ▸ hcirc, mem_univ x.2⟩
    · exact Or.inl ⟨show x.1 ≠ ((0 : ℝ) : Circle) from by simpa using h, mem_univ x.2⟩
  let j₁ : C(Z,T) :=
    ⟨fun z => ⟨⟨((l : Circle), z), hl ▸ e'.map_source hl₁, mem_univ z⟩,
        e.map_source hl₀, mem_univ z⟩,
      ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩
  let j₂ : C(Z,T) :=
    ⟨fun z => ⟨⟨((r : Circle), z), e'.map_source hr₁, mem_univ z⟩,
        e.map_source hr₀, mem_univ z⟩,
      ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _⟩
  let co : C(T,ℝ) := ⟨fun x => e.symm x.val.val.1, by
    apply e.symm.continuousOn.comp_continuous (continuous_subtype_val.comp
      continuous_subtype_val).fst
    exact fun x => x.prop.1⟩
  have hn (x : T) : co x ≠ 1/2 := by
    intro h
    have he := e.right_inv x.prop.1
    change ((co x : ℝ) : Circle) = x.val.val.1 at he
    rw [h] at he
    exact x.val.prop.1 he.symm
  let p : C(T,Z) := ⟨fun x => if co x < 1/2 then x.val.val.2 else z₀, by
    apply Continuous.if
    · exact fun x hx => (hn x ((frontier_lt_subset_eq co.continuous continuous_const) hx)).elim
    · exact continuous_subtype_val.snd.comp continuous_subtype_val
    · exact continuous_const⟩
  apply cover_homology_surjects U V (e.open_target.prod isOpen_univ)
     (e'.open_target.prod isOpen_univ) hcov p j₁ j₂ z₀
  · intro z
    change (if e.symm (l : Circle) < 1/2 then z else z₀) = z
    rw [show e.symm (l : Circle) = l from e.left_inv hl₀, if_pos (by norm_num [l])]
  · intro z
    change (if e.symm (r : Circle) < 1/2 then z else z₀) = z₀
    rw [show e.symm (r : Circle) = r from e.left_inv hr₀, if_neg (by norm_num [r])]
  · exact circle_arc_homotopic 0 l r hl₀ hr₀
  · have h := circle_arc_homotopic (1/2) (l+1) r hl₁ hr₁ (Z := Z)
    dsimp only at h ⊢
    convert h using 1
    all_goals
      ext z : 1
      apply Subtype.ext
      first | exact Prod.ext hl.symm rfl | rfl
end

open Set Topology Filter
open OMA.S_mo_442154

private abbrev punctures : Set (ℝ × (ℝ × ℝ)) :=
  Set.range (fun n : ℤ => (n : ℝ)) ×ˢ ({0} : Set (ℝ × ℝ))

private theorem punctures_closed : IsClosed punctures :=
  Real.isClosed_range_intCast.prod isClosed_singleton

private abbrev P := ↥puncturesᶜ
private abbrev X := ℝ × P
private abbrev G := Multiplicative ℤ
private abbrev Y := AddCircle (1 : ℝ) × P

private instance translationAction : MulAction G X where
  smul g x := ((g.toAdd : ℝ) + x.1, x.2)
  one_smul x := by change (((1 : G).toAdd : ℝ) + x.1, x.2) = x; simp
  mul_smul g h x := by
    change (((g.toAdd + h.toAdd : ℤ) : ℝ) + x.1, x.2) =
      ((g.toAdd : ℝ) + ((h.toAdd : ℝ) + x.1), x.2)
    rw [Int.cast_add, add_assoc]

private abbrev Q := Quotient (MulAction.orbitRel G X)

private def projection : X → Y := Prod.map (fun x : ℝ => (x : AddCircle (1 : ℝ))) id

private theorem projection_cover : IsQuotientCoveringMap projection G where
  toIsQuotientMap := by
    have h := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
    exact (h.isOpenQuotientMap.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (h.continuous.prodMap continuous_id) (h.surjective.prodMap Function.surjective_id)
  continuous_const_smul g := (continuous_const.add continuous_fst).prodMk continuous_snd
  apply_eq_iff_mem_orbit {x y} := by
    change ((x.1 : AddCircle (1 : ℝ)), x.2) = ((y.1 : AddCircle (1 : ℝ)), y.2) ↔
      ∃ g : G, g • y = x
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h, hp⟩
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
      obtain ⟨g, hg⟩ := h
      simp only [zsmul_eq_mul, mul_one] at hg
      refine ⟨Multiplicative.ofAdd g, Prod.ext ?_ hp.symm⟩
      change (g : ℝ) + y.1 = x.1
      linarith
    · rintro ⟨g, hg⟩
      have h₁ : (g.toAdd : ℝ) + y.1 = x.1 := congrArg Prod.fst hg
      refine ⟨?_, (congrArg Prod.snd hg).symm⟩
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨g.toAdd, by simp only [zsmul_eq_mul, mul_one]; linarith⟩
  disjoint x := by
    let U : Set X := Ioo (x.1 - 1 / 3) (x.1 + 1 / 3) ×ˢ univ
    have hx : x ∈ U := ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
    refine ⟨U, (isOpen_Ioo.prod isOpen_univ).mem_nhds hx, ?_⟩
    rintro g ⟨z, ⟨y, hy, rfl⟩, hz⟩
    have hy₁ : x.1 - 1 / 3 < y.1 := hy.1.1
    have hy₂ : y.1 < x.1 + 1 / 3 := hy.1.2
    have hz₁ : x.1 - 1 / 3 < (g.toAdd : ℝ) + y.1 := hz.1.1
    have hz₂ : (g.toAdd : ℝ) + y.1 < x.1 + 1 / 3 := hz.1.2
    have hlo : (-1 : ℝ) < g.toAdd := by linarith
    have hhi : (g.toAdd : ℝ) < 1 := by linarith
    have hlo' : -1 < g.toAdd := by exact_mod_cast hlo
    have hhi' : g.toAdd < 1 := by exact_mod_cast hhi
    change g.toAdd = 0
    omega

private def quotientProjection : Q → Y :=
  Quotient.lift projection fun _ _ h => projection_cover.apply_eq_iff_mem_orbit.mpr h

private noncomputable def quotientHomeomorph : Q ≃ₜ Y := by
  have hq : IsQuotientMap quotientProjection :=
    IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quotient_mk'
      projection_cover.toIsQuotientMap
  have hi : Function.Injective quotientProjection := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b h => Quotient.sound ?_
    exact projection_cover.apply_eq_iff_mem_orbit.mp h
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq, hi⟩).homeomorph _

private theorem quotient_cover : IsCoveringMap (Quotient.mk (MulAction.orbitRel G X) : X → Q) := by
  apply (IsQuotientCoveringMap.homeomorph_comp_iff (G := G) quotientHomeomorph).mp
    (show IsQuotientCoveringMap (quotientHomeomorph ∘ Quotient.mk _) G from projection_cover)
    |>.isCoveringMap

private theorem fg_G : Group.FG G := by
  infer_instance

private def sample (t : ℝ) : P :=
  ⟨(0, (1, t)), by
    intro h
    have he : (1 : ℝ) = 0 := congrArg Prod.fst (mem_singleton_iff.mp h.2)
    exact one_ne_zero he⟩

private instance : Nonempty P := ⟨sample 0⟩

private noncomputable def coordinates :
    (ℝ × (ℝ × (ℝ × ℝ))) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
  let e : (ℝ × (ℝ × (ℝ × ℝ))) ≃ₜ (Fin 4 → ℝ) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
      invFun := fun x => (x 0, x 1, x 2, x 3)
      left_inv := fun _ => rfl
      right_inv := by intro x; funext i; fin_cases i <;> rfl
      continuous_toFun := by
        apply continuous_pi
        intro i
        fin_cases i <;> simp <;> fun_prop
      continuous_invFun := by fun_prop }
  e.trans (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm

private noncomputable def chart_X : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X :=
  (coordinates.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap punctures_closed.isOpen_compl.isOpenEmbedding_subtypeVal)
    ).singletonChartedSpace

private noncomputable def chart_Q : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q :=
  letI := chart_X
  quotient_cover.isLocalHomeomorph.chartedSpace Quotient.mk_surjective

private theorem not_compact_P : ¬ CompactSpace P := by
  intro hp
  let f : P → ℝ := fun p => p.val.2.2
  have hf : Continuous f := continuous_subtype_val.snd.snd
  have hfs : Function.Surjective f := fun t => ⟨sample t, rfl⟩
  haveI := hfs.compactSpace hf
  exact not_bddAbove_univ (isCompact_univ (X := ℝ)).bddAbove

private theorem not_compact_X : ¬ CompactSpace X := by
  intro hc
  exact not_compact_P (Function.Surjective.compactSpace (continuous_snd : Continuous (Prod.snd : X → P)) (fun p => ⟨(0, p), rfl⟩))

private theorem not_compact_Q : ¬ CompactSpace Q := by
  intro hc
  haveI : CompactSpace Y :=
    quotientHomeomorph.surjective.compactSpace quotientHomeomorph.continuous
  exact not_compact_P (Function.Surjective.compactSpace (continuous_snd : Continuous (Prod.snd : Y → P)) (fun p => ⟨(0, p), rfl⟩))

private theorem manifold_X (h : TopologicallyOrientable4 X) :
    IsNoncompactOrientableFourManifold X :=
  ⟨inferInstance, inferInstance, ⟨chart_X⟩, not_compact_X, h⟩

private theorem manifold_Q (h : TopologicallyOrientable4 Q) :
    IsNoncompactOrientableFourManifold Q :=
  ⟨quotientHomeomorph.symm.t2Space, quotientHomeomorph.secondCountableTopology,
    ⟨chart_Q⟩, not_compact_Q, h⟩

universe u v

private abbrev LiftX := ULift.{u} X
private abbrev LiftG := ULift.{v} G

private instance liftedTranslationAction : MulAction LiftG.{v} LiftX.{u} where
  smul g x := ULift.up (g.down • x.down)
  one_smul x := by
    change ULift.up ((1 : G) • x.down) = x
    rw [one_smul]
  mul_smul g h x := by
    change ULift.up ((g.down * h.down) • x.down) = ULift.up (g.down • (h.down • x.down))
    rw [mul_smul]

private abbrev LiftQ := Quotient (MulAction.orbitRel LiftG.{v} LiftX.{u})

private def liftedQuotientProjection : LiftQ.{u,v} → Q :=
  Quotient.lift (fun x : LiftX.{u} => Quotient.mk _ x.down)
    (by rintro a b ⟨g, hg⟩; exact Quotient.sound ⟨g.down, congrArg ULift.down hg⟩)

private noncomputable def liftedQuotientHomeomorph : LiftQ.{u,v} ≃ₜ Q := by
  have hq : IsQuotientMap liftedQuotientProjection :=
    IsQuotientMap.of_comp_isQuotientMap isQuotientMap_quotient_mk'
      (isQuotientMap_quotient_mk'.comp (Homeomorph.ulift (X := X)).isQuotientMap)
  have hi : Function.Injective (liftedQuotientProjection : LiftQ.{u,v} → Q) := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b h => Quotient.sound ?_
    have h' : Quotient.mk (MulAction.orbitRel G X) a.down = Quotient.mk _ b.down := h
    obtain ⟨g, hg⟩ := Quotient.exact h'
    exact ⟨ULift.up g, ULift.ext _ _ hg⟩
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq, hi⟩).homeomorph _

private theorem lifted_quotient_cover :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel LiftG.{v} LiftX.{u}) : LiftX.{u} → LiftQ.{u,v}) :=
  (IsCoveringMap.homeomorph_comp_iff liftedQuotientHomeomorph).mp
    (quotient_cover.comp_homeomorph Homeomorph.ulift)

private theorem lift_fg_G : Group.FG LiftG.{v} := by
  letI := fg_G
  let e : G ≃* LiftG.{v} := MulEquiv.ulift.symm
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

private theorem lift_continuous_action : ContinuousConstSMul LiftG.{v} LiftX.{u} where
  continuous_const_smul g :=
    Homeomorph.ulift.symm.continuous.comp
      ((projection_cover.continuous_const_smul g.down).comp Homeomorph.ulift.continuous)

private theorem lift_cancel_action : IsCancelSMul LiftG.{v} LiftX.{u} where
  right_cancel' g h x hh := by
    letI := projection_cover.isCancelSMul
    exact ULift.ext _ _ (IsCancelSMul.right_cancel g.down h.down x.down (congrArg ULift.down hh))

private theorem manifold_lift_X (h : TopologicallyOrientable4 LiftX.{u}) :
    IsNoncompactOrientableFourManifold LiftX.{u} :=
  letI := chart_X
  ⟨Homeomorph.ulift.symm.t2Space, Homeomorph.ulift.secondCountableTopology,
    ⟨Homeomorph.ulift.symm.chartedSpace⟩,
    fun _ => not_compact_X Homeomorph.ulift.compactSpace, h⟩

private theorem manifold_lift_Q (h : TopologicallyOrientable4 LiftQ.{u,v}) :
    IsNoncompactOrientableFourManifold LiftQ.{u,v} :=
  letI := chart_Q
  letI := quotientHomeomorph.symm.t2Space
  letI := quotientHomeomorph.secondCountableTopology
  ⟨liftedQuotientHomeomorph.symm.t2Space, liftedQuotientHomeomorph.secondCountableTopology,
    ⟨liftedQuotientHomeomorph.symm.chartedSpace⟩,
    fun _ => not_compact_Q liftedQuotientHomeomorph.compactSpace, h⟩

private def wedgeMap {ι : Type w} {κ : Type v} (f : ι → κ) :
    WedgeOfSpheres ι → WedgeOfSpheres κ :=
  Quotient.lift (fun a : Σ _ : ι, SphereTwo => Quotient.mk _ ⟨f a.1, a.2⟩)
    (by
      intro a b hab
      apply Quotient.sound
      rcases hab with hab | hab
      · cases hab
        exact Or.inl rfl
      · exact Or.inr hab)

private theorem continuous_wedgeMap {ι : Type w} {κ : Type v} (f : ι → κ) :
    Continuous (wedgeMap f) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  apply continuous_sigma
  intro i
  change Continuous (fun a : SphereTwo => Quotient.mk (wedgeSetoid κ) ⟨f i, a⟩)
  exact continuous_quotient_mk'.comp (continuous_sigmaMk (σ := fun _ : κ => SphereTwo) (i := f i))

private def wedgeHomeomorph {ι : Type w} {κ : Type v} (e : ι ≃ κ) :
    WedgeOfSpheres ι ≃ₜ WedgeOfSpheres κ where
  toFun := wedgeMap e
  invFun := wedgeMap e.symm
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk _ ⟨e.symm (e a.1), a.2⟩ = Quotient.mk _ a
      rw [Equiv.symm_apply_apply]
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk _ ⟨e (e.symm a.1), a.2⟩ = Quotient.mk _ a
      rw [Equiv.apply_symm_apply]
  continuous_toFun := continuous_wedgeMap e
  continuous_invFun := continuous_wedgeMap e.symm

private theorem liftedWedge {Z : Type} [TopologicalSpace Z] {ι : Type} [Infinite ι]
    (h : ContinuousMap.HomotopyEquiv Z (WedgeOfSpheres ι)) :
    ∃ κ : Type u, Infinite κ ∧
      Nonempty (ContinuousMap.HomotopyEquiv (ULift.{u} Z) (WedgeOfSpheres κ)) :=
  ⟨ULift.{u} ι, inferInstance, ⟨(Homeomorph.ulift (X := Z)).toHomotopyEquiv.trans
    (h.trans (wedgeHomeomorph Equiv.ulift.symm).toHomotopyEquiv)⟩⟩

private theorem liftedSimplyConnected {Z : Type} [TopologicalSpace Z]
    (h : SimplyConnectedSpace Z) : SimplyConnectedSpace (ULift.{u} Z) :=
  (Homeomorph.ulift (X := Z)).toHomotopyEquiv.simplyConnectedSpace_iff.mpr h

section
open Poincare.Topology HomologicalComplex

private theorem punctured_homology_not_finite
    (wedge : ContinuousMap.HomotopyEquiv X (WedgeOfSpheres ℤ)) :
    ¬ Module.Finite ℤ (integralHomology P 2) := by
  intro hP
  letI := hP
  have e : ContinuousMap.HomotopyEquiv P (WedgeOfSpheres ℤ) := (projectionHomotopyEquiv ℝ P).symm.trans wedge
  letI : Module.Finite ℤ (integralHomology (WedgeOfSpheres ℤ) 2) :=
    Module.Finite.equiv (integralHomologyIsoOfHomotopyEquiv e 2).toLinearEquiv
  exact wedge_homology_not_finite (ι := ℤ) inferInstance

private theorem no_finite_rank_of_circle_surjection
    (wedge : ContinuousMap.HomotopyEquiv X (WedgeOfSpheres ℤ))
    (f : integralHomology Y 3 ⟶ integralHomology P 2) (hf : Function.Surjective f) (r : ℕ) :
    IsEmpty (integralThirdHomology LiftQ.{u,v} ≃ₗ[ℤ] (Fin r → ℤ)) := by
  refine ⟨fun e => ?_⟩
  let e₁ := (integralHomologyIsoOfHomotopyEquiv quotientHomeomorph.toHomotopyEquiv 3).toLinearEquiv
  let e₂ := liftHomologyEquiv.{u} Q 3
  let e₃ := (integralHomologyIsoOfHomotopyEquiv
    (liftedQuotientHomeomorph.trans (Homeomorph.ulift (X := Q)).symm).toHomotopyEquiv 3).toLinearEquiv
  have e' : (Fin r → ℤ) ≃ₗ[ℤ] integralHomology Y 3 :=
    e.symm.trans (e₃.trans (e₂.symm.trans e₁))
  letI : Module.Finite ℤ (integralHomology Y 3) := Module.Finite.equiv e'
  exact punctured_homology_not_finite wedge (Module.Finite.of_surjective f.hom hf)
end

section
open Poincare.Topology HomologicalComplex Filter
open scoped unitInterval

private theorem openEmbedding_relative_iso {B C : Type w}
    [TopologicalSpace B] [TopologicalSpace C] {f : C(B,C)}
    (hf : IsOpenEmbedding f) {K : Set C} (hK : IsClosed K) (hsub : K ⊆ range f) (n : ℕ) :
    IsIso (homologyMap (integralRelativeMap f
      (A := f ⁻¹' Kᶜ) (B := Kᶜ) fun _ hx => hx) n) := by
  let R := range f
  let K' : Set R := Subtype.val ⁻¹' Kᶜ
  let e : B ≃ₜ R := hf.isEmbedding.toHomeomorph
  let i : C(R,C) := ⟨Subtype.val, continuous_subtype_val⟩
  let j := relativeHomeomorphIso e (A := f ⁻¹' Kᶜ) (S := K') (fun _ => Iff.rfl)
  let k := integralRelativeMap i (A := K') (B := Kᶜ) fun _ hx => hx
  have hcover : Kᶜ ∪ R = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ K
    · exact Or.inr (hsub hx)
    · exact Or.inl hx
  haveI : IsIso (homologyMap k n) :=
    integral_open_cover_excision Kᶜ R hK.isOpen_compl hf.isOpen_range hcover n
  have h : j.hom ≫ k = integralRelativeMap f (A := f ⁻¹' Kᶜ) (B := Kᶜ) (fun _ hx => hx) := by
    change integralRelativeMap (A := f ⁻¹' Kᶜ) (B := K')
        ⟨e, e.continuous⟩ (fun _ hx => hx) ≫ k = _
    dsimp only [k]
    erw [relativeMap_comp]
    congr 1
  erw [← h, homologyMap_comp]
  infer_instance

private theorem openEmbedding_orientable {B C : Type w} [TopologicalSpace B] [TopologicalSpace C]
    [T2Space C] [RegularSpace C] {f : C(B,C)} (hf : IsOpenEmbedding f)
    (hC : TopologicallyOrientable4 C) : TopologicallyOrientable4 B := by
  obtain ⟨o, ho⟩ := hC
  let D (K : Set C) := integralRelativeMap f (A := f ⁻¹' Kᶜ) (B := Kᶜ) fun _ hx => hx
  let H (K : Set C) := homologyMap (D K) 4
  let e (K : Set C) (hk : IsClosed K) (hs : K ⊆ range f) :
      integralRelativeHomology (f ⁻¹' Kᶜ) 4 ≃ₗ[ℤ] integralRelativeHomology Kᶜ 4 :=
    letI := openEmbedding_relative_iso hf hk hs 4
    (asIso (H K)).toLinearEquiv
  have hpre (x : B) : f ⁻¹' ({f x} : Set C)ᶜ = ({x} : Set B)ᶜ := by
    ext z
    change (f z ≠ f x) ↔ z ≠ x
    exact not_congr hf.injective.eq_iff
  let E (K : Set C) (L : Set B) (h : L = f ⁻¹' Kᶜ)
      (hk : IsClosed K) (hs : K ⊆ range f) :
      integralRelativeHomology L 4 ≃ₗ[ℤ] integralRelativeHomology Kᶜ 4 :=
    h ▸ e K hk hs
  let oB (x : B) : ℤ ≃ₗ[ℤ] relativeHomology 4 ({x} : Set B)ᶜ :=
    (o (f x)).trans (E {f x} _ (hpre x).symm isClosed_singleton
      (singleton_subset_iff.mpr (mem_range_self x))).symm
  refine ⟨oB, ?_⟩
  intro x
  obtain ⟨W, hW, hw, c, hc⟩ := ho (f x)
  obtain ⟨K, hkn, hk, hkW⟩ := exists_mem_nhds_isClosed_subset
    ((hW.inter hf.isOpen_range).mem_nhds ⟨hw, mem_range_self x⟩)
  let hs : K ⊆ range f := fun _ hx => (hkW hx).2
  have hkW' : K ⊆ W := fun _ hx => (hkW hx).1
  let U := f ⁻¹' interior K
  have hxU : x ∈ U := mem_interior_iff_mem_nhds.mpr hkn
  let cK := homologyMap (integralRelativeRestriction (compl_subset_compl.mpr hkW')) 4 c
  let d := (e K hk hs).symm cK
  have hU : f ⁻¹' Kᶜ ⊆ Uᶜ := by
    intro z hz hzU
    exact hz (interior_subset hzU)
  refine ⟨U, isOpen_interior.preimage f.continuous, hxU,
    homologyMap (integralRelativeRestriction hU) 4 d, ?_⟩
  intro y hy
  have hyK : f y ∈ K := interior_subset hy
  have hW' : f y ∈ W := hkW' hyK
  have hKY : Kᶜ ⊆ ({f y} : Set C)ᶜ :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hyK)
  have hKY' : f ⁻¹' Kᶜ ⊆ f ⁻¹' ({f y} : Set C)ᶜ := fun _ hx => hKY hx
  have hnat : D K ≫ integralRelativeRestriction hKY =
      integralRelativeRestriction hKY' ≫ D {f y} := by
    dsimp [D, integralRelativeRestriction]
    erw [relativeMap_comp, relativeMap_comp]
    rfl
  have hsY : ({f y} : Set C) ⊆ range f := singleton_subset_iff.mpr (mem_range_self y)
  have hE (a : integralRelativeHomology (f ⁻¹' ({f y} : Set C)ᶜ) 4) :
      e {f y} isClosed_singleton hsY a = H {f y} a := rfl
  have hd : H K d = cK := (e K hk hs).apply_symm_apply _
  have hY : homologyMap (integralRelativeRestriction hKY) 4 cK = o (f y) 1 := by
    have hwf := hc (f y) hW'
    rw [restriction_eq_relative] at hwf
    refine Eq.trans ?_ hwf
    change (homologyMap (integralRelativeRestriction (compl_subset_compl.mpr hkW')) 4 ≫
      homologyMap (integralRelativeRestriction hKY) 4) c = _
    erw [← homologyMap_comp, integralRelativeRestriction_comp]
    rfl
  have hD : homologyMap (integralRelativeRestriction hKY') 4 d =
      (e {f y} isClosed_singleton hsY).symm (o (f y) 1) := by
    apply (e {f y} isClosed_singleton hsY).injective
    refine Eq.trans ?_ ((e {f y} isClosed_singleton hsY).apply_symm_apply _).symm
    change (homologyMap (integralRelativeRestriction hKY') 4 ≫ homologyMap (D {f y}) 4) d =
      o (f y) 1
    erw [← homologyMap_comp, ← hnat, homologyMap_comp]
    change homologyMap (integralRelativeRestriction hKY) 4 (H K d) = o (f y) 1
    rw [hd, hY]
  have htransport (L : Set B) (hL : L = f ⁻¹' ({f y} : Set C)ᶜ)
      (hKL : f ⁻¹' Kᶜ ⊆ L) :
      homologyMap (integralRelativeRestriction hKL) 4 d =
        (E {f y} L hL isClosed_singleton hsY).symm (o (f y) 1) := by
    subst L
    exact hD
  rw [restriction_eq_relative]
  erw [← ModuleCat.comp_apply, ← homologyMap_comp, integralRelativeRestriction_comp]
  exact htransport _ (hpre y).symm _

end

section
open Poincare.Topology HomologicalComplex Filter
open scoped unitInterval

private theorem closed_ball_local_orientation {B : Type w} [TopologicalSpace B]
    [T2Space B] [AddCommGroup B] [IsTopologicalAddGroup B] [LocallyPathConnectedSpace B]
    (e : ℤ ≃ₗ[ℤ] integralRelativeHomology ({0} : Set B)ᶜ 4) :
    TopologicallyOrientable4 B := by
  let shift (x : B) : B ≃ₜ B := Homeomorph.addRight x
  let iso (x : B) : integralRelativeChains ({0} : Set B)ᶜ ≅
      integralRelativeChains ({x} : Set B)ᶜ :=
    relativeHomeomorphIso (shift x) (by
      intro a
      change (a ≠ 0) ↔ (a + x ≠ x)
      simp)
  let o (x : B) : ℤ ≃ₗ[ℤ] relativeHomology 4 ({x} : Set B)ᶜ :=
    e.trans (((homologyFunctor _ _ 4).mapIso (iso x)).toLinearEquiv)
  obtain ⟨W, hW, h0, c, hc⟩ :=
    exists_open_integralRelativeHomology_lift ({0} : Set B) 4 (e 1)
  have horig : (0 : B) ∈ W := h0 (mem_singleton 0)
  let V := pathComponentIn W (0 : B)
  have hV : IsOpen V := hW.pathComponentIn _
  have h0V : (0 : B) ∈ V := JoinedIn.refl horig
  have hVsub : V ⊆ W := pathComponentIn_subset
  let cV := homologyMap (integralRelativeRestriction (compl_subset_compl.mpr hVsub)) 4 c
  have hcV (y : B) (hy : y ∈ V) :
      homologyMap (integralRelativeRestriction
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))) 4 cV = o y 1 := by
    have h0' := hc
    let a := shift y
    let f : C(B, B) := ContinuousMap.id B
    let g : C(B, B) := ⟨a, a.continuous⟩
    have hf : MapsTo f Wᶜ ({y} : Set B)ᶜ :=
      fun z hz => fun hzy => hz ((show y = z from (mem_singleton_iff.mp hzy).symm) ▸ hVsub hy)
    have hg : MapsTo g Wᶜ ({y} : Set B)ᶜ := by
      intro z hz hzy
      have hz0 : z = 0 := by simpa [g, a, shift] using hzy
      exact hz (hz0.symm ▸ horig)
    let p : Path (0 : B) y := (show JoinedIn W (0 : B) y from hy).somePath
    let H : ContinuousMap.Homotopy f g := {
      toFun := fun (t, z) => z + (y - p (unitInterval.symm t))
      continuous_toFun := continuous_snd.add
        (continuous_const.sub (p.continuous.comp (unitInterval.continuous_symm.comp continuous_fst)))
      map_zero_left := fun z => by simp [f, p]
      map_one_left := fun z => by simp [g, a, shift, p] }
    have hH (t : unitInterval) (z : B) (hz : z ∈ Wᶜ) : H (t,z) ∈ ({y} : Set B)ᶜ := by
      intro hh
      have hzy : z + (y - p (unitInterval.symm t)) = y := mem_singleton_iff.mp hh
      have he : z = p (unitInterval.symm t) := by
        apply add_right_cancel (b := y - p (unitInterval.symm t))
        erw [hzy]
        abel
      exact hz (he.symm ▸ (show JoinedIn W (0 : B) y from hy).somePath_mem _)
    have hm := relativeHomology_homotopy hf hg H hH 4
    change homologyMap (integralRelativeRestriction
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))) 4
        (homologyMap (integralRelativeRestriction (compl_subset_compl.mpr hVsub)) 4 c) =
      homologyMap (iso y).hom 4 (e 1)
    have hl : integralRelativeRestriction (compl_subset_compl.mpr hVsub) ≫
        integralRelativeRestriction (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) =
          integralRelativeMap f hf := integralRelativeRestriction_comp (compl_subset_compl.mpr hVsub)
            (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))
    have hr : integralRelativeRestriction (compl_subset_compl.mpr h0) ≫ (iso y).hom =
        integralRelativeMap g hg := by
      change integralRelativeMap (ContinuousMap.id B) _ ≫
        integralRelativeMap g (A := ({0} : Set B)ᶜ) (B := ({y} : Set B)ᶜ)
          (fun z hz hzy => hz (by
            have he : z + y = y := mem_singleton_iff.mp hzy
            exact mem_singleton_iff.mpr (add_right_cancel (show z + y = 0 + y by simpa using he)))) =
        integralRelativeMap g hg
      erw [relativeMap_comp]
      rfl
    have hleft : homologyMap (integralRelativeMap f hf) 4 c =
      homologyMap (integralRelativeRestriction
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))) 4
        (homologyMap (integralRelativeRestriction (compl_subset_compl.mpr hVsub)) 4 c) := by
      rw [← hl, homologyMap_comp]
      rfl
    have hright : homologyMap (integralRelativeMap g hg) 4 c =
      homologyMap (iso y).hom 4 (e 1) := by
      rw [← hr, homologyMap_comp]
      exact congrArg (fun x => homologyMap (iso y).hom 4 x) hc
    exact hleft.symm.trans ((congrArg (fun k => k c) hm).trans hright)
  refine ⟨o, fun x => ?_⟩
  let U : Set B := (shift x).symm ⁻¹' V
  have hU : IsOpen U := hV.preimage (shift x).symm.continuous
  have hxU : x ∈ U := by
    change (shift x).symm x ∈ V
    have h := (shift x).symm_apply_apply 0
    change (shift x).symm (0 + x) = 0 at h
    rw [zero_add] at h
    rw [h]
    exact h0V
  have hVU : ∀ z, z ∈ Vᶜ ↔ shift x z ∈ Uᶜ := by
    intro z
    change z ∉ V ↔ (shift x).symm (shift x z) ∉ V
    erw [Homeomorph.symm_apply_apply]
  let E := relativeHomeomorphIso (shift x) hVU
  refine ⟨U, hU, hxU, homologyMap E.hom 4 cV, fun y hy => ?_⟩
  let z := (shift x).symm y
  have hz : z ∈ V := hy
  have hyz : shift x z = y := (shift x).apply_symm_apply y
  erw [restriction_eq_relative]
  change homologyMap (integralRelativeRestriction _) 4 (homologyMap E.hom 4 cV) =
    homologyMap (iso y).hom 4 (e 1)
  erw [← ModuleCat.comp_apply, ← homologyMap_comp]
  have hpoint : ∀ a, a ∈ ({z} : Set B)ᶜ ↔ shift x a ∈ ({y} : Set B)ᶜ := by
    intro a
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← hyz, (shift x).injective.eq_iff]
  let F := relativeHomeomorphIso (shift x) hpoint
  have doneq : E.hom ≫ integralRelativeRestriction
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) =
      integralRelativeRestriction
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hz)) ≫ F.hom := by
    dsimp only [E, F, relativeHomeomorphIso, integralRelativeRestriction]
    erw [relativeMap_comp, relativeMap_comp]
    rfl
  erw [doneq, homologyMap_comp, ModuleCat.comp_apply, hcV z hz]
  change homologyMap F.hom 4 (homologyMap (iso z).hom 4 (e 1)) = _
  erw [← ModuleCat.comp_apply, ← homologyMap_comp]
  apply congrArg (fun f : integralRelativeChains ({0} : Set B)ᶜ ⟶
    integralRelativeChains ({y} : Set B)ᶜ => homologyMap f 4 (e 1))
  dsimp only [F, iso, relativeHomeomorphIso]
  erw [relativeMap_comp]
  congr 1
  ext a
  change (a + z) + x = a + y
  erw [add_assoc]
  exact congrArg (fun b => a + b) hyz

end

section
open Poincare.Topology HomologicalComplex Metric
open scoped unitInterval ContinuousMap

private abbrev EuclidFour := EuclideanSpace ℝ (Fin 4)
private abbrev AmbientReal := ℝ × (ℝ × (ℝ × ℝ))
private abbrev AmbientCircle := Circle × (ℝ × (ℝ × ℝ))

private noncomputable def euclidOrigin :
    ℤ ≃ₗ[ℤ] integralRelativeHomology ({0} : Set EuclidFour)ᶜ 4 := by
  let h : ↥(({0} : Set EuclidFour)ᶜ) ≃ₕ sphere (0 : EuclidFour) 1 :=
    puncturedSpaceSphereHomotopyEquiv EuclidFour
  exact (ULift.moduleEquiv.symm.trans integralSphereH3Iso.toLinearEquiv.symm).trans
    (((integralContractibleAmbientRelativeBoundaryIso ({0} : Set EuclidFour)ᶜ 2).toLinearEquiv.trans
      (integralHomologyIsoOfHomotopyEquiv h 3).toLinearEquiv).symm)

private noncomputable def realOrigin :
    ℤ ≃ₗ[ℤ] integralRelativeHomology ({0} : Set AmbientReal)ᶜ 4 := by
  have hz : coordinates (0 : AmbientReal) = (0 : EuclidFour) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  let e := relativeHomeomorphIso coordinates (A := ({0} : Set AmbientReal)ᶜ)
    (S := ({0} : Set EuclidFour)ᶜ) (fun x => by
      simp only [mem_compl_iff, mem_singleton_iff, ← hz, coordinates.injective.eq_iff])
  exact euclidOrigin.trans (((homologyFunctor _ _ 4).mapIso e).toLinearEquiv.symm)

private noncomputable def chartOrigin
    {B : Type} [TopologicalSpace B] [T2Space B] [Zero B]
    {D : Type} [TopologicalSpace D] (f : C(D,B)) (hf : IsOpenEmbedding f)
    (p : D) (hp : f p = 0) :
    integralRelativeHomology ({p} : Set D)ᶜ 4 ≃ₗ[ℤ]
      integralRelativeHomology ({0} : Set B)ᶜ 4 := by
  have he : ({p} : Set D)ᶜ = f ⁻¹' ({0} : Set B)ᶜ := by
    ext d
    change d ≠ p ↔ f d ≠ 0
    rw [← hp]
    exact not_congr ((hf.injective.eq_iff).symm)
  rw [he]
  let m := homologyMap (integralRelativeMap f (A := f ⁻¹' ({0} : Set B)ᶜ)
    (B := ({0} : Set B)ᶜ) fun _ hx => hx) 4
  haveI : IsIso m := openEmbedding_relative_iso hf isClosed_singleton
    (singleton_subset_iff.mpr ⟨p,hp⟩) 4
  exact (asIso m).toLinearEquiv

private noncomputable def circleOrigin :
    ℤ ≃ₗ[ℤ] integralRelativeHomology ({0} : Set AmbientCircle)ᶜ 4 := by
  let e := (circleChart (-1/2)).prod (OpenPartialHomeomorph.refl (ℝ × (ℝ × ℝ)))
  let U := e.source
  let V := e.target
  let p : U := ⟨0, ⟨show (0 : ℝ) ∈ Ioo (-1/2) (-1/2+1) by norm_num, mem_univ _⟩⟩
  let f : C(U,AmbientReal) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(U,AmbientCircle) := ⟨fun a => (e.toHomeomorphSourceTarget a).val,
    continuous_subtype_val.comp e.toHomeomorphSourceTarget.continuous⟩
  have hg : IsOpenEmbedding g := e.open_target.isOpenEmbedding_subtypeVal.comp
    e.toHomeomorphSourceTarget.isOpenEmbedding
  have hgz : g p = 0 := by
    apply Prod.ext
    · exact AddCircle.coe_zero (p := (1 : ℝ))
    · rfl
  exact realOrigin.trans ((chartOrigin f e.open_source.isOpenEmbedding_subtypeVal p rfl).symm.trans
    (chartOrigin g hg p hgz))

private noncomputable def liftOrigin {B : Type} [TopologicalSpace B] [Zero B]
    (e : ℤ ≃ₗ[ℤ] integralRelativeHomology ({0} : Set B)ᶜ 4) :
    ℤ ≃ₗ[ℤ] integralRelativeHomology ({0} : Set (ULift.{u} B))ᶜ 4 := by
  have h : liftSet.{u} ({0} : Set B)ᶜ = ({0} : Set (ULift.{u} B))ᶜ := by
    ext ⟨x⟩
    change x ≠ 0 ↔ (ULift.up x : ULift.{u} B) ≠ ULift.up 0
    simp
  rw [← h]
  exact e.trans (liftRelativeHomologyEquiv.{u} _ 4)

set_option maxHeartbeats 1000000 in
private theorem lifted_X_orientable : TopologicallyOrientable4 LiftX.{u} := by
  letI : LocallyPathConnectedSpace (ULift.{u} AmbientReal) :=
    (Homeomorph.ulift (X := AmbientReal)).isOpenEmbedding.locallyPathConnectedSpace
  have h : TopologicallyOrientable4 (ULift.{u} AmbientReal) :=
    closed_ball_local_orientation (B := ULift.{u} AmbientReal) (liftOrigin.{u} realOrigin)
  let f : C(X,AmbientReal) := ⟨Prod.map id Subtype.val, continuous_id.prodMap continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap
    punctures_closed.isOpen_compl.isOpenEmbedding_subtypeVal
  apply openEmbedding_orientable (f := liftContinuous.{u} f) ?_ h
  exact (Homeomorph.ulift (X := AmbientReal)).symm.isOpenEmbedding.comp
    (hf.comp (Homeomorph.ulift (X := X)).isOpenEmbedding)

set_option maxHeartbeats 1000000 in
private theorem lifted_Q_orientable : TopologicallyOrientable4 LiftQ.{u,v} := by
  letI : LocallyPathConnectedSpace Circle :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace (ULift.{u} AmbientCircle) :=
    (Homeomorph.ulift (X := AmbientCircle)).isOpenEmbedding.locallyPathConnectedSpace
  have h : TopologicallyOrientable4 (ULift.{u} AmbientCircle) :=
    closed_ball_local_orientation (B := ULift.{u} AmbientCircle) (liftOrigin.{u} circleOrigin)
  let f : C(Y,AmbientCircle) := ⟨Prod.map id Subtype.val, continuous_id.prodMap continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap
    punctures_closed.isOpen_compl.isOpenEmbedding_subtypeVal
  let e := liftedQuotientHomeomorph.trans
    (quotientHomeomorph.trans (Homeomorph.ulift (X := Y)).symm)
  let E : C(LiftQ.{u,v}, ULift.{u} Y) := ⟨e, e.continuous⟩
  apply openEmbedding_orientable (f := (liftContinuous.{u} f).comp E) ?_ h
  exact ((Homeomorph.ulift (X := AmbientCircle)).symm.isOpenEmbedding.comp
    (hf.comp (Homeomorph.ulift (X := Y)).isOpenEmbedding)).comp e.isOpenEmbedding
end


noncomputable section
open Metric
open scoped unitInterval ContinuousMap

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space := Plane × ℝ
private def center (n : ℤ) : Plane := EuclideanSpace.single 0 (n : ℝ)
private def deleted : Set Space := range (fun n : ℤ => (center n, 0))
private abbrev P' := ↥deletedᶜ

private theorem center_zero (n : ℤ) : center n 0 = (n : ℝ) := by simp [center]

private theorem first_le_norm (v : Plane) : |v 0| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) v (0 : Fin 2))

private def slab (n : ℤ) : Set ℝ := Icc ((n : ℝ) - 1/2) ((n : ℝ) + 1/2)

private theorem slab_exists (x : ℝ) : ∃ n, x ∈ slab n := by
  refine ⟨⌊x+1/2⌋, ⟨?_, ?_⟩⟩
  · linarith [Int.floor_le (x+1/2)]
  · linarith [Int.lt_floor_add_one (x+1/2)]

private theorem slab_local : LocallyFinite slab := by
  apply locallyFinite_Icc_of_tendsto
  · exact tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop
  · exact tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.mpr tendsto_id)

private theorem preimage_local {T : Type*} [TopologicalSpace T] {f : T → ℝ}
    (hf : Continuous f) : LocallyFinite (fun i => f ⁻¹' slab i) := by
  intro x
  obtain ⟨s, hs, hfin⟩ := slab_local (f x)
  refine ⟨f ⁻¹' s, hf.continuousAt.preimage_mem_nhds hs, hfin.subset ?_⟩
  rintro i ⟨y, hy, hy'⟩
  exact ⟨f y, hy, hy'⟩

private theorem slab_glue {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z]
    {f : T → ℝ} (hf : Continuous f) (g : ℤ → T → Z)
    (hg : ∀ n, ContinuousOn (g n) (f ⁻¹' slab n))
    (he : ∀ n m x, f x ∈ slab n → f x ∈ slab m → g n x = g m x) :
    ∃ h : C(T,Z), ∀ n x, f x ∈ slab n → h x = g n x := by
  let j (x : T) := (slab_exists (f x)).choose
  have hj (x : T) : f x ∈ slab (j x) := (slab_exists (f x)).choose_spec
  let h (x : T) := g (j x) x
  have hh (n : ℤ) (x : T) (hx : f x ∈ slab n) : h x = g n x := he _ _ _ (hj x) hx
  refine ⟨⟨h, (preimage_local hf).continuous ?_ (fun n => isClosed_Icc.preimage hf)
    (fun n => (hg n).congr (hh n))⟩, hh⟩
  ext x
  simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
  exact slab_exists (f x)

private theorem slab_int_unique {m n : ℤ} (h : (m : ℝ) ∈ slab n) : m = n := by
  have h₁ : (n : ℝ)-1/2 ≤ m := h.1
  have h₂ : (m : ℝ) ≤ n+1/2 := h.2
  have h₃ : (n : ℝ) - 1 < m := by linarith
  have h₄ : (m : ℝ) < n + 1 := by linarith
  exact (by omega : n - 1 < m → m < n + 1 → m = n)
    (by exact_mod_cast h₃) (by exact_mod_cast h₄)

private theorem slab_dist_of_overlap {x : ℝ} {m n : ℤ} (hn : x ∈ slab n)
    (hm : x ∈ slab m) (hne : n ≠ m) : 1/2 ≤ |x - (n : ℝ)| := by
  have h₁ : (n : ℝ)-1/2 ≤ x := hn.1
  have h₂ : x ≤ (n : ℝ)+1/2 := hn.2
  have h₃ : (m : ℝ)-1/2 ≤ x := hm.1
  have h₄ : x ≤ (m : ℝ)+1/2 := hm.2
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast (by omega : n+1 ≤ m)
    rw [le_abs]
    left
    linarith
  · have h' : (m : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (by omega : m+1 ≤ n)
    rw [le_abs]
    right
    linarith

private theorem norm_from_center (n : ℤ) (v : Plane) : |v 0 - (n : ℝ)| ≤ ‖v - center n‖ := by
  convert first_le_norm (v-center n) using 1
  simp [center_zero]

private def radius : ℝ := 1/4
private def normAt (n : ℤ) (p : Space) : ℝ := ‖p.1 - center n‖ + |p.2|
private def heightAt (n : ℤ) (v : Plane) : ℝ := max 0 (radius - ‖v - center n‖)

private theorem height_exists :
    ∃ b : C(Plane,ℝ), ∀ n v, v 0 ∈ slab n → b v = heightAt n v := by
  apply slab_glue (PiLp.continuous_apply 2 _ 0) heightAt
  · intro n
    unfold heightAt
    fun_prop
  · intro n m v hn hm
    by_cases he : n = m
    · rw [he]
    have hn' := (slab_dist_of_overlap hn hm he).trans (norm_from_center n v)
    have hm' := (slab_dist_of_overlap hm hn (Ne.symm he)).trans (norm_from_center m v)
    unfold heightAt
    rw [max_eq_left (by unfold radius; linarith), max_eq_left (by unfold radius; linarith)]

private def height : C(Plane,ℝ) := height_exists.choose

private theorem height_eq (n : ℤ) (v : Plane) (hv : v 0 ∈ slab n) :
    height v = heightAt n v := height_exists.choose_spec n v hv

private theorem height_nonneg (v : Plane) : 0 ≤ height v := by
  obtain ⟨n,hn⟩ := slab_exists (v 0)
  rw [height_eq _ _ hn]
  exact le_max_left _ _

private theorem center_in_slab (n : ℤ) : center n 0 ∈ slab n := by
  rw [center_zero]
  exact ⟨by linarith, by linarith⟩

private theorem height_center (n : ℤ) : height (center n) = radius := by
  rw [height_eq _ _ (center_in_slab n)]
  unfold heightAt radius
  simp

private theorem normAt_pos (n : ℤ) (p : P') : 0 < normAt n p.val := by
  have hp : p.val ≠ (center n, 0) := fun h => p.prop ⟨n, h.symm⟩
  by_contra! h
  have h₁ : ‖p.val.1 - center n‖ = 0 :=
    le_antisymm (by unfold normAt at h; linarith [abs_nonneg p.val.2]) (norm_nonneg _)
  have h₂ : |p.val.2| = 0 :=
    le_antisymm (by unfold normAt at h; linarith [norm_nonneg (p.val.1-center n)]) (abs_nonneg _)
  exact hp (Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp h₁)) (abs_eq_zero.mp h₂))

private def pushFactor (n : ℤ) (q : unitInterval × P') : ℝ :=
  1 + (q.1 : ℝ) * (max 1 (radius / normAt n q.2.val) - 1)

private theorem pushFactor_pos (n : ℤ) (q : unitInterval × P') : 0 < pushFactor n q := by
  have h := mul_nonneg q.1.prop.1 (sub_nonneg.mpr (le_max_left 1 (radius / normAt n q.2.val)))
  unfold pushFactor
  linarith

private def pushAt (n : ℤ) (q : unitInterval × P') : Space :=
  (center n + pushFactor n q • (q.2.val.1 - center n), pushFactor n q * q.2.val.2)

private theorem continuous_pushAt (n : ℤ) : Continuous (pushAt n) := by
  have h : Continuous (fun q : unitInterval × P' => normAt n q.2.val) := by
    unfold normAt
    fun_prop
  have hd : Continuous (fun q : unitInterval × P' => radius / normAt n q.2.val) := continuous_const.div h (fun q => (normAt_pos n q.2).ne')
  have ht : Continuous (fun q : unitInterval × P' => (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (pushFactor n) :=
    continuous_const.add (ht.mul ((continuous_const.max hd).sub continuous_const))
  unfold pushAt
  fun_prop

private theorem pushAt_fixed {n : ℤ} (q : unitInterval × P') (h : radius ≤ normAt n q.2.val) :
    pushAt n q = q.2.val := by
  have hf : radius / normAt n q.2.val ≤ 1 := (div_le_iff₀ (normAt_pos n q.2)).mpr (by simpa using h)
  simp [pushAt, pushFactor, max_eq_left hf]

private theorem push_exists :
    ∃ p : C(unitInterval × P', Space), ∀ n q, q.2.val.1 0 ∈ slab n → p q = pushAt n q := by
  apply slab_glue (show Continuous (fun q : unitInterval × P' => q.2.val.1 0) from by fun_prop) pushAt
    (fun n => (continuous_pushAt n).continuousOn)
  intro n m q hn hm
  by_cases he : n = m
  · rw [he]
  have h₁ := (slab_dist_of_overlap hn hm he).trans (norm_from_center n q.2.val.1)
  have h₂ := (slab_dist_of_overlap hm hn (Ne.symm he)).trans (norm_from_center m q.2.val.1)
  rw [pushAt_fixed q (by unfold radius normAt; linarith [abs_nonneg q.2.val.2]),
    pushAt_fixed q (by unfold radius normAt; linarith [abs_nonneg q.2.val.2])]

private def push : C(unitInterval × P', Space) := push_exists.choose

private theorem push_eq (n : ℤ) (q : unitInterval × P') (hq : q.2.val.1 0 ∈ slab n) :
    push q = pushAt n q := push_exists.choose_spec n q hq

private theorem normAt_pushAt (n : ℤ) (q : unitInterval × P') :
    normAt n (pushAt n q) = pushFactor n q * normAt n q.2.val := by
  simp only [normAt, pushAt, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pushFactor_pos n q)]
  ring

private theorem push_in_slab (n : ℤ) (q : unitInterval × P') (hq : q.2.val.1 0 ∈ slab n) :
    (push q).1 0 ∈ slab n := by
  by_cases h : radius ≤ normAt n q.2.val
  · rwa [push_eq _ _ hq, pushAt_fixed q h]
  push_neg at h
  have hs : 1 < radius / normAt n q.2.val := (lt_div_iff₀ (normAt_pos n q.2)).mpr (by simpa using h)
  have hf : pushFactor n q ≤ radius / normAt n q.2.val := by
    unfold pushFactor
    rw [max_eq_right hs.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr q.1.prop.2) (sub_nonneg.mpr hs.le)]
  rw [push_eq _ _ hq]
  have hh := norm_from_center n (pushAt n q).1
  have hh' : ‖(pushAt n q).1 - center n‖ ≤ radius := calc
    _ ≤ normAt n (pushAt n q) := le_add_of_nonneg_right (abs_nonneg _)
    _ = pushFactor n q * normAt n q.2.val := normAt_pushAt n q
    _ ≤ (radius / normAt n q.2.val) * normAt n q.2.val :=
      mul_le_mul_of_nonneg_right hf (normAt_pos n q.2).le
    _ = radius := div_mul_cancel₀ _ (normAt_pos n q.2).ne'
  have hh'' := abs_le.mp (hh.trans hh')
  exact ⟨by unfold radius at hh''; linarith [hh''.1], by unfold radius at hh''; linarith [hh''.2]⟩

private theorem push_mem (q : unitInterval × P') : push q ∈ deletedᶜ := by
  obtain ⟨n,hn⟩ := slab_exists (q.2.val.1 0)
  intro h
  obtain ⟨m, hm⟩ := h
  have hk := push_in_slab n q hn
  rw [← hm, center_zero] at hk
  have hmn := slab_int_unique hk
  subst m
  have hpos : 0 < normAt n (push q) := by
    rw [push_eq _ _ hn, normAt_pushAt]
    exact mul_pos (pushFactor_pos n q) (normAt_pos n q.2)
  rw [← hm] at hpos
  simpa [normAt] using hpos

private theorem push_zero (p : P') : push (0,p) = p.val := by
  obtain ⟨n,hn⟩ := slab_exists (p.val.1 0)
  rw [push_eq n (0,p) hn]
  simp [pushAt, pushFactor]

private theorem push_one_bound (p : P') (n : ℤ) (hn : p.val.1 0 ∈ slab n) :
    radius ≤ normAt n (push (1,p)) := by
  rw [push_eq n (1,p) hn, normAt_pushAt]
  have h := mul_le_mul_of_nonneg_right (le_max_right 1 (radius / normAt n p.val))
    (normAt_pos n p).le
  rw [div_mul_cancel₀ _ (normAt_pos n p).ne'] at h
  simpa [pushFactor] using h

private def surface : Set Space := {p | |p.2| = height p.1}
private abbrev Surface := ↥surface

private theorem surface_mem (p : Surface) : p.val ∈ deletedᶜ := by
  rintro ⟨n, hn⟩
  have h := p.prop
  change |p.val.2| = height p.val.1 at h
  rw [← hn, height_center, abs_zero] at h
  norm_num [radius] at h

private def surfaceInclusion : C(Surface,P') :=
  ⟨fun p => ⟨p.val, surface_mem p⟩, continuous_subtype_val.subtype_mk _⟩

private def clamp (b z : ℝ) : ℝ := max (-b) (min b z)

private theorem clamp_cont : Continuous (fun p : ℝ × ℝ => clamp p.1 p.2) := by
  unfold clamp
  fun_prop

private theorem clamp_abs {b z : ℝ} (hb : 0 ≤ b) (hz : b ≤ |z|) : |clamp b z| = b := by
  rcases (le_abs.mp hz).symm with hn | hp
  · have hzb : z ≤ -b := by linarith
    rw [clamp, min_eq_right (hzb.trans (by linarith)), max_eq_left hzb,
      abs_neg, abs_of_nonneg hb]
  · rw [clamp, min_eq_left hp, max_eq_right (by linarith), abs_of_nonneg hb]

private theorem clamp_fixed {b z : ℝ} (h : |z| = b) : clamp b z = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h.le
  simp [clamp, min_eq_right h₂, max_eq_right h₁]

private def exterior (p : P') : Space := push (1,p)

private theorem exterior_bound (p : P') : height (exterior p).1 ≤ |(exterior p).2| := by
  obtain ⟨n,hn⟩ := slab_exists (p.val.1 0)
  rw [height_eq n _ (show (exterior p).1 0 ∈ slab n from push_in_slab n (1,p) hn), heightAt, max_le_iff]
  refine ⟨abs_nonneg _, ?_⟩
  have hh := push_one_bound p n hn
  change radius ≤ ‖(exterior p).1 - center n‖ + |(exterior p).2| at hh
  linarith

private def surfaceRetraction : C(P',Surface) :=
  let e : C(P',Space) := ⟨exterior, push.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let b : C(P',ℝ) := ⟨fun p => height (e p).1, height.continuous.comp e.continuous.fst⟩
  let z : C(P',ℝ) := ⟨fun p => (e p).2, e.continuous.snd⟩
  ⟨fun p => ⟨((e p).1, clamp (b p) (z p)),
      clamp_abs (height_nonneg _) (exterior_bound p)⟩,
    (e.continuous.fst.prodMk (clamp_cont.comp (b.continuous.prodMk z.continuous))).subtype_mk _⟩

private theorem exterior_fixed (p : Surface) : exterior (surfaceInclusion p) = p.val := by
  obtain ⟨n,hn⟩ := slab_exists (p.val.1 0)
  rw [exterior, push_eq n (1,surfaceInclusion p) hn]
  apply pushAt_fixed
  change radius ≤ ‖p.val.1 - center n‖ + |p.val.2|
  have h := p.prop
  change |p.val.2| = height p.val.1 at h
  rw [h, height_eq n _ hn, heightAt]
  linarith [le_max_right 0 (radius - ‖p.val.1 - center n‖)]

private def heightHom (q : unitInterval × P') : Space :=
  let p := exterior q.2
  (p.1, (1-(q.1 : ℝ)) * p.2 + (q.1 : ℝ) * clamp (height p.1) p.2)

private theorem heightHom_mem (q : unitInterval × P') : heightHom q ∈ deletedᶜ := by
  rintro ⟨n,hn⟩
  have hcenter : (exterior q.2).1 = center n := (congrArg Prod.fst hn).symm
  have hzero : (1-(q.1 : ℝ)) * (exterior q.2).2 +
      (q.1 : ℝ) * clamp (height (exterior q.2).1) (exterior q.2).2 = 0 :=
    (congrArg Prod.snd hn).symm
  have h := exterior_bound q.2
  rw [hcenter, height_center] at h hzero
  have ht₀ := q.1.prop.1
  have ht₁ := q.1.prop.2
  rcases (le_abs.mp h).symm with h | h
  · have hh : (exterior q.2).2 ≤ -radius := by linarith
    have hc : clamp radius (exterior q.2).2 = -radius := by
      unfold clamp
      rw [min_eq_right (hh.trans (by norm_num [radius])), max_eq_left hh]
    rw [hc] at hzero
    have hmul := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht₁)
    norm_num [radius] at hmul hzero
    linarith
  · have hc : clamp radius (exterior q.2).2 = radius := by
      unfold clamp
      rw [min_eq_left h, max_eq_right (by norm_num [radius])]
    rw [hc] at hzero
    have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht₁)
    norm_num [radius] at hmul hzero
    linarith

private def surfaceEquiv : P' ≃ₕ Surface := by
  let e : C(P',P') := ⟨fun p => ⟨exterior p, push_mem (1,p)⟩,
    (push.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have h₁ : (ContinuousMap.id P').Homotopic e := ⟨{
    toFun := fun q => ⟨push q, push_mem q⟩
    continuous_toFun := push.continuous.subtype_mk _
    map_zero_left p := Subtype.ext (push_zero p)
    map_one_left _ := rfl }⟩
  have h₂ : e.Homotopic (surfaceInclusion.comp surfaceRetraction) := ⟨{
    toFun := fun q => ⟨heightHom q, heightHom_mem q⟩
    continuous_toFun := by
      have he : Continuous exterior := push.continuous.comp (continuous_const.prodMk continuous_id)
      have hh : Continuous (fun q : unitInterval × P' => height (exterior q.2).1) :=
        height.continuous.comp (he.comp continuous_snd).fst
      have hc : Continuous (fun q : unitInterval × P' =>
          clamp (height (exterior q.2).1) (exterior q.2).2) :=
        clamp_cont.comp (hh.prodMk (he.comp continuous_snd).snd)
      apply Continuous.subtype_mk
      unfold heightHom
      dsimp only
      fun_prop
    map_zero_left p := by
      apply Subtype.ext
      change heightHom (0,p) = exterior p
      simp [heightHom]
    map_one_left p := by
      apply Subtype.ext
      change heightHom (1,p) = ((exterior p).1, clamp (height (exterior p).1) (exterior p).2)
      simp [heightHom] }⟩
  refine ⟨surfaceRetraction, surfaceInclusion, (h₁.trans h₂).symm, ?_⟩
  have h : surfaceRetraction.comp surfaceInclusion = ContinuousMap.id Surface := by
    ext p : 1
    apply Subtype.ext
    change ((exterior (surfaceInclusion p)).1,
      clamp (height (exterior (surfaceInclusion p)).1) (exterior (surfaceInclusion p)).2) = p.val
    rw [exterior_fixed, clamp_fixed p.prop]
  rw [h]


private abbrev Disk := ↥(closedBall (0 : Plane) 1)

private def planeVec (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
private def sphereVec (a x y : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a,x,y]

private theorem planeVec_norm (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem sphereVec_norm (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem disk_le (u : Disk) : ‖u.val‖ ≤ 1 := mem_closedBall_zero_iff.mp u.prop

private def diskRad (u : Plane) : ℝ := 2 * Real.sqrt (1 - ‖u‖ ^ 2)

private theorem diskRad_sq (u : Disk) : diskRad u.val ^ 2 = 4 * (1 - ‖u.val‖ ^ 2) := by
  have h := disk_le u
  have h' : 0 ≤ 1 - ‖u.val‖ ^ 2 := by nlinarith [norm_nonneg u.val]
  unfold diskRad
  rw [mul_pow, Real.sq_sqrt h']
  ring

private def diskSphere (u : Disk) : SphereTwo :=
  ⟨sphereVec (2 * ‖u.val‖ ^ 2 - 1) (diskRad u.val * u.val 0) (diskRad u.val * u.val 1), by
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [sphereVec_norm]
    change (2 * ‖u.val‖ ^ 2 - 1)^2 + (diskRad u.val * u.val 0)^2 +
      (diskRad u.val * u.val 1)^2 = 1^2
    calc
      _ = (2 * ‖u.val‖ ^ 2 - 1)^2 + diskRad u.val ^ 2 * (u.val 0 ^ 2 + u.val 1 ^ 2) := by ring
      _ = _ := by rw [← planeVec_norm, diskRad_sq]; ring⟩

private theorem diskSphere_cont : Continuous diskSphere := by
  apply Continuous.subtype_mk
  unfold sphereVec diskRad
  apply (PiLp.homeomorph 2 _).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i <;> change Continuous (_ : Disk → ℝ) <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> fun_prop

private theorem diskSphere_eq_base (u : Disk) : diskSphere u = sphereBasepoint ↔ ‖u.val‖ = 1 := by
  constructor
  · intro h
    have hh := congrArg (fun q : SphereTwo => q.val 0) h
    change 2 * ‖u.val‖ ^ 2 - 1 = EuclideanSpace.single 0 1 0 at hh
    simp only [EuclideanSpace.single_apply, if_true] at hh
    have h₁ := disk_le u
    have h₂ := norm_nonneg u.val
    nlinarith
  · intro h
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [diskSphere, diskRad, sphereVec, sphereBasepoint, h, EuclideanSpace.single_apply]

private theorem sphere_coord_sq (w : SphereTwo) :
    w.val 0 ^ 2 + w.val 1 ^ 2 + w.val 2 ^ 2 = 1 := by
  rw [← sphereVec_norm, mem_sphere_zero_iff_norm.mp w.prop]
  norm_num

private theorem sphere_first_bounds (w : SphereTwo) : -1 ≤ w.val 0 ∧ w.val 0 ≤ 1 := by
  have h := PiLp.norm_apply_le (p := 2) w.val (0 : Fin 3)
  rw [mem_sphere_zero_iff_norm.mp w.prop, Real.norm_eq_abs] at h
  exact abs_le.mp h

private theorem sphere_eq_base_of_first (w : SphereTwo) (h : w.val 0 = 1) : w = sphereBasepoint := by
  have he := sphere_coord_sq w
  have h₁ : w.val 1 = 0 := by nlinarith [sq_nonneg (w.val 1), sq_nonneg (w.val 2)]
  have h₂ : w.val 2 = 0 := by nlinarith [sq_nonneg (w.val 1), sq_nonneg (w.val 2)]
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [sphereBasepoint, EuclideanSpace.single_apply, h, h₁, h₂]

private theorem diskSphere_surj : Function.Surjective diskSphere := by
  intro w
  by_cases hw : w = sphereBasepoint
  · let u : Disk := ⟨EuclideanSpace.single 0 1, by simp [mem_closedBall_zero_iff]⟩
    exact ⟨u, hw ▸ (diskSphere_eq_base u).mpr (by simp [u])⟩
  have hwlt : w.val 0 < 1 :=
    lt_of_le_of_ne (sphere_first_bounds w).2 (fun h => hw (sphere_eq_base_of_first w h))
  let d := 2 * Real.sqrt ((1 - w.val 0) / 2)
  have hd : 0 < d := mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
  have hd' : d ^ 2 = 2 * (1 - w.val 0) := by
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ (1 - w.val 0) / 2)]
    ring
  let a := planeVec (w.val 1 / d) (w.val 2 / d)
  have ha : ‖a‖ ^ 2 = (1 + w.val 0) / 2 := by
    rw [planeVec_norm]
    change (w.val 1 / d) ^ 2 + (w.val 2 / d) ^ 2 = _
    rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero 2 hd.ne'), hd']
    nlinarith [sphere_coord_sq w]
  have hal : ‖a‖ ≤ 1 := by
    nlinarith [ha, norm_nonneg a, hwlt]
  let u : Disk := ⟨a, mem_closedBall_zero_iff.mpr hal⟩
  have hdr : diskRad a = d := by
    rw [diskRad, ha]
    have hh : 1 - (1 + w.val 0) / 2 = (1 - w.val 0) / 2 := by ring
    rw [hh]
  refine ⟨u, Subtype.ext ?_⟩
  apply PiLp.ext
  intro i
  fin_cases i
  · change 2 * ‖a‖ ^ 2 - 1 = w.val 0
    rw [ha]
    ring
  · change diskRad a * (w.val 1 / d) = w.val 1
    rw [hdr]
    field_simp
  · change diskRad a * (w.val 2 / d) = w.val 2
    rw [hdr]
    field_simp

private theorem diskSphere_fiber (u v : Disk) (h : diskSphere u = diskSphere v) :
    u = v ∨ ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 := by
  by_cases hu : ‖u.val‖ = 1
  · refine Or.inr ⟨hu, (diskSphere_eq_base v).mp ?_⟩
    exact h.symm.trans ((diskSphere_eq_base u).mpr hu)
  have hcoords := congrArg (fun s : SphereTwo => s.val 0) h
  change 2 * ‖u.val‖ ^ 2 - 1 = 2 * ‖v.val‖ ^ 2 - 1 at hcoords
  have hs : ‖u.val‖ ^ 2 = ‖v.val‖ ^ 2 := by linarith
  have hr : diskRad u.val = diskRad v.val := by unfold diskRad; rw [hs]
  have hr' : diskRad v.val ≠ 0 := by
    rw [← hr]
    have hul := lt_of_le_of_ne (disk_le u) hu
    have hh : 0 < 1 - ‖u.val‖ ^ 2 := by nlinarith [norm_nonneg u.val]
    exact (mul_pos (by norm_num) (Real.sqrt_pos.2 hh)).ne'
  apply Or.inl
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have h₂ := congrArg (fun s : SphereTwo => s.val 1) h
  have h₃ := congrArg (fun s : SphereTwo => s.val 2) h
  change diskRad u.val * u.val 0 = diskRad v.val * v.val 0 at h₂
  change diskRad u.val * u.val 1 = diskRad v.val * v.val 1 at h₃
  rw [hr] at h₂ h₃
  fin_cases i
  · exact mul_left_cancel₀ hr' h₂
  · exact mul_left_cancel₀ hr' h₃

private theorem diskSphere_quotient : IsQuotientMap diskSphere := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact diskSphere_cont.isClosedMap.isQuotientMap diskSphere_cont diskSphere_surj


private def upper : C(Plane,Surface) :=
  ⟨fun v => ⟨(v,height v), abs_of_nonneg (height_nonneg v)⟩,
    (continuous_id.prodMk height.continuous).subtype_mk _⟩

private def lower : C(Plane,Surface) :=
  ⟨fun v => ⟨(v,-height v), (abs_neg _).trans (abs_of_nonneg (height_nonneg v))⟩,
    (continuous_id.prodMk height.continuous.neg).subtype_mk _⟩

private def base (p : Surface) : Plane := p.val.1

private theorem base_cont : Continuous base := continuous_subtype_val.fst

private def diskPoint (n : ℤ) (u : Plane) : Plane := center n + radius • u

private theorem diskPoint_cont (n : ℤ) : Continuous (diskPoint n) := by
  unfold diskPoint
  fun_prop

private def diskEmb (n : ℤ) : C(Disk, Surface) :=
  lower.comp ⟨fun u => diskPoint n u.val, (diskPoint_cont n).comp continuous_subtype_val⟩

private theorem norm_diskPoint (n : ℤ) (u : Plane) :
    ‖diskPoint n u - center n‖ = radius * ‖u‖ := by
  simp [diskPoint, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num [radius] : 0 < radius)]

private theorem radius_pos : 0 < radius := by norm_num [radius]

private theorem disk_in_slab {n : ℤ} {v : Plane} (h : ‖v - center n‖ ≤ radius) :
    v 0 ∈ slab n := by
  have hh := abs_le.mp ((norm_from_center n v).trans h)
  exact ⟨by unfold radius at hh; linarith [hh.1], by unfold radius at hh; linarith [hh.2]⟩

private theorem diskEmb_slab (n : ℤ) (u : Disk) : (base (diskEmb n u)) 0 ∈ slab n :=
  disk_in_slab (by
    change ‖diskPoint n u.val - center n‖ ≤ radius
    rw [norm_diskPoint]
    simpa using mul_le_mul_of_nonneg_left (disk_le u) radius_pos.le)

private theorem diskEmb_eq_upper (n : ℤ) (u : Disk) :
    diskEmb n u = upper (base (diskEmb n u)) ↔ ‖u.val‖ = 1 := by
  have h := height_eq n (base (diskEmb n u)) (diskEmb_slab n u)
  change height (diskPoint n u.val) = max 0 (radius - ‖diskPoint n u.val - center n‖) at h
  rw [norm_diskPoint, max_eq_right] at h
  swap
  · linarith [mul_le_mul_of_nonneg_left (disk_le u) radius_pos.le]
  constructor
  · intro he
    have hz := congrArg (fun p : Surface => p.val.2) he
    change -height (diskPoint n u.val) = height (diskPoint n u.val) at hz
    rw [h] at hz
    nlinarith [radius_pos]
  · intro he
    rw [he, mul_one, sub_self] at h
    apply Subtype.ext
    exact Prod.ext rfl (by change -height (diskPoint n u.val) = _; rw [h, neg_zero]; exact h.symm)

private theorem diskEmb_index {n m : ℤ} {u v : Disk} (he : diskEmb n u = diskEmb m v) : n = m := by
  by_contra h
  have hns := diskEmb_slab n u
  have hms := diskEmb_slab m v
  rw [← he] at hms
  have hh := (slab_dist_of_overlap hns hms h).trans (norm_from_center n (base (diskEmb n u)))
  change 1/2 ≤ ‖diskPoint n u.val - center n‖ at hh
  rw [norm_diskPoint] at hh
  unfold radius at hh
  linarith [disk_le u]

private theorem diskPoint_left (n : ℤ) (u : Plane) :
    radius⁻¹ • (diskPoint n u - center n) = u := by
  rw [diskPoint, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ radius_pos.ne', one_smul]

private theorem diskEmb_inj (n : ℤ) : Function.Injective (diskEmb n) := by
  intro u v h
  apply Subtype.ext
  change u.val = v.val
  rw [← diskPoint_left n u.val, ← diskPoint_left n v.val]
  congr 2
  exact congrArg base h

private theorem surface_cases (p : Surface) : (∃ v, upper v = p) ∨ ∃ n u, diskEmb n u = p := by
  have hp := p.prop
  change |p.val.2| = height (base p) at hp
  by_cases hz : 0 ≤ p.val.2
  · exact Or.inl ⟨base p, Subtype.ext (Prod.ext rfl (by
      rw [abs_of_nonneg hz] at hp
      exact hp.symm))⟩
  have hneg := lt_of_not_ge hz
  rw [abs_of_neg hneg] at hp
  obtain ⟨n,hn⟩ := slab_exists ((base p) 0)
  have hh := height_eq n (base p) hn
  have hpos : 0 < height (base p) := by linarith
  have hR : ‖base p - center n‖ < radius := by
    rwa [hh, heightAt, lt_max_iff, lt_self_iff_false, false_or, sub_pos] at hpos
  let u : Disk := ⟨radius⁻¹ • (base p - center n), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr radius_pos), inv_mul_eq_div]
    exact (div_le_iff₀ radius_pos).mpr (by simpa using hR.le))⟩
  have hu : diskPoint n u.val = base p := by
    change center n + radius • (radius⁻¹ • (base p - center n)) = base p
    rw [smul_smul, mul_inv_cancel₀ radius_pos.ne', one_smul, add_sub_cancel]
  exact Or.inr ⟨n,u,Subtype.ext (Prod.ext hu (by
    change -height (diskPoint n u.val) = p.val.2
    rw [hu, ← hp, neg_neg]))⟩

private theorem upper_closed : IsClosed (range upper) := by
  have h : range upper = {p : Surface | p.val.2 = height (base p)} := by
    ext p
    constructor
    · rintro ⟨v,rfl⟩
      rfl
    · intro hp
      exact ⟨base p, Subtype.ext (Prod.ext rfl hp.symm)⟩
  rw [h]
  exact isClosed_eq continuous_subtype_val.snd (height.continuous.comp base_cont)

private theorem disk_range_closed (n : ℤ) : IsClosed (range (diskEmb n)) := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isCompact_range (diskEmb n).continuous).isClosed

private theorem disk_range_local : LocallyFinite (fun n => range (diskEmb n)) :=
  (preimage_local ((PiLp.continuous_apply 2 _ 0).comp base_cont)).subset
    (fun n _ ⟨u, hu⟩ => hu ▸ diskEmb_slab n u)

private theorem upper_embedding : IsEmbedding upper :=
  (show Function.LeftInverse base (upper : Plane → Surface) from fun _ => rfl).isEmbedding
    base_cont upper.continuous

private theorem disk_embedding (n : ℤ) : IsEmbedding (diskEmb n) := by
  letI : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (diskEmb n).continuous (diskEmb_inj n) (diskEmb n).continuous.isClosedMap).isEmbedding

private theorem surface_cont {Z : Type*} [TopologicalSpace Z] {g : Surface → Z}
    (hu : Continuous (g ∘ upper)) (hd : ∀ n, Continuous (g ∘ diskEmb n)) : Continuous g := by
  have hcover : range upper ∪ (⋃ n, range (diskEmb n)) = univ := by
    apply eq_univ_iff_forall.mpr
    intro p
    simpa only [mem_union, mem_iUnion, mem_range] using surface_cases p
  have h {T : Type} [TopologicalSpace T] {f : T → Surface} (he : IsEmbedding f)
      (hc : Continuous (g ∘ f)) : ContinuousOn g (range f) := by
    rw [continuousOn_iff_continuous_restrict]
    apply (hc.comp he.toHomeomorph.symm.continuous).congr
    intro z
    exact congrArg (fun p : range f => g p.val) (he.toHomeomorph.apply_symm_apply z)
  have hu' := h upper_embedding hu
  have hd' := disk_range_local.continuousOn_iUnion disk_range_closed (fun n => h (disk_embedding n) (hd n))
  exact continuousOn_univ.mp (hcover ▸
    hu'.union_of_isClosed hd' upper_closed (disk_range_local.isClosed_iUnion disk_range_closed))

private theorem surface_glue {Z : Type*} [TopologicalSpace Z]
    (a : C(Plane,Z)) (d : ℤ → C(Disk,Z))
    (hed : ∀ n u, ‖u.val‖ = 1 → d n u = a (base (diskEmb n u))) :
    ∃ g : C(Surface,Z), (∀ v, g (upper v) = a v) ∧ (∀ n u, g (diskEmb n u) = d n u) := by
  classical
  let g (p : Surface) : Z := if h : ∃ v, upper v = p then a (base p) else
    let h' := (surface_cases p).resolve_left h
    d h'.choose h'.choose_spec.choose
  have hu (v : Plane) : g (upper v) = a v := by
    unfold g
    rw [dif_pos ⟨v,rfl⟩]
    rfl
  have hd (n : ℤ) (u : Disk) : g (diskEmb n u) = d n u := by
    unfold g
    split
    · rename_i h
      obtain ⟨v,hv⟩ := h
      have hv' : v = base (diskEmb n u) := congrArg base hv
      rw [← hed n u ((diskEmb_eq_upper n u).mp (hv' ▸ hv.symm))]
    · rename_i h
      let h' := (surface_cases (diskEmb n u)).resolve_left h
      have he := h'.choose_spec.choose_spec
      have hn := diskEmb_index he
      change d h'.choose h'.choose_spec.choose = d n u
      have H (m : ℤ) (v : Disk) (e : diskEmb m v = diskEmb n u) : d m v = d n u := by
        have hm := diskEmb_index e
        subst m
        rw [diskEmb_inj n e]
      exact H _ _ he
  refine ⟨⟨g, surface_cont ?_ (fun n => ?_)⟩, hu, hd⟩
  · exact a.continuous.congr (fun v => (hu v).symm)
  · exact (d n).continuous.congr (fun u => (hd n u).symm)

private def collarRadius (t : unitInterval) : ℝ := 1 - (t : ℝ)/2
private theorem collarRadius_cont : Continuous collarRadius := by
  have ht : Continuous (fun t : unitInterval => (t : ℝ)) := continuous_subtype_val
  unfold collarRadius
  fun_prop

private theorem collarRadius_pos (t : unitInterval) : 0 < collarRadius t := by
  unfold collarRadius
  linarith [t.prop.2]

private def upperMove (t : unitInterval) (v : Plane) : Surface :=
  upper ((1-(t : ℝ)) • v)

private theorem upperMove_cont : Continuous (fun q : unitInterval × Plane => upperMove q.1 q.2) := by
  apply upper.continuous.comp
  have ht : Continuous (fun q : unitInterval × Plane => (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  exact (continuous_const.sub ht).smul continuous_snd

private def insideCollar (q : unitInterval × Disk) : Plane :=
  (collarRadius q.1)⁻¹ • q.2.val

private def outsideCollar (n : ℤ) (q : unitInterval × Disk) : Plane :=
  (1 - 2 * (‖q.2.val‖ - collarRadius q.1)) •
    diskPoint n (‖q.2.val‖⁻¹ • q.2.val)

private theorem scaled_norm (a : ℝ) (ha : 0 < a) (v : Plane) :
    ‖a⁻¹ • v‖ = ‖v‖ / a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_eq_div]

private theorem collar_agrees (n : ℤ) (q : unitInterval × Disk)
    (h : ‖q.2.val‖ = collarRadius q.1) :
    lower (diskPoint n (insideCollar q)) = upper (outsideCollar n q) := by
  have hu : ‖insideCollar q‖ = 1 := by
    rw [insideCollar, scaled_norm _ (collarRadius_pos _), h, div_self (collarRadius_pos _).ne']
  let u : Disk := ⟨insideCollar q, mem_closedBall_zero_iff.mpr hu.le⟩
  have he := (diskEmb_eq_upper n u).mpr hu
  change lower (diskPoint n (insideCollar q)) = upper (diskPoint n (insideCollar q)) at he
  rw [he]
  congr 1
  unfold outsideCollar insideCollar
  rw [h, sub_self, mul_zero, sub_zero, one_smul]

private def diskMove (n : ℤ) (q : unitInterval × Disk) : Surface :=
  if ‖q.2.val‖ ≤ collarRadius q.1 then lower (diskPoint n (insideCollar q))
  else upper (outsideCollar n q)

private theorem diskMove_cont (n : ℤ) : Continuous (diskMove n) := by
  let L : Set (unitInterval × Disk) := {q | ‖q.2.val‖ ≤ collarRadius q.1}
  let R : Set (unitInterval × Disk) := {q | collarRadius q.1 ≤ ‖q.2.val‖}
  have hN : Continuous (fun q : unitInterval × Disk => ‖q.2.val‖) :=
    (continuous_subtype_val.comp continuous_snd).norm
  have hC : Continuous (fun q : unitInterval × Disk => collarRadius q.1) :=
    collarRadius_cont.comp continuous_fst
  have hL : IsClosed L := isClosed_le hN hC
  have hR : IsClosed R := isClosed_le hC hN
  have hcover : L ∪ R = univ := eq_univ_of_forall (fun q => le_total ‖q.2.val‖ (collarRadius q.1))
  have h₁ : ContinuousOn (diskMove n) L := by
    apply ((lower.continuous.comp ((diskPoint_cont n).comp ?_)).continuousOn).congr
    · intro q hq
      exact if_pos hq
    · exact (hC.inv₀ (fun q => (collarRadius_pos q.1).ne')).smul
        (continuous_subtype_val.comp continuous_snd)
  have h₂ : ContinuousOn (diskMove n) R := by
    have hR' (q : unitInterval × Disk) (hq : q ∈ R) : ‖q.2.val‖ ≠ 0 :=
      (lt_of_lt_of_le (collarRadius_pos q.1) hq).ne'
    have hOuter : ContinuousOn (outsideCollar n) R := by
      unfold outsideCollar
      exact (continuous_const.sub (continuous_const.mul (hN.sub hC))).continuousOn.smul
        ((diskPoint_cont n).comp_continuousOn ((hN.continuousOn.inv₀ hR').smul
          ((continuous_subtype_val.comp continuous_snd).continuousOn)))
    apply (upper.continuous.comp_continuousOn hOuter).congr
    intro q hq
    by_cases h : ‖q.2.val‖ ≤ collarRadius q.1
    · rw [diskMove, if_pos h]
      exact collar_agrees n q (h.antisymm hq)
    · exact if_neg h
  exact continuousOn_univ.mp (hcover ▸ h₁.union_of_isClosed h₂ hL hR)

private theorem diskMove_boundary (n : ℤ) (u : Disk) (hu : ‖u.val‖ = 1) (t : unitInterval) :
    diskMove n (t,u) = upperMove t (base (diskEmb n u)) := by
  have hC : collarRadius t ≤ ‖u.val‖ := by rw [hu]; unfold collarRadius; linarith [t.prop.1]
  have h : diskMove n (t,u) = upper (outsideCollar n (t,u)) := by
    unfold diskMove
    split
    · rename_i ht
      exact collar_agrees n (t,u) (ht.antisymm hC)
    · rfl
  rw [h]
  unfold upperMove
  congr 1
  change (1 - 2 * (‖u.val‖ - collarRadius t)) • diskPoint n (‖u.val‖⁻¹ • u.val) =
    (1 - (t : ℝ)) • diskPoint n u.val
  rw [hu, inv_one, one_smul]
  congr 1
  unfold collarRadius
  ring

private theorem diskMove_zero (n : ℤ) (u : Disk) : diskMove n (0,u) = diskEmb n u := by
  have h : ‖u.val‖ ≤ collarRadius 0 := by simpa [collarRadius] using disk_le u
  rw [diskMove, if_pos h]
  change lower (diskPoint n ((collarRadius 0)⁻¹ • u.val)) = lower (diskPoint n u.val)
  simp [collarRadius]

private theorem surfaceMove_exists :
    ∃ H : C(unitInterval × Surface,Surface),
    (∀ t v, H (t,upper v) = upperMove t v) ∧
    (∀ t n u, H (t,diskEmb n u) = diskMove n (t,u)) := by
  let a : C(Plane,C(unitInterval,Surface)) :=
    (⟨fun p : Plane × unitInterval => upperMove p.2 p.1, upperMove_cont.comp continuous_swap⟩ :
      C(Plane × unitInterval,Surface)).curry
  let d (n : ℤ) : C(Disk,C(unitInterval,Surface)) :=
    (⟨fun p : Disk × unitInterval => diskMove n p.swap, (diskMove_cont n).comp continuous_swap⟩ :
      C(Disk × unitInterval,Surface)).curry
  obtain ⟨F,hF,hD⟩ := surface_glue a d (fun n u hu => by ext t : 1; exact diskMove_boundary n u hu t)
  refine ⟨⟨fun p => F p.2 p.1, F.uncurry.continuous.comp continuous_swap⟩, ?_, ?_⟩
  · intro t v
    exact congrArg (fun f : C(unitInterval,Surface) => f t) (hF v)
  · intro t n u
    exact congrArg (fun f : C(unitInterval,Surface) => f t) (hD n u)

private def surfaceMove : C(unitInterval × Surface,Surface) := surfaceMove_exists.choose

private theorem surfaceMove_upper (t : unitInterval) (v : Plane) :
    surfaceMove (t,upper v) = upperMove t v := surfaceMove_exists.choose_spec.1 t v

private theorem surfaceMove_disk (t : unitInterval) (n : ℤ) (u : Disk) :
    surfaceMove (t,diskEmb n u) = diskMove n (t,u) := surfaceMove_exists.choose_spec.2 t n u

private theorem surfaceMove_zero (p : Surface) : surfaceMove (0,p) = p := by
  rcases surface_cases p with ⟨v,rfl⟩ | ⟨n,u,rfl⟩
  · simp [surfaceMove_upper, upperMove]
  · rw [surfaceMove_disk, diskMove_zero]

private abbrev W := WedgeOfSpheres ℤ

private def surfaceSphere (n : ℤ) : C(SphereTwo,W) :=
  wedgeInclusion n

private def surfaceBase : W := surfaceSphere 0 sphereBasepoint

private theorem surfaceSphere_base (n : ℤ) : surfaceSphere n sphereBasepoint = surfaceBase :=
  Quotient.sound (Or.inr ⟨rfl,rfl⟩)

private theorem collapse_exists :
    ∃ q : C(Surface,W), (∀ v, q (upper v) = surfaceBase) ∧
      (∀ n u, q (diskEmb n u) = surfaceSphere n (diskSphere u)) := by
  apply surface_glue (ContinuousMap.const Plane surfaceBase)
    (fun n => (surfaceSphere n).comp ⟨diskSphere,diskSphere_cont⟩)
  intro n u hu
  change surfaceSphere n (diskSphere u) = surfaceBase
  rw [(diskSphere_eq_base u).mpr hu, surfaceSphere_base]

private def collapse : C(Surface,W) := collapse_exists.choose
private theorem collapse_upper (v : Plane) : collapse (upper v) = surfaceBase :=
  collapse_exists.choose_spec.1 v
private theorem collapse_disk (n : ℤ) (u : Disk) :
    collapse (diskEmb n u) = surfaceSphere n (diskSphere u) :=
  collapse_exists.choose_spec.2 n u

private theorem collapse_surj : Function.Surjective collapse := by
  intro w
  induction w using Quotient.inductionOn with
  | _ a =>
    obtain ⟨u,hu⟩ := diskSphere_surj a.2
    exact ⟨diskEmb a.1 u, (collapse_disk a.1 u).trans
      (congrArg (surfaceSphere a.1) hu)⟩

private theorem collapse_quotient : IsQuotientMap collapse := by
  refine isQuotientMap_iff_isClosed.mpr ⟨collapse_surj, fun s => ⟨fun h => h.preimage collapse.continuous, ?_⟩⟩
  intro h
  apply ((isQuotientMap_iff_isClosed.mp
    (isQuotientMap_quotient_mk' (s := wedgeSetoid ℤ))).2 s).mpr
  apply isClosed_sigma_iff.mpr
  intro n
  apply ((isQuotientMap_iff_isClosed.mp diskSphere_quotient).2 (surfaceSphere n ⁻¹' s)).mpr
  have he : diskSphere ⁻¹' (surfaceSphere n ⁻¹' s) =
      diskEmb n ⁻¹' (collapse ⁻¹' s) := by
    ext u
    change surfaceSphere n (diskSphere u) ∈ s ↔ collapse (diskEmb n u) ∈ s
    rw [collapse_disk]
  rw [he]
  exact h.preimage (diskEmb n).continuous

private theorem collapse_eq_base (p : Surface) : collapse p = surfaceBase ↔ ∃ v, upper v = p := by
  constructor
  · intro h
    rcases surface_cases p with h' | ⟨n,u,rfl⟩
    · exact h'
    rw [collapse_disk] at h
    have hh := Quotient.exact (s := wedgeSetoid ℤ) h
    change (⟨n,diskSphere u⟩ : Σ _ : ℤ, SphereTwo) = ⟨0,sphereBasepoint⟩ ∨
      (diskSphere u = sphereBasepoint ∧ sphereBasepoint = sphereBasepoint) at hh
    have hb : diskSphere u = sphereBasepoint := hh.elim (congrArg (fun a : Σ _ : ℤ, SphereTwo => a.2)) And.left
    exact ⟨_, ((diskEmb_eq_upper n u).mpr ((diskSphere_eq_base u).mp hb)).symm⟩
  · rintro ⟨v,rfl⟩
    exact collapse_upper v

private theorem collapse_fiber {p q : Surface} (h : collapse p = collapse q) :
    p = q ∨ (∃ v, upper v = p) ∧ ∃ v, upper v = q := by
  by_cases hb : collapse p = surfaceBase
  · exact Or.inr ⟨(collapse_eq_base p).mp hb, (collapse_eq_base q).mp (h.symm.trans hb)⟩
  have hq : collapse q ≠ surfaceBase := h ▸ hb
  obtain ⟨n,u,rfl⟩ := (surface_cases p).resolve_left (mt (collapse_eq_base p).mpr hb)
  obtain ⟨m,v,rfl⟩ := (surface_cases q).resolve_left (mt (collapse_eq_base q).mpr hq)
  rw [collapse_disk, collapse_disk] at h
  have hh := Quotient.exact (s := wedgeSetoid ℤ) h
  change (⟨n,diskSphere u⟩ : Σ _ : ℤ, SphereTwo) = ⟨m,diskSphere v⟩ ∨
    (diskSphere u = sphereBasepoint ∧ diskSphere v = sphereBasepoint) at hh
  have he := hh.resolve_right (fun hx => hb (by rw [collapse_disk,hx.1,surfaceSphere_base]))
  have hn : n = m := congrArg Sigma.fst he
  have huv : diskSphere u = diskSphere v := congrArg (fun a : Σ _ : ℤ, SphereTwo => a.2) he
  subst m
  rcases diskSphere_fiber u v huv with rfl | ⟨hu,_⟩
  · exact Or.inl rfl
  · exact (hb (by rw [collapse_disk, (diskSphere_eq_base u).mpr hu, surfaceSphere_base])).elim

private def chosenSurface (w : W) : Surface := (collapse_surj w).choose
private theorem collapse_chosen (w : W) : collapse (chosenSurface w) = w :=
  (collapse_surj w).choose_spec

private theorem surfaceMove_final_fiber {p q : Surface} (h : collapse p = collapse q) :
    surfaceMove (1,p) = surfaceMove (1,q) := by
  rcases collapse_fiber h with rfl | ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩
  · rfl
  · simp [surfaceMove_upper, upperMove]

private def expand : C(W,Surface) := by
  refine ⟨fun w => surfaceMove (1,chosenSurface w), collapse_quotient.continuous_iff.mpr ?_⟩
  have h : Continuous (fun p : Surface => surfaceMove (1,p)) :=
    surfaceMove.continuous.comp (continuous_const.prodMk continuous_id)
  exact h.congr (fun p => (surfaceMove_final_fiber (collapse_chosen (collapse p))).symm)

private theorem expand_collapse (p : Surface) : expand (collapse p) = surfaceMove (1,p) :=
  surfaceMove_final_fiber (collapse_chosen (collapse p))

private theorem surfaceMove_wedge_fiber (t : unitInterval) {p q : Surface} (h : collapse p = collapse q) :
    collapse (surfaceMove (t,p)) = collapse (surfaceMove (t,q)) := by
  rcases collapse_fiber h with rfl | ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩
  · rfl
  · simp [surfaceMove_upper, upperMove, collapse_upper]

private def surfaceWedge : Surface ≃ₕ W := by
  refine ⟨collapse, expand, ?_, ?_⟩
  · refine (show (ContinuousMap.id Surface).Homotopic (expand.comp collapse) from ⟨{
      toFun := surfaceMove
      continuous_toFun := surfaceMove.continuous
      map_zero_left := surfaceMove_zero
      map_one_left := fun p => (expand_collapse p).symm }⟩).symm
  · apply ContinuousMap.Homotopic.symm
    refine ⟨{
      toFun := fun q => collapse (surfaceMove (q.1,chosenSurface q.2))
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := fun _ => rfl }⟩
    · apply collapse_quotient.continuous_lift_prod_right
      exact (collapse.continuous.comp surfaceMove.continuous).congr
        (fun p => (surfaceMove_wedge_fiber p.1 (collapse_chosen (collapse p.2))).symm)
    · intro w
      exact (congrArg collapse (surfaceMove_zero (chosenSurface w))).trans (collapse_chosen w)



private def pathIn {B : Type*} [TopologicalSpace B] {S : Set B} {x y : B}
    (p : Path x y) (h : ∀ t, p t ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    Path (⟨x,hx⟩ : S) (⟨y,hy⟩ : S) where
  toFun t := ⟨p t, h t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem paths_homotopic_in {B : Type*} [TopologicalSpace B] {S : Set B}
    (hS : IsSimplyConnected S) {x y : B} (p q : Path x y)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : p.Homotopic q := by
  letI : SimplyConnectedSpace S := hS
  have hx : x ∈ S := by simpa using hp 0
  have hy : y ∈ S := by simpa using hp 1
  have h := (simply_connected_iff_paths_homotopic' (Y := S)).mp hS
  have hh := (h.2 (pathIn p hp hx hy) (pathIn q hq hx hy)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(S,B))
  exact hh

private theorem concat_connectors {B : Type*} [TopologicalSpace B] {o : B}
    {n : ℕ} (p : Fin (n+1) → B) (k : ∀ i, Path o (p i)) :
    (Path.concat p (fun i => (k i.castSucc).symm.trans (k i.succ))).Homotopic
      ((k 0).symm.trans (k (Fin.last n))) := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    exact (Path.Homotopic.symm_trans (k 0)).symm
  | succ n ih =>
    rw [Path.concat_succ]
    let left := (k 0).symm
    let middle := k (Fin.last n).castSucc
    let right := k (Fin.last (n + 1))
    have hcancel : ((left.trans middle).trans (middle.symm.trans right)).Homotopic
        (left.trans right) := by
      apply (Path.Homotopic.trans_assoc left middle _).trans
      apply (Path.Homotopic.refl left).hcomp
      apply (Path.Homotopic.trans_assoc middle middle.symm right).symm.trans
      exact ((Path.Homotopic.trans_symm middle).hcomp
        (Path.Homotopic.refl right)).trans (Path.Homotopic.refl_trans right)
    apply Path.Homotopic.trans _ hcancel
    exact (ih (p ∘ Fin.castSucc) (fun i => k i.castSucc)).hcomp
      (Path.Homotopic.refl (middle.symm.trans right))

private theorem cast_connector {B : Type*} [TopologicalSpace B] {o : B}
    (k : (x : B) → Path o x) {x' y' x y : B} (hx : x = x') (hy : y = y') :
    (((k x').symm.trans (k y')).cast hx hy) = (k x).symm.trans (k y) := by
  cases hx
  cases hy
  rfl

private theorem simplyConnected_of_two_open {B : Type*} [TopologicalSpace B]
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (sU : IsSimplyConnected U) (sV : IsSimplyConnected V)
    (sUV : IsPathConnected (U ∩ V)) : SimplyConnectedSpace B := by
  classical
  obtain ⟨o, ho⟩ := sUV.nonempty
  have hcover' (x : B) : x ∈ U ∨ x ∈ V := by
    have h : x ∈ U ∪ V := hcover.symm ▸ mem_univ x
    exact h
  have aux (x : B) : ∃ p : Path o x,
      (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) := by
    by_cases hu : x ∈ U <;> by_cases hv : x ∈ V
    · let j := sUV.joinedIn o ho x (show x ∈ U ∩ V from ⟨hu, hv⟩)
      exact ⟨j.somePath, fun _ t => (j.somePath_mem t).1, fun _ t => (j.somePath_mem t).2⟩
    · let j := sU.isPathConnected.joinedIn o ho.1 x hu
      exact ⟨j.somePath, fun _ => j.somePath_mem, fun h => (hv h).elim⟩
    · let j := sV.isPathConnected.joinedIn o ho.2 x hv
      exact ⟨j.somePath, fun h => (hu h).elim, fun _ => j.somePath_mem⟩
    · exact ((hcover' x).elim hu hv).elim
  choose k hk using aux
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨⟨⟨o⟩, fun x y => ⟨(k x).symm.trans (k y)⟩⟩, ?_⟩
  have each {x y : B} (γ : Path x y) : γ.Homotopic ((k x).symm.trans (k y)) := by
    let S : Bool → Set B := fun b => if b then U else V
    have hs (b : Bool) : IsOpen (S b) := by cases b <;> assumption
    have sS (b : Bool) : IsSimplyConnected (S b) := by cases b <;> assumption
    have cover : univ ⊆ ⋃ b, γ ⁻¹' S b := by
      intro t _
      rcases hcover' (γ t) with h | h
      · exact mem_iUnion.mpr ⟨true, h⟩
      · exact mem_iUnion.mpr ⟨false, h⟩
    obtain ⟨t, ht₀, htmono, ⟨n, ht₁⟩, hts⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval (fun b => (hs b).preimage γ.continuous) cover
    let u (i : Fin (n+1)) : unitInterval := t i.val
    let a (i : Fin (n+1)) := γ (u i)
    let f (i : Fin n) := γ.subpath (u i.castSucc) (u i.succ)
    let g (i : Fin n) := (k (a i.castSucc)).symm.trans (k (a i.succ))
    have hom (i : Fin n) : (f i).Homotopic (g i) := by
      obtain ⟨b, hb⟩ := hts i.val
      have hle : u i.castSucc ≤ u i.succ := htmono (Nat.le_succ i.val)
      have hm (s : unitInterval) : f i s ∈ S b := by
        have he : f i s ∈ γ '' Icc (u i.castSucc) (u i.succ) := by
          rw [← γ.range_subpath_of_le _ _ hle]
          exact mem_range_self s
        obtain ⟨z, hz, e⟩ := he
        rw [← e]
        exact hb hz
      have hleft : a i.castSucc ∈ S b := by simpa [a, f] using hm 0
      have hright : a i.succ ∈ S b := by simpa [a, f] using hm 1
      apply paths_homotopic_in (sS b) (f i) (g i) hm
      intro s
      have hh : ∀ z, z ∈ S b → ∀ t, k z t ∈ S b := by
        cases b
        · exact fun z => (hk z).2
        · exact fun z => (hk z).1
      have hspan := Path.trans_range ((k (a i.castSucc)).symm) (k (a i.succ))
      have hz : g i s ∈ range ((k (a i.castSucc)).symm) ∪ range (k (a i.succ)) :=
        hspan ▸ mem_range_self s
      rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [← ht]
        exact hh _ hleft (unitInterval.symm t)
      · rw [← ht]
        exact hh _ hright _
    have h := (Path.Homotopic.concat_subpath γ u).symm.trans
      ((Path.Homotopic.concat_hcomp a f g hom).trans (concat_connectors a (fun i => k (a i))))
    have hx : a 0 = x := by simp [a, u, ht₀]
    have hy : a (Fin.last n) = y := by simp [a, u, ht₁ n le_rfl]
    have h' := h.pathCast hx.symm hy.symm
    convert h' using 1
    · ext z
      change γ z = γ.subpath (t 0) (t n) z
      rw [ht₀, ht₁ n le_rfl]
      simp [Path.subpath_zero_one]
    · exact (cast_connector k hx.symm hy.symm).symm
  intro x y p q
  exact (each p).trans (each q).symm


private def badBase : Set Plane := range center

private theorem badBase_closed : IsClosed badBase := by
  have he : badBase = (fun v : Plane => v 0) ⁻¹' range (fun n : ℤ => (n : ℝ)) ∩
      (fun v : Plane => v 1) ⁻¹' ({0} : Set ℝ) := by
    ext v
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨⟨n,(center_zero n).symm⟩, by simp [center, EuclideanSpace.single_apply]⟩
    · rintro ⟨⟨n,hn⟩,hz⟩
      refine ⟨n, PiLp.ext (fun i => ?_)⟩
      fin_cases i
      · simpa [center_zero] using hn
      · simpa [center, EuclideanSpace.single_apply] using hz.symm
  rw [he]
  exact (Real.isClosed_range_intCast.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ 1))

private def patch (s : ℝ) : Set P' := {p | 0 < s * p.val.2 ∨ p.val.1 ∉ badBase}

private theorem patch_open (s : ℝ) : IsOpen (patch s) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val.snd)).union
    (badBase_closed.isOpen_compl.preimage continuous_subtype_val.fst)

private theorem avoids {p : Space} {s : ℝ} (h : 0 < s*p.2 ∨ p.1 ∉ badBase) : p ∈ deletedᶜ := by
  rintro ⟨n,hn⟩
  rcases h with h | h
  · rw [← hn, Prod.snd, mul_zero] at h
    exact lt_irrefl _ h
  · exact h ⟨n,congrArg Prod.fst hn⟩

private def patchPoint (s : ℝ) (p : Space) (h : 0 < s*p.2 ∨ p.1 ∉ badBase) : patch s :=
  ⟨⟨p,avoids h⟩,h⟩

private theorem patch_simply (s : ℝ) (hs : 0 < s*s) : IsSimplyConnected (patch s) := by
  let f : C(patch s, Plane) :=
    ⟨fun p => p.val.val.1, (continuous_subtype_val.comp continuous_subtype_val).fst⟩
  let g : C(Plane, patch s) :=
    ⟨fun v => patchPoint s (v,s) (Or.inl hs),
      ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _⟩
  let z (p : unitInterval × patch s) : ℝ :=
    (1-(p.1 : ℝ)) * p.2.val.val.2 + (p.1 : ℝ) * s
  have hz (p : unitInterval × patch s) :
      0 < s*z p ∨ p.2.val.val.1 ∉ badBase := by
    rcases p.2.prop with hp | hp
    · left
      have he : s*z p = (1-(p.1 : ℝ)) * (s*p.2.val.val.2) + (p.1 : ℝ) * (s*s) := by
        unfold z
        ring
      rw [he]
      exact convex_Ioi (0 : ℝ) hp hs (sub_nonneg.mpr p.1.prop.2) p.1.prop.1 (sub_add_cancel _ _)
    · exact Or.inr hp
  have h : (ContinuousMap.id (patch s)).Homotopic (g.comp f) := ⟨{
    toFun := fun p => patchPoint s (p.2.val.val.1,z p) (hz p)
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      unfold z
      fun_prop
    map_zero_left p := by
      apply Subtype.ext
      apply Subtype.ext
      simp [patchPoint,z]
    map_one_left p := by
      apply Subtype.ext
      apply Subtype.ext
      change (p.val.val.1,z (1,p)) = (p.val.val.1,s)
      simp [z] }⟩
  have h' : f.comp g = ContinuousMap.id Plane := rfl
  let e : (patch s) ≃ₕ Plane := ⟨f,g,h.symm, by rw [h']⟩
  exact e.simplyConnectedSpace_iff.mpr inferInstance

private theorem patch_inter : IsPathConnected (patch 1 ∩ patch (-1)) := by
  let D := ↥badBaseᶜ
  have hD : IsPathConnected badBaseᶜ :=
    (countable_range center).isPathConnected_compl_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num)
  letI : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp hD
  have hmem (p : P') : p ∈ patch 1 ∩ patch (-1) ↔ p.val.1 ∉ badBase := by
    constructor
    · rintro ⟨h₁,h₂⟩
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exfalso
        linarith
      · exact h₂
      · exact h₁
      · exact h₁
    · exact fun h => ⟨Or.inr h,Or.inr h⟩
  let f (p : D × ℝ) : ↥(patch 1 ∩ patch (-1)) :=
    ⟨⟨(p.1.val,p.2), avoids (s := 1) (Or.inr p.1.prop)⟩, (hmem _).mpr p.1.prop⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hs : Function.Surjective f :=
    fun p => ⟨(⟨p.val.val.1,(hmem p.val).mp p.prop⟩,p.val.val.2),rfl⟩
  exact isPathConnected_iff_pathConnectedSpace.mpr (hs.pathConnectedSpace hf)

private theorem punctured_simply : SimplyConnectedSpace P' := by
  refine simplyConnected_of_two_open (patch 1) (patch (-1)) (patch_open _) (patch_open _)
    ?_ (patch_simply 1 (by norm_num)) (patch_simply (-1) (by norm_num)) patch_inter
  apply eq_univ_iff_forall.mpr
  intro p
  rcases lt_trichotomy p.val.2 0 with hn | hz | hp
  · exact Or.inr (Or.inl (by linarith))
  · refine Or.inl (Or.inr ?_)
    rintro ⟨n,hn⟩
    exact p.prop ⟨n, Prod.ext hn hz.symm⟩
  · exact Or.inl (Or.inl (by linarith))

private theorem planeVec_cont : Continuous (fun p : ℝ × ℝ => planeVec p.1 p.2) := by
  apply (PiLp.homeomorph 2 _).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

private def coordsP : (ℝ × (ℝ × ℝ)) ≃ₜ Space where
  toFun p := (planeVec p.1 p.2.1, p.2.2)
  invFun p := (p.1 0, (p.1 1, p.2))
  left_inv _ := rfl
  right_inv p := by
    apply Prod.ext
    · apply PiLp.ext
      intro i
      fin_cases i <;> rfl
    · rfl
  continuous_toFun :=
    (planeVec_cont.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  continuous_invFun :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).prodMk
      (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).prodMk continuous_snd)

private theorem coordsP_puncture (n : ℤ) : coordsP ((n:ℝ),(0,0)) = (center n,0) := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [coordsP, planeVec, center, EuclideanSpace.single_apply]
  · rfl

private def puncturedCoords : P ≃ₜ P' := coordsP.subtype (fun p => not_congr (by
  constructor
  · rintro ⟨⟨n,hn⟩,hp⟩
    refine ⟨n, ?_⟩
    exact (coordsP_puncture n).symm.trans
      (congrArg coordsP (Prod.ext hn (mem_singleton_iff.mp hp).symm))
  · rintro ⟨n,hn⟩
    have hh : ((n:ℝ),(0,0)) = p := coordsP.injective ((coordsP_puncture n).trans hn)
    exact ⟨⟨n,congrArg Prod.fst hh⟩, mem_singleton_iff.mpr (congrArg Prod.snd hh).symm⟩))

private def coverWedge : X ≃ₕ WedgeOfSpheres ℤ :=
  (projectionHomotopyEquiv ℝ P).trans (puncturedCoords.toHomotopyEquiv.trans
    (surfaceEquiv.trans surfaceWedge))

private theorem coverSimply : SimplyConnectedSpace X :=
  ((projectionHomotopyEquiv ℝ P).trans puncturedCoords.toHomotopyEquiv).simplyConnectedSpace_iff.mpr
    punctured_simply

end

end OMA.MO442154

open OMA.MO442154 OMA.S_mo_442154 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442154.main) := by
  intro h
  obtain ⟨r, ⟨e⟩⟩ := h LiftX LiftG (manifold_lift_X lifted_X_orientable)
    (liftedWedge coverWedge) lift_fg_G lift_continuous_action lift_cancel_action
    (liftedSimplyConnected coverSimply) lifted_quotient_cover
    (manifold_lift_Q lifted_Q_orientable)
  obtain ⟨f, hf⟩ := circle_product_homology_surjects (sample 0)
  exact (no_finite_rank_of_circle_surjection coverWedge f hf r).false e
