import OMAStatements.S_mo_338772
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace Mathoverflow338772

open CategoryTheory Limits Pretriangulated
open scoped ModuleCat.Algebra

universe u

/-! ### Public definitions -/

/-- Two `k`-algebras `A` and `B` are derived equivalent over `k` if their unbounded derived
categories of modules possess a `k`-linear triangulated equivalence. -/
def DerivedEquivalent (k : Type u) [CommRing k]
    (A : Type u) [Ring A] [Algebra k A]
    (B : Type u) [Ring B] [Algebra k B] : Prop :=
  ∀ [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)],
    ∃ (E : DerivedCategory (ModuleCat.{u} A) ≌ DerivedCategory (ModuleCat.{u} B))
      (_ : E.functor.CommShift ℤ),
      E.functor.IsTriangulated ∧ E.functor.Linear k

/-- Flatness over `k` is a derived invariant if for every pair of `k`-algebras `A` and `B`
derived equivalent over `k`, flatness of `A` over `k` implies flatness of `B` over `k`. -/
def IsFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B],
    Module.Flat k A → DerivedEquivalent k A B → Module.Flat k B

/-- The full object property of bounded-cohomology complexes in `DerivedCategory (ModuleCat A)`. -/
def IsBoundedCohomology {A : Type u} [Ring A]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)] :
    ObjectProperty (DerivedCategory (ModuleCat.{u} A)) :=
  fun X ↦ ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) < |n| →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj X)

/-- Two `k`-algebras `A` and `B` are bounded-derived equivalent over `k` if their bounded
derived categories `D^b(Mod-A)` and `D^b(Mod-B)` possess a `k`-linear triangulated equivalence. -/
def BoundedDerivedEquivalent (k : Type u) [CommRing k]
    (A : Type u) [Ring A] [Algebra k A]
    (B : Type u) [Ring B] [Algebra k B] : Prop :=
  ∀ [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)]
    [(@IsBoundedCohomology A _ _).IsTriangulated]
    [(@IsBoundedCohomology B _ _).IsTriangulated],
    ∃ (E : (@IsBoundedCohomology A _ _).FullSubcategory ≌
          (@IsBoundedCohomology B _ _).FullSubcategory)
      (_ : E.functor.CommShift ℤ),
      E.functor.IsTriangulated ∧ E.functor.Linear k

/-- Flatness over `k` is a bounded-derived invariant if `BoundedDerivedEquivalent k A B`
preserves `Module.Flat k` for all `k`-algebras `A` and `B`. -/
def IsBoundedFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B],
    Module.Flat k A → BoundedDerivedEquivalent k A B → Module.Flat k B

/-- A cochain complex `T` of `A`-modules is a Rickard tilting complex supported in `[a, b]` if
`T` vanishes outside `[a, b]`, each `T.X n` is a finitely generated projective `A`-module, `T`
is self-orthogonal in all nonzero shifts in `D(Mod-A)`, and every thick triangulated subcategory
containing `T` also contains `A[0]`. -/
def IsTiltingComplex (A : Type u) [Ring A]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) : Prop :=
  a ≤ b ∧
    (∀ n : ℤ, n < a ∨ b < n → IsZero (T.X n)) ∧
    (∀ n : ℤ, Module.Finite A (T.X n) ∧ Module.Projective A (T.X n)) ∧
    (∀ n : ℤ, n ≠ 0 →
      ∀ f : DerivedCategory.Q.obj T ⟶ (DerivedCategory.Q.obj T)⟦n⟧, f = 0) ∧
    (∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} A))),
      P.IsTriangulated →
      (∀ X Y : DerivedCategory (ModuleCat.{u} A),
        ∀ (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → P Y → P X) →
      P (DerivedCategory.Q.obj T) →
      P ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)))

/-- Flatness over `k` is invariant under Rickard tilting complexes if for every `k`-flat
algebra `A`, every tilting complex `T` over `A`, and every `k`-algebra `B` whose opposite ring
is `k`-algebra isomorphic to `End_{D(Mod-A)}(T)`, `B` is `k`-flat. -/
def IsTiltingComplexDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ),
    Module.Flat k A → IsTiltingComplex A T a b →
    Nonempty (B ≃ₗ[k] End (DerivedCategory.Q.obj T)) → Module.Flat k B

/-- A left `A`-module `T` is a classical `1`-tilting module if `T` has a `2`-term finitely
generated projective resolution `0 -> P_1 -> P_0 -> T -> 0`, satisfies `Ext_A^n(T, T) = 0` for
all `n ≠ 0` in `D(Mod-A)`, and `A` has a `2`-term coresolution `0 -> A -> T_0 -> T_1 -> 0`
with `T_0, T_1` direct summands of finite direct sums of copies of `T`. -/
def IsOneTiltingModule (A : Type u) [Ring A]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : Type u) [AddCommGroup T] [Module A T] : Prop :=
  (∃ (P₁ : Type u) (_ : AddCommGroup P₁) (_ : Module A P₁)
      (P₀ : Type u) (_ : AddCommGroup P₀) (_ : Module A P₀)
      (ι : P₁ →ₗ[A] P₀) (π : P₀ →ₗ[A] T),
      Module.Finite A P₁ ∧ Module.Projective A P₁ ∧
      Module.Finite A P₀ ∧ Module.Projective A P₀ ∧
      Function.Injective ι ∧ Function.Surjective π ∧
      LinearMap.range ι = LinearMap.ker π) ∧
  (∀ n : ℤ, n ≠ 0 →
    ∀ f : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A T) ⟶
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A T))⟦n⟧,
      f = 0) ∧
  (∃ (m₀ m₁ : ℕ) (T₀ : Type u) (_ : AddCommGroup T₀) (_ : Module A T₀)
      (T₁ : Type u) (_ : AddCommGroup T₁) (_ : Module A T₁)
      (i₀ : T₀ →ₗ[A] (Fin m₀ → T)) (r₀ : (Fin m₀ → T) →ₗ[A] T₀)
      (i₁ : T₁ →ₗ[A] (Fin m₁ → T)) (r₁ : (Fin m₁ → T) →ₗ[A] T₁)
      (α : A →ₗ[A] T₀) (β : T₀ →ₗ[A] T₁),
      r₀.comp i₀ = LinearMap.id ∧ r₁.comp i₁ = LinearMap.id ∧
      Function.Injective α ∧ Function.Surjective β ∧
      LinearMap.range α = LinearMap.ker β)

/-- Flatness over `k` is invariant under classical `1`-tilting modules if whenever `A` is a
`k`-flat algebra, `T` is a `1`-tilting `A`-module, and `B` is a `k`-algebra whose underlying
`k`-module is isomorphic to `End_A(T)`, `B` is `k`-flat. -/
def IsOneTiltingDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : Type u) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T],
    Module.Flat k A → IsOneTiltingModule A T →
    Nonempty (B ≃ₗ[k] (T →ₗ[A] T)) → Module.Flat k B

/-- Flatness over `k` is a derived invariant among module-finite `k`-algebras if
`DerivedEquivalent k A B` preserves `Module.Flat k` for all `A, B` finite as `k`-modules. -/
def IsModuleFiniteFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]
    (B : Type u) [Ring B] [Algebra k B] [Module.Finite k B],
    Module.Flat k A → DerivedEquivalent k A B → Module.Flat k B

/-- Flatness over `k` is a bare (not necessarily `k`-linear) ring derived invariant if every
triangulated equivalence `D(Mod-A) ≌ D(Mod-B)` preserves `Module.Flat k`. -/
def IsRingFlatDerivedInvariant (k : Type u) [CommRing k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B],
    Module.Flat k A →
    (∀ [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
      [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)],
      ∃ (E : DerivedCategory (ModuleCat.{u} A) ≌ DerivedCategory (ModuleCat.{u} B))
        (_ : E.functor.CommShift ℤ),
        E.functor.IsTriangulated) →
    Module.Flat k B

/-- A `k`-module `M` has flat dimension at most `d` (defined inductively by short exact
sequences with flat middle term). -/
def HasFlatDimLE (k : Type u) [CommRing k] :
    ℕ → ∀ (M : Type u) [AddCommGroup M] [Module k M], Prop
  | 0, M, _, _ => Module.Flat k M
  | d + 1, M, _, _ =>
      ∃ (F₁ : Type u) (_ : AddCommGroup F₁) (_ : Module k F₁)
        (F₀ : Type u) (_ : AddCommGroup F₀) (_ : Module k F₀)
        (ι : F₁ →ₗ[k] F₀) (π : F₀ →ₗ[k] M),
        HasFlatDimLE k d F₁ ∧ Module.Flat k F₀ ∧
          Function.Injective ι ∧ Function.Surjective π ∧
            LinearMap.range ι = LinearMap.ker π

/-- A `k`-module `M` has finite flat dimension if `HasFlatDimLE k d M` holds for some `d : ℕ`. -/
def HasFiniteFlatDim (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] :
    Prop :=
  ∃ d : ℕ, HasFlatDimLE k d M

/-- A `k`-module `M` has flat dimension equal to `1` if `M` is not `k`-flat and fits into a
short exact sequence `0 -> F_1 -> F_0 -> M -> 0` with `F_1` and `F_0` flat over `k`. -/
def HasFlatDimOne (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] : Prop :=
  ¬ Module.Flat k M ∧
    ∃ (F₁ : Type u) (_ : AddCommGroup F₁) (_ : Module k F₁)
      (F₀ : Type u) (_ : AddCommGroup F₀) (_ : Module k F₀)
      (ι : F₁ →ₗ[k] F₀) (π : F₀ →ₗ[k] M),
      Module.Flat k F₁ ∧ Module.Flat k F₀ ∧
        Function.Injective ι ∧ Function.Surjective π ∧
          LinearMap.range ι = LinearMap.ker π

/-- A commutative ring `k` has big finitistic flat dimension zero (`FFD(k) = 0`) if every
`k`-module of finite flat dimension is flat. -/
def HasFinitisticFlatDimZero (k : Type u) [CommRing k] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module k M], HasFiniteFlatDim k M → Module.Flat k M

/-- A commutative ring `k` has little finitistic flat dimension zero (`fFD(k) = 0`) if every
finitely generated `k`-module of finite flat dimension is flat. -/
def HasLittleFinitisticFlatDimZero (k : Type u) [CommRing k] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M],
    HasFiniteFlatDim k M → Module.Flat k M

/-- A `k`-module `M` has projective dimension equal to `1` if `M` is not projective and fits
into a short exact sequence `0 -> P_1 -> P_0 -> M -> 0` with `P_1` and `P_0` projective. -/
def HasProjDimOne (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M] : Prop :=
  ¬ Module.Projective k M ∧
    ∃ (P₁ : Type u) (_ : AddCommGroup P₁) (_ : Module k P₁)
      (P₀ : Type u) (_ : AddCommGroup P₀) (_ : Module k P₀)
      (ι : P₁ →ₗ[k] P₀) (π : P₀ →ₗ[k] M),
      Module.Projective k P₁ ∧ Module.Projective k P₀ ∧
        Function.Injective ι ∧ Function.Surjective π ∧
          LinearMap.range ι = LinearMap.ker π

/-- A commutative ring `k` is von Neumann regular if every `r : k` satisfies `r = s * r ^ 2`
for some `s : k`. -/
def IsVonNeumannRegularRing (k : Type u) [CommRing k] : Prop :=
  ∀ r : k, ∃ s : k, r = s * r ^ 2

/-- A commutative ring `k` has finitely generated principal annihilators if `Ann_k(r)` is
finitely generated for every `r : k` (in particular, this holds for every coherent or
Noetherian commutative ring). -/
def HasFGPrincipalAnnihilators (k : Type u) [CommRing k] : Prop :=
  ∀ r : k, (Ideal.span ({r} : Set k)).annihilator.FG
/-! ### Section 1: Flat dimension, syzygy descent, and bounded flat cochain complexes -/

open Category HomologicalComplex Preadditive DerivedCategory
open ModuleCat (of ofHom)
open LinearMap (range ker mem_ker codRestrict)
open Module (Flat Projective)
open IsLocalRing (maximalIdeal)
open Function (Injective Surjective Bijective)
open CochainComplex (mappingCone)
open Submodule (mkQ mem_bot mem_top)
open Submodule.Quotient (mk_eq_zero)
open Finset (sum_congr sum_eq_single sum_eq_zero mem_univ mem_range)
open IsLocalization (mk' exists_mk'_eq lift_eq)
open Limits (IsZero)
open Module.associatedPrimes
  (preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule)
open IsLocalization.AtPrime (mk'_mem_maximal_iff)
open ComplexShape (up)
open CochainComplex.HomComplex.Cocycle (mem_iff)
open Subsingleton (elim)
open Ideal (span mem_span_singleton)
open Finsupp (linearCombination notMem_support_iff)
open ObjectProperty (homMk)
open Quotient (inductionOn inductionOn')
open RingHom (ker_isMaximal_of_surjective)
open Module.Flat (lTensor_preserves_injective_linearMap rTensor_preserves_injective_linearMap
  iff_lTensor_injective' of_free)
open Ideal.Quotient (eq_zero_iff_mem)
open LinearMap (toSpanSingleton lTensor_surjective ker_eq_bot)
open Polynomial (aeval eval coeff degree natDegree C_eq_zero)
open DFinsupp (finsetSum_apply single_add single_zero single_smul single_eq_same single_eq_of_ne
  sumAddHom_single)
open Iso (inv_hom_id hom_inv_id inv_hom_id_assoc hom_inv_id_assoc)
open ModuleCat (hom_add hom_ofHom)

private abbrev ACG := AddCommGroup

private abbrev CRg := CommRing

private abbrev MFn := @Module.Finite

private abbrev MCat (A : Type u) [Ring A] := ModuleCat.{u} A

private abbrev CCpx (A : Type u) [Ring A] := CochainComplex (MCat A) ℤ

private abbrev HDC (A : Type u) [Ring A] := HasDerivedCategory.{u + 1} (MCat A)

private abbrev DCat (A : Type u) [Ring A] [HDC A] := DerivedCategory (MCat A)

private abbrev ObjP := @ObjectProperty

private noncomputable abbrev sFun (A : Type u) [Ring A] [HDC A] := singleFunctor (MCat A)

private noncomputable abbrev sIso (A : Type u) [Ring A] [HDC A] := singleFunctorIsoCompQ (MCat A)

private noncomputable abbrev mCne := @mappingCone

private noncomputable abbrev sObX {A : Type u} [Ring A] (n : ℤ) (M : MCat A) :=
  singleObjXSelf (.up ℤ) n M

private abbrev sZrX {A : Type u} [Ring A] (n : ℤ) (M : MCat A) :=
  isZero_single_obj_X (.up ℤ) n M

private abbrev che := @HomologicalComplex.hom_ext

private abbrev mhx := @ModuleCat.hom_ext

private abbrev cga := @congr_arg

private abbrev pex := @Prod.ext

private abbrev sex := @Subtype.ext

private abbrev lme := @LinearMap.ext

private abbrev cEq := @CochainComplex.HomComplex.Cocycle.equivHom

private abbrev ibC := @IsBoundedCohomology

private abbrev Pol := Polynomial

private abbrev mkS := @Submodule.mkQ_surjective

private noncomputable abbrev fls := @Finsupp.lsingle

private abbrev mmi := @ModuleCat.mono_iff_injective

private abbrev cii := @ConcreteCategory.isIso_iff_bijective

private abbrev Sbm := Submodule

private abbrev Idl := Ideal

private abbrev Fst := Finset

private abbrev szm := @Submodule.zero_mem

private abbrev TPr := @TensorProduct

private abbrev IST := @IsScalarTower

private abbrev dfe := @DFinsupp.ext

private abbrev fpe := @Finsupp.ext

private abbrev HFL := @HasFlatDimLE

private abbrev FDI := @IsFlatDerivedInvariant

private abbrev FFD := @HasFinitisticFlatDimZero

private abbrev ILR := @IsLocalRing

private abbrev LAp := @Localization.AtPrime

private abbrev ca2 := @congr_arg₂

private abbrev cgh := @congr_hom

private noncomputable abbrev hFn (A : Type u) [Ring A] [HDC A] :=
  DerivedCategory.homologyFunctor (MCat A)

private abbrev NEm := Nonempty

private abbrev Ssg := Subsingleton

private abbrev DqE := DecidableEq

private abbrev cMn := @cancel_mono

private abbrev cEp := @cancel_epi

private abbrev lAs := @le_antisymm

private abbrev dLH := @DFinsupp.lhom_ext'

private abbrev dId := @DFinsupp.induction

private noncomputable abbrev tMD := @triangleOfSES_distinguished

private noncomputable abbrev mTD := @mappingCone_triangle_distinguished

private abbrev cDT := @complete_distinguished_triangle_morphism

private abbrev iRD := @inv_rot_of_distTriang

private abbrev rDT := @rot_of_distTriang

private abbrev cZ1 := @comp_distTriang_mor_zero₁₂

private abbrev yE2 := @Triangle.yoneda_exact₂

private abbrev cE2 := @Triangle.coyoneda_exact₂

private abbrev hIC := @Hom.isIso_of_components

private noncomputable abbrev sFA := @shiftFunctorAdd'

private noncomputable abbrev sFZ := @shiftFunctorZero

private abbrev cCY := @CochainComplex.HomComplex.Cocycle

private abbrev oHE := @ObjectProperty.hom_ext

private abbrev mRS := @LinearMap.mem_range_self

private abbrev cSC := @Classical.choose_spec

private noncomputable abbrev cCh := @Classical.choose

private lemma qa1 {k : Type u} [CRg k]
  {K G1 G2 : Type u} [ACG K] [Module k K]
  [ACG G1] [Module k G1] [ACG G2] [Module k G2]
  {i : K →ₗ[k] G1} {p : G1 →ₗ[k] G2}
  (z : range i = ker p) (hp : Surjective p)
  (Q : Type u) [ACG Q] [Module k Q] :
  Function.Exact (i.rTensor Q) (p.rTensor Q) ∧ Surjective (p.rTensor Q) :=
 ⟨rTensor_exact Q (LinearMap.exact_iff.mpr z.symm) hp, LinearMap.rTensor_surjective Q hp⟩

private lemma qF {k : Type u} [CRg k]
  {M1 M2 N1 N2 : Type u} [ACG M1] [Module k M1] [ACG M2] [Module k M2]
  [ACG N1] [Module k N1] [ACG N2] [Module k N2]
  (f : M1 →ₗ[k] M2) (g : N1 →ₗ[k] N2) (z : TPr k M1 N1) :
  g.lTensor M2 (f.rTensor N1 z) = f.rTensor N2 (g.lTensor M1 z) := by
 have hc : (g.lTensor M2).comp (f.rTensor N1) = (f.rTensor N2).comp (g.lTensor M1) := by
  ext m n; rfl
 exact cga (fun h ↦ h z) hc

private lemma qaC {k : Type u} [CRg k] (Q : Type u) [ACG Q] [Module k Q] : ∃ (R : Type u)
  (_ : ACG R) (_ : Module k R) (F : Type u) (_ : ACG F) (_ : Module k F) (j : R →ₗ[k] F)
   (π : F →ₗ[k] Q),
   Flat k F ∧ Injective j ∧ Surjective π ∧ range j = ker π := by
 let π : (Q →₀ k) →ₗ[k] Q := linearCombination k id
 have hπ : Surjective π := fun q ↦ ⟨Finsupp.single q 1, by
  change linearCombination k id (Finsupp.single q 1) = q
  rw [Finsupp.linearCombination_single, id_eq, one_smul]⟩
 have z : Module.Free k (Q →₀ k) := Module.Free.finsupp k k Q
 have y : Flat k (Q →₀ k) := let _ := z; of_free
 exact ⟨ker π, inferInstance, inferInstance, Q →₀ k, inferInstance, inferInstance,
  (ker π).subtype, π, y, (ker π).injective_subtype, hπ,
  Submodule.range_subtype _⟩

private lemma qI {k : Type u} [CRg k]
  {K G1 G2 : Type u} [ACG K] [Module k K]
  [ACG G1] [Module k G1] [ACG G2] [Module k G2]
  {i : K →ₗ[k] G1} {p : G1 →ₗ[k] G2}
  (hi : Injective i) (hp : Surjective p)
  (o : range i = ker p) (m : Flat k G2)
  (Q : Type u) [ACG Q] [Module k Q] :
  Injective (i.rTensor Q) := by
 rcases qaC (k := k) Q with
  ⟨R, aR, mR, F, aF, mF, j, π, hF, hj, hπ, hexRπ⟩
 let _ := aR; let _ := mR; let _ := aF; let _ := mF
 have hjπ : Function.Exact j π := LinearMap.exact_iff.mpr hexRπ.symm
 have n : Function.Exact (j.lTensor K) (π.lTensor K) := lTensor_exact K hjπ hπ
 have y : Function.Exact (j.lTensor G1) (π.lTensor G1) := lTensor_exact G1 hjπ hπ
 have hlG₂_inj : Injective (j.lTensor G2) := by
  have _ := m; exact lTensor_preserves_injective_linearMap j hj
 have z : Injective (i.rTensor F) := by
  have _ := hF; exact rTensor_preserves_injective_linearMap i hi
 have r : Function.Exact (i.rTensor F) (p.rTensor F) := (qa1 o hp F).1
 have s : Function.Exact (i.rTensor R) (p.rTensor R) := (qa1 o hp R).1
 rw [injective_iff_map_eq_zero]; intro u hu; obtain ⟨v, rfl⟩ := lTensor_surjective K hπ u
 have h1 : π.lTensor G1 (i.rTensor F v) = 0 := by
  rw [qF i π v, hu]
 obtain ⟨w, hw⟩ := (y _).mp h1
 have h2 : j.lTensor G2 (p.rTensor R w) = 0 := by
  rw [qF p j w, hw]; exact r.apply_apply_eq_zero v
 have h3 : p.rTensor R w = 0 := hlG₂_inj (by rwa [map_zero]); obtain ⟨t, ht⟩ := (s _).mp h3
 have h4 : i.rTensor F (j.lTensor K t) = i.rTensor F v := by
  rw [← qF i j t, ht, hw]
 rw [(z h4).symm]; exact n.apply_apply_eq_zero t

private lemma qad {k : Type u} [CRg k]
  {K G1 G2 : Type u} [ACG K] [Module k K]
  [ACG G1] [Module k G1] [ACG G2] [Module k G2]
  {i : K →ₗ[k] G1} {p : G1 →ₗ[k] G2}
  (hi : Injective i) (hp : Surjective p)
  (v : range i = ker p)
  (r : Flat k G1) (s : Flat k G2) :
  Flat k K := by
 rw [iff_lTensor_injective']; intro I; have t : Injective (i.rTensor I) := qI hi hp v s I
 have w : Injective (I.subtype.lTensor G1) := by
  have _ := r; exact lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
 intro x y hxy; apply t; apply w
 have z : (I.subtype.lTensor G1).comp (i.rTensor I) = (i.rTensor k).comp (I.subtype.lTensor K) :=
   by
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
 have hx := cga (fun f ↦ f x) z; have hy := cga (fun f ↦ f y) z
 simp only [LinearMap.comp_apply] at hx hy; rw [hx, hy, hxy]

private lemma qaL {k : Type u} [CRg k]
  {K E G : Type u} [ACG K] [Module k K]
  [ACG E] [Module k E] [ACG G] [Module k G]
  {i : K →ₗ[k] E} {p : E →ₗ[k] G}
  (hi : Injective i) (hp : Surjective p)
  (y : range i = ker p)
  (hK : Flat k K) (hG : Flat k G) :
  Flat k E := by
 rw [iff_lTensor_injective']; intro I; rw [injective_iff_map_eq_zero]; intro u hu
 have t : p.rTensor k (I.subtype.lTensor E u) = 0 := by rw [hu, map_zero]
 have o : I.subtype.lTensor G (p.rTensor I u) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
   LinearMap.comp_apply, t]
 have r : Injective (I.subtype.lTensor G) := by
  have _ := hG; exact lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
 have w : p.rTensor I u = 0 := r (by rwa [map_zero]); obtain ⟨v, rfl⟩ := ((qa1 y hp I).1 _).mp w
 have hik : i.rTensor k (I.subtype.lTensor K v) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
   LinearMap.comp_apply, hu]
 have z : Injective (i.rTensor k) := qI hi hp y hG k
 have s : Injective (I.subtype.lTensor K) := by
  have _ := hK; exact lTensor_preserves_injective_linearMap I.subtype I.injective_subtype
 have hv : v = 0 := s (by rw [map_zero]; exact z (by rwa [map_zero])); rw [hv, map_zero]

private lemma qM {k : Type u} [CRg k]
  {F1 F0 G M : Type u} [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  [ACG G] [Module k G] [ACG M] [Module k M]
  {ι : F1 →ₗ[k] F0} {π : F0 →ₗ[k] M} (p : G →ₗ[k] M)
  (hι : Injective ι) (hπ : Surjective π) (hιπ : range ι = ker π) :
  let E : Sbm k (F0 × G) := ker (π.comp (LinearMap.fst k F0 G) - p.comp (LinearMap.snd k F0 G))
  ∃ (α : F1 →ₗ[k] E) (β : E →ₗ[k] G), Injective α ∧ Surjective β ∧ range α = ker β := by
 intro E
 refine ⟨codRestrict E ((LinearMap.inl k F0 G).comp ι) (fun x ↦ by
   simp [E, mem_ker.mp (hιπ ▸ mRS ι x)]),
  (LinearMap.snd k F0 G).comp E.subtype,
  fun x y h ↦ hι (cga (fun z : E ↦ z.1.1) h),
  fun g ↦ let ⟨f0, w⟩ := hπ (p g); ⟨⟨(f0, g), by simp [E, w]⟩, rfl⟩, ?_⟩
 ext ⟨⟨f0, g⟩, hfg⟩
 refine ⟨by rintro ⟨x, hx⟩; exact cga (fun z : E ↦ z.1.2) hx.symm, fun (hg : g = 0) ↦ ?_⟩
 subst hg; obtain ⟨x, rfl⟩ : f0 ∈ range ι := hιπ.symm ▸ (by simpa [E] using hfg : π f0 = 0)
 exact ⟨x, sex rfl⟩

private lemma qaf {k : Type u} [CRg k]
  {X E G : Type u} [ACG X] [Module k X] [ACG E] [Module k E]
  [ACG G] [Module k G] {α : X →ₗ[k] E} {β : E →ₗ[k] G}
  (hα : Injective α) (hβ : Surjective β)
  (hαβ : range α = ker β) (hG : Flat k G) :
  let qE : (E →₀ k) →ₗ[k] E := linearCombination k id; let J : Sbm k (E →₀ k) := ker qE
  Flat k (E →₀ k) ∧ Surjective qE ∧ ∃ (H : Sbm k (E →₀ k)) (ιJ : J →ₗ[k] H) (pH : H →ₗ[k] X),
    Flat k H ∧ Injective ιJ ∧ Surjective pH ∧ range ιJ = ker pH := by
 intro qE J; have t : Surjective qE := fun e ↦ ⟨Finsupp.single e 1, by simp [qE]⟩
 have hQ : Flat k (E →₀ k) := of_free; let H : Sbm k (E →₀ k) := ker (β.comp qE)
 have w : ∀ h : H, ∃ x : X, α x = qE h.1 := fun h ↦ (SetLike.ext_iff.mp hαβ (qE h.1)).mpr
  (mem_ker.mp h.2)
 let pH : H →ₗ[k] X :=
  { toFun := fun h ↦ (w h).choose
    map_add' := fun a b ↦ hα (by
     rw [map_add, (w (a + b)).choose_spec, (w a).choose_spec, (w b).choose_spec]
     exact map_add qE a.1 b.1)
    map_smul' := fun r a ↦ hα (by
     rw [map_smul, (w (r • a)).choose_spec, (w a).choose_spec]
     exact map_smul qE r a.1) }
 have v : ∀ h : H, α (pH h) = qE h.1 := fun h ↦ (w h).choose_spec
 let ιJ : J →ₗ[k] H := codRestrict H J.subtype
  (fun z ↦ mem_ker.mpr (by
   change β (qE z.1) = 0; rw [mem_ker.mp z.2, map_zero]))
 refine ⟨hQ, t, H, ιJ, pH, @qad k _ H (E →₀ k) G _ _ _ _ _ _ H.subtype (β.comp qE)
   H.injective_subtype (hβ.comp t) (Submodule.range_subtype H) hQ hG,
  fun a b h ↦ sex (cga (fun z : H ↦ z.1) h),
  fun x ↦ let ⟨y, hy⟩ := t (α x)
   ⟨⟨y, by simp [H, hy, mem_ker.mp (hαβ ▸ mRS α x)]⟩, hα (by rw [v, hy])⟩, ?_⟩
 ext h
 exact ⟨by rintro ⟨z, rfl⟩; exact hα (by
   rw [v, show qE (ιJ z).1 = 0 from mem_ker.mp z.2, map_zero]),
  fun hh ↦ ⟨⟨h.1, by rw [mem_ker, ← v h, mem_ker.mp hh, map_zero]⟩, sex rfl⟩⟩

private lemma qC {k : Type u} [CRg k] : ∀ {d : ℕ} {K G M : Type u} [ACG K] [Module k K] [ACG G]
   [Module k G] [ACG M] [Module k M]
   {i : K →ₗ[k] G} {p : G →ₗ[k] M},
   Injective i → Surjective p →
   range i = ker p →
   Flat k G → HFL k (d + 1) M → HFL k d K
 | 0, _, G, _, _, _, _, _, _, _, _, p, hi, hp, hex, hG,
   ⟨_, a1, m1, F0, a0, m0, _, π, hF1, hF0, hι, hπ, hιπ⟩ => by
   let _ := a1; let _ := m1; let _ := a0; let _ := m0
   obtain ⟨α, β, hα, hβ, hαβ⟩ := qM p hι hπ hιπ
   obtain ⟨α', β', hα', hβ', hα'β'⟩ := qM π hi hp hex
   let y : ker (p.comp (LinearMap.fst k G F0) - π.comp (LinearMap.snd k G F0)) ≃ₗ[k] ker
     (π.comp (LinearMap.fst k F0 G) - p.comp (LinearMap.snd k F0 G)) :=
    { toFun := fun z ↦ ⟨z.1.swap, mem_ker.mpr (sub_eq_zero.mpr
       (sub_eq_zero.mp (mem_ker.mp z.2)).symm)⟩
      invFun := fun z ↦ ⟨z.1.swap, mem_ker.mpr (sub_eq_zero.mpr
       (sub_eq_zero.mp (mem_ker.mp z.2)).symm)⟩
      left_inv := fun _ ↦ sex rfl, right_inv := fun _ ↦ sex rfl
      map_add' := fun _ _ ↦ sex rfl, map_smul' := fun _ _ ↦ sex rfl }
   have _ : Flat k _ := qaL hα hβ hαβ hF1 hG
   exact qad hα' hβ' hα'β' (Flat.of_linearEquiv y) hF0
 | d + 1, _, G, _, _, _, _, _, _, _, _, p, hi, hp, hex, hG,
   ⟨_, a1, m1, F0, a0, m0, _, π, hF1, hF0, hι, hπ, hιπ⟩ => by
   let _ := a1; let _ := m1; let _ := a0; let _ := m0
   obtain ⟨α, β, hα, hβ, hαβ⟩ := qM p hι hπ hιπ
   obtain ⟨hQ, m, H, ιJ, pH, hH, hιJ, l, r⟩ := qaf hα hβ hαβ hG
   have g := @qC k _ d _ (↥H) _ (Submodule.addCommGroup _) (Submodule.module _)
    (Submodule.addCommGroup H) H.module _ _ ιJ pH hιJ l r hH hF1
   have e : HFL k (d + 1) _ :=
    ⟨_, Submodule.addCommGroup _, Submodule.module _, _, inferInstance, inferInstance, _, _,
     g, hQ, Submodule.injective_subtype _, m, Submodule.range_subtype _⟩
   obtain ⟨α', β', hα', hβ', hα'β'⟩ := qM π hi hp hex
   let y : ker (π.comp (LinearMap.fst k F0 G) - p.comp (LinearMap.snd k F0 G)) ≃ₗ[k] ker
     (p.comp (LinearMap.fst k G F0) - π.comp (LinearMap.snd k G F0)) :=
    { toFun := fun z ↦ ⟨z.1.swap, mem_ker.mpr (sub_eq_zero.mpr
       (sub_eq_zero.mp (mem_ker.mp z.2)).symm)⟩
      invFun := fun z ↦ ⟨z.1.swap, mem_ker.mpr (sub_eq_zero.mpr
       (sub_eq_zero.mp (mem_ker.mp z.2)).symm)⟩
      left_inv := fun _ ↦ sex rfl, right_inv := fun _ ↦ sex rfl
      map_add' := fun _ _ ↦ sex rfl, map_smul' := fun _ _ ↦ sex rfl }
   obtain ⟨j, t, H', ιJ', n, f, hιJ', s, w⟩ := qaf hα' hβ' hα'β' hF0
   have o : HFL k (d + 1) (ker (p.comp (LinearMap.fst k G F0) - π.comp (LinearMap.snd k G F0)))
     := by
    rcases e with ⟨A1, gA1, mA1, A0, gA0, mA0, u, v, hu, hv, hui, hvs, huv⟩
    let _ := gA1; let _ := mA1; let _ := gA0; let _ := mA0
    exact ⟨A1, gA1, mA1, A0, gA0, mA0, u, y.toLinearMap.comp v, hu, hv, hui, y.surjective.comp
     hvs, by rw [huv]; ext x; simp⟩
   exact ⟨_, inferInstance, inferInstance, H', inferInstance, inferInstance, ιJ', n, qC
    (Submodule.injective_subtype _) t (Submodule.range_subtype _) j o, f, hιJ', s, w⟩

private lemma qaY (k : Type u) [CRg k] : FFD k ↔ ∀ (M : Type u) [ACG M] [Module k M], ¬
   HasFlatDimOne k M := by
 constructor
 · intro h M _ _ ⟨hnf, h1⟩
   exact hnf (h M ⟨1, h1⟩)
 · intro h M _ _ ⟨d, hd⟩
   induction d generalizing M with
   | zero => exact hd
   | succ d ih =>
     rcases hd with ⟨F1, hF1a, hF1m, F0, hF0a, hF0m, ι, π, hF1, hF0, hι, hπ, hex⟩
     have hF₁_flat : Flat k F1 := @ih F1 hF1a hF1m hF1; by_contra hnf
     exact h M ⟨hnf, F1, hF1a, hF1m, F0, hF0a, hF0m, ι, π, hF₁_flat, hF0, hι, hπ, hex⟩

private lemma qV (k : Type u) [CRg k] : FFD k ↔ ∀ (F1 : Type u) [ACG F1] [Module k F1]
    (F0 : Type u) [ACG F0] [Module k F0]
    (ι : F1 →ₗ[k] F0),
    Flat k F1 → Flat k F0 → Injective ι → Flat k (F0 ⧸ range ι) := by
 rw [qaY]; constructor
 · intro h F1 _ _ F0 _ _ ι hF1 hF0 hι
   by_contra hnf
   exact h (F0 ⧸ range ι)
    ⟨hnf, F1, inferInstance, inferInstance, F0, inferInstance, inferInstance, ι, mkQ (range ι),
     hF1, hF0, hι,
     mkS _, (Submodule.ker_mkQ _).symm⟩
 · intro h M _ _ ⟨hnf, F1, hF1a, hF1m, F0, hF0a, hF0m, ι, π, hF1, hF0, hι, hπ, hex⟩
   let _ := hF1a; let _ := hF1m; let _ := hF0a; let _ := hF0m
   have _ : Flat k (F0 ⧸ range ι) := h F1 F0 ι hF1 hF0 hι
   let e : (F0 ⧸ range ι) ≃ₗ[k] M := (Submodule.quotEquivOfEq _ _ hex).trans
    (LinearMap.quotKerEquivOfSurjective π hπ)
   exact hnf (Flat.of_linearEquiv e.symm)

private lemma qat {k : Type u} [CRg k] {d : ℕ}
  {M N : Type u} [ACG M] [Module k M] [ACG N] [Module k N]
  (e : M ≃ₗ[k] N) (hM : HFL k d M) : HFL k d N := by
 cases d with
 | zero =>
   have _ : Flat k M := hM; exact Flat.of_linearEquiv e.symm
 | succ d =>
   rcases hM with ⟨F1, a1, m1, F0, a0, m0, ι, π, hF1, hF0, hι, hπ, hex⟩
   refine ⟨F1, a1, m1, F0, a0, m0, ι, e.toLinearMap.comp π, hF1, hF0, hι, e.surjective.comp hπ,
    ?_⟩
   rw [hex]; ext x; simp

private lemma qc7 {k : Type u} [CRg k] (E : ℤ → Type u) [∀ n, ACG (E n)] [∀ n, Module k (E n)]
  (d : ∀ n m : ℤ, E n →ₗ[k] E m)
  (z4 : ∀ n m p : ℤ, (d m p).comp (d n m) = 0)
  (v : ∀ n : ℤ, Flat k (E n))
  (N1 N2 : ℕ)
  (g : ∀ n : ℤ, n < -(N1 : ℤ) → Ssg (E n))
  (z1 : ∀ n : ℤ, (N2 : ℤ) < n → Ssg (E n))
  (w : ∀ n : ℤ, n ≠ 0 → range (d (n - 1) n) = ker (d n (n + 1))) :
  HFL k N1 (ker (d 0 1) ⧸ range (codRestrict (ker (d 0 1)) (d (-1) 0) (fun x ↦ mem_ker.mpr
    (cga (fun f ↦ f x) (z4 (-1) 0 1))))) := by
 have o : ∀ n : ℤ, 0 ≤ n → (n ≤ (N2 : ℤ)) → Flat k (ker (d n (n + 1))) := by
  intro n hn0 hnN; obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (N2 : ℤ) - (m : ℤ) := ⟨(N2 - n).toNat, by omega⟩
  induction m generalizing n with
  | zero =>
    subst hm; have z0 : Ssg (E ((N2 : ℤ) - (0 : ℤ) + 1)) := z1 _ (by omega)
    have z5 : ker (d ((N2 : ℤ) - (0 : ℤ)) ((N2 : ℤ) - (0 : ℤ) + 1)) = ⊤ := by
     ext x; simp only [mem_ker, mem_top, iff_true]; exact @elim _ z0 _ _
    have _ := v ((N2 : ℤ) - (0 : ℤ))
    exact Flat.of_linearEquiv ((LinearEquiv.ofEq _ _ z5).trans Submodule.topEquiv)
  | succ m ih =>
    have j : Flat k (ker (d (n + 1) (n + 1 + 1))) := ih (n + 1)
     (by omega) (by omega) (by push_cast at hm; omega)
    have a : n + 1 ≠ 0 := by omega
    have s : range (d n (n + 1)) = ker (d (n + 1) (n + 1 + 1)) := by
     have h0 := w (n + 1) a; rwa [add_sub_cancel_right] at h0
    let p : E n →ₗ[k] ker (d (n + 1) (n + 1 + 1)) := codRestrict _ (d n (n + 1))
      (fun x ↦ mem_ker.mpr (cga (fun f ↦ f x) (z4 n (n + 1) (n + 1 + 1))))
    have hp : Surjective p := fun ⟨y, hy⟩ ↦ by
     have z3 : y ∈ range (d n (n + 1)) := s.symm ▸ hy; obtain ⟨x, rfl⟩ := z3; exact ⟨x, rfl⟩
    exact qad (K := ker (d n (n + 1))) (G1 := E n) (i := (ker (d n (n + 1))).subtype) (p := p)
     (ker (d n (n + 1))).injective_subtype hp
     (by ext x; simp [p]) (v n) j
 have t : Flat k (ker (d 0 1)) := o 0 le_rfl (Nat.cast_nonneg N2)
 have l : ∀ (m : ℕ) (n : ℤ), m + 1 < N1 → n = -(N1 : ℤ) + (m : ℤ) + 1 → HFL k m
   (ker (d n (n + 1))) := by
  intro m
  induction m with
  | zero =>
    intro n hm hn; have z0 : Ssg (E ((n - 1) - 1)) := g _ (by omega)
    have c : Injective (d (n - 1) n) := by
     have hkn : range (d (n - 1 - 1) (n - 1)) = ker (d (n - 1) n) := by
      have h0 := w (n - 1) (by omega); rwa [sub_add_cancel] at h0
     rw [← ker_eq_bot, ← hkn, eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [@elim _ z0 x 0, map_zero]
     exact szm _
    have s : range (d (n - 1) n) = ker (d n (n + 1)) := w n (by omega)
    let e : E (n - 1) ≃ₗ[k] ker (d n (n + 1)) :=
     (LinearEquiv.ofInjective (d (n - 1) n) c).trans (LinearEquiv.ofEq _ _ s)
    have _ := v (n - 1); exact Flat.of_linearEquiv e.symm
  | succ m ih =>
    intro n hm hn
    have b : HFL k m (ker (d (n - 1) n)) := by
     have h0 := ih (n - 1) (by omega) (by push_cast at hn; omega)
     have z2 : ∀ q : ℤ, q = n → HFL k m (ker (d (n - 1) q)) → HFL k m (ker (d (n - 1) n)) :=
       by rintro _ rfl h; exact h
     exact z2 (n - 1 + 1) (sub_add_cancel n 1) h0
    have s : range (d (n - 1) n) = ker (d n (n + 1)) := w n (by omega)
    let p : E (n - 1) →ₗ[k] ker (d n (n + 1)) := codRestrict _ (d (n - 1) n)
     (fun x ↦ s ▸ mRS _ x)
    have hp : Surjective p := fun ⟨y, hy⟩ ↦ by
     have z3 : y ∈ range (d (n - 1) n) := s.symm ▸ hy; obtain ⟨x, rfl⟩ := z3; exact ⟨x, rfl⟩
    exact ⟨ker (d (n - 1) n), inferInstance, inferInstance, E (n - 1), inferInstance,
     inferInstance, (ker (d (n - 1) n)).subtype, p,
     b, v (n - 1), (ker (d (n - 1) n)).injective_subtype, hp,
     by ext x; simp [p]⟩
 let z : E (-1) →ₗ[k] ker (d 0 1) := codRestrict (ker (d 0 1)) (d (-1) 0)
  (fun x ↦ mem_ker.mpr (cga (fun f ↦ f x) (z4 (-1) 0 1)))
 cases N1 with
 | zero =>
   have z0 : Ssg (E (-1)) := g (-1) (by omega)
   have z7 : range z = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨x, rfl⟩; rw [elim x 0, map_zero]; exact szm _
   let e : (ker (d 0 1) ⧸ range z) ≃ₗ[k] ker (d 0 1) := (Submodule.quotEquivOfEq _ _ z7).trans
    (Submodule.quotEquivOfEqBot _ rfl)
   have _ := t; exact Flat.of_linearEquiv e
 | succ m =>
   let B0 := range z
   have hB0 : HFL k m B0 := by
    cases m with
    | zero =>
      have z0 : Ssg (E (-1 - 1)) := g _ (by omega)
      have c : Injective z := by
       rw [← ker_eq_bot, eq_bot_iff]; intro x hx
       have z8 : x ∈ ker (d (-1) (-1 + 1)) := by
        have h0 : d (-1) 0 x = 0 := cga Subtype.val hx; simpa using h0
       rw [← w (-1) (by omega)] at z8; obtain ⟨y, rfl⟩ := z8; rw [@elim _ z0 y 0, map_zero]
       exact szm _
      have _ := v (-1); exact Flat.of_linearEquiv (LinearEquiv.ofInjective z c).symm
    | succ r =>
      have z6 : HFL k r (ker (d (-1) 0)) := by
       have h0 := l r (-1) (by omega) (by push_cast; omega)
       have heq : ∀ q : ℤ, q = 0 → HFL k r (ker (d (-1) q)) → HFL k r (ker (d (-1) 0)) :=
         by rintro _ rfl h; exact h
       exact heq (-1 + 1) (neg_add_cancel 1) h0
      let p : E (-1) →ₗ[k] B0 := LinearMap.rangeRestrict z
      exact ⟨ker (d (-1) 0), inferInstance, inferInstance, E (-1), inferInstance,
       inferInstance, (ker (d (-1) 0)).subtype, p,
       z6, v (-1), (ker (d (-1) 0)).injective_subtype,
       LinearMap.surjective_rangeRestrict _, by ext x; simp [p, z]⟩
   refine ⟨B0, inferInstance, inferInstance, ker (d 0 1), inferInstance, inferInstance,
    B0.subtype, mkQ B0, hB0, t, B0.injective_subtype,
    mkS B0, ?_⟩
   rw [Submodule.range_subtype, Submodule.ker_mkQ]

private lemma qbs {A : Type u} [Ring A] (S : ShortComplex (MCat A)) : S.Exact ↔ ∀ x : S.X₂, S.g x =
  0 → ∃ y : S.X₁, S.f y = x := by
 exact S.moduleCat_exact_iff

private lemma qv {A : Type u} [Ring A] {K L : CCpx A} (f : K ⟶ L) : QuasiIso f ↔
   (∀ n (y : L.X n), L.d n (n + 1) y = 0 → ∃ (x : K.X n) (b : L.X (n - 1)), K.d n (n + 1) x = 0
    ∧ f.f n x + L.d (n - 1) n b = y) ∧
   (∀ n (x : K.X n), K.d n (n + 1) x = 0 → (∃ b, L.d (n - 1) n b = f.f n x) → ∃ a, K.d (n - 1) n
    a = x) := by
 suffices hd : ∀ n, QuasiIsoAt f n ↔ (∀ y : L.X n, L.d n (n + 1) y = 0 → ∃ x b, K.d n (n + 1) x =
    0 ∧ f.f n x + L.d (n - 1) n b = y) ∧
   (∀ x : K.X n, K.d n (n + 1) x = 0 → (∃ b, L.d (n - 1) n b = f.f n x) → ∃ a, K.d (n - 1) n a =
    x) by simp_rw [quasiIso_iff, hd, forall_and]
 intro n; rw [quasiIsoAt_iff' f (n - 1) n (n + 1) (by simp) (by simp), ShortComplex.quasiIso_iff]
 let SK := K.sc' (n - 1) n (n + 1); let SL := L.sc' (n - 1) n (n + 1)
 let φ := (shortComplexFunctor' (MCat A) (.up ℤ) (n - 1) n (n + 1)).map f
 let πK := SK.moduleCatLeftHomologyData.π; let πL := SL.moduleCatLeftHomologyData.π
 let ψ := SK.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φ ≫ SL.moduleCatHomologyIso.hom
 have hi : IsIso (ShortComplex.homologyMap φ) ↔ IsIso ψ := ⟨fun _ ↦ inferInstance, fun _ ↦ by
   rw [(by simp [ψ] : ShortComplex.homologyMap φ = SK.moduleCatHomologyIso.hom ≫ ψ ≫
            SL.moduleCatHomologyIso.inv)]; infer_instance⟩
 rw [hi, cii]
 have t : ∀ (x : K.X n), K.d n (n + 1) x = 0 → f.f n x ∈ ker (L.d n (n + 1)).hom :=
  fun x hx ↦ (cga (fun g : K.X n ⟶ L.X (n + 1) ↦ g x) (f.comm n (n + 1))).trans (by
   change f.f (n + 1) (K.d n (n + 1) x) = 0; rw [hx, map_zero])
 have hψ : ∀ x (hx : x ∈ ker (K.d n (n + 1)).hom), ψ (πK ⟨x, hx⟩) = πL ⟨f.f n x, t x hx⟩ :=
  fun x hx ↦ by
   have hc : πK ≫ ψ = SK.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫
     SL.moduleCatCyclesIso.hom ≫ πL := by
    dsimp only [ψ, πK, πL]; rw [← assoc, ← SK.moduleCatCyclesIso_inv_π, assoc,
     ShortComplex.homologyπ_naturality_assoc, SL.π_moduleCatCyclesIso_hom]
   refine (cga (· ⟨x, hx⟩) hc).trans (cga πL (sex ?_))
   change ((SK.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φ ≫ SL.moduleCatCyclesIso.hom ≫
    SL.moduleCatLeftHomologyData.i) ⟨x, hx⟩) = f.f n x
   rw [ShortComplex.moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i, ← assoc,
    ShortComplex.moduleCatCyclesIso_inv_iCycles]; rfl
 have s : ∀ z, πK z = 0 ↔ ∃ a, K.d (n - 1) n a = z.1 := fun _ ↦ (mk_eq_zero _).trans
  ⟨fun ⟨a, h⟩ ↦ ⟨a, cga Subtype.val h⟩, fun ⟨a, h⟩ ↦ ⟨a, sex h⟩⟩
 have w : ∀ z, πL z = 0 ↔ ∃ b, L.d (n - 1) n b = z.1 := fun _ ↦ (mk_eq_zero _).trans
  ⟨fun ⟨b, h⟩ ↦ ⟨b, cga Subtype.val h⟩, fun ⟨b, h⟩ ↦ ⟨b, sex h⟩⟩
 refine ⟨fun ⟨hI, hS⟩ ↦ ⟨fun y hy ↦ ?_, fun x hx h ↦ (s ⟨x, hx⟩).mp
   (hI ((hψ x hx).trans (((w _).mpr h).trans (map_zero ψ.hom).symm)))⟩,
  fun ⟨hS, hI⟩ ↦ ⟨(injective_iff_map_eq_zero _).mpr fun u hu ↦ ?_, fun v ↦ ?_⟩⟩
 · obtain ⟨u, hu⟩ := hS (πL ⟨y, hy⟩); obtain ⟨⟨x, hx⟩, rfl⟩ := mkS _ u
   obtain ⟨b, hb⟩ := (w (⟨y, hy⟩ - ⟨f.f n x, t x hx⟩)).mp
    ((map_sub πL.hom _ _).trans (sub_eq_zero.mpr ((hψ x hx).symm.trans hu).symm))
   exact ⟨x, b, hx, by have e : L.d (n - 1) n b = y - f.f n x := hb; rw [e, add_sub_cancel]⟩
 · obtain ⟨⟨x, hx⟩, rfl⟩ := mkS _ u
   exact (s _).mpr (hI x hx ((w _).mp ((hψ x hx).symm.trans hu)))
 · obtain ⟨⟨y, hy⟩, rfl⟩ := mkS _ v; obtain ⟨x, b, hx, r⟩ := hS y hy
   have _ := t x hx
   exact ⟨πK ⟨x, hx⟩, (hψ x hx).trans <| sub_eq_zero.mp <| (map_sub πL.hom _ _).symm.trans <|
    (w _).mpr ⟨-b, by
      let y0 : L.X n := y; have e : f.f n x + L.d (n - 1) n b = y0 := r
      change L.d (n - 1) n (-b) = f.f n x - y0; rw [map_neg, ← e]; abel⟩⟩

private lemma qg {A : Type u} [Ring A] (K : CCpx A) (n : ℤ) : IsZero (K.homology n) ↔ ∀ x : K.X n,
   K.d n (n + 1) x = 0 → ∃ a : K.X (n - 1), K.d (n - 1) n a = x := by
 rw [← K.exactAt_iff_isZero_homology, K.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp), qbs]
 rfl

private def qs {A : Type u} [Ring A] {ι : Type u} [DqE ι]
  {M : ι → Type u} [∀ i, ACG (M i)] [∀ i, Module A (M i)]
  {N : Type u} [ACG N] [Module A N]
  (f : ∀ i, M i →ₗ[A] N) : (Π₀ i, M i) →ₗ[A] N where
 toFun := DFinsupp.liftAddHom (fun i ↦ (f i).toAddMonoidHom)
 map_add' := map_add _
 map_smul' r x := by
  refine @dId ι M _ _ (fun z ↦ DFinsupp.liftAddHom (fun i ↦ (f i).toAddMonoidHom) (r • z) =
    r • DFinsupp.liftAddHom (fun i ↦ (f i).toAddMonoidHom) z) x ?_ (fun i m y _ _ hy ↦ ?_)
  · rw [smul_zero, map_zero, smul_zero]
  · rw [smul_add, map_add, map_add, smul_add, hy, ← single_smul,
    DFinsupp.liftAddHom_apply_single, DFinsupp.liftAddHom_apply_single]
    exact cga (· + r • DFinsupp.liftAddHom (fun j ↦ (f j).toAddMonoidHom) y) ((f i).map_smul r m)

private lemma qx {A : Type u} [Ring A] {ι : Type u} [DqE ι]
  {M : ι → Type u} [∀ i, ACG (M i)] [∀ i, Module A (M i)]
  {N : Type u} [ACG N] [Module A N]
  (f : ∀ i, M i →ₗ[A] N) (i : ι) (x : M i) :
  qs f (DFinsupp.single i x) = f i x :=
 DFinsupp.liftAddHom_apply_single (fun j ↦ (f j).toAddMonoidHom) i x

private noncomputable def q9 {A : Type u} [Ring A] {ι : Type u} (K : ι → CCpx A) : CCpx A where
 X n := of A (Π₀ i : ι, (K i).X n)
 d n m := ofHom (DFinsupp.mapRange.linearMap (fun i ↦ ((K i).d n m).hom))
 shape n m h := by
  apply mhx; ext x j; simp [(K j).shape n m h]
 d_comp_d' n m p _ _ := by
  apply mhx
  refine lme (fun x ↦ dfe (fun j ↦ ?_))
  exact cga (fun g : (K j).X n ⟶ (K j).X p ↦ g (x j)) ((K j).d_comp_d n m p)

private noncomputable def q0 {A : Type u} [Ring A] {ι : Type u} [DqE ι] (K : ι → CCpx A) (i : ι) :
  K i ⟶ q9 K where
 f n := ofHom (DFinsupp.lsingle (R := A) (M := fun j ↦ (K j).X n) i)
 comm' n m _ := by
  apply mhx
  refine lme (fun x ↦ dfe (fun j ↦ ?_))
  exact cga (fun v : Π₀ r, (K r).X m ↦ v j)
   (DFinsupp.mapRange_single (f := fun r ↦ ((K r).d n m).hom)
    (hf := fun r ↦ ((K r).d n m).hom.map_zero))

private noncomputable def qe {A : Type u} [Ring A] {ι : Type u} (K : ι → CCpx A) (i : ι) : q9 K ⟶ K
  i where
 f n := ofHom (DFinsupp.lapply (R := A) (M := fun j ↦ (K j).X n) i)
 comm' _ _ _ := by
  apply mhx; exact lme (fun _ ↦ rfl)

private noncomputable def qo {A : Type u} [Ring A] {ι : Type u} [DqE ι] {K : ι → CCpx A}
  {Y : CCpx A} (f : ∀ i, K i ⟶ Y) :
  q9 K ⟶ Y where
 f n := ofHom (qs (fun i ↦ ((f i).f n).hom))
 comm' n m _ := by
  apply mhx
  refine dLH (fun i ↦ lme (fun x ↦ ?_))
  have h1 : (DFinsupp.mapRange.linearMap (fun r ↦ ((K r).d n m).hom))
    (DFinsupp.single (β := fun r ↦ (K r).X n) i x) =
    DFinsupp.single (β := fun r ↦ (K r).X m) i ((K i).d n m x) :=
   DFinsupp.mapRange_single (hf := fun r ↦ ((K r).d n m).hom.map_zero)
  have y : ((q9 K).d n m ≫ ofHom (qs (fun j ↦ ((f j).f m).hom)))
    (DFinsupp.single (β := fun r ↦ (K r).X n) i x) =
    (f i).f m ((K i).d n m x) := by
   change qs (fun j ↦ ((f j).f m).hom)
    ((DFinsupp.mapRange.linearMap (fun r ↦ ((K r).d n m).hom))
     (DFinsupp.single (β := fun r ↦ (K r).X n) i x)) = _
   rw [h1, qx]
  have z : (ofHom (qs (fun j ↦ ((f j).f n).hom)) ≫ Y.d n m)
    (DFinsupp.single (β := fun r ↦ (K r).X n) i x) =
    Y.d n m ((f i).f n x) := by
   change Y.d n m (qs (fun j ↦ ((f j).f n).hom)
    (DFinsupp.single (β := fun r ↦ (K r).X n) i x)) = _
   rw [qx]
  exact z.trans ((cga (fun g : (K i).X n ⟶ Y.X m ↦ g x) ((f i).comm n m)).trans y.symm)

private noncomputable def qN {A : Type u} [Ring A] {ι : Type u} [DqE ι] {K L : ι → CCpx A}
  (s : ∀ i, K i ⟶ L i) :
  q9 K ⟶ q9 L :=
 qo (fun i ↦ s i ≫ q0 L i)

private lemma qb {A : Type u} [Ring A] {ι : Type u} [DqE ι]
  {K : ι → CCpx A} {Y : CCpx A}
  (f : ∀ i, K i ⟶ Y) (i : ι) :
  q0 K i ≫ qo f = f i := by
 ext n x; exact qx (fun j ↦ ((f j).f n).hom) i x

private lemma qa3 {A : Type u} [Ring A] {ι : Type u} [DqE ι] (K : ι → CCpx A) (i j : ι) :
  q0 K i ≫ qe K j = if h : i = j then eqToHom (h ▸ rfl) else 0 := by
 split_ifs with h
 · subst h
   ext n x; exact single_eq_same
 · ext n x
   exact single_eq_of_ne (Ne.symm h)

private lemma qab {A : Type u} [Ring A] {ι : Type u} [DqE ι]
  {K L : ι → CCpx A} (s : ∀ i, K i ⟶ L i)
  (n : ℤ) (x : Π₀ j : ι, (K j).X n) (i : ι) :
  ((qe L i).f n ((qN s).f n x)) = (s i).f n (x i) := by
 let y : (Π₀ j, (K j).X n) →ₗ[A] (L i).X n := ((qN s ≫ qe L i).f n).hom
 change y x = ((s i).f n).hom (x i)
 refine @dId ι (fun j ↦ (K j).X n) _ _ (fun z ↦ y z = ((s i).f n).hom (z i)) x
  (by rw [map_zero, DFinsupp.zero_apply, map_zero]) (fun j z u _ _ hu ↦ ?_)
 rw [map_add, hu, DFinsupp.add_apply, map_add]; congr 1
 change ((q0 K j ≫ qN s ≫ qe L i).f n) z = _; rw [qN, ← assoc, qb, assoc, qa3]
 by_cases h : j = i
 · subst h; simp
 · simp [h, single_eq_of_ne (Ne.symm h)]

private lemma qbi {A : Type u} [Ring A] {ι : Type u} [DqE ι]
  {K L : ι → CCpx A} (s : ∀ i, K i ⟶ L i)
  (hs : ∀ i, QuasiIso (s i)) :
  QuasiIso (qN s) := by
 open scoped Classical in
 have w := fun i ↦ (qv (s i)).mp (hs i)
 rw [qv]
 refine ⟨fun n y hy ↦ ?_, fun n x hx ⟨b, hb⟩ ↦ ?_⟩
 · let y' : Π₀ i : ι, (L i).X n := y
   have v : ∀ i, (L i).d n (n + 1) (y' i) = 0 := fun i ↦ cga
    (fun z : Π₀ j : ι, (L j).X (n + 1) ↦ z i) hy
   choose xf bf hxf hbf using fun i ↦ (w i).1 n (y' i) (v i)
   let x : Π₀ i : ι, (K i).X n := ∑ i ∈ y'.support, DFinsupp.single i (xf i)
   let b : Π₀ i : ι, (L i).X (n - 1) := ∑ i ∈ y'.support, DFinsupp.single i (bf i)
   refine ⟨x, b, dfe (fun i ↦ ?_), dfe (fun i ↦ ?_)⟩
   · change (K i).d n (n + 1) (x i) = 0
     by_cases hi : i ∈ y'.support
     · simp [x, finsetSum_apply, hi, hxf i]
     · simp [x, finsetSum_apply, hi]
   · have o := qab s n x i
     change (qe L i).f n ((qN s).f n x) + (L i).d (n - 1) n (b i) = y' i; rw [o]
     by_cases hi : i ∈ y'.support
     · simp [x, b, finsetSum_apply, hi, hbf i]
     · have t : y' i = 0 := DFinsupp.notMem_support_iff.mp hi
       simp [x, b, finsetSum_apply, hi, t]
 · let x' : Π₀ i : ι, (K i).X n := x
   let b' : Π₀ i : ι, (L i).X (n - 1) := b
   have r : ∀ i, (K i).d n (n + 1) (x' i) = 0 := fun i ↦ cga
    (fun z : Π₀ j : ι, (K j).X (n + 1) ↦ z i) hx
   have m : ∀ i, (L i).d (n - 1) n (b' i) = (s i).f n (x' i) := fun i ↦ by
    exact (cga ((qe L i).f n) hb).trans (qab s n x' i)
   choose af haf using fun i ↦ (w i).2 n (x' i) (r i) ⟨b' i, m i⟩
   let a : Π₀ i : ι, (K i).X (n - 1) := ∑ i ∈ x'.support, DFinsupp.single i (af i)
   refine ⟨a, dfe (fun i ↦ ?_)⟩
   change (K i).d (n - 1) n (a i) = x' i
   by_cases hi : i ∈ x'.support
   · simp [a, finsetSum_apply, hi, haf i]
   · have p : x' i = 0 := DFinsupp.notMem_support_iff.mp hi
     simp [a, finsetSum_apply, hi, p]

private noncomputable def qag {A : Type u} [Ring A] {ι : Type u} [DqE ι] {K : ι → CCpx A}
  {Y : CCpx A} {f g : q9 K ⟶ Y}
  (H : ∀ i, Homotopy (q0 K i ≫ f) (q0 K i ≫ g)) :
  Homotopy f g where
 hom p q := ofHom (qs (fun i ↦ ((H i).hom p q).hom))
 zero p q hpq := by
  apply mhx
  refine dLH (fun i ↦ lme (fun x ↦ ?_))
  change qs (fun j ↦ ((H j).hom p q).hom) (DFinsupp.single i x) = 0
  rw [qx, (H i).zero p q hpq]; rfl
 comm p := by
  apply mhx
  refine dLH (fun i ↦ lme (fun x ↦ ?_))
  have v := (H i).comm p
  rw [dNext_eq (H i).hom (show (up ℤ).Rel p (p + 1) from rfl), prevD_eq (H i).hom
   (show (up ℤ).Rel (p - 1) p from sub_add_cancel p 1)] at v
  have hi := cga (fun m : (K i).X p ⟶ Y.X p ↦ m x) v
  let z : ∀ a b : ℤ, (q9 K).X a ⟶ Y.X b :=
   fun a b ↦ ofHom (qs (fun j ↦ ((H j).hom a b).hom))
  have n := dNext_eq z (show (up ℤ).Rel p (p + 1) from rfl)
  have o := prevD_eq z (show (up ℤ).Rel (p - 1) p from sub_add_cancel p 1); rw [n, o]
  have h1 : (DFinsupp.mapRange.linearMap (fun r ↦ ((K r).d p (p + 1)).hom))
    (DFinsupp.single (β := fun r ↦ (K r).X p) i x) =
    DFinsupp.single (β := fun r ↦ (K r).X (p + 1)) i ((K i).d p (p + 1) x) :=
   DFinsupp.mapRange_single (hf := fun r ↦ ((K r).d p (p + 1)).hom.map_zero)
  have s : ((q9 K).d p (p + 1) ≫ z (p + 1) p) (DFinsupp.single (β := fun r ↦ (K r).X p) i x) =
    (H i).hom (p + 1) p ((K i).d p (p + 1) x) := by
   change qs (fun j ↦ ((H j).hom (p + 1) p).hom)
    ((DFinsupp.mapRange.linearMap (fun r ↦ ((K r).d p (p + 1)).hom))
     (DFinsupp.single (β := fun r ↦ (K r).X p) i x)) = _
   rw [h1, qx]
  have t : (z p (p - 1) ≫ Y.d (p - 1) p) (DFinsupp.single (β := fun r ↦ (K r).X p) i x) =
    Y.d (p - 1) p ((H i).hom p (p - 1) x) := by
   change Y.d (p - 1) p (qs (fun j ↦ ((H j).hom p (p - 1)).hom)
    (DFinsupp.single (β := fun r ↦ (K r).X p) i x)) = _
   rw [qx]
  have w : f.f p (DFinsupp.single (β := fun r ↦ (K r).X p) i x) = (q0 K i ≫ f).f p x := rfl
  have y : g.f p (DFinsupp.single (β := fun r ↦ (K r).X p) i x) = (q0 K i ≫ g).f p x := rfl
  change f.f p (DFinsupp.single (β := fun r ↦ (K r).X p) i x) =
   ((q9 K).d p (p + 1) ≫ z (p + 1) p) (DFinsupp.single (β := fun r ↦ (K r).X p) i x) +
   (z p (p - 1) ≫ Y.d (p - 1) p) (DFinsupp.single (β := fun r ↦ (K r).X p) i x) +
   g.f p (DFinsupp.single (β := fun r ↦ (K r).X p) i x)
  rw [w, y, s, t]; exact hi

private lemma qb9 {A : Type u} [Ring A] [HDC A]
  {X Y : CCpx A} (f₁ f₂ : X ⟶ Y)
  (h : Q.map f₁ = Q.map f₂) :
  ∃ (X' : CCpx A) (s : X' ⟶ X), QuasiIso s ∧ NEm (Homotopy (s ≫ f₁) (s ≫ f₂)) := by
 let quot := HomotopyCategory.quotient (MCat A) (up ℤ)
 have r : Qh.map (quot.map f₁) = Qh.map (quot.map f₂) := by
  have v := quotientCompQhIso_hom_naturality f₁; have w := quotientCompQhIso_hom_naturality f₂
  dsimp at v w; rw [← cMn ((quotientCompQhIso (MCat A)).hom.app Y), v, w, h]
 obtain ⟨X'h, sh, y, z⟩ := (MorphismProperty.map_eq_iff_precomp Qh
  (HomotopyCategory.quasiIso (MCat A) (up ℤ))
  (quot.map f₁) (quot.map f₂)).mp r
 obtain ⟨X', rfl⟩ := HomotopyCategory.quotient_obj_surjective X'h
 obtain ⟨s, rfl⟩ := quot.map_surjective sh
 have t : QuasiIso s := by
  rw [← isIso_Qh_map_iff] at y; have _ := y; have hn := quotientCompQhIso_hom_naturality s
  have _ : IsIso (Q.map s) := by
   have z : Q.map s = (quotientCompQhIso (MCat A)).inv.app _ ≫ Qh.map (quot.map s) ≫
      (quotientCompQhIso (MCat A)).hom.app _ := by
    exact (Iso.eq_inv_comp _).mpr hn.symm
   rw [z]; exact inferInstance
  rwa [← isIso_Q_map_iff_quasiIso]
 rw [← quot.map_comp, ← quot.map_comp] at z
 exact ⟨X', s, t, ⟨HomotopyCategory.homotopyOfEq _ _ z⟩⟩

private noncomputable def qh {A : Type u} [Ring A] [HDC A] {ι : Type u} [DqE ι] (K : ι → CCpx A) :
  IsColimit (Cofan.mk (Q.obj (q9 K)) (fun i ↦ Q.map (q0 K i))) := by
 have z : ∀ (Z : DCat A) (g : ∀ i, Q.obj (K i) ⟶ Z), ∃ u : Q.obj (q9 K) ⟶ Z, ∀ i, Q.map (q0 K i) ≫
    u = g i := by
  intro Z g; let eZ : Q.obj (Q.objPreimage Z) ≅ Z := Q.objObjPreimageIso Z
  choose X' s hs f hf using fun i ↦ right_fac (g i ≫ eZ.inv)
  have n : ∀ i, QuasiIso (s i) := fun i ↦
   by have h0 := hs i; rwa [isIso_Q_map_iff_quasiIso] at h0
  have hqS : QuasiIso (qN s) := qbi s n; have _ : IsIso (Q.map (qN s)) := inferInstance
  refine ⟨inv (Q.map (qN s)) ≫ Q.map (qo f) ≫ eZ.hom, fun i ↦ ?_⟩
  have _ : IsIso (Q.map (s i)) := hs i; rw [← cEp (Q.map (s i))]
  have w : s i ≫ q0 K i = q0 X' i ≫ qN s := by
   rw [qN, qb]
  rw [← assoc, ← Functor.map_comp, w, Functor.map_comp, assoc, IsIso.hom_inv_id_assoc, ← assoc, ←
   Functor.map_comp, qb]
  have l := cga (fun m ↦ Q.map (s i) ≫ m ≫ eZ.hom) (hf i); simpa [assoc] using l.symm
 have y : ∀ (Z : DCat A) (u : Q.obj (q9 K) ⟶ Z), (∀ i, Q.map (q0 K i) ≫ u = 0) → u = 0 := by
  intro Z u hu; let eZ : Q.obj (Q.objPreimage Z) ≅ Z := Q.objObjPreimageIso Z
  obtain ⟨W, s, hs, f, hf⟩ := right_fac (u ≫ eZ.inv); have _ : IsIso (Q.map s) := hs
  choose P t ht a ha using fun i ↦ right_fac (Q.map (q0 K i) ≫ inv (Q.map s))
  have k : ∀ i, Q.map (a i ≫ f) = Q.map 0 := by
   intro i; have _ : IsIso (Q.map (t i)) := ht i
   have h1 : Q.map (a i) = Q.map (t i) ≫ Q.map (q0 K i) ≫ inv (Q.map s) := by
    rw [ha i, IsIso.hom_inv_id_assoc]
   rw [Functor.map_zero, Functor.map_comp, h1, assoc, assoc, ← hf, ← assoc (Q.map (q0 K i)), hu
    i,
    zero_comp, comp_zero]
  choose R r hqr hrf using fun i ↦ qb9 _ _ (k i)
  have p : ∀ i, Q.map (r i ≫ t i ≫ q0 K i) = Q.map (r i ≫ a i ≫ s) := by
   intro i; have _ : IsIso (Q.map (t i)) := ht i; simp only [Functor.map_comp]
   have h1 : Q.map (a i) ≫ Q.map s = Q.map (t i) ≫ Q.map (q0 K i) := by
    rw [← cEp (inv (Q.map (t i))), ← assoc, ← ha i, assoc, IsIso.inv_hom_id, comp_id,
     IsIso.inv_hom_id_assoc]
   rw [h1]
  choose V q hqq hqas using fun i ↦ qb9 _ _ (p i)
  let v : ∀ i, V i ⟶ K i := fun i ↦ q i ≫ r i ≫ t i
  let b : ∀ i, V i ⟶ W := fun i ↦ q i ≫ r i ≫ a i
  have o : ∀ i, QuasiIso (v i) := fun i ↦ by
   have _ : QuasiIso (q i) := hqq i; have _ : QuasiIso (r i) := hqr i
   have _ : QuasiIso (t i) := by have h0 := ht i; rwa [isIso_Q_map_iff_quasiIso] at h0
   exact inferInstance
  have hqV : QuasiIso (qN v) := qbi v o; have _ : IsIso (Q.map (qN v)) := inferInstance
  have d : NEm (Homotopy (qN v) (qo b ≫ s)) := by
   refine ⟨qag (fun i ↦ ?_)⟩
   rw [qN, qb, ← assoc, qb]; simpa [v, b, assoc] using Classical.choice (hqas i)
  have e : NEm (Homotopy (qo b ≫ f) 0) := by
   refine ⟨qag (fun i ↦ ?_)⟩
   rw [← assoc, qb, comp_zero]
   have h0 : Homotopy (r i ≫ a i ≫ f) 0 := by
    simpa using Classical.choice (hrf i)
   simpa [b, assoc] using h0.compLeft (q i)
  have h : Q.map (qN v) = Q.map (qo b) ≫ Q.map s := by
   rw [← Functor.map_comp]; exact Q_map_eq_of_homotopy (C := MCat A) d.some
  have j : Q.map (qo b) ≫ Q.map f = 0 := by
   rw [← Functor.map_comp, ← Q.map_zero]; exact Q_map_eq_of_homotopy (C := MCat A) e.some
  have hu0 : Q.map (qN v) ≫ u ≫ eZ.inv = 0 := by
   rw [hf, h, assoc, IsIso.hom_inv_id_assoc, j]
  have : u ≫ eZ.inv = 0 := by rwa [← cEp (Q.map (qN v)), comp_zero]
  rw [← cMn eZ.inv, this, zero_comp]
 exact Cofan.IsColimit.mk _ (fun c ↦ cCh (z c.pt c.inj)) (fun c i ↦ cSC (z c.pt c.inj) i)
  (fun c m hm ↦ sub_eq_zero.mp (y c.pt _ (fun i ↦ by
   rw [comp_sub, show Q.map (q0 K i) ≫ m = c.inj i from hm i, cSC (z c.pt c.inj) i, sub_self])))

private noncomputable def qaZ {A : Type u} [Ring A] {ι : Type u} (K : ι → CCpx A) : CCpx A where
 X n := of A (∀ i : ι, (K i).X n)
 d n m := ofHom (LinearMap.pi (fun i ↦ ((K i).d n m).hom.comp (LinearMap.proj i)))
 shape n m h := by
  apply mhx
  refine lme (fun x ↦ funext (fun i ↦ ?_))
  change (K i).d n m (x i) = 0; rw [(K i).shape n m h]; rfl
 d_comp_d' n m p _ _ := by
  apply mhx
  refine lme (fun x ↦ funext (fun i ↦ ?_))
  exact cga (fun g : (K i).X n ⟶ (K i).X p ↦ g (x i)) ((K i).d_comp_d n m p)

private noncomputable def qb0 {A : Type u} [Ring A] {ι : Type u} (K : ι → CCpx A) (i : ι) :
  qaZ K ⟶ K i where
 f _ := ofHom (LinearMap.proj i)
 comm' _ _ _ := rfl

private noncomputable def qbt {A : Type u} [Ring A] {ι : Type u}
  {X : CCpx A}
  {K : ι → CCpx A} (f : ∀ i, X ⟶ K i) :
  X ⟶ qaZ K where
 f n := ofHom (LinearMap.pi (fun i ↦ ((f i).f n).hom))
 comm' n m _ := by
  ext x; exact funext (fun i ↦ cga (fun g : X.X n ⟶ (K i).X m ↦ g x) ((f i).comm n m))

private noncomputable def qbu {A : Type u} [Ring A] {ι : Type u}
  {K L : ι → CCpx A} (s : ∀ i, K i ⟶ L i) :
  qaZ K ⟶ qaZ L :=
 qbt (fun i ↦ qb0 K i ≫ s i)

private lemma qbW {A : Type u} [Ring A] {ι : Type u}
  {K L : ι → CCpx A} (s : ∀ i, K i ⟶ L i)
  (hs : ∀ i, QuasiIso (s i)) :
  QuasiIso (qbu s) := by
 have z : ∀ i, _ := fun i ↦ (qv (s i)).mp (hs i)
 rw [qv]
 refine ⟨fun n y hy ↦ ?_, fun n x hx ⟨b, hb⟩ ↦ ?_⟩
 · have w : ∀ i, (L i).d n (n + 1) (y i) = 0 := fun i ↦ congr_fun hy i
   choose xf bf hxf hbf using fun i ↦ (z i).1 n (y i) (w i)
   exact ⟨xf, bf, funext hxf, funext hbf⟩
 · have v : ∀ i, (K i).d n (n + 1) (x i) = 0 := fun i ↦ congr_fun hx i
   have t : ∀ i, (L i).d (n - 1) n (b i) = (s i).f n (x i) := fun i ↦ congr_fun hb i
   choose af haf using fun i ↦ (z i).2 n (x i) (v i) ⟨b i, t i⟩
   exact ⟨af, funext haf⟩

private lemma qaK {A : Type u} [Ring A] [HDC A] {ι : Type u} (X : DCat A) (K : ι → CCpx A)
  (g : ∀ i, X ⟶ Q.obj (K i)) :
  ∃ u : X ⟶ Q.obj (qaZ K), ∀ i, u ≫ Q.map (qb0 K i) = g i := by
 let eX : Q.obj (Q.objPreimage X) ≅ X := Q.objObjPreimageIso X
 choose Y' f s hs hf using fun i ↦ left_fac (eX.hom ≫ g i)
 have y : ∀ i, QuasiIso (s i) := fun i ↦ by have h0 := hs i; rwa [isIso_Q_map_iff_quasiIso] at h0
 have _ : QuasiIso (qbu s) := qbW s y; have _ : IsIso (Q.map (qbu s)) := inferInstance
 refine ⟨eX.inv ≫ Q.map (qbt f) ≫ inv (Q.map (qbu s)), fun i ↦ ?_⟩
 have _ : IsIso (Q.map (s i)) := hs i
 rw [← cMn (Q.map (s i)), assoc, assoc, assoc, ← Functor.map_comp]
 have z : qb0 K i ≫ s i = qbu s ≫ qb0 Y' i := rfl
 rw [z, Functor.map_comp, IsIso.inv_hom_id_assoc, ← Functor.map_comp]
 have w : qbt f ≫ qb0 Y' i = f i := rfl; rw [w]
 have v := cga (fun m ↦ eX.inv ≫ m ≫ Q.map (s i)) (hf i); simpa [assoc] using v.symm

private noncomputable def qba {A : Type u} [Ring A] {ι : Type u} [DqE ι] (K : ι → CCpx A)
  (z : ∀ n : ℤ, ∃ S : Fst ι, ∀ i : ι, i ∉ S → Ssg ((K i).X n)) :
  q9 K ≅ qaZ K := by
 let l : q9 K ⟶ qaZ K := qbt (fun i ↦ qe K i)
 refine ⟨l, ?_, ?_, ?_⟩
 · refine
    { f := fun n ↦ ofHom
       { toFun := fun x ↦ ∑ i ∈ cCh (z n), DFinsupp.single i (x i)
         map_add' := fun x y ↦ by
          simp [single_add, Finset.sum_add_distrib]
         map_smul' := fun r x ↦ by
          simp [← single_smul, Finset.smul_sum] }
      comm' := fun n m _ ↦ ?_ }
   apply mhx
   refine lme (fun x ↦ dfe (fun i ↦ ?_))
   set Sn := cCh (z n); set Sm := cCh (z m); have t := cSC (z n); have o := cSC (z m)
   let x' : ∀ j : ι, (K j).X n := x
   have p : (∑ j ∈ Sm, DFinsupp.single (β := fun r ↦ (K r).X m) j ((K j).d n m (x' j))) i =
     if i ∈ Sm then (K i).d n m (x' i) else 0 := by simp [finsetSum_apply]
   have s : (K i).d n m ((∑ j ∈ Sn, DFinsupp.single (β := fun r ↦ (K r).X n) j (x' j)) i) =
     (K i).d n m (if i ∈ Sn then x' i else 0) := by simp [finsetSum_apply]
   exact (s.trans (by
    by_cases w : i ∈ Sn
    · by_cases v : i ∈ Sm
      · simp [w, v]
      · have _ := o i v
        simp [w, v, elim ((K i).d n m (x' i)) 0]
    · by_cases v : i ∈ Sm
      · have _ := t i w
        simp [w, v, elim (x' i) 0]
      · simp [w, v])).trans p.symm
 · ext n x
   refine dfe (fun i ↦ ?_)
   set Sn := cCh (z n); have t := cSC (z n); let x' : Π₀ j : ι, (K j).X n := x
   change (∑ j ∈ Sn, DFinsupp.single j (x' j)) i = x' i; rw [finsetSum_apply]
   by_cases w : i ∈ Sn
   · simp [w]
   · have _ := t i w
     simp [w, elim (x' i) 0]
 · ext n x
   refine funext (fun i ↦ ?_)
   set Sn := cCh (z n); have t := cSC (z n); let x' : ∀ j : ι, (K j).X n := x
   change (∑ j ∈ Sn, DFinsupp.single j (x' j)) i = x' i; rw [finsetSum_apply]
   by_cases w : i ∈ Sn
   · simp [w]
   · have _ := t i w
     simp [w, elim (x' i) 0]

private def qw {A : Type u} [Ring A] [HDC A] (X : DCat A) : Prop := ∀ {ι : Type u} [DqE ι]
 (Y : ι → DCat A) (c : Cofan Y), IsColimit c → ∀ f : X ⟶ c.pt, ∃ (S : Fst ι) (g : ∀ i, X ⟶ Y i), f
  = ∑ i ∈ S, g i ≫ c.inj i

private lemma qb1 {A : Type u} [Ring A] [HDC A]
  {X : DCat A} (hX : qw X)
  {ι : Type u} (K : ι → CCpx A)
  (f : X ⟶ Q.obj (q9 K)) :
  ∃ S : Fst ι, ∀ i : ι, i ∉ S → f ≫ Q.map (qe K i) = 0 := by
 open scoped Classical in
 obtain ⟨S, g, rfl⟩ := hX (fun j ↦ Q.obj (K j)) _ (qh K) f
 refine ⟨S, fun i hi ↦ ?_⟩
 rw [sum_comp]
 refine sum_eq_zero (fun j hj ↦ ?_)
 have y : j ≠ i := fun h ↦ hi (h ▸ hj)
 have z : (g j ≫ (Cofan.mk (Q.obj (q9 K)) (fun r ↦ Q.map (q0 K r))).inj j) ≫ Q.map (qe K i) =
   g j ≫ Q.map (q0 K j ≫ qe K i) := by
  simp [Cofan.inj]
 rw [z, qa3, dif_neg y, Functor.map_zero, comp_zero]

private lemma qaM {A B : Type u} [Ring A] [Ring B] [HDC A] [HDC B] (F : DCat B ⥤ DCat A)
  [F.IsEquivalence] [F.Additive]
  {Y : DCat B} (hY : qw Y) :
  qw (F.obj Y) := by
 intro ι _ Z c hc f; let G := F.inv; let z : G ⋙ F ≅ 𝟭 _ := F.asEquivalence.symm.unitIso.symm
 let y : F ⋙ G ≅ 𝟭 _ := F.asEquivalence.unitIso.symm
 let cG : Cofan (fun i ↦ G.obj (Z i)) := Cofan.mk (G.obj c.pt) (fun i ↦ G.map (c.inj i))
 have r : IsColimit cG := Cofan.IsColimit.mk _ (fun s ↦ (isColimitOfPreserves G hc).desc
    { pt := s.pt, ι := Discrete.natTrans (fun ⟨i⟩ ↦ s.inj i) })
   (fun s i ↦ (isColimitOfPreserves G hc).fac
    { pt := s.pt, ι := Discrete.natTrans (fun ⟨j⟩ ↦ s.inj j) } ⟨i⟩)
   (fun s m hm ↦ (isColimitOfPreserves G hc).hom_ext (fun ⟨i⟩ ↦ by
    have t : (G.mapCocone c).ι.app ⟨i⟩ ≫ (isColimitOfPreserves G hc).desc
       { pt := s.pt, ι := Discrete.natTrans (fun ⟨j⟩ ↦ s.inj j) } = s.inj i :=
     (isColimitOfPreserves G hc).fac
      { pt := s.pt, ι := Discrete.natTrans (fun ⟨j⟩ ↦ s.inj j) } ⟨i⟩
    exact (hm i).trans t.symm))
 obtain ⟨S, g, hg⟩ := hY _ cG r (y.inv.app Y ≫ G.map f)
 refine ⟨S, fun i ↦ F.map (g i) ≫ z.hom.app (Z i), ?_⟩
 have h1 := cga (fun m ↦ F.map m ≫ z.hom.app c.pt) hg; dsimp [cG] at h1
 have v : F.map (y.inv.app Y ≫ G.map f) ≫ z.hom.app c.pt = f := by
  rw [Functor.map_comp, assoc]
  have w : F.map (G.map f) ≫ z.hom.app c.pt = z.hom.app (F.obj Y) ≫ f := z.hom.naturality f
  rw [w, ← assoc, show F.map (y.inv.app Y) ≫ z.hom.app (F.obj Y) = 𝟙 _ from
   F.asEquivalence.functor_unitIso_comp Y, id_comp]
 rw [← v, h1, Functor.map_sum, sum_comp]
 refine sum_congr rfl (fun i _ ↦ ?_)
 rw [Functor.map_comp, assoc, assoc]; congr 1; exact z.hom.naturality (c.inj i)

private lemma qbg {A : Type u} [Ring A] [HDC A]
  {X Y : DCat A} (e : X ≅ Y) (hX : qw X) :
  qw Y := by
 intro ι _ Z c hc f; obtain ⟨S, g, hg⟩ := hX Z c hc (e.hom ≫ f)
 refine ⟨S, fun i ↦ e.inv ≫ g i, ?_⟩
 rw [← cEp e.hom, hg, comp_sum]
 refine sum_congr rfl (fun i _ ↦ ?_)
 simp [assoc]

private lemma qbv {A : Type u} [Ring A] [HDC A]
  {X : DCat A} (hX : qw X) (n : ℤ) :
  qw (X⟦n⟧) :=
 qaM (shiftFunctor _ n) hX

private lemma qch {A : Type u} [Ring A] [HDC A]
  {X Y : DCat A} (i : X ⟶ Y) (r : Y ⟶ X)
  (z : i ≫ r = 𝟙 X) (hY : qw Y) :
  qw X := by
 intro ι _ Z c hc f; obtain ⟨S, g, hg⟩ := hY Z c hc (r ≫ f)
 refine ⟨S, fun j ↦ i ≫ g j, ?_⟩
 calc f = i ≫ r ≫ f := by rw [← assoc, z, id_comp]
   _ = i ≫ ∑ j ∈ S, g j ≫ c.inj j := by rw [hg]
   _ = ∑ j ∈ S, (i ≫ g j) ≫ c.inj j := by simp [comp_sum, assoc]

private noncomputable abbrev q7 {A : Type u} [Ring A] (M : MCat A) (n : ℤ) : CCpx A :=
 (single (MCat A) (.up ℤ) n).obj M

private lemma qbG {A : Type u} [Ring A] (P : MCat A) [Projective P] (n : ℤ) :
  (q7 P n).IsKProjective := by
 have _ : (q7 P n).IsStrictlyLE n := by
  dsimp [q7]; exact inferInstance
 have _ : ∀ m : ℤ, Projective ((q7 P n).X m) := fun m ↦ by
  by_cases hm : m = n
  · subst hm
    exact Projective.of_iso (sObX m P).symm inferInstance
  · have hz : IsZero ((q7 P n).X m) := sZrX n P m hm
    exact Projective.of_iso hz.isoZero.symm inferInstance
 exact CochainComplex.isKProjective_of_projective (q7 P n) n

private lemma qce {A : Type u} [Ring A] (I : MCat A) [Injective I] (n : ℤ) : (q7 I n).IsKInjective
  := by
 have _ : (q7 I n).IsStrictlyGE n := by
  dsimp [q7]; exact inferInstance
 have _ : ∀ m : ℤ, Injective ((q7 I n).X m) := fun m ↦ by
  by_cases hm : m = n
  · subst hm
    exact Injective.of_iso (sObX m I).symm inferInstance
  · have hz : IsZero ((q7 I n).X m) := sZrX n I m hm
    exact Injective.of_iso hz.isoZero.symm inferInstance
 exact CochainComplex.isKInjective_of_injective (q7 I n) n

private lemma qt {A : Type u} [Ring A] [HDC A] (P L : CCpx A) [P.IsKProjective] : Surjective
  (Q.map : (P ⟶ L) → _) := by
 intro f; let e := quotientCompQhIso (MCat A)
 have z := CochainComplex.IsKProjective.Qh_map_bijective (C := MCat A) P
  ((HomotopyCategory.quotient _ _).obj L)
 obtain ⟨gh, y⟩ := z.2 (e.hom.app P ≫ f ≫ e.inv.app L)
 obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective gh
 refine ⟨g, ?_⟩
 have hn := quotientCompQhIso_hom_naturality g; dsimp at hn
 rw [← cMn (e.inv.app L), ← cEp (e.hom.app P), ← y]
 have h1 : (Qh.map ((HomotopyCategory.quotient _ _).map g) ≫ e.hom.app L) ≫ e.inv.app L =
   (e.hom.app P ≫ Q.map g) ≫ e.inv.app L :=
  cga (· ≫ e.inv.app L) hn
 have h2 : e.hom.app P ≫ Q.map g ≫ e.inv.app L = Qh.map ((HomotopyCategory.quotient _ _).map g) ≫
    (e.hom.app L ≫ e.inv.app L) := by simpa only [assoc] using h1.symm
 exact h2.trans ((cga _ (e.hom_inv_id_app L)).trans (comp_id _))

private lemma qaj {A : Type u} [Ring A] [HDC A]
  {P L : CCpx A} [P.IsKProjective]
  {f g : P ⟶ L} (h : Q.map f = Q.map g) :
  NEm (Homotopy f g) := by
 let quot := HomotopyCategory.quotient (MCat A) (up ℤ)
 have v : Qh.map (quot.map f) = Qh.map (quot.map g) := by
  have w := quotientCompQhIso_hom_naturality f; have y := quotientCompQhIso_hom_naturality g
  dsimp at w y; rw [← cMn ((quotientCompQhIso (MCat A)).hom.app L), w, y, h]
 have z := CochainComplex.IsKProjective.Qh_map_bijective (C := MCat A) P
  ((HomotopyCategory.quotient _ _).obj L)
 exact ⟨HomotopyCategory.homotopyOfEq _ _ (z.1 v)⟩

private lemma qc8 {A : Type u} [Ring A] [HDC A]
  {K I : CCpx A} [I.IsKInjective]
  {f g : K ⟶ I} (h : Q.map f = Q.map g) :
  NEm (Homotopy f g) := by
 let quot := HomotopyCategory.quotient (MCat A) (up ℤ)
 have v : Qh.map (quot.map f) = Qh.map (quot.map g) := by
  have w := quotientCompQhIso_hom_naturality f; have y := quotientCompQhIso_hom_naturality g
  dsimp at w y; rw [← cMn ((quotientCompQhIso (MCat A)).hom.app I), w, y, h]
 have z := CochainComplex.IsKInjective.Qh_map_bijective (C := MCat A)
  ((HomotopyCategory.quotient _ _).obj K) I
 exact ⟨HomotopyCategory.homotopyOfEq _ _ (z.1 v)⟩

private noncomputable def qbo {A : Type u} [Ring A]
  {M : MCat A} {L : CCpx A} {n : ℤ}
  (φ : M ⟶ L.X n) (hφ : φ ≫ L.d n (n + 1) = 0) :
  q7 M n ⟶ L :=
 { f := fun m ↦ if hm : m = n then eqToHom (cga (q7 M n).X hm) ≫ (sObX n M).hom ≫ φ ≫
    eqToHom (cga L.X hm.symm)
    else 0
   comm' := fun m p hmp ↦ by
    have hp : p = m + 1 := hmp.symm; subst hp
    by_cases hm : m = n
    · subst hm
      have y : m + 1 ≠ m := by omega
      rw [dif_pos rfl, dif_neg y, comp_zero]; simp only [eqToHom_refl, id_comp, comp_id]
      rw [assoc, hφ, comp_zero]
    · by_cases z : m + 1 = n
      · have hz := sZrX n M m hm
        exact hz.eq_of_src _ _
      · simp [dif_neg hm, dif_neg z] }

private noncomputable def qak {A : Type u} [Ring A]
  {K : CCpx A} {M : MCat A} {n : ℤ}
  (φ : K.X n ⟶ M) (hφ : K.d (n - 1) n ≫ φ = 0) :
  K ⟶ q7 M n :=
 { f := fun m ↦ if hm : m = n then eqToHom (cga K.X hm) ≫ φ ≫ (sObX n M).inv ≫
    eqToHom (cga (q7 M n).X hm.symm)
    else 0
   comm' := fun m p hmp ↦ by
    have hp : p = m + 1 := hmp.symm; subst hp
    by_cases z : m + 1 = n
    · have hm : m = n - 1 := by omega
      subst hm; have w : n - 1 ≠ n := by omega
      have y : n - 1 + 1 = n := sub_add_cancel n 1; simp only [dif_pos y, dif_neg w, zero_comp]
      have hd : ∀ (q : ℤ) (hq : q = n), K.d (n - 1) q ≫ eqToHom (cga K.X hq) = K.d (n - 1)
        n := by
       rintro _ rfl; simp
      replace hd := hd (n - 1 + 1) y
      rw [← assoc, ← assoc, hd, ← assoc, hφ, zero_comp, zero_comp]
    · by_cases hm : m = n
      · have hz := sZrX n M (m + 1) z
        exact hz.eq_of_tgt _ _
      · simp [dif_neg hm, dif_neg z] }

private lemma qa6 {A : Type u} [Ring A] (P : CCpx A) (b : ℤ) (y : ∀ n : ℤ, b < n → IsZero (P.X n))
  (z : ∀ n : ℤ, Projective A (P.X n)) :
  P.IsKProjective := by
 have _ : P.IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]; exact y
 have _ : ∀ n : ℤ, Projective (P.X n) := fun n ↦ by
  have _ := z n; exact inferInstance
 exact CochainComplex.isKProjective_of_projective P b

private lemma qbw {A : Type u} [Ring A] [HDC A] (P : CCpx A) (a b : ℤ)
  (y : ∀ n : ℤ, n < a ∨ b < n → IsZero (P.X n))
  (hfg : ∀ n : ℤ, MFn A (P.X n))
  (l : ∀ n : ℤ, Projective A (P.X n)) :
  qw (Q.obj P) := by
 have _ : P.IsKProjective := qa6 P b (fun n hn ↦ y n (Or.inr hn)) l; intro ι _ Y c hc f
 let K : ι → CCpx A := fun i ↦ Q.objPreimage (Y i)
 let eY : ∀ i, Q.obj (K i) ≅ Y i := fun i ↦ Q.objObjPreimageIso (Y i)
 let cK : Cofan Y := Cofan.mk (Q.obj (q9 K)) (fun i ↦ (eY i).inv ≫ Q.map (q0 K i))
 have z2 : IsColimit cK := Cofan.IsColimit.mk _ (fun s ↦ (qh K).desc
    (Cofan.mk s.pt (fun i ↦ (eY i).hom ≫ s.inj i)))
   (fun s i ↦ by
    dsimp [cK]; rw [assoc]
    have := (qh K).fac (Cofan.mk s.pt (fun j ↦ (eY j).hom ≫ s.inj j)) ⟨i⟩; dsimp at this
    rw [this, inv_hom_id_assoc])
   (fun s m hm ↦ (qh K).hom_ext (fun ⟨i⟩ ↦ by
    have hmi : (eY i).inv ≫ Q.map (q0 K i) ≫ m = s.inj i := by
     simpa [cK, assoc] using hm i
    dsimp; rw [← cEp (eY i).inv, hmi]
    have hf := (qh K).fac (Cofan.mk s.pt (fun j ↦ (eY j).hom ≫ s.inj j)) ⟨i⟩; dsimp at hf
    rw [hf, inv_hom_id_assoc]))
 let ec : c.pt ≅ cK.pt := hc.coconePointUniqueUpToIso z2
 obtain ⟨φ, hφ⟩ := qt P (q9 K) (f ≫ ec.hom)
 have t : ∀ n : ℤ, ∃ Sn : Fst ι, ∀ (x : P.X n) (i : ι), i ∉ Sn → (qe K i).f n (φ.f n x) = 0 := by
  open scoped Classical in
  intro n; have _ := hfg n; obtain ⟨Gn, hGn⟩ := Module.Finite.fg_top (R := A) (M := P.X n)
  refine ⟨Gn.biUnion (fun z ↦ (φ.f n z : Π₀ j, (K j).X n).support), fun x i hi ↦ ?_⟩
  have hx : x ∈ Submodule.span A (Gn : Set (P.X n)) := hGn ▸ mem_top
  refine Submodule.span_induction (p := fun w _ ↦ (qe K i).f n (φ.f n w) = 0) (fun z hz ↦ ?_)
   (by change ((qe K i).f n).hom (((φ.f n).hom) 0) = 0; rw [map_zero, map_zero])
   (fun u v _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
   (fun r u _ hu ↦ by rw [map_smul, map_smul, hu, smul_zero]) hx
  exact DFinsupp.notMem_support_iff.mp (fun z0 ↦ hi (Finset.mem_biUnion.mpr ⟨z, hz, z0⟩))
 choose Sn hSn using t
 let S : Fst ι := (Finset.range (b - a + 1).toNat).biUnion (fun r ↦ Sn (a + (r : ℤ)))
 have hφ_sum : φ = ∑ i ∈ S, (φ ≫ qe K i) ≫ q0 K i := by
  ext n x
  refine dfe (fun j ↦ ?_)
  have o : j ∉ S → (qe K j).f n (φ.f n x) = 0 := by
   intro hj
   by_cases hnb : a ≤ n ∧ n ≤ b
   · have hr : (n - a).toNat ∈ Finset.range (b - a + 1).toNat := by
      rw [mem_range]; omega
     have hnr : a + (((n - a).toNat : ℤ)) = n := by omega
     exact hSn n x j (fun hjn ↦ hj (Finset.mem_biUnion.mpr ⟨(n - a).toNat, hr, hnr.symm ▸ hjn⟩))
   · have hz : IsZero (P.X n) := y n (by omega)
     have h0 : x = 0 := cga (fun g : P.X n ⟶ P.X n ↦ g x) (hz.eq_of_src (𝟙 (P.X n)) 0)
     rw [h0, map_zero, map_zero]
  change (qe K j).f n (φ.f n x) = (qe K j).f n ((∑ i ∈ S, (φ ≫ qe K i) ≫ q0 K i).f n x)
  have d : (qe K j).f n ((∑ i ∈ S, (φ ≫ qe K i) ≫ q0 K i).f n x) = ∑ i ∈ S,
    ((φ ≫ qe K i ≫ q0 K i ≫ qe K j).f n) x := by
   have e : (∑ i ∈ S, (φ ≫ qe K i) ≫ q0 K i).f n = ∑ i ∈ S, ((φ ≫ qe K i) ≫ q0 K i).f n :=
    (eval (MCat A) (.up ℤ) n).map_sum _ S
   rw [e]; change (qe K j).f n ((∑ i ∈ S, ((φ ≫ qe K i) ≫ q0 K i).f n).hom x) = _
   rw [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]; rfl
  rw [d]
  by_cases hj : j ∈ S
  · rw [sum_eq_single j (fun i _ k ↦ by
      rw [qa3, dif_neg k, comp_zero, comp_zero]; rfl)
     (fun h ↦ False.elim (h hj)),
     qa3, dif_pos rfl, eqToHom_refl, comp_id]
    rfl
  · rw [o hj, sum_eq_zero (fun i hi ↦ by
     have k : i ≠ j := fun h ↦ hj (h ▸ hi)
     rw [qa3, dif_neg k, comp_zero, comp_zero]; rfl)]
 refine ⟨S, fun i ↦ Q.map (φ ≫ qe K i) ≫ (eY i).hom, ?_⟩
 rw [← cMn ec.hom, ← hφ]
 conv_lhs => rw [hφ_sum]
 rw [Functor.map_sum, sum_comp]
 refine sum_congr rfl (fun i _ ↦ ?_)
 have z1 : c.inj i ≫ ec.hom = (eY i).inv ≫ Q.map (q0 K i) := hc.comp_coconePointUniqueUpToIso_hom
  z2 ⟨i⟩
 simp only [assoc]
 rw [z1, hom_inv_id_assoc, Functor.map_comp, ← Functor.map_comp, ← assoc, Functor.map_comp]

private lemma qaD (A : Type u) [Ring A] [HDC A] : qw ((sFun A 0).obj (of A A)) := by
 let P := q7 (of A A) 0
 have hP : qw (Q.obj P) := by
  refine qbw P 0 0 (fun n hn ↦ sZrX 0 _ n (by omega)) (fun n ↦ ?_) (fun n ↦ ?_)
  · by_cases hn : n = 0
    · subst hn
      exact Module.Finite.equiv (sObX 0 (of A A)).symm.toLinearEquiv
    · have hz := sZrX 0 (of A A) n hn
      have _ : Ssg (P.X n) := ⟨fun x y ↦ by
        have h1 := cga (fun g : P.X n ⟶ P.X n ↦ g x) (hz.eq_of_src (𝟙 _) 0)
        have h2 := cga (fun g : P.X n ⟶ P.X n ↦ g y) (hz.eq_of_src (𝟙 _) 0)
        exact h1.trans h2.symm⟩
      exact inferInstance
  · by_cases hn : n = 0
    · subst hn
      exact Projective.of_equiv (sObX 0 (of A A)).symm.toLinearEquiv
    · have hz := sZrX 0 (of A A) n hn
      have _ : Ssg (P.X n) := ⟨fun x y ↦ by
        have h1 := cga (fun g : P.X n ⟶ P.X n ↦ g x) (hz.eq_of_src (𝟙 _) 0)
        have h2 := cga (fun g : P.X n ⟶ P.X n ↦ g y) (hz.eq_of_src (𝟙 _) 0)
        exact h1.trans h2.symm⟩
      have w : Module.Free A (PEmpty.{u + 1} →₀ A) := Module.Free.finsupp A A PEmpty.{u + 1}
      have z : Projective A (PEmpty.{u + 1} →₀ A) := @Projective.of_free A _
       (PEmpty.{u + 1} →₀ A) _ _ w
      let e0 : (PEmpty.{u + 1} →₀ A) ≃ₗ[A] P.X n :=
       { toFun := fun _ ↦ 0
         invFun := fun _ ↦ 0
         map_add' := fun _ _ ↦ (add_zero 0).symm
         map_smul' := fun _ _ ↦ (smul_zero _).symm
         left_inv := fun v ↦ fpe (fun i ↦ PEmpty.elim i)
         right_inv := fun _ ↦ elim _ _ }
      have _ := z; exact Projective.of_equiv e0
 exact fun {ι} _ Y c hc f ↦ qbg ((sIso A 0).app (of A A)).symm hP Y c hc f

private lemma qci {A : Type u} [Ring A] [HDC A] (T : Triangle (DCat A)) (hT : T ∈ distTriang _)
  (h2 : qw T.obj₂) (h3 : qw T.obj₃) :
  qw T.obj₁ := by
 intro ι _ Y c hc f; let K : ι → CCpx A := fun i ↦ Q.objPreimage (Y i)
 let eY : ∀ i, Q.obj (K i) ≅ Y i := fun i ↦ Q.objObjPreimageIso (Y i)
 let cK : Cofan Y := Cofan.mk (Q.obj (q9 K)) (fun i ↦ (eY i).inv ≫ Q.map (q0 K i))
 have z1 : IsColimit cK := Cofan.IsColimit.mk _ (fun s ↦ (qh K).desc
    (Cofan.mk s.pt (fun i ↦ (eY i).hom ≫ s.inj i)))
   (fun s i ↦ by
    dsimp [cK]; rw [assoc]
    have := (qh K).fac (Cofan.mk s.pt (fun j ↦ (eY j).hom ≫ s.inj j)) ⟨i⟩; dsimp at this
    rw [this, inv_hom_id_assoc])
   (fun s m hm ↦ (qh K).hom_ext (fun ⟨i⟩ ↦ by
    have hmi : (eY i).inv ≫ Q.map (q0 K i) ≫ m = s.inj i := by
     simpa [cK, assoc] using hm i
    dsimp; rw [← cEp (eY i).inv, hmi]
    have hf := (qh K).fac (Cofan.mk s.pt (fun j ↦ (eY j).hom ≫ s.inj j)) ⟨i⟩; dsimp at hf
    rw [hf, inv_hom_id_assoc]))
 let ec : c.pt ≅ cK.pt := hc.coconePointUniqueUpToIso z1
 let f' : T.obj₁ ⟶ Q.obj (q9 K) := f ≫ ec.hom
 obtain ⟨S, hS⟩ := qb1 (qbv h3 (-1)) K
  (T.mor₃⟦(-1 : ℤ)⟧' ≫ (shiftEquiv _ (1 : ℤ)).unitIso.inv.app T.obj₁ ≫ f')
 let z : {i : ι // i ∉ S} → CCpx A := fun j ↦ K j.1
 let πout : q9 K ⟶ q9 z :=
  qo (fun i ↦ if hi : i ∈ S then 0 else q0 z ⟨i, hi⟩)
 let ιout : q9 z ⟶ q9 K := qo (fun j ↦ q0 K j.1)
 have y : T.mor₃⟦(-1 : ℤ)⟧' ≫ (shiftEquiv _ (1 : ℤ)).unitIso.inv.app T.obj₁ ≫ f' ≫ Q.map πout = 0
   := by
  let G := T.mor₃⟦(-1 : ℤ)⟧' ≫ (shiftEquiv _ (1 : ℤ)).unitIso.inv.app T.obj₁
  obtain ⟨S', g', hg'⟩ := qbv h3 (-1) (fun i ↦ Q.obj (K i)) _ (qh K) (G ≫ f')
  have z0 : G ≫ f' = ∑ i ∈ S', g' i ≫ Q.map (q0 K i) := hg'
  have l : (G ≫ f') ≫ Q.map πout = 0 := by
   rw [z0, sum_comp]
   refine sum_eq_zero (fun i hi ↦ ?_)
   by_cases d : i ∈ S
   · rw [assoc, ← Q.map_comp, qb, dif_pos d, Q.map_zero, comp_zero]
   · have h0 : (G ≫ f') ≫ Q.map (qe K i) = 0 := by
      have hs := hS i d
      have r : (T.mor₃⟦(-1 : ℤ)⟧' ≫ (shiftEquiv _ (1 : ℤ)).unitIso.inv.app T.obj₁ ≫ f') ≫
        Q.map (qe K i) =
        (G ≫ f') ≫ Q.map (qe K i) := by
       congr 1; exact (assoc _ _ _).symm
      exact r.symm.trans hs
     rw [z0, sum_comp, sum_eq_single i (fun j _ hji ↦ by
       rw [assoc, ← Q.map_comp, qa3, dif_neg hji, Q.map_zero, comp_zero])
      (fun hni ↦ False.elim (hni hi)),
      assoc, ← Q.map_comp, qa3, dif_pos rfl,
      eqToHom_refl, Q.map_id, comp_id] at h0
     rw [h0, zero_comp, zero_comp]
  exact ((assoc _ _ _).symm.trans (assoc _ _ _).symm).trans l
 have hTR := iRD T hT
 obtain ⟨u, hu⟩ := yE2 _ hTR (f' ≫ Q.map πout) (by
   exact (neg_comp _ (f' ≫ Q.map πout)).trans (neg_eq_zero.mpr ((assoc _ _ _).trans y)))
 obtain ⟨S2, g2, hg2⟩ := h2 (fun j ↦ Q.obj (z j)) _ (qh z) u
 have w : 𝟙 (q9 K) = (∑ i ∈ S, qe K i ≫ q0 K i) + πout ≫ ιout := by
  have e : ∀ i : ι, q0 K i ≫ ((∑ j ∈ S, qe K j ≫ q0 K j) + πout ≫ ιout) = q0 K i := fun i ↦ by
   rw [comp_add, comp_sum]
   by_cases hi : i ∈ S
   · have hp : q0 K i ≫ πout ≫ ιout = 0 := by
      rw [← assoc, qb, dif_pos hi, zero_comp]
     rw [hp, add_zero, sum_eq_single i (fun j _ hji ↦ by
       rw [← assoc, qa3, dif_neg (Ne.symm hji), zero_comp])
      (fun h ↦ False.elim (h hi)),
      ← assoc, qa3, dif_pos rfl, eqToHom_refl, id_comp]
   · have hp : q0 K i ≫ πout ≫ ιout = q0 K i := by
      rw [← assoc, qb, dif_neg hi, qb]
     rw [hp, sum_eq_zero (fun j hj ↦ by
      rw [← assoc, qa3, dif_neg (show i ≠ j from fun h ↦ hi (h ▸ hj)), zero_comp]), zero_add]
  apply che; intro n; apply mhx
  refine dLH (fun i ↦ lme (fun x ↦ ?_))
  exact (cga (fun g : K i ⟶ q9 K ↦ g.f n x) (e i)).symm
 let o : Fst ι := S ∪ S2.image Subtype.val
 have t : f' = (∑ i ∈ S, (f' ≫ Q.map (qe K i)) ≫ Q.map (q0 K i)) +
   (∑ j ∈ S2, (T.mor₁ ≫ g2 j) ≫ Q.map (q0 K j.1)) := by
  conv_lhs => rw [← comp_id f', ← Q.map_id, w, Functor.map_add, comp_add, Functor.map_sum,
   comp_sum,
   Functor.map_comp, ← assoc f', show f' ≫ Q.map πout = T.mor₁ ≫ u from hu, hg2, comp_sum,
   sum_comp]
  congr 1
  · refine sum_congr rfl (fun i _ ↦ ?_)
    simp [assoc]
  · refine sum_congr rfl (fun j _ ↦ ?_)
    have hci : Q.map (q0 z j) ≫ Q.map ιout = Q.map (q0 K j.1) := by
     rw [← Q.map_comp, qb]
    have h1 : (T.mor₁ ≫ g2 j ≫ Q.map (q0 z j)) ≫ Q.map ιout = (T.mor₁ ≫ g2 j) ≫ Q.map (q0 K j.1)
      := by
     rw [assoc, assoc, hci, ← assoc]
    exact h1
 let v : ∀ i : ι, T.obj₁ ⟶ Y i := fun i ↦
  if hi : i ∈ S then f' ≫ Q.map (qe K i) ≫ (eY i).hom
  else if hj : ⟨i, hi⟩ ∈ S2 then T.mor₁ ≫ g2 ⟨i, hi⟩ ≫ (eY i).hom
  else 0
 refine ⟨o, v, ?_⟩
 rw [← cMn ec.hom]; change f' = _; rw [sum_comp]
 have p : ∀ i, c.inj i ≫ ec.hom = (eY i).inv ≫ Q.map (q0 K i) :=
  fun i ↦ hc.comp_coconePointUniqueUpToIso_hom z1 ⟨i⟩
 have k : Disjoint S (S2.image Subtype.val) := by
  rw [Finset.disjoint_left]; rintro i d him; obtain ⟨⟨j, hjS⟩, _, rfl⟩ := Finset.mem_image.mp him
  exact hjS d
 rw [show o = S ∪ S2.image Subtype.val from rfl, Finset.sum_union k, t]; congr 1
 · refine sum_congr rfl (fun i hi ↦ ?_)
   simp [v, hi, p i, assoc]
 · rw [Finset.sum_image (fun a _ b _ hab ↦ sex hab)]
   refine sum_congr rfl (fun ⟨i, hi⟩ hj ↦ ?_)
   simp [v, hi, hj, p i, assoc]

private lemma qax {A : Type u} [Ring A] [HDC A] (X : CCpx A) (hX : qw (Q.obj X)) : ∃ M : ℕ, ∀ n :
  ℤ, (M : ℤ) < |n| → IsZero (X.homology n) := by
 open scoped Classical in
 let v : ∀ n : ℤ, Sbm A (X.X n) := fun n ↦ ker (X.d n (n + 1)).hom
 let p : ∀ n : ℤ, Sbm A (v n) := fun n ↦ range
  (codRestrict (v n) (X.d (n - 1) n).hom (fun a ↦ by
   change X.d n (n + 1) (X.d (n - 1) n a) = 0
   exact cga (fun g : X.X _ ⟶ X.X _ ↦ g a) (X.d_comp_d _ _ _)))
 let r : ∀ n : ℤ, MCat A := fun n ↦ of A (v n ⧸ p n)
 let w : ∀ n : ℤ, MCat A := fun n ↦ Injective.under (r n)
 let ιI : ∀ n : ℤ, r n ⟶ w n := fun n ↦ Injective.ι (r n)
 have j : ∀ n : ℤ, ∃ φ : X.X n ⟶ w n, ofHom (v n).subtype ≫ φ = ofHom (mkQ (p n)) ≫ ιI n := by
  intro n; have _ : Injective (w n) := Injective.injective_under (r n)
  have _ : Mono (ofHom (v n).subtype) := (mmi _).mpr (v n).injective_subtype
  exact ⟨Injective.factorThru (ofHom (mkQ (p n)) ≫ ιI n) (ofHom (v n).subtype),
   Injective.comp_factorThru _ _⟩
 choose φ hφ using j
 have hφd : ∀ n : ℤ, X.d (n - 1) n ≫ φ n = 0 := by
  intro n
  let z0 : X.X (n - 1) ⟶ of A (v n) := ofHom
   (codRestrict (v n) (X.d (n - 1) n).hom (fun a ↦ by
    change X.d n (n + 1) (X.d (n - 1) n a) = 0
    exact cga (fun g : X.X _ ⟶ X.X _ ↦ g a) (X.d_comp_d _ _ _)))
  have b : X.d (n - 1) n = z0 ≫ ofHom (v n).subtype := rfl; rw [b, assoc, hφ n, ← assoc]
  have h0 : z0 ≫ ofHom (mkQ (p n)) = 0 := by
   ext a; change Submodule.Quotient.mk _ = 0; rw [mk_eq_zero]; exact ⟨a, rfl⟩
  rw [h0, zero_comp]
 let K : ULift.{u} ℤ → CCpx A :=
  fun n ↦ q7 (w n.down) n.down
 let α : ∀ n : ULift.{u} ℤ, X ⟶ K n := fun n ↦ qak (φ n.down) (hφd n.down)
 have c : ∀ m : ℤ, ∃ Sm : Fst (ULift.{u} ℤ), ∀ n : ULift.{u} ℤ, n ∉ Sm → Ssg ((K n).X m) :=
   fun m ↦ by
  refine ⟨{ULift.up m}, fun n hn ↦ ?_⟩
  have hne : m ≠ n.down := fun h ↦ hn (Finset.mem_singleton.mpr (cga ULift.up h.symm))
  have hz := sZrX n.down (w n.down) m hne
  exact ⟨fun x y ↦ by
   have h1 := cga (fun g : (K n).X m ⟶ (K n).X m ↦ g x) (hz.eq_of_src (𝟙 _) 0)
   have h2 := cga (fun g : (K n).X m ⟶ (K n).X m ↦ g y) (hz.eq_of_src (𝟙 _) 0)
   exact h1.trans h2.symm⟩
 let i : q9 K ≅ qaZ K := qba K c; obtain ⟨S, hS⟩ := qb1 hX K (Q.map (qbt α ≫ i.inv))
 let M : ℕ := S.sup (fun z ↦ z.down.natAbs)
 refine ⟨M, fun n hn ↦ ?_⟩
 have hnS : ULift.up n ∉ S := fun e ↦ by
  have z2 : (n.natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr
   (Finset.le_sup (f := fun z : ULift.{u} ℤ ↦ z.down.natAbs) e)
  rw [Int.natCast_natAbs] at z2; exact not_le_of_gt hn z2
 have hα0 : Q.map (α (ULift.up n)) = 0 := by
  have h0 := hS (ULift.up n) hnS
  have hπ : i.inv ≫ qe K (ULift.up n) = qb0 K (ULift.up n) := by
   rw [← cEp i.hom, hom_inv_id_assoc]; rfl
  rw [← Functor.map_comp, assoc, hπ] at h0; exact h0
 have _ : Injective (w n) := Injective.injective_under (r n)
 have _ : (q7 (w n) n).IsKInjective := qce (w n) n
 obtain ⟨H⟩ := qc8 (show Q.map (α (ULift.up n)) = Q.map 0 from by simpa using hα0); rw [qg]
 intro x hx; have s := cga (fun g : X.X n ⟶ (K (ULift.up n)).X n ↦ g x) (H.comm n)
 simp only [zero_f, add_zero, hom_add, LinearMap.add_apply, dNext_eq _
  (show (up ℤ).Rel n (n + 1) from rfl),
  prevD_eq _ (show (up ℤ).Rel (n - 1) n from sub_add_cancel n 1),
  ModuleCat.comp_apply] at s
 have l : (K (ULift.up n)).d (n - 1) n = 0 := by
  have hz : IsZero ((K (ULift.up n)).X (n - 1)) := sZrX n (w n) (n - 1) (by omega)
  exact hz.eq_of_src _ _
 have o : (X.d n (n + 1)) x = 0 := hx; rw [o, map_zero, l] at s; simp only [zero_add] at s
 have hz0 : (0 : (K (ULift.up n)).X (n - 1) ⟶ (K (ULift.up n)).X n) (H.hom n (n - 1) x) = 0 := rfl
 rw [hz0] at s; let t := sObX n (w n)
 have hφx : φ n x = 0 := by
  have h1 : (α (ULift.up n)).f n ≫ t.hom = φ n := by
   change (if hm : n = n then eqToHom (cga X.X hm) ≫ φ n ≫ t.inv ≫
     eqToHom (cga (q7 (w n) n).X hm.symm)
    else 0) ≫ t.hom = φ n
   rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id, assoc]
   change φ n ≫ t.inv ≫ t.hom = φ n; rw [inv_hom_id, comp_id]
  have h1x : t.hom ((α (ULift.up n)).f n x) = φ n x := cga (fun g : X.X n ⟶ w n ↦ g x) h1
  rw [← h1x, s]; exact map_zero t.hom.hom
 have hιx : ιI n (mkQ (p n) ⟨x, hx⟩) = 0 := by
  have h2x := cga (fun g : of A (v n) ⟶ w n ↦ g ⟨x, hx⟩) (hφ n); exact h2x.symm.trans hφx
 have k : Injective (ιI n) := (mmi (ιI n)).mp (Injective.ι_mono (r n))
 have z1 : mkQ (p n) ⟨x, hx⟩ = 0 := k (by rwa [map_zero])
 rw [Submodule.mkQ_apply, mk_eq_zero] at z1; obtain ⟨a, ha⟩ := z1; exact ⟨a, cga Subtype.val ha⟩

private lemma qb8 {A : Type u} [Ring A] [HDC A] (X : CCpx A) (hX : qw (Q.obj X)) : ∃ R0 : ℕ, ∀
  (r : ℕ), R0 ≤ r → ∀ (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(r : ℤ)))), f = 0 :=
   by
 by_contra h
 have b : ∀ r : ℕ, ∃ (m : ℕ) (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(m : ℤ)))), r ≤ m ∧ f ≠ 0
   := by
  intro r; by_contra hr; apply h
  refine ⟨r, fun m hm N f ↦ ?_⟩
  by_contra hf; exact hr ⟨m, N, f, hm, hf⟩
 let z : ℕ → MCat A := fun r ↦
  open scoped Classical in
  if hr : ∃ (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(r : ℤ)))), f ≠ 0
  then cCh hr
  else of A PUnit.{u + 1}
 let w : ∀ r : ℕ, Q.obj X ⟶ Q.obj (q7 (z r) (-(r : ℤ))) :=
  fun r ↦
   open scoped Classical in
   if hr : ∃ (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(r : ℤ)))), f ≠ 0
   then by
    have s := cSC hr; have hN : z r = cCh hr := dif_pos hr; exact hN ▸ cCh s
   else 0
 let K : ULift.{u} ℕ → CCpx A :=
  fun r ↦ q7 (z r.down) (-(r.down : ℤ))
 have i : ∀ n : ℤ, ∃ Sn : Fst (ULift.{u} ℕ), ∀ r : ULift.{u} ℕ, r ∉ Sn → Ssg ((K r).X n) :=
   fun n ↦ by
  refine ⟨{ULift.up (-n).toNat}, fun r hr ↦ ?_⟩
  have e : n ≠ -(r.down : ℤ) := fun a ↦ hr (Finset.mem_singleton.mpr
   (cga ULift.up (by rw [a, neg_neg, Int.toNat_natCast])))
  have hz := sZrX (-(r.down : ℤ)) (z r.down) n e
  exact ⟨fun x y ↦ by
   have h1 := cga (fun g : (K r).X n ⟶ (K r).X n ↦ g x) (hz.eq_of_src (𝟙 _) 0)
   have h2 := cga (fun g : (K r).X n ⟶ (K r).X n ↦ g y) (hz.eq_of_src (𝟙 _) 0)
   exact h1.trans h2.symm⟩
 let o : q9 K ≅ qaZ K := qba K i; obtain ⟨u, hu⟩ := qaK (Q.obj X) K (fun r ↦ w r.down)
 obtain ⟨S, hS⟩ := qb1 hX K (u ≫ Q.map o.inv); let R1 : ℕ := S.sup ULift.down + 1
 obtain ⟨m, N, f, hm, hf⟩ := b R1
 have d : ULift.up m ∉ S := fun l ↦ by
  have : m ≤ S.sup ULift.down := Finset.le_sup (f := ULift.down) l; omega
 have k : w m = 0 := by
  have h0 := hS (ULift.up m) d
  have hπ : o.inv ≫ qe K (ULift.up m) = qb0 K (ULift.up m) := by
   rw [← cEp o.hom, hom_inv_id_assoc]; rfl
  rw [assoc, ← Functor.map_comp, hπ, hu (ULift.up m)] at h0; exact h0
 have v : ∃ (N' : MCat A) (f' : Q.obj X ⟶ Q.obj (q7 N' (-(m : ℤ)))), f' ≠ 0 := ⟨N, f, hf⟩
 have t : w m ≠ 0 := by
  open scoped Classical in
  have hN : z m = cCh v := dif_pos v
  let fm : Q.obj X ⟶ Q.obj (q7 (cCh v) (-(m : ℤ))) := cCh (cSC v); have c : fm ≠ 0 := cSC (cSC v)
  have p : ∀ (N1 : MCat A) (h : N1 = cCh v), (h ▸ fm : Q.obj X ⟶ Q.obj
     (q7 N1 (-(m : ℤ)))) ≠ 0 := by
   rintro _ rfl; exact c
  have j : w m = (hN ▸ fm) := dif_pos v; rw [j]; exact p (z m) hN
 exact t k

private structure qbX {A : Type u} [Ring A] (Y : CCpx A) (M : ℤ) (k : ℕ) where
 idx : Type u
 proj : (idx →₀ A) →ₗ[A] Y.X (M - (k : ℤ))
 isCoc : (idx →₀ A) → Prop

private noncomputable def q6 {A : Type u} [Ring A] (Y : CCpx A) (M : ℤ) : ∀ k : ℕ, qbX Y M k
 | 0 =>
   { idx := Y.X (M - (0 : ℤ))
     proj := linearCombination A id
     isCoc := fun _ ↦ True }
 | k + 1 =>
   let z := q6 Y M k; let dY := (Y.d (M - (((k + 1 : ℕ) : ℤ))) (M - (k : ℤ))).hom
   let ιk : Type u :=
    { p : (z.idx →₀ A) × Y.X (M - (((k + 1 : ℕ) : ℤ))) // z.isCoc p.1 ∧ dY p.2 = z.proj p.1 }
   { idx := ιk
     proj := linearCombination A (fun p : ιk ↦ p.1.2)
     isCoc := fun w ↦ linearCombination A (fun p : ιk ↦ p.1.1) w = 0 }

private noncomputable def qn {A : Type u} [Ring A] (Y : CCpx A) (M : ℤ) (k : ℕ) :
  ((q6 Y M (k + 1)).idx →₀ A) →ₗ[A] ((q6 Y M k).idx →₀ A) :=
 linearCombination A (fun p : (q6 Y M (k + 1)).idx ↦ p.1.1)

private def qA {A : Type u} [Ring A] (X : CCpx A) (M n : ℤ) : Sbm A (X.X n) := if n < M then ⊤
 else if hn : n = M then Submodule.comap (eqToIso (cga X.X hn)).hom.hom (ker (X.d M (M + 1)).hom)
 else ⊥

private lemma qc9 {A : Type u} [Ring A] (X : CCpx A) (M n m : ℤ) (x : qA X M n) : X.d n m x.1 ∈ qA
  X M m := by
 by_cases y : n + 1 = m
 · by_cases hm : m < M
   · simp only [qA, if_pos hm, mem_top]
   · by_cases v : m = M
     · subst v
       have z : ¬ (m < m) := lt_irrefl m
       simp only [qA, if_neg z, dif_pos rfl, eqToIso_refl, Iso.refl_hom, ModuleCat.hom_id,
        Submodule.comap_id, mem_ker]
       exact cga (fun g : X.X n ⟶ X.X (m + 1) ↦ g x.1) (X.d_comp_d n m (m + 1))
     · have hn : ¬ (n < M) := by omega
       by_cases w : n = M
       · subst w
         have t : m = n + 1 := y.symm; subst t; have z : ¬ (n < n) := lt_irrefl n; have hx := x.2
         simp only [qA, if_neg z, dif_pos rfl, eqToIso_refl, Iso.refl_hom, ModuleCat.hom_id,
          Submodule.comap_id, mem_ker] at hx
         change X.d n (n + 1) x.1 ∈ qA X n (n + 1); rw [show X.d n (n + 1) x.1 = 0 from hx]
         exact szm _
       · have hx := x.2
         simp only [qA, if_neg hn, dif_neg w, mem_bot] at hx; rw [hx, map_zero]; exact szm _
 · rw [X.shape n m y]
   exact szm _

private noncomputable def qbp {A : Type u} [Ring A] (X : CCpx A) (M : ℤ) : CCpx A where
 X n := of A (qA X M n)
 d n m := ofHom (codRestrict (qA X M m) ((X.d n m).hom.comp (qA X M n).subtype) (qc9 X M n m))
 shape n m h := by
  apply mhx
  refine lme (fun x ↦ sex ?_)
  change X.d n m x.1 = 0; rw [X.shape n m h]; rfl
 d_comp_d' n m p _ _ := by
  apply mhx
  refine lme (fun x ↦ sex ?_)
  exact cga (fun g : X.X n ⟶ X.X p ↦ g x.1) (X.d_comp_d n m p)

private noncomputable def qaP {A : Type u} [Ring A] (X : CCpx A) (M : ℤ) : qbp X M ⟶ X where
 f n := ofHom (qA X M n).subtype
 comm' _ _ _ := rfl

private lemma qae {A : Type u} [Ring A] (X : CCpx A) (M n : ℤ) (hn : M < n) : IsZero
  ((qbp X M).X n) := by
 rw [IsZero.iff_id_eq_zero]; apply mhx
 refine lme (fun x ↦ sex ?_)
 have hx := x.2
 simp only [qA, if_neg (show ¬ n < M from by omega), dif_neg
  (show n ≠ M from by omega), mem_bot] at hx
 exact hx

private lemma qbq {A : Type u} [Ring A] (X : CCpx A) (M : ℤ)
  (z : ∀ n : ℤ, M < n → IsZero (X.homology n)) :
  QuasiIso (qaP X M) := by
 rw [qv]
 refine ⟨fun n y hy ↦ ?_, fun n x _ ⟨b, hb⟩ ↦ ?_⟩
 · by_cases hn : n ≤ M
   · have v : y ∈ qA X M n := by
      by_cases w : n < M
      · simp [qA, if_pos w]
      · have t : n = M := by omega
        subst t
        simp only [qA, if_neg (lt_irrefl n), dif_pos rfl, eqToIso_refl, Iso.refl_hom,
         ModuleCat.hom_id, Submodule.comap_id, mem_ker]
        exact hy
     exact ⟨⟨y, v⟩, 0, sex hy, by change y + X.d (n - 1) n 0 = y; rw [map_zero, add_zero]⟩
   · obtain ⟨b, hb⟩ := (qg X n).mp (z n (by omega)) y hy
     exact ⟨0, b, by rw [map_zero], by change (0 : X.X n) + X.d (n - 1) n b = y; rw [zero_add, hb]⟩
 · by_cases hn : n ≤ M
   · have s : b ∈ qA X M (n - 1) := by
      have w : n - 1 < M := by omega
      simp only [qA, if_pos w, mem_top]
     exact ⟨⟨b, s⟩, sex hb⟩
   · have hx := x.2
     simp only [qA, if_neg (show ¬ n < M from by omega), dif_neg
      (show n ≠ M from by omega), mem_bot] at hx
     refine ⟨0, ?_⟩
     rw [map_zero]; exact sex hx.symm

private lemma qbj {A : Type u} [Ring A] (X : CCpx A) (M : ℤ)
  (z4 : ∀ n : ℤ, M < n → IsZero (X.homology n)) :
  ∃ (ι : ℤ → Type u) (P : CCpx A) (π : P ⟶ X), QuasiIso π ∧ (∀ n : ℤ, M < n → IsZero (P.X n)) ∧
   (∀ n : ℤ, P.X n = of A (ι n →₀ A)) := by
 let Y := qbp X M
 have j : ∀ k : ℕ, (q6 Y M k).isCoc 0 := fun k ↦ by
  cases k with
  | zero => trivial
  | succ k' => exact map_zero (qn Y M k')
 have z0 : ∀ (k : ℕ) (w : (q6 Y M (k + 2)).idx →₀ A), qn Y M k (qn Y M (k + 1) w) = 0 :=
   fun k w ↦ by
  have hc : (qn Y M k).comp (qn Y M (k + 1)) = 0 := Finsupp.lhom_ext'
   (fun p ↦ LinearMap.ext_ring (by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, qn,
     Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply]
    exact p.2.1))
  exact cga (fun g ↦ g w) hc
 have e : ∀ (k : ℕ) (w : (q6 Y M (k + 1)).idx →₀ A), (q6 Y M k).proj (qn Y M k w) = Y.d
    (M - (((k + 1 : ℕ) : ℤ))) (M - (k : ℤ)) ((q6 Y M (k + 1)).proj w) :=
  fun k w ↦ by
   have hc : (q6 Y M k).proj.comp (qn Y M k) =
     (Y.d (M - (((k + 1 : ℕ) : ℤ))) (M - (k : ℤ))).hom.comp (q6 Y M (k + 1)).proj :=
    Finsupp.lhom_ext' (fun p ↦ LinearMap.ext_ring (by
     change (q6 Y M k).proj (qn Y M k (Finsupp.single p 1)) = Y.d _ _
      ((q6 Y M (k + 1)).proj (Finsupp.single p 1))
     have h1 : qn Y M k (Finsupp.single p 1) = p.1.1 := by
      exact (@Finsupp.linearCombination_single (q6 Y M (k + 1)).idx _ A _ _ _
       (fun q : (q6 Y M (k + 1)).idx ↦ q.1.1) 1 p).trans (one_smul A p.1.1)
     have h2 : (q6 Y M (k + 1)).proj (Finsupp.single p 1) = p.1.2 := by
      exact (@Finsupp.linearCombination_single (q6 Y M (k + 1)).idx _ A _ _ _
       (fun q : (q6 Y M (k + 1)).idx ↦ q.1.2) 1 p).trans (one_smul A p.1.2)
     rw [h1, h2]
     exact p.2.2.symm))
   exact cga (fun g ↦ g w) hc
 have o : ∀ (k : ℕ) (z : (q6 Y M k).idx →₀ A) (y : Y.X (M - (((k + 1 : ℕ) : ℤ)))),
   (q6 Y M k).isCoc z →
   Y.d (M - (((k + 1 : ℕ) : ℤ))) (M - (k : ℤ)) y = (q6 Y M k).proj z →
   ∃ w : (q6 Y M (k + 1)).idx →₀ A, qn Y M k w = z ∧ (q6 Y M (k + 1)).proj w = y :=
  fun k z y hz hy ↦
   let pt : (q6 Y M (k + 1)).idx := ⟨(z, y), hz, hy⟩
   ⟨Finsupp.single pt 1, (@Finsupp.linearCombination_single (q6 Y M (k + 1)).idx _ A _ _ _
     (fun q : (q6 Y M (k + 1)).idx ↦ q.1.1) 1 pt).trans (one_smul A z),
    (@Finsupp.linearCombination_single (q6 Y M (k + 1)).idx _ A _ _ _
     (fun q : (q6 Y M (k + 1)).idx ↦ q.1.2) 1 pt).trans (one_smul A y)⟩
 let ι : ℤ → Type u := fun n ↦
  if n ≤ M then (q6 Y M (M - n).toNat).idx else PEmpty.{u + 1}
 let PX : ℤ → MCat A := fun n ↦ of A (ι n →₀ A)
 have l : ∀ (n : ℤ) (k : ℕ), n ≤ M → (M - n).toNat = k → PX n = of A ((q6 Y M k).idx →₀ A) :=
  fun n k hn hk ↦ cga (fun T : Type u ↦ of A (T →₀ A)) ((if_pos hn).trans (hk ▸ rfl))
 let Pd : ∀ n m : ℤ, PX n ⟶ PX m := fun n m ↦
  if z1 : n + 1 = m then if hm : m ≤ M then
   (eqToIso (l n ((M - m).toNat + 1) (by omega) (by omega))).hom ≫ ofHom (qn Y M (M - m).toNat)
    ≫
    (eqToIso (l m (M - m).toNat hm rfl)).inv
  else 0 else 0
 have z3 : ∀ (n m : ℤ) (r : ℕ) (z1 : n + 1 = m) (t : n ≤ M) (z2 : m ≤ M) (hr : (M - m).toNat = r)
   (hrn : (M - n).toNat = r + 1),
   Pd n m = (eqToIso (l n (r + 1) t hrn)).hom ≫ ofHom (qn Y M r) ≫ (eqToIso (l m r z2 hr)).inv
    := by
  intro n m r z1 _ z2 hr _; subst hr; simp only [Pd, dif_pos z1, dif_pos z2]
 let P : CCpx A :=
  { X := PX, d := Pd, shape := fun _ _ h ↦ dif_neg h
    d_comp_d' := fun n _ _ z1 hmp ↦ by
     rcases z1 with rfl; rcases hmp with rfl
     by_cases z6 : n + 1 + 1 ≤ M
     · set k := (M - (n + 1 + 1)).toNat
       rw [z3 n (n + 1) (k + 1) rfl (by omega) (by omega) (by omega) (by omega), z3 (n + 1)
        (n + 1 + 1) k rfl (by omega) z6 rfl (by omega)]
       exact mhx (lme fun x ↦ by simp [z0 k])
     · simp only [Pd, dif_pos rfl, dif_neg z6, comp_zero] }
 let πf : ∀ n : ℤ, P.X n ⟶ Y.X n := fun n ↦
  if hn : n ≤ M then (eqToIso (l n (M - n).toNat hn rfl)).hom ≫
   ofHom (q6 Y M (M - n).toNat).proj ≫
   (eqToIso (cga Y.X (show M - ((M - n).toNat : ℤ) = n by omega))).hom else 0
 have hπf : ∀ (n : ℤ) (r : ℕ) (hn : n ≤ M) (hr : (M - n).toNat = r) (hMr : M - (r : ℤ) = n),
   πf n = (eqToIso (l n r hn hr)).hom ≫ ofHom (q6 Y M r).proj ≫ (eqToIso (cga Y.X hMr)).hom :=
    by
  intro n r hn hr _; subst hr; simp only [πf, dif_pos hn]
 let πY : P ⟶ Y :=
  { f := πf
    comm' := fun n _ z1 ↦ by
     rcases z1 with rfl
     by_cases z2 : n + 1 ≤ M
     · set k := (M - (n + 1)).toNat
       have s : M - (k : ℤ) = n + 1 := by omega
       have v : M - (((k + 1 : ℕ) : ℤ)) = n := by push_cast; omega
       have hd0 := z3 n (n + 1) k rfl (by omega) z2 rfl (by omega)
       change πf n ≫ Y.d n (n + 1) = Pd n (n + 1) ≫ πf (n + 1)
       rw [hd0, hπf n (k + 1) (by omega) (by omega) v, hπf (n + 1) k z2 rfl s]
       simp only [assoc, inv_hom_id_assoc]; congr 1
       have hc : ∀ (a b : ℤ) (ha : a = n) (hb : b = n + 1) (u : Y.X a),
         (eqToIso (cga Y.X hb)).hom (Y.d a b u) = Y.d n (n + 1) ((eqToIso (cga Y.X ha)).hom u)
          := by rintro _ _ rfl rfl _; rfl
       exact mhx (lme fun w ↦ ((cga (eqToIso (cga Y.X s)).hom (e k w)).trans
         (hc _ _ v s _)).symm)
     · exact (qae X M (n + 1) (by omega)).eq_of_tgt _ _ }
 have z5 : ∀ n : ℤ, ¬ n ≤ M → IsZero (P.X n) := fun n hn ↦ by
  rw [IsZero.iff_id_eq_zero]
  exact mhx (Finsupp.lhom_ext' fun i ↦ by simp only [ι, if_neg hn] at i; exact i.elim)
 have _ : QuasiIso πY := by
  rw [qv]; refine ⟨fun n y hy ↦ ?_, fun n x hx ⟨b, hb⟩ ↦ ?_⟩
  · by_cases t : n ≤ M
    · cases hk : (M - n).toNat with
      | zero =>
        have s : M - (0 : ℤ) = n := by omega
        let y0 : Y.X (M - (0 : ℤ)) := (eqToIso (cga Y.X s)).inv y
        refine ⟨(eqToIso (l n 0 t hk)).inv (Finsupp.single y0 1), 0,
         by simp only [P, Pd, dif_pos rfl, dif_neg (show ¬ n + 1 ≤ M by omega)]; rfl, ?_⟩
        change πf n _ + _ = y
        rw [map_zero, add_zero, hπf n 0 t hk s, ModuleCat.comp_apply, ModuleCat.comp_apply,
         Iso.inv_hom_id_apply]
        exact (cga (eqToIso (cga Y.X s)).hom (by
         change linearCombination A id (Finsupp.single y0 1) = y0; simp)).trans
         (Iso.inv_hom_id_apply (eqToIso (cga Y.X s)) y)
      | succ k' =>
        have v : M - (((k' + 1 : ℕ) : ℤ)) = n := by push_cast; omega
        have s : M - (k' : ℤ) = n + 1 := by omega
        have hc : ∀ (a c : ℤ) (ha : a = n) (hc : c = n + 1), Y.d a c
          ((eqToIso (cga Y.X ha)).inv y) = 0 := by rintro _ _ rfl rfl; exact hy
        obtain ⟨w, hw0, hwy⟩ := o k' 0 ((eqToIso (cga Y.X v)).inv y) (j k')
         ((hc _ _ v s).trans (map_zero _).symm)
        refine ⟨(eqToIso (l n (k' + 1) t hk)).inv w, 0, ?_, ?_⟩
        · change Pd n (n + 1) _ = 0
          rw [z3 n (n + 1) k' rfl t (by omega) (by omega) hk, ModuleCat.comp_apply,
           ModuleCat.comp_apply, Iso.inv_hom_id_apply]
          exact (cga _ hw0).trans (map_zero _)
        · change πf n _ + _ = y
          rw [map_zero, add_zero, hπf n (k' + 1) t hk v, ModuleCat.comp_apply,
           ModuleCat.comp_apply, Iso.inv_hom_id_apply]
          exact (cga _ hwy).trans (Iso.inv_hom_id_apply (eqToIso (cga Y.X v)) y)
    · refine ⟨0, 0, map_zero _, ?_⟩
      rw [map_zero, map_zero, add_zero]
      exact cga (fun g ↦ g y) ((qae X M n (by omega)).eq_of_src 0 (𝟙 _))
  · by_cases t : n ≤ M
    · set k := (M - n).toNat with hk_def
      have s : M - (k : ℤ) = n := by omega
      have v : M - (((k + 1 : ℕ) : ℤ)) = n - 1 := by push_cast; omega
      let z : (q6 Y M k).idx →₀ A := (eqToIso (l n k t hk_def.symm)).hom x
      have hzc : (q6 Y M k).isCoc z := (show ∀ (r : ℕ) (hr : (M - n).toNat = r), (q6 Y M r).isCoc
        ((eqToIso (l n r t hr)).hom x) from fun r hr ↦ by
        cases r with
        | zero => exact True.intro
        | succ k' =>
         have hx0 : (eqToIso (l (n + 1) k' (by omega) (by omega))).hom (Pd n (n + 1) x) = 0 :=
           (cga _ hx).trans (map_zero _)
         rwa [z3 n (n + 1) k' rfl t (by omega) (by omega) hr, ModuleCat.comp_apply,
          ModuleCat.comp_apply, Iso.inv_hom_id_apply] at hx0) k hk_def.symm
      have hc : ∀ (a c : ℤ) (ha : a = n - 1) (hc : c = n) (u : Y.X c), Y.d (n - 1) n b =
        (eqToIso (cga Y.X hc)).hom u → Y.d a c ((eqToIso (cga Y.X ha)).inv b) =
         u := by rintro _ _ rfl rfl _ h; exact h
      have hb' : Y.d (n - 1) n b = (eqToIso (cga Y.X s)).hom ((q6 Y M k).proj z) := by
       have h1 : Y.d (n - 1) n b = πf n x := hb; rw [hπf n k t hk_def.symm s] at h1; exact h1
      obtain ⟨w, hwz, _⟩ := o k z ((eqToIso (cga Y.X v)).inv b) hzc (hc _ _ v s _ hb')
      refine ⟨(eqToIso (l (n - 1) (k + 1) (by omega) (by omega))).inv w, ?_⟩
      change Pd (n - 1) n _ = x
      rw [z3 (n - 1) n k (sub_add_cancel n 1) (by omega) t rfl (by omega), ModuleCat.comp_apply,
       ModuleCat.comp_apply, Iso.inv_hom_id_apply]
      exact (cga _ hwz).trans (Iso.hom_inv_id_apply (eqToIso (l n k t rfl)) x)
    · exact ⟨0, (map_zero _).trans (cga (· x) ((z5 n t).eq_of_src 0 (𝟙 _)))⟩
 have _ : QuasiIso (qaP X M) := qbq X M z4
 exact ⟨ι, P, πY ≫ qaP X M, inferInstance, fun n hn ↦ z5 n (by omega), fun _ ↦ rfl⟩

private lemma qah {k : Type u} [CRg k]
  {M N : Type u} [ACG M] [Module k M] [ACG N] [Module k N]
  (hM : Flat k M) (hN : Flat k N) : Flat k (M × N) :=
 qaL (i := LinearMap.inl k M N) (p := LinearMap.snd k M N) (fun _ _ h ↦ cga Prod.fst h)
  (fun y ↦ ⟨(0, y), rfl⟩)
  (by
   ext ⟨x, y⟩
   exact ⟨fun ⟨z, hz⟩ ↦ (cga Prod.snd hz).symm, fun hy ↦ ⟨x, pex rfl hy.symm⟩⟩)
  hM hN

private lemma qas {k : Type u} [CRg k] : ∀ {m : ℕ} {M : Fin m → Type u} [∀ i, ACG (M i)]
  [∀ i, Module k (M i)], (∀ i, Flat k (M i)) → Flat k (∀ i : Fin m, M i)
 | 0, M, _, _, _ => by
   have _ : Flat k PUnit.{u + 1} := inferInstance
   let e : (∀ i : Fin 0, M i) ≃ₗ[k] PUnit.{u + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ i ↦ Fin.elim0 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext (fun i ↦ Fin.elim0 i)
      right_inv := fun _ ↦ rfl }
   exact Flat.of_linearEquiv e
 | m + 1, M, _, _, hM => by
   have z : Flat k (∀ i : Fin m, M i.succ) := qas (fun i ↦ hM i.succ)
   have _ : Flat k (M 0 × (∀ i : Fin m, M i.succ)) := qah (hM 0) z
   let e : (∀ i : Fin (m + 1), M i) ≃ₗ[k] (M 0 × (∀ i : Fin m, M i.succ)) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cases p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ funext (fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)
      right_inv := fun _ ↦ rfl }
   exact Flat.of_linearEquiv e

private lemma qaA {A : Type u} [Ring A] (P : Type u) [ACG P] [Module A P] (y : MFn A P)
  (z : Projective A P) :
  ∃ (r : ℕ) (i : P →ₗ[A] (Fin r → A)) (p : (Fin r → A) →ₗ[A] P), p.comp i = LinearMap.id := by
 have _ := y; have _ := z; obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := P)
 let r := Fintype.card S; let eS : Fin r ≃ S := (Fintype.equivFin S).symm
 let p : (Fin r → A) →ₗ[A] P :=
  { toFun := fun f ↦ ∑ j : Fin r, f j • (eS j).1
    map_add' := fun f g ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun a f ↦ by
     simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
 have hp : Surjective p := fun x ↦ by
  have hx : x ∈ Submodule.span A (S : Set P) := hS ▸ mem_top
  refine Submodule.span_induction (p := fun w _ ↦ ∃ f : Fin r → A, p f = w) (fun s hs ↦ ?_)
   ⟨0, by simp [p]⟩
   (fun _ _ _ _ ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f + g, by rw [map_add, hf, hg]⟩)
   (fun a _ _ ⟨f, hf⟩ ↦ ⟨a • f, by rw [map_smul, hf]⟩) hx
  let j0 : Fin r := eS.symm ⟨s, hs⟩
  refine ⟨fun j ↦ if j = j0 then 1 else 0, ?_⟩
  change ∑ j : Fin r, (if j = j0 then (1 : A) else 0) • (eS j).1 = s; simp [j0]
 obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp; exact ⟨r, i, p, hi⟩

private lemma qbY {k : Type u} [CRg k]
  {A : Type u} [Ring A] [Algebra k A] (hA : Flat k A)
  (P Q : MCat A)
  (o : MFn A P) (p : Projective A P)
  (t : MFn A Q) (w : Projective A Q) :
  Flat k (P ⟶ Q) := by
 obtain ⟨r, iP, pP, hP⟩ := qaA P o p; obtain ⟨s, iQ, pQ, hQ⟩ := qaA Q t w
 let Fr : MCat A := of A (Fin r → A); let Fs : MCat A := of A (Fin s → A)
 have y : Flat k (Fin s → A) := qas (fun _ ↦ hA)
 have z : Flat k (Fin r → Fin s → A) := qas (fun _ ↦ y)
 let n : (Fr ⟶ Fs) ≃ₗ[k] (Fin r → Fin s → A) :=
  { toFun := fun f j ↦ f.hom (Pi.single j 1)
    invFun := fun g ↦ ofHom
     { toFun := fun v ↦ ∑ j : Fin r, v j • g j
       map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun a v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun f ↦ by
     apply mhx
     refine lme (fun v ↦ ?_)
     have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : A) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
     conv_rhs => rw [hv]
     simp only [map_sum, map_smul]; rfl
    right_inv := fun g ↦ by
     ext j m; change (∑ l : Fin r, (Pi.single j (1 : A) : Fin r → A) l • g l) m = g j m
     rw [Finset.sum_apply, sum_eq_single j (fun l _ hlj ↦ by simp [Pi.single_eq_of_ne hlj])
      (fun h ↦ False.elim (h (mem_univ j)))]
     simp [Pi.single_eq_same] }
 have _ : Flat k (Fr ⟶ Fs) := by
  have _ := z; exact Flat.of_linearEquiv n
 let e : (P ⟶ Q) →ₗ[k] (Fr ⟶ Fs) :=
  { toFun := fun f ↦ ofHom pP ≫ f ≫ ofHom iQ
    map_add' := fun _ _ ↦ by simp [add_comp, comp_add]
    map_smul' := fun r f ↦ mhx (lme (fun v ↦ by
     change iQ (r • f (pP v)) = r • iQ (f (pP v))
     rw [← algebraMap_smul A r, ← algebraMap_smul A r, map_smul])) }
 let i : (Fr ⟶ Fs) →ₗ[k] (P ⟶ Q) :=
  { toFun := fun g ↦ ofHom iP ≫ g ≫ ofHom pQ
    map_add' := fun _ _ ↦ by simp [add_comp, comp_add]
    map_smul' := fun r g ↦ mhx (lme (fun v ↦ by
     change pQ (r • g (iP v)) = r • pQ (g (iP v))
     rw [← algebraMap_smul A r, ← algebraMap_smul A r, map_smul])) }
 refine Flat.of_retract e i (lme (fun f ↦ ?_))
 have h1 : ofHom iP ≫ ofHom pP = 𝟙 P := mhx hP; have h2 : ofHom iQ ≫ ofHom pQ = 𝟙 Q := mhx hQ
 change ofHom iP ≫ (ofHom pP ≫ f ≫ ofHom iQ) ≫ ofHom pQ = f; simp only [assoc]
 rw [← assoc (ofHom iP), h1, id_comp, h2, comp_id]

private lemma qca {k : Type u} [CRg k]
  {A : Type u} [Ring A] [Algebra k A] (hA : Flat k A)
  (T : CCpx A) (a b : ℤ)
  (t : ∀ m : ℤ, m < a ∨ b < m → IsZero (T.X m))
  (y : ∀ m : ℤ, MFn A (T.X m) ∧ Projective A (T.X m))
  (n : ℤ) :
  Flat k (CochainComplex.HomComplex.Cochain T T n) := by
 let L : ℕ := (b - a + 1).toNat
 have l : Flat k (∀ j : Fin L, T.X (a + (j : ℤ)) ⟶ T.X (a + (j : ℤ) + n)) := qas
  (fun j ↦ qbY hA _ _ (y _).1 (y _).2 (y _).1 (y _).2)
 let e : CochainComplex.HomComplex.Cochain T T n ≃ₗ[k]
   (∀ j : Fin L, T.X (a + (j : ℤ)) ⟶ T.X (a + (j : ℤ) + n)) :=
  { toFun := fun z j ↦ z.v (a + (j : ℤ)) (a + (j : ℤ) + n) rfl
    invFun := fun g ↦ CochainComplex.HomComplex.Cochain.mk (fun p q hpq ↦
     if hp : a ≤ p ∧ p ≤ b then
      have hj : (p - a).toNat < L := by omega
      eqToHom (cga T.X (show p = a + (((p - a).toNat : ℤ)) from by omega)) ≫ g
       ⟨(p - a).toNat, hj⟩ ≫
       eqToHom (cga T.X (show a + (((p - a).toNat : ℤ)) + n = q from by omega))
     else 0)
    map_add' := fun z1 z2 ↦ funext (fun j ↦ CochainComplex.HomComplex.Cochain.add_v z1 z2 _ _
     rfl)
    map_smul' := fun r z ↦ funext (fun j ↦ CochainComplex.HomComplex.Cochain.smul_v r z _ _ rfl)
    left_inv := fun z ↦ by
     refine CochainComplex.HomComplex.Cochain.ext _ _ (fun p q hpq ↦ ?_)
     rw [CochainComplex.HomComplex.Cochain.mk_v]
     by_cases hp : a ≤ p ∧ p ≤ b
     · rw [dif_pos hp]
       set j : Fin L := ⟨(p - a).toNat, by omega⟩
       have d : a + (j.1 : ℤ) = p := by dsimp [j]; omega
       have h : a + (j.1 : ℤ) + n = q := by omega
       have w : ∀ (p' q' : ℤ) (c : p' = p) (f : q' = q) (s : p' + n = q'), eqToHom
         (cga T.X c.symm) ≫ z.v p' q' s ≫ eqToHom (cga T.X f) = z.v p q hpq := by
        rintro _ _ rfl rfl _; simp
       exact w _ _ d h rfl
     · rw [dif_neg hp]
       exact (t p (by omega)).eq_of_src _ _
    right_inv := fun g ↦ funext (fun ⟨j, hj⟩ ↦ by
     dsimp only; rw [CochainComplex.HomComplex.Cochain.mk_v]
     have hp : a ≤ a + (j : ℤ) ∧ a + (j : ℤ) ≤ b := by omega
     rw [dif_pos hp]; have o : (a + (j : ℤ) - a).toNat = j := by omega
     have w : ∀ (m : ℕ) (hm : m < L) (i : m = j), eqToHom
       (cga T.X (show a + (j : ℤ) = a + (m : ℤ) from by rw [i])) ≫ g ⟨m, hm⟩ ≫ eqToHom
        (cga T.X (show a + (m : ℤ) + n = a + (j : ℤ) + n from by rw [i])) =
       g ⟨j, hj⟩ := by
      rintro _ _ rfl; simp
     exact w _ _ o) }
 have _ := l; exact Flat.of_linearEquiv e

private lemma qal {k : Type u} [CRg k] (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B]
  [Algebra k B]
  [HDC A]
  (T : CCpx A) (a b : ℤ)
  (hA : Flat k A) (hab : a ≤ b)
  (y : ∀ n : ℤ, n < a ∨ b < n → IsZero (T.X n))
  (l : ∀ n : ℤ, MFn A (T.X n) ∧ Projective A (T.X n))
  (z3 : ∀ n : ℤ, n ≠ 0 → ∀ f : Q.obj T ⟶ (Q.obj T)⟦n⟧, f = 0)
  (eB : B ≃ₗ[k] End (Q.obj T)) :
  HFL k (b - a).toNat B := by
 let E : ℤ → Type u := fun n ↦ CochainComplex.HomComplex.Cochain T T n
 let d : ∀ n m : ℤ, E n →ₗ[k] E m := fun n m ↦ CochainComplex.HomComplex.δ_hom k T T n m
 have z5 : ∀ n m p : ℤ, (d m p).comp (d n m) = 0 := fun n m p ↦ lme
  (fun z ↦ CochainComplex.HomComplex.δ_δ n m p z)
 have z4 : ∀ n : ℤ, Flat k (E n) := qca hA T a b y l; let N : ℕ := (b - a).toNat
 have i : ∀ n : ℤ, n < -(N : ℤ) ∨ (N : ℤ) < n → Ssg (E n) := fun n hn ↦
  ⟨fun z1 z2 ↦ CochainComplex.HomComplex.Cochain.ext _ _ (fun p q hpq ↦ by
   by_cases hp : a ≤ p ∧ p ≤ b
   · exact (y q (by omega)).eq_of_tgt _ _
   · exact (y p (by omega)).eq_of_src _ _)⟩
 have _ : T.IsKProjective := qa6 T b (fun m hm ↦ y m (Or.inr hm)) (fun m ↦ (l m).2)
 have j : ∀ n : ℤ, n ≠ 0 → range (d (n - 1) n) = ker (d n (n + 1)) := by
  intro n hn; apply lAs
  · rintro _ ⟨w, rfl⟩
    exact CochainComplex.HomComplex.δ_δ (n - 1) n (n + 1) w
  · intro z hz
    have hzc : z ∈ CochainComplex.HomComplex.cocycle T T n :=
     (mem_iff (n := n) (m := n + 1) rfl z).mpr hz
    let c : cCY T T n := ⟨z, hzc⟩; let cls := CochainComplex.HomComplex.CohomologyClass.mk c
    let quot := HomotopyCategory.quotient (MCat A) (up ℤ)
    let fh := CochainComplex.HomComplex.CohomologyClass.toHom cls
    have z9 : Qh.map fh = 0 := by
     let eQ := quotientCompQhIso (MCat A)
     let eSh : Qh.obj ((quot.obj T)⟦n⟧) ≅ (Q.obj T)⟦n⟧ := (Qh.commShiftIso n).app (quot.obj T)
      ≪≫ (shiftFunctor _ n).mapIso (eQ.app T)
     let f1 : Q.obj T ⟶ Qh.obj (quot.obj T) := eQ.inv.app T
     let f2 : Qh.obj (quot.obj (T⟦n⟧)) ⟶ (Q.obj T)⟦n⟧ := Qh.map
      ((quot.commShiftIso n).hom.app T) ≫ eSh.hom
     have _ : IsIso f1 := (inferInstance : IsIso (eQ.inv.app T))
     have _ : IsIso f2 := inferInstance; have z0 : f1 ≫ Qh.map fh ≫ f2 = 0 := z3 n hn _
     have hz1 : Qh.map fh ≫ f2 = 0 := (cEp f1).mp (z0.trans (comp_zero (f := f1)).symm)
     exact (cMn f2).mp (hz1.trans (zero_comp (f := f2)).symm)
    have z8 := CochainComplex.IsKProjective.Qh_map_bijective (C := MCat A) T (quot.obj (T⟦n⟧))
    have za : (Qh (C := MCat A)).map fh = (Qh (C := MCat A)).map
      (0 : quot.obj T ⟶ quot.obj (T⟦n⟧)) :=
     z9.trans (Functor.map_zero _ _ _).symm
    exact (by
     have z7 : fh = 0 := z8.1 za
     have e : c ∈ CochainComplex.HomComplex.coboundaries T T n :=
      (CochainComplex.HomComplex.CohomologyClass.toHom_mk_eq_zero_iff c).mp z7
     rw [CochainComplex.HomComplex.mem_coboundaries_iff c (n - 1) (sub_add_cancel n 1)] at e
     obtain ⟨w, hw⟩ := e
     exact ⟨w, hw⟩)
 have hH0 : HFL k N (ker (d 0 1) ⧸ range (codRestrict (ker (d 0 1)) (d (-1) 0) (fun x ↦
    mem_ker.mpr (cga (fun f ↦ f x) (z5 (-1) 0 1))))) :=
  qc7 E d z5 z4 N N (fun n hn ↦ i n (Or.inl hn)) (fun n hn ↦ i n (Or.inr hn)) j
 let t : ker (d 0 1) →ₗ[k] End (Q.obj T) :=
  { toFun := fun z ↦
     let hz : z.1 ∈ CochainComplex.HomComplex.cocycle T T 0 :=
      (mem_iff (n := 0) (m := 1) (zero_add 1) z.1).mpr z.2
     Q.map ((cEq T T).symm ⟨z.1, hz⟩)
    map_add' := fun z1 z2 ↦ by
     let c1 : cCY T T 0 := ⟨z1.1, (mem_iff (n := 0) (m := 1) (zero_add 1) z1.1).mpr z1.2⟩
     let c2 : cCY T T 0 := ⟨z2.1, (mem_iff (n := 0) (m := 1) (zero_add 1) z2.1).mpr z2.2⟩
     exact (cga Q.map ((cEq T T).symm.map_add c1 c2)).trans Q.map_add
    map_smul' := fun r z ↦ by
     let cz : cCY T T 0 := ⟨z.1, (mem_iff (n := 0) (m := 1) (zero_add 1) z.1).mpr z.2⟩
     let z6 : cCY T T 0 :=
      ⟨(r • z).1, (mem_iff (n := 0) (m := 1) (zero_add 1) (r • z).1).mpr (r • z).2⟩
     have heq : (cEq T T).symm z6 = r • (cEq T T).symm cz := by
      apply (cEq T T).injective; have hl := (cEq T T).apply_symm_apply z6
      have hr := (cEq T T).apply_symm_apply cz
      refine sex (CochainComplex.HomComplex.Cochain.ext _ _ (fun p q hpq ↦ ?_))
      have hp : q = p := by omega
      cases hp
      have hl' := cga (fun c : cCY T T 0 ↦ c.1.v p p (add_zero p)) hl
      have hr' := cga (fun c : cCY T T 0 ↦ c.1.v p p (add_zero p)) hr
      let φ0 := (cEq T T).symm cz
      have h2 : ((cEq T T) (r • φ0)).1.v p p (add_zero p) = r • φ0.f p := by
       simp [cEq, CochainComplex.HomComplex.Cochain.ofHom]
      have h3 : φ0.f p = z.1.v p p (add_zero p) := by
       change ((cEq T T) φ0).1.v p p (add_zero p) = _; exact hr'
      have h1 : z6.1.v p p (add_zero p) = r • z.1.v p p (add_zero p) := rfl
      exact hl'.trans (h1.trans ((cga (r • ·) h3.symm).trans h2.symm))
     exact (cga Q.map heq).trans (Functor.Linear.map_smul ((cEq T T).symm cz) r) }
 let B0 := range (codRestrict (ker (d 0 1)) (d (-1) 0) (fun x ↦ mem_ker.mpr
  (cga (fun f ↦ f x) (z5 (-1) 0 1))))
 have o : B0 = ker t := by
  ext z; constructor
  · rintro ⟨w, rfl⟩
    rw [mem_ker]
    let φ := (cEq T T).symm
     ⟨d (-1) 0 w, (mem_iff (n := 0) (m := 1) (zero_add 1)
      _).mpr (CochainComplex.HomComplex.δ_δ (-1) 0 1 w)⟩
    have hφ : CochainComplex.HomComplex.Cochain.ofHom φ = CochainComplex.HomComplex.δ (-1) 0 w :=
     cga Subtype.val ((cEq T T).apply_symm_apply _)
    have hH : Homotopy φ 0 := (CochainComplex.HomComplex.Cochain.equivHomotopy φ 0).symm
      ⟨w, by rw [CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]; exact hφ⟩
    exact (Q_map_eq_of_homotopy (C := MCat A) hH).trans (Functor.map_zero Q _ _)
  · intro hz
    let φ := (cEq T T).symm ⟨z.1, (mem_iff (n := 0) (m := 1) (zero_add 1) z.1).mpr z.2⟩
    have hQφ : Q.map φ = Q.map 0 := (show Q.map φ = 0 from mem_ker.mp hz).trans
      (Functor.map_zero Q _ _).symm
    obtain ⟨H⟩ := qaj hQφ
    obtain ⟨w, hw⟩ := CochainComplex.HomComplex.Cochain.equivHomotopy φ 0 H
    rw [CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero] at hw
    have hφz : CochainComplex.HomComplex.Cochain.ofHom φ = z.1 := cga Subtype.val
      ((cEq T T).apply_symm_apply _)
    exact ⟨w, sex (hw.symm.trans hφz)⟩
 have s : Surjective t := fun g ↦ by
  obtain ⟨φ, rfl⟩ := qt T T g; let c := cEq T T φ
  have hc : c.1 ∈ ker (d 0 1) := CochainComplex.HomComplex.Cocycle.δ_eq_zero c 1
  refine ⟨⟨c.1, hc⟩, ?_⟩
  dsimp only [t]; exact cga Q.map ((cEq T T).symm_apply_apply φ)
 let eH0 : (ker (d 0 1) ⧸ B0) ≃ₗ[k] End (Q.obj T) := (Submodule.quotEquivOfEq B0 (ker t) o).trans
  (LinearMap.quotKerEquivOfSurjective t s)
 exact qat (eH0.trans eB.symm) hH0

theorem tiltingComplex_hasFlatDimLE {k : Type u} [CommRing k]
    (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ)
    (hA : Module.Flat k A) (hT : IsTiltingComplex A T a b)
    (hB : Nonempty (B ≃ₗ[k] End (Q.obj T))) :
    HasFlatDimLE k (b - a).toNat B :=
 qal A B T a b hA hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hB.some

private noncomputable def qaE {k : Type u} [CRg k]
  {A : Type u} [Ring A] [Algebra k A]
  [HDC A]
  (M : Type u) [ACG M] [Module A M] [Module k M] [IST k A M] :
  (M →ₗ[A] M) ≃ₗ[k] End ((sFun A 0).obj (of A M)) :=
 LinearEquiv.ofBijective
  { toFun := fun g ↦ (sFun A 0).map (ofHom g)
    map_add' := fun _ _ ↦ (sFun A 0).map_add
    map_smul' := fun r g ↦ by
     let S0 := sFun A 0; rw [RingHom.id_apply, ← Functor.Linear.map_smul (F := S0) (ofHom g) r]
     exact cga S0.map (mhx (lme fun x ↦ (algebraMap_smul A r (g x)).symm)) }
  ⟨fun _ _ h ↦ lme fun m ↦ cga (fun f : of A M ⟶ _ ↦ f m) ((sFun A 0).map_injective h),
   fun f ↦ ⟨((sFun A 0).preimage f).hom, (sFun A 0).map_preimage f⟩⟩

private noncomputable def qaF {A : Type u} [Ring A]
  {P1 P0 : Type u} [ACG P1] [Module A P1] [ACG P0] [Module A P0]
  (ι : P1 →ₗ[A] P0) : CCpx A where
 X n := if n = -1 then of A P1 else if n = 0 then of A P0 else of A (PEmpty.{u + 1} →₀ A)
 d n m := if hn : n = -1 then if hm : m = 0 then eqToHom (if_pos hn) ≫ ofHom ι ≫
    eqToHom (by rw [if_neg (by omega), if_pos hm])
  else 0 else 0
 shape n m h := by
  by_cases hn : n = -1
  · rw [dif_pos hn, dif_neg (show m ≠ 0 from fun hm ↦ h (show n + 1 = m by omega))]
  · rw [dif_neg hn]
 d_comp_d' n m _ _ _ := by
  by_cases hn : n = -1
  · by_cases hm : m = 0
    · rw [dif_pos hn, dif_pos hm, dif_neg (by omega), comp_zero]
    · rw [dif_pos hn, dif_neg hm, zero_comp]
  · rw [dif_neg hn, zero_comp]

private lemma qbk {A : Type u} [Ring A]
  {P1 P0 T : Type u} [ACG P1] [Module A P1] [ACG P0] [Module A P0]
  [ACG T] [Module A T] {ι : P1 →ₗ[A] P0} {π : P0 →ₗ[A] T}
  (l : Projective A P1) (k : Projective A P0)
  (hι : Injective ι) (hπ : Surjective π)
  (t : range ι = ker π) :
  let C := qaF ι
  (∀ n : ℤ, n < -1 ∨ 0 < n → IsZero (C.X n)) ∧ C.IsKProjective ∧ ∃ q : C ⟶ q7 (of A T) 0,
   QuasiIso q := by
 intro C
 have v : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (C.X n) := fun n h1 h0 ↦ by
  have z : C.X n = of A (PEmpty.{u + 1} →₀ A) := by
   dsimp [C, qaF]; rw [if_neg h1, if_neg h0]
  rw [z, IsZero.iff_id_eq_zero]; exact mhx (Finsupp.lhom_ext' fun i ↦ PEmpty.elim i)
 have s : ∀ n : ℤ, n < -1 ∨ 0 < n → IsZero (C.X n) := fun n _ ↦ v n (by omega) (by omega)
 have o : ∀ n : ℤ, Projective A (C.X n) := fun n ↦ by
  rcases eq_or_ne n (-1) with rfl | h1
  · exact l
  · rcases eq_or_ne n 0 with rfl | h0
    · exact k
    · have z : C.X n = of A (PEmpty.{u + 1} →₀ A) := by
       dsimp [C, qaF]; rw [if_neg h1, if_neg h0]
      exact z ▸ Projective.of_free
 let q : C ⟶ q7 (of A T) 0 := qak (ofHom π)
  (mhx (lme fun x ↦ show π (ι x) = 0 from mem_ker.mp (t ▸ ⟨x, rfl⟩)))
 refine ⟨s, qa6 C 0 (fun n hn ↦ s n (Or.inr hn)) o, q, ?_⟩
 rw [qv]; let eT := sObX 0 (of A T)
 refine ⟨fun n y _ ↦ ?_, fun n x hx ⟨w, hw⟩ ↦ ?_⟩
 · rcases eq_or_ne n 0 with rfl | hn0
   · obtain ⟨x0, p⟩ := hπ (eT.hom y)
     exact ⟨x0, 0, rfl, by
      rw [map_zero, add_zero]; exact (cga eT.inv p).trans (eT.hom_inv_id_apply y)⟩
   · refine ⟨0, 0, map_zero _, ?_⟩
     rw [map_zero, map_zero, add_zero]; have r := (sZrX 0 (of A T) n hn0).eq_of_src 0 (𝟙 _)
     exact cga (fun g ↦ g y) r
 · rcases eq_or_ne n (-1) with rfl | hn1
   · exact ⟨0, (map_zero _).trans (hι (show ι x = ι 0 from hx.trans (map_zero ι).symm)).symm⟩
   · rcases eq_or_ne n 0 with rfl | hn0
     · have m : (q7 (of A T) 0).d (0 - 1) 0 = 0 := (sZrX 0 _ (0 - 1) (by omega)).eq_of_src _ _
       have hπx : π x = 0 := by
        simpa using cga eT.hom (show eT.inv (π x) = 0 from (m ▸ hw).symm)
       obtain ⟨u, rfl⟩ : x ∈ range ι := t.symm ▸ hπx; exact ⟨u, rfl⟩
     · exact ⟨0, (map_zero _).trans (cga (· x) ((v n hn1 hn0).eq_of_src 0 (𝟙 _)))⟩

private lemma qau {k : Type u} [CRg k] (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B]
  [Algebra k B]
  [HDC A]
  (T : Type u) [ACG T] [Module A T] [Module k T] [IST k A T]
  (hA : Flat k A) (hT : IsOneTiltingModule A T) (eB : B ≃ₗ[k] (T →ₗ[A] T)) :
  HFL k 1 B := by
 obtain ⟨⟨P1, a1, m1, P0, a0, m0, ι, π, m, v, l, t, hι, hπ, r⟩, horth, _⟩ := hT
 let _ := a1; let _ := m1; let _ := a0; let _ := m0; let C := qaF ι
 obtain ⟨o, _, q, hq⟩ := qbk v t hι hπ r; have _ := hq
 let y : Q.obj C ≅ (sFun A 0).obj (of A T) := asIso (Q.map q) ≪≫ ((sIso A 0).app (of A T)).symm
 have s : ∀ n : ℤ, MFn A (C.X n) ∧ Projective A (C.X n) := fun n ↦ by
  rcases eq_or_ne n (-1) with rfl | h1
  · exact ⟨m, v⟩
  · rcases eq_or_ne n 0 with rfl | h0
    · exact ⟨l, t⟩
    · have p : C.X n = of A (PEmpty.{u + 1} →₀ A) := by
       dsimp [C, qaF]; rw [if_neg h1, if_neg h0]
      rw [p]; exact ⟨inferInstance, Projective.of_free⟩
 have z : ∀ n : ℤ, n ≠ 0 → ∀ f : Q.obj C ⟶ (Q.obj C)⟦n⟧, f = 0 := fun n hn f ↦ by
  rw [← cEp y.inv, ← cMn (y.hom⟦n⟧'), comp_zero, zero_comp, assoc]; exact horth n hn _
 let w : End ((sFun A 0).obj (of A T)) ≃ₗ[k] End (Q.obj C) :=
  { toFun := fun g ↦ y.hom ≫ g ≫ y.inv, invFun := fun g ↦ y.inv ≫ g ≫ y.hom
    left_inv := fun g ↦ by simp, right_inv := fun g ↦ by simp
    map_add' := fun _ _ ↦ by rw [add_comp, comp_add]
    map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, Linear.smul_comp, Linear.comp_smul] }
 exact qal A B C (-1) 0 hA (by omega) o s z (eB.trans ((qaE T).trans w))

private def ql {A : Type u} [Ring A] (F : CCpx A) : Prop := ∃ (a b : ℤ) (r : ℤ → ℕ), a ≤ b ∧
  (∀ n : ℤ, n < a ∨ b < n → IsZero (F.X n)) ∧
  (∀ n : ℤ, NEm ((F.X n : Type u) ≃ₗ[A] (Fin (r n) → A)))

private lemma qaN {A : Type u} [Ring A]
  {F : CCpx A} (hF : ql F) (n : ℤ) :
  MFn A (F.X n) ∧ Projective A (F.X n) := by
 obtain ⟨_, _, r, _, _, he⟩ := hF; let e := (he n).some
 exact ⟨Module.Finite.equiv e.symm, Projective.of_equiv e.symm⟩

private lemma qbH {A : Type u} [Ring A]
  {F : CCpx A} (hF : ql F) :
  F.IsKProjective := by
 have z := qaN hF; obtain ⟨_, b, _, _, hb, _⟩ := hF
 exact qa6 F b (fun n hn ↦ hb n (Or.inr hn)) (fun n ↦ (z n).2)

private lemma qbx {A : Type u} [Ring A] [HDC A]
  {F : CCpx A} (hF : ql F) :
  qw (Q.obj F) := by
 have z := qaN hF; obtain ⟨a, b, _, _, hb, _⟩ := hF
 exact fun {ι} _ Y c hc f ↦ qbw F a b hb (fun n ↦ (z n).1) (fun n ↦ (z n).2) Y c hc f

private lemma qby {A : Type u} [Ring A] (m : ℕ) (d : ℤ) : ql (q7 (of A (Fin m → A)) d) := by
 let rm : ℤ → ℕ := fun n ↦ if n = d then m else 0
 refine ⟨d, d, rm, le_rfl, fun n hn ↦ sZrX d _ n (by omega), fun n ↦ ?_⟩
 by_cases hn : n = d
 · subst hn
   have z : rm n = m := if_pos rfl; rw [z]; exact ⟨(sObX n (of A (Fin m → A))).toLinearEquiv⟩
 · have z : rm n = 0 := if_neg hn
   rw [z]; have hz := sZrX d (of A (Fin m → A)) n hn
   have _ : Ssg ((q7 (of A (Fin m → A)) d).X n) :=
    ⟨fun x y ↦ (cga (fun g ↦ g x) (hz.eq_of_src (𝟙 _) 0)).trans
     (cga (fun g ↦ g y) (hz.eq_of_src (𝟙 _) 0)).symm⟩
   exact ⟨
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm
      left_inv := fun _ ↦ elim _ _
      right_inv := fun f ↦ funext (fun i ↦ Fin.elim0 i) }⟩

private lemma qbI {A : Type u} [Ring A]
  {F : CCpx A} (hF : ql F) (s : ℤ) :
  ql (F⟦s⟧) := by
 obtain ⟨a, b, r, hab, hb, he⟩ := hF
 exact ⟨a - s, b - s, fun n ↦ r (n + s), by omega,
  fun n hn ↦ hb (n + s) (by omega), fun n ↦ he (n + s)⟩

private def qbb {A : Type u} [Ring A] (r1 r2 : ℕ) : ((Fin r1 → A) × (Fin r2 → A)) ≃ₗ[A]
  (Fin (r1 + r2) → A) where
 toFun p k := if h : k.1 < r1 then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - r1, by omega⟩
 invFun f := (fun i ↦ f ⟨i.1, by omega⟩, fun j ↦ f ⟨r1 + j.1, by omega⟩)
 map_add' p q := funext (fun k ↦ by by_cases h : k.1 < r1 <;> simp [h])
 map_smul' a p := funext (fun k ↦ by by_cases h : k.1 < r1 <;> simp [h])
 left_inv p := pex (funext (fun i ↦ dif_pos i.2)) (funext (fun j ↦ by
  dsimp only; rw [dif_neg (show ¬ r1 + j.1 < r1 from by omega)]
  exact cga p.2 (Fin.ext (Nat.add_sub_cancel_left r1 j.1))))
 right_inv f := funext (fun k ↦ by
  dsimp only
  by_cases h : k.1 < r1
  · rw [dif_pos h]
  · rw [dif_neg h]
    exact cga f (Fin.ext (show r1 + (k.1 - r1) = k.1 from Nat.add_sub_of_le (Nat.le_of_not_lt h))))

private noncomputable def qb2 {A : Type u} [Ring A]
  {F G : CCpx A} (φ : F ⟶ G) (n : ℤ) :
  ↥((mCne φ).X n) ≃ₗ[A] (↥(F.X (n + 1)) × ↥(G.X n)) where
 toFun x := (((mappingCone.fst φ).1.v n (n + 1) rfl).hom x,
  ((mappingCone.snd φ).v n n (add_zero n)).hom x)
 invFun p := ((mappingCone.inl φ).v (n + 1) n (by omega)).hom p.1 + ((mappingCone.inr φ).f n).hom
  p.2
 map_add' x y := pex (map_add _ x y) (map_add _ x y)
 map_smul' a x := pex (map_smul _ a x) (map_smul _ a x)
 left_inv x := cga (fun g ↦ g x) (mappingCone.id_X φ n (n + 1) rfl)
 right_inv := fun ⟨u, v⟩ ↦ by
  have s := cga (fun g ↦ g u) (mappingCone.inl_v_fst_v φ (n + 1) n rfl)
  have t := cga (fun g ↦ g u) (mappingCone.inl_v_snd_v φ (n + 1) n (by omega))
  have w := cga (fun g ↦ g v) (mappingCone.inr_f_fst_v φ n (n + 1) rfl)
  have z := cga (fun g ↦ g v) (mappingCone.inr_f_snd_v φ n)
  refine pex ?_ ?_
  · change ((mappingCone.fst φ).1.v n (n + 1) rfl).hom _ = u
    rw [map_add]; exact (ca2 (· + ·) s w).trans (add_zero u)
  · change ((mappingCone.snd φ).v n n (add_zero n)).hom _ = v
    rw [map_add]; exact (ca2 (· + ·) t z).trans (zero_add v)

private lemma qbZ {A : Type u} [Ring A]
  {F G : CCpx A} (φ : F ⟶ G)
  (hF : ql F) (hG : ql G) :
  ql (mCne φ) := by
 obtain ⟨a1, b1, r1, s, v, y⟩ := hF; obtain ⟨a2, b2, r2, t, w, z⟩ := hG
 refine ⟨min (a1 - 1) a2, max (b1 - 1) b2, fun n ↦ r1 (n + 1) + r2 n, by omega,
  fun n hn ↦ (mappingCone.isZero_X_iff φ n).mpr ⟨v (n + 1) (by omega), w n (by omega)⟩,
  fun n ↦ ⟨((qb2 φ n).trans
   (LinearEquiv.prodCongr (y (n + 1)).some (z n).some)).trans (qbb _ _)⟩⟩

private noncomputable def qbr {A : Type u} [Ring A] (F G : CCpx A) : CCpx A where
 X n := of A (↥(F.X n) × ↥(G.X n))
 d n m := ofHom (LinearMap.prodMap (F.d n m).hom (G.d n m).hom)
 shape n m h := by
  apply mhx
  refine lme (fun ⟨x, y⟩ ↦ pex ?_ ?_)
  · change F.d n m x = 0; rw [F.shape n m h]; rfl
  · change G.d n m y = 0; rw [G.shape n m h]; rfl
 d_comp_d' n m p _ _ := by
  apply mhx
  refine lme (fun ⟨x, y⟩ ↦ pex (cga (fun g ↦ g x) (F.d_comp_d n m p))
   (cga (fun g ↦ g y) (G.d_comp_d n m p)))

private noncomputable def qP {A : Type u} [Ring A] (F G : CCpx A) : F ⟶ qbr F G where
 f n := ofHom (LinearMap.inl A ↥(F.X n) ↥(G.X n))
 comm' n m _ := mhx (lme (fun _ ↦ pex rfl (show (G.d n m).hom 0 = 0 from map_zero _)))

private noncomputable def qaG {A : Type u} [Ring A] (F G : CCpx A) : G ⟶ qbr F G where
 f n := ofHom (LinearMap.inr A ↥(F.X n) ↥(G.X n))
 comm' n m _ := mhx (lme (fun _ ↦ pex (show (F.d n m).hom 0 = 0 from map_zero _) rfl))

private noncomputable def qa2 {A : Type u} [Ring A] (F G : CCpx A) : qbr F G ⟶ F where
 f n := ofHom (LinearMap.fst A ↥(F.X n) ↥(G.X n))
 comm' _ _ _ := rfl

private noncomputable def qav {A : Type u} [Ring A] (F G : CCpx A) : qbr F G ⟶ G where
 f n := ofHom (LinearMap.snd A ↥(F.X n) ↥(G.X n))
 comm' _ _ _ := rfl

private lemma qc4 {A : Type u} [Ring A]
  {F G : CCpx A}
  (hF : ql F) (hG : ql G) :
  ql (qbr F G) := by
 obtain ⟨a1, b1, r1, r, t, w⟩ := hF; obtain ⟨a2, b2, r2, s, v, z⟩ := hG
 refine ⟨min a1 a2, max b1 b2, fun n ↦ r1 n + r2 n, by omega, fun n hn ↦ ?_,
  fun n ↦ ⟨(LinearEquiv.prodCongr (w n).some (z n).some).trans (qbb _ _)⟩⟩
 rw [IsZero.iff_id_eq_zero]; apply mhx
 refine lme (fun ⟨x, y⟩ ↦ pex (cga (fun g ↦ g x) ((t n (by omega)).eq_of_src (𝟙 _) 0))
  (cga (fun g ↦ g y) ((v n (by omega)).eq_of_src (𝟙 _) 0)))

private lemma qbh {A : Type u} [Ring A]
  {K L M : CCpx A} (f : K ⟶ L) (g : L ⟶ M) (k : f ≫ g = 0)
  (t : ∀ n : ℤ, Injective (f.f n))
  (p : ∀ n : ℤ, Surjective (g.f n))
  (o : ∀ (n : ℤ) (y : L.X n), g.f n y = 0 → ∃ x : K.X n, f.f n x = y) :
  (ShortComplex.mk f g k).ShortExact where
 mono_f := HomologicalComplex.mono_of_mono_f f (fun n ↦ (mmi _).mpr (t n))
 epi_g := HomologicalComplex.epi_of_epi_f g (fun n ↦ (ModuleCat.epi_iff_surjective _).mpr (p n))
 exact := ShortComplex.exact_of_f_is_kernel _ (Fork.IsLimit.mk _ (fun s ↦
   let w : ∀ (n : ℤ) (z : s.pt.X n), K.X n := fun n z ↦
    (o n (s.ι.f n z) (cga (fun h ↦ h z) (cgh s.condition n))).choose
   have v : ∀ (n : ℤ) (z : s.pt.X n), f.f n (w n z) = s.ι.f n z := fun n z ↦
    (o n (s.ι.f n z) (cga (fun h ↦ h z) (cgh s.condition n))).choose_spec
   { f := fun n ↦ ofHom
      { toFun := w n
        map_add' := fun x y ↦ t n (by rw [map_add, v, v, v, map_add])
        map_smul' := fun r x ↦ t n (by
         rw [RingHom.id_apply, map_smul, v, v, map_smul]) }
     comm' := fun n m _ ↦ mhx (lme (fun z ↦ t m (by
      change f.f m (K.d n m (w n z)) = f.f m (w m (s.pt.d n m z)); rw [v]
      have i := cga (fun h ↦ h (w n z)) (f.comm n m)
      have j := cga (fun h ↦ h z) (s.ι.comm n m); change (K.d n m ≫ f.f m) (w n z) = _
      rw [← i]; change L.d n m (f.f n (w n z)) = _; rw [v]
      exact j))) })
  (fun s ↦ che _ _ (fun n ↦ mhx (lme (fun z ↦ (o n (s.ι.f n z) (cga (fun h ↦ h z)
    (cgh s.condition n))).choose_spec))))
  (fun s l hl ↦ che _ _ (fun n ↦ mhx (lme (fun z ↦ t n ((cga (fun h ↦ h z) (cgh hl n)).trans
    ((o n (s.ι.f n z) (cga (fun h ↦ h z) (cgh s.condition n))).choose_spec).symm))))))

private lemma qQ {A : Type u} [Ring A] {K : CCpx A}
  {M : MCat A} {n : ℤ} (π : K.X n ⟶ M) (h : K.d (n - 1) n ≫ π = 0) :
  (qak π h).f n = π ≫ (sObX n M).inv := by
 change (if hn : n = n then _ else 0) = _
 rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]

private lemma qam {A : Type u} [Ring A] {K : CCpx A}
  {M : MCat A} {n : ℤ} (ι : M ⟶ K.X n) (h : ι ≫ K.d n (n + 1) = 0) :
  (qbo ι h).f n = (sObX n M).hom ≫ ι := by
 change (if hn : n = n then _ else 0) = _
 rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]

private lemma qc5 {A : Type u} [Ring A] [HDC A] (Z : CCpx A) : IsZero (Q.obj Z) ↔ ∀ n : ℤ, IsZero
  (Z.homology n) := by
 let Z0 : CCpx A := q7 (of A PUnit.{u + 1}) 0
 have w : ∀ m, IsZero (Z0.X m) := fun m ↦ if hm : m = 0 then by
   subst hm; rw [IsZero.iff_id_eq_zero]; refine mhx (lme fun _ ↦ ((cii
     (sObX 0 (of A PUnit.{u + 1})).hom).mp inferInstance).1
     (elim _ _))
  else sZrX 0 _ m hm
 have z : IsZero (Q.obj Z0) := Q.map_isZero (by
  rw [IsZero.iff_id_eq_zero]; exact che _ _ fun m ↦ (w m).eq_of_src _ _)
 refine ⟨fun hz n ↦ (qg Z n).mpr fun x hx ↦ ((qv (0 : Z ⟶ Z0)).mp
    ((isIso_Q_map_iff_quasiIso (C := MCat A) (0 : Z ⟶ Z0)).mp
     ⟨0, hz.eq_of_src _ _, z.eq_of_src _ _⟩)).2 n x hx ⟨0, map_zero _⟩,
  fun v ↦ ?_⟩
 have _ : QuasiIso (0 : Z ⟶ Z0) := (qv _).mpr ⟨fun m y _ ↦ ⟨0, 0, map_zero _, by
   simpa using cga (fun g ↦ g y) ((w m).eq_of_src 0 (𝟙 _))⟩,
  fun n x hx _ ↦ (qg Z n).mp (v n) x hx⟩
 exact IsZero.of_iso z (asIso (Q.map (0 : Z ⟶ Z0)))

private noncomputable def qc6 {A : Type u} [Ring A] (L : CCpx A) (Sub : ∀ n : ℤ, Sbm A ↥(L.X n))
  (hd : ∀ (n m : ℤ) (x : Sub n), L.d n m x.1 ∈ Sub m) : CCpx A where
 X n := of A (Sub n)
 d n m := ofHom (codRestrict (Sub m) ((L.d n m).hom.comp (Sub n).subtype) (hd n m))
 shape n m h := mhx (lme fun x ↦ sex (by change L.d n m x.1 = 0; rw [L.shape n m h]; rfl))
 d_comp_d' n m p _ _ := mhx (lme fun x ↦ sex (cga (fun g ↦ g x.1) (L.d_comp_d n m p)))

private lemma qbJ {A : Type u} [Ring A] [HDC A] (P : ObjP (DCat A)) [P.IsTriangulated]
  (z : ∀ {X Y}, (X ≅ Y) → P X → P Y) :
  ∀ (m : ℕ) (a : ℤ) (K : CCpx A), (∀ n : ℤ, n < a ∨ a + (m : ℤ) < n → IsZero (K.X n)) →
   (∀ n : ℤ, a ≤ n → n ≤ a + (m : ℤ) → P (Q.obj (q7 (K.X n) n))) →
   P (Q.obj K)
  := fun m ↦ Nat.rec (fun a K hb hK ↦ by
   rw [Nat.zero_eq] at hb
   let φ : K ⟶ q7 (K.X a) a := qak (𝟙 _)
    ((hb (a - 1) (by omega)).eq_of_src _ _)
   have _ : ∀ n, IsIso (φ.f n) := fun n ↦ if hn : n = a then by
     subst hn; rw [qQ, id_comp]; infer_instance
    else ⟨0, (hb n (by omega)).eq_of_src _ _, (sZrX a _ n hn).eq_of_src _ _⟩
   have _ : IsIso φ := hIC φ; exact z (Q.mapIso (asIso φ)).symm (hK a le_rfl (by omega))
   ) (fun m ih_bg a K hb hK ↦ by
   let Sub : ∀ n : ℤ, Sbm A ↥(K.X n) := fun n ↦ if a < n then ⊤ else ⊥
   let K' := qc6 K Sub fun n m x ↦ by
    by_cases hm : a < m
    · simp only [Sub, if_pos hm, mem_top]
    · by_cases t : n + 1 = m
      · have hx : x.1 = 0 := by simpa [Sub, show ¬a < n by omega] using x.2
        rw [hx, map_zero]; exact szm _
      · rw [K.shape n m t]; exact szm _
   let f : K' ⟶ K := { f := fun n ↦ ofHom (Sub n).subtype, comm' := fun _ _ _ ↦ rfl }
   let g : K ⟶ q7 (K.X a) a := qak (𝟙 _)
    ((hb (a - 1) (by omega)).eq_of_src _ _)
   let eS := sObX a (K.X a)
   have s : f ≫ g = 0 := che _ _ fun n ↦ if hn : n = a then by
     subst hn; refine mhx (lme fun x ↦ ?_)
     have hx : x.1 = 0 := by simpa [Sub] using x.2
     change g.f n x.1 = 0; rw [hx, map_zero]
    else (sZrX a _ n hn).eq_of_tgt _ _
   have hS := qbh f g s (fun _ ↦ Subtype.val_injective) (fun n y ↦ if hn : n = a then by
      subst hn; exact ⟨eS.hom y, by dsimp [g]; rw [qQ, id_comp]; simp [eS]⟩
     else ⟨0, (map_zero _).trans
      (cga (fun u ↦ u y) ((sZrX a (K.X a) n hn).eq_of_src 0 (𝟙 _)))⟩)
    (fun n x hx ↦ if w : a < n then ⟨⟨x, by simp [Sub, w]⟩, rfl⟩ else if hn : n = a then by
      subst hn; dsimp [g] at hx; rw [qQ, id_comp] at hx
      exact ⟨0, by simpa [eS] using (cga eS.hom hx).symm⟩
     else ⟨0, cga (fun u ↦ u x) ((hb n (by omega)).eq_of_src 0 (𝟙 _))⟩)
   have v : P (Q.obj K') := ih_bg (a + 1) K' (fun n hn ↦ by
     rw [IsZero.iff_id_eq_zero]; refine mhx (lme fun x ↦ sex ?_)
     by_cases w : a < n
     · exact cga (fun u ↦ u x.1) ((hb n (by omega)).eq_of_src (𝟙 _) 0)
     · have hx := x.2; simp only [Sub, if_neg w, mem_bot] at hx; exact hx)
    (fun n hn1 hn2 ↦ by
     let eN : K'.X n ≅ K.X n :=
      ((LinearEquiv.ofEq _ _ (if_pos (show a < n by omega))).trans
       Submodule.topEquiv).toModuleIso
     exact z (Q.mapIso ((single _ (.up ℤ) n).mapIso eN.symm))
      (hK n (by omega) (by push_cast at hn2 ⊢; omega)))
   obtain ⟨Y, hY, ⟨eY⟩⟩ := P.ext_of_isTriangulatedClosed₂' _ (tMD hS) v (hK a le_rfl (by omega))
   exact z eY.symm hY) m

private lemma qK {A : Type u} [Ring A] [HDC A]
  {X : DCat A} {K : CCpx A}
  (e : Q.obj K ≅ X) (n : ℤ) :
  IsZero ((hFn A n).obj X) ↔ IsZero (K.homology n) := by
 let e1 : (hFn A n).obj (Q.obj K) ≅ K.homology
   n := (homologyFunctorFactors (MCat A) n).app K
 let e2 : (hFn A n).obj X ≅ K.homology n := (hFn A n).mapIso e.symm ≪≫ e1
 exact ⟨fun h ↦ IsZero.of_iso h e2.symm, fun h ↦ IsZero.of_iso h e2⟩

private lemma qb6 {R : Type u} [Ring R] [HDC R] (Y : DCat R) (n : ℤ) : IsZero
  ((homologyFunctor _ n).obj Y) ↔ ∀ f : (sFun R 0).obj (of R R) ⟶ Y⟦n⟧, f = 0 := by
 let L := Q.objPreimage Y; let l : Q.obj L ≅ Y := Q.objObjPreimageIso Y; let P0 := q7 (of R R) 0
 have _ : P0.IsKProjective := qbG (of R R) 0; let e0 := (sIso R 0).app (of R R)
 let e1 : Q.obj (L⟦n⟧) ≅ Y⟦n⟧ := (Q.commShiftIso n).app L ≪≫ (shiftFunctor _ n).mapIso l
 let t := sObX 0 (of R R)
 have k : IsZero (L.homology n) ↔ ∀ x : (L⟦n⟧).X 0, (L⟦n⟧).d 0 1 x = 0 → ∃ b : (L⟦n⟧).X (-1),
   (L⟦n⟧).d (-1) 0 b = x := by
  rw [qg]
  have hd : ∀ (a c a' c' : ℤ) (ha : a = a') (hc : c = c') (z : L.X a), L.d a c z = eqToHom
    (cga L.X hc.symm) (L.d a' c' (eqToHom (cga L.X ha) z)) :=
   by rintro _ _ _ _ rfl rfl _; simp
  have hu : ∀ {M : Type u} [ACG M] (v : M), (n.negOnePow : ℤ) • (n.negOnePow : ℤ) • v =
    v := fun v ↦ by
   rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
  have o : ∀ {a b : ℤ} (e : a = b) (z : L.X a), eqToHom (cga L.X e.symm) (eqToHom (cga L.X e) z)
    = z := by rintro _ _ rfl _; rfl
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have i : (n.negOnePow : ℤ) • L.d (0 + n) (1 + n) x = 0 := hx
    have h0 : L.d (0 + n) (1 + n) x = 0 := by
     simpa only [hu, smul_zero] using cga ((n.negOnePow : ℤ) • ·) i
    rw [hd (0 + n) (1 + n) n (n + 1) (zero_add n) (add_comm 1 n) x] at h0
    obtain ⟨b, hb⟩ := h (eqToHom (cga L.X (zero_add n)) x) (by
     have h1 := cga (eqToHom (cga L.X (add_comm 1 n))) h0
     rwa [o (add_comm 1 n).symm, map_zero] at h1)
    have s : n - 1 = -1 + n := by omega
    refine ⟨(n.negOnePow : ℤ) • eqToHom (cga L.X s) b, ?_⟩
    change (n.negOnePow : ℤ) • L.d (-1 + n) (0 + n) _ = x
    rw [map_zsmul, hu, hd (-1 + n) (0 + n) (n - 1) n s.symm (zero_add n), o s,
     hb]; exact o (zero_add n) x
  · obtain ⟨b, hb⟩ := h (eqToHom (cga L.X (zero_add n).symm) y) (by
     change (n.negOnePow : ℤ) • L.d (0 + n) (1 + n) _ = 0
     rw [hd (0 + n) (1 + n) n (n + 1) (zero_add n) (add_comm 1 n), o (zero_add n).symm, hy,
      map_zero, smul_zero])
    have s : -1 + n = n - 1 := by omega
    refine ⟨(n.negOnePow : ℤ) • eqToHom (cga L.X s) b, ?_⟩
    have m : (n.negOnePow : ℤ) • L.d (-1 + n) (0 + n) b = eqToHom (cga L.X (zero_add n).symm)
      y := hb
    rw [hd (-1 + n) (0 + n) (n - 1) n s (zero_add n) b] at m
    rw [map_zsmul]; have h2 := cga (eqToHom (cga L.X (zero_add n))) m
    rwa [map_zsmul, o (zero_add n).symm, o (zero_add n).symm] at h2
 rw [qK l n, k]
 refine ⟨fun h f ↦ ?_, fun h x hx ↦ ?_⟩
 · obtain ⟨φ, hφ⟩ := qt P0 (L⟦n⟧) (e0.inv ≫ f ≫ e1.inv)
   obtain ⟨b, hb⟩ := h (φ.f 0 (t.inv 1)) (by
    have hc := φ.comm 0 1; rw [(sZrX 0 _ 1 (by omega)).eq_of_tgt (P0.d 0 1) 0, zero_comp] at hc
    exact cga (fun u ↦ u (t.inv 1)) hc)
   let hf : ∀ p q : ℤ, P0.X p ⟶ (L⟦n⟧).X q := fun p q ↦
    if hp : p = 0 then if hq : q = -1 then eqToHom (cga P0.X hp) ≫ t.hom ≫
     ofHom (toSpanSingleton R _ b) ≫ eqToHom (cga (L⟦n⟧).X hq.symm)
    else 0 else 0
   have hH : Homotopy φ 0 :=
    { hom := hf
      zero := fun p q hpq ↦ by
       dsimp only [hf]; split_ifs with hp hq
       · exact False.elim (hpq (show q + 1 = p by omega))
       · rfl
       · rfl
      comm := fun p ↦ by
       rw [dNext_eq hf (show (up ℤ).Rel p (p + 1) from rfl), prevD_eq hf
        (show (up ℤ).Rel (p - 1) p from sub_add_cancel p 1)]
       rcases eq_or_ne p 0 with rfl | hp
       · dsimp only [hf]; rw [dif_neg (by omega), comp_zero, zero_add, dif_pos rfl, dif_pos
          (by omega), eqToHom_refl, id_comp]
         refine mhx (lme fun z ↦ ?_)
         have hz : z = t.hom z • t.inv 1 := ((cii t.hom).mp inferInstance).1 (by simp)
         conv_lhs => rw [hz]
         rw [map_smul]; change t.hom z • _ =
          (eqToHom (cga (L⟦n⟧).X (show (-1 : ℤ) = 0 - 1 by omega)) ≫ (L⟦n⟧).d (0 - 1)
           0) (t.hom z • b) + 0
         rw [add_zero, map_smul]; congr 1
         exact (fun q (hq : q = -1) ↦ by
           subst hq; rw [eqToHom_refl, id_comp]; exact hb.symm) (0 - 1) (by omega)
       · exact (sZrX 0 _ p hp).eq_of_src _ _ }
   have j : Q.map φ = 0 := by simpa using Q_map_eq_of_homotopy (C := MCat R) hH
   have h0 : e0.inv ≫ f ≫ e1.inv = 0 := hφ.symm.trans j
   exact (cEp e0.inv).mp ((cMn e1.inv).mp (by rw [comp_zero, zero_comp, assoc]; exact h0))
 · have hα0 : ofHom (toSpanSingleton R _ x) ≫ (L⟦n⟧).d 0 (0 + 1) = 0 := mhx (lme fun r ↦ by
     change (L⟦n⟧).d 0 1 (r • x) = 0; rw [map_smul, hx, smul_zero])
   let α : P0 ⟶ L⟦n⟧ := qbo (ofHom (toSpanSingleton R _ x)) hα0
   obtain ⟨H⟩ := qaj (f := α) (g := 0) (by
    have h0 : (e0.hom ≫ Q.map α) ≫ e1.hom = 0 := by simpa only [assoc] using h _
    have hz : (e0.hom ≫ Q.map (0 : P0 ⟶ L⟦n⟧)) ≫ e1.hom = 0 :=
     (cga (fun w ↦ (e0.hom ≫ w) ≫ e1.hom) (Q.map_zero P0 (L⟦n⟧))).trans
      ((cga (· ≫ e1.hom) comp_zero).trans zero_comp)
    exact (cEp e0.hom).mp ((cMn e1.hom).mp (h0.trans hz.symm)))
   have hc := H.comm 0
   rw [dNext_eq H.hom (show (up ℤ).Rel 0 1 from rfl), prevD_eq H.hom
    (show (up ℤ).Rel (-1) 0 from neg_add_cancel 1),
    (sZrX 0 _ 1 (by omega)).eq_of_tgt (P0.d 0 1) 0, zero_comp, zero_add,
    zero_f, add_zero] at hc
   exact ⟨H.hom 0 (-1) (t.inv 1), (cga (fun g ↦ g (t.inv 1)) hc).symm.trans
    ((cga (fun g ↦ g (t.inv 1)) (qam (K := L⟦n⟧) (n := 0) (ofHom (toSpanSingleton R _ x))
     hα0)).trans
     (by change t.hom (t.inv 1) • x = x; rw [Iso.inv_hom_id_apply, one_smul]))⟩

private noncomputable def qW {A : Type u} [Ring A] {J : Type u} [DqE J] (K : J → CCpx A) (s : ℤ) :
  q9 (fun j ↦ (K j)⟦s⟧) ≅ (q9 K)⟦s⟧ := by
 let f : q9 (fun j ↦ (K j)⟦s⟧) ⟶ (q9 K)⟦s⟧ := qo
  fun j ↦ (q0 K j)⟦s⟧'
 have _ : ∀ m, IsIso (f.f m) := fun m ↦ (cii _).mpr (by
  have h : ∀ u : (q9 fun j ↦ (K j)⟦s⟧).X m, (f.f m).hom u = u := fun u ↦ @dId J
   (fun j ↦ ↥(((K j)⟦s⟧).X m)) _ _ (fun z ↦ (f.f m).hom z = z) u (map_zero _)
    fun j a _ _ _ ih ↦ (map_add _ _ _).trans (ca2 (· + ·)
     (cga (fun g ↦ g a) (cgh (qb (K := fun i ↦ (K i)⟦s⟧) (fun i ↦ (q0 K i)⟦s⟧') j) m)) ih)
  exact ⟨fun u v e ↦ (h u).symm.trans (e.trans (h v)), fun y ↦ ⟨y, h y⟩⟩)
 have _ : IsIso f := hIC f; exact asIso f

private noncomputable def qa8 {A : Type u} [Ring A] {J : Type u} [DqE J]
  {K L : J → CCpx A} (e : ∀ j, K j ≅ L j) :
  q9 K ≅ q9 L where
 hom := qo fun j ↦ (e j).hom ≫ q0 L j
 inv := qo fun j ↦ (e j).inv ≫ q0 K j
 hom_inv_id := by
  have h : ∀ j, q0 K j ≫ qo (fun i ↦ (e i).hom ≫ q0 L i) ≫ qo (fun i ↦ (e i).inv ≫ q0 K i) = q0 K
    j := fun j ↦
   by rw [← assoc, qb, assoc, qb, hom_inv_id_assoc]
  exact che _ _ fun m ↦ mhx (dLH fun j ↦ lme fun x ↦ by
    have := cga (fun g ↦ g x) (cgh (h j) m)
    exact this)
 inv_hom_id := by
  have h : ∀ j, q0 L j ≫ qo (fun i ↦ (e i).inv ≫ q0 K i) ≫ qo (fun i ↦ (e i).hom ≫ q0 L i) = q0 L
    j := fun j ↦
   by rw [← assoc, qb, assoc, qb, inv_hom_id_assoc]
  exact che _ _ fun m ↦ mhx (dLH fun j ↦ lme fun x ↦ by
    have := cga (fun g ↦ g x) (cgh (h j) m)
    exact this)

private lemma qbQ {A : Type u} [Ring A] [HDC A] (P : ObjP (DCat A)) (z0 : P.IsTriangulated)
  (l : ∀ X Y : DCat A, ∀ (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → P Y → P X)
  (hPA : P ((sFun A 0).obj (of A A)))
  {F : CCpx A} (hF : ql F) :
  P (Q.obj F) := by
 have _ := z0
 have w : ∀ {X Y}, (X ≅ Y) → P X → P Y := fun e hX ↦ l _ _ e.inv e.hom e.inv_hom_id hX
 have h : ∀ (T : Triangle (DCat A)), T ∈ distTriang _ → P T.obj₁ → P T.obj₃ → P T.obj₂ :=
   fun T hT h1 h3 ↦ by
  obtain ⟨Y, hY, ⟨e⟩⟩ := P.ext_of_isTriangulatedClosed₂' T hT h1 h3; exact w e.symm hY
 have p : ∀ d : ℤ, P (Q.obj (q7 (of A A) d)) := by
  intro d; have h1 : P (((sFun A 0).obj (of A A))⟦-d⟧) := P.le_shift (-d) _ hPA
  let e1 : ((sFun A 0).obj (of A A))⟦-d⟧ ≅ (sFun A d).obj (of A A) :=
   ((singleFunctors (MCat A)).shiftIso (-d) d 0 (by omega)).app _
  let e2 : (sFun A d).obj (of A A) ≅ Q.obj (q7 (of A A) d) := (sIso A d).app (of A A)
  exact w (e1 ≪≫ e2) h1
 have k : ∀ (m : ℕ) (d : ℤ), P (Q.obj (q7 (of A (Fin m → A)) d)) := by
  intro m d
  induction m with
  | zero =>
    have hz : IsZero (Q.obj (q7 (of A (Fin 0 → A)) d)) := by
     rw [IsZero.iff_id_eq_zero, ← Q.map_id, ← Q.map_zero]; congr 1; apply che; intro n
     by_cases hn : n = d
     · subst hn
       apply mhx; refine lme (fun x ↦ ?_)
       let eS := sObX n (of A (Fin 0 → A)); apply (mmi eS.hom).mp inferInstance
       exact funext (fun i ↦ Fin.elim0 i)
     · exact (sZrX d _ n hn).eq_of_src _ _
    obtain ⟨Z0, z1⟩ := (inferInstance : P.ContainsZero).exists_zero; exact w (z1.1.iso hz) z1.2
  | succ m ih =>
    let inl : of A A ⟶ of A (Fin (m + 1) → A) := ofHom
      { toFun := fun a ↦ Fin.cases a (fun _ ↦ 0)
        map_add' := fun _ _ ↦ funext (fun i ↦ Fin.cases rfl (fun _ ↦ (add_zero 0).symm) i)
        map_smul' := fun r _ ↦ funext (fun i ↦ Fin.cases rfl (fun _ ↦ (smul_zero r).symm) i) }
    let snd : of A (Fin (m + 1) → A) ⟶ of A (Fin m → A) := ofHom
      { toFun := fun f i ↦ f i.succ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let t := (single _ (.up ℤ) d).map inl; let s := (single _ (.up ℤ) d).map snd
    have o : t ≫ s = 0 := by
     rw [← Functor.map_comp]; have h0 : inl ≫ snd = 0 := mhx (lme (fun _ ↦ rfl))
     rw [h0, Functor.map_zero]
    have c : (ShortComplex.mk t s o).ShortExact := qbh t s o (fun n x y hxy ↦ by
       by_cases hn : n = d
       · subst hn
         let e1 := sObX n (of A A); let v := sObX n (of A (Fin (m + 1) → A))
         apply (mmi e1.hom).mp inferInstance
         have h0 := congr_fun (cga (fun z ↦ v.hom z) hxy) 0
         simpa [t, e1, v, inl, single_map_f_self] using h0
       · have hz := sZrX d (of A A) n hn
         exact (cga (fun g ↦ g x) (hz.eq_of_src (𝟙 _) 0)).trans
          (cga (fun g ↦ g y) (hz.eq_of_src (𝟙 _) 0)).symm)
      (fun n y ↦ by
       by_cases hn : n = d
       · subst hn
         let v := sObX n (of A (Fin (m + 1) → A)); let em := sObX n (of A (Fin m → A))
         refine ⟨v.inv (Fin.cases 0 (em.hom y)), ?_⟩
         apply (mmi em.hom).mp inferInstance; ext j; simp [s, v, em, snd, single_map_f_self]
       · have hz := sZrX d (of A (Fin m → A)) n hn
         exact ⟨0, by rw [map_zero]; exact cga (fun g ↦ g y) (hz.eq_of_src 0 (𝟙 _))⟩)
      (fun n y hy ↦ by
       by_cases hn : n = d
       · subst hn
         let e1 := sObX n (of A A); let v := sObX n (of A (Fin (m + 1) → A))
         let em := sObX n (of A (Fin m → A))
         refine ⟨e1.inv (v.hom y 0), ?_⟩
         apply (mmi v.hom).mp inferInstance; ext i
         refine Fin.cases ?_ (fun j ↦ ?_) i
         · simp [t, e1, v, inl, single_map_f_self]
         · have hj := congr_fun (cga (fun z ↦ em.hom z) hy) j
           have hfs : s.f n = v.hom ≫ snd ≫ em.inv := single_map_f_self (.up ℤ) n snd
           have hfi : t.f n = e1.hom ≫ inl ≫ v.inv := single_map_f_self (.up ℤ) n inl
           have hj' : v.hom y j.succ = 0 := by
            have h1 : em.hom (s.f n y) = 0 := by rw [hy, map_zero]
            rw [hfs] at h1; have h2 : snd (v.hom y) = 0 := by simpa using h1
            exact congr_fun h2 j
           have h1 : v.hom (t.f n (e1.inv (v.hom y 0))) j.succ = 0 := by
            rw [hfi]; simp [inl]
           exact h1.trans hj'.symm
       · exact ⟨0, by
          rw [map_zero]
          exact cga (fun g ↦ g y) ((sZrX d (of A (Fin (m + 1) → A)) n
            hn).eq_of_src 0 (𝟙 _))⟩)
    exact h _ (tMD c) (p d) ih
 obtain ⟨a, b, r, _, hb, he⟩ := hF
 exact qbJ P w (b - a).toNat a F (fun n hn ↦ hb n (by omega))
  fun n _ _ ↦ w (Q.mapIso ((single _ (.up ℤ) n).mapIso (he n).some.symm.toModuleIso)) (k (r n) n)

private def qO {A : Type u} [Ring A] [HDC A] (Z : DCat A) : Prop := ∀ {ι : Type u} [DqE ι]
 (M : ι → MCat A) (d : ℤ) (f : Z ⟶ Q.obj (q9 (fun i ↦ q7 (M i) d))), ∃ (S : Fst ι)
  (g : ∀ i : ι, Z ⟶ Q.obj (q7 (M i) d)), f = ∑ i ∈ S, g i ≫ Q.map (q0 (fun j ↦ q7 (M j) d) i)

private lemma qbK {A : Type u} [Ring A] [HDC A]
  {Z : DCat A} (hZ : qw Z) :
  qO Z :=
 fun {ι} _ M d f ↦ hZ _ _ (qh (fun i : ι ↦ q7 (M i) d)) f

private lemma qcf {A : Type u} [Ring A] [HDC A]
  {Z : DCat A} (hZ : qO Z) (s : ℤ) :
  qO (Z⟦s⟧) := fun {ι} _ M d f ↦ by
 let K : ι → CCpx A := fun i ↦ q7 (M i) d
 let K' : ι → CCpx A := fun i ↦ q7 (M i) (d + s)
 let y : ∀ i, K' i ≅ (K i)⟦-s⟧ := fun i ↦
  (((CochainComplex.singleFunctors (MCat A)).shiftIso (-s) (d + s) d (by omega)).app (M i)).symm
 let eD : Q.obj (q9 K') ≅ (Q.obj (q9 K))⟦-s⟧ := Q.mapIso (qa8 y ≪≫ qW K (-s)) ≪≫
  (Q.commShiftIso (-s)).app _
 let z := shiftEquiv (DCat A) s
 have _ : z.functor.Additive := (inferInstance : (shiftFunctor (DCat A) s).Additive)
 obtain ⟨S, g, hg⟩ := hZ M (d + s) (z.unitIso.hom.app Z ≫ f⟦-s⟧' ≫ eD.inv)
 refine ⟨S, fun i ↦ z.counitIso.inv.app (Z⟦s⟧) ≫
  (z.unitIso.inv.app Z ≫ g i ≫ Q.map (y i).hom ≫ (Q.commShiftIso (-s)).hom.app (K i))⟦s⟧' ≫
  z.counitIso.hom.app (Q.obj (K i)), ?_⟩
 have h1 : z.inverse.map f = z.unitIso.inv.app Z ≫ (∑ i ∈ S, g i ≫ Q.map (q0 K' i)) ≫ eD.hom :=
  (z.unitIso.inv_hom_id_app_assoc Z (f⟦-s⟧')).symm.trans ((cga (z.unitIso.inv.app Z ≫ ·)
    ((assoc (z.unitIso.hom.app Z) (f⟦-s⟧' ≫ eD.inv) eD.hom).trans
     (cga (z.unitIso.hom.app Z ≫ ·) ((assoc (f⟦-s⟧') eD.inv eD.hom).trans
       ((cga (f⟦-s⟧' ≫ ·) eD.inv_hom_id).trans (comp_id _))))).symm).trans
    (cga (fun w ↦ z.unitIso.inv.app Z ≫ w ≫ eD.hom) hg))
 have hl : z.counitIso.inv.app (z.functor.obj Z) ≫ z.functor.map (z.inverse.map f) ≫
   z.counitIso.hom.app (Q.obj (q9 K)) = f :=
  (cga (z.counitIso.inv.app (z.functor.obj Z) ≫ ·)
   (z.counitIso.hom.naturality f)).trans (z.counitIso.inv_hom_id_app_assoc _ f)
 have h2 : f = z.counitIso.inv.app (z.functor.obj Z) ≫ z.functor.map
   (z.unitIso.inv.app Z ≫ (∑ i ∈ S, g i ≫ Q.map (q0 K' i)) ≫ eD.hom) ≫
   z.counitIso.hom.app (Q.obj (q9 K)) :=
  hl.symm.trans (cga (fun w ↦ z.counitIso.inv.app (z.functor.obj Z) ≫ z.functor.map w ≫
   z.counitIso.hom.app (Q.obj (q9 K))) h1)
 have n : z.counitIso.inv.app (z.functor.obj Z) ≫ z.functor.map
   (z.unitIso.inv.app Z ≫ (∑ i ∈ S, g i ≫ Q.map (q0 K' i)) ≫ eD.hom) ≫
   z.counitIso.hom.app (Q.obj (q9 K)) =
   ∑ i ∈ S, z.counitIso.inv.app (z.functor.obj Z) ≫ z.functor.map
    (z.unitIso.inv.app Z ≫ (g i ≫ Q.map (q0 K' i)) ≫ eD.hom) ≫
    z.counitIso.hom.app (Q.obj (q9 K)) := by
  let cI := z.counitIso.inv.app (z.functor.obj Z); let cH := z.counitIso.hom.app (Q.obj (q9 K))
  let uI := z.unitIso.inv.app Z
  have r : z.functor.map (uI ≫ (∑ i ∈ S, g i ≫ Q.map (q0 K' i)) ≫ eD.hom) = ∑ i ∈ S,
    z.functor.map (uI ≫ (g i ≫ Q.map (q0 K' i)) ≫ eD.hom) :=
   (cga z.functor.map ((cga (uI ≫ ·) (sum_comp S _ eD.hom)).trans
    (comp_sum S uI _))).trans (z.functor.map_sum _ S)
  exact (cga (cI ≫ ·) ((cga (· ≫ cH) r).trans (sum_comp S _ cH))).trans (comp_sum S cI _)
 rw [n] at h2
 refine h2.trans (sum_congr rfl fun i _ ↦ ?_)
 have o : q0 K' i ≫ (qa8 y ≪≫ qW K (-s)).hom = (y i).hom ≫ (q0 K i)⟦-s⟧' := by
  dsimp only [qa8, qW, Iso.trans_hom, asIso_hom]; rw [← assoc, qb, assoc, qb]
 have hi : Q.map (q0 K' i) ≫ eD.hom = Q.map (y i).hom ≫ (Q.commShiftIso (-s)).hom.app (K i) ≫
   (Q.map (q0 K i))⟦-s⟧' := by
  change Q.map (q0 K' i) ≫ (Q.map (qa8 y ≪≫ qW K (-s)).hom ≫ (Q.commShiftIso (-s)).hom.app
    (q9 K)) = _
  rw [← assoc, ← Q.map_comp, o, Q.map_comp, assoc, Functor.commShiftIso_hom_naturality]
 let αi := z.unitIso.inv.app Z ≫ g i ≫ Q.map (y i).hom ≫ (Q.commShiftIso (-s)).hom.app (K i)
 have t : z.unitIso.inv.app Z ≫ (g i ≫ Q.map (q0 K' i)) ≫ eD.hom = αi ≫ (Q.map (q0 K i))⟦-s⟧' :=
   by
  have p : (g i ≫ Q.map (q0 K' i)) ≫ eD.hom = g i ≫ (Q.map (y i).hom ≫
    (Q.commShiftIso (-s)).hom.app (K i) ≫ (Q.map (q0 K i))⟦-s⟧') :=
   (assoc _ _ _).trans (cga (g i ≫ ·) hi)
  exact (cga (z.unitIso.inv.app Z ≫ ·) p).trans (by dsimp only [αi]; simp only [assoc])
 have v : z.functor.map ((Q.map (q0 K i))⟦-s⟧') ≫ z.counitIso.hom.app (Q.obj (q9 K)) =
   z.counitIso.hom.app (Q.obj (K i)) ≫ Q.map (q0 K i) :=
  z.counitIso.hom.naturality (Q.map (q0 K i))
 exact (cga (fun w ↦ z.counitIso.inv.app (z.functor.obj Z) ≫ z.functor.map w ≫ z.counitIso.hom.app
   (Q.obj (q9 K))) t).trans
  ((cga (z.counitIso.inv.app (z.functor.obj Z) ≫ ·)
   ((cga (· ≫ z.counitIso.hom.app (Q.obj (q9 K))) (z.functor.map_comp αi _)).trans
    ((assoc _ _ _).trans (cga (z.functor.map αi ≫ ·) v)))).trans
   ((cga (z.counitIso.inv.app (z.functor.obj Z) ≫ ·)
    (assoc (z.functor.map αi) (z.counitIso.hom.app (Q.obj (K i))) (Q.map (q0 K i))).symm).trans
    (assoc (z.counitIso.inv.app (z.functor.obj Z)) _ (Q.map (q0 K i))).symm))

private lemma qcb {A : Type u} [Ring A] [HDC A] (T : Triangle (DCat A)) (hT : T ∈ distTriang _)
  (h₂ : qO T.obj₂) (h3 : qO T.obj₃) :
  qO T.obj₁ := by
 intro ι _ M d f; let K : ι → CCpx A := fun i ↦ q7 (M i) d
 have p := iRD _ hT; let u : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
 obtain ⟨S3, g3, k⟩ := qcf h3 (-1) M d (u ≫ f)
 let z : {i : ι // i ∉ S3} → CCpx A :=
  fun j ↦ q7 (M j.1) d
 let πout : q9 K ⟶ q9 z :=
  qo (fun i ↦ if hi : i ∈ S3 then 0 else q0 z ⟨i, hi⟩)
 let ιout : q9 z ⟶ q9 K := qo (fun j ↦ q0 K j.1)
 have m : u ≫ (f ≫ Q.map πout) = 0 := by
  rw [← assoc, k, sum_comp]
  refine sum_eq_zero (fun i hi ↦ ?_)
  rw [assoc, ← Q.map_comp, show q0 K i ≫ πout = 0 from (qb _ i).trans (dif_pos hi), Q.map_zero,
   comp_zero]
 obtain ⟨ψ, hψ⟩ := yE2 _ p (f ≫ Q.map πout) m
 obtain ⟨S2, g2, e⟩ := h₂ (fun j : {i : ι // i ∉ S3} ↦ M j.1) d ψ
 let y : ∀ i : ι, q9 K ⟶ K i := fun i ↦
  qo (fun j ↦ if h : j = i then eqToHom (by rw [h]) else 0)
 have t : (∑ i ∈ S3, y i ≫ q0 K i) + πout ≫ ιout = 𝟙 (q9 K) := by
  have r : ∀ j : ι, q0 K j ≫ ((∑ i ∈ S3, y i ≫ q0 K i) + πout ≫ ιout) = q0 K j := by
   intro j; rw [comp_add, comp_sum, ← assoc, qb]
   by_cases hj : j ∈ S3
   · rw [dif_pos hj, zero_comp, add_zero, sum_eq_single j (fun i _ hij ↦ by
       rw [← assoc, qb, dif_neg (Ne.symm hij), zero_comp])
      (fun h ↦ False.elim (h hj)),
      ← assoc, qb, dif_pos rfl, eqToHom_refl, id_comp]
   · rw [dif_neg hj, qb, sum_eq_zero (fun i hi ↦ by
      have l : j ≠ i := fun h ↦ hj (h ▸ hi)
      rw [← assoc, qb, dif_neg l, zero_comp]), zero_add]
  exact che _ _ (fun n ↦ mhx (dLH (fun j ↦ lme (fun x ↦ cga (fun g ↦ g x) (cgh (r j) n)))))
 let o : Fst ι := S2.image Subtype.val
 have s : Disjoint S3 o := Finset.disjoint_left.mpr (fun i hi h2 ↦ by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2; exact j.2 hi)
 refine ⟨S3 ∪ o, fun i ↦ if hi : i ∈ S3 then f ≫ Q.map (y i) else T.mor₁ ≫ g2 ⟨i, hi⟩, ?_⟩
 rw [Finset.sum_union s]
 have v : ∑ i ∈ S3, (if hi : i ∈ S3 then f ≫ Q.map (y i)
    else T.mor₁ ≫ g2 ⟨i, hi⟩) ≫ Q.map (q0 K i) =
   f ≫ Q.map (∑ i ∈ S3, y i ≫ q0 K i) := by
  rw [Functor.map_sum, comp_sum]
  refine sum_congr rfl (fun i hi ↦ ?_)
  rw [dif_pos hi, assoc, ← Q.map_comp]
 have w : ∑ i ∈ o, (if hi : i ∈ S3 then f ≫ Q.map (y i)
    else T.mor₁ ≫ g2 ⟨i, hi⟩) ≫ Q.map (q0 K i) =
   f ≫ Q.map (πout ≫ ιout) := by
  have hψ' : f ≫ Q.map πout = T.mor₁ ≫ ψ := hψ
  rw [Q.map_comp, ← assoc, hψ', e, comp_sum, sum_comp]; dsimp [o]
  rw [Finset.sum_image (fun a _ b _ h ↦ sex h)]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [dif_neg j.2]
  have c : Q.map (q0 z j) ≫ Q.map ιout = Q.map (q0 K j.1) := by
   rw [← Q.map_comp, qb]
  have h1 : (T.mor₁ ≫ g2 j ≫ Q.map (q0 z j)) ≫ Q.map ιout = (T.mor₁ ≫ g2 j) ≫ Q.map (q0 K j.1) :=
    by
   rw [assoc, assoc, c, ← assoc]
  exact h1.symm
 rw [v, w, ← comp_add, ← Q.map_add, t, Q.map_id, comp_id]

private lemma qb3 {A : Type u} [Ring A] [HDC A] (a0 : ℤ) (R : CCpx A) (ι₀ : Type u)
  (z4 : ∀ n : ℤ, n ≠ a0 → IsZero (R.X n))
  (t : (R.X a0 : Type u) →ₗ[A] (ι₀ →₀ A))
  (z0 : (ι₀ →₀ A) →ₗ[A] (R.X a0 : Type u)) (hri : z0.comp t = LinearMap.id)
  {Z : DCat A} (hZ : qO Z)
  (α : Z ⟶ Q.obj R) :
  ∃ (F : CCpx A) (β : Z ⟶ Q.obj F) (φ : Q.obj F ⟶ Q.obj R), ql F ∧ β ≫ φ = α := by
 open scoped Classical in
 let K : ι₀ → CCpx A :=
  fun _ ↦ q7 (of A A) a0
 let s := sObX a0 (of A A)
 let w : R.X a0 ⟶ (q9 K).X a0 := ofHom
  { toFun := fun x ↦ (t x).sum (fun i a ↦ DFinsupp.single i (s.inv a))
    map_add' := fun x y ↦ by
     rw [map_add, Finsupp.sum_add_index' (fun _ ↦ by rw [map_zero, single_zero])
      (fun _ _ _ ↦ by rw [map_add, single_add])]
    map_smul' := fun r x ↦ by
     rw [RingHom.id_apply, map_smul, Finsupp.sum_smul_index'
      (fun _ ↦ by rw [map_zero, single_zero]), Finsupp.smul_sum]
     refine sum_congr rfl (fun i _ ↦ ?_)
     dsimp only
     rw [LinearMap.map_smul s.inv.hom, single_smul] }
 let k : R ⟶ q9 K :=
  { f := fun n ↦ if hn : n = a0 then eqToHom (cga R.X hn) ≫ w ≫ eqToHom (cga (q9 K).X hn.symm)
     else 0
    comm' := fun n m hnm ↦ by
     change n + 1 = m at hnm; subst hnm
     by_cases hn : n = a0
     · have hz : IsZero ((q9 K).X (n + 1)) := by
        rw [IsZero.iff_id_eq_zero]
        refine mhx (dLH (fun _ ↦ lme (fun _ ↦ dfe (fun j ↦ ?_))))
        have z6 := sZrX a0 (of A A) (n + 1) (by omega)
        exact @elim ↥((K j).X (n + 1))
         ⟨fun u v ↦ (cga (fun g ↦ g u) (z6.eq_of_src (𝟙 _) 0)).trans
          (cga (fun g ↦ g v) (z6.eq_of_src (𝟙 _) 0)).symm⟩ _ _
       exact hz.eq_of_tgt _ _
     · exact (z4 n hn).eq_of_src _ _ }
 let z : q9 K ⟶ R := qo
  (fun i ↦ qbo (ofHom (z0.comp (fls i))) ((z4 (a0 + 1) (by omega)).eq_of_tgt _ _))
 have d : k ≫ z = 𝟙 R := by
  apply che; intro n
  by_cases hn : n = a0
  · subst hn
    have hfI : k.f n = w := by
     change (if hn : n = n then _ else 0) = w
     rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]
    change (k.f n ≫ z.f n) = 𝟙 _; rw [hfI]; apply mhx; refine lme (fun x ↦ ?_)
    let l := (z.f n).hom
    have e : l (w x) = ∑ i ∈ (t x).support, l
      (DFinsupp.single (β := fun j ↦ ↥((K j).X n)) i (s.inv (t x i))) :=
     map_sum l (fun i ↦ DFinsupp.single (β := fun j ↦ ↥((K j).X n)) i (s.inv (t x i)))
      (t x).support
    change l (w x) = x; rw [e]
    have z3 : ∀ i ∈ (t x).support, (z.f n).hom
      (DFinsupp.single (β := fun j ↦ ↥((K j).X n)) i (s.inv (t x i))) =
      z0 (Finsupp.single i (t x i)) := fun i _ ↦ by
     change ((q0 K i ≫ z).f n).hom (s.inv (t x i)) = _; rw [qb]
     have hf0 : (qbo (ofHom (z0.comp (fls i))) ((z4 (n + 1) (by omega)).eq_of_tgt _ _)).f n =
       s.hom ≫ ofHom (z0.comp (fls i)) := by
      change (if hn : n = n then _ else 0) = _
      rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]
     rw [hf0]; change z0 (Finsupp.single i (s.hom (s.inv (t x i)))) = _
     rw [Iso.inv_hom_id_apply]
    rw [sum_congr rfl z3, ← map_sum, show ∑ i ∈ (t x).support,
     Finsupp.single i (t x i) = t x from Finsupp.sum_single (t x)]
    exact cga (fun g ↦ g x) hri
  · exact (z4 n hn).eq_of_src _ _
 obtain ⟨S, g, hg⟩ := hZ (fun _ : ι₀ ↦ of A A) a0 (α ≫ Q.map k); let rS : ℕ := Fintype.card S
 let eS : Fin rS ≃ S := (Fintype.equivFin S).symm; let F := q7 (of A (Fin rS → A)) a0
 let c := sObX a0 (of A (Fin rS → A))
 let z2 : ∀ j : Fin rS, K (eS j).1 ⟶ F := fun j ↦ qbo
  (ofHom (LinearMap.single A (fun _ : Fin rS ↦ A) j) ≫ c.inv)
   ((sZrX a0 _ (a0 + 1) (by omega)).eq_of_tgt _ _)
 let z1 : ∀ j : Fin rS, F ⟶ K (eS j).1 := fun j ↦ qak (c.hom ≫ ofHom (LinearMap.proj j))
  ((sZrX a0 _ (a0 - 1) (by omega)).eq_of_src _ _)
 have b : ∀ j1 j2 : Fin rS, z2 j1 ≫ z1 j2 = if j1 = j2 then 𝟙 _ else 0 := fun j1 j2 ↦ by
  apply che; intro n
  by_cases hn : n = a0
  · subst hn
    have hin : (z2 j1).f n = s.hom ≫ ofHom (LinearMap.single A (fun _ : Fin rS ↦ A) j1) ≫ c.inv
      := by
     change (if hn : n = n then _ else 0) = _
     rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]
    have hpr : (z1 j2).f n = (c.hom ≫ ofHom (LinearMap.proj j2)) ≫ s.inv := by
     change (if hn : n = n then _ else 0) = _
     rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]
    change (z2 j1).f n ≫ (z1 j2).f n = _; rw [hin, hpr]; apply mhx; refine lme (fun x ↦ ?_)
    by_cases z5 : j1 = j2
    · subst z5; rw [if_pos rfl]
      change s.inv ((LinearMap.proj (R := A) (φ := fun _ : Fin rS ↦ A) j1) (c.hom (c.inv
       (Pi.single j1 (s.hom x))))) = x
      rw [Iso.inv_hom_id_apply, LinearMap.proj_apply, Pi.single_eq_same, Iso.hom_inv_id_apply]
    · rw [if_neg z5]
      change s.inv ((LinearMap.proj (R := A) (φ := fun _ : Fin rS ↦ A) j2) (c.hom (c.inv
       (Pi.single j1 (s.hom x))))) = 0
      rw [Iso.inv_hom_id_apply, LinearMap.proj_apply, Pi.single_eq_of_ne (Ne.symm z5), map_zero]
  · exact (sZrX a0 _ n hn).eq_of_src _ _
 let β : Z ⟶ Q.obj F := ∑ j : Fin rS, g (eS j).1 ≫ Q.map (z2 j)
 let φ : F ⟶ R := ∑ j : Fin rS, z1 j ≫ q0 K (eS j).1 ≫ z
 refine ⟨F, β, Q.map φ, qby rS a0, ?_⟩
 have hβφ : β ≫ Q.map φ = ∑ j : Fin rS, g (eS j).1 ≫ Q.map (q0 K (eS j).1) ≫ Q.map z := by
  dsimp only [β, φ]; rw [sum_comp]
  refine sum_congr rfl (fun j1 _ ↦ ?_)
  rw [Functor.map_sum, comp_sum, sum_eq_single j1 (fun j2 _ hj ↦ by
    have p : z2 j1 ≫ (z1 j2 ≫ q0 K (eS j2).1 ≫ z) = 0 := by
     rw [← assoc, (b j1 j2).trans (if_neg (Ne.symm hj)), zero_comp]
    rw [assoc, ← Q.map_comp, p, Q.map_zero, comp_zero])
   (fun h ↦ False.elim (h (mem_univ j1)))]
  have p : z2 j1 ≫ (z1 j1 ≫ q0 K (eS j1).1 ≫ z) = q0 K (eS j1).1 ≫ z := by
   rw [← assoc, (b j1 j1).trans (if_pos rfl), id_comp]
  rw [assoc, ← Q.map_comp, p, Q.map_comp]
 rw [hβφ]
 have o : ∑ j : Fin rS, g (eS j).1 ≫ Q.map (q0 K (eS j).1) ≫ Q.map z =
   (∑ i ∈ S, g i ≫ Q.map (q0 K i)) ≫ Q.map z := by
  rw [sum_comp]
  exact Finset.sum_bij (fun j _ ↦ (eS j).1) (fun j _ ↦ (eS j).2)
   (fun j1 _ j2 _ h ↦ eS.injective (sex h))
   (fun i hi ↦ ⟨eS.symm ⟨i, hi⟩, mem_univ _, by simp⟩)
   (fun _ _ ↦ (assoc _ _ _).symm)
 rw [o, ← hg, assoc, ← Q.map_comp, d, Q.map_id, comp_id]

private lemma qbB {A : Type u} [Ring A] [HDC A] : ∀ (L : ℕ) (a0 : ℤ) (R : CCpx A) (ι : ℤ → Type u),
   (∀ n : ℤ, n < a0 ∨ a0 + (L : ℤ) < n → IsZero (R.X n)) →
   (∀ n : ℤ, ∃ (r : (R.X n : Type u) →ₗ[A] (ι n →₀ A)) (s : (ι n →₀ A) →ₗ[A] (R.X n : Type u)),
    s.comp r = LinearMap.id) →
   ∀ {Z : DCat A}, qO Z →
   ∀ (α : Z ⟶ Q.obj R),
   ∃ (F : CCpx A) (β : Z ⟶ Q.obj F) (φ : Q.obj F ⟶ Q.obj R), ql F ∧ β ≫ φ = α
  := by
 have z0 : ∀ (a0 : ℤ) (R : CCpx A) (ι : ℤ → Type u),
   (∀ n : ℤ, n < a0 ∨ a0 + (0 : ℤ) < n → IsZero (R.X n)) →
   (∀ n : ℤ, ∃ (r : (R.X n : Type u) →ₗ[A] (ι n →₀ A)) (s : (ι n →₀ A) →ₗ[A] (R.X n : Type u)),
    s.comp r = LinearMap.id) →
   ∀ {Z : DCat A}, qO Z → ∀ (α : Z ⟶ Q.obj R),
   ∃ (F : CCpx A) (β : Z ⟶ Q.obj F) (φ : Q.obj F ⟶ Q.obj R), ql F ∧ β ≫ φ = α :=
    fun a0 R ι hRb hRret _ hZ α ↦
  let ⟨r, s, k⟩ := hRret a0
  qb3 a0 R (ι a0) (fun n hn ↦ hRb n (by omega)) r s k hZ α
 exact fun L ↦ Nat.rec z0 (fun L ih_cf a0 R ι hRb hRret Z hZ α ↦ by
   let z : ∀ n : ℤ, Sbm A (R.X n) := fun n ↦ if a0 < n then ⊤ else ⊥
   let R' : CCpx A :=
    { X := fun n ↦ of A (z n)
      d := fun n m ↦ ofHom (codRestrict (z m) ((R.d n m).hom.comp (z n).subtype) (fun x ↦ by
        by_cases hm : a0 < m
        · simp [z, if_pos hm]
        · by_cases hnm : n + 1 = m
          · have hx := x.2
            simp only [z, if_neg (show ¬ a0 < n from by omega), mem_bot] at hx
            change R.d n m x.1 ∈ z m; rw [hx, map_zero]; exact szm _
          · change R.d n m x.1 ∈ z m; rw [R.shape n m hnm]; exact szm _))
      shape := fun n m h ↦ mhx (lme (fun x ↦ sex
       (by change R.d n m x.1 = 0; rw [R.shape n m h]; rfl)))
      d_comp_d' := fun n m p _ _ ↦ mhx (lme (fun x ↦ sex
       (cga (fun g ↦ g x.1) (R.d_comp_d n m p)))) }
   let S0 := q7 (R.X a0) a0
   let u0 : R' ⟶ R := { f := fun n ↦ ofHom (z n).subtype, comm' := fun _ _ _ ↦ rfl }
   let v0 : R ⟶ S0 := qak (𝟙 (R.X a0))
    ((hRb (a0 - 1) (by omega)).eq_of_src _ _)
   have j : u0 ≫ v0 = 0 := by
    apply che; intro n
    by_cases hn : n = a0
    · subst hn
      apply mhx; refine lme (fun x ↦ ?_)
      have hx := x.2; simp only [z, if_neg (lt_irrefl n), mem_bot] at hx
      change v0.f n x.1 = 0; rw [hx, map_zero]
    · exact (sZrX a0 _ n hn).eq_of_tgt _ _
   have a : (ShortComplex.mk u0 v0 j).ShortExact := qbh u0 v0 j
     (fun n ↦ (z n).injective_subtype)
     (fun n y ↦ by
      by_cases hn : n = a0
      · subst hn
        let eS := sObX n (R.X n)
        refine ⟨eS.hom y, ?_⟩
        have hv : v0.f n = eS.inv := by dsimp [v0, qak]; simp [eS]
        rw [hv]; exact Iso.hom_inv_id_apply eS y
      · exact ⟨0, by
         rw [map_zero]
         exact cga (fun g ↦ g y) ((sZrX a0 (R.X a0) n hn).eq_of_src 0 (𝟙 _))⟩)
     (fun n y hy ↦ by
      by_cases l : a0 < n
      · exact ⟨⟨y, by simp [z, if_pos l]⟩, rfl⟩
      · by_cases hn : n = a0
        · subst hn
          let eS := sObX n (R.X n)
          have hv : v0.f n = eS.inv := by dsimp [v0, qak]; simp [eS]
          have hvy : v0.f n y = eS.inv y := cga (fun g ↦ g y) hv
          have hy0 : y = 0 := by
           have := cga eS.hom (hvy.symm.trans hy); simpa using this
          exact ⟨0, hy0.symm⟩
        · exact ⟨0, cga (fun g ↦ g y) ((hRb n (by omega)).eq_of_src 0 (𝟙 _))⟩)
   have i := tMD a
   obtain ⟨P1, β₁, φ₁, c, hβ₁φ₁⟩ := z0 a0 S0 (fun _ ↦ ι a0) (fun n hn ↦ sZrX a0 _ n (by omega))
    (fun n ↦ by
     by_cases hn : n = a0
     · subst hn
       obtain ⟨r, s, k⟩ := hRret n; let eS := (sObX n (R.X n)).toLinearEquiv
       exact ⟨r.comp eS.toLinearMap, eS.symm.toLinearMap.comp s, lme (fun x ↦
         (cga eS.symm (cga (fun g ↦ g (eS x)) k)).trans (eS.symm_apply_apply x))⟩
     · have hz := sZrX a0 (R.X a0) n hn
       exact ⟨0, 0, lme (fun x ↦ cga (fun g ↦ g x) (hz.eq_of_src 0 (𝟙 _)))⟩)
    hZ (α ≫ Q.map v0)
   obtain ⟨Z', p, q, e⟩ := distinguished_cocone_triangle₁ β₁
   have hZ' : qO Z' := qcb _ e hZ (qbK (qbx c))
   have hpαv : (p ≫ α) ≫ Q.map v0 = 0 := by
    rw [assoc, ← hβ₁φ₁, ← assoc, show p ≫ β₁ = 0 from cZ1 _ e, zero_comp]
   obtain ⟨δ', hδ⟩ := cE2 _ i (p ≫ α) hpαv; let δ : Z' ⟶ Q.obj R' := δ'
   have hδ' : p ≫ α = δ ≫ Q.map u0 := hδ
   let ι' : ℤ → Type u := fun n ↦ if a0 < n then ι n else PEmpty.{u + 1}
   obtain ⟨P2, β₂, φ₂, hP2, hβ₂φ₂⟩ := ih_cf (a0 + 1) R' ι' (fun n hn ↦ by
     rw [IsZero.iff_id_eq_zero]; apply mhx; refine lme (fun x ↦ sex ?_)
     by_cases l : a0 < n
     · exact cga (fun g ↦ g x.1) ((hRb n (by omega)).eq_of_src (𝟙 _) 0)
     · have hx := x.2; simp only [z, if_neg l, mem_bot] at hx; exact hx)
    (fun n ↦ by
     by_cases l : a0 < n
     · have hι' : ι' n = ι n := if_pos l
       rw [hι']; obtain ⟨r, s, k⟩ := hRret n; have b : z n = ⊤ := if_pos l
       let eR : (R'.X n : Type u) ≃ₗ[A] (R.X n : Type u) := (LinearEquiv.ofEq _ _ b).trans
        Submodule.topEquiv
       exact ⟨r.comp eR.toLinearMap, eR.symm.toLinearMap.comp s, lme (fun x ↦
         (cga eR.symm (cga (fun g ↦ g (eR x)) k)).trans (eR.symm_apply_apply x))⟩
     · exact ⟨0, 0, lme (fun x ↦ sex (by
        have hx := x.2; simp only [z, if_neg l, mem_bot] at hx
        exact hx.symm))⟩)
    hZ' δ
   have t := iRD _ e
   let w : Q.obj (P1⟦(-1 : ℤ)⟧) ≅ (Q.obj P1)⟦(-1 : ℤ)⟧ := (Q.commShiftIso (-1 : ℤ)).app P1
   let q' : (Q.obj P1)⟦(-1 : ℤ)⟧ ⟶ Z' := (Triangle.mk p β₁ q).invRotate.mor₁
   have _ : (P1⟦(-1 : ℤ)⟧).IsKProjective := qbH (qbI c (-1))
   obtain ⟨γ, hγ⟩ := qt (P1⟦(-1 : ℤ)⟧) P2 (w.hom ≫ q' ≫ β₂); let P3 := mCne γ
   have hP3 : ql P3 := qbZ γ (qbI c (-1)) hP2; have hTγ := mTD γ
   obtain ⟨β₃', hβ₃_1, _⟩ := cDT _ _ t hTγ w.inv β₂ (by
     change q' ≫ β₂ = w.inv ≫ Q.map γ
     rw [hγ, ← assoc, inv_hom_id, id_comp])
   let β₃ : Z ⟶ Q.obj P3 := β₃'
   have hγφ : Q.map γ ≫ (φ₂ ≫ Q.map u0) = 0 := by
    have hqp : q' ≫ p = 0 := cZ1 _ t
    rw [hγ, assoc, assoc, ← assoc β₂, hβ₂φ₂, ← hδ', ← assoc q', hqp, zero_comp, comp_zero]
   obtain ⟨φ₃', hφ₃⟩ := yE2 _ hTγ (φ₂ ≫ Q.map u0) hγφ; let φ₃ : Q.obj P3 ⟶ Q.obj R := φ₃'
   have hφ₃' : φ₂ ≫ Q.map u0 = Q.map (mappingCone.inr γ) ≫ φ₃ := hφ₃
   have o : p ≫ (α - β₃ ≫ φ₃) = 0 := by
    rw [comp_sub, ← assoc p β₃]; have hpβ : p ≫ β₃ = β₂ ≫ Q.map (mappingCone.inr γ) := hβ₃_1
    rw [hpβ, assoc, ← hφ₃', ← assoc, hβ₂φ₂, hδ', sub_self]
   obtain ⟨ψ', hψ⟩ := yE2 _ e (α - β₃ ≫ φ₃) o; let ψ : Q.obj P1 ⟶ Q.obj R := ψ'
   have hψ' : α - β₃ ≫ φ₃ = β₁ ≫ ψ := hψ; let F := qbr P3 P1
   let βF : Z ⟶ Q.obj F := β₃ ≫ Q.map (qP P3 P1) + β₁ ≫ Q.map (qaG P3 P1)
   let φF : Q.obj F ⟶ Q.obj R := Q.map (qa2 P3 P1) ≫ φ₃ + Q.map (qav P3 P1) ≫ ψ
   refine ⟨F, βF, φF, qc4 hP3 c, ?_⟩
   have h11 : Q.map (qP P3 P1) ≫ Q.map (qa2 P3 P1) = 𝟙 _ := by
    rw [← Q.map_comp, show qP P3 P1 ≫ qa2 P3 P1 = 𝟙 P3 from che _ _ (fun _ ↦ rfl), Q.map_id]
   have h12 : Q.map (qP P3 P1) ≫ Q.map (qav P3 P1) = 0 := by
    rw [← Q.map_comp, show qP P3 P1 ≫ qav P3 P1 = 0 from che _ _ (fun _ ↦ rfl), Q.map_zero]
   have h21 : Q.map (qaG P3 P1) ≫ Q.map (qa2 P3 P1) = 0 := by
    rw [← Q.map_comp, show qaG P3 P1 ≫ qa2 P3 P1 = 0 from che _ _ (fun _ ↦ rfl), Q.map_zero]
   have h22 : Q.map (qaG P3 P1) ≫ Q.map (qav P3 P1) = 𝟙 _ := by
    rw [← Q.map_comp, show qaG P3 P1 ≫ qav P3 P1 = 𝟙 P1 from che _ _ (fun _ ↦ rfl), Q.map_id]
   dsimp only [βF, φF]; simp only [add_comp, comp_add, assoc]
   rw [← assoc (Q.map (qP P3 P1)), h11, ← assoc (Q.map (qP P3 P1)), h12, ← assoc
    (Q.map (qaG P3 P1)), h21,
    ← assoc (Q.map (qaG P3 P1)), h22,
    id_comp, id_comp, zero_comp, zero_comp,
    comp_zero, comp_zero, add_zero, zero_add, ← hψ', add_sub_cancel]) L

private lemma qaV {A : Type u} [Ring A] [HDC A] (Z : DCat A) (X : CCpx A) (eXZ : Q.obj X ≅ Z)
  (M : ℕ) (hM : ∀ n : ℤ, (M : ℤ) < |n| → IsZero (X.homology n))
  (R0 : ℕ) (hR0 : ∀ (r : ℕ), R0 ≤ r → ∀ (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(r : ℤ)))),
   f = 0)
  (hZ : qO Z) :
  ∃ (F : CCpx A) (i : Z ⟶ Q.obj F) (r : Q.obj F ⟶ Z), ql F ∧ i ≫ r = 𝟙 Z := by
 obtain ⟨ι, P, π, hqπ, j, e⟩ := qbj X (M : ℤ) (fun n hn ↦ hM n (by
   have : (M : ℤ) < n := hn
   rw [abs_of_pos (by omega)]; exact hn))
 have _ : QuasiIso π := hqπ; let zp : Q.obj P ≅ Q.obj X := asIso (Q.map π)
 let D : ℕ := max M R0 + 1; let d : ℤ := -(D : ℤ)
 have _ : P.IsKProjective := qa6 P (M : ℤ) j (fun n ↦ by
  rw [e n]; have hfr := Module.Free.finsupp A A (ι n)
  exact @Projective.of_free A _ _ _ _ hfr)
 let Kd : Sbm A (P.X d) := ker (P.d d (d + 1)).hom
 let k : P.X (d - 1) ⟶ of A Kd := ofHom
  (codRestrict Kd (P.d (d - 1) d).hom (fun x ↦ mem_ker.mpr
   (cga (fun g ↦ g x) (P.d_comp_d (d - 1) d (d + 1)))))
 have o : Surjective k := by
  rintro ⟨y, hy⟩
  have c : IsZero (P.homology d) := by
   have zo : IsZero (X.homology d) := hM d (by
    have : d < -(M : ℤ) := by dsimp [d, D]; omega
    rw [abs_of_neg (by omega)]; omega)
   obtain ⟨_, hI⟩ := (qv π).mp hqπ; rw [qg] at zo ⊢; intro z hz
   have hπz : X.d d (d + 1) (π.f d z) = 0 := by
    have hc := cga (fun g ↦ g z) (π.comm d (d + 1)); change (π.f d ≫ X.d d (d + 1)) z = 0
    rw [hc]; change π.f (d + 1) (P.d d (d + 1) z) = 0; rw [hz, map_zero]
   exact hI d z hz (zo (π.f d z) hπz)
  obtain ⟨a, ha⟩ := (qg P d).mp c y hy; exact ⟨a, sex ha⟩
 let qK : P ⟶ q7 (of A Kd) (d - 1) := qak k
  (mhx (lme (fun x ↦ sex (cga (fun g ↦ g x) (P.d_comp_d (d - 1 - 1) (d - 1) d)))))
 have zm : Q.map qK = Q.map 0 := by
  rw [Q.map_zero, ← cEp zp.inv, comp_zero]; have hr : R0 ≤ D + 1 := by dsimp [D]; omega
  have zl : d - 1 = -(((D + 1 : ℕ) : ℤ)) := by dsimp [d]; ring
  have h0 : ∀ (m : ℤ), m = -(((D + 1 : ℕ) : ℤ)) → ∀ f : Q.obj X ⟶ Q.obj (q7 (of A Kd) m),
    f = 0 := by rintro _ rfl f; exact hR0 (D + 1) hr _ f
  exact h0 (d - 1) zl _
 obtain ⟨H⟩ := qaj zm; let z1 := sObX (d - 1) (of A Kd)
 let sK : (P.X d : Type u) →ₗ[A] Kd := (H.hom d (d - 1) ≫ z1.hom).hom
 have zc : sK.comp Kd.subtype = LinearMap.id := by
  refine lme (fun z ↦ ?_)
  obtain ⟨a, rfl⟩ := o z; have hc := cga (fun g ↦ z1.hom (g a)) (H.comm (d - 1))
  rw [dNext_eq H.hom (show (up ℤ).Rel (d - 1) (d - 1 + 1) from rfl), prevD_eq H.hom
   (show (up ℤ).Rel (d - 1 - 1) (d - 1) from sub_add_cancel _ 1)]
   at hc
  have hd0 : (q7 (of A Kd) (d - 1)).d (d - 1 - 1) (d - 1) = 0 :=
   (sZrX (d - 1) _ (d - 1 - 1) (by omega)).eq_of_src _ _
  have zi : qK.f (d - 1) = k ≫ z1.inv := by
   dsimp [qK, qak]; simp [z1]
  have hql : z1.hom (qK.f (d - 1) a) = k a := by
   rw [zi]; exact Iso.inv_hom_id_apply z1 (k a)
  have zg : d - 1 + 1 = d := sub_add_cancel d 1
  have hdN : ∀ (q : ℤ) (hq : q = d), z1.hom ((P.d (d - 1) q ≫ H.hom q (d - 1)) a) = sK
    (P.d (d - 1) d a) := by
   rintro _ rfl; rfl
  have hcr : z1.hom ((P.d (d - 1) (d - 1 + 1) ≫ H.hom (d - 1 + 1) (d - 1)) a) = k a := by
   rw [hd0, comp_zero] at hc; simpa [hql] using hc.symm
  exact (hdN (d - 1 + 1) zg).symm.trans hcr
 let Cd : Sbm A (P.X d) := ker sK
 let z2 : (P.X d : Type u) →ₗ[A] Cd := codRestrict Cd (LinearMap.id - Kd.subtype.comp sK)
  (fun x ↦ mem_ker.mpr (by
   rw [LinearMap.sub_apply, map_sub]; change sK x - (sK.comp Kd.subtype) (sK x) = 0
   rw [zc, LinearMap.id_apply, sub_self]))
 have l : z2.comp Cd.subtype = LinearMap.id := lme (fun ⟨x, hx⟩ ↦ sex
  (by change x - (sK x).1 = x; rw [mem_ker.mp hx]; simp))
 let t : ∀ n : ℤ, Sbm A (P.X n) := fun n ↦
  if n < d then ⊥
  else if s : n = d then Submodule.comap (eqToIso (cga P.X s)).hom.hom Cd
  else ⊤
 have z0 : ∀ (n m : ℤ) (x : t n), P.d n m x.1 ∈ t m := fun n m x ↦ by
  by_cases hm : m < d
  · have hx := x.2
    by_cases z4 : n + 1 = m
    · simp only [t, if_pos (show n < d from by omega), mem_bot] at hx
      change P.d n m x.1 ∈ t m; rw [hx, map_zero]; exact szm _
    · change P.d n m x.1 ∈ t m; rw [P.shape n m z4]; exact szm _
  · by_cases z9 : m = d
    · have hx := x.2
      by_cases z4 : n + 1 = m
      · simp only [t, if_pos (show n < d from by omega), mem_bot] at hx
        change P.d n m x.1 ∈ t m; rw [hx, map_zero]; exact szm _
      · change P.d n m x.1 ∈ t m; rw [P.shape n m z4]; exact szm _
    · simp only [t, if_neg hm, dif_neg z9, mem_top]
 let R : CCpx A :=
  { X := fun n ↦ of A (t n)
    d := fun n m ↦ ofHom (codRestrict (t m) ((P.d n m).hom.comp (t n).subtype) (z0 n m))
    shape := fun n m h ↦ mhx (lme (fun x ↦ sex (by
     change P.d n m x.1 = 0; rw [P.shape n m h]; rfl)))
    d_comp_d' := fun n m p _ _ ↦ mhx (lme (fun x ↦ sex
     (cga (fun g ↦ g x.1) (P.d_comp_d n m p)))) }
 let v : ∀ n : ℤ, P.X n → P.X n := fun n x ↦
  if n < d then 0
  else if s : n = d then (eqToIso (cga P.X s)).inv (z2 ((eqToIso (cga P.X s)).hom x)).1
  else x
 have b : ∀ (n : ℤ) (x : P.X n), v n x ∈ t n := fun n x ↦ by
  by_cases hn : n < d
  · simp [v, if_pos hn]
  · by_cases s : n = d
    · cases s
      simp only [v, t, if_neg hn, dif_pos rfl, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
       ModuleCat.hom_id, Submodule.comap_id]
      exact (z2 x).2
    · simp [v, t, if_neg hn, dif_neg s]
 let pR : P ⟶ R :=
  { f := fun n ↦ ofHom
     { toFun := fun x ↦ ⟨v n x, b n x⟩
       map_add' := fun x y ↦ sex (by
        by_cases hn : n < d
        · simp [v, if_pos hn]
        · by_cases s : n = d
          · simp [v, if_neg hn, dif_pos s, map_add]
          · simp [v, if_neg hn, dif_neg s])
       map_smul' := fun a x ↦ sex (by
        by_cases hn : n < d
        · simp [v, if_pos hn]
        · by_cases s : n = d
          · simp [v, if_neg hn, dif_pos s, map_smul]
          · simp [v, if_neg hn, dif_neg s]) }
    comm' := fun n m z4 ↦ by
     change n + 1 = m at z4; subst z4; apply mhx; refine lme (fun x ↦ sex ?_)
     change P.d n (n + 1) (v n x) = v (n + 1) (P.d n (n + 1) x)
     by_cases hn : n < d
     · have hl : v n x = 0 := if_pos hn
       rw [hl, map_zero]
       by_cases z9 : n + 1 = d
       · dsimp only [v]
         rw [if_neg (show ¬ n + 1 < d from by omega), dif_pos z9]
         have z7 : ∀ (q : ℤ) (hq : q = d) (u : P.X q), P.d q (q + 1) u = 0 →
           (eqToIso (cga P.X hq)).inv (z2 ((eqToIso (cga P.X hq)).hom u)).1 = 0 :=
          by
           rintro _ rfl u hu; change u - (sK (Kd.subtype ⟨u, hu⟩)).1 = 0
           rw [show sK (Kd.subtype ⟨u, hu⟩) = ⟨u, hu⟩ from cga (fun g ↦ g ⟨u, hu⟩) zc,
            sub_self]
         exact (z7 (n + 1) z9 (P.d n (n + 1) x)
          (cga (fun g ↦ g x) (P.d_comp_d n (n + 1) (n + 1 + 1)))).symm
       · dsimp only [v]; rw [if_pos (show n + 1 < d from by omega)]
     · have hr : v (n + 1) (P.d n (n + 1) x) = P.d n (n + 1) x := by
        dsimp only [v]
        rw [if_neg (show ¬ n + 1 < d from by omega), dif_neg (show n + 1 ≠ d from by omega)]
       rw [hr]
       by_cases s : n = d
       · cases s
         have hl : v d x = (z2 x).1 := by
          dsimp only [v]; rw [if_neg hn, dif_pos rfl]; rfl
         rw [hl]; change P.d d (d + 1) (x - (sK x).1) = P.d d (d + 1) x
         rw [map_sub, show P.d d (d + 1) (sK x).1 = 0 from (sK x).2, sub_zero]
       · have hl : v n x = x := by dsimp only [v]; rw [if_neg hn, dif_neg s]
         rw [hl] }
 have zh : QuasiIso pR := by
  rw [qv]
  have z8 : ∀ n : ℤ, n ≤ d → IsZero (P.homology n) := fun n hn ↦ by
   have zn : IsZero (X.homology n) := hM n (by
    have : n < -(M : ℤ) := by dsimp [d, D] at hn; omega
    rw [abs_of_neg (by omega)]; omega)
   obtain ⟨_, hI⟩ := (qv π).mp hqπ; rw [qg] at zn ⊢; intro z hz
   have hπz : X.d n (n + 1) (π.f n z) = 0 := by
    have hc := cga (fun g ↦ g z) (π.comm n (n + 1)); change (π.f n ≫ X.d n (n + 1)) z = 0
    rw [hc]; change π.f (n + 1) (P.d n (n + 1) z) = 0; rw [hz, map_zero]
   exact hI n z hz (zn (π.f n z) hπz)
  refine ⟨fun n y hy ↦ ?_, fun n x hx hwx ↦ ?_⟩
  · by_cases hn : n < d
    · have zb : y = 0 := sex (by
       have h2 := y.2; simp only [t, if_pos hn, mem_bot] at h2; exact h2)
      rw [zb]; exact ⟨0, 0, map_zero _, by rw [map_zero, map_zero, add_zero]⟩
    · by_cases s : n = d
      · cases s
        have za : y.1 ∈ Kd := cga Subtype.val hy
        have hs0 : sK y.1 = 0 := by
         have zj : y.1 ∈ t d := y.2
         have zk : t d = Cd := by
          dsimp only [t]; rw [if_neg hn, dif_pos rfl]; exact Submodule.comap_id Cd
         exact (SetLike.ext_iff.mp zk y.1).mp zj
        have z6 : sK (Kd.subtype ⟨y.1, za⟩) = ⟨y.1, za⟩ := cga (fun g ↦ g ⟨y.1, za⟩) zc
        have zb : y = 0 := sex (cga (Subtype.val : Kd → _) (z6.symm.trans hs0))
        exact ⟨0, 0, map_zero _, by rw [map_zero, map_zero, add_zero]; exact zb.symm⟩
      · refine ⟨y.1, 0, cga Subtype.val hy, ?_⟩
        rw [map_zero, add_zero]
        exact sex (by change v n y.1 = y.1; simp [v, if_neg hn, dif_neg s])
  · obtain ⟨w, hw⟩ := hwx
    by_cases hn : n ≤ d
    · exact (qg P n).mp (z8 n hn) x hx
    · refine ⟨w.1, ?_⟩
      have zf : P.d (n - 1) n w.1 = (pR.f n x).1 := cga Subtype.val hw
      have hpx : (pR.f n x).1 = x := by
       change v n x = x
       simp [v, if_neg (show ¬ n < d from by omega), dif_neg (show n ≠ d from by omega)]
      exact zf.trans hpx
 have _ : QuasiIso pR := zh; let ze : Z ≅ Q.obj R := eXZ.symm ≪≫ zp.symm ≪≫ asIso (Q.map pR)
 let L : ℕ := ((M : ℤ) - d).toNat
 let ιR : ℤ → Type u := fun n ↦ if n < d then PEmpty.{u + 1} else ι n
 obtain ⟨F, β, φ, hF, hβφ⟩ := qbB L d R ιR (fun n hn ↦ by
   rw [IsZero.iff_id_eq_zero]; apply mhx; refine lme (fun x ↦ sex ?_)
   by_cases z3 : n < d
   · have h2 := x.2; simp only [t, if_pos z3, mem_bot] at h2; exact h2
   · have hgt : (M : ℤ) < n := by dsimp [L, d, D] at hn; omega
     exact cga (fun g ↦ g x.1) ((j n hgt).eq_of_src (𝟙 _) 0))
  (fun n ↦ by
   by_cases z3 : n < d
   · have hιR : ιR n = PEmpty.{u + 1} := if_pos z3
     rw [hιR]
     exact ⟨0, 0, lme (fun x ↦ sex (by
      have h2 := x.2; simp only [t, if_pos z3, mem_bot] at h2; exact h2.symm))⟩
   · have hιR : ιR n = ι n := if_neg z3
     rw [hιR]; let z5 : (P.X n : Type u) ≃ₗ[A] (ι n →₀ A) := (eqToIso (e n)).toLinearEquiv
     by_cases s : n = d
     · cases s
       have zd : t d = Cd := by
        dsimp only [t]; rw [if_neg z3, dif_pos rfl]; exact Submodule.comap_id Cd
       let eR : (R.X d : Type u) ≃ₗ[A] Cd := LinearEquiv.ofEq _ _ zd
       exact ⟨z5.toLinearMap.comp (Cd.subtype.comp eR.toLinearMap), eR.symm.toLinearMap.comp
        (z2.comp z5.symm.toLinearMap),
        lme (fun x ↦ by
         have h1 : z2 (z5.symm (z5 (Cd.subtype (eR x)))) = eR x := by
          rw [LinearEquiv.symm_apply_apply]; exact cga (fun g ↦ g (eR x)) l
         exact (cga eR.symm h1).trans (eR.symm_apply_apply x))⟩
     · have zd : t n = ⊤ := by dsimp [t]; rw [if_neg z3, dif_neg s]
       let eR : (R.X n : Type u) ≃ₗ[A] (P.X n : Type u) := (LinearEquiv.ofEq _ _ zd).trans
        Submodule.topEquiv
       exact ⟨z5.toLinearMap.comp eR.toLinearMap, eR.symm.toLinearMap.comp z5.symm.toLinearMap,
        lme (fun x ↦ by simp)⟩)
  hZ ze.hom
 exact ⟨F, β, φ ≫ ze.inv, hF, by rw [← assoc, hβφ, ze.hom_inv_id]⟩

private lemma qb4 {A : Type u} [Ring A] [HDC A] (Z : DCat A) (hZ : qw Z) : ∃ (F : CCpx A)
   (i : Z ⟶ Q.obj F) (r : Q.obj F ⟶ Z),
   ql F ∧ i ≫ r = 𝟙 Z := by
 let X := Q.objPreimage Z; let y : Q.obj X ≅ Z := Q.objObjPreimageIso Z
 have z : qw (Q.obj X) := qbg y.symm hZ; obtain ⟨M, hM⟩ := qax X z; obtain ⟨R0, w⟩ := qb8 X z
 exact qaV Z X y M hM R0 w (qbK hZ)

private lemma qaa {A : Type u} [Ring A] (M : MCat A) (h : IsZero M) : MFn A M ∧ Projective A
  M := by
 have _ : Ssg M := ⟨fun x y ↦ (cga (fun g ↦ g x) (h.eq_of_src (𝟙 _) 0)).trans
  (cga (fun g ↦ g y) (h.eq_of_src (𝟙 _) 0)).symm⟩
 let e : (Fin 0 → A) ≃ₗ[A] M :=
  { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, map_add' := fun _ _ ↦ (add_zero 0).symm,
    map_smul' := fun _ _ ↦ (smul_zero _).symm
    left_inv := fun _ ↦ elim _ _, right_inv := fun _ ↦ elim _ _ }
 exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩

private lemma qb7 {A : Type u} [Ring A] [HDC A] : ∀ (m : ℕ) (a : ℤ) (P : CCpx A),
   (∀ n : ℤ, n < a ∨ a + (m : ℤ) < n → IsZero (P.X n)) →
   (∀ n : ℤ, MFn A (P.X n) ∧ Projective A (P.X n)) →
   ∀ (C : DCat A) (iC : C ⟶ Q.obj P) (rC : Q.obj P ⟶ C), iC ≫ rC = 𝟙 C → ∃ T : CCpx A,
     (∀ n : ℤ, n < a ∨ a + (m : ℤ) < n → IsZero (T.X n)) ∧
     (∀ n : ℤ, MFn A (T.X n) ∧ Projective A (T.X n)) ∧
     NEm (C ≅ Q.obj T)
  := fun m ↦ Nat.rec (fun a P hPb hPfp C iC rC hir ↦ by
   rw [Nat.zero_eq] at hPb
   have _ := qa6 P (a + (0 : ℤ)) (fun n hn ↦ hPb n (Or.inr hn)) fun n ↦ (hPfp n).2
   obtain ⟨ε, hε⟩ := qt P P (rC ≫ iC)
   obtain ⟨H⟩ := qaj (f := ε ≫ ε) (g := ε)
    (by rw [Q.map_comp, hε, assoc, ← assoc iC, hir, id_comp])
   have hε2 : ε.f a ≫ ε.f a = ε.f a := by
    have hc := H.comm a
    rwa [dNext_eq H.hom (show (up ℤ).Rel a (a + 1) from rfl), prevD_eq H.hom
     (show (up ℤ).Rel (a - 1) a from sub_add_cancel a 1),
     (hPb (a + 1) (by omega)).eq_of_tgt (P.d a (a + 1)) 0,
       (hPb (a - 1) (by omega)).eq_of_src (P.d (a - 1) a) 0,
     zero_comp, comp_zero, add_zero, zero_add] at hc
   let Ta := range (ε.f a).hom; let zd : P.X a ⟶ of A Ta := ofHom (ε.f a).hom.rangeRestrict
   let ze : of A Ta ⟶ P.X a := ofHom Ta.subtype
   have zq : ze ≫ zd = 𝟙 _ := mhx (lme fun ⟨_, x, rfl⟩ ↦ sex (cga (fun g ↦ g x) hε2))
   let T := q7 (of A Ta) a; let zg := sObX a (of A Ta)
   let pT : P ⟶ T := qak zd ((hPb (a - 1) (by omega)).eq_of_src _ _)
   let iT : T ⟶ P := qbo ze ((hPb (a + 1) (by omega)).eq_of_tgt _ _)
   have z9 : iT ≫ pT = 𝟙 T := che _ _ fun n ↦ if hn : n = a then by
     subst hn; change iT.f n ≫ pT.f n = _; dsimp [iT, pT]
     rw [qam, qQ, assoc, ← assoc ze, zq, id_comp, zg.hom_inv_id]
    else (sZrX a _ n hn).eq_of_src _ _
   have z1 : pT ≫ iT = ε := che _ _ fun n ↦ if hn : n = a then by
     subst hn; change pT.f n ≫ iT.f n = _; dsimp [iT, pT]
     rw [qam, qQ, assoc, inv_hom_id_assoc]; rfl
    else (hPb n (by omega)).eq_of_src _ _
   have z5 : Q.map iT ≫ Q.map pT = 𝟙 _ := by rw [← Q.map_comp, z9, Q.map_id]
   refine ⟨T, fun n _ ↦ sZrX a _ n (by omega), fun n ↦ ?_, ⟨⟨iC ≫ Q.map pT, Q.map iT ≫ rC,
                                        by rw [assoc, ← assoc (Q.map pT), ← Q.map_comp, z1, hε,
                                          ← assoc, ← assoc, hir, id_comp,
                                          hir],
                                        by rw [assoc, ← assoc rC, ← hε, ← z1, Q.map_comp, assoc, z5,
                                          comp_id, z5]⟩⟩⟩
   rcases eq_or_ne n a with rfl | hn
   · have _ := (hPfp n).1; have _ := (hPfp n).2
     have _ : MFn A Ta := Module.Finite.of_surjective zd.hom
      (LinearMap.surjective_rangeRestrict _)
     have _ : Projective A Ta := Projective.of_split ze.hom zd.hom (ModuleCat.hom_ext_iff.mp zq)
     exact ⟨Module.Finite.equiv zg.symm.toLinearEquiv, Projective.of_equiv
      zg.symm.toLinearEquiv⟩
   · exact qaa _ (sZrX a _ n hn)
   ) (fun m ih_bd a P hPb hPfp C iC rC hir ↦ by
   set b : ℤ := a + ((m + 1 : ℕ) : ℤ)
   obtain ⟨r, iPb, pPb, zc⟩ := qaA (P.X b) (hPfp b).1 (hPfp b).2
   let Fb := of A (Fin r → A); let SF := q7 Fb b
   let uP : SF ⟶ P := qbo (ofHom pPb)
    ((hPb (b + 1) (by omega)).eq_of_tgt _ _)
   have _ := qa6 P b (fun n hn ↦ hPb n (Or.inr hn)) fun n ↦ (hPfp n).2
   obtain ⟨ε, hε⟩ := qt P P (rC ≫ iC); obtain ⟨δ, hδ⟩ := qt P P (𝟙 _ - rC ≫ iC)
   obtain ⟨C', vC, wC, zf⟩ := distinguished_cocone_triangle (Q.map uP ≫ rC)
   let SF2 := qbr SF SF; let u2 : SF2 ⟶ P := qa2 SF SF ≫ uP ≫ ε + qav SF SF ≫ uP ≫ δ
   let W := mCne u2; have zv := mTD u2
   have s : qP SF SF ≫ qa2 SF SF = 𝟙 SF := che _ _ fun _ ↦ rfl
   have i : qP SF SF ≫ qav SF SF = 0 := che _ _ fun _ ↦ mhx (lme fun _ ↦ rfl)
   have hu : qP SF SF ≫ u2 = uP ≫ ε := by
    dsimp only [u2]; simp only [comp_add, ← assoc, s, i, id_comp, zero_comp, add_zero]
   obtain ⟨l, hi2, hi3⟩ := cDT _ _ zf zv (Q.map (qP SF SF)) iC (by
     change (Q.map uP ≫ rC) ≫ iC = Q.map (qP SF SF) ≫ Q.map u2
     rw [← Q.map_comp, hu, Q.map_comp, hε, assoc])
   obtain ⟨c, hr2, hr3⟩ := cDT _ _ zv zf (Q.map (qa2 SF SF)) rC (by
     change Q.map (qa2 SF SF ≫ uP ≫ ε + qav SF SF ≫ uP ≫ δ) ≫ rC = Q.map (qa2 SF SF) ≫ Q.map
      uP ≫ rC
     simp only [Q.map_add, Q.map_comp, add_comp, assoc, hε, hδ, sub_comp, id_comp, hir,
      comp_id, sub_self, comp_zero, add_zero])
   let e : C' ⟶ C' := l ≫ c
   have zn : vC ≫ l = iC ≫ (Q.mapTriangle.obj (mappingCone.triangle u2)).mor₂ := hi2
   have zm : l ≫ (Q.mapTriangle.obj (mappingCone.triangle u2)).mor₃ = wC ≫
     (Q.map (qP SF SF))⟦(1 : ℤ)⟧' := hi3.symm
   have zk : (Q.mapTriangle.obj (mappingCone.triangle u2)).mor₂ ≫ c = rC ≫ vC := hr2
   have zj : c ≫ wC = (Q.mapTriangle.obj (mappingCone.triangle u2)).mor₃ ≫
     (Q.map (qa2 SF SF))⟦(1 : ℤ)⟧' := hr3.symm
   have hve : vC ≫ e = vC := (assoc vC l c).symm.trans ((cga (· ≫ c) zn).trans
     ((assoc _ _ _).trans ((cga (iC ≫ ·) zk).trans
      ((assoc _ _ _).symm.trans ((cga (· ≫ vC) hir).trans (id_comp vC))))))
   have zi : (Q.map (qP SF SF))⟦(1 : ℤ)⟧' ≫ (Q.map (qa2 SF SF))⟦(1 : ℤ)⟧' = 𝟙 _ :=
    ((shiftFunctor _ (1 : ℤ)).map_comp _ _).symm.trans ((cga (shiftFunctor _ (1 : ℤ)).map
      ((Q.map_comp _ _).symm.trans ((cga Q.map s).trans (Q.map_id _)))).trans
      ((shiftFunctor _ (1 : ℤ)).map_id _))
   have hew : e ≫ wC = wC := (assoc l c wC).trans ((cga (l ≫ ·) zj).trans
     ((assoc _ _ _).symm.trans ((cga (· ≫ _) zm).trans
      ((assoc _ _ _).trans ((cga (wC ≫ ·) zi).trans (comp_id wC))))))
   let η : C' ⟶ C' := 𝟙 C' - e
   obtain ⟨ξ0, hξ0⟩ := yE2 _ (rDT _ zf) η (by
    change vC ≫ (𝟙 C' - e) = 0; rw [comp_sub, comp_id, hve, sub_self])
   have hηw : η ≫ wC = 0 := by
    change (𝟙 C' - e) ≫ wC = 0; rw [sub_comp, id_comp, hew, sub_self]
   have z8 : l ≫ (c ≫ (𝟙 C' + η)) = 𝟙 C' := by
    have zl : (𝟙 C' - e) ≫ (𝟙 C' - e) = 0 :=
     ((cga (η ≫ ·) (hξ0 : η = wC ≫ ξ0)).trans (assoc η wC ξ0).symm).trans
      ((cga (· ≫ ξ0) hηw).trans zero_comp)
    have h1 : e ≫ (𝟙 C' + η) = e + (e - e ≫ e) := by
     dsimp only [η]; rw [comp_add, comp_id, comp_sub, comp_id]
    have h2 : (𝟙 C' - e) ≫ (𝟙 C' - e) = 𝟙 C' - e - (e - e ≫ e) := by
     rw [sub_comp, id_comp, comp_sub, comp_id]
    refine (assoc l c _).symm.trans ?_; change e ≫ (𝟙 C' + η) = 𝟙 C'
    rw [h1, show e + (e - e ≫ e) = 𝟙 C' - (𝟙 C' - e - (e - e ≫ e)) by abel, ← h2,
     zl, sub_zero]
   have j : ∀ n, MFn A (SF.X n) ∧ Projective A (SF.X n) := fun n ↦ if hn : n = b then by
     subst hn; let e := (sObX b Fb).symm.toLinearEquiv
     exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩
    else qaa _ (sZrX b Fb n hn)
   have o : ∀ n, n ≠ b → IsZero (SF2.X n) := fun n hn ↦ by
    rw [IsZero.iff_id_eq_zero]; have hz := (sZrX b Fb n hn).eq_of_src (𝟙 _) 0
    exact mhx (lme fun p ↦ pex (cga (fun g ↦ g p.1) hz) (cga (fun g ↦ g p.2) hz))
   have zu : ∀ n, n < a ∨ b < n → IsZero (W.X n) := fun n hn ↦
    (mappingCone.isZero_X_iff u2 n).mpr ⟨o (n + 1) (by omega), hPb n hn⟩
   have z3 : ∀ n, MFn A (W.X n) ∧ Projective A (W.X n) := fun n ↦ by
    have ⟨_, _⟩ := j (n + 1); have ⟨_, _⟩ := hPfp n
    have h2 : MFn A (↥(SF.X (n + 1)) × ↥(SF.X (n + 1))) ∧ Projective A
      (↥(SF.X (n + 1)) × ↥(SF.X (n + 1))) :=
     ⟨inferInstance, inferInstance⟩
    have _ : MFn A (SF2.X (n + 1)) := h2.1; have _ : Projective A (SF2.X (n + 1)) := h2.2
    let e := (qb2 u2 n).symm; exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩
   have k : Surjective (W.d (b - 1) b) := fun w ↦ by
    obtain ⟨H⟩ := qaj (f := ε + δ) (g := 𝟙 P)
     (by rw [Q.map_add, Q.map_id, hε, hδ, add_sub_cancel])
    have hc := H.comm b
    rw [dNext_eq H.hom (show (up ℤ).Rel b (b + 1) from rfl), prevD_eq H.hom
     (show (up ℤ).Rel (b - 1) b from sub_add_cancel b 1),
     (hPb (b + 1) (by dsimp [b]; omega)).eq_of_tgt (P.d b (b + 1)) 0, zero_comp, zero_add] at hc
    let y := (mappingCone.snd u2).v b b (add_zero b) w
    have hw : w = (mappingCone.inr u2).f b y := by
     have zs := mappingCone.id_X u2 b (b + 1) rfl
     rw [(o (b + 1) (by omega)).eq_of_tgt ((mappingCone.fst u2).1.v b (b + 1) rfl) 0,
      zero_comp, zero_add] at zs
     exact (cga (fun g ↦ g w) zs).symm
    let v := (sObX b Fb).inv (iPb y); let vv : SF2.X b := (v, v)
    have huP : uP.f b v = y := by
     dsimp [uP, v]; rw [qam]; simpa using cga (fun g ↦ g y) zc
    have hy : u2.f b vv - P.d (b - 1) b (H.hom b (b - 1) y) = y := by
     have hu2 : u2.f b vv = (ε.f b + δ.f b) y := by
      change ε.f b (uP.f b v) + δ.f b (uP.f b v) = _; rw [huP]; rfl
     have hcy : (ε.f b + δ.f b) y = P.d (b - 1) b (H.hom b (b - 1) y) + y := cga (fun g ↦ g y)
      hc
     rw [hu2, hcy]; abel
    refine ⟨(mappingCone.inl u2).v b (b - 1) (by omega) vv - (mappingCone.inr u2).f (b - 1)
     (H.hom b (b - 1) y), ?_⟩
    have h1 := cga (fun g ↦ g vv)
     (mappingCone.inl_v_d u2 b (b - 1) (b + 1) (by omega) (by omega))
    rw [(o (b + 1) (by omega)).eq_of_tgt (SF2.d b (b + 1)) 0, zero_comp, sub_zero] at h1
    have h2 := cga (fun g ↦ g (H.hom b (b - 1) y)) (mappingCone.inr_f_d u2 (b - 1) b)
    rw [map_sub]
    change ((mappingCone.inl u2).v b (b - 1) (by omega) ≫ (mCne u2).d (b - 1) b) vv -
     ((mappingCone.inr u2).f (b - 1) ≫ (mCne u2).d (b - 1) b) (H.hom b (b - 1) y) = w
    rw [h1, h2]; exact ((map_sub ((mappingCone.inr u2).f b).hom _ _).symm.trans
     (cga ((mappingCone.inr u2).f b) hy)).trans hw.symm
   let W' := qbp W (b - 1)
   have _ : QuasiIso (qaP W (b - 1)) := qbq W (b - 1) fun n hn ↦
    (qg W n).mpr fun y _ ↦ if hnb : n = b then by subst hnb; exact k y
     else ⟨0, (map_zero _).trans (cga (fun g ↦ g y) ((zu n (by omega)).eq_of_src 0 (𝟙 _)))⟩
   let z0 : Q.obj W ≅ Q.obj W' := (asIso (Q.map (qaP W (b - 1)))).symm
   have zo : ∀ n, n < a ∨ a + (m : ℤ) < n → IsZero (W'.X n) := fun n hn ↦
    if hgt : b - 1 < n then qae W (b - 1) n hgt
    else by
     rw [IsZero.iff_id_eq_zero]; exact mhx (lme fun x ↦ sex
      (cga (fun g ↦ g x.1) ((zu n (by omega)).eq_of_src (𝟙 _) 0)))
   have zb : ∀ n, MFn A (W'.X n) ∧ Projective A (W'.X n) := fun n ↦ if hlt : n < b - 1 then by
     have ⟨_, _⟩ := z3 n
     let e : ↥(W.X n) ≃ₗ[A] ↥(W'.X n) :=
      ((LinearEquiv.ofEq _ _ (show qA W (b - 1) n = ⊤ from if_pos hlt)).trans
       Submodule.topEquiv).symm
     exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩
    else if zt : n = b - 1 then by
     subst zt; have zh : b - 1 + 1 = b := sub_add_cancel b 1
     let d0 := (W.d (b - 1) (b - 1 + 1)).hom
     have hs' : Surjective d0 :=
      (show ∀ q : ℤ, q = b → Surjective (W.d (b - 1) q) by rintro _ rfl; exact k) (b - 1 + 1)
       zh
     have ⟨_, _⟩ := z3 (b - 1); have _ := (z3 (b - 1 + 1)).2
     obtain ⟨σ, hσ⟩ := Module.projective_lifting_property d0 LinearMap.id hs'
     let pK : ↥(W.X (b - 1)) →ₗ[A] ker d0 := codRestrict _ (LinearMap.id - σ.comp d0)
      fun x ↦ mem_ker.mpr (by
       rw [LinearMap.sub_apply, map_sub]; exact sub_eq_zero.mpr
        (cga (fun g ↦ g (d0 x)) hσ).symm)
     have zr : pK.comp (ker d0).subtype = LinearMap.id := lme fun ⟨x, hx⟩ ↦ sex (by
       change x - σ (d0 x) = x; rw [mem_ker.mp hx, map_zero, sub_zero])
     have _ : MFn A (ker d0) := Module.Finite.of_surjective pK
      fun z ↦ ⟨z.1, cga (fun g ↦ g z) zr⟩
     have _ : Projective A (ker d0) := Projective.of_split (ker d0).subtype pK zr
     let e : ↥(ker d0) ≃ₗ[A] ↥(W'.X (b - 1)) :=
      (LinearEquiv.ofEq _ _ (by
        dsimp only [qA, d0]; rw [if_neg (lt_irrefl _), dif_pos rfl]; rfl)).symm
     exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩
    else qaa _ (qae W (b - 1) n (by omega))
   obtain ⟨T', z6, z2, ⟨t⟩⟩ := ih_bd a W' zo zb C' (l ≫ z0.hom) (z0.inv ≫ c ≫ (𝟙 C' + η))
    ((assoc l z0.hom _).trans ((cga (l ≫ ·) (z0.hom_inv_id_assoc _)).trans z8))
   have _ := qa6 T' (a + (m : ℤ)) (fun n hn ↦ z6 n (Or.inr hn)) fun n ↦ (z2 n).2
   let z4 := (Q.commShiftIso (1 : ℤ)).app SF
   obtain ⟨ω, hω⟩ := qt T' (SF⟦(1 : ℤ)⟧) (t.inv ≫ wC ≫ z4.inv); have zw := rDT _ (rDT _ zf)
   have hTω := mTD ω; have zp : wC ≫ z4.inv = t.hom ≫ Q.map ω := by rw [hω, hom_inv_id_assoc]
   obtain ⟨zx, hf1, hf2⟩ := cDT _ _ zw hTω t.hom z4.inv zp
   let z7 : C⟦(1 : ℤ)⟧ ⟶ Q.obj (mCne ω) := zx
   let φT := Triangle.homMk _ _ t.hom z4.inv zx zp hf1 hf2
   have hφ1 : IsIso φT.hom₁ := (inferInstance : IsIso t.hom)
   have hφ2 : IsIso φT.hom₂ := (inferInstance : IsIso z4.inv)
   have za : IsIso z7 := isIso₃_of_isIso₁₂ φT zw hTω hφ1 hφ2
   refine ⟨(mCne ω)⟦(-1 : ℤ)⟧, fun n hn ↦ (mappingCone.isZero_X_iff ω (n + -1)).mpr
     ⟨z6 (n + -1 + 1) (by dsimp only [b] at hn; omega), sZrX b Fb (n + -1 + 1) (by
                          intro zt; have hbm : b = a + ((m + 1 : ℕ) : ℤ) := rfl; omega)⟩,
    fun n ↦ ?_,
    ⟨(shiftEquiv _ (1 : ℤ)).unitIso.app C ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso
     (@asIso _ _ _ _ z7 za) ≪≫
     ((Q.commShiftIso (-1 : ℤ)).app (mCne ω)).symm⟩⟩
   have ⟨_, _⟩ := z2 (n + -1 + 1); have ⟨_, _⟩ := j (n + -1 + 1)
   have _ : MFn A ((SF⟦(1 : ℤ)⟧).X (n + -1)) := ‹_›
   have _ : Projective A ((SF⟦(1 : ℤ)⟧).X (n + -1)) := ‹_›; let e := (qb2 ω (n + -1)).symm
   exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩) m

private noncomputable def qE {k : Type u} [CRg k] (B : Type u) [Ring B] [Algebra k B] [HDC B] :
  B ≃ₗ[k] End ((sFun B 0).obj (of B B)) :=
 (LinearEquiv.ofBijective
  { toFun := fun b : B ↦ LinearMap.mk ⟨(· * b), fun x y ↦ add_mul x y b⟩
     fun a x ↦ mul_assoc a x b
    map_add' := fun b1 b2 ↦ lme (fun x ↦ mul_add x b1 b2)
    map_smul' := fun r b ↦ lme (fun x ↦ by
     change x * (r • b) = r • (x * b)
     rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes r x, mul_assoc]) }
  ⟨fun b1 b2 h ↦ by simpa [one_mul] using cga (fun g : B →ₗ[B] B ↦ g 1) h,
   fun g ↦ ⟨g 1, lme (fun x ↦ by
    change x * g 1 = g x; rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one])⟩⟩).trans
  (qaE B)

private lemma qan (B : Type u) [Ring B] [HDC B] (n : ℤ) (hn : n ≠ 0) (f : (sFun B 0).obj (of B B) ⟶
   ((sFun B 0).obj (of B B))⟦n⟧) :
  f = 0 := by
 let P := q7 (of B B) 0
 let e0 : (sFun B 0).obj (of B B) ≅ Q.obj
   P :=
  (sIso B 0).app (of B B)
 let e1 : ((sFun B 0).obj (of B B))⟦n⟧ ≅ Q.obj (P⟦n⟧) := (shiftFunctor _ n).mapIso e0 ≪≫
  ((Q.commShiftIso n).app P).symm
 have _ : P.IsKProjective := qbG (of B B) 0; obtain ⟨φ, hφ⟩ := qt P (P⟦n⟧) (e0.inv ≫ f ≫ e1.hom)
 have hφ0 : φ = 0 := by
  apply che; intro m
  by_cases hm : m = 0
  · subst hm
    exact (sZrX 0 (of B B) (0 + n) (by omega)).eq_of_tgt _ _
  · exact (sZrX 0 (of B B) m hm).eq_of_src _ _
 rw [hφ0, Q.map_zero] at hφ; rw [← cEp e0.inv, ← cMn e1.hom, comp_zero, zero_comp, assoc]
 exact hφ.symm

theorem derivedEquivalent_exists_tiltingComplex {k : Type u} [CommRing k]
    (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} A)]
    [HasDerivedCategory.{u + 1} (ModuleCat.{u} B)]
    (hAB : DerivedEquivalent k A B) :
    ∃ (T : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ),
      IsTiltingComplex A T a b ∧ Nonempty (B ≃ₗ[k] End (Q.obj T)) := by
 obtain ⟨E, hcs, htr, d⟩ := hAB; let _ := hcs; have _ := htr; have _ := d
 let _ : E.inverse.CommShift ℤ := E.commShiftInverse ℤ
 have _ : E.CommShift ℤ := E.commShift_of_functor ℤ
 have _ : E.inverse.IsTriangulated := E.toAdjunction.isTriangulated_rightAdjoint
 have _ : E.inverse.Linear k := inferInstance; let B0 := (sFun B 0).obj (of B B)
 let X0 := E.inverse.obj B0; have z1 : qw X0 := qaM E.inverse (qaD B)
 obtain ⟨F, iF, rF, hF, c⟩ := qb4 X0 z1; have z6 := qaN hF; obtain ⟨a, b, _, hab, hFb, _⟩ := hF
 obtain ⟨T, za, z2, ⟨z⟩⟩ := qb7 (b - a).toNat a F (fun n hn ↦ hFb n (by omega)) z6 X0 iF rF c
 have t : a + (((b - a).toNat : ℤ)) = b := by omega
 rw [t] at za
 have w : ∀ n : ℤ, n ≠ 0 → ∀ f : Q.obj T ⟶ (Q.obj T)⟦n⟧, f = 0 := fun n hn f ↦ by
  let j : E.functor.obj (Q.obj T) ≅ B0 := E.functor.mapIso z.symm ≪≫ E.counitIso.app B0
  let zb : E.functor.obj ((Q.obj T)⟦n⟧) ≅ B0⟦n⟧ := (E.functor.commShiftIso n).app _ ≪≫
   (shiftFunctor _ n).mapIso j
  have h0 : j.inv ≫ E.functor.map f ≫ zb.hom = 0 := qan B n hn _
  have hEf : E.functor.map f = 0 := by
   rw [← cEp j.inv, ← cMn zb.hom, comp_zero, zero_comp, assoc]; exact h0
  exact E.functor.map_injective (hEf.trans (Functor.map_zero E.functor _ _).symm)
 have z0 : ∀ (P : ObjP (DCat A)), P.IsTriangulated → (∀ X Y : DCat A, ∀ (i : X ⟶ Y) (r : Y ⟶ X), i
    ≫ r = 𝟙 X → P Y → P X) →
   P (Q.obj T) →
   P ((sFun A 0).obj (of A A)) := by
  intro P hPtr hPret hPT; have _ := hPtr; let PB : ObjP (DCat B) := P.inverseImage E.inverse
  have z8 : ∀ {X Y}, (X ≅ Y) → PB X → PB Y := fun e hX ↦ hPret _ _ (E.inverse.map e.inv)
   (E.inverse.map e.hom)
    (by rw [← E.inverse.map_comp, e.inv_hom_id, E.inverse.map_id]) hX
  have o : PB.IsTriangulated :=
   { exists_zero := by
      obtain ⟨Z0, hZ0, z3⟩ := (inferInstance : P.ContainsZero).exists_zero
      let ZB : DCat B := Q.obj (q7 (of B PUnit.{u + 1}) 0)
      have z9 : IsZero ZB := by
       rw [IsZero.iff_id_eq_zero, ← Q.map_id, ← Q.map_zero]
       congr 1; refine che _ _ (fun m ↦ ?_)
       by_cases hm : m = 0
       · subst hm; refine mhx (lme (fun u ↦ ?_))
         let eP := sObX 0 (of B PUnit.{u + 1}); exact (mmi eP.hom).mp inferInstance (elim _ _)
       · exact (sZrX 0 _ m hm).eq_of_src _ _
      refine ⟨ZB, z9, ?_⟩
      have he : Z0 ≅ E.inverse.obj ZB := hZ0.iso (E.inverse.map_isZero z9)
      exact hPret _ _ he.inv he.hom he.inv_hom_id z3
     isStableUnderShiftBy := fun s ↦ ⟨fun X hX ↦ by
      have hs : P ((E.inverse.obj X)⟦s⟧) := P.le_shift s _ hX
      let es : (E.inverse.obj X)⟦s⟧ ≅ E.inverse.obj (X⟦s⟧) :=
       ((E.inverse.commShiftIso s).app X).symm
      exact hPret _ _ es.inv es.hom es.inv_hom_id hs⟩
     ext₂' := fun Tr hTr h1 h3 ↦ by
      obtain ⟨Y, hY, ⟨eY⟩⟩ := P.ext_of_isTriangulatedClosed₂' (E.inverse.mapTriangle.obj Tr)
       (E.inverse.map_distinguished Tr hTr) h1 h3
      exact ⟨Tr.obj₂, hPret _ _ eY.hom eY.inv eY.hom_inv_id hY, ⟨Iso.refl _⟩⟩ }
  have y : ∀ X Y : DCat B, ∀ (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → PB Y → PB
    X := fun X Y i r hir hY ↦
   hPret _ _ (E.inverse.map i) (E.inverse.map r)
    (by rw [← E.inverse.map_comp, hir, E.inverse.map_id]) hY
  have z5 : PB B0 := hPret X0 (Q.obj T) z.hom z.inv z.hom_inv_id hPT
  let A0 := (sFun A 0).obj (of A A); have l : qw (E.functor.obj A0) := qaM E.functor (qaD A)
  obtain ⟨FB, iFB, rFB, hFB, v⟩ := qb4 (E.functor.obj A0) l
  have z4 : PB (Q.obj FB) := qbQ PB o y z5 hFB
  have p : PB (E.functor.obj A0) := y _ _ iFB rFB v z4
  exact hPret A0 (E.inverse.obj (E.functor.obj A0)) (E.unitIso.hom.app A0) (E.unitIso.inv.app A0)
   (Iso.hom_inv_id_app E.unitIso A0) p
 let z7 : End B0 ≃ₗ[k] End (Q.obj T) :=
  { toFun := fun g ↦ z.inv ≫ E.inverse.map g ≫ z.hom
    invFun := fun h ↦ E.inverse.preimage (z.hom ≫ h ≫ z.inv)
    map_add' := fun _ _ ↦ by rw [E.inverse.map_add, add_comp, comp_add]
    map_smul' := fun r g ↦ by
     rw [RingHom.id_apply, Functor.Linear.map_smul (F := E.inverse) g r, Linear.smul_comp,
      Linear.comp_smul]
    left_inv := fun g ↦ by
     have h1 : z.hom ≫ (z.inv ≫ E.inverse.map g ≫ z.hom) ≫ z.inv = E.inverse.map g := by
      simp
     exact E.inverse.map_injective (by rw [E.inverse.map_preimage, h1])
    right_inv := fun h ↦ by simp }
 exact ⟨T, a, b, ⟨hab, za, z2, w, z0⟩, ⟨(qE B).trans z7⟩⟩

theorem derivedEquivalent_hasFiniteFlatDim {k : Type u} [CommRing k]
    (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B] [Algebra k B]
    (hA : Module.Flat k A) (hAB : DerivedEquivalent k A B) :
    HasFiniteFlatDim k B := by
 let _ : HDC A := HasDerivedCategory.standard (MCat A)
 let _ : HDC B := HasDerivedCategory.standard (MCat B)
 obtain ⟨T, a, b, hT, hB⟩ := derivedEquivalent_exists_tiltingComplex A B hAB
 exact ⟨(b - a).toNat, tiltingComplex_hasFlatDimLE A B T a b hA hT hB⟩

private lemma qbl (A : Type u) [Ring A] [HDC A] : (ibC (A := A)).IsTriangulated := by
 let Z0 : DCat A := Q.obj (q7 (of A PUnit.{u + 1}) 0)
 have r : IsZero Z0 := by
  rw [IsZero.iff_id_eq_zero, ← Q.map_id, ← Q.map_zero]; congr 1; apply che; intro n
  by_cases hn : n = 0
  · subst hn
    apply mhx; refine lme (fun x ↦ ?_)
    let eP := sObX 0 (of A PUnit.{u + 1}); exact (mmi eP.hom).mp inferInstance (elim _ _)
  · exact (sZrX 0 _ n hn).eq_of_src _ _
 have v : ∀ (s : ℤ) (X : DCat A), ibC X → ibC (X⟦s⟧) := by
  intro s X ⟨N, hN⟩
  refine ⟨N + s.natAbs, fun n hn ↦ ?_⟩
  have k : (N : ℤ) < |n + s| := by
   have hs : (s.natAbs : ℤ) = |s| := Int.natCast_natAbs s; have t := abs_add_le (n + s) (-s)
   rw [add_neg_cancel_right, abs_neg] at t; push_cast at hn; omega
  let K := Q.objPreimage X; let eX : Q.obj K ≅ X := Q.objObjPreimageIso X
  have hK : IsZero (K.homology (n + s)) := (qK eX (n + s)).mp (hN (n + s) k)
  have c : IsZero ((K⟦s⟧).homology n) := by
   rw [qg] at hK ⊢; intro x hx
   have l : K.d (n + s) (n + s + 1) x = 0 := by
    have h0 : (s.negOnePow : ℤ) • K.d (n + s) (n + 1 + s) x = 0 := hx
    have h1 : K.d (n + s) (n + 1 + s) x = 0 := by
     have := cga (fun z ↦ (s.negOnePow : ℤ) • z) h0
     rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul,
      smul_zero] at this
     exact this
    have w : ∀ q : ℤ, q = n + s + 1 → K.d (n + s) q x = 0 → K.d (n + s) (n + s + 1) x = 0 :=
     by rintro _ rfl h; exact h
    exact w _ (by ring) h1
   obtain ⟨a, ha⟩ := hK x l
   let a' : K.X (n - 1 + s) :=
    (eqToIso (cga K.X (show n - 1 + s = n + s - 1 from by ring))).inv ((s.negOnePow : ℤ) • a)
   refine ⟨a', ?_⟩
   change (s.negOnePow : ℤ) • K.d (n - 1 + s) (n + s) a' = x; let xu : K.X (n + s) := x
   have e : K.d (n - 1 + s) (n + s) a' = (s.negOnePow : ℤ) • xu := by
    have w : ∀ (q : ℤ) (hq : q = n + s - 1), K.d q (n + s)
      ((eqToIso (cga K.X hq)).inv ((s.negOnePow : ℤ) • a)) = (s.negOnePow : ℤ) •
       xu := by
     rintro _ rfl; change K.d (n + s - 1) (n + s) ((s.negOnePow : ℤ) • a) = _
     rw [map_zsmul]; exact cga ((s.negOnePow : ℤ) • ·) ha
    exact w _ (by ring)
   change (s.negOnePow : ℤ) • K.d (n - 1 + s) (n + s) a' = xu
   rw [e, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
  exact (qK ((Q.commShiftIso s).app K ≪≫ (shiftFunctor _ s).mapIso eX) n).mpr c
 exact
  { exists_zero := ⟨Z0, r, ⟨0, fun n _ ↦ (homologyFunctor _ n).map_isZero r⟩⟩
    isStableUnderShiftBy := fun s ↦ ⟨v s⟩
    ext₂' := fun T hT ⟨N1, hN1⟩ ⟨N3, hN3⟩ ↦ ⟨T.obj₂, ⟨max N1 N3, fun n hn ↦ by
      have i := (hFn A n).map_distinguished_exact T hT
      have o : IsZero ((homologyFunctor _ n).obj T.obj₁) := hN1 n
       (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left N1 N3)) hn)
      have p : IsZero ((homologyFunctor _ n).obj T.obj₃) := hN3 n
       (lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right N1 N3)) hn)
      rw [IsZero.iff_id_eq_zero]; apply mhx; refine lme (fun x ↦ ?_)
      obtain ⟨y, hy⟩ := (qbs _).mp i x (cga (fun g ↦ g x) (p.eq_of_tgt _ 0))
      have j : ((shortComplexOfDistTriangle T hT).map
        (homologyFunctor _ n)).f = 0 := o.eq_of_src _ 0
      have m : ((shortComplexOfDistTriangle T hT).map
        (homologyFunctor _ n)).f y = 0 := by rw [j]; rfl
      exact hy.symm.trans m⟩, ⟨Iso.refl _⟩⟩ }

private lemma qbc {k : Type u} [CRg k] (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B]
  [Algebra k B]
  (hAB : DerivedEquivalent k A B) :
  BoundedDerivedEquivalent k A B := by
 intro _ _ htrA htrB; obtain ⟨E, hcs, htr, z6⟩ := hAB; let _ := hcs; have _ := htr; have _ := z6
 let _ : E.inverse.CommShift ℤ := E.commShiftInverse ℤ
 have _ : E.CommShift ℤ := E.commShift_of_functor ℤ
 have _ : E.inverse.IsTriangulated := E.toAdjunction.isTriangulated_rightAdjoint
 have _ : E.inverse.Linear k := inferInstance
 have s : ∀ {R1 R2 : Type u} [Ring R1] [Ring R2] [HDC R1] [HDC R2] (G : DCat R1 ≌ DCat R2)
   [G.functor.CommShift ℤ] [G.inverse.CommShift ℤ] [G.CommShift ℤ]
   [G.functor.IsTriangulated] [G.inverse.IsTriangulated]
   (X : DCat R1),
   ibC X → ibC (G.functor.obj X) := by
  intro R1 R2 _ _ _ _ G _ _ _ _ _ X ⟨NX, hNX⟩; let z5 := (sFun R2 0).obj (of R2 R2)
  obtain ⟨F, iF, rF, hF, z7⟩ := qb4 (G.inverse.obj z5) (qaM G.inverse (qaD R2))
  have _ : F.IsKProjective := qbH hF; obtain ⟨a, b, _, _, z3, _⟩ := hF
  let M : ℕ := NX + max a.natAbs b.natAbs
  refine ⟨M, fun n hn ↦ ?_⟩
  let Y := G.functor.obj X
  have z0 : ∀ f : z5 ⟶ Y⟦n⟧, f = 0 := fun f ↦ by
   let g : G.inverse.obj z5 ⟶ X⟦n⟧ := G.inverse.map f ≫ (G.inverse.commShiftIso n).hom.app Y ≫
    (G.unitIso.inv.app X)⟦n⟧'
   let K := Q.objPreimage X; let z4 : Q.obj K ≅ X := Q.objObjPreimageIso X
   let K' := qbp K (NX : ℤ)
   have j : QuasiIso (qaP K (NX : ℤ)) := qbq K (NX : ℤ) (fun m hm ↦ by
     have hm' : (NX : ℤ) < |m| := by rw [abs_of_pos (by omega)]; exact hm
     exact (qK z4 m).mp (hNX m hm'))
   have _ : QuasiIso (qaP K (NX : ℤ)) := j
   let t : X⟦n⟧ ≅ Q.obj (K'⟦n⟧) := (shiftFunctor _ n).mapIso
    (z4.symm ≪≫ (asIso (Q.map (qaP K (NX : ℤ)))).symm) ≪≫ ((Q.commShiftIso n).app K').symm
   obtain ⟨φ, hφ⟩ := qt F (K'⟦n⟧) (rF ≫ g ≫ t.hom)
   have hQφ : Q.map φ = 0 := by
    by_cases e : 0 ≤ n
    · have hφ0 : φ = 0 := by
       apply che; intro m
       by_cases hm : a ≤ m ∧ m ≤ b
       · have hgt : (NX : ℤ) < m + n := by
          have ha : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
          have hb' : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
          have : (M : ℤ) < n := by rwa [abs_of_nonneg e] at hn
          dsimp [M] at this; omega
         exact (qae K (NX : ℤ) (m + n) hgt).eq_of_tgt _ _
       · exact (z3 m (by omega)).eq_of_src _ _
      rw [hφ0, Q.map_zero]
    · have l : ∀ q : ℤ, q < -(NX : ℤ) → IsZero (K'.homology q) := fun q hq ↦ by
       have zc : IsZero (K.homology q) := (qK z4 q).mp
         (hNX q (by rw [abs_of_neg (by omega)]; omega))
       obtain ⟨_, hI⟩ := (qv (qaP K (NX : ℤ))).mp j; rw [qg] at zc ⊢; intro z hz
       exact hI q z hz (zc z.1 (cga Subtype.val hz))
      have hbn : b + n < -(NX : ℤ) := by
       have ha : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
       have hb' : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
       have : (M : ℤ) < -n := by rwa [abs_of_neg (by omega)] at hn
       dsimp [M] at this; omega
      let A' := qbp (K'⟦n⟧) b
      have v : ∀ m : ℤ, IsZero (A'.homology m) := fun m ↦ by
       rw [qg]
       by_cases zb : m ≤ b
       · intro z hz
         have hzm : (K'⟦n⟧).d m (m + 1) z.1 = 0 := cga Subtype.val hz
         have hKz : K'.d (m + n) (m + n + 1) z.1 = 0 := by
          have h0 : (n.negOnePow : ℤ) • K'.d (m + n) (m + 1 + n) z.1 = 0 := hzm
          have h1 : K'.d (m + n) (m + 1 + n) z.1 = 0 := by
           have := cga (fun w ↦ (n.negOnePow : ℤ) • w) h0
           rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul,
            smul_zero] at this
           exact this
          have y : ∀ q : ℤ, q = m + n + 1 → K'.d (m + n) q z.1 = 0 → K'.d (m + n) (m + n + 1)
            z.1 = 0 := by
           rintro _ rfl h; exact h
          exact y _ (by ring) h1
         obtain ⟨c, hc⟩ := (qg K' (m + n)).mp (l (m + n) (by omega)) z.1 hKz
         let c' : K'.X (m - 1 + n) :=
          (eqToIso (cga K'.X (show m - 1 + n = m + n - 1 from by ring))).inv
           ((n.negOnePow : ℤ) • c)
         have hcm : c' ∈ qA (K'⟦n⟧) b (m - 1) := by
          have z2 : m - 1 < b := by omega
          simp only [qA, if_pos z2]; trivial
         refine ⟨⟨c', hcm⟩, sex ?_⟩
         let zv : K'.X (m + n) := z.1
         change (n.negOnePow : ℤ) • K'.d (m - 1 + n) (m + n) c' = zv
         have hdc : K'.d (m - 1 + n) (m + n) c' = (n.negOnePow : ℤ) • zv := by
          have y : ∀ (q : ℤ) (hq : q = m + n - 1), K'.d q (m + n)
            ((eqToIso (cga K'.X hq)).inv ((n.negOnePow : ℤ) • c)) = (n.negOnePow : ℤ) •
             zv := by
           rintro _ rfl; change K'.d (m + n - 1) (m + n) ((n.negOnePow : ℤ) • c) = _
           rw [map_zsmul]; exact cga ((n.negOnePow : ℤ) • ·) hc
          exact y _ (by ring)
         rw [hdc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul]
       · intro z _
         exact ⟨0, by
          rw [map_zero]
          exact cga (fun g ↦ g z) ((qae (K'⟦n⟧) b m (by omega)).eq_of_src 0 (𝟙 _))⟩
      have hφ_mem : ∀ (m : ℤ) (x : F.X m), φ.f m x ∈ qA (K'⟦n⟧) b m := fun m x ↦ by
       by_cases z2 : m < b
       · simp only [qA, if_pos z2, mem_top]
       · by_cases zb : m = b
         · subst zb
           simp only [qA, if_neg (lt_irrefl m), dif_pos rfl, eqToIso_refl, Iso.refl_hom,
            ModuleCat.hom_id, Submodule.comap_id, mem_ker]
           have hc := cga (fun g ↦ g x) (φ.comm m (m + 1))
           change (φ.f m ≫ (K'⟦n⟧).d m (m + 1)) x = 0; rw [hc]
           have hdx : F.d m (m + 1) x = 0 := cga (fun g ↦ g x)
            ((z3 (m + 1) (by omega)).eq_of_tgt _ 0)
           change φ.f (m + 1) (F.d m (m + 1) x) = 0; rw [hdx, map_zero]
         · have hx0 : x = 0 := cga (fun g ↦ g x) ((z3 m (by omega)).eq_of_src (𝟙 _) 0)
           rw [hx0, map_zero]; exact szm _
      let φ' : F ⟶ A' :=
       { f := fun m ↦ ofHom (codRestrict _ (φ.f m).hom (hφ_mem m))
         comm' := fun m p _ ↦ mhx (lme (fun x ↦ sex (cga (fun g ↦ g x) (φ.comm m p)))) }
      have z8 : φ = φ' ≫ qaP (K'⟦n⟧) b := rfl; have z9 : IsZero (Q.obj A') := (qc5 A').mpr v
      rw [z8, Q.map_comp, z9.eq_of_tgt (Q.map φ') 0, zero_comp]
   have hg0 : g = 0 := by
    have h1 : iF ≫ rF ≫ g ≫ t.hom = 0 := by rw [← hφ, hQφ, comp_zero]
    rw [← assoc, z7, id_comp, ← cMn t.inv, assoc, t.hom_inv_id, comp_id, zero_comp] at h1
    exact h1
   have z1 : G.inverse.map f = 0 := by
    have hg1 : G.inverse.map f ≫ (G.inverse.commShiftIso n).hom.app Y = 0 := by
     rw [← cMn ((G.unitIso.inv.app X)⟦n⟧'), zero_comp, assoc]; exact hg0
    rwa [← cMn ((G.inverse.commShiftIso n).hom.app Y), zero_comp]
   exact G.inverse.map_injective (z1.trans (Functor.map_zero G.inverse _ _).symm)
  exact (qb6 Y n).mpr z0
 let FA : (@ibC A _ _).FullSubcategory ⥤ (@ibC B _ _).FullSubcategory := ObjectProperty.lift _
  ((@ibC A _ _).ι ⋙ E.functor) (fun X ↦ s E X.1 X.2)
 let FB : (@ibC B _ _).FullSubcategory ⥤ (@ibC A _ _).FullSubcategory := ObjectProperty.lift _
  ((@ibC B _ _).ι ⋙ E.inverse) (fun Y ↦ by
    let _ : E.symm.functor.CommShift ℤ := (inferInstance : E.inverse.CommShift ℤ)
    let _ : E.symm.inverse.CommShift ℤ := E.symm.commShiftInverse ℤ
    have _ : E.symm.CommShift ℤ := E.symm.commShift_of_functor ℤ
    have _ : E.symm.functor.IsTriangulated := (inferInstance : E.inverse.IsTriangulated)
    have _ : E.symm.inverse.IsTriangulated := E.symm.toAdjunction.isTriangulated_rightAdjoint
    exact s E.symm Y.1 Y.2)
 let EB : (@ibC A _ _).FullSubcategory ≌ (@ibC B _ _).FullSubcategory :=
  CategoryTheory.Equivalence.mk FA FB
   (NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (E.unitIso.app X.1))
    (fun f ↦ oHE _ (E.unitIso.hom.naturality f.hom)))
   (NatIso.ofComponents (fun Y ↦ ObjectProperty.isoMk _ (E.counitIso.app Y.1))
    (fun g ↦ oHE _ (E.counitIso.hom.naturality g.hom)))
 let za : FA.CommShift ℤ := inferInstance; have i : FA.IsTriangulated := inferInstance
 have o : EB.functor.Linear k :=
  ⟨fun f r ↦ oHE _ (Functor.Linear.map_smul (F := E.functor) f.hom r)⟩
 exact ⟨EB, za, i, o⟩

private lemma qaO {A : Type u} [Ring A] [HDC A] (M : MCat A) (d : ℤ) : ibC (Q.obj (q7 M d)) :=
 ⟨d.natAbs, fun n hn ↦ by
  have z : n ≠ d := by
   rintro rfl; rw [← Int.natCast_natAbs n] at hn; exact lt_irrefl _ hn
  have hK : IsZero ((q7 M d).homology n) := by
   rw [qg]; intro x _
   exact ⟨0, by
    rw [map_zero]
    exact cga (fun g ↦ g x) ((sZrX d M n z).eq_of_src 0 (𝟙 _))⟩
  exact (qK (Iso.refl _) n).mpr hK⟩

private lemma qbR {A : Type u} [Ring A] [HDC A]
  {ι : Type u} (M : ι → MCat A) (d : ℤ) :
  ibC (Q.obj (q9 (fun i ↦ q7 (M i) d))) :=
 ⟨d.natAbs, fun n hn ↦ by
  open scoped Classical in
  have z : n ≠ d := by
   rintro rfl; rw [← Int.natCast_natAbs n] at hn; exact lt_irrefl _ hn
  have hK : IsZero ((q9 (fun i ↦ q7 (M i) d)).homology n) := by
   rw [qg]; intro x _
   refine ⟨0, ?_⟩; rw [map_zero]
   refine dfe (fun i ↦ ?_)
   exact cga (fun g ↦ g (x.toFun i)) ((sZrX d (M i) n z).eq_of_src 0 (𝟙 _))
  exact (qK (Iso.refl _) n).mpr hK⟩

private lemma qc0 {k : Type u} [CRg k] (A : Type u) [Ring A] [Algebra k A] (B : Type u) [Ring B]
  [Algebra k B]
  (hA : Flat k A) (hAB : BoundedDerivedEquivalent k A B) :
  HasFiniteFlatDim k B := by
 let _ : HDC A := HasDerivedCategory.standard (MCat A)
 let _ : HDC B := HasDerivedCategory.standard (MCat B)
 have _ : (@ibC A _ _).IsTriangulated := qbl A; have _ : (@ibC B _ _).IsTriangulated := qbl B
 obtain ⟨EB, hcs, htr, y1⟩ := hAB; let _ := hcs; have _ := htr; have _ := y1
 let _ : EB.inverse.CommShift ℤ := EB.commShiftInverse ℤ
 have _ : EB.CommShift ℤ := EB.commShift_of_functor ℤ
 have _ : EB.inverse.Linear k := inferInstance; let zq : DCat B := (sFun B 0).obj (of B B)
 have yb : ibC zq := by
  obtain ⟨N, hN⟩ := qaO (of B B) 0
  exact ⟨N, fun n hn ↦ IsZero.of_iso (hN n hn) ((homologyFunctor _ n).mapIso
    (((singleFunctorIsoCompQ _ 0).app (of B B)).symm))⟩
 let B0 : (@ibC B _ _).FullSubcategory := ⟨zq, yb⟩
 let X0 : (@ibC A _ _).FullSubcategory := EB.inverse.obj B0; let X := Q.objPreimage X0.1
 let zg : Q.obj X ≅ X0.1 := Q.objObjPreimageIso X0.1; obtain ⟨M, yh⟩ := X0.2
 have hM : ∀ n : ℤ, (M : ℤ) < |n| → IsZero (X.homology n) := fun n hn ↦ (qK zg n).mp (yh n hn)
 have y6 : qO X0.1 := fun {ι} _ Mi d f ↦ by
  let K : ι → CCpx A := fun i ↦ q7 (Mi i) d
  let y : ι → (@ibC A _ _).FullSubcategory := fun i ↦ ⟨Q.obj (K i), qaO (Mi i) d⟩
  let w : (@ibC A _ _).FullSubcategory := ⟨Q.obj (q9 K), qbR Mi d⟩
  let cA : Cofan y := Cofan.mk w (fun i ↦ homMk (Q.map (q0 K i)))
  have hcA : IsColimit cA :=
   let o := qh K
   Cofan.IsColimit.mk _ (fun s ↦ homMk (o.desc (Cofan.mk s.pt.1 (fun i ↦ (s.inj i).hom))))
    (fun s i ↦ oHE _ (o.fac (Cofan.mk s.pt.1 (fun j ↦ (s.inj j).hom)) ⟨i⟩))
    (fun s m hm ↦ oHE _ (o.hom_ext (fun ⟨i⟩ ↦ (cga InducedCategory.Hom.hom (hm i)).trans
      (o.fac (Cofan.mk s.pt.1 (fun j ↦ (s.inj j).hom)) ⟨i⟩).symm)))
  let cB : Cofan (fun i ↦ EB.functor.obj (y i)) := Cofan.mk (EB.functor.obj w)
   (fun i ↦ EB.functor.map (cA.inj i))
  let z8 := isColimitOfPreserves EB.functor hcA
  let zs : ∀ s : Cofan (fun i ↦ EB.functor.obj (y i)), Cocone (Discrete.functor y ⋙ EB.functor)
    := fun s ↦
   { pt := s.pt
     ι := { app := fun ⟨j⟩ ↦ s.inj j
            naturality := fun ⟨_⟩ ⟨_⟩ f ↦ by cases Discrete.eq_of_hom f; simp } }
  have yf : IsColimit cB := Cofan.IsColimit.mk _ (fun s ↦ z8.desc (zs s))
   (fun s j ↦ z8.fac (zs s) ⟨j⟩) (fun s m hm ↦ z8.uniq (zs s) m fun ⟨j⟩ ↦ hm j)
  let L : ι → CCpx B :=
   fun i ↦ Q.objPreimage (EB.functor.obj (y i)).1
  let eL : ∀ i, Q.obj (L i) ≅ (EB.functor.obj (y i)).1 :=
   fun i ↦ Q.objObjPreimageIso _
  obtain ⟨NB, hNB⟩ := (EB.functor.obj w).2
  have zc : ibC (Q.obj (q9 L)) := ⟨NB, fun n hn ↦ by
    open scoped Classical in
    refine (qK (Iso.refl _) n).mpr ?_
    rw [qg]; intro x hx; let ze : Π₀ i : ι, ↥((L i).X n) := x
    have z3 : ∀ i : ι, ∃ b : (L i).X (n - 1), (L i).d (n - 1) n b = ze i := fun i ↦ by
     let z1 : w ⟶ y i := homMk (Q.map
      (qo (K := K) (fun j ↦ if h : j = i then eqToHom (by rw [h]) else 0)))
     have z7 : cA.inj i ≫ z1 = 𝟙 (y i) := oHE _ (by
      change Q.map (q0 K i) ≫ Q.map _ = 𝟙 (Q.obj (K i))
      rw [← Q.map_comp, qb, dif_pos rfl, eqToHom_refl, Q.map_id])
     have zj : (homologyFunctor _ n).map (EB.functor.map (cA.inj i)).hom ≫
       (homologyFunctor _ n).map (EB.functor.map z1).hom = 𝟙 _ := by
      rw [← Functor.map_comp]
      have h1 : (EB.functor.map (cA.inj i)).hom ≫ (EB.functor.map z1).hom = 𝟙
        (EB.functor.obj (y i)).1 :=
       cga InducedCategory.Hom.hom ((EB.functor.map_comp (cA.inj i) z1).symm.trans
         ((cga EB.functor.map z7).trans (EB.functor.map_id _)))
      rw [h1, CategoryTheory.Functor.map_id]
     have zy : IsZero ((homologyFunctor _ n).obj (EB.functor.obj (y i)).1) := by
      have h0 : (homologyFunctor _ n).map (EB.functor.map z1).hom = 0 := (hNB n hn).eq_of_src
       _ 0
      rw [IsZero.iff_id_eq_zero, ← zj, h0, comp_zero]
     have zx : IsZero ((L i).homology n) := (qK (eL i) n).mp zy
     exact (qg (L i) n).mp zx (ze i) (by
      have hxi : (((q9 L).d n (n + 1) x : Π₀ j, ↥((L j).X (n + 1))).toFun i) = 0 := by
       rw [hx]; rfl
      exact hxi)
    let bdf : Π₀ i : ι, ↥((L i).X (n - 1)) :=
     DFinsupp.mapRange (fun i (a : ↥((L i).X n)) ↦ if a = 0 then 0 else (z3 i).choose)
      (fun _ ↦ if_pos rfl) ze
    refine ⟨bdf, dfe (fun i ↦ ?_)⟩
    change (L i).d (n - 1) n (if ze i = 0 then 0 else (z3 i).choose) = ze i
    by_cases h0 : ze i = 0
    · rw [if_pos h0, h0, map_zero]
    · rw [if_neg h0]; exact (z3 i).choose_spec⟩
  let zd : (@ibC B _ _).FullSubcategory := ⟨Q.obj (q9 L), zc⟩
  let zh : Cofan (fun i ↦ EB.functor.obj (y i)) := Cofan.mk zd
   (fun i ↦ homMk ((eL i).inv ≫ Q.map (q0 L i)))
  have zi : IsColimit zh :=
   let o := qh L
   Cofan.IsColimit.mk _ (fun s ↦ homMk (o.desc (Cofan.mk s.pt.1
     (fun i ↦ (eL i).hom ≫ (s.inj i).hom))))
    (fun s i ↦ oHE _ (by
     dsimp [zh]; rw [assoc]
     have hf := o.fac (Cofan.mk s.pt.1 (fun j ↦ (eL j).hom ≫ (s.inj j).hom)) ⟨i⟩
     dsimp at hf; rw [hf, inv_hom_id_assoc]))
    (fun s m hm ↦ oHE _ (o.hom_ext (fun ⟨i⟩ ↦ by
     have ye := cga InducedCategory.Hom.hom (hm i); dsimp [zh] at ye ⊢
     rw [← cEp (eL i).inv, ← assoc, ye]
     have hf := o.fac (Cofan.mk s.pt.1 (fun j ↦ (eL j).hom ≫ (s.inj j).hom)) ⟨i⟩
     dsimp at hf; rw [hf, inv_hom_id_assoc])))
  let p : cB.pt ≅ zh.pt := yf.coconePointUniqueUpToIso zi
  let fB : B0 ⟶ zh.pt := EB.counitIso.inv.app B0 ≫ EB.functor.map (homMk f) ≫ p.hom
  obtain ⟨S, gB, hgB⟩ := qaD B _ _ (qh L) fB.hom
  let yd : ∀ i : ι, (@ibC B _ _).FullSubcategory := fun i ↦
   ⟨Q.obj (L i), by
    obtain ⟨Ni, hNi⟩ := (EB.functor.obj (y i)).2
    exact ⟨Ni, fun n hn ↦ IsZero.of_iso (hNi n hn) ((homologyFunctor _ n).mapIso (eL i))⟩⟩
  have zm : ∀ i : ι, Q.map (q0 L i) ≫ p.inv.hom = (eL i).hom ≫ (EB.functor.map (cA.inj i)).hom :=
    fun i ↦ by
   rw [← cEp (eL i).inv, ← assoc, ← assoc, (eL i).inv_hom_id, id_comp]
   exact cga InducedCategory.Hom.hom (yf.comp_coconePointUniqueUpToIso_inv zi ⟨i⟩)
  let zf : ∀ i : ι, B0 ⟶ EB.functor.obj (y i) :=
   fun i ↦ homMk (gB i ≫ (eL i).hom)
  let gA : ∀ i : ι, X0 ⟶ y i := fun i ↦ EB.inverse.map (zf i) ≫ EB.unitIso.inv.app (y i)
  let _ := yd
  refine ⟨S, fun i ↦ (gA i).hom, ?_⟩
  have y4 : EB.functor.map (homMk f : X0 ⟶ w) = EB.counitIso.hom.app B0 ≫ ∑ i ∈ S, zf i ≫
    EB.functor.map (cA.inj i) := by
   have h1 : fB.hom ≫ p.inv.hom = ∑ i ∈ S, (gB i ≫ (eL i).hom) ≫ (EB.functor.map (cA.inj i)).hom
     := by
    rw [hgB, sum_comp]
    refine sum_congr rfl (fun i _ ↦ ?_)
    have hci : (Cofan.mk (Q.obj (q9 L)) (fun j ↦ Q.map (q0 L j))).inj i = Q.map (q0 L i) := rfl
    rw [hci, assoc, zm i, ← assoc]
   let l : (X0 ⟶ w) →+ (X0.1 ⟶ w.1) :=
    { toFun := InducedCategory.Hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
   let z5 : (B0 ⟶ EB.functor.obj w) →+ (B0.1 ⟶ (EB.functor.obj w).1) :=
    { toFun := InducedCategory.Hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
   have _ := l
   have yi : fB ≫ p.inv = ∑ i ∈ S, zf i ≫ EB.functor.map (cA.inj i) := oHE _
    (h1.trans (map_sum z5 _ S).symm)
   have zl : fB ≫ p.inv = EB.counitIso.inv.app B0 ≫ EB.functor.map (homMk f : X0 ⟶ w) := by
    dsimp only [fB]; rw [assoc, assoc, p.hom_inv_id]
    exact cga (EB.counitIso.inv.app B0 ≫ ·) (comp_id _)
   rw [zl] at yi; rw [← yi, ← assoc, Iso.hom_inv_id_app, id_comp]
  have y0 : EB.functor.map (homMk f : X0 ⟶ w) = EB.functor.map (∑ i ∈ S, gA i ≫ cA.inj i) := by
   rw [y4, Functor.map_sum, comp_sum]
   refine sum_congr rfl (fun i _ ↦ ?_)
   dsimp only [gA]
   have zz : EB.functor.map (EB.inverse.map (zf i)) ≫ EB.counitIso.hom.app
     (EB.functor.obj (y i)) =
     EB.counitIso.hom.app B0 ≫ zf i := EB.counitIso.hom.naturality (zf i)
   rw [Functor.map_comp, Functor.map_comp, ← assoc, ← zz, assoc, assoc]; congr 1
   have hcu : EB.counitIso.hom.app (EB.functor.obj (y i)) = EB.functor.map
     (EB.unitIso.inv.app (y i)) := by
    rw [← cEp (EB.functor.map (EB.unitIso.hom.app (y i))), EB.functor_unitIso_comp (y i), ←
     EB.functor.map_comp, Iso.hom_inv_id_app]
    exact (EB.functor.map_id (y i)).symm
   rw [hcu]
  let l : (X0 ⟶ w) →+ (X0.1 ⟶ w.1) :=
   { toFun := InducedCategory.Hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have y5 := cga InducedCategory.Hom.hom (EB.functor.map_injective y0)
  exact y5.trans (map_sum l _ S)
 have y9 : ∃ R0 : ℕ, ∀ (r : ℕ), R0 ≤ r → ∀ (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(r : ℤ)))),
   f = 0 := by
  by_contra h
  have z2 : ∀ k : ℕ, ∃ (r : ℕ) (N : MCat A) (f : Q.obj X ⟶ Q.obj (q7 N (-(r : ℤ)))), k ≤ r ∧ f ≠
    0 := fun k ↦ by
   by_contra hk; exact h ⟨k, fun r hr N f ↦ by by_contra hf; exact hk ⟨r, N, f, hr, hf⟩⟩
  let rk : ℕ → ℕ := fun k ↦ (z2 k).choose
  let Nk : ℕ → MCat A := fun k ↦ (z2 k).choose_spec.choose
  let fk : ∀ k : ℕ, Q.obj X ⟶ Q.obj (q7 (Nk k) (-(rk k : ℤ))) :=
   fun k ↦ (z2 k).choose_spec.choose_spec.choose
  have hrk : ∀ k : ℕ, k ≤ rk k := fun k ↦ (z2 k).choose_spec.choose_spec.choose_spec.1
  have hfk : ∀ k : ℕ, fk k ≠ 0 := fun k ↦ (z2 k).choose_spec.choose_spec.choose_spec.2
  let z0 : MCat A := of A (∀ k : ULift.{u} ℕ, (Nk k.down : Type u))
  let zv : (@ibC A _ _).FullSubcategory := ⟨Q.obj (q7 z0 0), qaO z0 0⟩
  obtain ⟨NY, hNY⟩ := (EB.functor.obj zv).2; let k0 : ℕ := NY + 1; let r0 : ℕ := rk k0
  have za : (NY : ℤ) < |(r0 : ℤ)| := by
   have : NY + 1 ≤ r0 := hrk k0; rw [abs_of_nonneg (Nat.cast_nonneg r0)]; omega
  let v : (@ibC A _ _).FullSubcategory := ⟨Q.obj (q7 (Nk k0) 0), qaO (Nk k0) 0⟩
  let zt : Nk k0 ⟶ z0 := ofHom
   (LinearMap.single A (fun k : ULift.{u} ℕ ↦ (Nk k.down : Type u)) ⟨k0⟩)
  let zr : z0 ⟶ Nk k0 := ofHom
   (LinearMap.proj (R := A) (φ := fun k : ULift.{u} ℕ ↦ (Nk k.down : Type u)) ⟨k0⟩)
  let zo : v ⟶ zv := homMk (Q.map ((single _ (.up ℤ) 0).map zt))
  let z1 : zv ⟶ v := homMk (Q.map ((single _ (.up ℤ) 0).map zr))
  have zb : zo ≫ z1 = 𝟙 v := InducedCategory.hom_ext (by
   have h0 : zt ≫ zr = 𝟙 (Nk k0) := mhx (lme fun _ ↦ Pi.single_eq_same _ _)
   exact (Q.map_comp _ _).symm.trans ((cga Q.map
    (((single (MCat A) (.up ℤ) 0).map_comp zt zr).symm.trans
     ((cga _ h0).trans (CategoryTheory.Functor.map_id _ _)))).trans (Q.map_id _)))
  have zw : IsZero ((homologyFunctor _ (r0 : ℤ)).obj (EB.functor.obj v).1) := by
   have z7 : (homologyFunctor _ (r0 : ℤ)).map (EB.functor.map zo).hom ≫
     (homologyFunctor _ (r0 : ℤ)).map (EB.functor.map z1).hom = 𝟙 _ := by
    rw [← Functor.map_comp]
    have hr : (EB.functor.map zo).hom ≫ (EB.functor.map z1).hom = 𝟙 (EB.functor.obj v).1 :=
     cga InducedCategory.Hom.hom ((EB.functor.map_comp zo z1).symm.trans
       ((cga EB.functor.map zb).trans (EB.functor.map_id _)))
    rw [hr, CategoryTheory.Functor.map_id]
   have h0 : (homologyFunctor _ (r0 : ℤ)).map (EB.functor.map z1).hom = 0 :=
    (hNY (r0 : ℤ) za).eq_of_src _ 0
   rw [IsZero.iff_id_eq_zero, ← z7, h0, comp_zero]
  have z4 := (qb6 (EB.functor.obj v).1 (r0 : ℤ)).mp zw
  let z9 : Q.obj (q7 (Nk k0) (-(r0 : ℤ))) ≅ (v.1)⟦(r0 : ℤ)⟧ :=
   ((singleFunctorIsoCompQ _ (-(r0 : ℤ))).app (Nk k0)).symm ≪≫
    (((singleFunctors _).shiftIso (r0 : ℤ) (-(r0 : ℤ)) 0 (by omega)).app (Nk k0)).symm ≪≫
    (shiftFunctor _ (r0 : ℤ)).mapIso ((singleFunctorIsoCompQ _ 0).app (Nk k0))
  let eιA := ((@ibC A _ _).ι.commShiftIso (r0 : ℤ)).app v
  let eιB := ((@ibC B _ _).ι.commShiftIso (r0 : ℤ)).app (EB.functor.obj v)
  let α : X0 ⟶ v⟦(r0 : ℤ)⟧ := homMk (zg.inv ≫ fk k0 ≫ z9.hom ≫ eιA.inv)
  let β : B0 ⟶ (EB.functor.obj v)⟦(r0 : ℤ)⟧ := EB.counitIso.inv.app B0 ≫ EB.functor.map α ≫
   (EB.functor.commShiftIso (r0 : ℤ)).hom.app v
  have hβ0 : β = 0 := oHE _ (by
   have h0 : β.hom ≫ eιB.hom = (0 : B0 ⟶ (EB.functor.obj v)⟦(r0 : ℤ)⟧).hom ≫ eιB.hom :=
    (z4 _).trans (zero_comp (f := eιB.hom)).symm
   exact (cMn eιB.hom).mp h0)
  have hEα : EB.functor.map α = 0 := by
   dsimp [β] at hβ0
   rwa [← cEp (EB.counitIso.inv.app B0), ← cMn ((EB.functor.commShiftIso (r0 : ℤ)).hom.app v),
    comp_zero, zero_comp, assoc]
  have hα0 : zg.inv ≫ fk k0 ≫ z9.hom ≫ eιA.inv = 0 := cga InducedCategory.Hom.hom
    (EB.functor.map_injective (hEα.trans (Functor.map_zero EB.functor _ _).symm))
  apply hfk k0; rwa [← cEp zg.inv, ← cMn (z9.hom ≫ eιA.inv), comp_zero, zero_comp, assoc]
 obtain ⟨R0, hR0⟩ := y9; obtain ⟨F, iF, rF, hF, y2⟩ := qaV X0.1 X zg M hM R0 hR0 y6
 have y8 := qaN hF; obtain ⟨a, b, _, hab, hFb, _⟩ := hF
 obtain ⟨T, yg, y7, ⟨yj⟩⟩ := qb7 (b - a).toNat a F (fun n hn ↦ hFb n (by omega)) y8 X0.1 iF rF y2
 have zn : a + (((b - a).toNat : ℤ)) = b := by omega
 rw [zn] at yg
 have z6 : ibC (Q.obj T) :=
  ⟨M, fun n hn ↦ IsZero.of_iso (yh n hn) ((homologyFunctor _ n).mapIso yj.symm)⟩
 let Tb : (@ibC A _ _).FullSubcategory := ⟨Q.obj T, z6⟩
 let z : X0 ≅ Tb := ObjectProperty.isoMk _ yj
 have zk : ∀ n : ℤ, n ≠ 0 → ∀ f : Q.obj T ⟶ (Q.obj T)⟦n⟧, f = 0 := fun n hn f ↦ by
  let eιT := ((@ibC A _ _).ι.commShiftIso n).app Tb
  let eιB0 := ((@ibC B _ _).ι.commShiftIso n).app B0; let fb : Tb ⟶ Tb⟦n⟧ := homMk (f ≫ eιT.inv)
  let zp : EB.functor.obj Tb ≅ B0 := EB.functor.mapIso z.symm ≪≫ EB.counitIso.app B0
  let zu : EB.functor.obj (Tb⟦n⟧) ≅ B0⟦n⟧ := (EB.functor.commShiftIso n).app Tb ≪≫
   (shiftFunctor _ n).mapIso zp
  have h0 : (zp.inv ≫ EB.functor.map fb ≫ zu.hom).hom = 0 := by
   have h0' : (zp.inv ≫ EB.functor.map fb ≫ zu.hom).hom ≫ eιB0.hom = 0 := qan B n hn _
   rwa [← cMn eιB0.hom, zero_comp]
  have ya : EB.functor.map fb = 0 := by
   rw [← cEp zp.inv, ← cMn zu.hom, comp_zero, zero_comp, assoc]; exact oHE _ h0
  have hf0 : f ≫ eιT.inv = 0 := by
   have y3 : fb = 0 := EB.functor.map_injective
    (ya.trans (Functor.map_zero EB.functor _ _).symm)
   exact cga (InducedCategory.Hom.hom : (Tb ⟶ Tb⟦n⟧) → _) y3
  rwa [← cMn eιT.inv, zero_comp]
 let t : End zq → (B0 ⟶ B0) := fun g ↦ homMk g
 let c : End (Q.obj T) → (Tb ⟶ Tb) := fun h ↦ homMk h
 let yc : End zq ≃ₗ[k] End (Q.obj T) :=
  { toFun := fun g ↦ (z.inv ≫ EB.inverse.map (t g) ≫ z.hom).hom
    invFun := fun h ↦ (EB.inverse.preimage (z.hom ≫ c h ≫ z.inv)).hom
    map_add' := fun g1 g2 ↦ by
     have h1 : t (g1 + g2) = t g1 + t g2 := rfl
     rw [h1, EB.inverse.map_add, add_comp, comp_add]; rfl
    map_smul' := fun r g ↦ by
     rw [RingHom.id_apply]; have h1 : t (r • g) = r • t g := rfl
     rw [h1, Functor.Linear.map_smul (F := EB.inverse) (t g) r, Linear.smul_comp,
      Linear.comp_smul]; rfl
    left_inv := fun g ↦ by
     dsimp only
     have h1 : z.hom ≫ c (z.inv ≫ EB.inverse.map (t g) ≫ z.hom).hom ≫ z.inv = EB.inverse.map
       (t g) := by
      have hm : c (z.inv ≫ EB.inverse.map (t g) ≫ z.hom).hom = z.inv ≫ EB.inverse.map (t g) ≫
        z.hom := rfl
      rw [hm, assoc, assoc, z.hom_inv_id, comp_id, hom_inv_id_assoc]
     rw [h1, Functor.preimage_map]; rfl
    right_inv := fun h ↦ by
     dsimp only
     have h1 : z.inv ≫ EB.inverse.map (t (EB.inverse.preimage (z.hom ≫ c h ≫ z.inv)).hom) ≫
       z.hom = c h := by
      have hm : t (EB.inverse.preimage (z.hom ≫ c h ≫ z.inv)).hom = EB.inverse.preimage
        (z.hom ≫ c h ≫ z.inv) := rfl
      rw [hm, Functor.map_preimage, assoc, assoc, z.inv_hom_id, comp_id, inv_hom_id_assoc]
     rw [h1]; rfl }
 exact ⟨(b - a).toNat, qal A B T a b hA hab yg y7 zk ((qE B).trans yc)⟩

private lemma qaQ {R : Type u} [Ring R] [HDC R] (P : ObjP (DCat R)) (z0 : P.IsTriangulated)
  (o : ∀ {X Y}, (X ≅ Y) → P X → P Y)
  (k : ∀ {ι : Type u} [DqE ι] (K : ι → CCpx R), (∀ i, P (Q.obj (K i))) → P (Q.obj (q9 K)))
  (hPR : P ((sFun R 0).obj (of R R))) :
  ∀ X : DCat R, P X := by
 have _ := z0
 have c : ∀ (L : CCpx R) (S : ℕ → ∀ n, Sbm R ↥(L.X n)) (hm : ∀ r n, S r n ≤ S (r + 1) n)
   (hu : ∀ n (x : L.X n), ∃ r, x ∈ S r n) (hd : ∀ r n m (x : S r n), L.d n m x.1 ∈ S r m),
   (∀ r, P (Q.obj { X := fun n ↦ .of R (S r n)
                    d := fun n m ↦ ofHom (codRestrict (S r m)
                     ((L.d n m).hom.comp (S r n).subtype) (hd r n m))
                    shape := fun n m h ↦ mhx (lme fun x ↦ sex
                     (by change L.d n m x.1 = 0; rw [L.shape n m h]; rfl))
                    d_comp_d' := fun n m p _ _ ↦ mhx (lme fun x ↦ sex
                     (by change (L.d n m ≫ L.d m p) x.1 = 0; rw [L.d_comp_d]; rfl)) })) →
   P (Q.obj L) := fun L S hm hu hd hPK ↦ by
  open scoped Classical in
  let Kr : ULift.{u} ℕ → CCpx R := fun r ↦
   { X := fun n ↦ .of R (S r.down n)
     d := fun n m ↦ ofHom (codRestrict (S r.down m) ((L.d n m).hom.comp (S r.down n).subtype)
      (hd r.down n m))
     shape := fun n m h ↦ mhx (lme fun x ↦ sex
      (by change L.d n m x.1 = 0; rw [L.shape n m h]; rfl))
     d_comp_d' := fun n m p _ _ ↦ mhx (lme fun x ↦ sex
      (by change (L.d n m ≫ L.d m p) x.1 = 0; rw [L.d_comp_d]; rfl)) }
  let st : ∀ r : ULift.{u} ℕ, Kr r ⟶ Kr ⟨r.down + 1⟩ := fun r ↦
   { f := fun n ↦ ofHom (Submodule.inclusion (hm r.down n)), comm' := fun _ _ _ ↦ rfl }
  let z4 : ∀ r : ULift.{u} ℕ, Kr r ⟶ L := fun r ↦
   { f := fun n ↦ ofHom (S r.down n).subtype, comm' := fun _ _ _ ↦ rfl }
  let sh : q9 Kr ⟶ q9 Kr := qo fun r ↦ q0 Kr r - st r ≫ q0 Kr ⟨r.down + 1⟩
  let pr : q9 Kr ⟶ L := qo z4
  have z7 : ∀ n (j : ULift.{u} ℕ) (a : ↥((Kr j).X n)), (sh.f n).hom (DFinsupp.single j a) =
    DFinsupp.single (β := fun t ↦ ↥((Kr t).X n)) j a -
    DFinsupp.single (β := fun t ↦ ↥((Kr t).X n)) ⟨j.down + 1⟩ ⟨a.1, hm j.down n a.2⟩ :=
   fun n j a ↦ cga (fun g ↦ g a) (cgh (qb (K :=
     Kr) (fun s ↦ q0 Kr s - st s ≫ q0 Kr ⟨s.down + 1⟩) j) n)
  have z9 : ∀ n (r : ℕ) (a : ↥(S r n)), (pr.f n).hom
    (DFinsupp.single (β := fun t ↦ ↥((Kr t).X n)) ⟨r⟩ a) = a.1 :=
   fun n r a ↦ cga (· a) (cgh (qb z4 ⟨r⟩) n)
  have z6 : sh ≫ pr = 0 := che _ _ fun n ↦ mhx (dLH fun r ↦ lme fun a ↦ cga (· a) (cgh
    (by rw [← assoc, qb, sub_comp, assoc, qb, qb]; exact sub_self _ : q0 Kr r ≫ sh ≫ pr =
         0) n))
  have hS : (ShortComplex.mk sh pr z6).ShortExact := qbh sh pr z6
   (fun n u v huv ↦ sub_eq_zero.mp <| by
    set w : Π₀ j, ↥((Kr j).X n) := u - v
    have hw : (sh.f n).hom w = 0 := (map_sub (sh.f n).hom u v).trans (sub_eq_zero.mpr huv)
    have hc : ∀ (r : ℕ) (x : (q9 Kr).X n), (((sh.f n).hom x : Π₀ j, ↥((Kr j).X n)).toFun ⟨r⟩).1
      =
      ((x : Π₀ j, ↥((Kr j).X n)).toFun ⟨r⟩).1 -
       if 0 < r then ((x : Π₀ j, ↥((Kr j).X n)).toFun ⟨r - 1⟩).1 else 0 := fun r x ↦
     @dId _ (fun t ↦ ↥((Kr t).X n)) _ _
      (fun z ↦ (((sh.f n).hom z : Π₀ j, ↥((Kr j).X n)).toFun ⟨r⟩).1 =
       (z.toFun ⟨r⟩).1 - if 0 < r then (z.toFun ⟨r - 1⟩).1 else 0) x
      ((cga (fun t : Π₀ j, ↥((Kr j).X n) ↦ (t.toFun ⟨r⟩).1) (map_zero (sh.f n).hom)).trans
       (by by_cases hr : 0 < r <;> [rw [if_pos hr]; rw [if_neg hr]] <;> exact (sub_zero 0).symm))
      fun ⟨jd⟩ a y _ _ ih ↦ by
       have hv : ∀ s (t : ℕ) (b : ↥((Kr ⟨t⟩).X n)),
         ((DFinsupp.single (β := fun q ↦ ↥((Kr q).X n)) ⟨t⟩ b).toFun ⟨s⟩).1 =
         if t = s then b.1 else 0 := fun s t b ↦ by
        by_cases h : t = s
        · subst h; rw [if_pos rfl]
          exact cga Subtype.val (single_eq_same (β := fun q : ULift.{u} ℕ ↦ ↥((Kr q).X n)) (i :=
            .up t) (b := b))
        · rw [if_neg h]
          exact cga Subtype.val (single_eq_of_ne (β :=
            fun q : ULift.{u} ℕ ↦ ↥((Kr q).X n)) (fun e ↦ h (cga ULift.down e).symm))
       refine (cga (fun t : Π₀ s,
         ↥((Kr s).X n) ↦ (t.toFun ⟨r⟩).1) (map_add (sh.f n).hom _ _)).trans ?_
       dsimp only at ih ⊢
       change (((sh.f n).hom (DFinsupp.single ⟨jd⟩ a) : Π₀ s,
         ↥((Kr s).X n)).toFun ⟨r⟩).1 + (((sh.f n).hom y : Π₀ s, ↥((Kr s).X n)).toFun ⟨r⟩).1 = _
       rw [ih, z7]
       change ((DFinsupp.single (β := fun s ↦ ↥((Kr s).X n)) ⟨jd⟩ a).toFun ⟨r⟩).1 -
         ((DFinsupp.single (β := fun s ↦ ↥((Kr s).X n)) ⟨jd + 1⟩ ⟨a.1,
           hm jd n a.2⟩).toFun ⟨r⟩).1 + _ =
        (((DFinsupp.single (β := fun s ↦ ↥((Kr s).X n)) ⟨jd⟩ a).toFun ⟨r⟩).1 + (y.toFun ⟨r⟩).1) -
        if 0 < r then ((DFinsupp.single (β :=
          fun s ↦ ↥((Kr s).X n)) ⟨jd⟩ a).toFun ⟨r - 1⟩).1 + (y.toFun ⟨r - 1⟩).1 else 0
       by_cases hr : 0 < r
       · rw [if_pos hr, if_pos hr, hv r jd, hv r (jd + 1), hv (r - 1) jd]
         by_cases h1 : jd = r - 1
         · rw [if_pos (by omega : jd + 1 = r), if_pos h1]; abel
         · rw [if_neg (by omega : jd + 1 ≠ r), if_neg h1]; abel
       · rw [if_neg hr, if_neg hr, hv r jd, hv r (jd + 1), if_neg (by omega : jd + 1 ≠ r)]; abel
    have ha : ∀ r, (w.toFun ⟨r⟩).1 = 0 := fun r ↦ by
     induction r with
     | zero => have h := hc 0 w; rw [hw, if_neg (lt_irrefl 0), sub_zero] at h; exact h.symm
     | succ r ih =>
      have h := hc (r + 1) w; rw [hw, if_pos r.succ_pos, Nat.add_sub_cancel, ih, sub_zero] at h
      exact h.symm
    exact dfe fun ⟨r⟩ ↦ sex (ha r))
   (fun n x ↦ let ⟨r, hr⟩ := hu n x; ⟨DFinsupp.single ⟨r⟩ ⟨x, hr⟩, z9 n r ⟨x, hr⟩⟩)
   (fun n x hx ↦ by
    have l : ∀ {a b}, a ≤ b → S a n ≤ S b n := fun h ↦ by
     induction h with | refl => exact le_rfl | @step m _ ih => exact ih.trans (hm m n)
    let mk : ∀ r, ↥(S r n) → Π₀ t, ↥((Kr t).X n) := fun r a ↦ DFinsupp.single ⟨r⟩ a
    have z8 : ∀ r M (h : r ≤ M) (a : ↥(S r n)), mk r a - mk M ⟨a.1, l h a.2⟩ ∈ range
      (sh.f n).hom := fun r M h a ↦ by
     induction h with
     | refl => rw [sub_self]; exact szm _
     | @step m hrm ih =>
      have h0 : ((mk r a - mk m ⟨a.1, l hrm a.2⟩) + (mk m ⟨a.1, l hrm a.2⟩ - mk (m + 1) ⟨a.1,
        hm m n (l hrm a.2)⟩) : Π₀ t,
          ↥((Kr t).X n)) ∈ range (sh.f n).hom := Submodule.add_mem _ ih ⟨mk m ⟨a.1, l hrm a.2⟩,
            z7 n ⟨m⟩ _⟩
      rwa [sub_add_sub_cancel] at h0
    have hex : ∀ y : Π₀ t, ↥((Kr t).X n), ∃ (M : ℕ) (a : ↥(S M n)), a.1 = (pr.f n).hom y ∧
      y - mk M a ∈ range (sh.f n).hom := fun y ↦
     @dId _ (fun t ↦ ↥((Kr t).X n)) _ _ (fun z : Π₀ t, ↥((Kr t).X n) ↦ ∃ (M : ℕ) (a : ↥(S M n)),
       a.1 = (pr.f n).hom z ∧ (z - mk M a : Π₀ t, ↥((Kr t).X n)) ∈ range (sh.f n).hom) y ⟨0, 0,
         (map_zero (pr.f n).hom).symm,
      by dsimp only [mk]; rw [single_zero, sub_self]; exact szm _⟩ fun ⟨r⟩ b z _ _ ⟨M, a, ha, hz⟩ ↦
      ⟨max r M, ⟨b.1, l (le_max_left _ _) b.2⟩ + ⟨a.1, l (le_max_right _ _) a.2⟩,
       ((map_add (pr.f n).hom _ z).trans (ca2 (· + ·) (z9 n r b) ha.symm)).symm, by
       let b' : ↥(S (max r M) n) := ⟨b.1, l (le_max_left _ _) b.2⟩
       let a' : ↥(S (max r M) n) := ⟨a.1, l (le_max_right _ _) a.2⟩
       have hm0 : ((mk r b - mk (max r M) b') + ((z - mk M a) + (mk M a - mk (max r M) a')) : Π₀ t,
         ↥((Kr t).X n)) ∈ range (sh.f n).hom :=
        Submodule.add_mem _ (z8 r _ (le_max_left _ _) b) (Submodule.add_mem _ hz (z8 M _
          (le_max_right _ _) a))
       have he : ((mk r b - mk (max r M) b') + ((z - mk M a) + (mk M a - mk (max r M) a')) : Π₀ t,
         ↥((Kr t).X n)) = (mk r b + z) - mk (max r M) (b' + a') := by
           rw [show mk (max r M) (b' + a') = mk (max r M) b' + mk (max r M) a' from single_add _ _
             _]; abel
       rwa [he] at hm0⟩
    let x0 : Π₀ t, ↥((Kr t).X n) := x; obtain ⟨M, a, ha, h0⟩ := hex x0
    have hs : x0 - mk M a = x0 := by
      rw [(sex (ha.trans hx) : a = 0)]; dsimp only [mk]; rw [single_zero, sub_zero]
    rwa [hs] at h0)
  let _ := Classical.decEq (ULift.{u} ℕ); have hK := k Kr fun r ↦ hPK r.down
  obtain ⟨Z, hZ, ⟨e⟩⟩ := P.ext_of_isTriangulatedClosed₃' _ (tMD hS) hK hK; exact o e.symm hZ
 have z3 : ∀ d : ℤ, P (Q.obj (q7 (of R R) d)) := fun d ↦ o
  ((shiftFunctor _ (-d)).mapIso (((singleFunctorIsoCompQ _ 0).app _).symm) ≪≫
   ((singleFunctors _).shiftIso (-d) d 0 (by omega)).app _ ≪≫
   (singleFunctorIsoCompQ _ d).app _)
  (P.le_shift (-d) _ (o ((singleFunctorIsoCompQ _ 0).app _) hPR))
 have z1 : ∀ (ι : Type u) (d : ℤ), P (Q.obj (q7 (of R (ι →₀ R)) d)) := fun ι d ↦ by
  open scoped Classical in
  let K : ι → CCpx R := fun _ ↦ q7 (of R R) d
  let eR := sObX d (of R R); let eF := sObX d (of R (ι →₀ R))
  let fc : ∀ i, K i ⟶ q7 (of R (ι →₀ R)) d := fun i ↦ qak (eR.hom ≫ ofHom (fls i))
   ((sZrX d _ (d - 1) (by omega)).eq_of_src _ _)
  let φ : q9 K ⟶ q7 (of R (ι →₀ R)) d := qo fc
  have _ : ∀ n, IsIso (φ.f n) := fun n ↦ (cii (φ.f n)).mpr <| by
   by_cases hn : n = d
   · subst hn
     let iv : (ι →₀ R) →+ (Π₀ j, ↥((K j).X n)) := Finsupp.liftAddHom
      fun i ↦ ((DFinsupp.lsingle i).comp eR.inv.hom).toAddMonoidHom
     let cp : ↥((q9 K).X n) →+ (ι →₀ R) := (eF.hom.hom.comp (φ.f n).hom).toAddMonoidHom
     have hs : ∀ i (a : ↥((K i).X n)), (φ.f n).hom (DFinsupp.single i a) = eF.inv
       (Finsupp.single i (eR.hom a)) := fun i a ↦
      (cga (· a) (cgh (qb fc i) n)).trans (by
       have hf : (fc i).f n = (eR.hom ≫ ofHom (fls i)) ≫ eF.inv := by
        change (if h : n = n then _ else 0) = _
        rw [dif_pos rfl, eqToHom_refl, eqToHom_refl, id_comp, comp_id]
       rw [hf]; rfl)
     have hl : ∀ u, iv (cp u) = u := fun u ↦ @dId ι (fun j ↦ ↥((K j).X n)) _ _
      (fun z ↦ (iv.comp cp) z = z) u (map_zero _) fun i a _ _ _ ih ↦
       (map_add (iv.comp cp) _ _).trans (ca2 (· + ·)
        (by change iv (eF.hom ((φ.f n).hom _)) = _; rw [hs, Iso.inv_hom_id_apply]; simp [iv]) ih)
     have hr : ∀ f, cp (iv f) = f := fun f ↦ Finsupp.induction f (map_zero _) fun i r _ _ _ ih ↦
      (map_add (cp.comp iv) _ _).trans (ca2 (· + ·)
       (by change eF.hom ((φ.f n).hom (iv _)) = _; simp [iv, hs]) ih)
     exact ⟨fun u v h ↦ (hl u).symm.trans ((cga (fun z ↦ iv (eF.hom z)) h).trans (hl v)),
      fun w ↦ ⟨iv (eF.hom w), eF.toLinearEquiv.injective (hr (eF.hom w))⟩⟩
   · have z5 := sZrX d (of R R) n hn
     have hzF := sZrX d (of R (ι →₀ R)) n hn
     exact ⟨fun u v _ ↦ dfe fun i ↦ (cga (fun g ↦ g (u.toFun i)) (z5.eq_of_src (𝟙 _) 0)).trans
       (cga (fun g ↦ g (v.toFun i)) (z5.eq_of_src (𝟙 _) 0)).symm,
      fun y ↦ ⟨0, (map_zero (φ.f n).hom).trans (cga (fun g ↦ g y) (hzF.eq_of_src 0 (𝟙 _)))⟩⟩
  have _ : IsIso φ := hIC φ; exact o (asIso (Q.map φ)) (k K fun _ ↦ z3 d)
 have z2 : ∀ M (K : CCpx R), (∀ n, M < n → IsZero (K.X n)) →
   (∀ n, ∃ ι : Type u, NEm (↥(K.X n) ≃ₗ[R] (ι →₀ R))) → P (Q.obj K) := fun M K hb hfr ↦ by
  let S : ℕ → ∀ n, Sbm R ↥(K.X n) := fun r n ↦ if M - (r : ℤ) ≤ n then ⊤ else ⊥
  refine c K S (fun r n ↦ by
    by_cases h : M - (r : ℤ) ≤ n
    · simp only [S, if_pos h, if_pos (show M - ((r + 1 : ℕ) : ℤ) ≤ n by
      push_cast; omega)]; exact le_rfl
    · simp only [S, if_neg h]; exact bot_le)
   (fun n _ ↦ ⟨(M - n).toNat, by
     simp only [S, if_pos (show M - (((M - n).toNat : ℕ) : ℤ) ≤ n by omega)]; trivial⟩)
   (fun r n m x ↦ by
    by_cases hnm : n + 1 = m
    · by_cases h : M - (r : ℤ) ≤ n
      · simp only [S, if_pos (show M - (r : ℤ) ≤ m by omega)]; trivial
      · have hx := x.2; simp only [S, if_neg h, mem_bot] at hx
        rw [hx, map_zero]; exact szm _
    · rw [K.shape n m hnm]; exact szm _)
   fun r ↦ qbJ P o r (M - r) _ (fun n hn ↦ (IsZero.iff_id_eq_zero _).mpr <| mhx <| lme
    fun x ↦ sex <| by
     by_cases h : M - (r : ℤ) ≤ n
     · exact cga (fun u ↦ u x.1) ((hb n (by omega)).eq_of_src (𝟙 _) 0)
     · have hx := x.2; simp only [S, if_neg h, mem_bot] at hx; exact hx)
    fun n _ _ ↦ by
     have h : M - (r : ℤ) ≤ n := by omega
     obtain ⟨ιn, ⟨en⟩⟩ := hfr n
     exact o (Q.mapIso ((single _ (.up ℤ) n).mapIso
      (((LinearEquiv.ofEq _ _ (if_pos h)).trans Submodule.topEquiv).trans en).symm.toModuleIso))
      (z1 ιn n)
 intro X; let K := Q.objPreimage X; refine o (Q.objObjPreimageIso X) ?_
 refine c K (fun r ↦ qA K r) (fun r n ↦ by
   by_cases h : n < (r : ℤ)
   · simp only [qA, if_pos h, if_pos (show n < ((r + 1 : ℕ) : ℤ) by push_cast; omega)]; exact le_rfl
   · by_cases e : n = r
     · simp only [qA, if_pos (show n < ((r + 1 : ℕ) : ℤ) by push_cast; omega)]; exact le_top
     · simp only [qA, if_neg h, dif_neg e]; exact bot_le)
  (fun n _ ↦ ⟨(n + 1).toNat, by
    simp only [qA, if_pos (show n < (((n + 1).toNat : ℕ) : ℤ) by omega)]; trivial⟩)
  (fun r ↦ qc9 K r) fun r ↦ by
   obtain ⟨ι, Fr, π, hq, hh, hf⟩ := qbj (qbp K r) r fun n hn ↦ (qg _ n).mpr
    fun x _ ↦ ⟨0, (map_zero _).trans (cga (fun g ↦ g x) ((qae K r n hn).eq_of_src 0 (𝟙 _)))⟩
   have hI : IsIso (Q.map π) := by have _ : QuasiIso π := hq; infer_instance
   exact o (@asIso _ _ _ _ (Q.map π) hI) (z2 r Fr hh fun n ↦ ⟨ι n,
     ⟨(eqToIso (hf n)).toLinearEquiv⟩⟩)

private lemma qbS {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : Type u} [ACG A1] [ACG A2] [ACG A3] [ACG A4]
  [ACG A5]
  [ACG B1] [ACG B2] [ACG B3] [ACG B4] [ACG B5]
  (f₁ : A1 →+ A2) (f₂ : A2 →+ A3) (f₃ : A3 →+ A4) (f₄ : A4 →+ A5)
  (g1 : B1 →+ B2) (g2 : B2 →+ B3) (g3 : B3 →+ B4) (g4 : B4 →+ B5)
  (α₁ : A1 →+ B1) (α₂ : A2 →+ B2) (α₃ : A3 →+ B3) (α₄ : A4 →+ B4) (α₅ : A5 →+ B5)
  (m : ∀ x, α₂ (f₁ x) = g1 (α₁ x)) (v : ∀ x, α₃ (f₂ x) = g2 (α₂ x))
  (w : ∀ x, α₄ (f₃ x) = g3 (α₃ x)) (n : ∀ x, α₅ (f₄ x) = g4 (α₄ x))
  (c : ∀ a, f₂ (f₁ a) = 0) (d : ∀ z, f₃ z = 0 → ∃ a, f₂ a = z)
  (e : ∀ z, f₄ z = 0 → ∃ a, f₃ a = z)
  (g : ∀ z, g2 z = 0 → ∃ b, g1 b = z) (h : ∀ z, g3 z = 0 → ∃ b, g2 b = z)
  (i : ∀ b, g4 (g3 b) = 0)
  (h1 : Bijective α₁) (h2 : Bijective α₂)
  (h4 : Bijective α₄) (h5 : Bijective α₅) :
  Bijective α₃ := by
 refine ⟨fun x y hxy ↦ ?_, fun b3 ↦ ?_⟩
 · suffices h0 : ∀ z : A3, α₃ z = 0 → z = 0 from sub_eq_zero.mp (h0 (x - y) (by
    rw [map_sub, hxy, sub_self]))
   intro z hz; have o : f₃ z = 0 := h4.1 (by rw [w, hz, map_zero, map_zero])
   obtain ⟨a2, rfl⟩ := d z o; have r : g2 (α₂ a2) = 0 := by rw [← v, hz]
   obtain ⟨b1, k⟩ := g (α₂ a2) r; obtain ⟨a1, rfl⟩ := h1.2 b1
   have j : a2 = f₁ a1 := h2.1 (by rw [m, k]); rw [j]; exact c a1
 · obtain ⟨a4, t⟩ := h4.2 (g3 b3)
   have p : f₄ a4 = 0 := h5.1 (by rw [n, t, i b3, map_zero]); obtain ⟨a3, rfl⟩ := e a4 p
   have s : g3 (b3 - α₃ a3) = 0 := by rw [map_sub, ← w, t, sub_self]
   obtain ⟨b2, l⟩ := h (b3 - α₃ a3) s; obtain ⟨a2, rfl⟩ := h2.2 b2
   refine ⟨a3 + f₂ a2, ?_⟩
   rw [map_add, v, l, add_sub_cancel]

private lemma qbM {A B : Type u} [Ring A] [Ring B] [HDC A] [HDC B] (Ψ : CCpx B ⥤ CCpx A)
  (ΨD : DCat B ⥤ DCat A)
  [ΨD.CommShift ℤ] [ΨD.IsTriangulated] (z : Q ⋙ ΨD ≅ Ψ ⋙ Q)
  (zm : ∀ {J : Type u} [DqE J] (K : J → CCpx B), IsIso (qo fun j ↦ Ψ.map (q0 K j)))
  (zd : qw (ΨD.obj ((sFun B 0).obj (of B B))))
  (ze : ∀ n : ℤ, Bijective fun f : (sFun B 0).obj (of B B) ⟶ ((sFun B 0).obj (of B B))⟦n⟧ ↦
    ΨD.map f)
  (zc : ∀ P : ObjP (DCat A), P.IsTriangulated → (∀ {X Y}, (X ≅ Y) → P X → P Y) →
   (∀ X, P (ΨD.obj X)) →
   P ((sFun A 0).obj (of A A))) :
  ΨD.Full ∧ ΨD.Faithful ∧ ΨD.EssSurj := by
 let B0 := (sFun B 0).obj (of B B)
 have r : ∀ {J : Type u} [DqE J] (K : J → CCpx B), IsColimit (Cofan.mk (ΨD.obj (Q.obj (q9 K)))
    fun j ↦ ΨD.map (Q.map (q0 K j))) := fun {J} _ K ↦ by
  have _ := zm K; let z6 := qh fun j ↦ Ψ.obj (K j)
  let z5 := Q.mapIso (asIso (qo fun j ↦ Ψ.map (q0 K j))) ≪≫ (z.app (q9 K)).symm
  have z9 : ∀ j, (z.app (K j)).hom ≫ Q.map (q0 (fun i ↦ Ψ.obj (K i)) j) ≫ z5.hom = ΨD.map
    (Q.map (q0 K j)) := fun j ↦ by
   dsimp only [z5, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom]
   rw [← assoc (Q.map _), ← Q.map_comp, qb, ← cMn (z.hom.app (q9 K)), assoc, assoc,
    show (z.app (q9 K)).inv ≫ z.hom.app (q9 K) = 𝟙 _ from z.inv_hom_id_app _]
   exact (cga ((z.app (K j)).hom ≫ ·) (comp_id _)).trans (z.hom.naturality (q0 K j)).symm
  exact Cofan.IsColimit.mk _
   (fun s ↦ z5.inv ≫ z6.desc (Cofan.mk s.pt fun j ↦ (z.app (K j)).inv ≫ s.inj j))
   (fun s j ↦ by
    have hf : Q.map (q0 (fun i ↦ Ψ.obj (K i)) j) ≫ z6.desc
      (Cofan.mk s.pt fun i ↦ (z.app (K i)).inv ≫ s.inj i) =
      (z.app (K j)).inv ≫ s.inj j := z6.fac _ ⟨j⟩
    change ΨD.map _ ≫ _ = _; rw [← z9 j, assoc, assoc, z5.hom_inv_id_assoc, hf,
     hom_inv_id_assoc])
   (fun s m hm ↦ by
    rw [← cEp z5.hom, z5.hom_inv_id_assoc]
    refine z6.hom_ext fun ⟨j⟩ ↦ (cEp (z.app (K j)).hom).mp ?_
    have hf : Q.map (q0 (fun i ↦ Ψ.obj (K i)) j) ≫ z6.desc
      (Cofan.mk s.pt fun i ↦ (z.app (K i)).inv ≫ s.inj i) =
      (z.app (K j)).inv ≫ s.inj j := z6.fac _ ⟨j⟩
    change (z.app (K j)).hom ≫ Q.map _ ≫ z5.hom ≫ m = (z.app (K j)).hom ≫ Q.map _ ≫ _
    rw [hf, hom_inv_id_assoc, ← assoc (Q.map _), ← assoc, z9 j]; exact hm j)
 let mA : ∀ X Y : DCat B, (X ⟶ Y) →+ (ΨD.obj X ⟶ ΨD.obj Y) :=
  fun X Y ↦ ⟨⟨ΨD.map, ΨD.map_zero X Y⟩, fun _ _ ↦ ΨD.map_add⟩
 let w : ∀ {C : Type _} [Category C] [Preadditive C] {X Y Z : C} (u : Y ⟶ Z), (X ⟶ Y) →+ (X ⟶ Z)
   := fun u ↦ ⟨⟨(· ≫ u), zero_comp⟩, fun _ _ ↦ add_comp _ _ _ _ _ u⟩
 let l : ∀ {C : Type _} [Category C] [Preadditive C] {X Y Z : C} (u : X ⟶ Y), (Y ⟶ Z) →+ (X ⟶ Z)
   := fun u ↦ ⟨⟨(u ≫ ·), comp_zero⟩, fun _ _ ↦ comp_add _ _ _ u _ _⟩
 have v : ∀ {X Y Y'} (e : Y ≅ Y'), Bijective (mA X Y) → Bijective (mA X Y') :=
  fun e ⟨hI, hS⟩ ↦ ⟨fun _ _ h ↦ (cMn e.inv).mp (hI (by
    change ΨD.map (_ ≫ _) = ΨD.map (_ ≫ _); simp only [ΨD.map_comp]; exact cga (· ≫ _) h)),
   fun g ↦ let ⟨f, hf⟩ := hS (g ≫ ΨD.map e.inv); ⟨f ≫ e.hom, by
    change ΨD.map (f ≫ e.hom) = g; rw [ΨD.map_comp]
    rw [show ΨD.map f = _ from hf, assoc, ← ΨD.map_comp,
     e.inv_hom_id, ΨD.map_id, comp_id]⟩⟩
 have za : ∀ {X X' Y} (e : X ≅ X'), Bijective (mA X Y) → Bijective (mA X' Y) :=
  fun e ⟨hI, hS⟩ ↦ ⟨fun _ _ h ↦ (cEp e.hom).mp (hI (by
    change ΨD.map (_ ≫ _) = ΨD.map (_ ≫ _); simp only [ΨD.map_comp]; exact cga (_ ≫ ·) h)),
   fun g ↦ let ⟨f, hf⟩ := hS (ΨD.map e.hom ≫ g); ⟨e.inv ≫ f, by
    change ΨD.map (e.inv ≫ f) = g; rw [ΨD.map_comp]
    rw [show ΨD.map f = _ from hf, ← assoc, ← ΨD.map_comp,
     e.inv_hom_id, ΨD.map_id, id_comp]⟩⟩
 have zb : ∀ T : Triangle (DCat B), (ΨD.mapTriangle.obj T).invRotate.mor₁ =
    (ΨD.commShiftIso (-1 : ℤ)).inv.app T.obj₃ ≫ ΨD.map T.invRotate.mor₁ := fun T ↦ by
  change -((ΨD.map T.mor₃ ≫ (ΨD.commShiftIso (1 : ℤ)).hom.app T.obj₁)⟦(-1 : ℤ)⟧' ≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).hom.app (ΨD.obj T.obj₁)) =
   _ ≫ ΨD.map (-(T.mor₃⟦(-1 : ℤ)⟧' ≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1 : ℤ) (add_neg_cancel 1)).hom.app T.obj₁))
  rw [ΨD.map_neg, comp_neg, neg_inj, Functor.map_comp, assoc, ΨD.map_comp, ← assoc
   ((ΨD.commShiftIso (-1 : ℤ)).inv.app _),
     show (ΨD.commShiftIso (-1 : ℤ)).inv.app T.obj₃ ≫
       ΨD.map (T.mor₃⟦(-1 : ℤ)⟧') = (ΨD.map T.mor₃)⟦(-1 : ℤ)⟧' ≫
         (ΨD.commShiftIso (-1 : ℤ)).inv.app _ from ((ΨD.commShiftIso (-1 : ℤ)).inv.naturality
           T.mor₃).symm, assoc]
  refine cga (_ ≫ ·) ((cEp ((ΨD.commShiftIso (-1 : ℤ)).hom.app _)).mp ?_)
  rw [Iso.hom_inv_id_app_assoc]
  have h := cga (fun α ↦ α.hom.app T.obj₁) (ΨD.commShiftIso_add' (add_neg_cancel (1 : ℤ)))
  rw [ΨD.commShiftIso_zero] at h
  dsimp [Functor.CommShift.isoAdd', Functor.CommShift.isoZero, shiftFunctorCompIsoId] at h ⊢
  rw [← cEp (ΨD.map ((sFA _ (1 : ℤ) (-1 : ℤ) 0 (add_neg_cancel 1)).hom.app _))]
  simp only [id_comp, ← assoc] at h ⊢
  rw [← h, assoc, Iso.inv_hom_id_app]; dsimp only [Functor.id_obj]
  rw [comp_id, ← ΨD.map_comp, Iso.hom_inv_id_app_assoc]
 obtain ⟨ZB, z7⟩ := (inferInstance : HasZeroObject (DCat B)).1
 let PY : ObjP (DCat B) := fun Y ↦ ∀ n : ℤ, Bijective (mA B0 (Y⟦n⟧))
 have zf : PY.IsTriangulated :=
  { exists_zero := ⟨ZB, z7, fun n ↦
     let hz := (shiftFunctor _ n).map_isZero z7
     ⟨fun _ _ _ ↦ hz.eq_of_tgt _ _, fun _ ↦ ⟨0, (ΨD.map_isZero hz).eq_of_tgt _ _⟩⟩⟩
    isStableUnderShiftBy := fun s ↦ ⟨fun Y hY n ↦ v ((sFA _ s n (s + n) rfl).app Y) (hY (s + n))⟩
    ext₂' := fun T hT h1 h3 ↦ ⟨T.obj₂, fun n ↦ by
     let Tn := (shiftFunctor (Triangle _) n).obj T
     have z8 := Triangle.shift_distinguished T hT n; have zp := ΨD.map_distinguished Tn z8
     let p := (ΨD.commShiftIso (-1 : ℤ)).app Tn.obj₃
     let z0 := (ΨD.commShiftIso (1 : ℤ)).app Tn.obj₁
     exact qbS (w Tn.invRotate.mor₁) (w Tn.mor₁) (w Tn.mor₂) (w Tn.mor₃)
      (w (p.inv ≫ ΨD.map Tn.invRotate.mor₁)) (w (ΨD.map Tn.mor₁))
      (w (ΨD.map Tn.mor₂)) (w (ΨD.map Tn.mor₃ ≫ z0.hom))
      ((w p.hom).comp (mA B0 _)) (mA B0 Tn.obj₁) (mA B0 Tn.obj₂) (mA B0 Tn.obj₃)
      ((w z0.hom).comp (mA B0 _))
      (fun x ↦ (ΨD.map_comp x Tn.invRotate.mor₁).trans
       ((cga (ΨD.map x ≫ ·) (p.hom_inv_id_assoc _).symm).trans (assoc _ _ _).symm))
      (fun x ↦ ΨD.map_comp x _) (fun x ↦ ΨD.map_comp x _)
      (fun x ↦ by
       change ΨD.map (x ≫ Tn.mor₃) ≫ z0.hom = ΨD.map x ≫ ΨD.map Tn.mor₃ ≫ z0.hom
       rw [ΨD.map_comp, assoc])
      (fun a ↦ (assoc a _ _).trans (by
       have hz : Tn.invRotate.mor₁ ≫ Tn.mor₁ = 0 := cZ1 _ (iRD _ z8)
       rw [hz, comp_zero]))
      (fun x hx ↦ let ⟨a, ha⟩ := cE2 _ z8 x hx; ⟨a, ha.symm⟩)
      (fun x hx ↦ let ⟨a, ha⟩ := cE2 _ (rDT _ z8) x hx
       ⟨a, ha.symm⟩)
      (fun x hx ↦ let ⟨a, ha⟩ := cE2 _ (iRD _ zp) x hx
       ⟨a, (cga (a ≫ ·) (zb Tn).symm).trans ha.symm⟩)
      (fun x hx ↦ let ⟨a, ha⟩ := cE2 _ zp x hx; ⟨a, ha.symm⟩)
      (fun b ↦ by
       dsimp only [w, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
       rw [assoc b, ← assoc (ΨD.map _), ← ΨD.map_comp, comp_distTriang_mor_zero₂₃ _ z8,
             Functor.map_zero, zero_comp, comp_zero])
      ((show Bijective (w p.hom) from ⟨fun _ _ h ↦ (cMn p.hom).mp h,
       fun y ↦ ⟨y ≫ p.inv, (assoc y _ _).trans (by rw [p.inv_hom_id, comp_id])⟩⟩).comp
       (v ((sFA _ n (-1) (n - 1) (by omega)).app T.obj₃) (h3 (n - 1))))
      (h1 n) (h3 n)
      ((show Bijective (w z0.hom) from ⟨fun _ _ h ↦ (cMn z0.hom).mp h,
       fun y ↦ ⟨y ≫ z0.inv, (assoc y _ _).trans (by rw [z0.inv_hom_id, comp_id])⟩⟩).comp
       (v ((sFA _ n 1 (n + 1) rfl).app T.obj₁) (h1 (n + 1)))),
     ⟨Iso.refl _⟩⟩ }
 have c : ∀ Y, PY Y := qaQ PY zf (fun e hY n ↦ v ((shiftFunctor _ n).mapIso e) (hY n))
  (fun {J} _ K hK n ↦ by
   let Kn : J → CCpx B := fun j ↦ (K j)⟦n⟧
   have zl : ∀ j, Bijective (mA B0 (Q.obj (Kn j))) := fun j ↦ v
    ((Q.commShiftIso n).app (K j)).symm (hK j n)
   refine v (Q.mapIso (qW K n) ≪≫ (Q.commShiftIso n).app _)
    ⟨fun f₁ f₂ hf ↦ sub_eq_zero.mp ?_, fun g ↦ ?_⟩
   · have zk : ΨD.map (f₁ - f₂) = 0 := by rw [ΨD.map_sub, sub_eq_zero]; exact hf
     obtain ⟨S, fj, hj⟩ := qaD B _ _ (qh Kn) (f₁ - f₂)
     rw [hj] at zk ⊢; rw [Functor.map_sum] at zk
     refine sum_eq_zero fun j hjm ↦ ?_
     let zh : q9 Kn ⟶ Kn j :=
      qo fun i ↦ if h : i = j then eqToHom (by rw [h]) else 0
     have hc : (0 : _ ⟶ _) ≫ ΨD.map (Q.map zh) = (∑ i ∈ S, ΨD.map (fj i ≫ Q.map (q0 Kn i))) ≫
       ΨD.map (Q.map zh) :=
      cga (· ≫ ΨD.map (Q.map zh)) zk.symm
     have z1 : ∀ i, (ΨD.map (fj i ≫ Q.map (q0 Kn i))) ≫ ΨD.map (Q.map zh) =
       ΨD.map (fj i) ≫ ΨD.map (Q.map (if h : i = j then eqToHom (by rw [h]) else 0)) :=
      fun i ↦ by rw [ΨD.map_comp, assoc, ← ΨD.map_comp, ← Q.map_comp, qb]
     rw [zero_comp, sum_comp, sum_eq_single j (fun i _ hij ↦ (z1 i).trans
       (by rw [dif_neg hij, Q.map_zero, Functor.map_zero, comp_zero]))
       (fun h ↦ False.elim (h hjm))] at hc
     have zo := (z1 j).symm.trans hc.symm
     rw [dif_pos rfl, eqToHom_refl, Q.map_id, ΨD.map_id, comp_id] at zo; have hc := zo
     rw [(zl j).1 (hc.trans (Functor.map_zero ΨD _ _).symm), zero_comp]
   · obtain ⟨S, gj, rfl⟩ := zd _ _ (r Kn) g
     refine ⟨∑ j ∈ S, ((zl j).2 (gj j)).choose ≫ Q.map (q0 Kn j), ?_⟩
     change ΨD.map _ = _; rw [Functor.map_sum]
     exact sum_congr rfl fun j _ ↦ by
      rw [ΨD.map_comp]; exact cga (· ≫ _) ((zl j).2 (gj j)).choose_spec) ze
 have o : ∀ X Y, Bijective (mA X Y) := fun X Y ↦ by
  let PX : ObjP (DCat B) :=
   fun Z ↦ ∀ n : ℤ, Bijective (mA Z (Y⟦n⟧))
  have zj : ∀ (s : ℤ) (Z : DCat B), PX Z → PX (Z⟦s⟧) := fun s Z hZ n ↦ by
     let t := shiftEquiv (DCat B) s; let eY := (sFA _ n (-s) (n - s) (by omega)).app Y
     have hb := v eY (hZ (n - s))
     let tr : (Z⟦s⟧ ⟶ Y⟦n⟧) ≃ (Z ⟶ (Y⟦n⟧)⟦-s⟧) :=
      { toFun := fun f ↦ t.unitIso.hom.app Z ≫ f⟦-s⟧'
        invFun := fun u ↦ u⟦s⟧' ≫ t.counitIso.hom.app (Y⟦n⟧)
        left_inv := fun f ↦ (cga (· ≫ t.counitIso.hom.app (Y⟦n⟧))
          (t.functor.map_comp (t.unitIso.hom.app Z) (t.inverse.map f))).trans
          ((assoc _ _ _).trans ((cga (t.functor.map (t.unitIso.hom.app Z) ≫ ·)
            (t.counitIso.hom.naturality f)).trans
            ((assoc _ _ f).symm.trans
             ((cga (· ≫ f) (t.functor_unitIso_comp Z)).trans (id_comp f)))))
        right_inv := fun u ↦ (cga (t.unitIso.hom.app Z ≫ ·)
          (t.inverse.map_comp (t.functor.map u) (t.counitIso.hom.app (Y⟦n⟧)))).trans
          ((assoc _ _ _).symm.trans ((cga (· ≫ _) (t.unitIso.hom.naturality u).symm).trans
            ((assoc _ _ _).trans
             ((cga (u ≫ ·) (t.unit_inverse_comp (Y⟦n⟧))).trans (comp_id u))))) }
     refine ⟨fun f₁ f₂ hf ↦ tr.injective (hb.1 ?_), fun g ↦ ?_⟩
     · exact (ΨD.map_comp (t.unitIso.hom.app Z) (f₁⟦-s⟧')).trans
        ((cga (ΨD.map (t.unitIso.hom.app Z) ≫ ·)
         ((cMn ((ΨD.commShiftIso (-s)).hom.app (Y⟦n⟧))).mp
          ((Functor.commShiftIso_hom_naturality ΨD f₁ (-s)).trans
           ((cga ((ΨD.commShiftIso (-s)).hom.app (Z⟦s⟧) ≫ ·)
            (cga (shiftFunctor _ (-s)).map (show ΨD.map f₁ = ΨD.map f₂ from hf))).trans
            (Functor.commShiftIso_hom_naturality ΨD f₂ (-s)).symm)))).trans
         (ΨD.map_comp (t.unitIso.hom.app Z) (f₂⟦-s⟧')).symm)
     · let cZ := (ΨD.commShiftIso (-s)).hom.app (Z⟦s⟧)
       let cY := (ΨD.commShiftIso (-s)).app (Y⟦n⟧)
       obtain ⟨u, hu⟩ := hb.2 (ΨD.map (t.unitIso.hom.app Z) ≫ cZ ≫ g⟦-s⟧' ≫ cY.inv)
       refine ⟨tr.symm u, (shiftEquiv _ s).inverse.map_injective ((cEp cZ).mp ?_)⟩
       apply (cEp (ΨD.map (t.unitIso.hom.app Z))).mp
       have nu := Functor.commShiftIso_hom_naturality ΨD (tr.symm u) (-s)
       have htu : ΨD.map (t.unitIso.hom.app Z) ≫ ΨD.map ((tr.symm u)⟦-s⟧') = ΨD.map u :=
        (ΨD.map_comp _ _).symm.trans (cga ΨD.map (tr.right_inv u))
       have zn : (g⟦-s⟧' ≫ cY.inv) ≫ cY.hom = g⟦-s⟧' := (assoc _ _ _).trans
        ((cga (g⟦-s⟧' ≫ ·) cY.inv_hom_id).trans (comp_id _))
       exact (cga (ΨD.map (t.unitIso.hom.app Z) ≫ ·) nu.symm).trans
        ((assoc _ _ _).symm.trans ((cga (· ≫ cY.hom) (htu.trans hu)).trans
         ((assoc (ΨD.map (t.unitIso.hom.app Z)) _ cY.hom).trans
          (cga (ΨD.map (t.unitIso.hom.app Z) ≫ ·)
           ((assoc cZ _ cY.hom).trans (cga (cZ ≫ ·) zn))))))
  have zg : PX.IsTriangulated :=
   { exists_zero := ⟨ZB, z7, fun _ ↦
      ⟨fun _ _ _ ↦ z7.eq_of_src _ _, fun _ ↦ ⟨0, (ΨD.map_isZero z7).eq_of_src _ _⟩⟩⟩
     isStableUnderShiftBy := fun s ↦ ⟨zj s⟩
     ext₂' := fun T hT h1 h3 ↦ ⟨T.obj₂, fun n ↦ by
      have hA := ΨD.map_distinguished T hT; let p := (ΨD.commShiftIso (1 : ℤ)).app T.obj₁
      let d := (ΨD.commShiftIso (-1 : ℤ)).app T.obj₃
      exact qbS (l T.mor₃) (l T.mor₂) (l T.mor₁) (l T.invRotate.mor₁)
       (l (ΨD.map T.mor₃ ≫ p.hom)) (l (ΨD.map T.mor₂)) (l (ΨD.map T.mor₁))
       (l (d.inv ≫ ΨD.map T.invRotate.mor₁)) ((l p.inv).comp (mA _ _))
       (mA T.obj₃ _) (mA T.obj₂ _) (mA T.obj₁ _) ((l d.inv).comp (mA _ _))
       (fun x ↦ by
        change ΨD.map (T.mor₃ ≫ x) = (ΨD.map T.mor₃ ≫ p.hom) ≫ p.inv ≫ ΨD.map x
        rw [ΨD.map_comp, assoc, p.hom_inv_id_assoc])
       (fun x ↦ ΨD.map_comp _ x) (fun x ↦ ΨD.map_comp _ x)
       (fun x ↦ (cga (d.inv ≫ ·) (ΨD.map_comp _ x)).trans (assoc _ _ _).symm)
       (fun a ↦ (assoc _ _ a).symm.trans (by rw [comp_distTriang_mor_zero₂₃ _ hT, zero_comp]))
       (fun x hx ↦ let ⟨a, ha⟩ := yE2 _ hT x hx; ⟨a, ha.symm⟩)
       (fun x hx ↦ let ⟨a, ha⟩ := yE2 _ (iRD _ hT) x hx
        ⟨a, ha.symm⟩)
       (fun x hx ↦ let ⟨a, ha⟩ := yE2 _ (rDT _ hA) x hx
        ⟨a, ha.symm⟩)
       (fun x hx ↦ let ⟨a, ha⟩ := yE2 _ hA x hx; ⟨a, ha.symm⟩)
       (fun b ↦ by
        change (d.inv ≫ ΨD.map T.invRotate.mor₁) ≫ ΨD.map T.mor₁ ≫ b = 0
        have hz : ΨD.map T.invRotate.mor₁ ≫ ΨD.map T.mor₁ = 0 := (ΨD.map_comp _ _).symm.trans
         ((cga ΨD.map (cZ1 _ (iRD _ hT))).trans
          (ΨD.map_zero _ _))
        exact ((assoc _ _ _).trans (cga (d.inv ≫ ·) ((assoc _ _ _).symm.trans
          ((cga (· ≫ b) hz).trans zero_comp)))).trans comp_zero)
       ((show Bijective (l p.inv) from ⟨fun _ _ h ↦ (cEp p.inv).mp h,
        fun y ↦ ⟨p.hom ≫ y, p.inv_hom_id_assoc y⟩⟩).comp (zj (1 : ℤ) T.obj₁ h1 n))
       (h3 n) (h1 n)
       ((show Bijective (l d.inv) from ⟨fun _ _ h ↦ (cEp d.inv).mp h,
        fun y ↦ ⟨d.hom ≫ y, d.inv_hom_id_assoc y⟩⟩).comp
        (zj (-1 : ℤ) T.obj₃ h3 n)),
      ⟨Iso.refl _⟩⟩ }
  exact v ((sFZ _ ℤ).app Y) (qaQ PX zg (fun e hZ n ↦ za e (hZ n)) (fun {J} _ K hK n ↦ by
    let zi := qh K; let hcA := r K
    refine ⟨fun _ _ hf ↦ zi.hom_ext fun ⟨j⟩ ↦ (hK j n).1 (by
      change ΨD.map (_ ≫ _) = ΨD.map (_ ≫ _); simp only [ΨD.map_comp]
      exact cga _ hf),
     fun g ↦ ⟨zi.desc (Cofan.mk _ fun j ↦ ((hK j n).2 (ΨD.map (Q.map (q0 K j)) ≫ g)).choose),
      hcA.hom_ext fun ⟨j⟩ ↦ by
       change ΨD.map _ ≫ ΨD.map _ = _; rw [← ΨD.map_comp,
        show Q.map _ ≫ zi.desc _ = _ from zi.fac _ ⟨j⟩]
       exact ((hK j n).2 _).choose_spec⟩⟩)
   (c Y) X 0)
 have z2 : ΨD.Full := ⟨fun g ↦ (o _ _).2 g⟩
 have k : ΨD.Faithful := ⟨fun h ↦ (o _ _).1 h⟩
 have _ := z2; have _ := k
 refine ⟨z2, k, ⟨qaQ ΨD.essImage inferInstance (fun e ⟨Z, ⟨eZ⟩⟩ ↦ ⟨Z, ⟨eZ ≪≫ e⟩⟩)
  (fun {J} _ L hL ↦ ?_)
  (zc ΨD.essImage inferInstance (fun e ⟨Z, ⟨eZ⟩⟩ ↦ ⟨Z, ⟨eZ ≪≫ e⟩⟩) fun X ↦ ⟨X, ⟨Iso.refl _⟩⟩)⟩⟩
 let Kj : J → CCpx B := fun j ↦ Q.objPreimage (hL j).choose
 let ej : ∀ j, ΨD.obj (Q.obj (Kj j)) ≅ Q.obj (L j) := fun j ↦ ΨD.mapIso (Q.objObjPreimageIso _) ≪≫
  (hL j).choose_spec.some
 let z4 := r Kj; let z3 := qh L
 exact ⟨Q.obj (q9 Kj), ⟨{ hom := z4.desc (Cofan.mk _ fun j ↦ (ej j).hom ≫ Q.map (q0 L j))
                          inv := z3.desc (Cofan.mk _ fun j ↦ (ej j).inv ≫ ΨD.map (Q.map (q0 Kj j)))
                          hom_inv_id := z4.hom_ext fun ⟨j⟩ ↦ by
                           let s1 := Cofan.mk (Q.obj (q9 L)) fun i ↦ (ej i).hom ≫ Q.map (q0 L i)
                           let s2 := Cofan.mk (ΨD.obj (Q.obj (q9 Kj)))
                            fun i ↦ (ej i).inv ≫ ΨD.map (Q.map (q0 Kj i))
                           have f1 : ΨD.map (Q.map (q0 Kj j)) ≫ z4.desc s1 = (ej j).hom ≫
                             Q.map (q0 L j) := z4.fac s1
                            ⟨j⟩
                           have f2 : Q.map (q0 L j) ≫ z3.desc s2 = (ej j).inv ≫
                             ΨD.map (Q.map (q0 Kj j)) := z3.fac s2
                            ⟨j⟩
                           exact ((assoc _ _ _).symm.trans (cga (· ≫ z3.desc s2) f1)).trans
                            ((assoc _ _ _).trans ((cga ((ej j).hom ≫ ·) f2).trans
                             (((ej j).hom_inv_id_assoc _).trans (comp_id _).symm)))
                          inv_hom_id := z3.hom_ext fun ⟨j⟩ ↦ by
                           let s1 := Cofan.mk (Q.obj (q9 L)) fun i ↦ (ej i).hom ≫ Q.map (q0 L i)
                           let s2 := Cofan.mk (ΨD.obj (Q.obj (q9 Kj)))
                            fun i ↦ (ej i).inv ≫ ΨD.map (Q.map (q0 Kj i))
                           have f1 : ΨD.map (Q.map (q0 Kj j)) ≫ z4.desc s1 = (ej j).hom ≫
                             Q.map (q0 L j) := z4.fac s1
                            ⟨j⟩
                           have f2 : Q.map (q0 L j) ≫ z3.desc s2 = (ej j).inv ≫
                             ΨD.map (Q.map (q0 Kj j)) := z3.fac s2
                            ⟨j⟩
                           exact ((assoc _ _ _).symm.trans (cga (· ≫ z4.desc s1) f2)).trans
                            ((assoc _ _ _).trans ((cga ((ej j).inv ≫ ·) f1).trans
                             (((ej j).inv_hom_id_assoc _).trans (comp_id _).symm))) }⟩⟩

private def qay (A : Type u) [Ring A] (T : Type u) [ACG T] [Module A T] : Prop := ∃ (P1 : Type u)
 (_ : ACG P1) (_ : Module A P1) (P0 : Type u) (_ : ACG P0) (_ : Module A P0) (ι : P1 →ₗ[A] P0)
  (π : P0 →ₗ[A] T),
  MFn A P1 ∧ Projective A P1 ∧ MFn A P0 ∧ Projective A P0 ∧ Injective ι ∧ Surjective π ∧ range ι
   = ker π

private lemma qcj {A : Type u} [Ring A] [HDC A] (T : Type u) [ACG T] [Module A T] (h : qay A T) :
  qw ((sFun A 0).obj (of A T)) := by
 let S0 := sFun A 0; obtain ⟨P1, g1, m1, P0, g0, m0, ι, π, v, w, s, t, hι, hπ, z⟩ := h
 let _ := g1; let _ := m1; let _ := g0; let _ := m0
 have hc : ∀ (X : Type u) [ACG X] [Module A X], MFn A X → Projective A X → qw (S0.obj (of A X)) :=
   fun X _ _ hf hp ↦ by
  obtain ⟨r, i, p, hs⟩ := qaA X hf hp
  exact qch (S0.map (ofHom i)) (S0.map (ofHom p))
   (by rw [← S0.map_comp, show ofHom i ≫ ofHom p = 𝟙 _ from mhx hs, S0.map_id])
   (qbg ((singleFunctorIsoCompQ _ 0).app _).symm (qbx (qby r 0)))
 let S := ShortComplex.mk (ofHom ι) (ofHom π)
  (mhx (lme fun u ↦ show π (ι u) = 0 from mem_ker.mp (z ▸ mRS ι u)))
 have hS : S.ShortExact :=
  { mono_f := (mmi _).mpr hι
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hπ
    exact := (qbs S).mpr fun x hx ↦ (SetLike.ext_iff.mp z x).mpr hx }
 have y : hS.singleTriangle ∈ distTriang (DCat A) := hS.singleTriangle_distinguished
 exact fun {ι} _ ↦ qci _ (rDT _ (rDT _ y)) (qbv (X := S0.obj (of A P1)) (hc P1 v w) (1 : ℤ))
  (qbv (X := S0.obj (of A P0)) (hc P0 s t) (1 : ℤ))

private lemma qbd {A : Type u} [Ring A] [HDC A]
  {P1 P0 T : Type u} [ACG P1] [Module A P1] [ACG P0] [Module A P0]
  [ACG T] [Module A T] (ι : P1 →ₗ[A] P0) (π : P0 →ₗ[A] T)
  (s : Projective A P1) (r : Projective A P0)
  (hι : Injective ι) (hπ : Surjective π) (w : range ι = ker π)
  (z : ∀ g : P1 →ₗ[A] T, ∃ h : P0 →ₗ[A] T, h.comp ι = g)
  (n : ℤ) (hn : n ≠ 0)
  (f : (sFun A 0).obj (of A T) ⟶ ((sFun A 0).obj (of A T))⟦n⟧) : f = 0 := by
 let MT := of A T; let C := qaF ι; obtain ⟨v, y, q, hq⟩ := qbk s r hι hπ w
 have _ := y; have _ := hq
 let e0 : Q.obj C ≅ (singleFunctor _ 0).obj MT := asIso (Q.map q) ≪≫
  ((singleFunctorIsoCompQ _ 0).app MT).symm
 let e1 : ((singleFunctor _ 0).obj MT)⟦n⟧ ≅ Q.obj ((q7 MT 0)⟦n⟧) := (shiftFunctor _ n).mapIso
  ((singleFunctorIsoCompQ _ 0).app MT) ≪≫ ((Q.commShiftIso n).app _).symm
 obtain ⟨φ, hφ⟩ := qt C ((q7 MT 0)⟦n⟧) (e0.hom ≫ f ≫ e1.hom)
 have hH : NEm (Homotopy φ 0) := if hn1 : n = 1 then by
   subst hn1
   let eX : ((q7 MT 0)⟦(1 : ℤ)⟧).X (-1) ≅ MT := eqToIso
    (cga (q7 MT 0).X (show (-1 : ℤ) + 1 = 0 by omega)) ≪≫ sObX 0 MT
   obtain ⟨h, hh⟩ := z (φ.f (-1) ≫ eX.hom).hom
   let hf : ∀ p q : ℤ, C.X p ⟶ ((q7 MT 0)⟦(1 : ℤ)⟧).X q := fun p q ↦
    if hp : p = 0 then if hq : q = -1 then
     eqToHom (show C.X p = of A P0 by subst hp; rfl) ≫ ofHom h ≫ eX.inv ≫ eqToHom
      (cga ((q7 MT 0)⟦(1 : ℤ)⟧).X hq.symm)
    else 0 else 0
   exact ⟨
    { hom := hf
      zero := fun p q hpq ↦ by
       dsimp only [hf]; by_cases hp : p = 0
       · rw [dif_pos hp, dif_neg fun hq ↦ hpq (show q + 1 = p by omega)]
       · rw [dif_neg hp]
      comm := fun p ↦ by
       rw [dNext_eq hf (show (up ℤ).Rel p (p + 1) from rfl), prevD_eq hf
        (show (up ℤ).Rel (p - 1) p from sub_add_cancel p 1),
        zero_f, add_zero]
       rcases eq_or_ne p (-1) with rfl | hp
       · have h1 : (-1 : ℤ) + 1 = 0 := by omega
         dsimp only [hf]; rw [dif_pos h1, dif_pos rfl, dif_neg
          (by omega), zero_comp, add_zero]
         have hd : C.d (-1) (-1 + 1) ≫ eqToHom (show C.X (-1 + 1) = _ by rw [h1]; rfl) =
           ofHom ι := (fun q (hq : q = 0) ↦ by
          subst hq; dsimp only [C, qaF]; simp) _ h1
         simp only [← assoc] at hd ⊢
         have hιh : ofHom ι ≫ ofHom h = φ.f (-1) ≫ eX.hom := mhx hh
         refine ((cga (· ≫ eqToHom _) ((cga (· ≫ eX.inv)
          ((cga (· ≫ ofHom h) hd).trans hιh)).trans
          ((assoc _ _ _).trans (by rw [eX.hom_inv_id, comp_id])))).trans
          (by rw [eqToHom_refl, comp_id])).symm
       · exact (sZrX 0 MT (p + 1) (by omega)).eq_of_tgt _ _ }⟩
  else ⟨Homotopy.ofEq (che _ _ fun m ↦ if hm1 : m = -1 then by
    subst hm1; exact (sZrX 0 MT (-1 + n) (by omega)).eq_of_tgt _ _
   else if hm0 : m = 0 then by
    subst hm0; exact (sZrX 0 MT (0 + n) (by omega)).eq_of_tgt _ _
   else (v m (by omega)).eq_of_src _ _)⟩
 obtain ⟨H⟩ := hH; have t : Q.map φ = 0 := by simpa using Q_map_eq_of_homotopy (C := MCat A) H
 rw [← cEp e0.hom, ← cMn e1.hom, comp_zero, zero_comp, assoc, ← hφ, t]

private noncomputable def qbe {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} (δ : G1 ⟶ G0)
  [G1.Additive] [G0.Additive]
  (Y : CCpx S) : CCpx R where
 X n := of R (↥(G1.obj (Y.X (n + 1))) × ↥(G0.obj (Y.X n)))
 d i j := if h : i + 1 = j then ofHom
   { toFun := fun p ↦ (-G1.map (Y.d (i + 1) (j + 1)) p.1,
      (G1.map (eqToHom (by rw [h])) ≫ δ.app (Y.X j)) p.1 + G0.map (Y.d i j) p.2)
     map_add' := fun _ _ ↦ pex (by dsimp; rw [map_add, neg_add])
      (by dsimp; simp only [map_add]; abel)
     map_smul' := fun r p ↦ pex (by simp) (by simp [smul_add]) }
  else 0
 shape _ _ h := dif_neg h
 d_comp_d' i j l hij hjl := by
  change i + 1 = j at hij; change j + 1 = l at hjl; rw [dif_pos hij, dif_pos hjl]
  refine mhx (lme fun p ↦ pex ?_ ?_)
  · change -G1.map (Y.d (j + 1) (l + 1)) (-G1.map (Y.d (i + 1) (j + 1)) p.1) = 0
    rw [map_neg, neg_neg, ← ModuleCat.comp_apply, ← G1.map_comp, Y.d_comp_d, G1.map_zero]; rfl
  · subst hij; subst hjl
    simp only [eqToHom_refl, G1.map_id, id_comp]
    change δ.app _ (-G1.map (Y.d (i + 1) (i + 1 + 1)) p.1) + G0.map (Y.d (i + 1) (i + 1 + 1))
     (δ.app _ p.1 + G0.map (Y.d i (i + 1)) p.2) = 0
    have hn := cga (fun g ↦ g p.1) (δ.naturality (Y.d (i + 1) (i + 1 + 1)))
    have hd : G0.map (Y.d (i + 1) (i + 1 + 1)) (G0.map (Y.d i (i + 1)) p.2) = 0 := by
     rw [← ModuleCat.comp_apply, ← G0.map_comp, Y.d_comp_d, G0.map_zero]; rfl
    rw [map_neg, map_add, hd, add_zero]; exact neg_add_eq_zero.mpr hn

private noncomputable def q5 {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0) :
  CCpx S ⥤ CCpx R where
 obj := qbe δ
 map φ :=
  { f := fun n ↦ ofHom
     { toFun := fun p ↦ (G1.map (φ.f (n + 1)) p.1, G0.map (φ.f n) p.2)
       map_add' := fun _ _ ↦ pex (map_add _ _ _) (map_add _ _ _)
       map_smul' := fun _ _ ↦ pex (map_smul _ _ _) (map_smul _ _ _) }
    comm' := fun i j hij ↦ by
     change i + 1 = j at hij; subst hij; dsimp only [qbe]; rw [dif_pos rfl, dif_pos rfl]
     refine mhx (lme fun p ↦ pex ?_ ?_)
     · change -G1.map _ (G1.map _ p.1) = G1.map _ (-G1.map _ p.1)
       rw [map_neg, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← G1.map_comp, ←
        G1.map_comp, φ.comm]
     · simp only [eqToHom_refl, G1.map_id, id_comp]
       change δ.app _ (G1.map (φ.f (i + 1)) p.1) + G0.map _ (G0.map (φ.f i) p.2) = G0.map
        (φ.f (i + 1)) (δ.app _ p.1 + G0.map _ p.2)
       rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ←
        ModuleCat.comp_apply, δ.naturality,
        ← G0.map_comp, ← G0.map_comp, φ.comm] }
 map_id _ := che _ _ fun _ ↦ mhx (lme fun p ↦ pex
   (by change G1.map (𝟙 _) p.1 = p.1; simp) (by change G0.map (𝟙 _) p.2 = p.2; simp))
 map_comp _ _ := che _ _ fun _ ↦ mhx (lme fun p ↦ pex
   (by change G1.map _ p.1 = G1.map _ (G1.map _ p.1); simp)
   (by change G0.map _ p.2 = G0.map _ (G0.map _ p.2); simp))

private lemma qD {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  (Y : CCpx S) (i j : ℤ) (h : i + 1 = j)
  (p : ((q5 δ).obj Y).X i) :
  ((q5 δ).obj Y).d i j p = (-G1.map (Y.d (i + 1) (j + 1)) p.1, δ.app (Y.X j)
   (G1.map (eqToHom (cga Y.X h)) p.1) + G0.map (Y.d i j) p.2) := by
 dsimp only [q5, qbe]; rw [dif_pos h]; rfl

private noncomputable def qbC {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  {X Y : CCpx S} {φ ψ : X ⟶ Y} (H : Homotopy φ ψ) :
  Homotopy ((q5 δ).map φ) ((q5 δ).map ψ) :=
 let hf : ∀ p q : ℤ, ((q5 δ).obj X).X p ⟶ ((q5 δ).obj Y).X q := fun p q ↦ ofHom
   { toFun := fun z ↦ (-G1.map (H.hom (p + 1) (q + 1)) z.1, G0.map (H.hom p q) z.2)
     map_add' := fun _ _ ↦ pex (by dsimp; rw [map_add, neg_add]) (map_add _ _ _)
     map_smul' := fun _ _ ↦ pex (by simp) (map_smul _ _ _) }
 { hom := hf
   zero := fun p q hpq ↦ by
    dsimp only [hf]; rw [H.zero p q hpq, H.zero (p + 1) (q + 1) fun h : q + 1 + 1 = p + 1 ↦
     hpq (show q + 1 = p by omega), G1.map_zero, G0.map_zero]
    exact mhx (lme fun _ ↦ pex neg_zero rfl)
   comm := fun i ↦ by
    have w := H.comm (i + 1); have v := H.comm i
    rw [dNext_eq _ (show (up ℤ).Rel (i + 1) (i + 1 + 1) from rfl), prevD_eq _
     (show (up ℤ).Rel i (i + 1) from rfl)] at w
    rw [dNext_eq _ (show (up ℤ).Rel i (i + 1) from rfl), prevD_eq _
     (show (up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at v
    rw [dNext_eq hf (show (up ℤ).Rel i (i + 1) from rfl), prevD_eq hf
     (show (up ℤ).Rel (i - 1) i from sub_add_cancel i 1)]
    refine mhx (lme fun z ↦ ?_)
    have y : i - 1 + 1 = i := sub_add_cancel i 1; have h1 := cga (fun g ↦ G1.map g z.1) w
    have h0 := cga (fun g ↦ G0.map g z.2) v
    simp only [Functor.map_add, Functor.map_comp, hom_add, ModuleCat.hom_comp,
     LinearMap.add_apply, LinearMap.comp_apply] at h1 h0
    let dz := ((q5 δ).obj X).d i (i + 1) z
    let hz := ((q5 δ).obj Y).d (i - 1) i
     (-G1.map (H.hom (i + 1) (i - 1 + 1)) z.1, G0.map (H.hom i (i - 1)) z.2)
    have s : dz = _ := qD δ X i (i + 1) rfl z; have t : hz = _ := qD δ Y (i - 1) i y _
    refine pex ?_ ?_
    · change G1.map (φ.f (i + 1)) z.1 = -G1.map _ dz.1 + hz.1 + G1.map (ψ.f (i + 1)) z.1
      rw [s, t]; dsimp only; rw [map_neg, neg_neg, map_neg, neg_neg, h1]
      congr 2; rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← G1.map_comp, ← G1.map_comp]
      exact cga (fun g ↦ G1.map g z.1)
       ((show ∀ a b : ℤ, a = b → H.hom (i + 1) b ≫ Y.d b (i + 1) = H.hom (i + 1) a ≫ Y.d a
         (i + 1) by rintro _ _ rfl; rfl) _ _ y)
    · change G0.map (φ.f i) z.2 = G0.map _ dz.2 + hz.2 + G0.map (ψ.f i) z.2
      rw [s, t]; dsimp only
      rw [eqToHom_refl, G1.map_id, ModuleCat.id_apply, map_add, map_neg, map_neg, h0]
      have hδ : δ.app (Y.X i) (G1.map (eqToHom (cga Y.X y))
        (G1.map (H.hom (i + 1) (i - 1 + 1)) z.1)) =
        G0.map (H.hom (i + 1) i) (δ.app (X.X (i + 1)) z.1) := by
       have hH : H.hom (i + 1) (i - 1 + 1) ≫ eqToHom (cga Y.X y) = H.hom (i + 1) i :=
        (show ∀ (a b : ℤ) (h : a = b), H.hom (i + 1) a ≫ eqToHom (cga Y.X h) = H.hom (i + 1) b
         by rintro _ _ rfl; exact comp_id _) _ _ y
       change (G1.map (H.hom (i + 1) (i - 1 + 1)) ≫ G1.map (eqToHom _) ≫ δ.app (Y.X i)) z.1 = _
       rw [← assoc, ← G1.map_comp, hH, δ.naturality]; rfl
      rw [hδ]; abel }

private noncomputable def qX {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  (s : ℤ) : shiftFunctor _ s ⋙ q5 δ ≅ q5 δ ⋙ shiftFunctor _ s :=
 have y : ∀ {A B : MCat R} (g : A ⟶ B) (u : ℤ) (r : R) (x : A), u • g (r • x) = r • (u • g x) :=
   fun g u r x ↦ by rw [g.hom.map_smul, smul_comm]
 have z : ∀ {Y : CCpx S} {a b : ℤ} (h : a = b) (x : G1.obj (Y.X a)), (s.negOnePow : ℤ) • G1.map
   (eqToHom (cga Y.X h.symm)) ((s.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X h)) x) =
    x := fun h x ↦ by
  rw [map_zsmul, ← ModuleCat.comp_apply, ← G1.map_comp, eqToHom_trans, eqToHom_refl, G1.map_id,
   ModuleCat.id_apply, smul_smul, ← Units.val_mul, Int.units_mul_self,
   Units.val_one, one_zsmul]
 NatIso.ofComponents (fun Y ↦ Hom.isoOfComponents (fun n ↦
    let h : n + 1 + s = n + s + 1 := add_right_comm n 1 s
    { hom := ofHom
       { toFun := fun p ↦ ((s.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X h)) p.1, p.2)
         map_add' := fun a b ↦ pex (by
          change (s.negOnePow : ℤ) • (G1.map _) (a.1 + b.1) = (s.negOnePow : ℤ) • (G1.map _)
           a.1 + (s.negOnePow : ℤ) • (G1.map _) b.1
          rw [map_add, smul_add]) rfl
         map_smul' := fun r q ↦ pex (y _ _ r q.1) rfl }
      inv := ofHom
       { toFun := fun p ↦ ((s.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X h.symm)) p.1, p.2)
         map_add' := fun a b ↦ pex (by
          change (s.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X h.symm)) (a.1 + b.1) =
           (s.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X h.symm)) a.1 + (s.negOnePow : ℤ) •
            G1.map (eqToHom (cga Y.X h.symm)) b.1
          rw [map_add, smul_add]) rfl
         map_smul' := fun r q ↦ pex (y _ _ r q.1) rfl }
      hom_inv_id := mhx (lme fun p ↦ pex (z h p.1) rfl)
      inv_hom_id := mhx (lme fun p ↦ pex (z h.symm p.1) rfl) })
   fun i j hij ↦ by
    change i + 1 = j at hij; subst hij
    refine mhx (lme fun p ↦ ?_)
    symm
    change ((s.negOnePow : ℤ) • G1.map (eqToHom _) (((q5 δ).obj (Y⟦s⟧)).d i (i + 1) p).1,
      (((q5 δ).obj (Y⟦s⟧)).d i (i + 1) p).2) =
     (s.negOnePow : ℤ) • (((q5 δ).obj Y).d (i + s) (i + 1 + s)
      ((s.negOnePow : ℤ) • G1.map (eqToHom _) p.1, p.2))
    rw [qD δ (Y⟦s⟧) i (i + 1) rfl p, qD δ Y (i + s) (i + 1 + s) (add_right_comm i 1 s).symm
      (((s.negOnePow : ℤ) • G1.map _ p.1, p.2) : ((q5 δ).obj Y).X (i + s))]
    refine pex ?_ ?_
    · change (s.negOnePow : ℤ) • G1.map (eqToHom _)
        (-G1.map ((s.negOnePow : ℤ) • Y.d (i + 1 + s) (i + 1 + 1 + s)) p.1) =
       (s.negOnePow : ℤ) • (-G1.map (Y.d (i + s + 1) (i + 1 + s + 1))
        ((s.negOnePow : ℤ) • G1.map (eqToHom _) p.1))
      let p1 : G1.obj (Y.X (i + 1 + s)) := p.1
      have w : ((s.negOnePow : ℤ) • G1.map (Y.d (i + 1 + s) (i + 1 + 1 + s))) p1 =
        (s.negOnePow : ℤ) • G1.map (Y.d (i + 1 + s) (i + 1 + 1 + s)) p1 := rfl
      rw [Functor.map_zsmul, w, map_neg, map_zsmul, map_zsmul]; congr 1; congr 1; congr 1
      change (G1.map (Y.d (i + 1 + s) (i + 1 + 1 + s)) ≫ G1.map (eqToHom _)) p1 =
       (G1.map (eqToHom _) ≫ G1.map (Y.d (i + s + 1) (i + 1 + s + 1))) p1
      rw [← G1.map_comp, ← G1.map_comp]
      exact cga (fun g ↦ G1.map g p1)
       ((show ∀ a b : ℤ, ∀ (ha : a = i + s + 1) (hb : b = i + 1 + s + 1), Y.d a b ≫ eqToHom
        (cga Y.X hb) = eqToHom (cga Y.X ha) ≫ Y.d (i + s + 1) (i + 1 + s + 1)
         by
        rintro _ _ rfl rfl; simp) (i + 1 + s) (i + 1 + 1 + s) (by omega) (by omega))
    · let p1 : G1.obj (Y.X (i + 1 + s)) := p.1
      let p2 : G0.obj (Y.X (i + s)) := p.2
      let h1 : i + 1 + s = i + s + 1 := add_right_comm i 1 s
      change δ.app (Y.X (i + 1 + s)) (G1.map (eqToHom rfl) p1) + G0.map
        ((s.negOnePow : ℤ) • Y.d (i + s) (i + 1 + s)) p2 =
       (s.negOnePow : ℤ) • (δ.app (Y.X (i + 1 + s)) (G1.map (eqToHom (cga Y.X h1.symm))
        ((s.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X h1)) p1)) +
        G0.map (Y.d (i + s) (i + 1 + s)) p2)
      have v : ∀ {A B : MCat R} (g : A ⟶ B) (x : A), ((s.negOnePow : ℤ) • g) x =
        (s.negOnePow : ℤ) • g x := fun _ _ ↦ rfl
      rw [eqToHom_refl, G1.map_id, ModuleCat.id_apply, Functor.map_zsmul, v, smul_add,
       map_zsmul, map_zsmul, smul_smul,
       ← Units.val_mul, Int.units_mul_self, Units.val_one, one_zsmul,
       ← ModuleCat.comp_apply (G1.map (eqToHom (cga Y.X h1))), ← G1.map_comp,
       eqToHom_trans, eqToHom_refl, G1.map_id, ModuleCat.id_apply])
  fun {Y1 Y2} φ ↦ che _ _ fun n ↦ mhx (lme fun p ↦ pex (by
    have hφ : φ.f (n + 1 + s) ≫ eqToHom (cga Y2.X (add_right_comm n 1 s)) = eqToHom
      (cga Y1.X (add_right_comm n 1 s)) ≫ φ.f (n + s + 1) :=
     (show ∀ a b : ℤ, ∀ h : a = b, φ.f a ≫ eqToHom (cga Y2.X h) = eqToHom (cga Y1.X h) ≫ φ.f b
      by rintro _ _ rfl; simp) _ _
      (add_right_comm n 1 s)
    change (s.negOnePow : ℤ) • (G1.map (φ.f (n + 1 + s)) ≫ G1.map (eqToHom _)) p.1 = G1.map
     (φ.f (n + s + 1)) ((s.negOnePow : ℤ) • G1.map (eqToHom _) p.1)
    rw [map_zsmul, ← G1.map_comp, hφ, G1.map_comp]; rfl) rfl)

private noncomputable abbrev qa5 {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0) :
  (q5 δ).CommShift ℤ where
 commShiftIso := qX δ
 commShiftIso_zero := by
  refine Iso.ext (NatTrans.ext (funext fun Y ↦ che _ _ fun n ↦ ?_))
  have hr : ∀ (a b : ℤ) (h : a = b) (z : ((q5 δ).obj Y).X a), eqToHom (cga ((q5 δ).obj Y).X h) z
    =
    (G1.map (eqToHom (by rw [h])) z.1, G0.map (eqToHom (by rw [h])) z.2) := by
   rintro _ _ rfl _; exact pex (by simp) (by simp)
  refine mhx (lme fun p ↦ ?_)
  let z0 : ((q5 δ).obj Y).X n := (((q5 δ).map ((sFZ _ ℤ).app Y).hom).f n) p
  have he : (((Functor.CommShift.isoZero (q5 δ) ℤ).hom.app Y).f n) p = eqToHom
    (cga ((q5 δ).obj Y).X (add_zero n).symm) z0 := by
   dsimp [Functor.CommShift.isoZero, z0]; rfl
  refine Eq.trans ?_ (he.trans (hr n (n + 0) (add_zero n).symm z0)).symm
  let p1 : G1.obj (Y.X ((n + 1) + 0)) := p.1; let p2 : G0.obj (Y.X (n + 0)) := p.2
  have h1 : (0 : ℤ).negOnePow • G1.map
    (eqToHom (cga Y.X (show (n + 1) + 0 = (n + 0) + 1 by omega))) p1 =
    G1.map (eqToHom (cga Y.X (show n + 1 = (n + 0) + 1 by omega))) z0.1 := by
   have s : z0.1 = G1.map (eqToHom (cga Y.X (add_zero (n + 1)))) p1 := rfl
   rw [s, Int.negOnePow_zero, one_smul]
   exact (cga (fun m : G1.obj _ ⟶ G1.obj _ ↦ m p1) ((G1.map_comp _ _).symm.trans
    (cga G1.map (eqToHom_trans _ _)))).symm
  have h2 : p2 = G0.map (eqToHom (cga Y.X (add_zero n).symm)) z0.2 := by
   have t : z0.2 = G0.map (eqToHom (cga Y.X (add_zero n))) p2 := rfl; rw [t]
   exact (cga (fun m : G0.obj _ ⟶ G0.obj _ ↦ m p2) ((G0.map_comp _ _).symm.trans
    ((cga G0.map (eqToHom_trans _ _)).trans
     ((cga G0.map (eqToHom_refl _ rfl)).trans (G0.map_id _))))).symm
  exact pex h1 h2
 commShiftIso_add a b := by
  refine Iso.ext (NatTrans.ext (funext fun Y ↦ che _ _ fun n ↦ ?_))
  have hr : ∀ (u v : ℤ) (h : u = v) (z : ((q5 δ).obj Y).X u), eqToHom (cga ((q5 δ).obj Y).X h) z
    =
    (G1.map (eqToHom (by rw [h])) z.1, G0.map (eqToHom (by rw [h])) z.2) := by
   rintro _ _ rfl _; exact pex (by simp) (by simp)
  refine mhx (lme fun p ↦ ?_)
  let p0 : ((q5 δ).obj (Y⟦a⟧⟦b⟧)).X n :=
   (G1.map (eqToHom (cga Y.X (show n + 1 + (a + b) = n + 1 + b + a by omega))) p.1, G0.map
    (eqToHom (cga Y.X (show n + (a + b) = n + b + a by omega))) p.2)
  let p1 : ((q5 δ).obj Y).X (n + b + a) := (((qX δ a).hom.app Y).f (n + b))
   ((((qX δ b).hom.app (Y⟦a⟧)).f n) p0)
  change ((qX δ (a + b)).hom.app Y).f n p = eqToHom
   (cga ((q5 δ).obj Y).X (show n + b + a = n + (a + b) by omega)) p1
  rw [hr _ _ (show n + b + a = n + (a + b) by omega) p1]
  have r : p1 = ((a.negOnePow : ℤ) • G1.map (eqToHom (cga Y.X (add_right_comm (n + b) 1 a)))
     ((b.negOnePow : ℤ) • G1.map
      (eqToHom (cga Y.X (show n + 1 + b + a = n + b + 1 + a by omega))) p0.1),
    p0.2) := rfl
  rw [r]; dsimp only [p0]
  refine pex ?_ (by
   let w : G0.obj (Y.X (n + (a + b))) := p.2
   exact (show ∀ (u v : ℤ) (e : u = v) (z : G0.obj (Y.X u)), z = G0.map
    (eqToHom (cga Y.X e.symm)) (G0.map (eqToHom (cga Y.X e)) z)
    by rintro _ _ rfl _; simp) _ _ (by omega) w)
  have h4 : ∀ (i0 i1 i2 i3 i4 : ℤ) (e1 : i0 = i1) (e2 : i1 = i2) (e3 : i2 = i3) (e4 : i3 = i4)
    (x : G1.obj (Y.X i0)),
    G1.map (eqToHom (cga Y.X (e1.trans (e2.trans (e3.trans e4))))) x =
    G1.map (eqToHom (cga Y.X e4)) (G1.map (eqToHom (cga Y.X e3))
     (G1.map (eqToHom (cga Y.X e2)) (G1.map (eqToHom (cga Y.X e1)) x))) :=
   by rintro _ _ _ _ _ rfl rfl rfl rfl _; simp
  let y : G1.obj (Y.X (n + 1 + (a + b))) := p.1
  change ((a + b).negOnePow : ℤ) • G1.map (eqToHom _) y = _
  simp only [Int.negOnePow_add, Units.val_mul, map_zsmul, smul_smul]
  rw [mul_comm (a.negOnePow : ℤ) (b.negOnePow : ℤ)]; congr 1
  exact h4 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) y

private lemma qaW {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  {X Y : CCpx S} (φ : X ⟶ Y) :
  ∃ t : (q5 δ).obj (mCne φ) ⟶ mCne ((q5 δ).map φ), ∀ n : ℤ,
    (t.f n ≫ (mappingCone.fst ((q5 δ).map φ)).1.v n (n + 1) rfl = ofHom
      { toFun := fun p ↦ (-G1.map ((mappingCone.fst φ).1.v (n + 1) (n + 1 + 1) rfl) p.1,
         G0.map ((mappingCone.fst φ).1.v n (n + 1) rfl) p.2)
        map_add' := fun _ _ ↦ pex (by dsimp; rw [map_add, neg_add]) (map_add _ _ _)
        map_smul' := fun _ _ ↦ pex (by simp) (map_smul _ _ _) }) ∧
    (t.f n ≫ (mappingCone.snd ((q5 δ).map φ)).v n n (add_zero n) = ofHom
      { toFun := fun p ↦ (G1.map ((mappingCone.snd φ).v (n + 1) (n + 1) (add_zero _)) p.1,
         G0.map ((mappingCone.snd φ).v n n (add_zero n)) p.2)
        map_add' := fun _ _ ↦ pex (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ ↦ pex (map_smul _ _ _) (map_smul _ _ _) }) := by
 let _ := qa5 δ; let F := q5 δ; let z := mappingCone.fst φ; let y := mappingCone.snd φ
 let inlS := mappingCone.inl φ; let a := mappingCone.inr φ
 let c := mappingCone.fst (F.map φ); let e := mappingCone.snd (F.map φ)
 let r := mappingCone.inl (F.map φ); let s := mappingCone.inr (F.map φ)
 let pX : ∀ n, (F.obj (mCne φ)).X n ⟶ (F.obj X).X (n + 1) := fun n ↦ ofHom
  { toFun := fun p ↦ (-G1.map (z.1.v (n + 1) (n + 1 + 1) rfl) p.1, G0.map (z.1.v n (n + 1) rfl)
     p.2)
    map_add' := fun _ _ ↦ pex (by dsimp; rw [map_add, neg_add]) (map_add _ _ _)
    map_smul' := fun _ _ ↦ pex (by simp) (map_smul _ _ _) }
 let pY : ∀ n, (F.obj (mCne φ)).X n ⟶ (F.obj Y).X n := fun n ↦ ofHom
  { toFun := fun p ↦ (G1.map (y.v (n + 1) (n + 1) (add_zero _)) p.1, G0.map
     (y.v n n (add_zero _)) p.2)
    map_add' := fun _ _ ↦ pex (map_add _ _ _) (map_add _ _ _)
    map_smul' := fun _ _ ↦ pex (map_smul _ _ _) (map_smul _ _ _) }
 have l : ∀ {C : Type u} [Ring C] {K L : CCpx C} (ψ : K ⟶ L) (m : ℤ), (mCne ψ).d m (m + 1) ≫
   (mappingCone.fst ψ).1.v (m + 1) (m + 1 + 1) rfl = -(mappingCone.fst ψ).1.v m (m + 1) rfl ≫
    K.d (m + 1) (m + 1 + 1) ∧
   (mCne ψ).d m (m + 1) ≫ (mappingCone.snd ψ).v (m + 1) (m + 1) (add_zero _) =
    (mappingCone.fst ψ).1.v m (m + 1) rfl ≫ ψ.f (m + 1) + (mappingCone.snd ψ).v m m
     (add_zero _) ≫ L.d m (m + 1) := fun ψ m ↦
  ⟨mappingCone.d_fst_v ψ m (m + 1) (m + 1 + 1) rfl rfl, mappingCone.d_snd_v ψ m (m + 1) rfl⟩
 let k : ∀ n, (F.obj (mCne φ)).X n ⟶ (mCne (F.map φ)).X n :=
  fun n ↦ pX n ≫ r.v (n + 1) n (by omega) + pY n ≫ s.f n
 have o : ∀ n, k n ≫ c.1.v n (n + 1) rfl = pX n ∧ k n ≫ e.v n n (add_zero _) = pY n := fun n ↦
  ⟨by simp [k, c, r, s], by simp [k, e, r, s]⟩
 let t : F.obj (mCne φ) ⟶ mCne (F.map φ) :=
  { f := k
    comm' := fun i j hij ↦ by
     change i + 1 = j at hij; subst hij; rw [mappingCone.ext_to_iff _ _ (i + 1 + 1) rfl]
     refine ⟨?_, ?_⟩
     · rw [assoc, (l (F.map φ) i).1, comp_neg, ← assoc, (o i).1, assoc, (o (i + 1)).1]
       refine mhx (lme fun p ↦ Eq.symm ?_)
       change pX (i + 1) ((F.obj (mCne φ)).d i (i + 1) p) =
        -((F.obj X).d (i + 1) (i + 1 + 1) (pX i p))
       rw [qD δ _ i (i + 1) rfl p, qD δ X (i + 1) (i + 1 + 1) rfl (pX i p)]
       refine pex ?_ ?_
       · change -G1.map _ (-G1.map _ p.1) = -(-G1.map _ (-G1.map _ p.1))
         simp only [map_neg, neg_neg]; rw [← ModuleCat.comp_apply, ← G1.map_comp,
          (l φ (i + 1)).1, G1.map_neg, G1.map_comp]; rfl
       · change G0.map _ (δ.app _ _ + G0.map _ p.2) = -(δ.app _ _ + G0.map _ (G0.map _ p.2))
         have hδn : G0.map (z.1.v (i + 1) (i + 1 + 1) rfl) (δ.app _ p.1) = δ.app _
           (G1.map (z.1.v (i + 1) (i + 1 + 1) rfl) p.1) := by
          rw [← ModuleCat.comp_apply, ← δ.naturality]; rfl
         have g : G0.map (z.1.v (i + 1) (i + 1 + 1) rfl) (G0.map ((mCne φ).d i (i + 1)) p.2) =
           -G0.map (X.d (i + 1) (i + 1 + 1)) (G0.map (z.1.v i (i + 1) rfl) p.2) := by
          rw [← ModuleCat.comp_apply, ← G0.map_comp, (l φ i).1, G0.map_neg, G0.map_comp]; rfl
         rw [eqToHom_refl, G1.map_id, ModuleCat.id_apply, map_add, hδn, g]
         let u := δ.app (X.X (i + 1 + 1)) (G1.map (z.1.v (i + 1) (i + 1 + 1) rfl) p.1)
         let v := G0.map (X.d (i + 1) (i + 1 + 1)) (G0.map (z.1.v i (i + 1) rfl) p.2)
         have b : δ.app (X.X (i + 1 + 1)) ((G1.map (eqToHom (cga X.X rfl))) (pX i p).1) = -u :=
           by
          rw [eqToHom_refl, G1.map_id, ModuleCat.id_apply]; exact map_neg _ _
         exact ((cga (fun w ↦ -(w + v)) b).trans
          ((neg_add (-u) v).trans (cga (· + -v) (neg_neg u)))).symm
     · rw [assoc, (l (F.map φ) i).2, comp_add, ← assoc, (o i).1, ← assoc, (o i).2, assoc,
        (o (i + 1)).2]
       refine mhx (lme fun p ↦ Eq.symm ?_)
       change pY (i + 1) ((F.obj (mCne φ)).d i (i + 1) p) = (F.map φ).f (i + 1) (pX i p) +
        (F.obj Y).d i (i + 1) (pY i p)
       rw [qD δ _ i (i + 1) rfl p, qD δ Y i (i + 1) rfl (pY i p)]
       refine pex ?_ ?_
       · change G1.map _ (-G1.map _ p.1) = G1.map _ (-G1.map _ p.1) + -G1.map _ (G1.map _ p.1)
         have g : G1.map (y.v (i + 1 + 1) (i + 1 + 1) (add_zero _)) (G1.map ((mCne φ).d (i + 1) (i +
           1 + 1)) p.1) =
           G1.map (φ.f (i + 1 + 1)) (G1.map (z.1.v (i + 1) (i + 1 + 1) rfl) p.1) +
           G1.map (Y.d (i + 1) (i + 1 + 1)) (G1.map (y.v (i + 1) (i + 1) (add_zero _)) p.1) :=
            by
          rw [← ModuleCat.comp_apply, ← G1.map_comp, (l φ (i + 1)).2, G1.map_add, G1.map_comp,
           G1.map_comp]; rfl
         rw [map_neg, map_neg, g, neg_add]
       · change G0.map _ (δ.app _ _ + G0.map _ p.2) = G0.map _ (G0.map _ p.2) +
          (δ.app _ _ + G0.map _ (G0.map _ p.2))
         simp only [eqToHom_refl, G1.map_id, ModuleCat.id_apply, map_add]
         have hδn : G0.map (y.v (i + 1) (i + 1) (add_zero _)) (δ.app _ p.1) = δ.app _
           (G1.map (y.v (i + 1) (i + 1) (add_zero _)) p.1) := by
          rw [← ModuleCat.comp_apply, ← δ.naturality]; rfl
         have g : G0.map (y.v (i + 1) (i + 1) (add_zero _)) (G0.map ((mCne φ).d i (i + 1)) p.2) =
           G0.map (φ.f (i + 1)) (G0.map (z.1.v i (i + 1) rfl) p.2) +
           G0.map (Y.d i (i + 1)) (G0.map (y.v i i (add_zero _)) p.2) := by
          rw [← ModuleCat.comp_apply, ← G0.map_comp, (l φ i).2, G0.map_add, G0.map_comp,
           G0.map_comp]; rfl
         exact (ca2 (· + ·) hδn g).trans (add_left_comm _ _ _) }
 exact Exists.intro t o

private lemma qaw {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  {X Y : CCpx S} (φ : X ⟶ Y) :
  let _ := qa5 δ
  ∃ e : (q5 δ).obj (mCne φ) ≅ mCne ((q5 δ).map φ), (q5 δ).map (mappingCone.inr φ) ≫ e.hom =
   mappingCone.inr ((q5 δ).map φ) ∧
   e.hom ≫ (mappingCone.triangle ((q5 δ).map φ)).mor₃ = (q5 δ).map (mappingCone.triangle φ).mor₃
    ≫ ((q5 δ).commShiftIso (1 : ℤ)).hom.app X := by
 let _ := qa5 δ; let F := q5 δ; let k := mappingCone.fst φ; let sndS := mappingCone.snd φ
 let w := mappingCone.inl φ; let t := mappingCone.inr φ
 let s := mappingCone.fst (F.map φ); let r := mappingCone.snd (F.map φ)
 let i := mappingCone.inl (F.map φ); let j := mappingCone.inr (F.map φ); obtain ⟨z, l⟩ := qaW δ φ
 have _ : ∀ n, IsIso (z.f n) := fun n ↦ (cii (z.f n)).mpr (by
  let y : (mCne (F.map φ)).X n → (F.obj (mCne φ)).X n := fun q ↦
   (-G1.map (w.v (n + 1 + 1) (n + 1) (by omega)) (s.1.v n (n + 1) rfl q).1 + G1.map
     (t.f (n + 1)) (r.v n n (add_zero _) q).1,
    G0.map (w.v (n + 1) n (by omega)) (s.1.v n (n + 1) rfl q).2 + G0.map (t.f n)
     (r.v n n (add_zero _) q).2)
  have d : ∀ p, y (z.f n p) = p := fun p ↦ by
   have hx := cga (fun g ↦ g p) (l n).1; have hy := cga (fun g ↦ g p) (l n).2
   have h1 := cga (fun g ↦ G1.map g p.1) (mappingCone.id_X φ (n + 1) (n + 1 + 1) rfl)
   have h0 := cga (fun g ↦ G0.map g p.2) (mappingCone.id_X φ n (n + 1) rfl)
   dsimp only [y]; rw [ModuleCat.comp_apply] at hx hy; rw [hx, hy]
   dsimp only [hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
   simp only [Functor.map_add, Functor.map_comp, hom_add, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply] at h1 h0
   rw [CategoryTheory.Functor.map_id, ModuleCat.id_apply] at h1 h0
   refine pex ?_ h0
   have hn : -(G1.map (w.v (n + 1 + 1) (n + 1) (by omega))
     (-(G1.map (k.1.v (n + 1) (n + 1 + 1) rfl) p.1))) =
     G1.map (w.v (n + 1 + 1) (n + 1) (by omega)) (G1.map (k.1.v (n + 1) (n + 1 + 1) rfl) p.1)
      := by rw [map_neg, neg_neg]
   exact (ca2 (· + ·) hn rfl).trans h1
  have b : ∀ q, z.f n (y q) = q := fun q ↦ by
   have hpx : s.1.v n (n + 1) rfl (z.f n (y q)) = s.1.v n (n + 1) rfl q := by
    rw [← ModuleCat.comp_apply, (l n).1]
    exact pex
     (by change -G1.map _ (-_ + _) = _; simp only [map_add, map_neg, ← ModuleCat.comp_apply,
          ← G1.map_comp, w, t, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
          G1.map_id, G1.map_zero]; simp)
     (by change G0.map _ (_ + _) = _; simp only [map_add, ← ModuleCat.comp_apply, ←
          G0.map_comp, w, t, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
          G0.map_id, G0.map_zero]; simp)
   have a : r.v n n (add_zero _) (z.f n (y q)) = r.v n n (add_zero _) q := by
    rw [← ModuleCat.comp_apply, (l n).2]
    exact pex
     (by change G1.map _ (-_ + _) = _; simp only [map_add, map_neg, ← ModuleCat.comp_apply,
          ← G1.map_comp, w, t, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v,
          G1.map_id, G1.map_zero]; simp)
     (by change G0.map _ (_ + _) = _; simp only [map_add, ← ModuleCat.comp_apply, ←
          G0.map_comp, w, t, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v,
          G0.map_id, G0.map_zero]; simp)
   have c := mappingCone.id_X (F.map φ) n (n + 1) rfl
   refine (cga (fun g ↦ g (z.f n (y q))) c).symm.trans ?_
   change i.v (n + 1) n (by omega) (s.1.v n (n + 1) rfl _) + j.f n (r.v n n (add_zero _) _) = _
   rw [hpx, a]; exact cga (fun g ↦ g q) c
  exact ⟨fun u v h ↦ (d u).symm.trans ((cga y h).trans (d v)), fun q ↦ ⟨y q, b q⟩⟩)
 have _ : IsIso z := hIC z
 have o : ∀ {C : Type u} [Ring C] {K1 K2 : CCpx C} (ψ : K1 ⟶ K2) (m : ℤ),
   (mappingCone.triangle ψ).mor₃.f m = -(mappingCone.fst ψ).1.v m (m + 1) rfl := fun ψ m ↦ by
  have h1 := mappingCone.inl_v_triangle_mor₃_f ψ (m + 1) m (by omega)
  have h2 := mappingCone.inr_f_triangle_mor₃_f ψ m
  exact (mappingCone.ext_from_iff ψ (m + 1) m (by omega) _ _).2 ⟨h1.trans ((comp_neg _ _).trans
                                                   (cga Neg.neg (mappingCone.inl_v_fst_v ψ (m +
                                                     1) m (by omega)))).symm,
                                                   h2.trans ((comp_neg _ _).trans
                                                    ((cga Neg.neg (mappingCone.inr_f_fst_v ψ m (m +
                                                      1) rfl)).trans neg_zero)).symm⟩
 refine ⟨asIso z, che _ _ fun n ↦ ?_, che _ _ fun n ↦ ?_⟩
 · rw [mappingCone.ext_to_iff _ n (n + 1) rfl]
   refine ⟨?_, ?_⟩
   · rw [comp_f, asIso_hom, assoc, (l n).1, mappingCone.inr_f_fst_v]
     exact mhx (lme fun p ↦ pex
      (by change -G1.map _ (G1.map _ p.1) = 0; rw [← ModuleCat.comp_apply, ← G1.map_comp,
           mappingCone.inr_f_fst_v, G1.map_zero]; simp)
      (by change G0.map _ (G0.map _ p.2) = 0; rw [← ModuleCat.comp_apply, ← G0.map_comp,
           mappingCone.inr_f_fst_v, G0.map_zero]; rfl))
   · rw [comp_f, asIso_hom, assoc, (l n).2, mappingCone.inr_f_snd_v]
     exact mhx (lme fun p ↦ pex
      (by change G1.map _ (G1.map _ p.1) = p.1; rw [← ModuleCat.comp_apply, ← G1.map_comp,
           mappingCone.inr_f_snd_v, G1.map_id]; rfl)
      (by change G0.map _ (G0.map _ p.2) = p.2; rw [← ModuleCat.comp_apply, ← G0.map_comp,
           mappingCone.inr_f_snd_v, G0.map_id]; rfl))
 · change z.f n ≫ (mappingCone.triangle (F.map φ)).mor₃.f n =
    (F.map (mappingCone.triangle φ).mor₃).f n ≫ ((qX δ 1).hom.app X).f n
   have hmr := (cga (z.f n ≫ ·) (o (F.map φ) n)).trans
    ((comp_neg (f := z.f n) (g := s.1.v n (n + 1) rfl)).trans (cga Neg.neg (l n).1))
   rw [hmr]
   refine mhx (lme fun p ↦ pex ?_ ?_)
   · change -(-G1.map _ p.1) = ((1 : ℤ).negOnePow : ℤ) • G1.map _ (G1.map _ p.1)
     rw [o φ (n + 1), show ((1 : ℤ).negOnePow : ℤ) = -1 by norm_num, neg_one_zsmul,
      eqToHom_refl, G1.map_id, ModuleCat.id_apply, G1.map_neg]; rfl
   · change -G0.map _ p.2 = G0.map _ p.2; rw [o φ n, Functor.map_neg]; rfl

private def qar {R S : Type u} [Ring R] [Ring S] (G : MCat S ⥤ MCat R) :
  Prop :=
 ∀ {M1 M2 M3 : MCat S} (f : M1 ⟶ M2) (g : M2 ⟶ M3), (∀ y : M2, g y = 0 → ∃ z : M1, f z = y) →
  ∀ x : G.obj M2, G.map g x = 0 → ∃ z : G.obj M1, G.map f z = x

private lemma qbz {R S : Type u} [Ring R] [Ring S] [HDC R] [HDC S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  (hG1 : qar G1) (hG0 : qar G0)
  {X Y : CCpx S} (φ : X ⟶ Y) [QuasiIso φ] :
  QuasiIso ((q5 δ).map φ) := by
 have v : ∀ {C : Type u} [Ring C] [HDC C]
   {K L : CCpx C} (ψ : K ⟶ L),
   QuasiIso ψ ↔ ∀ (n : ℤ) (x : (mCne ψ).X n), (mCne ψ).d n (n + 1) x = 0 → ∃ y : (mCne ψ).X
    (n - 1), (mCne ψ).d (n - 1) n y =
     x := fun {C} _ _ {K L} ψ ↦ by
  have hT := mTD ψ
  have b : ∀ (Z : CCpx C), IsZero (Q.obj Z) ↔ ∀ (n : ℤ) (x : Z.X n), Z.d n (n + 1) x = 0 →
     ∃ y : Z.X (n - 1), Z.d (n - 1) n y = x := fun Z ↦ by
   let Z0 : CCpx C := q7 (of C PUnit.{u + 1}) 0
   have l : ∀ m, IsZero (Z0.X m) := fun m ↦ if hm : m = 0 then by
     subst hm; rw [IsZero.iff_id_eq_zero]; refine mhx (lme fun _ ↦ ?_)
     exact ((cii (sObX 0 (of C PUnit.{u + 1})).hom).mp inferInstance).1 (elim _ _)
    else sZrX 0 _ m hm
   have t : IsZero (Q.obj Z0) := Q.map_isZero (by
    rw [IsZero.iff_id_eq_zero]; exact che _ _ fun m ↦ (l m).eq_of_src _ _)
   refine ⟨fun hz ↦ ?_, fun a ↦ ?_⟩
   · have hi : IsIso (Q.map (0 : Z ⟶ Z0)) := ⟨0, hz.eq_of_src _ _, t.eq_of_src _ _⟩
     have hq : QuasiIso (0 : Z ⟶ Z0) := (isIso_Q_map_iff_quasiIso (C := MCat C) _).mp hi
     exact fun n x hx ↦ ((qv (0 : Z ⟶ Z0)).mp hq).2 n x hx ⟨0, map_zero _⟩
   · have _ : QuasiIso (0 : Z ⟶ Z0) := (qv _).mpr ⟨fun m y _ ↦ ⟨0, 0, map_zero _, by
       simpa only [zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, add_zero,
         ModuleCat.hom_id, LinearMap.id_apply] using cga (fun g ↦ g y) ((l m).eq_of_src 0 (𝟙 _))⟩,
      fun n x hx _ ↦ a n x hx⟩
     exact IsZero.of_iso t (asIso (Q.map (0 : Z ⟶ Z0)))
  exact (isIso_Q_map_iff_quasiIso (C := MCat C) ψ).symm.trans
   ((Triangle.isZero₃_iff_isIso₁ _ hT).symm.trans (b (mCne ψ)))
 let Z := mCne φ; have hZ := (v φ).mp inferInstance
 have hFZ : ∀ (n : ℤ) (p : ((q5 δ).obj Z).X n), ((q5 δ).obj Z).d n (n + 1) p = 0 → ∃ q :
   ((q5 δ).obj Z).X (n - 1), ((q5 δ).obj Z).d (n - 1) n q = p := fun n p hp ↦ by
  rw [qD δ Z n (n + 1) rfl p, eqToHom_refl, G1.map_id, ModuleCat.id_apply] at hp
  have c : G1.map (Z.d (n + 1) (n + 1 + 1)) p.1 = 0 := neg_eq_zero.mp (cga Prod.fst hp)
  have i : δ.app (Z.X (n + 1)) p.1 + G0.map (Z.d n (n + 1)) p.2 = 0 := cga Prod.snd hp
  obtain ⟨z', o⟩ := hG1 (Z.d n (n + 1)) (Z.d (n + 1) (n + 1 + 1)) (fun y hy ↦ by
    obtain ⟨w, hw⟩ := hZ (n + 1) y hy
    exact (fun (q : ℤ) (hq : q = n) (w0 : Z.X q) (k : Z.d q (n + 1) w0 = y) ↦ by
     subst hq; exact ⟨w0, k⟩) (n + 1 - 1) (add_sub_cancel_right n 1) w hw) p.1 c
  have hδz : G0.map (Z.d n (n + 1)) (δ.app (Z.X n) z') = δ.app (Z.X (n + 1)) p.1 :=
   (cga (fun g ↦ g z') (δ.naturality (Z.d n (n + 1))).symm).trans (cga (δ.app (Z.X (n + 1))) o)
  have hu : G0.map (Z.d n (n + 1)) (p.2 + δ.app (Z.X n) z') = 0 :=
   ((G0.map (Z.d n (n + 1))).hom.map_add p.2 _).trans
    ((cga _ hδz).trans ((add_comm _ _).trans i))
  obtain ⟨u', j⟩ := hG0 (Z.d (n - 1) n) (Z.d n (n + 1)) (hZ n) _ hu
  have hm : n - 1 + 1 = n := sub_add_cancel n 1
  have s : ∀ (q : ℤ) (hq : q + 1 = n) (u0 : G0.obj (Z.X q)), G0.map (Z.d q n) u0 = p.2 + δ.app
    (Z.X n) z' →
    ∃ r : ((q5 δ).obj Z).X q, ((q5 δ).obj Z).d q n r = p := by
   intro q hq u0 hu0; subst hq
   refine ⟨(-z', u0), ?_⟩
   rw [qD δ Z q (q + 1) rfl ((-z', u0) : ((q5 δ).obj Z).X q)]
   exact pex (by dsimp; rw [map_neg, neg_neg, o])
    (by dsimp; rw [G1.map_id, ModuleCat.id_apply, map_neg, hu0]; abel)
  exact s (n - 1) (sub_add_cancel n 1) u' j
 obtain ⟨e, _, _⟩ := qaw δ φ
 refine (v _).mpr fun n x hx ↦ ?_
 obtain ⟨q, hq⟩ := hFZ n (e.inv.f n x) (by
  rw [← ModuleCat.comp_apply, e.inv.comm, ModuleCat.comp_apply, hx, map_zero])
 exact ⟨e.hom.f (n - 1) q, by
  rw [← ModuleCat.comp_apply, e.hom.comm, ModuleCat.comp_apply, hq, ← ModuleCat.comp_apply, ←
   HomologicalComplex.comp_f, e.inv_hom_id]; rfl⟩

private def qG {R S : Type u} [Ring R] [Ring S] (G : MCat S ⥤ MCat R) : Prop := ∀ {J : Type u}
 [DqE J] (N : J → MCat S), Bijective (DFinsupp.lsum ℕ fun j : J ↦
   (G.map (ofHom (DFinsupp.lsingle (R := S) (M := fun i ↦ ↥(N i)) j))).hom)

private lemma qbN {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  (hG1 : qG G1) (hG0 : qG G0)
  {J : Type u} [DqE J] (K : J → CCpx S) :
  IsIso (qo (fun j ↦ (q5 δ).map (q0 K j))) := by
 let F := q5 δ; let d := qo (fun j ↦ F.map (q0 K j))
 have y : ∀ (G : MCat S ⥤ MCat R), qG G → ∀ m : ℤ, Bijective
   (DFinsupp.lsum ℕ fun j : J ↦ (G.map ((q0 K j).f m)).hom) :=
  fun G hG m ↦ by
   let eX : (q9 K).X m ≅ of S (Π₀ j, ↥((K j).X m)) := Iso.refl _
   have hι : ∀ j, (q0 K j).f m = ofHom (DFinsupp.lsingle j) ≫ eX.inv := fun j ↦ by
    rw [← cMn eX.hom, assoc, eX.inv_hom_id, comp_id]; rfl
   let L1 := DFinsupp.lsum ℕ (R := R) fun j : J ↦ (G.map ((q0 K j).f m)).hom
   let L2 := DFinsupp.lsum ℕ (R := R) fun j : J ↦
    (G.map (ofHom (DFinsupp.lsingle (R := S) (M := fun i ↦ ↥((K i).X m)) j))).hom
   have heq : (L1 : _ → _) = (G.map eX.inv) ∘ L2 :=
    funext fun v ↦ @dId J _ _ _ (fun z ↦ L1 z = G.map eX.inv (L2 z)) v
     (by simp) fun j x w _ _ ih ↦ by
      simp only [map_add, ih, L1, L2, DFinsupp.lsum_single, hι j, G.map_comp]; rfl
   rw [heq]; exact ((cii (G.map eX.inv)).mp inferInstance).comp (hG fun j ↦ (K j).X m)
 have _ : ∀ n : ℤ, IsIso (d.f n) := fun n ↦ by
  rw [cii]
  let eF : (q9 (fun j ↦ F.obj (K j))).X n ≅ of R
    (Π₀ j : J, ↥(G1.obj ((K j).X (n + 1))) × ↥(G0.obj ((K j).X n))) :=
   Iso.refl _
  suffices hb : Bijective (eF.inv ≫ d.f n) by
   have he : Bijective eF.hom := (cii eF.hom).mp inferInstance
   have : (d.f n : _ → _) = (eF.inv ≫ d.f n) ∘ eF.hom :=
    funext fun x ↦ by simp
   rw [this]; exact hb.comp he
  have h1 := y G1 hG1 (n + 1); have h0 := y G0 hG0 n
  let r1 : (Π₀ i, ↥(G1.obj ((K i).X (n + 1))) × ↥(G0.obj ((K i).X n))) →+
    (Π₀ i, ↥(G1.obj ((K i).X (n + 1)))) :=
   DFinsupp.mapRange.addMonoidHom fun _ ↦ AddMonoidHom.fst _ _
  let r0 : (Π₀ i, ↥(G1.obj ((K i).X (n + 1))) × ↥(G0.obj ((K i).X n))) →+
    (Π₀ i, ↥(G0.obj ((K i).X n))) :=
   DFinsupp.mapRange.addMonoidHom fun _ ↦ AddMonoidHom.snd _ _
  let s : (Π₀ i, ↥(G1.obj ((K i).X (n + 1))) × ↥(G0.obj ((K i).X n))) → ↥((F.obj (q9 K)).X n) :=
    fun u ↦
   ((DFinsupp.lsum ℕ fun j ↦ (G1.map ((q0 K j).f (n + 1))).hom) (r1 u),
    (DFinsupp.lsum ℕ fun j ↦ (G0.map ((q0 K j).f n)).hom) (r0 u))
  have t : ∀ v, (eF.inv ≫ d.f n) v = s v := fun v ↦ by
   refine @dId J (fun j ↦ ↥(G1.obj ((K j).X (n + 1))) × ↥(G0.obj ((K j).X n))) _ _
    (fun u ↦ (eF.inv ≫ d.f n) u = s u) v
    (by rw [map_zero]; exact pex (map_zero _).symm (map_zero _).symm)
    fun j p w _ _ ih ↦ ?_
   let pF : (F.obj (K j)).X n := p
   have hι : eF.inv (DFinsupp.single j p) = (q0 (fun i ↦ F.obj (K i)) j).f n pF :=
    ((cii eF.hom).mp inferInstance).1
     ((Iso.inv_hom_id_apply eF _).trans ((rfl : (q0 (fun i ↦
       F.obj (K i)) j).f n pF = DFinsupp.single j pF)).symm)
   have hs : (eF.inv ≫ d.f n) (DFinsupp.single j p) = (F.map (q0 K j)).f n pF := by
    have h1 : (eF.inv ≫ d.f n) (DFinsupp.single j p) = d.f n (eF.inv (DFinsupp.single j p)) := rfl
    rw [h1, hι]; exact cga (fun g ↦ g pF) (cgh (qb (fun i ↦ F.map (q0 K i)) j) n)
   rw [map_add, hs, ih]
   refine pex ?_ ?_
   · change G1.map _ p.1 + _ = (DFinsupp.lsum ℕ _) (r1 (DFinsupp.single j p + w))
     rw [map_add r1, map_add]
     refine ca2 (· + ·) ?_ rfl
     rw [DFinsupp.mapRange.addMonoidHom_apply, DFinsupp.mapRange_single, DFinsupp.lsum_single]
     rfl
   · change G0.map _ p.2 + _ = (DFinsupp.lsum ℕ _) (r0 (DFinsupp.single j p + w))
     rw [map_add r0, map_add]; refine ca2 (· + ·) ?_ rfl
     rw [DFinsupp.mapRange.addMonoidHom_apply, DFinsupp.mapRange_single, DFinsupp.lsum_single]
     rfl
  refine ⟨fun u v h ↦ ?_, fun q ↦ ?_⟩
  · rw [t u, t v] at h
    have e := h1.1 (cga Prod.fst h); have c := h0.1 (cga Prod.snd h)
    exact dfe fun j ↦ pex (DFinsupp.ext_iff.mp e j) (DFinsupp.ext_iff.mp c j)
  · obtain ⟨v1, l⟩ := h1.2 q.1; obtain ⟨v0, k⟩ := h0.2 q.2
    refine ⟨DFinsupp.zipWith (fun _ a b ↦ (a, b)) (fun _ ↦ rfl) v1 v0, ?_⟩
    rw [t]
    have r : r1 (DFinsupp.zipWith (fun _ a b ↦ (a, b)) (fun _ ↦ rfl) v1 v0) = v1 := dfe
     fun _ ↦ rfl
    have o : r0 (DFinsupp.zipWith (fun _ a b ↦ (a, b)) (fun _ ↦ rfl) v1 v0) = v0 := dfe
     fun _ ↦ rfl
    dsimp only [s]; rw [r, o, l, k]; exact Prod.mk.eta
 exact hIC d

private lemma qaX {k R S : Type u} [CRg k] [Ring R] [Ring S] [Algebra k R] [Algebra k S] [HDC R]
  [HDC S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive]
  [G1.Linear k] [G0.Linear k] (δ : G1 ⟶ G0)
  (h : qar G1) (e : qar G0) :
  ∃ (FD : DCat S ⥤ DCat R) (_ : FD.CommShift ℤ) (_ : Q ⋙ FD ≅ q5 δ ⋙ Q), FD.IsTriangulated ∧
   FD.Linear k := by
 let F := q5 δ
 have _ : F.Additive := ⟨fun {X Y f g} ↦ che _ _ fun n ↦ mhx (lme fun p ↦ pex
   (by change G1.map (f.f (n + 1) + g.f (n + 1)) p.1 = _; rw [G1.map_add]; rfl)
   (by change G0.map (f.f n + g.f n) p.2 = _; rw [G0.map_add]; rfl))⟩
 have _ : F.Linear k := ⟨fun f r ↦ che _ _ fun n ↦ mhx (lme fun p ↦ pex
   (cga (fun g ↦ g p.1) (Functor.Linear.map_smul (F := G1) (f.f (n + 1)) r))
   (cga (fun g ↦ g p.2) (Functor.Linear.map_smul (F := G0) (f.f n) r)))⟩
 let _ : F.CommShift ℤ := qa5 δ; let qS := HomotopyCategory.quotient (MCat S) (.up ℤ)
 let qR := HomotopyCategory.quotient (MCat R) (.up ℤ)
 let FH : HomotopyCategory (MCat S) (.up ℤ) ⥤ HomotopyCategory (MCat R) (.up ℤ) :=
  CategoryTheory.Quotient.lift (_root_.homotopic (MCat S) (.up ℤ)) (F ⋙ qR)
  fun _ _ _ _ ⟨H⟩ ↦ HomotopyCategory.eq_of_homotopy _ _ (qbC δ H)
 let eH : qS ⋙ FH ≅ F ⋙ qR := CategoryTheory.Quotient.lift.isLift _ _ _
 have _ : FH.Additive := ⟨fun {X Y f g} ↦ by
  obtain ⟨_⟩ := X; obtain ⟨_⟩ := Y
  obtain ⟨f0, rfl⟩ := qS.map_surjective f; obtain ⟨g0, rfl⟩ := qS.map_surjective g
  change FH.map (qS.map f0 + qS.map g0) = _; rw [← qS.map_add]; exact (F ⋙ qR).map_add⟩
 have _ : FH.Linear k := ⟨fun {X Y} f r ↦ by
  obtain ⟨_⟩ := X; obtain ⟨_⟩ := Y; obtain ⟨f0, rfl⟩ := qS.map_surjective f
  change FH.map (r • qS.map f0) = _; rw [← Functor.Linear.map_smul f0 r]
  exact Functor.Linear.map_smul (F := F ⋙ qR) f0 r⟩
 let _ : FH.CommShift ℤ := CategoryTheory.Quotient.liftCommShift _ _ _ _
 have _ : NatTrans.CommShift eH.hom ℤ := CategoryTheory.Quotient.liftCommShift_compatibility _ _ _
  _
 have _ : FH.IsTriangulated := ⟨by
  rintro _ ⟨X, Y, φ, ⟨eT⟩⟩; obtain ⟨eC, m, w⟩ := qaw δ φ
  exact ⟨F.obj X, F.obj Y, F.map φ, ⟨FH.mapTriangle.mapIso eT ≪≫ Triangle.isoMk _ _ (Iso.refl _)
   (Iso.refl _) (qR.mapIso eC) ((comp_id _).trans (id_comp _).symm)
    (by change qR.map (F.map (mappingCone.inr φ)) ≫ qR.map eC.hom = 𝟙 _ ≫ qR.map
         (mappingCone.inr (F.map φ))
        rw [id_comp, ← qR.map_comp, m])
    (by
     let z : mCne φ ⟶ X⟦(1 : ℤ)⟧ := (mappingCone.triangle φ).mor₃
     have hq : FH.map (qS.map z ≫ (qS.commShiftIso (1 : ℤ)).hom.app X) ≫
       (FH.commShiftIso (1 : ℤ)).hom.app (qS.obj X) =
       qR.map (F.map z) ≫ qR.map ((F.commShiftIso (1 : ℤ)).hom.app X) ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X) := by
      rw [FH.map_comp, assoc]; have hc := NatTrans.congr_app (eH.hom.shift_comm (1 : ℤ)) X
      have hl : ((qS ⋙ FH).commShiftIso (1 : ℤ)).hom.app X = FH.map
        ((qS.commShiftIso (1 : ℤ)).hom.app X) ≫ (FH.commShiftIso (1 : ℤ)).hom.app
         (qS.obj X) :=
       Functor.commShiftIso_comp_hom_app qS FH (1 : ℤ) X
      have hr : ((F ⋙ qR).commShiftIso (1 : ℤ)).hom.app X = qR.map
        ((F.commShiftIso (1 : ℤ)).hom.app X) ≫ (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X)
         :=
       Functor.commShiftIso_comp_hom_app F qR (1 : ℤ) X
      have i : eH.hom.app (X⟦(1 : ℤ)⟧) = 𝟙 _ := rfl
      have j : (shiftFunctor _ (1 : ℤ)).map (eH.hom.app X) = 𝟙 _ :=
       CategoryTheory.Functor.map_id _ _
      dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hc
      rw [hl, hr, i, j] at hc; have h2 := ((id_comp _).symm.trans hc.symm).trans (comp_id _)
      rw [h2]; rfl
     have s : (shiftFunctor _ (1 : ℤ)).map
       (Iso.refl (FH.mapTriangle.obj (mappingCone.triangleh φ)).obj₁).hom = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
     refine ((cga (_ ≫ ·) s).trans (comp_id _)).trans (hq.trans ?_)
     change qR.map (F.map z) ≫ qR.map ((F.commShiftIso (1 : ℤ)).hom.app X) ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X) =
      qR.map eC.hom ≫ qR.map (mappingCone.triangle (F.map φ)).mor₃ ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X)
     have hl : (qR.map (F.map z) ≫ qR.map ((F.commShiftIso (1 : ℤ)).hom.app X)) ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X) =
       qR.map (F.map z ≫ (F.commShiftIso (1 : ℤ)).hom.app X) ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X) := by rw [qR.map_comp]
     have hr : qR.map eC.hom ≫ (qR.map (mappingCone.triangle (F.map φ)).mor₃ ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X)) =
       qR.map (eC.hom ≫ (mappingCone.triangle (F.map φ)).mor₃) ≫
       (qR.commShiftIso (1 : ℤ)).hom.app (F.obj X) :=
      (assoc _ _ _).symm.trans (cga (· ≫ _) (qR.map_comp _ _).symm)
     exact (assoc _ _ _).symm.trans
      (hl.trans ((cga (· ≫ _) (cga qR.map w.symm)).trans hr.symm)))⟩⟩⟩
 let W := HomotopyCategory.quasiIso (MCat S) (.up ℤ)
 have o : W.IsInvertedBy (FH ⋙ Qh) := by
  intro X Y f hf; obtain ⟨X0⟩ := X; obtain ⟨Y0⟩ := Y; obtain ⟨f0, rfl⟩ := qS.map_surjective f
  have _ : IsIso (Qh.map (qS.map f0)) := Localization.inverts Qh W _ hf
  have y : IsIso (Q.map f0) := by
   let v := quotientCompQhIso (MCat S); have hn := v.hom.naturality f0
   have hQ : Q.map f0 = v.inv.app X0 ≫ Qh.map (qS.map f0) ≫ v.hom.app Y0 := by
    rw [← cEp (v.hom.app X0), Iso.hom_inv_id_app_assoc]; exact hn.symm
   rw [hQ]; infer_instance
  have _ : QuasiIso f0 := (isIso_Q_map_iff_quasiIso (C := MCat S) f0).mp y
  have _ := qbz δ h e f0; let t := quotientCompQhIso (MCat R)
  change IsIso (Qh.map (qR.map (F.map f0)))
  have hn : Qh.map (qR.map (F.map f0)) = t.hom.app _ ≫ Q.map (F.map f0) ≫ t.inv.app _ := by
   rw [← assoc, ← quotientCompQhIso_hom_naturality, assoc, t.hom_inv_id_app]; exact (comp_id _).symm
  rw [hn]; infer_instance
 let FD := Localization.lift (FH ⋙ Qh) o Qh
 let eD : Qh ⋙ FD ≅ FH ⋙ Qh := Localization.Lifting.iso Qh W (FH ⋙ Qh) FD
 let l : FD.CommShift ℤ := Functor.commShiftOfLocalization Qh W ℤ (FH ⋙ Qh) FD; let _ := l
 exact ⟨FD, l, Functor.isoWhiskerRight (quotientCompQhIso _).symm FD ≪≫ Functor.associator _ _ _
  ≪≫ Functor.isoWhiskerLeft qS eD ≪≫ (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight eH Qh ≪≫ Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft F (quotientCompQhIso _),
  Functor.isTriangulated_of_precomp_iso eD,
  (Localization.functor_linear_iff (Qh (C := MCat S)) W k (FH ⋙ Qh) FD).mp inferInstance⟩

private lemma qaR {R S : Type u} [Ring R] [Ring S]
  {G1 G0 : MCat S ⥤ MCat R} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  (M : MCat S) (T : MCat R) (πT : G0.obj M ⟶ T)
  (l : Injective (δ.app M)) (t : Surjective πT)
  (h : ∀ u : G0.obj M, πT u = 0 ↔ ∃ z : G1.obj M, δ.app M z = u) :
  ∃ q : (q5 δ).obj (q7 M 0) ⟶ q7 T 0, QuasiIso q ∧ ∀ (fM : M ⟶ M) (fT : T ⟶ T), G0.map fM ≫ πT =
   πT ≫ fT → (q5 δ).map ((single _ (.up ℤ) 0).map fM) ≫ q = q ≫ (single _ (.up ℤ) 0).map
    fT := by
 let SM := q7 M 0; let eM := sObX 0 M; let eT := sObX 0 T
 let pr : ((q5 δ).obj SM).X 0 ⟶ T := ofHom
  { toFun := fun p ↦ πT (G0.map eM.hom p.2)
    map_add' := fun a b ↦ (πT.hom.comp (G0.map eM.hom).hom).map_add a.2 b.2
    map_smul' := fun r a ↦ by
     change πT (G0.map eM.hom (r • a.2)) = r • πT (G0.map eM.hom a.2)
     rw [map_smul, map_smul] }
 have w : ∀ m : ℤ, m ≠ 0 → ∀ (G : MCat S ⥤ MCat R) [G.Additive] (x : G.obj (SM.X m)), x = 0 :=
   fun m hm G _ x ↦
  cga (fun g ↦ g x) ((G.map_isZero (sZrX 0 M m hm)).eq_of_src (𝟙 _) 0)
 have j : ((q5 δ).obj SM).d (-1) 0 ≫ pr = 0 := mhx (lme fun q ↦ by
   have h1 : ∀ z, πT (G0.map eM.hom (δ.app (SM.X 0) z)) = 0 := fun z ↦ by
    rw [← ModuleCat.comp_apply (δ.app _), ← δ.naturality]; exact (h _).mpr ⟨_, rfl⟩
   change πT (G0.map eM.hom (((q5 δ).obj SM).d (-1) 0 q).2) = 0
   rw [qD δ SM (-1) 0 (neg_add_cancel 1) q]; dsimp only
   rw [map_add, map_add, h1, w (-1) (by omega) G0 q.2, map_zero, map_zero, map_zero, add_zero])
 let q := qak pr j
 have hq : QuasiIso q := (qv q).mpr ⟨fun n y _ ↦ by
   rcases eq_or_ne n 0 with rfl | hn
   · obtain ⟨u, hu⟩ := t (eT.hom y)
     refine ⟨(0, G0.map eM.inv u), 0, pex (w 2 (by omega) G1 _) (w 1 (by omega) G0 _), ?_⟩
     rw [map_zero, add_zero, qQ]; change eT.inv (πT ((G0.map eM.inv ≫ G0.map eM.hom) u)) = y
     rw [← G0.map_comp, eM.inv_hom_id, G0.map_id, ModuleCat.id_apply, hu, Iso.hom_inv_id_apply]
   · exact ⟨0, 0, map_zero _, by
      rw [map_zero, map_zero, add_zero]
      exact cga (fun g ↦ g y) ((sZrX 0 T n hn).eq_of_src 0 (𝟙 _))⟩,
  fun n x hx ⟨b, hb⟩ ↦ by
   by_cases i : n = 0
   · subst i
     have hb0 : (q7 T 0).d (0 - 1) 0 b = 0 := cga (fun g ↦ g b)
      ((sZrX 0 T (0 - 1) (by omega)).eq_of_src ((q7 T 0).d (0 - 1) 0) 0)
     have hpx : πT (G0.map eM.hom x.2) = 0 := by
      have := cga eT.hom (hb.symm.trans hb0); rw [map_zero, qQ] at this
      exact (Iso.inv_hom_id_apply eT _).symm.trans this
     obtain ⟨z, hz⟩ := (h _).mp hpx
     let q0 : ((q5 δ).obj SM).X (0 - 1) :=
      (G1.map (eM.inv ≫ eqToHom (cga SM.X (by omega))) z, 0)
     refine ⟨q0, pex ((w 1 (by omega) G1 _).trans (w 1 (by omega) G1 x.1).symm) ?_⟩
     rw [qD δ SM (0 - 1) 0 (sub_add_cancel 0 1) q0]; dsimp only [q0]
     have k : G1.map (eqToHom (cga SM.X (sub_add_cancel 0 1))) q0.1 = G1.map eM.inv z := by
      dsimp only [q0]; rw [← ModuleCat.comp_apply, ← G1.map_comp, assoc, eqToHom_trans,
       eqToHom_refl, comp_id]
     rw [map_zero, add_zero, k]; apply ((cii (G0.map eM.hom)).mp inferInstance).1
     change (G1.map eM.inv ≫ δ.app (SM.X 0) ≫ G0.map eM.hom) z = G0.map eM.hom x.2
     rw [← δ.naturality, ← assoc, ← G1.map_comp, eM.inv_hom_id, G1.map_id, id_comp, hz]
   · by_cases hn1 : n = -1
     · subst hn1
       let s : (-1 : ℤ) + 1 = 0 := neg_add_cancel 1
       let v := G1.map (eqToHom (cga SM.X s) ≫ eM.hom)
       have hx0 : ((q5 δ).obj SM).d (-1) 0 x = 0 :=
        (fun q (hq : q = -1 + 1) ↦ by subst hq; exact hx) 0 s.symm
       have c : δ.app M (v x.1) = 0 := by
        have h0 := cga (fun p ↦ G0.map eM.hom p.2) hx0
        rw [qD δ SM (-1) 0 s x] at h0; dsimp only at h0
        have e : G0.map (SM.d (-1) 0) x.2 = 0 := by
         rw [w (-1) (by omega) G0 x.2]; exact map_zero _
        have hr0 : G0.map eM.hom (0 : ((q5 δ).obj SM).X 0).2 = 0 := map_zero _
        rw [hr0, e, add_zero] at h0
        have o : G0.map eM.hom (δ.app (SM.X 0)
          (G1.map (eqToHom (cga SM.X s)) x.1)) = δ.app M (v x.1) := by
         change (G1.map (eqToHom _) ≫ δ.app (SM.X 0) ≫ G0.map eM.hom) x.1 = _
         rw [← δ.naturality, ← assoc, ← G1.map_comp]; rfl
        exact o.symm.trans h0
       have hx1 : x.1 = 0 := ((cii v).mp inferInstance).1
        ((l (c.trans (map_zero _).symm)).trans (map_zero v.hom).symm)
       exact ⟨0, by rw [map_zero]; exact pex hx1.symm (w (-1) (by omega) G0 x.2).symm⟩
     · exact ⟨0, (map_zero _).trans (pex (w (n + 1) (by omega) G1 x.1).symm
        (w n i G0 x.2).symm)⟩⟩
 refine ⟨q, hq, fun fM fT hcomm ↦ che _ _ fun m ↦ ?_⟩
 rcases eq_or_ne m 0 with rfl | hm
 · refine mhx (lme fun p ↦ ?_)
   have hfM : ((single _ (.up ℤ) 0).map fM).f 0 ≫ eM.hom = eM.hom ≫ fM :=
    by rw [single_map_f_self, assoc, assoc, eM.inv_hom_id, comp_id]
   have hfT : eT.inv ≫ ((single _ (.up ℤ) 0).map fT).f 0 = fT ≫ eT.inv := by
    rw [single_map_f_self, ← assoc, eT.inv_hom_id, id_comp]
   change q.f 0 (((q5 δ).map ((single _ (.up ℤ) 0).map fM)).f 0 p) =
    ((single _ (.up ℤ) 0).map fT).f 0 (q.f 0 p)
   dsimp only [q]; rw [qQ]; let p2 : G0.obj (SM.X 0) := p.2
   change eT.inv (πT (G0.map eM.hom (G0.map (((single _ (.up ℤ) 0).map fM).f 0) p2))) =
    ((single _ (.up ℤ) 0).map fT).f 0 (eT.inv (πT (G0.map eM.hom p2)))
   change (G0.map _ ≫ G0.map eM.hom ≫ πT ≫ eT.inv) p2 =
    ((G0.map eM.hom ≫ πT) ≫ eT.inv ≫ ((single _ (.up ℤ) 0).map fT).f 0) p2
   rw [← assoc (G0.map _), ← G0.map_comp, hfM, G0.map_comp, assoc (G0.map eM.hom) (G0.map fM),
    ← assoc (G0.map fM), hcomm, hfT]; simp only [assoc]
 · exact (sZrX 0 T m hm).eq_of_tgt _ _

private structure q1 (k U V : Type u) : Type u where
 (f1 f2 f3 : k) (f4 : U) (f5 : V) (f6 : k)

private lemma qc {k U V : Type u} {x y : q1 k U V} (h1 : x.f1 = y.f1) (h2 : x.f2 = y.f2)
  (h3 : x.f3 = y.f3)
  (h4 : x.f4 = y.f4) (h5 : x.f5 = y.f5) (h6 : x.f6 = y.f6) : x = y := by
 cases x; cases y; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; rfl

private abbrev qbm (k U V : Type u) : q1 k U V ≃ k × k × k × U × V × k where
 toFun x := (x.f1, x.f2, x.f3, x.f4, x.f5, x.f6)
 invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
 left_inv x := by cases x; rfl
 right_inv _ := rfl

private abbrev q3 (k : Type u) [CRg k] (U : Type u) [ACG U] [Module k U] (V : Type u) [ACG V]
  [Module k V] (φ : U →ₗ[k] V) : Ring (q1 k U V) :=
 let ag : ACG (q1 k U V) := (qbm k U V).addCommGroup
 { ag with
   zero := ⟨0, 0, 0, 0, 0, 0⟩
   add := fun x y ↦ ⟨x.f1 + y.f1, x.f2 + y.f2, x.f3 + y.f3, x.f4 + y.f4, x.f5 + y.f5, x.f6 + y.f6⟩
   neg := fun x ↦ ⟨-x.f1, -x.f2, -x.f3, -x.f4, -x.f5, -x.f6⟩
   sub := fun x y ↦ ⟨x.f1 - y.f1, x.f2 - y.f2, x.f3 - y.f3, x.f4 - y.f4, x.f5 - y.f5, x.f6 - y.f6⟩
   one := ⟨1, 1, 1, 0, 0, 0⟩
   mul := fun x y ↦ ⟨x.f1 * y.f1, x.f2 * y.f2, x.f3 * y.f3, x.f1 • y.f4 + y.f2 • x.f4, x.f1 • y.f5
    + y.f6 • φ x.f4 + y.f3 • x.f5,
    x.f2 * y.f6 + x.f6 * y.f3⟩
   mul_assoc := fun x y z ↦ qc (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
    (by change (_ * _) • _ + _ • (_ + _) = _ • (_ + _) + (_ * _) • _
        simp only [smul_add, smul_smul, mul_comm z.f2, add_assoc])
    (by change (_ * _) • _ + _ • φ (_ + _) + _ • (_ + _ + _) = _ • (_ + _ + _) + (_ + _) • _ +
         (_ * _) • _
        simp only [map_add, map_smul, smul_add, add_smul, smul_smul, mul_comm z.f6, mul_comm
         z.f3]; abel)
    (by change (_ * _) * _ + (_ + _) * _ = _ * (_ + _) + _ * (_ * _); ring)
   one_mul := fun x ↦ qc (one_mul _) (one_mul _) (one_mul _)
    (show (1 : k) • x.f4 + x.f2 • 0 = x.f4 by simp)
    (show (1 : k) • x.f5 + x.f6 • φ 0 + x.f3 • 0 = x.f5 by simp)
    (show 1 * x.f6 + 0 * x.f3 = x.f6 by ring)
   mul_one := fun x ↦ qc (mul_one _) (mul_one _) (mul_one _)
    (show x.f1 • 0 + (1 : k) • x.f4 = x.f4 by simp)
    (show x.f1 • 0 + (0 : k) • φ x.f4 + (1 : k) • x.f5 = x.f5 by simp)
    (show x.f2 * 0 + x.f6 * 1 = x.f6 by ring)
   left_distrib := fun x y z ↦ qc (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
    (show x.f1 • (y.f4 + z.f4) + (y.f2 + z.f2) • x.f4 = (x.f1 • y.f4 + y.f2 • x.f4) +
     (x.f1 • z.f4 + z.f2 • x.f4) by
     simp only [smul_add, add_smul]; abel)
    (show x.f1 • (y.f5 + z.f5) + (y.f6 + z.f6) • φ x.f4 + (y.f3 + z.f3) • x.f5 =
     (x.f1 • y.f5 + y.f6 • φ x.f4 + y.f3 • x.f5) +
     (x.f1 • z.f5 + z.f6 • φ x.f4 + z.f3 • x.f5) by
     simp only [smul_add, add_smul]; abel)
    (show x.f2 * (y.f6 + z.f6) + x.f6 * (y.f3 + z.f3) = (x.f2 * y.f6 + x.f6 * y.f3) +
     (x.f2 * z.f6 + x.f6 * z.f3) by ring)
   right_distrib := fun x y z ↦ qc (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
    (show (x.f1 + y.f1) • z.f4 + z.f2 • (x.f4 + y.f4) = (x.f1 • z.f4 + z.f2 • x.f4) +
     (y.f1 • z.f4 + z.f2 • y.f4) by
     simp only [smul_add, add_smul]; abel)
    (show (x.f1 + y.f1) • z.f5 + z.f6 • φ (x.f4 + y.f4) + z.f3 • (x.f5 + y.f5) =
     (x.f1 • z.f5 + z.f6 • φ x.f4 + z.f3 • x.f5) +
     (y.f1 • z.f5 + z.f6 • φ y.f4 + z.f3 • y.f5) by
     simp only [map_add, smul_add, add_smul]; abel)
    (show (x.f2 + y.f2) * z.f6 + (x.f6 + y.f6) * z.f3 = (x.f2 * z.f6 + x.f6 * z.f3) +
     (y.f2 * z.f6 + y.f6 * z.f3) by ring)
   zero_mul := fun x ↦ qc (zero_mul _) (zero_mul _) (zero_mul _)
    (show (0 : k) • x.f4 + x.f2 • 0 = 0 by simp)
    (show (0 : k) • x.f5 + x.f6 • φ 0 + x.f3 • 0 = 0 by simp)
    (show 0 * x.f6 + 0 * x.f3 = 0 by ring)
   mul_zero := fun x ↦ qc (mul_zero _) (mul_zero _) (mul_zero _)
    (show x.f1 • 0 + (0 : k) • x.f4 = 0 by simp)
    (show x.f1 • 0 + (0 : k) • φ x.f4 + (0 : k) • x.f5 = 0 by simp)
    (show x.f2 * 0 + x.f6 * 0 = 0 by ring) }

private abbrev qH (k : Type u) [CRg k] (U : Type u) [ACG U] [Module k U] (V : Type u) [ACG V]
  [Module k V] (φ : U →ₗ[k] V) :
  @Algebra k (q1 k U V) _ (q3 k U V φ).toSemiring :=
 let _ : Ring (q1 k U V) := q3 k U V φ
 { smul := fun c x ↦ ⟨c * x.f1, c * x.f2, c * x.f3, c • x.f4, c • x.f5, c * x.f6⟩
   algebraMap :=
    { toFun := fun c ↦ ⟨c, c, c, 0, 0, 0⟩
      map_one' := rfl, map_zero' := rfl
      map_mul' := fun _ _ ↦ qc rfl rfl rfl (by change 0 = _ + _; simp)
       (by change 0 = _ + _ + _; simp) (by change (0 : k) = _ + _; ring)
      map_add' := fun _ _ ↦ qc rfl rfl rfl (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
       }
   commutes' := fun c x ↦ qc (mul_comm c _) (mul_comm c _) (mul_comm c _)
    (by change c • x.f4 + x.f2 • 0 = x.f1 • 0 + c • x.f4; simp)
    (by change c • x.f5 + x.f6 • φ 0 + x.f3 • 0 = x.f1 • 0 + (0 : k) • _ + c • x.f5; simp)
    (by change c * x.f6 + 0 * x.f3 = x.f2 * 0 + x.f6 * c; ring)
   smul_def' := fun c x ↦ qc rfl rfl rfl (by change c • _ = c • _ + _ • 0; rw [smul_zero, add_zero])
    (by change c • _ = c • _ + _ • φ 0 + _ • 0; simp)
    (by change c * _ = c * _ + 0 * _; ring) }

private lemma qR {k : Type u} [CRg k]
  {U : Type u} [ACG U] [Module k U]
  {V : Type u} [ACG V] [Module k V] (φ : U →ₗ[k] V) :
  let _ := q3 k U V φ; let _ := qH k U V φ
  (Flat k U → Flat k V → Flat k (q1 k U V)) ∧
  (Flat k (q1 k U V) → Flat k V) ∧
  (MFn k U → MFn k V → MFn k (q1 k U V)) := by
 let _ := q3 k U V φ; let _ := qH k U V φ
 let e : q1 k U V ≃ₗ[k] k × k × k × U × V × k :=
  { qbm k U V with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
 refine ⟨fun hU hV ↦ ?_, fun hT ↦ ?_, fun h1 h2 ↦ by
   have _ := h1; have _ := h2; exact Module.Finite.equiv e.symm⟩
 · have hk : Flat k k := inferInstance
   have _ : Flat k (k × k × k × U × V × k) := qah hk (qah hk (qah hk (qah hU (qah hV hk))))
   exact Flat.of_linearEquiv e
 · have _ := hT
   exact Flat.of_retract
    { toFun := fun v ↦ e.symm (0, 0, 0, 0, v, 0)
      map_add' := fun u v ↦ by rw [← map_add]; congr 1; simp
      map_smul' := fun c v ↦ by rw [← map_smul]; congr 1; simp }
    { toFun := fun x ↦ x.f5, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (lme fun _ ↦ rfl)

private noncomputable def qB {k B : Type u} [CRg k] [Ring B] [Algebra k B] (e : B) (N : MCat B) :
  Sbm k N :=
 { carrier := { x : N | e • x = x }
   zero_mem' := smul_zero e
   add_mem' := fun hx hy ↦ (smul_add e _ _).trans (ca2 (· + ·) hx hy)
   smul_mem' := fun c x hx ↦ by
    change e • (algebraMap k B c • x) = algebraMap k B c • x
    rw [← mul_smul, ← Algebra.commutes, mul_smul, hx] }

private lemma qac {k B : Type u} [CRg k] [Ring B] [Algebra k B] (e : B) (he : e * e = e)
  {M1 M2 M3 : MCat B} (f : M1 ⟶ M2) (g : M2 ⟶ M3)
  (w : ∀ y : M2, g y = 0 → ∃ z : M1, f z = y)
  (x : qB (k := k) e M2) (hx : g x.1 = 0) :
  ∃ z : qB (k := k) e M1, f z.1 = x.1 := by
 obtain ⟨z, hz⟩ := w x.1 hx
 exact ⟨⟨e • z, by change e • (e • z) = e • z; rw [← mul_smul, he]⟩, by rw [map_smul, hz, x.2]⟩

private abbrev qbL {k : Type u} [CRg k] {F1 F0 W : Type u} [ACG F1] [Module k F1] [ACG F0]
  [Module k F0]
  [ACG W] [Module k W] (ι : F1 →ₗ[k] F0)
  (y : q1 k F1 F0 → k)
  (r : let _ := q3 k F1 F0 ι; ∀ a b : q1 k F1 F0, y (a * b) = y a * y b)
  (v : let _ := q3 k F1 F0 ι; y (1 : q1 k F1 F0) = 1)
  (o : let _ := q3 k F1 F0 ι; ∀ a b : q1 k F1 F0, y (a + b) = y a + y b)
  (t : let _ := q3 k F1 F0 ι; y (0 : q1 k F1 F0) = 0)
  (z : q1 k F1 F0 → W)
  (s : let _ := q3 k F1 F0 ι; ∀ a b : q1 k F1 F0, z (a + b) = z a + z b)
  (m : let _ := q3 k F1 F0 ι; z (0 : q1 k F1 F0) = 0)
  (w : let _ := q3 k F1 F0 ι; ∀ a b : q1 k F1 F0, z (a * b) = a.f1 • z b + y b • z
   a) :
  @Module (q1 k F1 F0) (W × k) (q3 k F1 F0 ι).toSemiring _ :=
 let _ := q3 k F1 F0 ι
 { smul := fun a p ↦ (a.f1 • p.1 + p.2 • z a, y a * p.2)
   one_smul := fun p ↦ pex (by
     have n : z 1 = 0 := by
      have h0 := w 1 1; rw [mul_one, v] at h0; change z 1 = (1 : k) • z 1 + (1 : k) • z 1 at h0
      rw [one_smul] at h0; exact add_eq_left.mp h0.symm
     change (1 : k) • p.1 + p.2 • z 1 = p.1; rw [n, smul_zero, one_smul, add_zero])
    (show y 1 * p.2 = p.2 by rw [v, one_mul])
   mul_smul := fun a b p ↦ pex (show (a.f1 * b.f1) • p.1 + p.2 • z (a * b) = a.f1 •
      (b.f1 • p.1 + p.2 • z b) + (y b * p.2) • z a by
     rw [w]; simp only [smul_add, smul_smul, mul_comm p.2]; abel)
    (show y (a * b) * p.2 = y a * (y b * p.2) by rw [r, mul_assoc])
   smul_zero := fun a ↦ pex (show a.f1 • (0 : W) + (0 : k) • _ = 0 by simp) (mul_zero _)
   smul_add := fun a p q ↦ pex (show a.f1 • (p.1 + q.1) + (p.2 + q.2) • _ = (_ + _) + (_ + _)
     by simp only [smul_add, add_smul]; abel) (mul_add _ _ _)
   add_smul := fun a b p ↦ pex (show (a.f1 + b.f1) • p.1 + p.2 • z (a + b) = (_ + _) + (_ + _)
      by rw [s]; simp only [smul_add, add_smul]; abel)
    (show y (a + b) * p.2 = y a * p.2 + y b * p.2 by rw [o, add_mul])
   zero_smul := fun p ↦ pex (show (0 : k) • p.1 + p.2 • z 0 = 0 by simp [m])
    ((cga (· * p.2) t).trans (zero_mul p.2)) }

private lemma qaS {k A B : Type u} [CRg k] [Ring A] [Ring B] [Algebra k A] [Algebra k B] [HDC A]
  [HDC B]
  {G1 G0 : MCat B ⥤ MCat A} [G1.Additive] [G0.Additive]
  (δ : G1 ⟶ G0) (p : qG G1) (o : qG G0)
  (ΨD : DCat B ⥤ DCat A)
  [ΨD.CommShift ℤ] [ΨD.IsTriangulated] [ΨD.Linear k] (j : q5 δ ⋙ Q ≅ Q ⋙ ΨD)
  (T : Type u) [ACG T] [Module A T] [Module k T] [IST k A T]
  (hpd : qay A T)
  (t : ∀ (n : ℤ), n ≠ 0 → ∀ f : (sFun A 0).obj (of A T) ⟶ ((sFun A 0).obj (of A T))⟦n⟧, f = 0)
  (θ : B ≃ₗ[k] (T →ₗ[A] T))
  (z : ΨD.obj ((sFun B 0).obj (of B B)) ≅ (sFun A 0).obj (of A T))
  (m : ∀ b : B, z.inv ≫ ΨD.map (qE (k := k) B b) ≫ z.hom = qaE (k := k) T (θ b))
  (l : ∀ (P : ObjP (DCat A)), P.IsTriangulated → (∀ {X Y}, (X ≅ Y) → P X → P Y) →
   (∀ (e : B), e * e = e → ∀ (M : MCat A) (iA : M ⟶ of A T) (rA : of A T ⟶ M), iA ≫ rA = 𝟙 M →
    rA ≫ iA = ofHom (θ e) →
    P ((sFun A 0).obj M)) →
   P ((sFun A 0).obj (of A A))) :
  ∃ (E : DCat A ≌ DCat B) (_ : E.functor.CommShift ℤ), E.functor.IsTriangulated ∧
   E.functor.Linear k := by
 let S0B := sFun B 0; let S0A := sFun A 0; let MB := of B B; let MT := of A T
 have r : ∀ n : ℤ, Bijective (fun f : S0B.obj MB ⟶ (S0B.obj MB)⟦n⟧ ↦ ΨD.map f) := fun n ↦ by
  rcases eq_or_ne n 0 with rfl | hn
  · suffices hE : Bijective (fun f : End (S0B.obj MB) ↦ ΨD.map f) by
     let zB := (sFZ (DCat B) ℤ).app (S0B.obj MB)
     let uI := (ΨD.commShiftIso 0).app (S0B.obj MB) ≪≫ (sFZ (DCat A) ℤ).app
      (ΨD.obj (S0B.obj MB))
     have c : ΨD.map zB.hom = uI.hom := by
      have hz := cga (fun η ↦ (η.app (S0B.obj MB)).hom) (ΨD.commShiftIso_zero ℤ)
      let sA := (sFZ (DCat A) ℤ).app (ΨD.obj (S0B.obj MB))
      have a : ((ΨD.commShiftIso (0 : ℤ)).app (S0B.obj MB)).hom = ΨD.map zB.hom ≫ sA.inv :=
        hz.trans (by simp [Functor.CommShift.isoZero, zB, sA])
      exact ((cga (· ≫ sA.hom) a).trans ((assoc _ _ _).trans
       ((cga (_ ≫ ·) sA.inv_hom_id).trans (comp_id _)))).symm
     have hc : ∀ f : S0B.obj MB ⟶ (S0B.obj MB)⟦(0 : ℤ)⟧, ΨD.map (f ≫ zB.hom) = ΨD.map f ≫ uI.hom
       := fun f ↦ (ΨD.map_comp f zB.hom).trans
      (cga (ΨD.map f ≫ ·) c)
     exact ⟨fun f₁ f₂ h ↦ (cMn zB.hom).mp (hE.1 ((hc f₁).trans
       ((cga (· ≫ uI.hom) h).trans (hc f₂).symm))),
      fun g ↦ let ⟨f, hf⟩ := hE.2 (g ≫ uI.hom)
       ⟨f ≫ zB.inv, (cMn uI.hom).mp ((hc (f ≫ zB.inv)).symm.trans
        ((cga ΨD.map ((assoc f _ _).trans
         (by rw [zB.inv_hom_id]; exact comp_id f))).trans hf))⟩⟩
    have i : Bijective (fun b : B ↦ z.inv ≫ ΨD.map (qE (k := k) B b) ≫ z.hom) :=
     (show (fun b : B ↦ z.inv ≫ ΨD.map (qE (k := k) B b) ≫ z.hom) =
      (fun φ ↦ qaE (k := k) T (θ φ)) from funext m) ▸
      (qaE (k := k) T).bijective.comp θ.bijective
    refine ⟨fun f₁ f₂ hf ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨b1, rfl⟩ := (qE (k := k) B).surjective f₁
      obtain ⟨b2, rfl⟩ := (qE (k := k) B).surjective f₂
      exact cga _ (i.1 (by
       change z.inv ≫ ΨD.map _ ≫ z.hom = z.inv ≫ ΨD.map _ ≫ z.hom
       rw [show ΨD.map (qE (k := k) B b1) = ΨD.map (qE (k := k) B b2) from hf]))
    · obtain ⟨b, hb⟩ := i.2 (z.inv ≫ g ≫ z.hom)
      exact ⟨_, (cMn z.hom).mp ((cEp z.inv).mp hb)⟩
  · have ht : ∀ g : ΨD.obj (S0B.obj MB) ⟶ ΨD.obj ((S0B.obj MB)⟦n⟧), g = 0 := fun g ↦ by
     let eR := (ΨD.commShiftIso n).app (S0B.obj MB) ≪≫ (shiftFunctor _ n).mapIso z
     exact (cMn eR.hom).mp ((cEp z.inv).mp ((t n hn (z.inv ≫ g ≫ eR.hom)).trans (by simp)))
    exact ⟨fun f₁ f₂ _ ↦ (qan B n hn f₁).trans (qan B n hn f₂).symm,
     fun g ↦ ⟨0, (Functor.map_zero ΨD _ _).trans (ht g).symm⟩⟩
 have s : ∀ (P : ObjP (DCat A)), P.IsTriangulated → (∀ {X Y}, (X ≅ Y) → P X → P Y) →
   (∀ X, P (ΨD.obj X)) → P (S0A.obj (of A A)) := fun P hPt hPi hPim ↦
  l P hPt hPi fun e hee M iA rA hirA hriA ↦ by
   let Col : Sbm B B :=
    { carrier := { x | x * e = x }, zero_mem' := zero_mul e
      add_mem' := fun hx hy ↦ (add_mul _ _ e).trans (ca2 (· + ·) hx hy)
      smul_mem' := fun b x hx ↦ (mul_assoc b x e).trans (cga (b * ·) hx) }
   let iB : of B Col ⟶ MB := ofHom Col.subtype
   let rB : MB ⟶ of B Col := ofHom
    { toFun := fun x ↦ ⟨x * e, by change (x * e) * e = _; rw [mul_assoc, hee]⟩
      map_add' := fun x y ↦ sex (add_mul x y e)
      map_smul' := fun b x ↦ sex (mul_assoc b x e) }
   have v : iB ≫ rB = 𝟙 _ := mhx (lme fun x ↦ sex x.2)
   refine hPi { hom := ΨD.map (S0B.map iB) ≫ z.hom ≫ S0A.map rA
                inv := S0A.map iA ≫ z.inv ≫ ΨD.map (S0B.map rB)
                hom_inv_id := by
                 have hm : z.hom ≫ S0A.map rA ≫ S0A.map iA ≫ z.inv = ΨD.map (S0B.map (rB ≫ iB))
                   := by
                  have he : S0A.map (ofHom (θ e)) = z.inv ≫ ΨD.map (qE (k := k) B e) ≫ z.hom
                    := (m e).symm
                  have h1 : S0A.map rA ≫ S0A.map iA = S0A.map (ofHom (θ e)) :=
                   (S0A.map_comp rA iA).symm.trans (cga S0A.map hriA)
                  rw [← assoc (S0A.map rA), h1, he]
                  simp only [← assoc, z.hom_inv_id, id_comp]
                  simp only [assoc, z.hom_inv_id, comp_id]; rfl
                 have h2 : ΨD.map (S0B.map iB) ≫ (z.hom ≫ S0A.map rA ≫ S0A.map iA ≫ z.inv) ≫
                   ΨD.map (S0B.map rB) = 𝟙 _ := by
                  rw [hm]; simp only [← ΨD.map_comp, ← S0B.map_comp]
                  rw [← assoc iB, ← assoc iB, v, id_comp, v, S0B.map_id, ΨD.map_id]
                 simpa only [assoc] using h2
                inv_hom_id := by
                 have hm : z.inv ≫ ΨD.map (S0B.map rB) ≫ ΨD.map (S0B.map iB) ≫ z.hom = S0A.map
                   (rA ≫ iA) := by
                  have h1 : ΨD.map (S0B.map rB) ≫ ΨD.map (S0B.map iB) = ΨD.map
                    (qE (k := k) B e) := by
                   rw [← ΨD.map_comp, ← S0B.map_comp]; rfl
                  rw [← assoc (ΨD.map _), h1]; exact (m e).trans (cga S0A.map hriA.symm)
                 have h2 : S0A.map iA ≫ (z.inv ≫ ΨD.map (S0B.map rB) ≫ ΨD.map (S0B.map iB) ≫
                   z.hom) ≫ S0A.map rA = 𝟙 _ := by
                  rw [hm]; simp only [← S0A.map_comp]
                  rw [← assoc iA, ← assoc iA, hirA, id_comp, hirA, S0A.map_id]
                 simpa only [assoc] using h2 }
                 (hPim _)
 have ⟨hF, hFa, hEs⟩ := qbM (q5 δ) ΨD j.symm (fun K ↦ qbN δ p o K) (qbg z.symm (qcj T hpd)) r s
 have _ : ΨD.IsEquivalence := { faithful := hFa, full := hF, essSurj := hEs }
 let w : DCat B ≌ DCat A := ΨD.asEquivalence
 let _ : w.functor.CommShift ℤ := (inferInstance : ΨD.CommShift ℤ)
 have _ : w.functor.Linear k := (inferInstance : ΨD.Linear k)
 have _ : w.functor.IsTriangulated := (inferInstance : ΨD.IsTriangulated)
 let d : w.symm.functor.CommShift ℤ := w.commShiftInverse ℤ; let _ : w.inverse.CommShift ℤ := d
 have _ := w.commShift_of_functor ℤ
 exact ⟨w.symm, d, w.toAdjunction.isTriangulated_rightAdjoint, w.inverseLinear k⟩

private abbrev tQ (k F1 F0 : Type u) [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) := F0 ⧸ range ι

private noncomputable abbrev qp {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) : F0 →ₗ[k] tQ k F1 F0 ι :=
 mkQ (range ι)

private noncomputable abbrev tBR {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) : Ring (q1 k F0 (tQ k F1 F0 ι)) :=
 q3 k F0 _ (qp ι)

private noncomputable abbrev tBA {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  @Algebra k (q1 k F0 (tQ k F1 F0 ι)) _ (tBR ι).toSemiring :=
 qH k F0 _ (qp ι)

private lemma qbT {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) (u : F1) : qp ι (ι u) = 0 :=
 (mk_eq_zero _).mpr ⟨u, rfl⟩

private abbrev tM1 {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :
  @Module (q1 k F1 F0) k (q3 k F1 F0 ι).toSemiring _ :=
 let _ := q3 k F1 F0 ι
 Module.compHom k
  { toFun := q1.f1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private abbrev tM2 {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :
  @Module (q1 k F1 F0) (F1 × k) (q3 k F1 F0 ι).toSemiring _ :=
 qbL ι q1.f2 (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl) rfl q1.f4 (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl)

private abbrev qU {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :
  @Module (q1 k F1 F0) (F0 × k × k) (q3 k F1 F0 ι).toSemiring _ :=
 let _ := q3 k F1 F0 ι
 { smul := fun a p ↦ (a.f1 • p.1 + p.2.1 • ι a.f4 + p.2.2 • a.f5, a.f2 * p.2.1 + a.f6 * p.2.2,
    a.f3 * p.2.2)
   one_smul := fun p ↦ pex (by change (1 : k) • _ + _ • ι 0 + _ • 0 = _; simp)
    (pex (by change 1 * _ + 0 * _ = _; ring) (one_mul _))
   mul_smul := fun _ _ p ↦ pex (by
     change (_ * _) • _ + _ • ι (_ + _) + _ • (_ + _ + _) =
       _ • (_ + _ + _) + (_ + _) • _ + (_ * _) • _
     simp only [map_add, map_smul, smul_add, add_smul, smul_smul, mul_comm p.2.1, mul_comm p.2.2]
     abel)
    (pex (by change (_ * _) * _ + (_ + _) * _ = _ * (_ + _) + _ * (_ * _); ring) (mul_assoc _ _ _))
   smul_zero := fun _ ↦ pex (by change _ • (0 : F0) + (0 : k) • _ + (0 : k) • _ = 0; simp)
    (pex (by change _ * 0 + _ * 0 = 0; ring) (mul_zero _))
   smul_add := fun _ _ _ ↦ pex (by
     change _ • (_ + _) + (_ + _) • _ + (_ + _) • _ = (_ + _ + _) + (_ + _ + _)
     simp only [smul_add, add_smul]; abel)
    (pex (by change _ * (_ + _) + _ * (_ + _) = (_ + _) + (_ + _); ring) (mul_add _ _ _))
   add_smul := fun _ _ _ ↦ pex (by
     change (_ + _) • _ + _ • ι (_ + _) + _ • (_ + _) = (_ + _ + _) + (_ + _ + _)
     simp only [map_add, smul_add, add_smul]; abel)
    (pex (by change (_ + _) * _ + (_ + _) * _ = (_ + _) + (_ + _); ring) (add_mul _ _ _))
   zero_smul := fun _ ↦ pex (by change (0 : k) • _ + _ • ι 0 + _ • 0 = 0; simp)
    (pex (by change 0 * _ + 0 * _ = 0; ring) (zero_mul _)) }

private noncomputable abbrev qbU {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  @Module (q1 k F1 F0) (tQ k F1 F0 ι × k) (q3 k F1 F0 ι).toSemiring _ :=
 qbL ι q1.f3 (fun _ _ ↦ rfl) rfl (fun _ _ ↦ rfl) rfl (fun a ↦ qp ι a.f5) (fun _ _ ↦ map_add _ _ _)
  (map_zero _)
  (fun a b ↦ by
    change qp ι (a.f1 • b.f5 + b.f6 • ι a.f4 + b.f3 • a.f5) = a.f1 • qp ι b.f5 + b.f3 • qp ι a.f5
    simp only [map_add, map_smul, qbT, smul_zero, add_zero])

private abbrev tTy (k F1 F0 : Type u) [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :=
 k × (F0 × k × k) × (tQ k F1 F0 ι × k)

private noncomputable abbrev tMT {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  @Module (q1 k F1 F0) (tTy k F1 F0 ι) (q3 k F1 F0 ι).toSemiring _ :=
 @Prod.instModule _ _ _ (q3 k F1 F0 ι).toSemiring _ _ (tM1 ι)
  (@Prod.instModule _ _ _ (q3 k F1 F0 ι).toSemiring _ _ (qU ι) (qbU ι))

private def qck {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :
  let _ := q3 k F1 F0 ι; let _ := tM1 ι; let _ := tM2 ι; let _ := qU ι
  q1 k F1 F0 ≃ₗ[q1 k F1 F0] k × (F1 × k) × (F0 × k × k) :=
 let _ := q3 k F1 F0 ι; let _ := tM1 ι; let _ := tM2 ι; let _ := qU ι
 { toFun := fun a ↦ (a.f1, (a.f4, a.f2), (a.f5, a.f6, a.f3))
   invFun := fun p ↦ ⟨p.1, p.2.1.2, p.2.2.2.2, p.2.1.1, p.2.2.1, p.2.2.2.1⟩
   map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
   left_inv := fun a ↦ by cases a; rfl, right_inv := fun _ ↦ rfl }

private lemma qcd {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) (hι : Injective ι) :
  let _ := q3 k F1 F0 ι; let _ := tM2 ι; let _ := qU ι; let _ := qbU ι
  ∃ (ν : (F1 × k) →ₗ[q1 k F1 F0] (F0 × k × k))
   (ρ : (F0 × k × k) →ₗ[q1 k F1 F0] (tQ k F1 F0 ι × k)),
   (∀ p, ν p = (ι p.1, p.2, 0)) ∧ Injective ν ∧ Surjective ρ ∧
   range ν = ker ρ := by
 let _ := q3 k F1 F0 ι; let _ := tM2 ι; let _ := qU ι; let _ := qbU ι
 refine ⟨
  { toFun := fun p ↦ (ι p.1, p.2, 0)
    map_add' := fun _ _ ↦ pex (map_add ι _ _) (pex rfl (add_zero 0).symm)
    map_smul' := fun a p ↦ pex (by
      change ι (a.f1 • p.1 + p.2 • a.f4) = _ + _ + (0 : k) • _; simp [map_add, map_smul])
     (pex (by change a.f2 * p.2 = a.f2 * p.2 + a.f6 * 0; ring) (mul_zero _).symm) },
  { toFun := fun p ↦ (qp ι p.1, p.2.2), map_add' := fun _ _ ↦ pex (map_add _ _ _) rfl
    map_smul' := fun a p ↦ pex (by
      change qp ι (a.f1 • p.1 + p.2.1 • ι a.f4 + p.2.2 • a.f5) = a.f1 • qp ι p.1 + p.2.2 • qp ι
        a.f5; simp only [map_add, map_smul, qbT, smul_zero, add_zero]) rfl },
  fun _ ↦ rfl, fun _ _ h ↦ pex (hι (cga Prod.fst h)) (cga (·.2.1) h),
  fun q ↦ let ⟨y, hy⟩ := mkS _ q.1; ⟨(y, 0, q.2), pex hy rfl⟩,
  lAs (by rintro _ ⟨p, rfl⟩; exact pex (qbT ι p.1) rfl) fun p hp ↦ ?_⟩
 obtain ⟨u, hu⟩ := (mk_eq_zero _).mp (cga Prod.fst hp)
 exact ⟨(u, p.2.1), pex hu (pex rfl (cga Prod.snd hp).symm)⟩

private lemma qaB {k U V : Type u} [CRg k] [ACG U] [Module k U] [ACG V] [Module k V]
  (φ : U →ₗ[k] V) (x : q1 k U V) :
  let _ := q3 k U V φ
  (⟨1, 0, 0, 0, 0, 0⟩ : q1 k U V) * x = ⟨x.f1, 0, 0, x.f4, x.f5, 0⟩ ∧
  (⟨0, 1, 0, 0, 0, 0⟩ : q1 k U V) * x = ⟨0, x.f2, 0, 0, 0, x.f6⟩ ∧
  (⟨0, 0, 1, 0, 0, 0⟩ : q1 k U V) * x = ⟨0, 0, x.f3, 0, 0, 0⟩ :=
 let _ := q3 k U V φ
 ⟨qc (one_mul _) (zero_mul _) (zero_mul _) (by change (1 : k) • _ + _ • 0 = _; simp)
  (by change (1 : k) • _ + _ • φ 0 + _ • 0 = _; simp) (by change 0 * _ + 0 * _ = 0; ring),
  qc (zero_mul _) (one_mul _) (zero_mul _) (by change (0 : k) • _ + _ • 0 = 0; simp)
   (by change (0 : k) • _ + _ • φ 0 + _ • 0 = 0; simp) (by change 1 * _ + 0 * _ = _; ring),
  qc (zero_mul _) (zero_mul _) (one_mul _) (by change (0 : k) • _ + _ • 0 = 0; simp)
   (by change (0 : k) • _ + _ • φ 0 + _ • 0 = 0; simp) (by change 0 * _ + 0 * _ = 0; ring)⟩

private noncomputable abbrev qcg {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) (b : q1 k F0 (tQ k F1 F0 ι))
  (t : tTy k F1 F0 ι) : tTy k F1 F0 ι :=
 (t.1 * b.f1, (t.1 • b.f4 + b.f2 • t.2.1.1, t.2.1.2.1 * b.f2, t.2.1.2.2 * b.f2),
  (t.1 • b.f5 + b.f6 • qp ι t.2.1.1 + b.f3 • t.2.2.1, t.2.1.2.2 * b.f6 + t.2.2.2 * b.f3))

private lemma tBC {k B : Type u} [CRg k] [Ring B] [Algebra k B] {N : MCat B} (u : B) (c : k)
  (y : N) : u • (c • y) = (c • u) • y ∧ c • (u • y) = (c • u) • y :=
 ⟨by change u • (algebraMap k B c • y) = _; rw [← mul_smul, ← Algebra.commutes, Algebra.smul_def],
  by change algebraMap k B c • (u • y) = _; rw [← mul_smul, Algebra.smul_def]⟩

private lemma qbn {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) (hι : Injective ι) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := qH k F1 F0 ι; let _ := tBA ι; let _ := tMT ι
  ∃ (_ : IST k (q1 k F1 F0) (tTy k F1 F0 ι))
   (θ : q1 k F0 (tQ k F1 F0 ι) ≃ₗ[k] (tTy k F1 F0 ι →ₗ[q1 k F1 F0] tTy k F1 F0 ι)),
   (∀ b t, θ b t = qcg ι b t) ∧
   (∀ [HasDerivedCategory (MCat (q1 k F1 F0))], IsOneTiltingModule (q1 k F1 F0)
    (tTy k F1 F0 ι)) := by
 let A := q1 k F1 F0; let B := q1 k F0 (tQ k F1 F0 ι); let T := tTy k F1 F0 ι
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := qH k F1 F0 ι; let _ := tBA ι
 let _ := tM1 ι; let _ := tM2 ι; let _ := qU ι; let _ := qbU ι; have hπ := mkS (range ι)
 have l : IST k A T := ⟨fun c a t ↦ pex (mul_assoc _ _ _) (pex
  (pex (by change (_ * _) • _ + _ • ι (c • _) + _ • (c • _) = c • (_ + _ + _)
           simp only [map_smul, smul_add, smul_smul, mul_comm c])
            (pex (by change (c * _) * _ + (c * _) * _ = c * (_ + _); ring) (mul_assoc _ _ _)))
  (pex (by change (_ * _) • _ + _ • qp ι (c • _) = c • (_ + _)
           simp only [map_smul, smul_add, smul_smul, mul_comm c]) (mul_assoc _ _ _)))⟩
 let y := qck ι
 have v : ∀ {X : Type u} [ACG X] [Module A X] (i : X →ₗ[A] k × (F1 × k) × (F0 × k × k))
   (r : _ →ₗ[A] X), r.comp i = LinearMap.id → MFn A X ∧ Projective A X :=
  fun i r h ↦
   have h0 : (r.comp y.toLinearMap).comp (y.symm.toLinearMap.comp i) = LinearMap.id := lme
    fun x ↦ cga (· x) h
   ⟨.of_surjective (r.comp y.toLinearMap) fun x ↦ ⟨_, cga (fun g ↦ g x) h0⟩, .of_split _ _ h0⟩
 have ⟨_, _⟩ := v (.inl A _ _) (.fst A _ _) rfl
 have ⟨_,
   _⟩ := v ((LinearMap.inr A _ _).comp (.inl A _ _)) ((LinearMap.fst A _ _).comp (.snd A _ _)) rfl
 have ⟨_,
   _⟩ := v ((LinearMap.inr A _ _).comp (.inr A _ _)) ((LinearMap.snd A _ _).comp (.snd A _ _)) rfl
 obtain ⟨ν, ρ, hνf, hν, hρ, hνρ⟩ := qcd ι hι
 let θM : B →ₗ[k] (T →ₗ[A] T) :=
  { toFun := fun b ↦
     { toFun := qcg ι b
       map_add' := fun _ _ ↦ pex (add_mul _ _ _) (pex
        (pex (by
          change (_ + _) • _ + _ • (_ + _) = (_ + _) + (_ + _); simp only [add_smul, smul_add]
          abel)
         (pex (add_mul _ _ _) (add_mul _ _ _)))
        (pex (by change (_ + _) • _ + _ • qp ι (_ + _) + _ • (_ + _) = (_ + _ + _) + (_ + _ + _)
                 simp only [map_add, add_smul, smul_add]; abel)
                  (by change (_ + _) * _ + (_ + _) * _ = (_ + _) + (_ + _); ring)))
       map_smul' := fun a t ↦ pex (mul_assoc _ _ _) (pex
        (pex (by change (a.f1 * t.1) • b.f4 + b.f2 • (a.f1 • t.2.1.1 + t.2.1.2.1 • ι a.f4 +
                  t.2.1.2.2 • a.f5) =
                    a.f1 • (t.1 • b.f4 + b.f2 • t.2.1.1) + (t.2.1.2.1 * b.f2) • ι a.f4 +
                      (t.2.1.2.2 * b.f2) • a.f5
                 simp only [smul_add, smul_smul, mul_comm b.f2]; abel)
                  (pex (by
                    change (a.f2 * _ + a.f6 * _) * _ = a.f2 * (_ * _) + a.f6 * (_ * _)
                    ring) (mul_assoc _ _ _)))
        (pex (by change (a.f1 * t.1) • b.f5 + b.f6 • qp ι (a.f1 • t.2.1.1 + t.2.1.2.1 • ι a.f4 +
                  t.2.1.2.2 • a.f5) + b.f3 • (a.f1 • t.2.2.1 + t.2.2.2 • qp ι a.f5) =
                    a.f1 • _ + (_ + _) • qp ι a.f5
                 simp only [map_add, map_smul, qbT, smul_zero, add_zero, smul_add, add_smul,
                   smul_smul, mul_comm b.f6, mul_comm b.f3]; abel)
                  (by change (a.f3 * _) * _ + (a.f3 * _) * _ = a.f3 * (_ + _); ring))) }
    map_add' := fun _ _ ↦ lme fun _ ↦ pex (mul_add _ _ _) (pex
     (pex (by
       change _ • (_ + _) + (_ + _) • _ = (_ + _) + (_ + _); simp only [smul_add, add_smul]; abel)
      (pex (mul_add _ _ _) (mul_add _ _ _)))
     (pex (by
       change _ • (_ + _) + (_ + _) • _ + (_ + _) • _ = (_ + _ + _) + (_ + _ + _)
       simp only [smul_add, add_smul]; abel)
      (by change _ * (_ + _) + _ * (_ + _) = (_ + _) + (_ + _); ring)))
    map_smul' := fun c _ ↦ lme fun _ ↦ pex (mul_left_comm _ c _) (pex
     (pex (by
       change _ • (c • _) + (c * _) • _ = c • (_ + _); simp only [smul_add, smul_smul, mul_comm c])
      (pex (mul_left_comm _ c _) (mul_left_comm _ c _)))
     (pex (by
       change _ • (c • _) + (c * _) • _ + (c * _) • _ = c • (_ + _ + _)
       simp only [smul_add, smul_smul, mul_comm c])
      (by change _ * (c * _) + _ * (c * _) = c * (_ + _); ring))) }
 let g1 : T := (1, 0, 0); let g2 : T := (0, (0, 0, 1), 0); let g3 : T := (0, 0, (0, 1))
 have o : Bijective θM := by
  refine ⟨fun b1 b2 h ↦ sub_eq_zero.mp ?_, fun f ↦ ?_⟩
  · set b := b1 - b2; have hb : θM b = 0 := by rw [map_sub, h, sub_self]
    have h1 := cga (· g1) hb; have h2 := cga (· g2) hb; have h3 := cga (· g3) hb
    exact qc ((one_mul _).symm.trans (cga Prod.fst h1))
     ((one_mul _).symm.trans (cga (fun t : T ↦ t.2.1.2.2) h2))
     (by
      have c : (0 : k) * b.f6 + 1 * b.f3 = (0 : k) := cga (fun t : T ↦ t.2.2.2) h3
      rwa [zero_mul, zero_add, one_mul] at c)
     (by
      have c : (1 : k) • b.f4 + b.f2 • (0 : F0) = (0 : F0) := cga (fun t : T ↦ t.2.1.1) h1
      rwa [smul_zero, add_zero, one_smul] at c)
     (by
      have c : (1 : k) • b.f5 + b.f6 • qp ι 0 + b.f3 • (0 : tQ k F1 F0 ι) = 0 := cga
       (fun t : T ↦ t.2.2.1) h1
      rwa [map_zero, smul_zero, smul_zero, add_zero, add_zero, one_smul] at c)
     (by have c : (1 : k) * b.f6 + 0 * b.f3 = (0 : k) := cga (fun t : T ↦ t.2.2.2) h2; rwa
          [zero_mul, add_zero, one_mul] at c)
  · have s : ∀ (e : A) (x : T), e • x = x → f x = e • f x := fun e x hx ↦ by rw [← map_smul, hx]
    have hf1 := s ⟨1, 0, 0, 0, 0, 0⟩ g1 (pex (one_mul 1) (pex (smul_zero _) (smul_zero _)))
    have hf2 := s ⟨0, 0, 1, 0, 0, 0⟩ g2 (pex (zero_mul 0) (pex (pex
     (by change (0 : k) • _ + _ • ι 0 + _ • 0 = 0; simp) (pex (by
       change (0 : k) * _ + 0 * _ = 0; ring)
          (one_mul 1))) (smul_zero _)))
    have hf3 := s ⟨0, 0, 1, 0, 0, 0⟩ g3 (pex (zero_mul 0) (pex (smul_zero _)
     (pex (by change (0 : k) • _ + _ • qp ι 0 = 0; simp) (one_mul 1))))
    have d : (f g3).2.1.2.2 = 0 := by
     have h0 : (⟨0, 0, 0, 0, 0, 1⟩ : A) • f g3 = 0 := by
      rw [← map_smul, (pex (zero_mul 0) (pex (smul_zero _)
       (pex (by change (0 : k) • _ + _ • qp ι 0 = 0; simp) (zero_mul 1))) :
       (⟨0, 0, 0, 0, 0, 1⟩ : A) • g3 = 0), map_zero]
     have c : (0 : k) * (f g3).2.1.2.1 + 1 * (f g3).2.1.2.2 = 0 := cga (fun t : T ↦ t.2.1.2.1) h0
     simpa using c
    let b : B := ⟨(f g1).1, (f g2).2.1.2.2, (f g3).2.2.2, (f g1).2.1.1, (f g1).2.2.1, (f g2).2.2.2⟩
    have he1 : θM b g1 = f g1 := hf1.symm ▸ pex rfl (pex
     (pex (by change (1 : k) • b.f4 + _ • 0 = (1 : k) • _ + _ • ι 0 + _ • 0; simp [b])
      (pex (by change 0 * _ = 0 * _ + 0 * _; ring) (by change 0 * _ = 0 * _; ring)))
     (pex (by change (1 : k) • b.f5 + _ • qp ι 0 + _ • 0 = (1 : k) • _ + _ • qp ι 0; simp [b])
      (by change 0 * _ + 0 * _ = 0 * _; ring)))
    have he2 : θM b g2 = f g2 := hf2.symm ▸ pex (by change (0 : k) * _ = 0 * _; ring) (pex
                                                     (pex (by
                                                       change (0 : k) • _ + _ • 0 = (0 : k) • _ + _
                                                         • ι 0 + _ • 0; simp)
                                                      (pex (by
                                                        change 0 * _ = 0 * _ + 0 * _; ring) rfl))
                                                     (pex (by
                                                       change (0 : k) • _ + _ • qp ι 0 + _ • 0 = (0
                                                         : k) • _ + _ • qp ι 0; simp)
                                                      (by change 1 * b.f6 + 0 * _ = 1 * _; simp
                                                           [b])))
    have he3 : θM b g3 = f g3 := hf3.symm ▸ pex (by change (0 : k) * _ = 0 * _; ring) (pex
                                                     (pex (by
                                                       change (0 : k) • _ + _ • 0 = (0 : k) • _ + _
                                                         • ι 0 + _ • 0; simp)
                                                      (pex (by
                                                        change 0 * _ = 0 * _ + 0 * _; ring) (by
                                                          change 0 * _ = 1 * _; simp [d])))
                                                     (pex (by
                                                       change (0 : k) • _ + _ • qp ι 0 + _ • 0 = (0
                                                         : k) • _ + _ • qp ι 0; simp)
                                                      (by change 0 * _ + 1 * b.f3 = 1 * _; simp
                                                           [b])))
    refine ⟨b, lme fun t ↦ ?_⟩; obtain ⟨y3, n⟩ := hπ t.2.2.1
    have ht : t = (⟨t.1, 0, 0, 0, 0, 0⟩ : A) • g1 +
      (⟨0, 0, t.2.1.2.2, 0, t.2.1.1, t.2.1.2.1⟩ : A) • g2 +
      (⟨0, 0, t.2.2.2, 0, y3, 0⟩ : A) • g3 :=
     pex (by change t.1 = t.1 * 1 + 0 * 0 + 0 * 0; ring) (pex
              (pex (by change _ = ((_ • 0 + (0 : k) • ι 0 + (0 : k) • 0) +
                        ((0 : k) • 0 + (0 : k) • ι 0 + (1 : k) • _)) + ((0 : k) • 0 + (0 : k) • ι 0
                          + (0 : k) • _); simp)
                        (pex (by change _ = 0 * 0 + 0 * 0 + (0 * 0 + _ * 1) + (0 * 0 + 0 * 0); ring)
                         (by change _ = (0 * 0 + _ * 1) + _ * 0; ring)))
              (pex (by change _ = ((_ • 0 + (0 : k) • qp ι 0) + ((0 : k) • 0 + (0 : k) • _)) +
                        ((0 : k) • 0 + (1 : k) • qp ι y3); simp [n])
                        (by change _ = (0 * 0 + _ * 0) + _ * 1; ring)))
    conv_lhs => rw [ht]
    conv_rhs => rw [ht]
    simp only [map_add, map_smul, he1, he2, he3]
 refine ⟨l, .ofBijective θM o, fun _ _ ↦ rfl, fun [_] ↦ ?_⟩
 let Q3 := F0 × k × k
 let ιT : (F1 × k) →ₗ[A] k × Q3 × Q3 :=
  { toFun := fun p ↦ (0, 0, ν p)
    map_add' := fun _ _ ↦ pex (add_zero 0).symm (pex (add_zero 0).symm (map_add ν _ _))
    map_smul' := fun a p ↦ pex (mul_zero _).symm (pex (smul_zero a).symm (map_smul ν a p)) }
 let πT : (k × Q3 × Q3) →ₗ[A] T :=
  { toFun := fun p ↦ (p.1, p.2.1, ρ p.2.2), map_add' := fun _ _ ↦ pex rfl (pex rfl (map_add ρ _ _))
    map_smul' := fun a p ↦ pex rfl (pex rfl (map_smul ρ a p.2.2)) }
 have hιT : Injective ιT := fun _ _ h ↦ hν (cga (·.2.2) h)
 have hπT : Surjective πT := fun t ↦ let ⟨q, hq⟩ := hρ t.2.2
 ⟨(t.1, t.2.1, q), pex rfl (pex rfl hq)⟩
 have w : range ιT = ker πT := lAs
  (by rintro _ ⟨p, rfl⟩; exact pex rfl (pex rfl (mem_ker.mp (hνρ ▸ ⟨p, rfl⟩))))
  fun p hp ↦ let ⟨u, hu⟩ := (hνρ ▸ mem_ker.mpr (cga (·.2.2) hp) : p.2.2 ∈ range ν)
   ⟨u, pex (cga Prod.fst hp).symm (pex (cga (·.2.1) hp).symm hu)⟩
 refine ⟨⟨_, _, _, _, _, _, ιT, πT, inferInstance, inferInstance, inferInstance, inferInstance,
   hιT, hπT, w⟩,
  qbd ιT πT inferInstance inferInstance hιT hπT w fun g ↦ ?_,
  ⟨2, 1, k × Q3 × Q3, inferInstance, inferInstance, _, inferInstance, inferInstance,
   { toFun := fun p j ↦ if j.1 = 0 then (p.1, p.2.1, 0) else (0, p.2.2, 0)
     map_add' := fun _ _ ↦ funext fun j ↦ by
      by_cases h : j.1 = 0 <;> simp only [h, ↓reduceIte, Pi.add_apply]
      · exact pex rfl (pex rfl (add_zero 0).symm)
      · exact pex (add_zero 0).symm (pex rfl (add_zero 0).symm)
     map_smul' := fun a _ ↦ funext fun j ↦ by
      by_cases h : j.1 = 0 <;> simp only [h, ↓reduceIte, RingHom.id_apply, Pi.smul_apply]
      · exact pex rfl (pex rfl (smul_zero a).symm)
      · exact pex (smul_zero a).symm (pex rfl (smul_zero a).symm) },
   { toFun := fun g ↦ ((g 0).1, (g 0).2.1, (g 1).2.1), map_add' := fun _ _ ↦ rfl,
     map_smul' := fun _ _ ↦ rfl },
   { toFun := fun t _ ↦ (0, 0, t), map_add' := fun _ _ ↦ funext fun _ ↦ by simp
     map_smul' := fun a _ ↦ funext fun _ ↦ by simp },
   { toFun := fun g ↦ (g 0).2.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
   ({ toFun := fun p : k × (F1 × k) × Q3 ↦ (p.1, ν p.2.1, p.2.2)
      map_add' := fun _ _ ↦ pex rfl (pex (map_add ν _ _) rfl)
      map_smul' := fun a p ↦ pex rfl (pex (map_smul ν a p.2.1) rfl) } :
       _ →ₗ[A] (k × Q3 × Q3)).comp y.toLinearMap,
   { toFun := fun p ↦ ρ p.2.1, map_add' := fun _ _ ↦ map_add ρ _ _,
     map_smul' := fun a p ↦ map_smul ρ a p.2.1 },
   rfl, rfl, fun _ _ h ↦ y.injective (pex (cga (fun z : k × Q3 × Q3 ↦ z.1) h)
    (pex (hν (cga (fun z : k × Q3 × Q3 ↦ z.2.1) h)) (cga (fun z : k × Q3 × Q3 ↦ z.2.2) h))),
   fun t ↦ let ⟨q, hq⟩ := hρ t; ⟨(0, q, 0), hq⟩,
   lAs (by
     rintro _ ⟨a, rfl⟩
     exact show ρ (ν (y a).2.1) = 0 from mem_ker.mp (hνρ ▸ ⟨(y a).2.1, rfl⟩)) fun p hp ↦
    let ⟨u, hu⟩ := (hνρ ▸ hp : p.2.1 ∈ range ν)
    ⟨y.symm (p.1, u, p.2.2), by
     change ((y (y.symm _)).1, ν (y (y.symm _)).2.1, _) = p
     rw [y.apply_symm_apply]; exact pex rfl (pex hu rfl)⟩⟩⟩
 let t0 := g (0, 1); let c := t0.2.1.2.1
 have m : t0 = (0, (0, c, 0), 0) := by
  have h1 : (⟨0, 1, 0, 0, 0, 0⟩ : A) • t0 = t0 := (map_smul g _ _).symm.trans (cga g (pex
    (by change (0 : k) • (0 : F1) + (1 : k) • 0 = 0; simp) (one_mul 1)))
  exact h1.symm.trans (pex (zero_mul _) (pex
   (pex (by change (0 : k) • _ + _ • ι 0 + _ • 0 = 0; simp)
    (pex (by change 1 * c + 0 * _ = c; ring) (zero_mul _)))
   (pex (by change (0 : k) • _ + _ • qp ι 0 = 0; simp) (zero_mul _))))
 refine ⟨
  { toFun := fun p ↦ (0, (c • p.2.2.1, p.2.2.2.1 * c, p.2.2.2.2 * c), 0)
    map_add' := fun _ _ ↦ pex (add_zero 0).symm (pex (pex (smul_add c _ _)
     (pex (add_mul _ _ _) (add_mul _ _ _))) (add_zero 0).symm)
    map_smul' := fun a p ↦ pex (mul_zero _).symm (pex (pex (by
    change c • (a.f1 • p.2.2.1 + p.2.2.2.1 • ι a.f4 + p.2.2.2.2 • a.f5) = a.f1 •
     (c • p.2.2.1) + (p.2.2.2.1 * c) • ι a.f4 + (p.2.2.2.2 * c) • a.f5
    simp only [smul_add, smul_smul, mul_comm c])
      (pex (by
        change (a.f2 * p.2.2.2.1 + a.f6 * p.2.2.2.2) * c = a.f2 * (p.2.2.2.1 * c) + a.f6 *
          (p.2.2.2.2 * c); ring) (mul_assoc _ _ _)))
     (smul_zero a).symm) }, lme fun p ↦ ?_⟩
 have hgp : g p = (⟨0, p.2, 0, p.1, 0, 0⟩ : A) • t0 := ((map_smul g _ _).symm.trans (cga g (pex
   (by change (0 : k) • (0 : F1) + (1 : k) • p.1 = p.1; simp) (mul_one p.2)))).symm
 change (0, (c • (ν p).1, (ν p).2.1 * c, (ν p).2.2 * c), 0) = g p
 rw [hνf, hgp, m]; exact pex (zero_mul _).symm (pex
  (pex (by change c • ι p.1 = (0 : k) • 0 + c • ι p.1 + (0 : k) • 0; simp)
   (pex (by change p.2 * c = p.2 * c + 0 * 0; ring) (by change 0 * c = 0 * 0; ring)))
  (pex (by change (0 : tQ k F1 F0 ι) = (0 : k) • 0 + (0 : k) • qp ι 0; simp) (zero_mul _).symm))

private noncomputable abbrev qaT {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  let _ := tBR ι; let _ := tBA ι
  ∀ N : MCat (q1 k F0 (tQ k F1 F0 ι)), @Module (q1 k F1 F0) (qB (k := k) ⟨1, 0, 0, 0, 0, 0⟩ N ×
    qB (k := k) ⟨0, 1, 0, 0, 0, 0⟩ N × qB (k := k) ⟨0, 1, 0, 0, 0, 0⟩ N)
    (q3 k F1 F0 ι).toSemiring _ :=
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι; let B := q1 k F0 (tQ k F1 F0 ι)
 let z : F0 → B := fun x ↦ ⟨0, 0, 0, x, 0, 0⟩
 have h0 : z 0 = 0 := rfl
 have ha : ∀ x y, z (x + y) = z x + z y := fun _ _ ↦ qc (add_zero 0).symm (add_zero 0).symm
  (add_zero 0).symm rfl (add_zero 0).symm (add_zero 0).symm
 have hs : ∀ (c : k) x, z (c • x) = c • z x := fun c _ ↦ qc (mul_zero c).symm (mul_zero c).symm
  (mul_zero c).symm rfl (smul_zero c).symm (mul_zero c).symm
 fun N ↦
  { smul := fun a p ↦ (⟨a.f1 • p.1.1 + z (ι a.f4) • p.2.1.1 + z a.f5 • p.2.2.1, by
     change (⟨1, 0, 0, 0, 0, 0⟩ : B) • (_ + _ + _) = _
     rw [smul_add, smul_add, (tBC _ a.f1 p.1.1).1, ← (tBC _ a.f1 p.1.1).2, p.1.2, ← mul_smul,
      (qaB (qp ι) _).1, ← mul_smul, (qaB (qp ι) _).1]⟩,
     a.f2 • p.2.1 + a.f6 • p.2.2, a.f3 • p.2.2)
    one_smul := fun p ↦ pex (sex (by change (1 : k) • _ + z (ι 0) • _ + z 0 • _ = _; simp [h0]))
     (pex (by change (1 : k) • _ + (0 : k) • _ = _; simp) (one_smul k _))
    mul_smul := fun a b p ↦ pex (sex (by
      change (a.f1 * b.f1) • p.1.1 + z (ι (a.f1 • b.f4 + b.f2 • a.f4)) • p.2.1.1 + z (a.f1 • b.f5 +
        b.f6 • ι a.f4 + b.f3 • a.f5) • p.2.2.1 =
          a.f1 • (b.f1 • p.1.1 + z (ι b.f4) • p.2.1.1 + z b.f5 • p.2.2.1) +
            z (ι a.f4) • (b.f2 • p.2.1.1 + b.f6 • p.2.2.1) + z a.f5 • (b.f3 • p.2.2.1)
      simp only [map_add, map_smul, ha, hs, add_smul, smul_add, mul_smul, (tBC _ _ _).1, (tBC _ _
        _).2]; abel))
     (pex (by change (_ * _) • _ + (_ + _) • _ = _ • (_ + _) + _ • _
              simp only [add_smul, smul_add, mul_smul]; abel) (mul_smul _ _ _))
    smul_zero := fun a ↦ pex (sex (by change _ • 0 + _ • 0 + _ • 0 = (0 : ↥N); simp))
     (pex (sex (by change _ • (0 : ↥N) + _ • 0 = 0; simp)) (sex (smul_zero a.f3)))
    smul_add := fun _ _ _ ↦ pex (sex (by
      change _ • (_ + _) + _ • (_ + _) + _ • (_ + _) = (_ + _ + _) + (_ + _ + _)
      simp only [smul_add]; abel))
     (pex (sex (by
       change _ • (_ + _) + _ • (_ + _) = (_ • _ + _ • _) + (_ • _ + _ • _); simp only [smul_add]
       abel))
      (sex (smul_add _ _ _)))
    add_smul := fun _ _ _ ↦ pex (sex (by
      change (_ + _) • _ + z (ι (_ + _)) • _ + z (_ + _) • _ = (_ + _ + _) + (_ + _ + _)
      simp only [map_add, ha, add_smul]; abel))
     (pex (sex (by
       change (_ + _) • _ + (_ + _) • _ = (_ • _ + _ • _) + (_ • _ + _ • _); simp only [add_smul]
       abel)) (add_smul _ _ _))
    zero_smul := fun _ ↦ pex (sex (by change (0 : k) • _ + z (ι 0) • _ + z 0 • _ = 0; simp [h0]))
     (pex (sex (by change (0 : k) • (_ : ↥N) + (0 : k) • _ = 0; simp)) (sex (zero_smul k _))) }

private noncomputable def qaH {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
  MCat (q1 k F0 (tQ k F1 F0 ι)) ⥤ MCat (q1 k F1 F0) :=
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
 let m : ∀ N, Module (q1 k F1 F0) (qB (k := k) (⟨0, 0, 1, 0, 0, 0⟩ : q1 k F0 _) N) := fun _ ↦
  Module.compHom _ ({ toFun := q1.f2, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
                      map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : q1 k F1 F0 →+* k)
 { obj := fun N ↦ @of (q1 k F1 F0) _ (qB (k := k) (⟨0, 0, 1, 0, 0, 0⟩ : q1 k F0 _) N) _ (m N)
   map := fun {N1 N2} f ↦ by
    let _ := m N1; let _ := m N2
    exact ofHom
     { toFun := fun x ↦ ⟨f x.1, (f.hom.map_smul _ x.1).symm.trans (cga f x.2)⟩
       map_add' := fun _ _ ↦ sex (map_add f.hom _ _)
       map_smul' := fun a x ↦ sex (f.hom.map_smul (algebraMap k _ a.f2) x.1) }
   map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }

private noncomputable def qa7 {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
  MCat (q1 k F0 (tQ k F1 F0 ι)) ⥤ MCat (q1 k F1 F0) :=
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι; let m := qaT ι
 have hk : ∀ {N1 N2 : MCat (q1 k F0 (tQ k F1 F0 ι))} (f : N1 ⟶ N2) (c : k) x, f (c • x) = c • f
   x := fun f c x ↦ f.hom.map_smul (algebraMap k _ c) x
 let hi : ∀ {N1 N2 : MCat (q1 k F0 (tQ k F1 F0 ι))} (f : N1 ⟶ N2) {e : q1 k F0 _}
   (x : qB (k := k) e N1), qB (k := k) e N2 :=
  fun {_ _} f {e} x ↦ ⟨f x.1, (f.hom.map_smul e x.1).symm.trans (cga f x.2)⟩
 let B := q1 k F0 (tQ k F1 F0 ι)
 { obj := fun N ↦ @of (q1 k F1 F0) _ (qB (k := k) (⟨1, 0, 0, 0, 0, 0⟩ : B) N × qB (k := k) (⟨0, 1,
   0, 0, 0, 0⟩ : B) N × qB (k := k) (⟨0, 1, 0, 0, 0, 0⟩ : B) N) _ (m N)
   map := fun {N1 N2} f ↦ by
    let _ := m N1; let _ := m N2
    exact ofHom
     { toFun := fun p ↦ (hi f p.1, hi f p.2.1, hi f p.2.2)
       map_add' := fun _ _ ↦ pex (sex (map_add f.hom _ _))
        (pex (sex (map_add f.hom _ _)) (sex (map_add f.hom _ _)))
       map_smul' := fun a p ↦ pex (sex (by
         change f (_ • p.1.1 + _ • p.2.1.1 + _ • p.2.2.1) = _
         simp only [map_add, hk, f.hom.map_smul]; rfl))
        (pex (sex (by change f (_ • _ + _ • _) = _; simp only [map_add, hk]; rfl))
         (sex (hk f a.f3 p.2.2.1))) }
   map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }

private lemma qbO {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
  qar (qaH ι) ∧ qar (qa7 ι) ∧
  qG (qaH ι) ∧ qG (qa7 ι) := by
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
 have r : ∀ {J : Type u} [DqE J] {β γ : J → Type u} [∀ i, ACG (β i)] [∀ i, ACG (γ i)] (i j : J)
   (a : β i) (g : ∀ l, β l → γ l), (∀ l, g l 0 = 0) →
   (DFinsupp.single (β := γ) i (g i a)) j = g j ((DFinsupp.single (β := β) i a) j) := by
  intro _ _ _ _ _ _ i j _ g hg; rcases eq_or_ne i j with rfl | h
  · simp only [single_eq_same]
  · simp only [single_eq_of_ne h.symm, hg]
 let t : ∀ {J : Type u} [DqE J] {N : J → MCat (q1 k F0 (tQ k F1 F0 ι))} {e : q1 k F0 _}
   (q : qB (k := k) e (of _ (Π₀ i, ↥(N i)))), Π₀ j, ↥(qB (k := k) e (N j)) :=
  fun {J} _ {N} {_} q ↦ ⟨fun j ↦ ⟨q.1 j, cga (fun w : Π₀ i, ↥(N i) ↦ w j) q.2⟩, Trunc.map
   (fun s ↦ ⟨s.1, fun j ↦ (s.2 j).imp_right sex⟩) q.1.2⟩
 refine ⟨fun f g hex x hx ↦ by
   obtain ⟨y, hy⟩ := qac (k := k) _ (qaB (qp ι) _).2.2 f g hex x (cga Subtype.val hx)
   exact ⟨y, sex hy⟩,
  fun f g hex p hp ↦
   let ⟨y1, h1⟩ := qac (k := k) _ (qaB (qp ι) _).1 f g hex p.1 (cga (·.1.1) hp)
   let ⟨y2, h2⟩ := qac (k := k) _ (qaB (qp ι) _).2.1 f g hex p.2.1 (cga (·.2.1.1) hp)
   let ⟨y3, h3⟩ := qac (k := k) _ (qaB (qp ι) _).2.1 f g hex p.2.2 (cga (·.2.2.1) hp)
   ⟨(y1, y2, y3), pex (sex h1) (pex (sex h2) (sex h3))⟩,
  fun {J} _ N ↦ ?_, fun {J} _ N ↦ ?_⟩
 · let G1 := qaH ι
   let L : (Π₀ i, ↥(G1.obj (N i))) →+ ↥(G1.obj (of _ (Π₀ i, ↥(N i)))) := DFinsupp.sumAddHom
    fun i ↦ (G1.map (ofHom (DFinsupp.lsingle (R := q1 k F0 (tQ k F1 F0 ι)) (M :=
      fun l ↦ ↥(N l)) i))).hom.toAddMonoidHom
   have hv : ∀ v j, (L v).1 j = (v j).1 := fun v j ↦ @dId J (fun i ↦ ↥(G1.obj (N i))) _ _
    (fun z ↦ (L z).1 j = (z j).1) v rfl
     fun i x w _ _ ih ↦ by
      rw [L.map_add, sumAddHom_single]; exact ca2 (· + ·)
       (r (β := fun l ↦ ↥(G1.obj (N l))) i j x (fun _ z ↦ z.1) fun _ ↦ rfl) ih
   exact ⟨fun u v h ↦ dfe fun j ↦ sex ((hv u j).symm.trans
     ((cga (fun q ↦ q.1 j) h).trans (hv v j))),
    fun q ↦ ⟨t q, sex (dfe fun j ↦ hv _ j)⟩⟩
 · let G0 := qa7 ι
   let L : (Π₀ i, ↥(G0.obj (N i))) →+ ↥(G0.obj (of _ (Π₀ i, ↥(N i)))) := DFinsupp.sumAddHom
    fun i ↦ (G0.map (ofHom (DFinsupp.lsingle (R := q1 k F0 (tQ k F1 F0 ι)) (M :=
      fun l ↦ ↥(N l)) i))).hom.toAddMonoidHom
   have hv : ∀ v j, ((L v).1.1 j, (L v).2.1.1 j, (L v).2.2.1 j) =
     ((v j).1.1, (v j).2.1.1, (v j).2.2.1) := fun v j ↦
    @dId J (fun i ↦ ↥(G0.obj (N i))) _ _
     (fun z ↦ ((L z).1.1 j, (L z).2.1.1 j, (L z).2.2.1 j) = ((z j).1.1, (z j).2.1.1, (z j).2.2.1))
     v rfl fun i p w _ _ ih ↦ by
      rw [L.map_add, sumAddHom_single]
      exact pex (ca2 (· + ·) (r (β := fun l ↦ ↥(G0.obj (N l))) i j p (fun _ z ↦ z.1.1)
        fun _ ↦ rfl) (cga Prod.fst ih))
       (pex (ca2 (· + ·) (r (β := fun l ↦ ↥(G0.obj (N l))) i j p (fun _ z ↦ z.2.1.1)
         fun _ ↦ rfl) (cga (·.2.1) ih))
        (ca2 (· + ·) (r (β := fun l ↦ ↥(G0.obj (N l))) i j p (fun _ z ↦ z.2.2.1)
         fun _ ↦ rfl) (cga (·.2.2) ih)))
   refine ⟨fun u v h ↦ dfe fun j ↦ ?_, fun q ↦ ?_⟩
   · have hj := (hv u j).symm.trans ((cga (fun q : ↥(G0.obj (.of _ (Π₀ l, ↥(N l)))) ↦ (q.1.1 j,
     q.2.1.1 j, q.2.2.1 j)) h).trans (hv v j))
     exact pex (sex (cga Prod.fst hj)) (pex (sex (cga (·.2.1) hj)) (sex (cga (·.2.2) hj)))
   · let z : Π₀ j, ↥(G0.obj (N j)) := (t q.1).zipWith (fun _ a bc ↦ (a, bc)) (fun _ ↦ rfl)
      ((t q.2.1).zipWith (fun _ b c ↦ (b, c)) (fun _ ↦ rfl) (t q.2.2))
     exact ⟨z, pex (sex (dfe fun j ↦ cga Prod.fst (hv z j)))
      (pex (sex (dfe fun j ↦ cga (·.2.1) (hv z j))) (sex (dfe fun j ↦ cga (·.2.2) (hv z j))))⟩

private noncomputable def qaU {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] (ι : F1 →ₗ[k] F0) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
  qaH ι ⟶ qa7 ι := by
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
 let B := q1 k F0 (tQ k F1 F0 ι); let y : B := ⟨0, 0, 0, 0, 0, 1⟩
 have w : ∀ u, (⟨0, 0, 0, ι u, 0, 0⟩ : B) * y = 0 := fun u ↦ qc (zero_mul 0) (zero_mul 0)
  (zero_mul 0) (by change (0 : k) • 0 + (0 : k) • _ = 0; rw [zero_smul, zero_smul, add_zero])
   (by change (0 : k) • (0 : tQ k F1 F0 ι) + (1 : k) • qp ι (ι u) + (0 : k) • 0 = 0; simp)
   (by change 0 * 1 + 0 * 0 = 0; ring)
 let m1 : ∀ N, Module (q1 k F1 F0) (qB (k := k) (⟨0, 0, 1, 0, 0, 0⟩ : B) N) := fun _ ↦
  Module.compHom _ ({ toFun := q1.f2, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
                      map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : q1 k F1 F0 →+* k)
 exact
  { app := fun N ↦ by
     let _ := m1 N; let _ := qaT ι N
     exact ofHom
      { toFun := fun z ↦ (0, ⟨y • z.1, by
         change (⟨0, 1, 0, 0, 0, 0⟩ : B) • _ = _; rw [← mul_smul, (qaB (qp ι) y).2.1]⟩, 0)
        map_add' := fun _ _ ↦ pex (add_zero 0).symm
         (pex (sex (smul_add y _ _)) (add_zero 0).symm)
        map_smul' := fun a z ↦ pex (sex (by
          change (0 : ↥N) = _ • 0 + _ • (y • z.1) + _ • 0; rw [← mul_smul, w]; simp))
         (pex (sex (by
           change y • (a.f2 • z.1) = a.f2 • _ + a.f6 • 0
           rw [(tBC _ _ _).1, (tBC _ _ _).2, smul_zero, add_zero]))
          (sex (smul_zero a.f3).symm)) }
    naturality := fun _ _ f ↦ mhx (lme fun z ↦ pex (sex (map_zero f.hom).symm)
      (pex (sex (map_smul f.hom y z.1).symm) (sex (map_zero f.hom).symm))) }

private lemma qbD {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
  let MB := of (q1 k F0 (tQ k F1 F0 ι)) (q1 k F0 (tQ k F1 F0 ι))
  let MT := @of (q1 k F1 F0) _ (tTy k F1 F0 ι) _ (tMT ι)
  ∃ πTB : (qa7 ι).obj MB ⟶ MT, (∀ p : (qa7 ι).obj MB, πTB p =
    (p.1.1.f1, (p.1.1.f4, p.2.1.1.f2, p.2.2.1.f2), (p.1.1.f5, p.2.2.1.f6))) ∧
   Injective ((qaU ι).app MB) ∧ Surjective πTB ∧
   (∀ p, πTB p = 0 ↔ ∃ z, (qaU ι).app MB z = p) := by
 let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tBA ι
 let B := q1 k F0 (tQ k F1 F0 ι); let MB := of B B
 let MT := @of (q1 k F1 F0) _ (tTy k F1 F0 ι) _ (tMT ι); let hE := qaB (qp ι)
 refine ⟨by
  let _ := qaT ι MB; let _ := tMT ι
  exact ofHom
   { toFun := fun p ↦ (p.1.1.f1, (p.1.1.f4, p.2.1.1.f2, p.2.2.1.f2), (p.1.1.f5, p.2.2.1.f6))
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun a p ↦ pex
      (by change a.f1 * p.1.1.f1 + 0 * p.2.1.1.f1 + 0 * p.2.2.1.f1 = a.f1 * p.1.1.f1; ring)
      (pex (pex (by change (a.f1 • p.1.1.f4 + p.1.1.f2 • (0 : F0)) +
                     ((0 : k) • p.2.1.1.f4 + p.2.1.1.f2 • ι a.f4) + ((0 : k) • p.2.2.1.f4 +
                       p.2.2.1.f2 • a.f5) =
                     a.f1 • p.1.1.f4 + p.2.1.1.f2 • ι a.f4 + p.2.2.1.f2 • a.f5; simp) rfl)
                     (pex (by change (a.f1 • p.1.1.f5 + p.1.1.f6 • qp ι 0 + p.1.1.f3 • 0) +
                               ((0 : k) • p.2.1.1.f5 + p.2.1.1.f6 • qp ι (ι a.f4) +
                                 p.2.1.1.f3 • 0) +
                               ((0 : k) • p.2.2.1.f5 + p.2.2.1.f6 • qp ι a.f5 + p.2.2.1.f3 • 0) =
                               a.f1 • p.1.1.f5 + p.2.2.1.f6 • qp ι a.f5; rw [qbT]; simp)
                               (by change a.f3 * p.2.2.1.f6 + 0 * p.2.2.1.f3 = a.f3 * p.2.2.1.f6;
                                    ring))) },
  fun _ ↦ rfl, fun z1 z2 h ↦ sex <| ((z1.2 : (⟨0, 0, 1, 0, 0,
    0⟩ : B) * z1.1 = z1.1).symm.trans (hE z1.1).2.2).trans <| by
   have c : (0 : k) * z1.1.f6 + 1 * z1.1.f3 = 0 * z2.1.f6 + 1 * z2.1.f3 := cga
    (fun q : ↥((qa7 ι).obj MB) ↦ q.2.1.1.f6) h
   have hc : z1.1.f3 = z2.1.f3 := by simpa using c
   exact hc ▸ ((z2.2 : (⟨0, 0, 1, 0, 0, 0⟩ : B) * z2.1 = z2.1).symm.trans (hE z2.1).2.2).symm,
  fun t ↦ ⟨(⟨⟨t.1, 0, 0, t.2.1.1, t.2.2.1, 0⟩, (hE _).1⟩, ⟨⟨0, t.2.1.2.1, 0, 0, 0, 0⟩, (hE _).2.1⟩,
   ⟨⟨0, t.2.1.2.2, 0, 0, 0, t.2.2.2⟩, (hE _).2.1⟩), rfl⟩,
  fun p ↦ ⟨fun hp ↦ ⟨⟨⟨0, 0, p.2.1.1.f6, 0, 0, 0⟩, (hE _).2.2⟩, by
   have h2 : ∀ y : qB (k := k) (⟨0, 1, 0, 0, 0, 0⟩ : B) MB, y.1.f2 = 0 → y.1 =
     ⟨0, 0, 0, 0, 0, y.1.f6⟩ := fun y hy ↦
    ((y.2 : (⟨0, 1, 0, 0, 0, 0⟩ : B) * y.1 = y.1).symm.trans (hE y.1).2.1).trans (by rw [hy])
   have h1 : p.1.1 = 0 := ((p.1.2 : (⟨1, 0, 0, 0, 0, 0⟩ : B) * p.1.1 = p.1.1).symm.trans
    (hE p.1.1).1).trans <| qc (cga Prod.fst hp) rfl rfl
     (cga (fun t : tTy k F1 F0 ι ↦ t.2.1.1) hp)
     (cga (fun t : tTy k F1 F0 ι ↦ t.2.2.1) hp) rfl
   refine pex (sex h1.symm) (pex (sex ?_) (sex ?_))
   · exact (qc (zero_mul 0) (zero_mul 0) (zero_mul _)
      (by change (0 : k) • (0 : F0) + (0 : k) • 0 = 0; simp)
      (by change (0 : k) • (0 : tQ k F1 F0 ι) + (0 : k) • qp ι 0 + _ • 0 = 0; simp)
      (by change 0 * 0 + 1 * _ = _; ring)).trans
      (h2 p.2.1 (cga (fun t : tTy k F1 F0 ι ↦ t.2.1.2.1) hp)).symm
   · exact ((h2 p.2.2 (cga (fun t : tTy k F1 F0 ι ↦ t.2.1.2.2) hp)).trans
      (@qc k F0 (tQ k F1 F0 ι) ⟨0, 0, 0, 0, 0,
        p.2.2.1.f6⟩ (0 : B) rfl rfl rfl rfl rfl (cga (fun t : tTy k F1 F0 ι ↦ t.2.2.2) hp))).symm⟩,
   by rintro ⟨_, rfl⟩; exact pex rfl (pex (pex rfl (pex (zero_mul _) rfl)) (pex rfl rfl))⟩⟩

private lemma qbE {A B : Type u} [Ring A] [Ring B] [HDC A] [HDC B]
  {G1 G0 : MCat B ⥤ MCat A} [G1.Additive] [G0.Additive] (δ : G1 ⟶ G0)
  (ΨD : DCat B ⥤ DCat A)
  (z : Q ⋙ ΨD ≅ q5 δ ⋙ Q) {MB : MCat B} {MT : MCat A}
  (πTB : G0.obj MB ⟶ MT) (qPsi : (q5 δ).obj (q7 MB 0) ⟶ q7 MT 0) [IsIso (Q.map qPsi)]
  (v : ∀ (φ : MB ⟶ MB) (ψ : MT ⟶ MT), G0.map φ ≫ πTB = πTB ≫ ψ → (q5 δ).map
   ((single _ (.up ℤ) 0).map φ) ≫ qPsi = qPsi ≫ (single _ (.up ℤ) 0).map ψ)
  (φ : MB ⟶ MB) (ψ : MT ⟶ MT) (s : G0.map φ ≫ πTB = πTB ≫ ψ) :
  let y := ΨD.mapIso ((singleFunctorIsoCompQ _ 0).app MB) ≪≫ z.app (q7 MB 0) ≪≫ asIso
   (Q.map qPsi) ≪≫ ((singleFunctorIsoCompQ _ 0).app MT).symm
  y.inv ≫ ΨD.map ((sFun B 0).map φ) ≫ y.hom = (sFun A 0).map ψ := by
 intro y; let t := (sIso B 0).app MB; let w := (sIso A 0).app MT
 apply (cEp y.hom).mp; apply (cMn w.hom).mp
 have o := (ΨD.map_comp _ _).symm.trans ((cga ΨD.map
  ((sIso B 0).hom.naturality φ)).trans (ΨD.map_comp _ _))
 have hF := z.hom.naturality ((single _ (.up ℤ) 0).map φ)
 have hC := (Q.map_comp _ _).symm.trans ((cga Q.map (v φ ψ s)).trans (Q.map_comp _ _))
 have n : w.inv ≫ (singleFunctor _ 0).map ψ ≫ w.hom = Q.map ((single _ (.up ℤ) 0).map ψ) :=
  ((w.inv_hom_id_assoc _).symm.trans (cga (w.inv ≫ ·) ((sIso A 0).hom.naturality ψ).symm)).symm
 have m : y.hom ≫ w.hom = ΨD.map t.hom ≫ z.hom.app (q7 MB 0) ≫ Q.map qPsi :=
  (assoc (ΨD.map t.hom) _ _).trans (cga _ ((assoc (z.hom.app _) _ _).trans
   (cga _ ((assoc (Q.map qPsi) _ _).trans ((cga _ w.inv_hom_id).trans (comp_id _))))))
 have p : (y.hom ≫ y.inv ≫ ΨD.map ((singleFunctor _ 0).map φ) ≫ y.hom) ≫ w.hom = ΨD.map
   ((singleFunctor _ 0).map φ) ≫ ΨD.map t.hom ≫ z.hom.app (q7 MB 0) ≫ Q.map qPsi :=
  (cga (· ≫
    w.hom) (y.hom_inv_id_assoc _)).trans ((assoc _ _ _).trans (cga (ΨD.map ((singleFunctor _ 0).map
      φ) ≫ ·) m))
 have r : (y.hom ≫ (singleFunctor _ 0).map ψ) ≫ w.hom = ΨD.map t.hom ≫ z.hom.app (q7 MB 0) ≫ Q.map
   qPsi ≫ Q.map ((single _ (.up ℤ) 0).map ψ) :=
  (assoc y.hom _ _).trans ((assoc (ΨD.map t.hom) _ _).trans (cga _
   ((assoc (z.hom.app _) _ _).trans (cga _ ((assoc (Q.map qPsi) _ _).trans (cga _ n))))))
 exact (p.trans (((assoc _ _ _).symm.trans (cga (· ≫ _) o)).trans
  ((assoc _ _ _).trans (cga (ΨD.map t.hom ≫ ·) (((assoc _ _ _).symm.trans (cga (· ≫ _) hF)).trans
    ((assoc _ _ _).trans (cga (z.hom.app _ ≫ ·) hC))))))).trans r.symm

private lemma qc1 {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) (hι : Injective ι) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := tMT ι
  ∀ [HasDerivedCategory (MCat (q1 k F1 F0))]
   (θ : q1 k F0 (tQ k F1 F0 ι) → (tTy k F1 F0 ι →ₗ[q1 k F1 F0] tTy k F1 F0 ι)),
   (∀ b t, θ b t = qcg ι b t) →
   ∀ (P : ObjP (DerivedCategory (MCat (q1 k F1 F0)))), P.IsTriangulated →
    (∀ {X Y}, (X ≅ Y) → P X → P Y) →
    (∀ e, e * e = e → ∀ (M : MCat (q1 k F1 F0)) (iA : M ⟶ of _ (tTy k F1 F0 ι))
     (rA : of _ (tTy k F1 F0 ι) ⟶ M), iA ≫ rA = 𝟙 M → rA ≫ iA = ofHom (θ e) →
     P ((singleFunctor _ 0).obj M)) →
    P ((singleFunctor _ 0).obj (of _ (q1 k F1 F0))) := by
 intro _ _ _ _ θ hθ P _ hPi hPs
 let A := q1 k F1 F0; let _ := tM1 ι; let _ := tM2 ι; let _ := qU ι; let _ := qbU ι
 let S0 := singleFunctor (MCat (q1 k F1 F0)) 0; let hE := qaB (qp ι)
 obtain ⟨ν, ρ, _, hν, hρ, hνρ⟩ := qcd ι hι
 have h1 := hPs ⟨1, 0, 0, 0, 0, 0⟩ (hE _).1 (.of A k) (ofHom (.inl A _ _)) (ofHom (.fst A _ _))
  rfl (mhx (lme fun t ↦ (by
   refine Eq.trans ?_ (hθ _ t).symm; exact pex (mul_one _).symm (pex
    (pex (by
      change 0 = t.1 • (0 : F0) + (0 : k) • _; simp) (pex (mul_zero _).symm (mul_zero _).symm))
    (pex (by change 0 = t.1 • (0 : tQ k F1 F0 ι) + (0 : k) • _ + (0 : k) • _; simp)
     (by change (0 : k) = _ * 0 + _ * 0; ring))))))
 have h3 := hPs ⟨0, 1, 0, 0, 0, 0⟩ (hE _).2.1 (.of A (F0 × k × k))
  (ofHom ((LinearMap.inr A _ _).comp (.inl A _ _)))
  (ofHom ((LinearMap.fst A _ _).comp (.snd A _ _))) rfl (mhx (lme fun t ↦ (by
   refine Eq.trans ?_ (hθ _ t).symm; exact pex (mul_zero _).symm (pex
    (pex (by
      change t.2.1.1 = t.1 • (0 : F0) + (1 : k) • t.2.1.1
      simp) (pex (mul_one _).symm (mul_one _).symm))
    (pex (by change 0 = t.1 • (0 : tQ k F1 F0 ι) + (0 : k) • _ + (0 : k) • _; simp)
     (by change (0 : k) = _ * 0 + _ * 0; ring))))))
 have v := hPs ⟨0, 0, 1, 0, 0, 0⟩ (hE _).2.2 (.of A (tQ k F1 F0 ι × k))
  (ofHom ((LinearMap.inr A _ _).comp (.inr A _ _)))
  (ofHom ((LinearMap.snd A _ _).comp (.snd A _ _))) rfl (mhx (lme fun t ↦ (by
   refine Eq.trans ?_ (hθ _ t).symm; exact pex (mul_zero _).symm (pex
    (pex (by
      change 0 = t.1 • (0 : F0) + (0 : k) • _; simp) (pex (mul_zero _).symm (mul_zero _).symm))
    (pex (by
      change t.2.2.1 = t.1 • (0 : tQ k F1 F0 ι) + (0 : k) • qp ι t.2.1.1 + (1 : k) • t.2.2.1; simp)
     (by change t.2.2.2 = t.2.1.2.2 * 0 + t.2.2.2 * 1; ring))))))
 have z : ∀ {X1 X2 X3 : MCat A} (f : X1 ⟶ X2) (g : X2 ⟶ X3), Injective f → Surjective g → range
   f.hom = ker g.hom →
   (P (S0.obj X2) → P (S0.obj X3) → P (S0.obj X1)) ∧
   (P (S0.obj X1) → P (S0.obj X3) → P (S0.obj X2)) := fun f g hi hs hex ↦ by
  have hS : (ShortComplex.mk f g (mhx (lme fun u ↦
    show g (f u) = 0 from mem_ker.mp (hex ▸ mRS f.hom u)))).ShortExact :=
   { mono_f := (mmi f).mpr hi
     epi_g := (ModuleCat.epi_iff_surjective g).mpr hs
     exact := (qbs _).mpr fun x hx ↦ (SetLike.ext_iff.mp hex x).mpr hx }
  have hT := hS.singleTriangle_distinguished
  exact ⟨fun h2 h3 ↦ let ⟨Z, hZ, ⟨e⟩⟩ := P.ext_of_isTriangulatedClosed₁' _ hT h2 h3; hPi e.symm hZ,
   fun h1 h3 ↦ let ⟨Z, hZ, ⟨e⟩⟩ := P.ext_of_isTriangulatedClosed₂' _ hT h1 h3; hPi e.symm hZ⟩
 have h2 := (z (ofHom ν) (ofHom ρ) hν hρ hνρ).1 h3 v
 have w : ∀ {X Y : Type u} [ACG X] [Module A X] [ACG Y] [Module A Y], P (S0.obj (.of A X)) → P
   (S0.obj (.of A Y)) → P (S0.obj (.of A (X × Y))) :=
  fun {X Y} _ _ _ _ hX hY ↦
  (z (ofHom (.inl A X Y)) (ofHom (.snd A X Y)) (fun _ _ h ↦ cga Prod.fst h)
   (fun y ↦ ⟨(0, y), rfl⟩)
   (lAs (by rintro _ ⟨_, rfl⟩; rfl) fun p hp ↦ ⟨p.1, pex rfl (Eq.symm hp)⟩)).2 hX hY
 exact hPi (S0.mapIso (qck ι).toModuleIso.symm) (w h1 (w h2 h3))

private lemma qbF {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) (hι : Injective ι) :
  let _ := q3 k F1 F0 ι; let _ := tBR ι; let _ := qH k F1 F0 ι; let _ := tBA ι
  DerivedEquivalent k (q1 k F1 F0) (q1 k F0 (tQ k F1 F0 ι)) := by
 intro rA rB aA aB hdA hdB
 let _ := rA; let _ := rB; let _ := aA; let _ := aB; let _ := hdA; let _ := hdB
 obtain ⟨t, θ, hθf, o⟩ := qbn ι hι; let G1 := qaH ι; let G0 := qa7 ι; let δ := qaU ι
 have m : G1.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩; have l : G0.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
 have j : G1.Linear k := ⟨fun {_ _ _ _} ↦ rfl⟩
 have g : G0.Linear k := ⟨fun {_ _} f c ↦ mhx (lme fun p ↦ pex (sex (by
    change c • f p.1.1 = c • f p.1.1 + (⟨0, 0, 0, ι 0, 0, 0⟩ : q1 k F0 _) • _ + (0 : q1 k F0 _) • _
    rw [map_zero]; change _ = _ + (0 : q1 k F0 _) • _ + _; simp))
   (pex (sex (by change c • f p.2.1.1 = c • f p.2.1.1 + (0 : k) • _; simp)) rfl))⟩
 obtain ⟨h1e, h0e, h1c, h0c⟩ := qbO ι
 obtain ⟨ΨD, n, w, v, z⟩ := @qaX k _ _ _ rA rB aA aB hdA hdB G1 G0 m l j g δ h1e h0e
 let _ := n; have _ := v; have _ := z; let _ := tMT ι; let _ := t
 let MT := of (q1 k F1 F0) (tTy k F1 F0 ι)
 let MB := of (q1 k F0 (tQ k F1 F0 ι)) (q1 k F0 (tQ k F1 F0 ι))
 obtain ⟨πTB, hπf, hδi, hπs, hπe⟩ := qbD ι
 obtain ⟨qP, d, hqC⟩ := qaR δ MB MT πTB hδi hπs hπe; have _ := d; obtain ⟨hpd, r, _⟩ := o
 exact @qaS k _ _ _ rA rB aA aB hdA hdB G1 G0 m l δ h1c h0c ΨD n v z w.symm _ _ (tMT ι) _ t hpd r θ
  (ΨD.mapIso ((singleFunctorIsoCompQ _ 0).app MB) ≪≫ w.app (q7 MB 0) ≪≫ asIso (Q.map qP) ≪≫
   ((singleFunctorIsoCompQ _ 0).app MT).symm)
  (fun b ↦ qbE (A := q1 k F1 F0) (B := q1 k F0 (tQ k F1 F0 ι)) δ ΨD w πTB qP hqC (ofHom
    { toFun := (· * b), map_add' := fun x y ↦ add_mul x y b,
      map_smul' := fun a x ↦ mul_assoc a x b }) (ofHom (θ b))
   (mhx (lme fun p ↦ by
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply, hom_ofHom, LinearMap.coe_mk,
     AddHom.coe_mk]; rw [hπf, hπf, hθf]; exact pex rfl (pex (pex rfl (pex rfl rfl)) (pex rfl
       rfl)))))
  (qc1 ι hι (fun b ↦ θ b) hθf)

private lemma qb5 {k F1 F0 : Type u} [CRg k] [ACG F1] [Module k F1] [ACG F0] [Module k F0]
  (ι : F1 →ₗ[k] F0) (hι : Injective ι) :
  ∃ (A : Type u) (rA : Ring A) (aA : @Algebra k A _ rA.toSemiring) (B : Type u) (rB : Ring B)
   (aB : @Algebra k B _ rB.toSemiring),
   (let _ := rA; let _ := aA; Flat k F1 → Flat k F0 → Flat k A) ∧
   (let _ := rB; let _ := aB; Flat k B → Flat k (F0 ⧸ range ι)) ∧
   (let _ := rA; let _ := aA; let _ := rB; let _ := aB; MFn k F1 → MFn k F0 → MFn k A ∧ MFn k
    B) ∧
   (let _ := rA; let _ := aA; let _ := rB; let _ := aB; DerivedEquivalent k A B) ∧
   (let _ := rA; let _ := aA; let _ := rB; let _ := aB; ∀ [HDC A], ∃ (T : Type u) (_ : ACG T)
    (_ : Module A T) (_ : Module k T) (_ : @IST k A T _ _ _), IsOneTiltingModule A T ∧ NEm
      (B ≃ₗ[k] (T →ₗ[A] T))) := by
 obtain ⟨y, θ, _, z⟩ := qbn ι hι
 exact ⟨_, q3 k F1 F0 ι, qH k F1 F0 ι, _, tBR ι, tBA ι, (qR ι).1, (qR (qp ι)).2.1,
  fun h1 h0 ↦ ⟨(qR ι).2.2 h1 h0, (qR (qp ι)).2.2 h0
   (by have _ := h0; exact .of_surjective (qp ι) (mkS _))⟩,
  qbF ι hι, fun [_] ↦ ⟨_, inferInstance, _, inferInstance, y, z, ⟨θ⟩⟩⟩

theorem exists_derivedEquivalent_not_flat_of_hasFlatDimOne {k : Type u} [CommRing k]
    {M : Type u} [AddCommGroup M] [Module k M] (hM : HasFlatDimOne k M) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A)
      (B : Type u) (_ : Ring B) (_ : Algebra k B),
      Module.Flat k A ∧ ¬ Module.Flat k B ∧
      DerivedEquivalent k A B ∧ BoundedDerivedEquivalent k A B := by
 obtain ⟨y, F1, g1, m1, F0, g0, m0, ι, π, r, p, hι, hπ, s⟩ := hM
 let _ := g1; let _ := m1; let _ := g0; let _ := m0
 have z : ¬ Flat k (F0 ⧸ range ι) := fun hQ ↦ by
  have _ := hQ
  let e : (F0 ⧸ range ι) ≃ₗ[k] M := (Submodule.quotEquivOfEq _ _ s).trans
   (LinearMap.quotKerEquivOfSurjective π hπ)
  exact y (Flat.of_linearEquiv e.symm)
 obtain ⟨A, rA, aA, B, rB, aB, v, w, _, t, _⟩ := qb5 ι hι
 let _ := rA; let _ := aA; let _ := rB; let _ := aB
 exact ⟨A, rA, aA, B, rB, aB, v r p, fun hB ↦ z (w hB), t, qbc A B t⟩

theorem flat_derived_invariant_tfae (k : Type u) [CommRing k] :
    List.TFAE
      [IsFlatDerivedInvariant k,
       IsBoundedFlatDerivedInvariant k,
       IsTiltingComplexDerivedInvariant k,
       IsOneTiltingDerivedInvariant k,
       HasFinitisticFlatDimZero k,
       ∀ (M : Type u) [AddCommGroup M] [Module k M], ¬ HasFlatDimOne k M,
       ∀ (F₁ : Type u) [AddCommGroup F₁] [Module k F₁]
         (F₀ : Type u) [AddCommGroup F₀] [Module k F₀]
         [Module.Flat k F₁] [Module.Flat k F₀] (ι : F₁ →ₗ[k] F₀),
         Injective ι → Module.Flat k (F₀ ⧸ LinearMap.range ι)] := by
 have c : FDI k → FFD k := fun v ↦ (qaY k).mpr (fun M _ _ hM ↦ by
   obtain ⟨A, rA, aA, B, rB, aB, hA, hB, z, _⟩ :=
    exists_derivedEquivalent_not_flat_of_hasFlatDimOne hM
   let _ := rA; let _ := aA; let _ := rB; let _ := aB
   exact hB (v A B hA z))
 have g : FFD k → IsBoundedFlatDerivedInvariant k :=
  fun hffd A _ _ B _ _ hA hBE ↦ hffd B (qc0 A B hA hBE)
 have d : IsBoundedFlatDerivedInvariant k → FDI k := fun hbinv A _ _ B _ _ hA z ↦ hbinv A B hA
   (qbc A B z)
 have i : FFD k → IsTiltingComplexDerivedInvariant k := fun hffd A _ _ B _ _ _ T a b hA hT hB ↦
   hffd B ⟨(b - a).toNat, tiltingComplex_hasFlatDimLE A B T a b hA hT hB⟩
 have e : IsTiltingComplexDerivedInvariant k → FDI k := fun htinv A _ _ B _ _ hA z ↦ by
   let _ : HDC A := HasDerivedCategory.standard (MCat A)
   let _ : HDC B := HasDerivedCategory.standard (MCat B)
   obtain ⟨T, a, b, hT, hB⟩ := derivedEquivalent_exists_tiltingComplex A B z
   exact htinv A B T a b hA hT hB
 have j : FFD k → IsOneTiltingDerivedInvariant k := fun hffd A _ _ B _ _ _ T _ _ _ _ hA hT ⟨eB⟩ ↦
   hffd B ⟨1, qau A B T hA hT eB⟩
 have f : IsOneTiltingDerivedInvariant k → ∀ (F₁ : Type u) [ACG F₁] [Module k F₁] (F₀ : Type u)
    [ACG F₀] [Module k F₀]
    [Flat k F₁] [Flat k F₀] (ι : F₁ →ₗ[k] F₀),
    Injective ι → Flat k (F₀ ⧸ range ι) :=
  fun h1t F₁ _ _ F₀ _ _ hF1 hF0 ι hι ↦ by
   obtain ⟨A, rA, aA, B, rB, aB, t, w, _, _, hT⟩ := qb5 ι hι
   let _ := rA; let _ := aA; let _ := rB; let _ := aB
   let _ : HDC A := HasDerivedCategory.standard (MCat A); obtain ⟨T, gT, r, s, p, y, o⟩ := hT
   let _ := gT; let _ := r; let _ := s; let _ := p; exact w (h1t A B T (t hF1 hF0) y o)
 have n : (∀ (F₁ : Type u) [ACG F₁] [Module k F₁] (F₀ : Type u) [ACG F₀] [Module k F₀] [Flat k F₁]
    [Flat k F₀] (ι : F₁ →ₗ[k] F₀),
    Injective ι → Flat k (F₀ ⧸ range ι)) →
   FFD k := fun h ↦
  (qV k).mpr (fun F₁ _ _ F₀ _ _ ι h1 h0 hι ↦ @h F₁ _ _ F₀ _ _ h1 h0 ι hι)
 have l := (qaY k).mp; have m := (qaY k).mpr
 tfae_have 1 → 5 := c
 tfae_have 5 → 2 := g
 tfae_have 2 → 1 := d
 tfae_have 5 → 3 := i
 tfae_have 3 → 1 := e
 tfae_have 5 → 4 := j
 tfae_have 4 → 7 := f
 tfae_have 7 → 5 := n
 tfae_have 5 → 6 := l
 tfae_have 6 → 5 := m
 tfae_finish

private lemma qaI (k : Type u) [CRg k] : FDI k ↔ ∀ (F1 : Type u) [ACG F1] [Module k F1]
    (F0 : Type u) [ACG F0] [Module k F0]
    [Flat k F1] [Flat k F0] (ι : F1 →ₗ[k] F0),
    Injective ι → Flat k (F0 ⧸ range ι) :=
 (flat_derived_invariant_tfae k).out 0 6

private lemma qz {R : Type u} [CRg R] {r : R} (hr : r ∈ nonZeroDivisors R) : Injective
  (toSpanSingleton R R r) :=
 fun a b h ↦ sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hr).2 (a - b)
  (by rw [sub_mul]; exact sub_eq_zero.mpr (by simpa [mul_comm] using h)))

private lemma qq {R : Type u} [CRg R] (r : R) : span ({r} : Set R) = range (toSpanSingleton R R r)
  :=
 Ideal.ext fun x ↦ by simp [mem_span_singleton, dvd_iff_exists_eq_mul_left, eq_comm]

private lemma qaJ {R : Type u} [CRg R]
  {r : R} (hr : r ∈ nonZeroDivisors R) (hu : ¬ IsUnit r) :
  ¬ Flat R (R ⧸ span ({r} : Set R)) := fun w ↦ by
 have _ := w; let I := span ({r} : Set R)
 have z := rTensor_preserves_injective_linearMap (M := R ⧸ I) I.subtype I.injective_subtype
 have h0 : I.subtype.rTensor (R ⧸ I)
   ((⟨r, Ideal.subset_span rfl⟩ : I) ⊗ₜ[R] Ideal.Quotient.mk I 1) = 0 := by
  change r ⊗ₜ[R] Ideal.Quotient.mk I 1 = 0
  have y : Ideal.Quotient.mk I r = 0 := eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [show r = r • (1 : R) by simp, TensorProduct.smul_tmul,
   show r • Ideal.Quotient.mk I 1 = Ideal.Quotient.mk I r by simp [Algebra.smul_def],
   y, TensorProduct.tmul_zero]
 have ht := z (h0.trans (map_zero _).symm)
 let f0 := LinearEquiv.ofInjective (toSpanSingleton R R r) (qz hr)
 let eI : I ≃ₗ[R] R := (LinearEquiv.ofEq I _ (qq r)).trans f0.symm
 have v : eI ⟨r, Ideal.subset_span rfl⟩ = 1 := f0.injective <| sex <| by
  have h1 : (f0 (eI ⟨r, Ideal.subset_span rfl⟩)).1 = r := cga Subtype.val
   (f0.apply_symm_apply ((LinearEquiv.ofEq I _ (qq r)) ⟨r, Ideal.subset_span rfl⟩))
  exact h1.trans (one_mul r).symm
 let φ : TPr R I (R ⧸ I) →ₗ[R] R ⧸ I := TensorProduct.lift
  { toFun := fun x ↦ eI x • LinearMap.id
    map_add' := fun _ _ ↦ by simp [add_smul]
    map_smul' := fun _ _ ↦ by simp [mul_smul] }
 have h1 : Ideal.Quotient.mk I 1 = 0 := by simpa [φ, v] using cga φ ht
 obtain ⟨s, hs⟩ := mem_span_singleton.mp (eq_zero_iff_mem.mp h1)
 exact hu (IsUnit.of_mul_eq_one s hs.symm)

private lemma qu {k : Type u} [CRg k] (hk : FDI k) {F1 F0 : Type u} [ACG F1] [Module k F1] [ACG F0]
  [Module k F0] [Flat k F1] [Flat k F0]
  (ι : F1 →ₗ[k] F0) (hι : Injective ι) :
  Flat k (F0 ⧸ range ι) :=
 (qaI k).mp hk F1 F0 ι hι

private lemma qm {R : Type u} [CRg R]
  {G1 G0 : Type u} [ACG G1] [Module R G1] [ACG G0] [Module R G0]
  (ι : G1 →ₗ[R] G0) (I : Idl R) :
  Injective (ι.rTensor (R ⧸ I)) ↔ ∀ z : G1, ι z ∈ I • (⊤ : Sbm R G0) → z ∈ I • (⊤ : Sbm R G1) :=
   by
 let e1 := (TensorProduct.comm R G1 (R ⧸ I)).trans (TensorProduct.quotTensorEquivQuotSMul G1 I)
 let e0 := (TensorProduct.comm R G0 (R ⧸ I)).trans (TensorProduct.quotTensorEquivQuotSMul G0 I)
 let f : (G1 ⧸ I • (⊤ : Sbm R G1)) →ₗ[R] (G0 ⧸ I • (⊤ : Sbm R G0)) := Submodule.mapQ _ _ ι
  fun x hx ↦ Submodule.smul_induction_on (p := fun z ↦ ι z ∈ I • ⊤) hx
   (fun r hr y _ ↦ (map_smul ι r y).symm ▸ Submodule.smul_mem_smul hr mem_top)
   fun _ _ h1 h2 ↦ (map_add ι _ _).symm ▸ add_mem h1 h2
 have w : e0.toLinearMap.comp (ι.rTensor (R ⧸ I)) = f.comp e1.toLinearMap := TensorProduct.ext'
  fun x q ↦ by
   obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
   exact cga (Submodule.Quotient.mk (p := I • ⊤)) (map_smul ι r x).symm
 have v : ∀ u, e0 (ι.rTensor (R ⧸ I) u) = f (e1 u) := LinearMap.congr_fun w
 have t : Injective (ι.rTensor (R ⧸ I)) ↔ Injective f := by
  rw [← e0.injective.of_comp_iff (ι.rTensor (R ⧸ I)),
   show (e0 ∘ ι.rTensor (R ⧸ I)) = (f ∘ e1) from funext v,
   Injective.of_comp_iff' f e1.bijective]
 rw [t, injective_iff_map_eq_zero]
 refine ⟨fun h z hz ↦ (mk_eq_zero _).mp (h _ ((mk_eq_zero _).mpr hz)), fun h q hq ↦ ?_⟩
 obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
 exact (mk_eq_zero _).mpr (h z ((mk_eq_zero _).mp hq))

private lemma qaq {R : Type u} [CRg R]
  {G1 G0 : Type u} [ACG G1] [Module R G1] [Flat R G1]
  [ACG G0] [Module R G0] {ι : G1 →ₗ[R] G0} (hι : Injective ι)
  {I : Idl R} {s : R} (w : ∀ c : R, s * c = 0 → c ∈ I) {z : G1} (p : s • ι z = 0) :
  z ∈ I • (⊤ : Sbm R G1) := by
 have t : s • z = 0 := hι ((map_smul ι s z).trans (p.trans (map_zero ι).symm))
 obtain ⟨n, a, y, v, ha⟩ := Flat.isTrivialRelation_of_sum_smul_eq_zero (ι := Unit)
  (f := fun _ ↦ s) (x := fun _ ↦ z) (by simpa using t)
 have r : z = ∑ j : Fin n, a () j • y j := v (); rw [r]
 exact sum_mem fun j _ ↦ Submodule.smul_mem_smul (w (a () j) (by simpa using ha j)) mem_top

private lemma qr {R : Type u} [CRg R] [ILR R] [IsNoetherianRing R]
  (hm : maximalIdeal R ∈ associatedPrimes R R)
  {G1 G0 : Type u} [ACG G1] [Module R G1] [Flat R G1]
  [ACG G0] [Module R G0] {ι : G1 →ₗ[R] G0} (hι : Injective ι) :
  Injective (ι.rTensor (R ⧸ maximalIdeal R)) := by
 let m := maximalIdeal R; rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hm
 obtain ⟨_, s, v⟩ := hm
 have w : ∀ r : R, r ∈ m ↔ s * r = 0 := fun r ↦ by
  change r ∈ maximalIdeal R ↔ s * r = 0
  rw [v, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, mem_bot]
 rw [qm]
 refine fun z hz ↦ qaq hι (fun c hc ↦ (w c).mpr hc) ?_
 refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_)
  (fun _ _ h1 h2 ↦ by rw [smul_add, h1, h2, add_zero])
 rw [smul_smul, (w r).mp hr, zero_smul]

private lemma qL {R : Type u} [CRg R]
  {G1 G0 : Type u} [ACG G1] [Module R G1]
  [ACG G0] [Module R G0] [Flat R G0] (ι : G1 →ₗ[R] G0)
  {N1 N2 N3 : Type u} [ACG N1] [Module R N1]
  [ACG N2] [Module R N2] [ACG N3] [Module R N3]
  {f : N1 →ₗ[R] N2} {g : N2 →ₗ[R] N3}
  (hf : Injective f) (hg : Surjective g) (w : Function.Exact f g)
  (h1 : Injective (ι.rTensor N1)) (h3 : Injective (ι.rTensor N3)) :
  Injective (ι.rTensor N2) := by
 rw [injective_iff_map_eq_zero]; intro u hu
 have y : ι.rTensor N3 (g.lTensor G1 u) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
   LinearMap.comp_apply, hu, map_zero]
 obtain ⟨v, rfl⟩ := (lTensor_exact G1 w hg u).mp (h3 (y.trans (map_zero _).symm))
 have t : f.lTensor G0 (ι.rTensor N1 v) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
   LinearMap.comp_apply, hu]
 have z := lTensor_preserves_injective_linearMap (M := G0) f hf
 rw [h1 ((z (t.trans (map_zero _).symm)).trans (map_zero _).symm), map_zero]

private lemma qy {R : Type u} [CRg R]
  {F1 F0 : Type u} [ACG F1] [Module R F1]
  [ACG F0] [Module R F0] [Flat R F0]
  (ι : F1 →ₗ[R] F0) (h : ∀ I : Idl R, I.FG → Injective (ι.rTensor (R ⧸ I))) :
  Flat R (F0 ⧸ range ι) := by
 refine Flat.iff_lTensor_injective.mpr fun I hI ↦ ?_
 let M := F0 ⧸ range ι; let π : F0 →ₗ[R] M := mkQ (range ι)
 rw [injective_iff_map_eq_zero]; intro u hu
 obtain ⟨v, rfl⟩ := LinearMap.rTensor_surjective I (mkS _) u
 have hπ0 : π.rTensor R (I.subtype.lTensor F0 v) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
   LinearMap.comp_apply, hu]
 have y : Function.Exact ι π := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
 obtain ⟨w, hw⟩ := (rTensor_exact R y (mkS _) _).mp hπ0; let q : R →ₗ[R] R ⧸ I := mkQ I
 have z : ι.rTensor (R ⧸ I) (q.lTensor F1 w) = 0 := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
   LinearMap.comp_apply, hw,
   ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
   show q.comp I.subtype = 0 from lme fun x ↦ (mk_eq_zero I).mpr x.2, LinearMap.lTensor_zero,
   LinearMap.zero_apply]
 obtain ⟨t, rfl⟩ := (lTensor_exact F1 (LinearMap.exact_subtype_mkQ I) (mkS I)
  w).mp (h I hI (z.trans (map_zero _).symm))
 have hv : I.subtype.lTensor F0 (ι.rTensor I t) = I.subtype.lTensor F0 v := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
   LinearMap.comp_apply, hw]
 rw [← lTensor_preserves_injective_linearMap I.subtype I.injective_subtype hv, ←
  LinearMap.comp_apply, ← LinearMap.rTensor_comp,
  show π.comp ι = 0 from lme fun x ↦ (mk_eq_zero _).mpr ⟨x, rfl⟩,
  LinearMap.rTensor_zero, LinearMap.zero_apply]

private lemma qj {R : Type u} [CRg R] [IsNoetherianRing R] {m : Idl R} (hm : m.IsMaximal)
  (y : m ∉ associatedPrimes R R) : ∃ r ∈ m, r ∈ nonZeroDivisors R := by
 by_contra h
 have z : (m : Set R) ⊆ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
  rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]; exact fun r hrm hrn ↦ h ⟨r, hrm, hrn⟩
 obtain ⟨p, hp, w⟩ := (m.subset_union_prime_finite (associatedPrimes.finite R R) (f := id)
  0 0 fun _ hp _ _ ↦ hp.isPrime).mp z
 exact y (hm.eq_of_le hp.isPrime.ne_top w ▸ hp)

theorem noetherian_flat_derived_invariant_iff (k : Type u) [CommRing k] [IsNoetherianRing k] :
    IsFlatDerivedInvariant k ↔ ∀ p : Ideal k, p.IsPrime → p ∈ associatedPrimes k k := by
 refine ⟨fun hk p hp ↦ ?_, fun z1 ↦ (qaI k).mpr fun F1 _ _ F0 _ _ _ _ ι hι ↦ ?_⟩
 · have _ := hp
   by_contra hnot; let R := LAp p; let m := maximalIdeal R
   have n : m ∉ associatedPrimes R R := fun hm ↦ hnot <| by
    have d := preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
     p.primeCompl R (Algebra.linearMap k R)
    have hc : Ideal.under k m ∈ associatedPrimes k k := (Set.ext_iff.mp d m).mpr hm
    rwa [Localization.AtPrime.under_maximalIdeal] at hc
   obtain ⟨r, hrm, z2⟩ := qj (maximalIdeal.isMaximal R) n
   have _ : Flat k R := IsLocalization.flat R p.primeCompl
   let f : R →ₗ[k] R := (toSpanSingleton R R r).restrictScalars k; have hf : Injective f := qz z2
   have b : Flat k (R ⧸ span ({r} : Set R)) := by
    have hq : Flat k (R ⧸ range f) := qu hk f hf
    have j : ∀ y : R, y ∈ range f ↔ y ∈ span ({r} : Set R) := fun y ↦ by
     rw [LinearMap.mem_range, mem_span_singleton, dvd_iff_exists_eq_mul_left]
     exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    let e : (R ⧸ range f) ≃ₗ[k] (R ⧸ span ({r} : Set R)) := LinearEquiv.ofLinearMap
     (Submodule.liftQ _ ((mkQ (span ({r} : Set R))).restrictScalars k)
       fun y hy ↦ (mk_eq_zero _).mpr ((j y).mp hy))
      (Submodule.liftQ ((span ({r} : Set R)).restrictScalars k) (mkQ _)
       fun y hy ↦ (mk_eq_zero _).mpr ((j y).mpr hy))
      (lme fun q ↦ inductionOn' q fun _ ↦ rfl)
      (lme fun q ↦ inductionOn' q fun _ ↦ rfl)
    exact @Flat.of_linearEquiv k _ _ _ _ _ _ _ hq e.symm
   have z0 : Flat R (R ⧸ span ({r} : Set R)) :=
    (Module.flat_iff_of_isLocalization R p.primeCompl _).mpr b
   exact qaJ z2 (fun hu ↦ IsLocalRing.notMem_maximalIdeal.mpr hu hrm) z0
 · refine qy ι fun I _ ↦ ?_
   have i : ∀ (N : Type u) [ACG N] [Module k N] [MFn k N], Injective (ι.rTensor N) :=
     fun N _ _ hNf ↦ by
    refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime k hNf
     (motive := fun Q _ _ _ ↦ Injective (ι.rTensor Q))
     (fun Q _ _ _ _ _ _ _ ↦ elim _ _)
     (fun Q _ _ _ q eQ ↦ ?_)
     (fun _ _ _ _ _ _ _ _ _ _ _ _ f g hf hg i h1 h3 ↦ qL ι hf hg i h1 h3)
    have _ : q.1.IsPrime := q.2; let R := LAp q.1; let m := maximalIdeal R
    have t : m.comap (algebraMap k R) = q.1 := Localization.AtPrime.under_maximalIdeal
    have hm : m ∈ associatedPrimes R R :=
     Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      q.1.primeCompl (Algebra.linearMap k R) m (t.symm ▸ z1 q.1 q.2)
    have _ : Flat k R := IsLocalization.flat R q.1.primeCompl
    let ιR : TPr k R F1 →ₗ[R] TPr k R F0 := ι.baseChange R
    have hιR : Injective ιR := lTensor_preserves_injective_linearMap ι hι
    have hκR : Injective (ιR.rTensor (R ⧸ m)) := qr hm hιR
    have hκ : Injective (ι.rTensor (R ⧸ m)) := by
     let s : ∀ (X : Type u) [ACG X] [Module k X], TPr k X (R ⧸ m) →ₗ[k] TPr R (TPr k R X)
       (R ⧸ m) :=
      fun X _ _ ↦ TensorProduct.lift
       { toFun := fun x ↦
          { toFun := fun c ↦ ((1 : R) ⊗ₜ[k] x) ⊗ₜ[R] c
            map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
            map_smul' := fun a c ↦ by
             rw [RingHom.id_apply, ← IsScalarTower.algebraMap_smul R a c, ←
              TensorProduct.smul_tmul, ← TensorProduct.smul_tmul',
              IsScalarTower.algebraMap_smul] }
         map_add' := fun _ _ ↦ lme fun _ ↦ by
          simp [TensorProduct.tmul_add, TensorProduct.add_tmul]
         map_smul' := fun a x ↦ lme fun c ↦ by
          change ((1 : R) ⊗ₜ[k] (a • x)) ⊗ₜ[R] c = a • (((1 : R) ⊗ₜ[k] x) ⊗ₜ[R] c)
          rw [← TensorProduct.smul_tmul, ← IsScalarTower.algebraMap_smul R a (1 : R),
           ← TensorProduct.smul_tmul', ← IsScalarTower.algebraMap_smul R a
            (((1 : R) ⊗ₜ[k] x) ⊗ₜ[R] c)]; rfl }
     let o : ∀ (X : Type u) [ACG X] [Module k X], TPr R (TPr k R X) (R ⧸ m) →ₗ[k] TPr k (R ⧸ m)
       X :=
      fun X _ _ ↦ (TensorProduct.lift (TensorProduct.AlgebraTensorModule.lift
        { toFun := fun r ↦
           { toFun := fun x ↦
              { toFun := fun c : R ⧸ m ↦ (r • c) ⊗ₜ[k] x
                map_add' := fun _ _ ↦ by simp [smul_add, TensorProduct.add_tmul]
                map_smul' := fun r' c ↦ by
                 change (r • (r' • c)) ⊗ₜ[k] x = (r' • (r • c)) ⊗ₜ[k] x
                 rw [smul_comm] }
             map_add' := fun _ _ ↦ lme fun _ ↦ by simp [TensorProduct.tmul_add]
             map_smul' := fun a x ↦ lme fun c ↦ by
              change (r • c) ⊗ₜ[k] (a • x) = (a • (r • c)) ⊗ₜ[k] x
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
          map_add' := fun _ _ ↦ lme fun _ ↦ lme fun _ ↦ by
           simp [add_smul, TensorProduct.add_tmul]
          map_smul' := fun r' r ↦ lme fun x ↦ lme fun c ↦ by
           change ((r' * r) • c) ⊗ₜ[k] x = (r' • (r • c)) ⊗ₜ[k] x
           rw [mul_smul] })).restrictScalars k
     have hli : ∀ (X : Type u) [ACG X] [Module k X] (u : TPr k X (R ⧸ m)), TensorProduct.comm k
       (R ⧸ m) X (o X (s X u)) = u := fun X _ _ ↦
      have he : (TensorProduct.comm k (R ⧸ m) X).toLinearMap.comp ((o X).comp (s X)) =
        LinearMap.id := TensorProduct.ext' fun x c ↦ by
       change x ⊗ₜ[k] ((1 : R) • c) = x ⊗ₜ[k] c; rw [one_smul]
      LinearMap.congr_fun he
     have l : ∀ w, s F0 (ι.rTensor (R ⧸ m) w) = ιR.rTensor (R ⧸ m) (s F1 w) :=
      have hn : (s F0).comp (ι.rTensor (R ⧸ m)) = ((ιR.rTensor (R ⧸ m)).restrictScalars k).comp
        (s F1) :=
       TensorProduct.ext' fun _ _ ↦ rfl
      LinearMap.congr_fun hn
     exact fun u v huv ↦ by
      have := hκR ((l u).symm.trans ((cga (s F0) huv).trans (l v)))
      simpa [hli] using cga (fun z ↦ TensorProduct.comm k (R ⧸ m) F1 (o F1 z)) this
    let j0 : (k ⧸ q.1) →ₗ[k] R ⧸ m := Submodule.liftQ q.1
     ((mkQ m).restrictScalars k ∘ₗ Algebra.linearMap k R)
      fun r hr ↦ (mk_eq_zero m).mpr (by rw [← t] at hr; exact hr)
    have hj0 : Injective j0 := (injective_iff_map_eq_zero j0).mpr fun x hx ↦ by
     obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
     have hmr : algebraMap k R r ∈ m := (mk_eq_zero m).mp hx
     exact eq_zero_iff_mem.mpr (t ▸ hmr)
    let je : Q →ₗ[k] R ⧸ m := j0.comp eQ.toLinearMap
    have hje : Injective je := hj0.comp eQ.injective
    have z3 : (ι.rTensor (R ⧸ m)).comp (je.lTensor F1) = (je.lTensor F0).comp (ι.rTensor Q) := by
     rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    exact fun u v huv ↦ lTensor_preserves_injective_linearMap je hje (hκ (by
     simpa only [LinearMap.comp_apply, huv] using (LinearMap.congr_fun z3 u).trans
      (cga (je.lTensor F0) huv ▸
       (LinearMap.congr_fun z3 v).symm)))
   exact i (k ⧸ I)

private lemma qZ {k : Type u} [CRg k] [IsNoetherianRing k]
  (z1 : ∀ m : Idl k, m.IsMaximal → m ∈ associatedPrimes k k)
  (M : Type u) [ACG M] [Module k M] [MFn k M] (hM : HFL k 1 M) :
  Flat k M := by
 obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' k M; let K := ker π
 have hKf : MFn k K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
 have _ : Flat k K := qC K.injective_subtype hπ (Submodule.range_subtype K) of_free hM
 refine Module.flat_of_localized_maximal _ fun m hm ↦ ?_
 let R := LAp m; let mR := maximalIdeal R
 have hmR : mR ∈ associatedPrimes R R :=
  Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
   m.primeCompl (Algebra.linearMap k R) mR
   (by have hu : mR.comap (algebraMap k R) = m := Localization.AtPrime.under_maximalIdeal
       rw [hu]; exact z1 m hm)
 have _ : Flat k R := IsLocalization.flat R m.primeCompl; let KR := TPr k R K
 let FR := TPr k R (Fin r → k); let ιR : KR →ₗ[R] FR := K.subtype.baseChange R
 have hιR : Injective ιR := lTensor_preserves_injective_linearMap K.subtype K.injective_subtype
 have z0 : Injective (ιR.rTensor (R ⧸ mR)) := qr hmR hιR
 let _ : Field (R ⧸ mR) := Ideal.Quotient.field mR; let V1 := KR ⧸ (mR • (⊤ : Sbm R KR))
 let V0 := FR ⧸ (mR • (⊤ : Sbm R FR))
 let l : ∀ (X : Type u) [ACG X] [Module R X], Module (R ⧸ mR) (X ⧸ (mR • (⊤ : Sbm R X))) :=
   fun X _ _ ↦
  { smul := Quotient.lift₂ (fun (a : R) (x : X) ↦ Submodule.Quotient.mk (a • x))
     fun a1 x1 a2 x2 ha hx ↦ (Submodule.Quotient.eq _).mpr <| by
      rw [show a1 • x1 - a2 • x2 = (a1 - a2) • x1 + a2 • (x1 - x2) by
       rw [sub_smul, smul_sub]; abel]
      exact add_mem (Submodule.smul_mem_smul ((Submodule.quotientRel_def mR).mp ha)
       mem_top) (Submodule.smul_mem _ a2 ((Submodule.quotientRel_def _).mp hx))
    one_smul := fun q ↦ inductionOn' q fun x ↦ cga (Submodule.Quotient.mk (p := mR • ⊤))
     (one_smul R x)
    mul_smul := fun c d q ↦ Quotient.inductionOn₃' c d q fun a b x ↦ cga
     (Submodule.Quotient.mk (p := mR • ⊤)) (mul_smul a b x)
    smul_zero := fun c ↦ inductionOn' c fun a ↦ cga (Submodule.Quotient.mk (p := mR • ⊤))
     (smul_zero a)
    smul_add := fun c q₁ q₂ ↦ Quotient.inductionOn₃' c q₁ q₂ fun a x y ↦ cga
     (Submodule.Quotient.mk (p := mR • ⊤)) (smul_add a x y)
    add_smul := fun c d q ↦ Quotient.inductionOn₃' c d q fun a b x ↦ cga
     (Submodule.Quotient.mk (p := mR • ⊤)) (add_smul a b x)
    zero_smul := fun q ↦ inductionOn' q fun x ↦ cga (Submodule.Quotient.mk (p := mR • ⊤))
     (zero_smul R x) }
 let _ : Module (R ⧸ mR) V1 := l KR; let _ : Module (R ⧸ mR) V0 := l FR
 let ιV : V1 →ₗ[R ⧸ mR] V0 :=
  { toFun := Submodule.mapQ _ _ ιR fun x hx ↦ Submodule.smul_induction_on
     (p := fun z ↦ ιR z ∈ mR • ⊤) hx
      (fun a ha y _ ↦ (map_smul ιR a y).symm ▸ Submodule.smul_mem_smul ha mem_top)
      fun _ _ h1 h2 ↦ (map_add ιR _ _).symm ▸ add_mem h1 h2
    map_add' := map_add _
    map_smul' := fun c q ↦ Quotient.inductionOn₂' c q fun a x ↦ cga
     (Submodule.Quotient.mk (p := mR • ⊤)) (map_smul ιR a x) }
 have hιV : Injective ιV := (injective_iff_map_eq_zero ιV).mpr fun q hq ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (mk_eq_zero _).mpr ((qm ιR mR).mp z0 x ((mk_eq_zero _).mp hq))
 obtain ⟨ρV, hρV⟩ := LinearMap.exists_leftInverse_of_injective ιV (ker_eq_bot.mpr hιV)
 let pK : KR →ₗ[R] V1 := mkQ _; let pF : FR →ₗ[R] V0 := mkQ _; have hpK : Surjective pK := mkS _
 have v : ker pK ≤ mR • (⊤ : Sbm R KR) := (Submodule.ker_mkQ _).le
 let ρVR : V0 →ₗ[R] V1 :=
  { toFun := ρV, map_add' := map_add ρV
    map_smul' := fun a q ↦ map_smul ρV (Ideal.Quotient.mk mR a) q }
 obtain ⟨σ, hσ⟩ := Module.projective_lifting_property pK (ρVR.comp pF) hpK
 let e : KR →ₗ[R] KR := σ.comp ιR
 have s : (⊤ : Sbm R KR) ≤ range e ⊔ mR • (⊤ : Sbm R KR) := fun x _ ↦ by
   have g : x - e x ∈ ker pK := by
    change pK (x - σ (ιR x)) = 0
    have hs : pK (σ (ιR x)) = ρV (ιV (pK x)) := LinearMap.congr_fun hσ (ιR x)
    rw [map_sub, hs, show ρV (ιV (pK x)) = pK x from LinearMap.congr_fun hρV (pK x), sub_self]
   have : x = e x + (x - e x) := (add_sub_cancel _ _).symm
   exact this ▸ Submodule.add_mem_sup ⟨x, rfl⟩ (v g)
 have _ : MFn R KR := by have _ := hKf; infer_instance
 have t : Surjective e := LinearMap.range_eq_top.mp <| top_le_iff.mp <|
  Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
   (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm.le s
 let i : KR ≃ₗ[R] KR := LinearEquiv.ofBijective e
  (IsNoetherian.bijective_of_surjective_endomorphism e t)
 let o : FR →ₗ[R] KR := i.symm.toLinearMap.comp σ
 have f : o.comp ιR = LinearMap.id := lme fun x ↦ i.symm_apply_apply x
 let πR : FR →ₗ[R] TPr k R M := π.baseChange R
 have hπR : Surjective πR := lTensor_surjective R hπ
 have j : Function.Exact ιR πR := lTensor_exact R
  (LinearMap.exact_iff.mpr (Submodule.range_subtype K).symm) hπ
 let lq : (FR ⧸ ker πR) →ₗ[R] FR := Submodule.liftQ (ker πR) (LinearMap.id - ιR.comp o)
  fun z hz ↦ by
   obtain ⟨w, rfl⟩ := j.linearMap_ker_eq ▸ hz; change ιR w - ιR (o (ιR w)) = 0
   rw [show o (ιR w) = w from LinearMap.congr_fun f w, sub_self]
 let n := LinearMap.quotKerEquivOfSurjective πR hπR
 let z3 : TPr k R M →ₗ[R] FR := lq.comp n.symm.toLinearMap
 have hπsec : πR.comp z3 = LinearMap.id := lme fun y ↦ by
  obtain ⟨z, rfl⟩ := hπR y
  have hq : n.symm (πR z) = Submodule.Quotient.mk z := n.injective (n.apply_symm_apply (πR z))
  change πR (lq (n.symm (πR z))) = πR z; rw [hq]; change πR (z - ιR (o z)) = πR z
  rw [map_sub, j.apply_apply_eq_zero, sub_zero]
 have _ : Flat R (TPr k R M) := Flat.of_retract z3 πR hπsec
 have _ : Flat k (TPr k R M) := (Module.flat_iff_of_isLocalization R m.primeCompl (TPr k R M)).mp
  inferInstance
 let z2 : LocalizedModule m.primeCompl M ≃ₗ[R] TPr k R M := LocalizedModule.equivTensorProduct
  m.primeCompl M
 have _ : Flat R (LocalizedModule m.primeCompl M) := Flat.of_linearEquiv z2
 exact (Module.flat_iff_of_isLocalization R m.primeCompl _).mp inferInstance

theorem noetherian_moduleFinite_flat_derived_invariant_iff (k : Type u) [CommRing k]
    [IsNoetherianRing k] :
    List.TFAE
      [IsModuleFiniteFlatDerivedInvariant k,
       ∀ m : Ideal k, m.IsMaximal → m ∈ associatedPrimes k k,
       HasLittleFinitisticFlatDimZero k,
       ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M], ¬ HasFlatDimOne k M] := by
 tfae_have 3 → 1 := fun h3 A _ _ _ B _ _ _ hA hAB ↦ h3 B
  (derivedEquivalent_hasFiniteFlatDim A B hA hAB)
 tfae_have 1 → 4 := fun h1 M _ _ _ hM ↦ by
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' k M; let K := ker π
  have g : MFn k K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
  have i : HFL k 1 M :=
   let ⟨F1, g1, m1, F0, g0, m0, u, v, h₁, h0, hu, hv, l⟩ := hM.2
   ⟨F1, g1, m1, F0, g0, m0, u, v, h₁, h0, hu, hv, l⟩
  have w : Flat k K := qC K.injective_subtype hπ (Submodule.range_subtype K) of_free i
  have z : ¬ Flat k ((Fin r → k) ⧸ range K.subtype) := fun hQ ↦ by
   have _ := hQ
   let e := (Submodule.quotEquivOfEq _ _ (Submodule.range_subtype K)).trans
    (LinearMap.quotKerEquivOfSurjective π hπ)
   exact hM.1 (Flat.of_linearEquiv e.symm)
  obtain ⟨A, rA, aA, B, rB, aB, s, t, p, f, _⟩ := qb5 K.subtype K.injective_subtype
  let _ := rA; let _ := aA; let _ := rB; let _ := aB; obtain ⟨b, c⟩ := p g inferInstance
  exact z (t (@h1 A rA aA b B rB aB c (s w of_free) f))
 tfae_have 4 → 2 := fun h4 m hm ↦ by
  by_contra hnot; obtain ⟨r, j, o⟩ := qj hm hnot; let I := span ({r} : Set k)
  have hu : ¬ IsUnit r := fun h ↦ hm.ne_top (Ideal.eq_top_of_isUnit_mem m j h)
  exact h4 (k ⧸ I) ⟨qaJ o hu, k, inferInstance, inferInstance, k, inferInstance, inferInstance,
   toSpanSingleton k k r, mkQ I, Flat.self, Flat.self,
   qz o, mkS I,
   by rw [Submodule.ker_mkQ, ← qq r]⟩
 tfae_have 2 → 3 := fun h2 M _ _ hMf ⟨d, hd⟩ ↦ by
  have y : ∀ (n : ℕ) (N : Type u) [ACG N] [Module k N] [MFn k N], HFL k n N → Flat k N := by
   intro n
   induction n with
   | zero => intro N _ _ _ h; exact h
   | succ n ih =>
     intro N _ _ _ hN; obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' k N; let K := ker π
     have _ : MFn k K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
     have hK : Flat k K := ih K (qC K.injective_subtype hπ (Submodule.range_subtype K)
       of_free hN)
     exact qZ h2 N ⟨K, inferInstance, inferInstance, Fin r → k, inferInstance, inferInstance,
       K.subtype, π, hK, of_free, K.injective_subtype, hπ,
       Submodule.range_subtype K⟩
  exact y d M hd
 tfae_finish

private lemma qS {R : Type u} [CRg R] (y : R) (hne : ∀ d : ℕ, y ^ d ≠ 0)
  (p : ∀ r : R, (∀ d : ℕ, ∃ c : R, r = y ^ d * c) → r = 0) :
  HasProjDimOne R (Localization.Away y) := by
 let M := Localization.Away y; let S := Submonoid.powers y
 let π : (ℕ →₀ R) →ₗ[R] M := linearCombination R
  fun n ↦ mk' M 1 (⟨y ^ n, n, rfl⟩ : S)
 let δ : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := linearCombination R
  fun n ↦ Finsupp.single n (1 : R) - Finsupp.single (n + 1) y
 have hδ_app : ∀ (u : ℕ →₀ R) (n : ℕ),
   δ u n = u n - if n = 0 then 0 else y * u (n - 1) := fun u n ↦ by
  refine Finsupp.induction u (by simp) fun m r v _ _ ih ↦ ?_
  simp only [map_add, Finsupp.add_apply, ih, δ, Finsupp.linearCombination_single, smul_sub,
   Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sub_apply, Finsupp.single_apply]
  by_cases f : n = 0
  · subst f; simp
  · simp only [if_neg f]
    by_cases h1 : m = n <;> by_cases h2 : m + 1 = n
    · omega
    · subst h1; simp [if_neg (show m ≠ m - 1 by omega)]; ring
    · have hmn : m = n - 1 := by omega
      subst hmn; simp [if_neg (show n - 1 ≠ n by omega), h2, mul_comm r y]; ring
    · simp [h1, h2, if_neg (show m ≠ n - 1 by omega)]
 have hδ_inj : Injective δ := (injective_iff_map_eq_zero δ).mpr fun u hu ↦ by
  have i : ∀ n : ℕ, u n = 0 := fun n ↦ by
   induction n with
   | zero => have h0 := (hδ_app u 0).symm.trans (DFunLike.congr_fun hu 0); simpa using h0
   | succ n ih =>
     have h0 := (hδ_app u (n + 1)).symm.trans (DFunLike.congr_fun hu (n + 1))
     simpa [ih] using h0
  exact fpe i
 have hπ_surj : Surjective π := fun z ↦ by
  obtain ⟨r, ⟨_, n, rfl⟩, rfl⟩ := exists_mk'_eq S z
  refine ⟨Finsupp.single n r, ?_⟩
  simp [π]
 have w : ∀ (n k : ℕ) (r : R), Finsupp.single n r - Finsupp.single (n + k) (y ^ k * r) ∈ range δ
   := fun n k r ↦ by
  induction k with
  | zero => simp
  | succ k ih =>
    have o : Finsupp.single (n + k) (y ^ k * r) - Finsupp.single (n + k + 1) (y ^ (k + 1) * r)
      =
      δ (Finsupp.single (n + k) (y ^ k * r)) := by
     simp [δ, smul_sub, Finsupp.smul_single, pow_succ', mul_assoc, mul_comm (y ^ k * r) y]
    rw [show Finsupp.single n r - Finsupp.single (n + (k + 1)) (y ^ (k + 1) * r) =
     (Finsupp.single n r - Finsupp.single (n + k) (y ^ k * r)) +
      (Finsupp.single (n + k) (y ^ k * r) - Finsupp.single (n + k + 1) (y ^ (k + 1) * r))
     by rw [← add_assoc]; abel]
    exact add_mem ih (o ▸ ⟨_, rfl⟩)
 have hπδ : π.comp δ = 0 := Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring <| by
  have h1 : π (δ (Finsupp.single n 1)) = 0 := by
   simp only [δ, π, Finsupp.linearCombination_single, one_smul, map_sub, sub_eq_zero]
   rw [Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul, mul_one,
    IsLocalization.mk'_eq_iff_eq]; simp [pow_succ', mul_comm]
  exact h1
 have hex : range δ = ker π := by
  refine lAs (LinearMap.range_le_ker_iff.mpr hπδ) fun u hu ↦ ?_
  · have j : ∃ (N : ℕ) (s : R), u - Finsupp.single N s ∈ range δ := by
     refine Finsupp.induction u ⟨0, 0, by simp⟩ fun n r v _ _ ⟨N, s, l⟩ ↦ ?_
     let L := max n N
     refine ⟨L, y ^ (L - n) * r + y ^ (L - N) * s, ?_⟩
     have h1 := w n (L - n) r; rw [Nat.add_sub_cancel' (le_max_left n N)] at h1
     have h2 := w N (L - N) s; rw [Nat.add_sub_cancel' (le_max_right n N)] at h2
     rw [Finsupp.single_add, show Finsupp.single n r + v -
       (Finsupp.single L (y ^ (L - n) * r) + Finsupp.single L (y ^ (L - N) * s)) =
      (Finsupp.single n r - Finsupp.single L (y ^ (L - n) * r)) + (v - Finsupp.single N s) +
       (Finsupp.single N s - Finsupp.single L (y ^ (L - N) * s)) by abel]
     exact add_mem (add_mem h1 l) h2
    obtain ⟨N, s, l⟩ := j
    have b : mk' M s (⟨y ^ N, N, rfl⟩ : S) = 0 := by
     obtain ⟨z, hz⟩ := l
     have h0 : π (u - Finsupp.single N s) = 0 := hz ▸ LinearMap.congr_fun hπδ z
     rw [map_sub, mem_ker.mp hu, zero_sub, neg_eq_zero] at h0; simpa [π] using h0
    obtain ⟨⟨_, m, rfl⟩, hms⟩ := (IsLocalization.mk'_eq_zero_iff s (⟨y ^ N, N, rfl⟩ : S)).mp b
    have h3 := w N m s; rw [hms, Finsupp.single_zero, sub_zero] at h3; simpa using add_mem l h3
 have t : ¬ Projective R M := fun a ↦ by
  have _ := a; obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have g : (1 : M) ≠ 0 := fun h10 ↦ by
   obtain ⟨⟨_, d, rfl⟩, hd⟩ := (IsLocalization.map_eq_zero_iff S M 1).mp
    ((map_one (algebraMap R M)).trans h10)
   exact hne d (by simpa using hd)
  have hσ0 : σ 1 = 0 := fpe fun n ↦ p (σ 1 n) fun d ↦ by
   let zd : M := mk' M 1 (⟨y ^ d, d, rfl⟩ : S)
   have e : y ^ d • zd = (1 : M) := by
    rw [Algebra.smul_def]
    exact (IsLocalization.mk'_spec' M 1 (⟨y ^ d, d, rfl⟩ : S)).trans (map_one _)
   exact ⟨σ zd n, by rw [← e, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]⟩
  exact g (by simpa [hσ0] using (LinearMap.congr_fun hσ 1).symm)
 exact ⟨t, ℕ →₀ R, inferInstance, inferInstance, ℕ →₀ R, inferInstance, inferInstance, δ, π,
  Projective.of_free, Projective.of_free, hδ_inj, hπ_surj, hex⟩

private structure q8 (R K : Type u) where
 fst : R
 snd : K

private lemma q2 {R K : Type u} {x y : q8 R K} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x =
  y := by cases x; cases y; cases h1; cases h2; rfl

private abbrev qbf {R K : Type u} [CRg R] [Field K] (ε : R →+* K) : CRg (q8 R K) where
 zero := ⟨0, 0⟩
 one := ⟨1, 0⟩
 add x y := ⟨x.1 + y.1, x.2 + y.2⟩
 neg x := ⟨-x.1, -x.2⟩
 sub x y := ⟨x.1 - y.1, x.2 - y.2⟩
 nsmul n x := ⟨n • x.1, n • x.2⟩
 zsmul n x := ⟨n • x.1, n • x.2⟩
 mul x y := ⟨x.1 * y.1, ε x.1 * y.2 + ε y.1 * x.2⟩
 natCast n := ⟨n, 0⟩
 intCast n := ⟨n, 0⟩
 add_assoc _ _ _ := q2 (add_assoc _ _ _) (add_assoc _ _ _)
 zero_add _ := q2 (zero_add _) (zero_add _)
 add_zero _ := q2 (add_zero _) (add_zero _)
 add_comm _ _ := q2 (add_comm _ _) (add_comm _ _)
 sub_eq_add_neg _ _ := q2 (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
 neg_add_cancel _ := q2 (neg_add_cancel _) (neg_add_cancel _)
 nsmul_zero _ := q2 (zero_nsmul _) (zero_nsmul _)
 nsmul_succ n _ := q2 (succ_nsmul _ n) (succ_nsmul _ n)
 zsmul_zero' _ := q2 (zero_zsmul _) (zero_zsmul _)
 zsmul_succ' n _ := q2 (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
 zsmul_neg' n _ := q2 (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
 natCast_zero := q2 Nat.cast_zero rfl
 natCast_succ _ := q2 (Nat.cast_succ _) (add_zero 0).symm
 intCast_ofNat _ := q2 (Int.cast_natCast _) rfl
 intCast_negSucc _ := q2 (Int.cast_negSucc _) neg_zero.symm
 mul_assoc a b c := q2 (mul_assoc _ _ _)
  (show ε (a.1 * b.1) * c.2 + ε c.1 * (ε a.1 * b.2 + ε b.1 * a.2) = ε a.1 *
   (ε b.1 * c.2 + ε c.1 * b.2) + ε (b.1 * c.1) * a.2 by simp only [map_mul]; ring)
 one_mul a := q2 (one_mul _) (show ε 1 * a.2 + ε a.1 * 0 = a.2 by simp)
 mul_one a := q2 (mul_one _) (show ε a.1 * 0 + ε 1 * a.2 = a.2 by simp)
 zero_mul a := q2 (zero_mul _) (show ε 0 * a.2 + ε a.1 * 0 = 0 by simp)
 mul_zero a := q2 (mul_zero _) (show ε a.1 * 0 + ε 0 * a.2 = 0 by simp)
 left_distrib a b c := q2 (mul_add _ _ _) (show ε a.1 * (b.2 + c.2) + ε (b.1 + c.1) * a.2 =
   (ε a.1 * b.2 + ε b.1 * a.2) + (ε a.1 * c.2 + ε c.1 * a.2) by simp only [map_add]; ring)
 right_distrib a b c := q2 (add_mul _ _ _) (show ε (a.1 + b.1) * c.2 + ε c.1 * (a.2 + b.2) =
   (ε a.1 * c.2 + ε c.1 * a.2) + (ε b.1 * c.2 + ε c.1 * b.2) by simp only [map_add]; ring)
 mul_comm a b := q2 (mul_comm _ _) (add_comm _ _)

private lemma qbA {R K : Type u} [CRg R] [ILR R] [IsNoetherianRing R] [Field K] (ε : R →+* K)
  (hε_surj : Surjective ε)
  (hε_ker : RingHom.ker ε = maximalIdeal R) :
  let _ := qbf ε
  let t : q8 R K →+* R :=
   { toFun := q8.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
     map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  IsNoetherianRing (q8 R K) ∧ ILR (q8 R K) ∧ ringKrullDim (q8 R K) = ringKrullDim R ∧ ¬ IsReduced
   (q8 R K) ∧ ¬ IsVonNeumannRegularRing (q8 R K) ∧
   (∀ P : Idl (q8 R K), P.IsPrime → ∃ q : Idl R, q.IsPrime ∧ P = q.comap t) ∧
   (∀ m : Idl (q8 R K), m.IsMaximal → m ∈ associatedPrimes (q8 R K) (q8 R K)) := by
 let _ : CRg (q8 R K) := qbf ε
 let t : q8 R K →+* R :=
  { toFun := q8.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
 let v : R →+* q8 R K :=
  { toFun := fun r ↦ ⟨r, 0⟩, map_one' := rfl
    map_mul' := fun a b ↦ q2 rfl (show (0 : K) = ε a * 0 + ε b * 0 by simp)
    map_zero' := rfl, map_add' := fun _ _ ↦ q2 rfl (add_zero 0).symm }
 have k : ∀ x : q8 R K, IsUnit x.1 → IsUnit x := fun x hx ↦ by
  obtain ⟨u, hu⟩ := hx
  have hεu : ε u ≠ 0 := fun h0 ↦ IsLocalRing.notMem_maximalIdeal.mpr u.isUnit (hε_ker ▸ h0)
  refine IsUnit.of_mul_eq_one ⟨↑u⁻¹, -(ε u)⁻¹ * (ε u)⁻¹ * x.2⟩
   (q2 (show x.1 * ↑u⁻¹ = 1 by rw [← hu, u.mul_inv]) ?_)
  change ε x.1 * (-(ε u)⁻¹ * (ε u)⁻¹ * x.2) + ε (↑u⁻¹) * x.2 = 0
  have z3 : ε (↑u⁻¹) = (ε u)⁻¹ := by
   apply mul_left_cancel₀ hεu; rw [← map_mul, u.mul_inv, map_one, mul_inv_cancel₀ hεu]
  rw [← hu, z3]; field_simp [hεu]; ring
 have g : ILR (q8 R K) :=
  have _ : Nontrivial (q8 R K) := ⟨⟨0, 1, fun h ↦ zero_ne_one (cga q8.fst h)⟩⟩
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x ↦
   (IsLocalRing.isUnit_or_isUnit_one_sub_self x.1).imp (k x) (k (1 - x))
 have o : ∀ (s1 : Fst R) (T : Fst (q8 R K)) (hl : ∀ r ∈ s1, ∃ y ∈ T, y.1 = r)
   {r : R}, r ∈ span (s1 : Set R) → ∃ w ∈ span (T : Set (q8 R K)), w.1 = r :=
  fun s1 T hl {r} hr ↦ Submodule.span_induction
   (fun r hr ↦ let ⟨y, hy, ey⟩ := hl r hr; ⟨y, Ideal.subset_span hy, ey⟩)
   ⟨0, zero_mem _, rfl⟩
   (fun _ _ _ _ ⟨w1, h₁, e1⟩ ⟨w2, h₂, e2⟩ ↦
    ⟨w1 + w2, add_mem h₁ h₂, show w1.1 + w2.1 = _ by rw [e1, e2]⟩)
   (fun a _ _ ⟨w, hw, ew⟩ ↦
    ⟨v a * w, Ideal.mul_mem_left _ _ hw, show a * w.1 = a * _ by rw [ew]⟩) hr
 have l : IsNoetherianRing (q8 R K) := by
  rw [isNoetherianRing_iff_ideal_fg]; intro I
  obtain ⟨s1, z0⟩ := (isNoetherianRing_iff_ideal_fg R).mp inferInstance (I.map t)
  have n : ∀ r ∈ s1, ∃ y ∈ I, y.1 = r := fun r hr ↦ by
   have : r ∈ I.map t := z0 ▸ Ideal.subset_span hr
   rcases (Ideal.mem_map_iff_of_surjective t fun a ↦ ⟨⟨a, 0⟩, rfl⟩).mp this with ⟨y, hy, rfl⟩
   exact ⟨y, hy, rfl⟩
  let _ : DqE (q8 R K) := Classical.decEq _
  let S1 : Fst (q8 R K) := s1.attach.image fun r ↦ (n r.1 r.2).choose
  have j : ∀ z ∈ S1, z ∈ I := fun z hz ↦ by
   obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; exact (n r.1 r.2).choose_spec.1
  by_cases h0 : ∃ c : K, c ≠ 0 ∧ (⟨0, c⟩ : q8 R K) ∈ I
  · obtain ⟨c, hc, hcI⟩ := h0
    refine ⟨insert ⟨0, c⟩ S1, lAs (Ideal.span_le.mpr fun z hz ↦ ?_) fun z hz ↦ ?_⟩
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hcI
      · exact j z hz
    · obtain ⟨w, hw, ew⟩ := o s1 (insert ⟨0, c⟩ S1) (fun r hr ↦ ⟨_, Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩),
        (n r hr).choose_spec.2⟩) (z0 ▸ Ideal.mem_map_of_mem t hz)
      obtain ⟨a, ha⟩ := hε_surj ((z.2 - w.2) * c⁻¹)
      have z1 : z - w = v a * ⟨0, c⟩ := q2
       (by change z.1 - w.1 = a * 0; rw [ew]; exact (sub_self z.1).trans (mul_zero a).symm)
       (show z.2 - w.2 = ε a * c + ε 0 * 0 by simp [ha, inv_mul_cancel_right₀ hc])
      rw [show z = w + (z - w) by abel, z1]
      exact add_mem hw (Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_insert_self _ _)))
  · refine ⟨S1, lAs (Ideal.span_le.mpr j) fun z hz ↦ ?_⟩
    obtain ⟨w, hw, ew⟩ := o s1 S1
     (fun r hr ↦ ⟨_, Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩,
      (n r hr).choose_spec.2⟩) (z0 ▸ Ideal.mem_map_of_mem t hz)
    have hzwI : z - w ∈ I := sub_mem hz (Ideal.span_le.mpr j hw)
    have h2 : z.2 - w.2 = 0 := by
     by_contra hne
     exact h0 ⟨z.2 - w.2, hne, show (⟨0, z.2 - w.2⟩ : q8 R K) ∈ I by
      rwa [show (⟨0, z.2 - w.2⟩ : q8 R K) = z - w from q2
       (by change (0 : R) = z.1 - w.1; rw [ew]; exact (sub_self z.1).symm) rfl]⟩
    exact (show z = w from q2 ew.symm (sub_eq_zero.mp h2)) ▸ hw
 have i : ∀ c : K, (⟨0, c⟩ : q8 R K) ^ 2 = 0 := fun c ↦ by
  rw [sq]; exact q2 (zero_mul 0) (show ε 0 * c + ε 0 * c = 0 by simp)
 have p : ∀ P : Idl (q8 R K), P.IsPrime → ∃ q : Idl R, q.IsPrime ∧ P = q.comap t := fun P hP ↦ by
  let q := P.comap v; have _ : P.IsPrime := hP
  refine ⟨q, Ideal.IsPrime.comap v, Ideal.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have h0 : (⟨0, x.2⟩ : q8 R K) ∈ P := hP.mem_of_pow_mem 2 (by rw [i]; exact zero_mem P)
    have h1 : x - ⟨0, x.2⟩ ∈ P := sub_mem hx h0
    rwa [show x - ⟨0, x.2⟩ = v x.1 from q2 (sub_zero _) (sub_self _)] at h1
  · have h0 : (⟨0, x.2⟩ : q8 R K) ∈ P := hP.mem_of_pow_mem 2 (by rw [i]; exact zero_mem P)
    have h1 : v x.1 + ⟨0, x.2⟩ ∈ P := add_mem hx h0
    rwa [show v x.1 + ⟨0, x.2⟩ = x from q2 (add_zero _) (zero_add _)] at h1
 have z4 : ringKrullDim (q8 R K) = ringKrullDim R := Order.krullDim_eq_of_orderIso
   { toFun := fun P ↦ ⟨P.1.comap v, let _ := P.2; Ideal.IsPrime.comap v⟩
     invFun := fun q ↦ ⟨q.1.comap t, let _ := q.2; Ideal.IsPrime.comap t⟩
     left_inv := fun P ↦ PrimeSpectrum.ext <| Ideal.ext fun x ↦ by
      have h0 : (⟨0, x.2⟩ : q8 R K) ∈ P.1 := P.2.mem_of_pow_mem 2
       (by rw [i]; exact zero_mem P.1)
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have h1 : v x.1 + ⟨0, x.2⟩ ∈ P.1 := add_mem hx h0
        rwa [show v x.1 + ⟨0, x.2⟩ = x from q2 (add_zero _) (zero_add _)] at h1
      · have h1 : x - ⟨0, x.2⟩ ∈ P.1 := sub_mem hx h0
        rwa [show x - ⟨0, x.2⟩ = v x.1 from q2 (sub_zero _) (sub_self _)] at h1
     right_inv := fun _ ↦ PrimeSpectrum.ext rfl
     map_rel_iff' := fun {P1 P2} ↦ by
      obtain ⟨q₁, _, h₁⟩ := p P1.1 P1.2; obtain ⟨q₂, _, h₂⟩ := p P2.1 P2.2
      refine ⟨fun h x hx ↦ ?_, fun h _ hr ↦ h hr⟩
      have hx1 : v x.1 ∈ P1.1 := by rw [h₁] at hx ⊢; exact hx
      have z5 : v x.1 ∈ P2.1 := h hx1
      rw [h₂] at z5 ⊢; exact z5 }
 have e : ¬ IsReduced (q8 R K) := fun hr ↦ one_ne_zero (cga q8.snd (hr.eq_zero ⟨0, 1⟩ ⟨2, i 1⟩))
 have f : ¬ IsVonNeumannRegularRing (q8 R K) := fun hv ↦ by
  obtain ⟨s, hs⟩ := hv ⟨0, 1⟩; rw [i 1, mul_zero] at hs; exact one_ne_zero (cga q8.snd hs)
 have z2 : ∀ m : Idl (q8 R K), m.IsMaximal → m ∈ associatedPrimes (q8 R K) (q8 R K) :=
   fun m hm ↦ by
  have _ := g; have _ := l
  have d : m = (maximalIdeal R).comap t := by
   have hM : ((maximalIdeal R).comap t).IsPrime :=
    let _ := (maximalIdeal.isMaximal R).isPrime; Ideal.IsPrime.comap t
   obtain ⟨q, hq, hmq⟩ := p m hm.isPrime
   exact hm.eq_of_le hM.ne_top fun x hx ↦ IsLocalRing.le_maximalIdeal hq.ne_top (by rwa [hmq] at hx)
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨hm.isPrime, ⟨0, 1⟩, Ideal.ext fun x ↦ ?_⟩
  rw [d, Ideal.mem_comap, ← hε_ker, RingHom.mem_ker, Submodule.mem_colon_singleton, smul_eq_mul,
   mem_bot]
  refine ⟨fun (h : ε x.1 = 0) ↦ q2 (mul_zero x.1)
    (show ε x.1 * 1 + ε 0 * x.2 = 0 by rw [h, map_zero, zero_mul, zero_mul, add_zero]),
   fun h ↦ ?_⟩
  have hs : ε x.1 * 1 + ε 0 * x.2 = 0 := cga q8.snd h
  rw [mul_one, map_zero, zero_mul, add_zero] at hs; exact hs
 exact ⟨l, g, z4, e, f, p, z2⟩

private lemma qao {A K : Type u} [CRg A] [Field K] (φ : A →+* K) (hφ : Surjective φ) :
  let p : Idl A := RingHom.ker φ
  ∃ (hp : p.IsMaximal),
   let _ : p.IsPrime := hp.isPrime
   ∃ ε : LAp p →+* K, Surjective ε ∧ RingHom.ker ε = maximalIdeal (LAp p) ∧ ∀ a : A, ε
    (algebraMap A (LAp p) a) = φ a := by
 intro p; have hp : p.IsMaximal := ker_isMaximal_of_surjective φ hφ
 refine ⟨hp, ?_⟩
 let _ : p.IsPrime := hp.isPrime
 let ε : LAp p →+* K := IsLocalization.lift fun s : p.primeCompl ↦ IsUnit.mk0 (φ s.1) s.2
 refine ⟨ε, fun c ↦ let ⟨a, ha⟩ := hφ c; ⟨algebraMap A _ a, (lift_eq _ a).trans ha⟩, Ideal.ext
  fun z ↦ ?_, fun a ↦ lift_eq _ a⟩
 obtain ⟨a, s, rfl⟩ := exists_mk'_eq p.primeCompl z; have hs : φ s.1 ≠ 0 := s.2
 have hε : ε (mk' _ a s) = φ a * (φ s.1)⁻¹ := by
  apply mul_right_cancel₀ hs
  rw [inv_mul_cancel_right₀ hs, ← show ε (algebraMap A _ s.1) = φ s.1 from lift_eq _ s.1, ←
   map_mul, IsLocalization.mk'_spec, lift_eq]
 rw [RingHom.mem_ker, hε, mul_eq_zero, or_iff_left (inv_ne_zero hs), mk'_mem_maximal_iff _ p]; rfl

theorem exists_noetherian_no_finite_flatDimOne_not_flat_derived_invariant (K : Type u) [Field K] :
    ∃ (k₃ : Type u) (_ : CommRing k₃),
      IsNoetherianRing k₃ ∧ IsLocalRing k₃ ∧ ringKrullDim k₃ = 2 ∧
      IsModuleFiniteFlatDerivedInvariant k₃ ∧ HasLittleFinitisticFlatDimZero k₃ ∧
      (∀ (M : Type u) [AddCommGroup M] [Module k₃ M] [Module.Finite k₃ M], ¬ HasFlatDimOne k₃ M) ∧
      ¬ IsFlatDerivedInvariant k₃ := by
 let φ₁ : Pol K →+* K := Polynomial.evalRingHom 0
 let φ₂ : Pol (Pol K) →+* K := φ₁.comp (Polynomial.evalRingHom 0)
 have hφ₂ : Surjective φ₂ := fun c ↦ ⟨Polynomial.C (Polynomial.C c), by simp [φ₂, φ₁]⟩
 obtain ⟨hP, ε, hε_surj, hε_ker, _⟩ := qao φ₂ hφ₂; let p1 : Idl (Pol K) := RingHom.ker φ₁
 let P : Idl (Pol (Pol K)) := RingHom.ker φ₂
 have _ : p1.IsMaximal := ker_isMaximal_of_surjective φ₁
  fun c ↦ ⟨Polynomial.C c, Polynomial.eval_C⟩
 have _ : P.IsMaximal := hP; have _ : P.IsPrime := hP.isPrime; let R := LAp P; let k₃ := q8 R K
 let _ : CRg k₃ := qbf ε; obtain ⟨w, p, d, _, _, _, t⟩ := qbA ε hε_surj hε_ker
 have _ := w; have _ := p
 have l : ringKrullDim k₃ = 2 := by
  have _ : p1.LiesOver (⊥ : Idl K) := ⟨lAs (fun (c : K) h ↦ by
     rw [Ideal.mem_bot.mp h]; exact Ideal.zero_mem _)
    fun c (hc : eval 0 (Polynomial.C c) = 0) ↦ Ideal.mem_bot.mpr
     (Polynomial.eval_C.symm.trans hc)⟩
  have _ : P.LiesOver p1 := ⟨Ideal.ext fun f ↦ by simp [P, p1, φ₂, φ₁]⟩
  have j : (⊥ : Idl K).height = 0 := Ideal.height_bot (R := K)
  have hh1 : p1.height = 1 := by
   rw [Polynomial.height_eq_height_add_one (⊥ : Idl K) p1, j, zero_add]
  have hh2 : P.height = 2 := by
   rw [Polynomial.height_eq_height_add_one p1 P, hh1]; rfl
  rw [d, IsLocalization.AtPrime.ringKrullDim_eq_height P R, hh2]; rfl
 have y := noetherian_moduleFinite_flat_derived_invariant_iff k₃
 have hmf : IsModuleFiniteFlatDerivedInvariant k₃ := (y.out 1 0).mp t
 have m : HasLittleFinitisticFlatDimZero k₃ := (y.out 1 2).mp t
 have n : ∀ (M : Type u) [ACG M] [Module k₃ M] [MFn k₃ M], ¬ HasFlatDimOne k₃
   M := (y.out 1 3).mp t
 have g : ¬ FDI k₃ := fun e ↦ by
  let q₀ : Idl (Pol (Pol K)) := RingHom.ker (Polynomial.evalRingHom (0 : Pol K))
  have b : q₀.IsPrime := RingHom.ker_isPrime (Polynomial.evalRingHom (0 : Pol K))
  have r : Disjoint (P.primeCompl : Set (Pol (Pol K))) q₀ := Set.disjoint_left.mpr
   fun f hf (hfq : eval 0 f = 0) ↦ hf
    (show φ₁ (eval 0 f) = 0 by rw [hfq, map_zero])
  let qR : Idl R := q₀.map (algebraMap _ R)
  have hqR : qR.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl R q₀ b r
  let v : k₃ →+* R :=
   { toFun := q8.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
     map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let Q : Idl k₃ := qR.comap v; have hQp : Q.IsPrime := let _ := hqR; Ideal.IsPrime.comap v
  have o := (noetherian_flat_derived_invariant_iff k₃).mp e Q hQp
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at o; obtain ⟨_, z, a⟩ := o
  let yR : R := algebraMap (Pol (Pol K)) R Polynomial.X
  have hyQ : (⟨yR, 0⟩ : k₃) ∈ Q := Ideal.mem_map_of_mem _ (show Polynomial.X ∈ q₀ by simp [q₀])
  have s : yR ≠ 0 := fun h0 ↦ Polynomial.X_ne_zero
   ((IsLocalization.injective R P.primeCompl_le_nonZeroDivisors)
    (h0.trans (map_zero _).symm))
  have hyz : (⟨yR, 0⟩ : k₃) * z = 0 := by
   have : (⟨yR, 0⟩ : k₃) ∈ (⊥ : Sbm k₃ k₃).colon {z} := a ▸ hyQ
   simpa [Submodule.mem_colon_singleton] using this
  have hz1 : z.1 = 0 := (mul_eq_zero.mp (cga q8.fst hyz)).resolve_left s
  let xR : R := algebraMap (Pol (Pol K)) R (Polynomial.C Polynomial.X)
  have hxε : ε xR = 0 := by
   rw [← RingHom.mem_ker, hε_ker]
   exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mpr (by simp [P, φ₂, φ₁])
  have hxQ : (⟨xR, 0⟩ : k₃) ∈ Q := a.symm ▸ (Submodule.mem_colon_singleton.mpr <|
   show (⟨xR, 0⟩ : k₃) * z = 0 from q2 (show xR * z.1 = 0 by rw [hz1, mul_zero])
    (show ε xR * z.2 + ε z.1 * 0 = 0 by simp [hxε]))
  have i : Polynomial.C (Polynomial.X : Pol K) ∈ q₀ := by
   have hc : qR.comap (algebraMap (Pol (Pol K)) R) = q₀ :=
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl R b r
   exact hc ▸ (show xR ∈ qR from hxQ)
  exact Polynomial.X_ne_zero (Polynomial.eval_C.symm.trans i)
 exact ⟨k₃, inferInstance, w, p, l, hmf, m, n, g⟩

theorem not_flat_derived_invariant_iff_no_finite_flatDimOne :
    ¬ (∀ (k : Type u) [CommRing k], IsFlatDerivedInvariant k ↔
        ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module.Finite k M], ¬ HasFlatDimOne k M) :=
 fun h ↦ by
  let _ : Zero (ULift.{u} ℚ) := ⟨⟨0⟩⟩; let _ : One (ULift.{u} ℚ) := ⟨⟨1⟩⟩
  let _ : Add (ULift.{u} ℚ) := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩
  let _ : Neg (ULift.{u} ℚ) := ⟨fun a ↦ ⟨-a.1⟩⟩
  let _ : Sub (ULift.{u} ℚ) := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩
  let _ : Mul (ULift.{u} ℚ) := ⟨fun a b ↦ ⟨a.1 * b.1⟩⟩
  let _ : Inv (ULift.{u} ℚ) := ⟨fun a ↦ ⟨a.1⁻¹⟩⟩
  let _ : Div (ULift.{u} ℚ) := ⟨fun a b ↦ ⟨a.1 / b.1⟩⟩
  let _ : SMul ℕ (ULift.{u} ℚ) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
  let _ : SMul ℤ (ULift.{u} ℚ) := ⟨fun n a ↦ ⟨n • a.1⟩⟩
  let _ : SMul ℚ≥0 (ULift.{u} ℚ) := ⟨fun q a ↦ ⟨q • a.1⟩⟩
  let _ : SMul ℚ (ULift.{u} ℚ) := ⟨fun q a ↦ ⟨q • a.1⟩⟩
  let _ : Pow (ULift.{u} ℚ) ℕ := ⟨fun a n ↦ ⟨a.1 ^ n⟩⟩
  let _ : Pow (ULift.{u} ℚ) ℤ := ⟨fun a n ↦ ⟨a.1 ^ n⟩⟩
  let _ : NatCast (ULift.{u} ℚ) := ⟨fun n ↦ ⟨n⟩⟩
  let _ : IntCast (ULift.{u} ℚ) := ⟨fun n ↦ ⟨n⟩⟩
  let _ : NNRatCast (ULift.{u} ℚ) := ⟨fun q ↦ ⟨q⟩⟩
  let _ : RatCast (ULift.{u} ℚ) := ⟨fun q ↦ ⟨q⟩⟩
  let fQ : Field (ULift.{u} ℚ) := ULift.down_injective.field ULift.down
   rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
   (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
   (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
   (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨k3, ck, _, _, _, _, _, z, y⟩ :=
   @exists_noetherian_no_finite_flatDimOne_not_flat_derived_invariant (ULift.{u} ℚ) fQ
  let _ := ck; exact y ((h k3).mpr z)

end Mathoverflow338772

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338772.main) :=
  Mathoverflow338772.not_flat_derived_invariant_iff_no_finite_flatDimOne.{0}
