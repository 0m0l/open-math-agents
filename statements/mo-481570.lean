import Mathlib

/-!
# Failure of coherent descent to the generic point of an irreducible scheme

Source: https://mathoverflow.net/questions/481570/equivalence-of-two-categories

The affine counterexample is the square-zero extension of the integers by
countably many copies of each prime field. The generic local ring is the
rational field. Coherence on an affine chart is expressed using global
sections, the affine equivalence for quasi-coherent sheaves, and the local
finite-generation test for the module of sections and the kernels of maps
from finite free modules. The canonical pullback is tensor product along the
displayed map to the generic local ring. Standard opens are cofinal among
neighborhoods, so it suffices to exclude the rank-one rational object on them.
-/

open Set Function AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

namespace OMA.S_mo_481570
noncomputable section

abbrev I := Nat.Primes × ℕ

abbrev V := Π₀ i : I, ZMod i.1.val

def intUnop : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := mul_comm _ _

instance : Module ℤᵐᵒᵖ V := Module.compHom V intUnop

instance : IsCentralScalar ℤ V := ⟨fun _ _ ↦ rfl⟩

abbrev A := TrivSqZeroExt ℤ V

def base : A →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ V).toRingHom

def gen : A →+* ℚ := (Int.castRingHom ℚ).comp base

def gAway (s : A) (hs : s.fst ≠ 0) : Localization.Away s →+* ℚ := by
  apply IsLocalization.Away.lift (g := gen) s
  apply isUnit_iff_ne_zero.mpr
  change (s.fst : ℚ) ≠ 0
  exact_mod_cast hs

/-- The ordinary generic point of the corresponding affine spectrum. -/
def eta : PrimeSpectrum A := ⟨RingHom.ker base, RingHom.ker_isPrime base⟩

def etaAway (s : A) (hs : s.fst ≠ 0) : PrimeSpectrum (Localization.Away s) :=
  ⟨RingHom.ker (gAway s hs), RingHom.ker_isPrime (gAway s hs)⟩

abbrev XScheme := Spec (CommRingCat.of A)

def awayChart (s : A) :
    Scheme.Opens.toScheme (X := XScheme) (PrimeSpectrum.basicOpen s) ≅
      Spec (CommRingCat.of (Localization.Away s)) :=
  basicOpenIsoSpecAway (R := CommRingCat.of A) s

/-- Coherence on an affine is tested on its module by finite generation and finite
generation of the kernels of maps from finite free modules. -/
def AffineCoherent {B : Type} [CommRing B] (P : ModuleCat B) : Prop :=
  Module.Finite B P ∧
    ∀ (F : Type) [AddCommGroup F] [Module B F] [Module.Free B F] [Module.Finite B F]
      (f : F →ₗ[B] P), f.ker.FG

/-- A cover by standard opens where the localized module is finitely generated. -/
def LocallyFinite {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ p : PrimeSpectrum R, ∃ f ∉ p.asIdeal,
    Module.Finite (Localization.Away f) (LocalizedModule.Away f M)

/-- The local affine test for a coherent sheaf, expressed using the localized module of
sections and of the kernel of each map from a finite free module. -/
def LocalAffineCoherent {B : Type} [CommRing B] (P : ModuleCat B) : Prop :=
  LocallyFinite (R := B) P ∧
    ∀ (F : Type) [AddCommGroup F] [Module B F] [Module.Free B F] [Module.Finite B F]
      (f : F →ₗ[B] P), LocallyFinite (R := B) f.ker

/-- The affine chart version of the category of coherent sheaves. The global sections
functor identifies its objects with coherent modules over the coordinate ring. -/
def AffineCohSheaf {B : Type} [CommRing B] (F : (Spec (CommRingCat.of B)).Modules) : Prop :=
  F.IsQuasicoherent ∧ LocalAffineCoherent ((AlgebraicGeometry.moduleSpecΓFunctor (R := CommRingCat.of B)).obj F)

def genericPullback (s : A) (hs : s.fst ≠ 0) (P : ModuleCat (Localization.Away s)) : Type :=
  letI : Algebra (Localization.Away s) ℚ := (gAway s hs).toAlgebra
  ℚ ⊗[Localization.Away s] P

set_option maxHeartbeats 1200000 in
theorem main :
    IsGenericPoint eta (Set.univ : Set XScheme) ∧
    Nonempty ((XScheme.presheaf.stalk eta) ≃+* ℚ) ∧
    AffineCoherent (ModuleCat.of ℚ ℚ) ∧
    (∀ U : XScheme.Opens, eta ∈ U →
      ∃ s : A, s.fst ≠ 0 ∧ PrimeSpectrum.basicOpen s ≤ U) ∧
    (∀ s : A, Nonempty (Scheme.Opens.toScheme (X := XScheme) (PrimeSpectrum.basicOpen s) ≅
        Spec (CommRingCat.of (Localization.Away s)))) ∧
    (∀ (s : A) (hs : s.fst ≠ 0),
      PrimeSpectrum.comap (algebraMap A (Localization.Away s)) (etaAway s hs) = eta ∧
      (∀ a : A, gAway s hs (algebraMap A (Localization.Away s) a) = gen a) ∧
      ∀ F : (Spec (CommRingCat.of (Localization.Away s))).Modules, AffineCohSheaf F →
        ¬ Nonempty (genericPullback s hs ((AlgebraicGeometry.moduleSpecΓFunctor
          (R := CommRingCat.of (Localization.Away s))).obj F) ≃ ℚ)) := by
  sorry

end
end OMA.S_mo_481570
