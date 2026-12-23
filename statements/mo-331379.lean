import Mathlib

/-!
# Localization and the sections of an affine scheme

Source: https://mathoverflow.net/questions/331379

The radical of each element's annihilator must be the radical of a
principal ideal. For each ideal `I`, every element of the cokernel of
the multiplication map from `R` to `Hom_R(I, R)` must be annihilated
by some element whose principal radical contains `I`.
-/

namespace OMA.S_mo_331379

open AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

universe u

variable {R : Type u} [CommRing R]

noncomputable def Sections (U : Opens (PrimeSpectrum R)) : Type u :=
  ↥(AlgebraicGeometry.StructureSheaf.sectionsSubalgebra R U)

noncomputable instance (U : Opens (PrimeSpectrum R)) : CommRing (Sections U) :=
  (AlgebraicGeometry.StructureSheaf.sectionsSubalgebra R U).toCommRing

noncomputable instance (U : Opens (PrimeSpectrum R)) : Algebra R (Sections U) :=
  (AlgebraicGeometry.StructureSheaf.sectionsSubalgebra R U).algebra

def denominators (U : Opens (PrimeSpectrum R)) : Submonoid R where
  carrier := {s | U ≤ basicOpen s}
  one_mem' := by
    change U ≤ basicOpen (1 : R)
    rw [basicOpen_one]
    exact le_top
  mul_mem' h₁ h₂ := by
    change _ ≤ basicOpen (_ * _)
    rw [basicOpen_mul]
    exact le_inf h₁ h₂

def annihilatorOf (a : R) : Ideal R where
  carrier := {s | s * a = 0}
  zero_mem' := zero_mul a
  add_mem' {x y} hx hy := by
    change (x + y) * a = 0
    rw [add_mul, show x * a = 0 from hx, show y * a = 0 from hy, add_zero]
  smul_mem' c s h := by
    change (c * s) * a = 0
    rw [mul_assoc, show s * a = 0 from h, mul_zero]

def principalRadical (s : R) : Ideal R :=
  (Ideal.span ({s} : Set R)).radical

def IdealCriterion (R : Type u) [CommRing R] : Prop :=
  (∀ a : R, ∃ s : R, s * a = 0 ∧ annihilatorOf a ≤ principalRadical s) ∧
  ∀ (I : Ideal R) (f : I →ₗ[R] R), ∃ s r : R, I ≤ principalRadical s ∧
    ∀ x : I, s * f x = r * x.1

def SectionLocalization (R : Type u) [CommRing R] : Prop :=
  ∀ U : Opens (PrimeSpectrum R), IsLocalization (denominators U) (Sections U)

theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R],
      (SectionLocalization R ↔ IdealCriterion R) ∧
      ((∀ I : Ideal R, ∃ s : R, I.radical = principalRadical s) →
        SectionLocalization R) := by
  sorry

end OMA.S_mo_331379
