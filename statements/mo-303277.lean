import Mathlib

/-!
# The canonical divisor of an arithmetic curve

Source: https://mathoverflow.net/questions/303277

A proper morphism with zero-dimensional fibers over an affine base has a finite
affine presentation. For a finite flat order `A` over `R`, finite duality on
the affine module categories gives `Hom_R(A, R)` as the relative canonical
module. Its fractional ideal in the generic field is the integral trace dual.
The absolute canonical module is `Hom_ℤ(A, ℤ)`. This is the coextension of
`Hom_ℤ(R, ℤ)`, and the absolute trace dual is the product of the relative trace
dual and the extended inverse different of the base.

A nonzero canonical fractional ideal represents a generalized canonical divisor.
It represents a Cartier divisor exactly when it is invertible. Extension of
the base fractional ideal represents pullback, so the comparison with pullback
is given by the relative factor in the product formula. Since the base inverse
different is invertible, the canonical sheaf agrees with the pullback as a
module precisely when the relative factor is free of rank one. The tensor
product below is the affine pullback. Cancellation uses the extension of the
different, without requiring the order to be normal or Gorenstein.
-/

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors TensorProduct

namespace OMA.S_mo_303277

noncomputable abbrev dualModule (R A : Type) [CommRing R] [CommRing A] [Algebra R A]
    (W : ModuleCat R) : ModuleCat A :=
  (ModuleCat.coextendScalars (algebraMap R A)).obj W

section

variable (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
variable [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L] [Algebra R L]
variable [IsScalarTower R K L] [IsScalarTower R A L]

/-- The integral trace dual of the order inside its generic field. -/
noncomputable def codifferent : Submodule A L := Submodule.traceDual R K 1

end

section

variable (R A K L : Type) [CommRing R] [CommRing A] [Algebra R A]
variable [Field K] [Algebra R K] [Field L] [Algebra A L] [Algebra K L]

/-- Extension of a fractional ideal of the base, as a submodule of the generic field. -/
noncomputable def extendBase (J : Submodule R K) : Submodule A L :=
  Submodule.span A (algebraMap K L '' (J : Set K))

end

theorem main :
    (∀ {X : Scheme} {R : CommRingCat} (f : X ⟶ Spec R) [IsProper f],
      (∀ y : Spec R, topologicalKrullDim (f.fiber y) ≤ 0) →
        ∃ (A : CommRingCat) (g : R ⟶ A) (e : X ≅ Spec A),
          g.hom.Finite ∧ f = e.hom ≫ Spec.map g) ∧
    (∀ (R A K L : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R]
      [IsIntegrallyClosed R] [CommRing A] [IsDomain A] [Algebra R A]
      [FaithfulSMul R A] [Module.Finite R A] [Field K] [Algebra R K]
      [IsFractionRing R K] [Field L] [Algebra A L] [IsFractionRing A L]
      [Algebra K L] [Algebra R L] [IsScalarTower R K L] [IsScalarTower R A L]
      [FiniteDimensional K L] [Algebra.IsSeparable K L],
        Nonempty (codifferent R A K L ≃ₗ[A] dualModule R A (ModuleCat.of R R)) ∧
          ∃ I : FractionalIdeal A⁰ L, (I : Submodule A L) = codifferent R A K L ∧ I ≠ 0) ∧
    (∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A],
      Nonempty (dualModule ℤ A (ModuleCat.of ℤ ℤ) ≅
        dualModule R A (dualModule ℤ R (ModuleCat.of ℤ ℤ)))) ∧
    (∀ (R A K L : Type) [CommRing R] [CommRing A] [IsDedekindDomain R] [Algebra R A]
      [Field K] [Algebra R K] [Algebra ℚ K] [IsFractionRing R K]
      [Field L] [Algebra A L] [Algebra K L] [Algebra R L] [Algebra ℚ L]
      [IsScalarTower ℤ ℚ K] [IsScalarTower ℤ ℚ L] [IsScalarTower ℚ K L]
      [IsScalarTower R K L] [IsScalarTower R A L] [IsScalarTower ℤ R K] [IsScalarTower ℤ A L]
      [FiniteDimensional ℚ K] [FiniteDimensional K L] [IsIntegralClosure R ℤ K]
      [Module.IsTorsionFree ℤ R],
        let D := (↑(differentIdeal ℤ R) : FractionalIdeal R⁰ K)
        let J := (↑D⁻¹ : Submodule R K)
        let E := extendBase R A K L J
        codifferent ℤ A ℚ L = codifferent R A K L * E ∧
        (IsFractionRing A L →
          E * extendBase R A K L (D : Submodule R K) = 1 ∧
          Nonempty ((A ⊗[R] J) ≃ₗ[A] E) ∧
          (Nonempty (codifferent ℤ A ℚ L ≃ₗ[A] (A ⊗[R] J)) ↔
            Nonempty (codifferent R A K L ≃ₗ[A] A)))) := by
  sorry

end OMA.S_mo_303277
