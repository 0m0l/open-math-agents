import Mathlib
/-! # If the normalization is affine, is it affine? (if quasiaffine)
Source: MathOverflow question 377840
For any commutative ring A and natural number k, let X be an open subscheme
of affine k-space over Spec A. If the pullback of X to the normalization
of Spec A is affine, then X is affine.
The normalization of Spec A is taken using the integral closure of the image
of A in the product of the fraction fields of A modulo its minimal primes. -/
namespace OMA.S_mo_377840

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def affineNormalization (A : CommRingCat) : Over (Spec A) :=
  let K := (p : ↥(minimalPrimes A)) → FractionRing (A ⧸ p.val)
  let f : A →+* K := Pi.ringHom fun p =>
    (algebraMap (A ⧸ p.val) (FractionRing (A ⧸ p.val))).comp (Ideal.Quotient.mk p.val)
  letI : Algebra A K := f.toAlgebra
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A (integralClosure A K))))

theorem main :
    ∀ (A : CommRingCat) (k : ℕ) (X : Scheme)
      (j : X ⟶ AffineSpace (ULift (Fin k)) (Spec A)),
      IsOpenImmersion j →
      IsAffine (pullback (j ≫ CategoryTheory.over _ (Spec A))
        (affineNormalization A).hom) →
      IsAffine X := by
  sorry

end OMA.S_mo_377840