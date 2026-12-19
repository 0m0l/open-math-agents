import Mathlib

/-!
# Birational smooth curves

MathOverflow question by user145520
https://mathoverflow.net/questions/340031

Credit: @evnsnclr

For every positive integer n, take two connected schemes that are smooth and
projective of relative dimension one over ℤ[1/n]. If their function fields
are isomorphic, must the schemes be isomorphic?

The opening sentence specifies a common base, represented by the spectrum of
the localization of ℤ at powers of n. Projective means that the structure
morphism factors through a closed immersion into a finite-dimensional projective
space over this affine base. Relative dimension one uses Mathlib's
`SmoothOfRelativeDimension 1`. Connectedness applies to the schemes as in
the opening sentence and allows geometrically disconnected generic fibers.

The question's reference to the function fields uses integrality, which follows
here because a smooth scheme over the regular base is regular and the schemes
are connected and locally Noetherian. Mathlib takes the integrality instances
explicitly to form the fields. The field isomorphism is a ring equivalence,
which automatically fixes the prime field ℚ. The concluding isomorphism is
of schemes as in the first paragraph. It automatically commutes with the maps
to the base, since the map from ℤ to global sections has a unique extension
to ℤ[1/n] whenever n is invertible there.

Not stated here: The remarks about n = 1 and positive genus, and the comment
asking about n = 3, concern special cases. The later comment about classifying
genus-zero models is a separate follow-up question.

For a genus-zero check at n = 11, the first prime in Will Sawin's answer,
compared the conic forms q₁ = x² + y² + yz + 3z² and
q₂ = x² + y² + 4z² + xy + xz. On the integer box [-3,3]³, substituting
(x + (y + z)/2, 2z, (y - z)/2) into q₁ agreed with q₂, and the forms
represented 1 at four and six vectors, respectively. Both Hessians had
determinant 22. Enumerating vectors modulo 2, 3, 5, 7 and 13 gave no nonzero
common zeros of either form and its partial derivatives. The squares modulo
11 exclude -1. https://mathoverflow.net/a/340165
-/

namespace OMA.S_mo_340031

open AlgebraicGeometry CategoryTheory

universe u

/-- The coordinate ring of the base, lifted to the universe of the schemes. -/
abbrev BaseRing (n : ℕ) : CommRingCat.{u} :=
  CommRingCat.of (ULift.{u} (Localization.Away (n : ℤ)))

noncomputable local instance (R : CommRingCat.{u}) (d : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R) :=
  MvPolynomial.gradedAlgebra

/-- Projective d-space over an affine base. -/
noncomputable def projectiveSpace (R : CommRingCat.{u}) (d : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R)

/-- The structure morphism of projective space, induced by constant polynomials. -/
noncomputable def projectiveSpaceProjection (R : CommRingCat.{u}) (d : ℕ) :
    projectiveSpace R d ⟶ Spec R :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) R 0)))

/-- Projectivity over an affine base. -/
def ProjectiveOverAffine {R : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec R) : Prop :=
  ∃ (d : ℕ) (i : X ⟶ projectiveSpace R d),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceProjection R d = f

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (X Y : Scheme.{u})
      [ConnectedSpace X] [ConnectedSpace Y] [IsIntegral X] [IsIntegral Y]
      (f : X ⟶ Spec (BaseRing n)) (g : Y ⟶ Spec (BaseRing n)),
      SmoothOfRelativeDimension 1 f → SmoothOfRelativeDimension 1 g →
      ProjectiveOverAffine f → ProjectiveOverAffine g →
      Nonempty (X.functionField ≃+* Y.functionField) → Nonempty (X ≅ Y) := by
  sorry

end OMA.S_mo_340031
