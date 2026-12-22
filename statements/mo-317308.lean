import Mathlib

/-!
# Non reduced projective schemes

Source: https://mathoverflow.net/questions/317308
Asked by Hephaistos.

Does a separated Noetherian scheme over the complex numbers have to be
projective over the complex numbers if its associated reduced scheme is
projective over the complex numbers?

The base is the spectrum of the complex numbers because Hephaistos clarifies
that they need this for schemes over the field of complex numbers
(https://mathoverflow.net/questions/317308/non-reduced-projective-schemes#comment-792052).
The universe lift just places this field in the universe of the
schemes. Separatedness and Noetherianity are the scheme properties from the
opening sentence. The associated reduced scheme is the closed subscheme cut
out by the nilradical, with its structure map induced from that of the original
scheme. In the question, projective means admitting a closed immersion into
finite-dimensional projective space over that same field.

Not stated here: the follow-up asking for minimal conditions on the scheme,
which does not specify a single claim.

Naf gives the negative resolution via first-order deformations of projective
abelian varieties of dimension greater than one.
https://mathoverflow.net/questions/317308/non-reduced-projective-schemes#comment-792064

Lean checks confirmed that the homogeneous coordinate counts in dimensions
zero, one and two are one, two and three, respectively. The identity immersion
witnesses projectivity of each projective space. For already reduced schemes,
the two projectivity predicates agree via the reduction isomorphism.
-/

namespace OMA.S_mo_317308

open AlgebraicGeometry CategoryTheory

universe u

noncomputable abbrev ComplexBase : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

noncomputable def projectiveSpace (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℂ)) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℂ))

noncomputable def projectiveSpaceToBase (n : ℕ) :
    projectiveSpace.{u} n ⟶ ComplexBase.{u} := by
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℂ)) :=
    MvPolynomial.gradedAlgebra
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℂ)
  let constants := algebraMap (ULift.{u} ℂ) (grading 0)
  exact Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants)

def ProjectiveOverComplex {X : Scheme.{u}} (f : X ⟶ ComplexBase.{u}) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace.{u} n),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase.{u} n = f

theorem main :
    ∀ (X : Scheme.{u}) (f : X ⟶ ComplexBase.{u}),
      X.IsSeparated → IsNoetherian X →
      ProjectiveOverComplex (X.nilradical.subschemeι ≫ f) →
      ProjectiveOverComplex f := by
  sorry

end OMA.S_mo_317308
