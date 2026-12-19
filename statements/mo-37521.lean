import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Polynomial

namespace OMA.S_mo_37521

noncomputable section

abbrev Poly2 (R : Type) [CommRing R] := Polynomial (Polynomial R)

def coefficients (R : Type) [CommRing R] : R →+* Poly2 R :=
  Polynomial.C.comp Polynomial.C

def polyX (R : Type) [CommRing R] : Poly2 R := Polynomial.C Polynomial.X
def polyY (R : Type) [CommRing R] : Poly2 R := Polynomial.X

def equation {R : Type} [CommRing R] (a : R) : Poly2 R :=
  polyX R * polyY R - coefficients R a

def CurveRing {R : Type} [CommRing R] (a : R) :=
  Poly2 R ⧸ Ideal.span {equation a}

instance {R : Type} [CommRing R] (a : R) : CommRing (CurveRing a) :=
  inferInstanceAs (CommRing (Poly2 R ⧸ Ideal.span {equation a}))

def quotientMap {R : Type} [CommRing R] (a : R) : Poly2 R →+* CurveRing a :=
  Ideal.Quotient.mk (Ideal.span {equation a})

def scalar {R : Type} [CommRing R] (a : R) : R →+* CurveRing a :=
  (quotientMap a).comp (coefficients R)

def cx {R : Type} [CommRing R] (a : R) : CurveRing a := quotientMap a (polyX R)
def cy {R : Type} [CommRing R] (a : R) : CurveRing a := quotientMap a (polyY R)

variable {R : Type} [CommRing R]

abbrev catScalar (a : R) : CommRingCat.of R ⟶ CommRingCat.of (CurveRing a) :=
  CommRingCat.ofHom (R := R) (S := CurveRing a) (scalar a)

def cut (t : R) : CurveRing (0 : R) := 1 - scalar (0 : R) t * cx 0

abbrev Punctured (t : R) := Localization.Away (cut t)

def punctScalar (t : R) : R →+* Punctured t :=
  (algebraMap (CurveRing (0 : R)) (Punctured t)).comp (scalar (0 : R))

abbrev catPunctScalar (t : R) : CommRingCat.of R ⟶ CommRingCat.of (Punctured t) :=
  CommRingCat.ofHom (R := R) (S := Punctured t) (punctScalar t)

abbrev BaseRing := Polynomial ℂ
abbrev parameter : BaseRing := Polynomial.X

abbrev Line : Scheme := Spec (CommRingCat.of BaseRing)
abbrev Point : Scheme := Spec (CommRingCat.of ℂ)

def standardFamily : Spec (CommRingCat.of (CurveRing parameter)) ⟶ Line :=
  Spec.map (catScalar parameter)

def exampleFamily : Spec (CommRingCat.of (Punctured parameter)) ⟶ Line :=
  Spec.map (catPunctScalar parameter)

def originMap : Point ⟶ Line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ)))

def zeroNode : Scheme := Spec (CommRingCat.of (CurveRing (0 : ℂ)))

/--
The whole-fibre Zariski pullback assertion at https://mathoverflow.net/questions/37521
is false. In the constant nodal family over the complex affine line, take the principal
open defined by the invertibility of 1 - t*x. Its fibre at t = 0 is the required affine
node. Over every nonempty base open, this faithfully flat family cannot be pulled back
from the family with equation x*y = t.
-/
theorem main :
    Flat exampleFamily ∧ Surjective exampleFamily ∧
    Nonempty (pullback exampleFamily originMap ≅ zeroNode) ∧
    (∀ (U : Line.Opens), (∃ p : Line, p ∈ U) → ∀ (f : U.toScheme ⟶ Line)
      (h : pullback exampleFamily U.ι ⟶ Spec (CommRingCat.of (CurveRing parameter))),
      ¬ IsPullback h (pullback.snd exampleFamily U.ι) standardFamily f) := by
  sorry

end

end OMA.S_mo_37521
