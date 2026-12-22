import Mathlib

/-!
# Existence of ample divisor with smooth image

Source https://mathoverflow.net/questions/353550, asked by safety stegosaurus.
Credit @evnsnclr.

For a proper, generically finite morphism between smooth projective varieties,
does the source have an irreducible ample divisor whose reduced image is a
smooth divisor of the target?

* The opening sentence uses smooth projective varieties. We use integral
  schemes over a common field, smooth over that field and projective via a
  closed immersion into ordinary projective space. The field is arbitrary
  since the question specifies no field.
* In that sentence, generically finite means dominant and finite over some
  nonempty open of the target. For a proper dominant map of varieties this
  is equivalent to a finite extension of function fields.
  https://stacks.math.columbia.edu/tag/02NV
* The request for an irreducible ample divisor and the discussion of blow-up
  centers indicate the positive-dimensional convention. We exclude dimension
  zero, where there are no prime divisors, and include curves.
  https://mathoverflow.net/questions/353550#comment887429_353550
* An irreducible divisor is a prime divisor, represented by an integral closed
  subscheme of codimension one. Smooth varieties are regular, so these are
  effective Cartier divisors. Ampleness is expressed by a positive multiple
  being a coordinate hyperplane section for some projective embedding. Indeed,
  a positive tensor power of the ample line bundle is very ample, and its
  canonical section cutting out that multiple can be chosen as a coordinate.
  https://stacks.math.columbia.edu/tag/0B44
* The phrase `with the induced reduced scheme structure` and the clarification
  in the comments give the full reduced image. The radical of the ideal of
  the scheme-theoretic image defines this image since the morphism is proper.
  Smoothness of this divisor is over the same field.
  https://mathoverflow.net/questions/353550#comment886920_353550

Controls run: for the identity on the projective plane over the field with
five elements, counted 31 normalized projective points and 6 on the coordinate
line, leaving 25 points on the affine chart as expected. For a surface check,
consider three successive point blow-ups of the plane, with the last center
at the intersection of the first two exceptional curves. In the two charts
of the last blow-up the composite is given by `x = uv`, `y = u²v`, where
`(u,v) = (r,rt)` or `(rt,r)`. Evaluated all 250 first-order lifts of
the last exceptional curve in those two charts over the dual numbers of the
field with five elements. Each maps to the constant origin, as predicted by
the vanishing of the differential there.
-/

namespace OMA.S_mo_353550

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

universe u

noncomputable scoped instance (k : Type u) [Field k] (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveStructure (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let constants : k →+* ↥(grading 0) :=
    (GradedRing.projZeroRingHom' grading).comp MvPolynomial.C
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants)

def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n),
    IsClosedImmersion i ∧ i ≫ projectiveStructure k n = p

noncomputable def coordinateHyperplane (k : Type u) [Field k] (n : ℕ) :
    (projectiveSpace k n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      (MvPolynomial.X (0 : Fin (n + 1)))).compl

def IsAmpleDivisor {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) : Prop :=
  ∃ (m n : ℕ) (i : X ⟶ projectiveSpace k n),
    0 < m ∧ IsClosedImmersion i ∧ i ≫ projectiveStructure k n = p ∧
      (coordinateHyperplane k n).comap i = I ^ m

def IsPrimeDivisor {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  IsIntegral I.subscheme ∧
    ∃ x : X, coheight x = 1 ∧ closure ({x} : Set X) = (I.support : Set X)

def IsGenericallyFinite {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  IsDominant f ∧ ∃ U : Y.Opens, Nonempty U ∧ IsFinite (f ∣_ U)

theorem main :
    ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
      (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
      [IsIntegral X] [IsIntegral Y] [Smooth pX] [Smooth pY],
      IsProjectiveOver pX → IsProjectiveOver pY → 1 ≤ topologicalKrullDim X →
      ∀ (f : X ⟶ Y), f ≫ pY = pX → IsProper f → IsGenericallyFinite f →
        ∃ I : X.IdealSheafData, IsPrimeDivisor I ∧ IsAmpleDivisor pX I ∧
          let J := (I.map f).radical
          IsPrimeDivisor J ∧ Smooth (J.subschemeι ≫ pY) := by
  sorry

end OMA.S_mo_353550
