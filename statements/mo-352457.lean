import Mathlib

/-!
# Good reduction of finite etale covers of abelian varieties

Source: https://mathoverflow.net/questions/352457
Asked by Pat. Credit: @evnsnclr.

For a discrete valuation ring R with fraction field K, let A be an abelian variety
over K with good reduction. Does every finite etale morphism X → A with X
geometrically connected over K have a source X with good reduction over R?

The opening sentence quantifies over DVRs. Its parenthetical suggestion about
residue characteristic zero is optional, so the residue characteristic is unrestricted.
The phrase abelian variety over K uses the smooth, proper, geometrically connected
commutative group scheme convention. The hypothesis of good reduction for A uses
its usual meaning for abelian varieties, as in the reference to Neron–Ogg–Shafarevich:
an abelian scheme over R with generic fiber isomorphic to A as a group scheme.
For X, the parenthetical after the main question specifies a smooth proper scheme model,
with generic fiber isomorphic to X over K. Both generic fibers are formed by pullback
along Spec K → Spec R. The finite etale map is over K, as in the opening paragraph.

Not stated here: The request for an explicit elliptic curve torsor over the rationals
is a separate counterexample request. The potential good reduction paragraph gives
background to the main question.

For the control suggested by Felipe Voloch, the cover of y² = x³ − x adjoins
a square root of 3x to the function field. The resulting double cover extends
over x = 0 and the point at infinity, where x has a double zero and a double pole.
I enumerated the four projective points of the cubic over the field of three
elements and checked the homogeneous gradient at each. For the 3092 distinct
rationals a/b with |a| ≤ 50 and 1 ≤ b ≤ 50 excluding −1, 0 and 1, I compared
the parity of the 3-adic valuations of x³ − x and 3x. At least one was odd in
each test. At x = 0 and infinity, the rescaled square equations specialize to
−3 and 3, respectively. The obstruction uses only that 3 has valuation one,
as it would at a generic point of the reduced special fiber of a smooth proper model.
https://mathoverflow.net/posts/comments/884084
-/

namespace OMA.S_mo_352457

open AlgebraicGeometry CategoryTheory

universe u

noncomputable abbrev genericPointMap (R K : Type u) [CommRing R] [Field K]
    [Algebra R K] : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

def IsAbelianScheme {S : Scheme.{u}} (A : CommGrp (Over S)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

def AbelianGoodReduction {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (A : CommGrp (Over (Spec (CommRingCat.of K)))) : Prop :=
  ∃ M : CommGrp (Over (Spec (CommRingCat.of R))),
    IsAbelianScheme M ∧
      Nonempty ((Over.pullback (genericPointMap R K)).mapCommGrp.obj M ≅ A)

def GoodReduction {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    (X : Over (Spec (CommRingCat.of K))) : Prop :=
  ∃ M : Over (Spec (CommRingCat.of R)),
    Smooth M.hom ∧ IsProper M.hom ∧
      Nonempty ((Over.pullback (genericPointMap R K)).obj M ≅ X)

theorem main :
    ∀ (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
      [IsFractionRing R K],
      IsDiscreteValuationRing R →
      ∀ (A : CommGrp (Over (Spec (CommRingCat.of K)))),
        IsAbelianScheme A → AbelianGoodReduction (R := R) A →
        ∀ (X : Over (Spec (CommRingCat.of K))) (f : X ⟶ A.X),
          IsFinite f.left → Etale f.left → GeometricallyConnected X.hom →
          GoodReduction (R := R) X := by
  sorry

end OMA.S_mo_352457
