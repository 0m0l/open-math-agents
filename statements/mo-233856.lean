import Mathlib

namespace OMA.S_mo_233856

abbrev Coordinates (K : Type*) (N : ℕ) := Fin (N + 1) → K

abbrev Point (K : Type*) [Field K] (N : ℕ) :=
  Projectivization K (Coordinates K N)

variable {K : Type*} [Field K] {N : ℕ}

def puncturedCone (X : Set (Point K N)) : Set (Coordinates K N) :=
  {v | ∃ hv : v ≠ 0, Projectivization.mk K v hv ∈ X}

def coneIdeal (X : Set (Point K N)) : Ideal (MvPolynomial (Fin (N + 1)) K) :=
  MvPolynomial.vanishingIdeal K (puncturedCone X)

def IsProjective (X : Set (Point K N)) : Prop :=
  ∀ x : Point K N, x.rep ∈ MvPolynomial.zeroLocus K (coneIdeal X) → x ∈ X

def IsSmoothSubvariety (X : Set (Point K N)) : Prop :=
  let I := coneIdeal X
  I.IsPrime ∧
    ∀ v ∈ puncturedCone X, ∃ f : MvPolynomial (Fin (N + 1)) K,
      MvPolynomial.eval v f ≠ 0 ∧
      (∀ w ∈ MvPolynomial.zeroLocus K I,
        MvPolynomial.eval w f ≠ 0 → w ∈ puncturedCone X) ∧
      Algebra.Smooth K (Localization.Away (Ideal.Quotient.mk I f))

def OnSecant (x y z : Point K N) : Prop :=
  x ≠ y ∧ z.submodule ≤ x.submodule ⊔ y.submodule

def secantRepresentatives (X Y : Set (Point K N)) :
    Set (Fin 3 × Fin (N + 1) → K) :=
  {v | ∃ hv : ∀ i : Fin 3, Function.curry v i ≠ 0,
    let p (i : Fin 3) := Projectivization.mk K (Function.curry v i) (hv i)
    p 0 ∈ X ∧ p 1 ∈ Y ∧ OnSecant (p 0) (p 1) (p 2)}

def secantIncidenceClosure (X Y : Set (Point K N)) (p : Fin 3 → Point K N) : Prop :=
  p 0 ∈ X ∧ p 1 ∈ Y ∧
    Function.uncurry (fun i => (p i).rep) ∈
      MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K (secantRepresentatives X Y))

def join (X Y : Set (Point K N)) : Set (Point K N) :=
  {z | ∃ p : Fin 3 → Point K N, secantIncidenceClosure X Y p ∧ p 2 = z}

def InEmbeddedTangent (X : Set (Point K N)) (y z : Point K N) : Prop :=
  ∀ f ∈ coneIdeal X,
    ∑ i : Fin (N + 1), MvPolynomial.eval y.rep (MvPolynomial.pderiv i f) * z.rep i = 0

/--
MathOverflow 233856, Basic facts about the join of two varieties, by JosuaJones.
https://mathoverflow.net/questions/233856

Part (i). If a point of the join of X and Y lies on no line through distinct points
x in X and y in Y, it lies in the embedded projective tangent space to X at some
point of Y.

The opening sentence about a smooth subvariety of a smooth projective variety in
projective N-space is read in the classical sense of reduced irreducible varieties
over an algebraically closed field of arbitrary characteristic. X is closed and
the subvariety Y is locally closed, allowing closed subvarieties and equality.
Projective points are lines in the coordinate vector space of dimension N + 1.
Smoothness is expressed on principal affine opens covering the punctured cone.
The punctured cone is locally a product of a projective chart with the
multiplicative group, so this tests smoothness of the projective subvariety.

The displayed definition of the secant incidence uses Zariski closure in the
product X times Y times projective space. On a chart in each factor, choosing a
nonzero coordinate identifies the lift to vector representatives with the chart
times three independent invertible scalars. Hence the affine Zariski closure of
all such representatives gives the closure in the projective product after
restricting back to the specified factors. The join is its third projection, as
in the sentence defining S(X,Y). In part (i), T_y X is the projectivization of
the vector tangent space of the affine cone at a nonzero lift of y. The
differential of each polynomial in the cone ideal cuts out that vector space.

Not stated here: part (ii), the separate open-set assertion about the join.

Controls: for X = Y a point the incidence is empty. For a twisted cubic with
Y = {[1:0:0:0]}, enumerating the secant lines through Y over the five-element
field gave no [0:1:0:0]. The evaluated gradients of the three quadric
generators cut out precisely the line through [1:0:0:0] and [0:1:0:0].
These finite-field comparisons check the line and tangent equations.
The polynomial family with representatives (1,t,t²,t³), (1,0,0,0) and
(0,1,t,t²) specializes to the latter point in the third coordinate at t = 0.
-/
theorem main :
    ∀ {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
      (X Y : Set (Point K N)),
      Y ⊆ X → IsProjective X → IsSmoothSubvariety X → IsSmoothSubvariety Y →
      ∀ z ∈ join X Y,
        (¬ ∃ x ∈ X, ∃ y ∈ Y, OnSecant x y z) →
        ∃ y ∈ Y, InEmbeddedTangent X y z := by
  sorry

end OMA.S_mo_233856
