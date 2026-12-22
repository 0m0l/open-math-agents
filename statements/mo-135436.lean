import Mathlib

namespace OMA.S_mo_135436

open scoped BigOperators LinearAlgebra.Projectivization

/-- The exponent triples of the degree-d monomials in three variables. -/
abbrev DegreeMonomial (d : ℕ) := ↥(Finset.Nat.antidiagonalTuple 3 d)

abbrev Coefficients (d : ℕ) := DegreeMonomial d → ℂ

abbrev PlaneVector := Fin 3 → ℂ

/-- Evaluation of the homogeneous polynomial with coefficient vector f at p. -/
def evaluate {d : ℕ} (f : Coefficients d) (p : PlaneVector) : ℂ :=
  ∑ a : DegreeMonomial d, f a * ∏ j : Fin 3, p j ^ (a.val j)

/-- The inverse image of a projective set in the nonzero coefficient vectors. -/
def representatives {d : ℕ} (V : Set (ℙ ℂ (Coefficients d))) :
    Set (Coefficients d) :=
  {f | ∃ hf : f ≠ 0, Projectivization.mk ℂ f hf ∈ V}

/-- Zariski tangent space at x to the affine closure of X. -/
noncomputable def tangent {σ : Type*} [Fintype σ]
    (X : Set (σ → ℂ)) (x : σ → ℂ) : Submodule ℂ (σ → ℂ) :=
  ⨅ F : MvPolynomial.vanishingIdeal ℂ X,
    LinearMap.ker (∑ j : σ, MvPolynomial.eval x (MvPolynomial.pderiv j F.val) •
      LinearMap.proj j)

/-- The maximal ideal of x in the coordinate ring of the affine closure of X. -/
noncomputable def pointIdeal {σ : Type*} (X : Set (σ → ℂ)) (x : X) :
    Ideal (MvPolynomial σ ℂ ⧸ MvPolynomial.vanishingIdeal ℂ X) :=
  RingHom.ker (Ideal.Quotient.lift (MvPolynomial.vanishingIdeal ℂ X)
    (MvPolynomial.eval x.val) (fun _ hF => hF x.val x.property))

instance {σ : Type*} (X : Set (σ → ℂ)) (x : X) : (pointIdeal X x).IsPrime :=
  RingHom.ker_isPrime _

/-- A smooth projective subvariety of pure dimension k, using its punctured affine cone. -/
def SmoothSubvariety {d : ℕ} (V : Set (ℙ ℂ (Coefficients d))) (k : ℕ) : Prop :=
  let X := representatives V
  V.Nonempty ∧
  (∃ I J : Ideal (MvPolynomial (DegreeMonomial d) ℂ),
    X = MvPolynomial.zeroLocus ℂ I \ MvPolynomial.zeroLocus ℂ J) ∧
  ∀ x : X,
    ringKrullDim (Localization.AtPrime (pointIdeal X x)) =
      (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ∧
    Module.finrank ℂ (tangent X x.val) = k + 1

/-- Simultaneous transversality at every common point of the incidence hyperplanes and V. -/
def Transverse {d k : ℕ} (V : Set (ℙ ℂ (Coefficients d)))
    (p : Fin k → PlaneVector) : Prop :=
  ∀ f ∈ representatives V, (∀ i, evaluate f (p i) = 0) →
    Function.Surjective (fun u : tangent (representatives V) f =>
      fun i : Fin k => evaluate u.val (p i))

/-- A condition on projective tuples holds generically if it holds off a proper
algebraic exceptional locus in homogeneous coordinates. -/
def Generic (n : ℕ) (P : (Fin n → PlaneVector) → Prop) : Prop :=
  ∃ F : MvPolynomial (Fin n × Fin 3) ℂ, F ≠ 0 ∧
    ∀ p : Fin n → PlaneVector, (∀ i, p i ≠ 0) →
      MvPolynomial.eval (fun ij => p ij.1 ij.2) F ≠ 0 → P p

/--
MathOverflow https://mathoverflow.net/questions/135436, asked by Ritwik.

Part 3 asks whether, for a smooth k-dimensional family V of degree-d plane
curves, transverse intersection with the incidence hyperplanes of a generic
k-tuple implies empty intersection for a generic (k+1)-tuple.
We count incidence hyperplanes by the point indices in the displayed
intersections. The later fold counts include V itself.

The complex-geometry setting supplies the ground field ℂ. The opening
description of polynomials up to scaling is implemented by projectivizing
the coefficient space. For the smooth algebraic varieties inside that space,
subvarieties are taken with their reduced locally closed structure and
dimension k at each point. The punctured cone is locally a product with
ℂˣ, so smoothness and dimension are tested there by equality of tangent
and local Krull dimensions with k+1. The equation defining H_p is
evaluation at a nonzero vector representing p. The incidence equations are
linear in the coefficients, so on the cone their differentials are the
same evaluations on tangent vectors. At common zeros these differentials
kill the radial direction, so their joint surjectivity is projective
transversality.

The question defines generic by lower-dimensional algebraic exceptions and
mentions deleting a small set from the product in part 2. Accordingly
genericity here is joint Zariski genericity. The tuple predicates are
scale invariant, so a nonzero exceptional polynomial on representatives
can equivalently be replaced by any one of its nonzero multihomogeneous
components: every component vanishes on the scale-invariant bad locus.

Not stated here: Parts 1 and 2 ask whether generic one-point transversality
implies simultaneous transversality. Part 1 also asks for emptiness on W.
Huizenga resolves the generic emptiness question of part 3 at
https://mathoverflow.net/a/135459 and leaves the transversality implications
of parts 1 and 2 open.

Controls: for d from 0 through 4, counted the degree-d exponent triples
and compared with (d+1)(d+2)/2. For constants, the pencil spanned by X and Y,
all lines, the pencil spanned by X² and YZ, and diagonal conics, used the
13 projective points represented by nonzero vectors in {-1,0,1}³. Compared exact
row ranks of the incidence matrices with the corresponding nonzero minor
tests for k and k+1 points. The two tests agreed on every tuple, including
tuples with repeated points.
-/
theorem main :
    ∀ (d k : ℕ) (V : Set (ℙ ℂ (Coefficients d))),
      SmoothSubvariety V k →
      Generic k (Transverse V) →
      Generic (k + 1) (fun p =>
        ¬ ∃ f ∈ representatives V, ∀ i, evaluate f (p i) = 0) := by
  sorry

end OMA.S_mo_135436
