import Mathlib

/-!
# Rational point of a curve over function fields

Source: https://mathoverflow.net/questions/418665 (S.D., 22 March 2022)
Credit: @sobrien032

Question. Let $X$ be a smooth projective algebraic curve of genus greater than equal to $2$ and defined over a function field $K$ of a curve over $\mathbb C$. Is the set of $K$-rational points of $X$ nonempty?

`main` states the affirmative answer for every such `K` and `X`.

Conventions:
* A complex curve function field is a field over `ℂ` finite over a rational subfield `ℂ(t)`,
  with `t` transcendental over `ℂ`. This includes function fields of arbitrary complex curves.
* An algebraic curve is read as a geometrically integral variety of dimension one. An arbitrary
  projective embedding is represented by a homogeneous ideal in `n` homogeneous coordinates,
  with `n` unrestricted. Geometric integrality is expressed by primeness of the extended ideal
  over `AlgebraicClosure K`. Every projective geometrically integral curve has such a presentation
  by its homogeneous vanishing ideal.
* `jacobianSpan` is the space spanned by the gradients of the ideal at a geometric point of the
  affine cone. Off the vertex, the cone is locally a product of the projective curve with the
  multiplicative group. The Jacobian criterion there requires the tangent space to have dimension
  two, or equivalently, the gradient span to have dimension `n - 2`.
* `hilbertFunction I m` is the dimension over `K` of the image of degree-`m` homogeneous forms in
  the homogeneous coordinate ring. Its eventual value `d*m + 1 - g` with `d > 0` specifies a curve
  of degree `d` and arithmetic genus `g`. This is the genus of a smooth geometrically integral
  projective curve. The formula is taken in `ℤ` and the bound `2 ≤ g` is inclusive.
* A `K`-rational projective point exists exactly when some nonzero tuple with entries in `K`
  annihilates `I`. For this existence statement, a tuple can represent its projective class
  without forming the quotient by nonzero scalars. Both sentences of the question are represented.
-/

namespace OMA.S_mo_418665

open MvPolynomial

/-- A function field of one variable over the complex numbers. -/
def IsComplexCurveFunctionField (K : Type*) [Field K] [Algebra ℂ K] : Prop :=
  ∃ t : K, Transcendental ℂ t ∧ Module.Finite (IntermediateField.adjoin ℂ {t}) K

noncomputable abbrev baseChangeIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Fin n) (AlgebraicClosure K)) :=
  I.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))

/-- Coordinates at which all the polynomials in an ideal vanish. -/
def coordZeros {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (x : Fin n → K) : Prop :=
  ∀ f ∈ I, MvPolynomial.eval x f = 0

/-- The span of the ideal's gradient vectors evaluated at the given coordinates. -/
noncomputable def jacobianSpan {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (x : Fin n → K) : Submodule K (Fin n → K) :=
  Submodule.span K ((fun f : MvPolynomial (Fin n) K => fun i => eval x (pderiv i f)) '' (I : Set _))

/-- The dimension of the degree-`m` piece of the homogeneous coordinate ring. -/
noncomputable def hilbertFunction {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (m : ℕ) : ℕ :=
  Module.finrank K ((homogeneousSubmodule (Fin n) K m).map (Ideal.Quotient.mkₐ K I).toLinearMap)

/-- Homogeneity in Mathlib's grading by total degree. -/
def homogeneousIdeal {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  letI : GradedAlgebra (homogeneousSubmodule (Fin n) K) := MvPolynomial.gradedAlgebra
  I.IsHomogeneous (homogeneousSubmodule (Fin n) K)

theorem main : ∀ (K : Type*) [Field K] [Algebra ℂ K], IsComplexCurveFunctionField K →
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
      homogeneousIdeal I →
      (baseChangeIdeal I).IsPrime →
      (∀ x : Fin n → AlgebraicClosure K, x ≠ 0 → coordZeros (baseChangeIdeal I) x →
        Module.finrank (AlgebraicClosure K) (jacobianSpan (baseChangeIdeal I) x) + 2 = n) →
      (∃ d g N : ℕ, 0 < d ∧ 2 ≤ g ∧ ∀ m ≥ N,
        (hilbertFunction I m : ℤ) = (d : ℤ) * m + 1 - g) →
      ∃ x : Fin n → K, x ≠ 0 ∧ coordZeros I x := by
  sorry

end OMA.S_mo_418665
