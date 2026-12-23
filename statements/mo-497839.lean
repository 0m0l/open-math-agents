import Mathlib

open CategoryTheory

open scoped Simplicial

/-!
# What does the spectral functor of points of a classical Deligne-Mumford stack look like? Is it valued in 1-groupoids?

Source: https://mathoverflow.net/questions/497839
Credit: @TeranUpchurch

The source asks, for a classical Deligne-Mumford stack (particularly an
algebraic space), what its spectral functor of points looks like, and in
particular: is the mapping space Map(A, R), for an ordinary ring A and a
connective E-infinity ring R, discrete? Is the spectral functor of points
valued in 1-groupoids? The page has no answers, but the comments resolve
the question in the negative, and this statement formalizes the
counterexample given there: for the affine line over Q, an underived
classical scheme, hence a classical Deligne-Mumford stack, the spectral
functor of points sends a connective E-infinity-Q-algebra R to the
underlying space of R, which is not discrete unless R is, and need not be
a 1-groupoid.

Reading choices and limitations, stated openly:

- Rational case. The body's integral question is about mapping spaces in
  CDGA over Z, and the body notes the literature is mainly concerned with
  the rational case, where a standard model-category construction exists.
  The comments' counterexample is rational, and a rational counterexample
  already answers the title question and the discreteness question in the
  negative in general. Accordingly, connective E-infinity-Q-algebras are
  modelled here by simplicial commutative Q-algebras, the standard
  rational model (animated rings; over Q these are equivalent to
  connective CDGA over Q). The integral case is not encoded separately.
- The affine line over Q is a classical scheme, hence a classical
  Deligne-Mumford stack and algebraic space, so it is a valid test case
  for the title question. Its spectral points at R are defined here to be
  the underlying space of R. This is the description stated in the
  comments, and it is the universal property of the polynomial algebra:
  maps out of Q[t] into R are elements, i.e. points, of the underlying
  space of R. Thus the second clause is the body's discreteness question
  for A = Q[t].
- A space (a simplicial set) is called discrete, or a 1-groupoid, here by
  the elementary simplicial vanishing of its higher homotopy groups:
  every map from the boundary of an (m+1)-simplex extends to the simplex,
  for all m at least 1 (discrete: all positive homotopy vanishes) or all
  m at least 2 (1-groupoid: homotopy above degree 1 vanishes). Mathlib
  has no homotopy groups of simplicial sets or of Kan complexes as such.
- At an ordinary ring, viewed as a constant simplicial algebra, the
  underlying space is discrete, as the source itself notes for maps out
  of a connective ring into an ordinary ring through pi_0. The third
  clause records this contrast from the comments: not discrete unless R
  is so.
- Not encoded: the body's further questions whether pi_0 X or the
  truncation tau_{at most 1} X is the spectral functor of points of an
  ordinary algebraic space or classical stack, and what pi_0 X is
  determined by in the classical geometry of X-heart. The comments
  answer these as well (for the affine line, R maps to pi_0 R, which no
  classical stack represents, since the only classical candidate is the
  affine line itself, whose spectral points are the underlying space;
  and in general discreteness of the functor of points is equivalent to
  triviality of the cotangent complex together with discreteness of the
  classical locus, by square-zero extensions and the Postnikov tower).
  Encoding those assertions needs spectral and classical stacks as
  functors on connective algebras, their extension-of-points construction
  and cotangent complexes, none of which exist in Mathlib. The title
  question and the body's discreteness question, resolved by the
  counterexample, are the assertions formalized here.
-/

namespace OMA.S_mo_497839

/-- A connective E-infinity-Q-algebra, modelled rationally by a simplicial
commutative Q-algebra. -/
abbrev ConnAlgQ := SimplexCategoryᵒᵖ ⥤ CommAlgCat.{0} ℚ

/-- The underlying space of a simplicial commutative Q-algebra, by the
forgetful functor to types. -/
noncomputable def underlyingSpace (R : ConnAlgQ) : SSet.{0} :=
  R ⋙ forget (CommAlgCat.{0} ℚ)

/-- The constant simplicial algebra of an ordinary commutative Q-algebra. -/
noncomputable def constAlg (A : CommAlgCat.{0} ℚ) : ConnAlgQ :=
  (Functor.const SimplexCategoryᵒᵖ).obj A

/-- Every map from the boundary of an (m+1)-simplex into X extends to the
simplex: the elementary simplicial form of the vanishing of the m-th
homotopy group of X. -/
def SphereExtendsFrom (m : ℕ) (X : SSet.{0}) : Prop :=
  ∀ f : (SSet.boundary (m + 1)).toSSet ⟶ X,
    ∃ g : Δ[m + 1] ⟶ X, (SSet.boundary (m + 1)).ι ≫ g = f

/-- A space is a 1-groupoid when its homotopy vanishes above degree 1. -/
def IsOneTruncated (X : SSet.{0}) : Prop :=
  ∀ m : ℕ, 2 ≤ m → SphereExtendsFrom m X

/-- A space is discrete when its positive homotopy vanishes. -/
def IsDiscreteSpace (X : SSet.{0}) : Prop :=
  ∀ m : ℕ, 1 ≤ m → SphereExtendsFrom m X

/-- The spectral functor of points of the affine line over Q at a
connective E-infinity-Q-algebra R: the underlying space of R. -/
noncomputable def affineLinePoints (R : ConnAlgQ) : SSet.{0} :=
  underlyingSpace R

/-- A functor of points is valued in 1-groupoids when every value is
one-truncated. -/
def ValuedInOneGroupoids (F : ConnAlgQ → SSet.{0}) : Prop :=
  ∀ R : ConnAlgQ, IsOneTruncated (F R)

/-- The spectral functor of points of a classical Deligne-Mumford stack
need not be valued in 1-groupoids, and the mapping space Map(Q[t], R) need
not be discrete: both already fail for the affine line over Q. At
ordinary rings, by contrast, the points are discrete. -/
theorem main :
    (¬ ValuedInOneGroupoids affineLinePoints) ∧
    (∃ R : ConnAlgQ, ¬ IsDiscreteSpace (affineLinePoints R)) ∧
    (∀ A : CommAlgCat.{0} ℚ, IsDiscreteSpace (affineLinePoints (constAlg A))) := by
  sorry

end OMA.S_mo_497839
