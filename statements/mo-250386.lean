import Mathlib

/-!
# Two ways a manifold can have little symmetry

Source: https://mathoverflow.net/questions/250386
Credit: @chenyangsu

Let `M` be a closed connected smooth oriented manifold without boundary.
Consider the two properties:
(a) Inflexibility: every self-map `M → M` has mapping degree `0`, `1`, or `-1`.
    By Whitney smooth approximation and homotopy invariance of degree, the set of
    mapping degrees of continuous self-maps of a closed smooth oriented manifold
    coincides with the set of Milnor regular-value mapping degrees of smooth self-maps.
(b) Every smooth `S^1`-action on `M` is trivial.

The question asks whether either property implies the other across all closed connected
smooth oriented manifolds (and, if not, asks for counterexamples to both implications).
We state the positive disjunction `(∀ M, (a) → (b)) ∨ (∀ M, (b) → (a))`: a proof
establishes one of the two implications, while a disproof is equivalent to exhibiting
both counterexamples.
-/

namespace OMA.S_mo_250386

open scoped Manifold ContDiff

/-- An oriented smooth atlas on an `n`-dimensional smooth manifold `M` without boundary:
a covering collection of charts in the maximal smooth atlas whose transition maps have
strictly positive Jacobian determinant at every overlap point. -/
structure OrientedAtlas (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  charts : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
  subset_maximalAtlas : ∀ e ∈ charts, e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M
  covers : ∀ x : M, ∃ e ∈ charts, x ∈ e.source
  pos_det : ∀ e₁ ∈ charts, ∀ e₂ ∈ charts, ∀ x ∈ e₁.source ∩ e₂.source,
    0 < (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)).toLinearMap.det

/-- `f : M → M` has strictly positive Jacobian determinant at `x` in oriented charts of `A`.
For smooth `f`, the sign of the Jacobian determinant is independent of the choice of
charts in `A`. -/
def HasPositiveJacobian (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) (f : M → M) (x : M) : Prop :=
  ∃ e₁ ∈ A.charts, ∃ e₂ ∈ A.charts, x ∈ e₁.source ∧ f x ∈ e₂.source ∧
    0 < (fderiv ℝ (e₂ ∘ f ∘ e₁.symm) (e₁ x)).toLinearMap.det

/-- `f : M → M` has strictly negative Jacobian determinant at `x` in oriented charts of `A`. -/
def HasNegativeJacobian (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) (f : M → M) (x : M) : Prop :=
  ∃ e₁ ∈ A.charts, ∃ e₂ ∈ A.charts, x ∈ e₁.source ∧ f x ∈ e₂.source ∧
    (fderiv ℝ (e₂ ∘ f ∘ e₁.symm) (e₁ x)).toLinearMap.det < 0

/-- `x` is a regular point of `f : M → M` with respect to an oriented atlas `A` if the
Jacobian determinant of `f` at `x` in oriented charts is nonzero. -/
def IsRegularPoint (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) (f : M → M) (x : M) : Prop :=
  HasPositiveJacobian n M A f x ∨ HasNegativeJacobian n M A f x

/-- `y` is a regular value of `f : M → M` if every point in the fiber over `y` is a
regular point of `f`. -/
def IsRegularValue (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) (f : M → M) (y : M) : Prop :=
  ∀ x : M, f x = y → IsRegularPoint n M A f x

/-- Local orientation sign of `f` at `x`: `1` if orientation-preserving, `-1` if
orientation-reversing, and `0` at critical points. -/
noncomputable def localSign (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) (f : M → M) (x : M) : ℤ :=
  open Classical in
  if HasPositiveJacobian n M A f x then 1
  else if HasNegativeJacobian n M A f x then -1
  else 0

/-- A smooth self-map `f : M → M` has mapping degree `d : ℤ` (in the regular-value sense
of Milnor) if `f` is smooth, has at least one regular value, and for every regular value
`y` the fiber over `y` is finite and the sum of local orientation signs over the fiber
equals `d`. -/
def HasSmoothDegree (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) (f : M → M) (d : ℤ) : Prop :=
  ContMDiff (𝓡 n) (𝓡 n) ∞ f ∧
  (∃ y : M, IsRegularValue n M A f y) ∧
  ∀ y : M, IsRegularValue n M A f y →
    ∃ s : Finset M, (∀ x : M, x ∈ s ↔ f x = y) ∧ (∑ x ∈ s, localSign n M A f x) = d

/-- Property (a): `M` is inflexible, meaning every smooth self-map `M → M` has mapping
degree `0`, `1`, or `-1`. -/
def IsInflexible (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (A : OrientedAtlas n M) : Prop :=
  ∀ f : M → M, ContMDiff (𝓡 n) (𝓡 n) ∞ f →
    ∀ d : ℤ, HasSmoothDegree n M A f d → d = 0 ∨ d = 1 ∨ d = -1

/-- Property (b): every smooth `S^1`-action on `M` is trivial. -/
def HasOnlyTrivialCircleAction (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Prop :=
  ∀ act : Circle × M → M,
    ContMDiff ((𝓡 1).prod (𝓡 n)) (𝓡 n) ∞ act →
    (∀ x : M, act (1, x) = x) →
    (∀ z₁ z₂ : Circle, ∀ x : M, act (z₁ * z₂, x) = act (z₁, act (z₂, x))) →
    ∀ (z : Circle) (x : M), act (z, x) = x

theorem main :
    (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        (A : OrientedAtlas n M),
      IsInflexible n M A → HasOnlyTrivialCircleAction n M) ∨
    (∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
        (A : OrientedAtlas n M),
      HasOnlyTrivialCircleAction n M → IsInflexible n M A) := by
  sorry

end OMA.S_mo_250386
