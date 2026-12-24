import Mathlib

/-!
# Shortest paths with endpoints in the interior of an Alexandrov space

Source: https://mathoverflow.net/questions/365457

The question asks whether every shortest path between points outside the boundary of a
finite-dimensional Alexandrov space of curvature bounded below avoids the boundary. The
question also asks about the special case of a smooth Riemannian manifold with smooth boundary
under the same curvature assumption.

We use the metric double formulation. Perelman's doubling theorem gives the same lower
curvature bound on the double along the closed Alexandrov boundary (Alexander, Kapovitch and
Petrunin, https://arxiv.org/abs/1903.08539, Chapter 8, Remarks). One can then use any strictly
negative lower bound at most that bound, written as `-k^2` with `k > 0`. The formal theorem
takes the four-point comparison on that double as input. It applies more generally to a
nonempty closed gluing set `B` whenever its metric double has this comparison. It proves that
every shortest path with both endpoints outside `B` stays outside `B`.
-/

namespace OMA.S_mo_365457

/-- The metric double of `X` obtained by identifying the two copies of `B`. -/
abbrev Double {X : Type} [MetricSpace X] (B : Set X) [Nonempty B] :=
  Metric.GlueSpace (Φ := (Subtype.val : B → X)) (Ψ := (Subtype.val : B → X))
    (Isometry.of_dist_eq fun _ _ => rfl) (Isometry.of_dist_eq fun _ _ => rfl)

/-- The comparison angle between sides of lengths `a` and `b`, opposite the side of length
`c`, in the hyperbolic plane of curvature `-k^2`. -/
noncomputable def comparisonAngle (k a b c : ℝ) : ℝ :=
  Real.arccos ((Real.cosh (k * a) * Real.cosh (k * b) - Real.cosh (k * c)) /
    (Real.sinh (k * a) * Real.sinh (k * b)))

/-- Four-point comparison for an Alexandrov lower curvature bound of `-k^2`. -/
def FourPointComparison (Y : Type) [MetricSpace Y] (k : ℝ) : Prop :=
  ∀ p x y z : Y, 0 < dist p x → 0 < dist p y → 0 < dist p z →
    comparisonAngle k (dist p x) (dist p y) (dist x y) +
      comparisonAngle k (dist p y) (dist p z) (dist y z) +
      comparisonAngle k (dist p z) (dist p x) (dist z x) ≤ 2 * Real.pi

/-- A shortest path parametrized with constant speed on the unit interval. -/
def IsShortestPath {X : Type} [MetricSpace X] (γ : ℝ → X) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)

theorem main :
    ∀ (X : Type) [MetricSpace X] (B : Set X) [Nonempty B],
      IsClosed B → (∃ k : ℝ, 0 < k ∧ FourPointComparison (Double B) k) →
      ∀ γ : ℝ → X, IsShortestPath γ → γ 0 ∉ B → γ 1 ∉ B →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ B := by
  sorry

end OMA.S_mo_365457
