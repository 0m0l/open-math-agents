import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Estimates for radii of slices for proper Lie group actions

Source: https://mathoverflow.net/questions/246926

For an isometric action of a group G on a metric space M, a slice at x ∈ M is a
G_x-invariant subset S ∋ x such that (g • S) ∩ S ≠ ∅ implies g ∈ G_x.

Two facts from the answer:
1. If S is a slice at x containing the open ball B(x, r) (r > 0), then for every point y ∈ M
   whose stabilizer G_y is not contained in any conjugate of G_x (a strictly more singular
   point), we have r ≤ dist (g • x) y for all g ∈ G (hence r ≤ infDist y (orbit G x)).
2. Consequently, there is no uniform lower bound ε > 0 on slice radii for all x, even for
   the standard isometric action of the circle group U(1) on ℂ (where ‖x‖ is an upper bound
   for every x ≠ 0).
-/

namespace OMA.S_mo_246926

/-- A slice at x ∈ M for an action of G on M: a G_x-invariant subset S containing x
such that g • s ∈ S for some s ∈ S implies g ∈ G_x. -/
def IsSlice {G M : Type} [Group G] [MulAction G M] (x : M) (S : Set M) : Prop :=
  x ∈ S ∧
  (∀ g ∈ MulAction.stabilizer G x, ∀ s ∈ S, g • s ∈ S) ∧
  (∀ g : G, ∀ s ∈ S, g • s ∈ S → g ∈ MulAction.stabilizer G x)

/-- Upper bound on slice radii by distance to orbits of more singular points, and failure of
any uniform positive lower bound for the U(1)-action on ℂ. -/
theorem main :
    (∀ {G M : Type} [Group G] [MetricSpace M] [MulAction G M] [IsIsometricSMul G M]
      (x y : M) (S : Set M) (r : ℝ),
      IsSlice (G := G) x S →
      Metric.ball x r ⊆ S →
      (∀ g : G, ¬ (MulAction.stabilizer G y ≤ MulAction.stabilizer G (g • x))) →
      ∀ g : G, r ≤ dist (g • x) y) ∧
    (¬ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : ℂ, x ≠ 0 → ∃ S : Set ℂ, IsSlice (G := Circle) x S ∧ Metric.ball x ε ⊆ S) := by
  sorry

end OMA.S_mo_246926
