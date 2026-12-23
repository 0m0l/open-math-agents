import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Two critical points of a continuous function on a closed manifold

Victor, MathOverflow 97747, first question
https://mathoverflow.net/questions/97747

A point is topologically regular when the function is a coordinate projection
in some local homeomorphism. The question asks for the sphere conclusion when
there are exactly two points without such a chart, allowing either point to
be degenerate.

Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_97747

universe u

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : Model (n + 1)) 1)

def TopologicallyRegularAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    (f : M → ℝ) (p : M) : Prop :=
  ∃ e : OpenPartialHomeomorph M (Model n), p ∈ e.source ∧
    ∃ i : Fin n, ∀ x ∈ e.source, f x = e x i

theorem main : ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model n) M]
    (f : C(M, ℝ)),
    (∃ p q : M, p ≠ q ∧ ∀ x : M,
      ¬ TopologicallyRegularAt (n := n) f x ↔ x = p ∨ x = q) →
    Nonempty (M ≃ₜ Sphere n) := by
  sorry

end OMA.S_mo_97747
