import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Uniqueness of the Lipschitz structure on the four-sphere

Source: https://mathoverflow.net/questions/451421
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

A Lipschitz structure on the topological four-sphere can be represented by a compatible metric
with locally bi-Lipschitz Euclidean charts. The question asks whether every such metric space is
bi-Lipschitz homeomorphic to the round four-sphere. On the compact sphere, a locally bi-Lipschitz
homeomorphism is globally bi-Lipschitz. The standard sphere uses chordal distance, which is
bi-Lipschitz equivalent to round geodesic distance.
-/

namespace OMA.S_mo_451421

/-- Bi-Lipschitz maps have a finite Lipschitz constant and a finite inverse Lipschitz constant. -/
def IsBiLipschitz {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  (∃ K : NNReal, LipschitzWith K f) ∧ ∃ K : NNReal, AntilipschitzWith K f

/-- Every point has an open chart that is bi-Lipschitz for the subspace metrics. -/
def HasLipschitzCharts (X : Type*) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ (U : Set X) (V : Set (EuclideanSpace ℝ (Fin 4))),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧
      ∃ e : U ≃ V, IsBiLipschitz e

abbrev FourSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1

theorem main :
    ∀ (X : Type*) [MetricSpace X], Nonempty (X ≃ₜ FourSphere) →
      HasLipschitzCharts X → ∃ e : X ≃ₜ FourSphere, IsBiLipschitz e := by
  sorry

end OMA.S_mo_451421
