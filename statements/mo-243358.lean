import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ruzsa–Szemerédi bounds for nearly induced matchings

Source: https://mathoverflow.net/questions/243358 (GMB)
Credit: @max-x-x

The question asks whether the Ruzsa–Szemerédi edge bound survives allowing one
cross edge per pair of matching edges. We compare the two extremal edge counts
at the same graph order, up to an absolute constant for all sufficiently large
orders.
-/

namespace OMA.S_mo_243358

/-- The label classes partition the edges into exactly `n` matchings, and each
pair of edges in a class has at most `crossEdgeLimit` edges between their endpoints. -/
def HasMatchingPartition {n : ℕ} (G : SimpleGraph (Fin n)) (crossEdgeLimit : ℕ) : Prop :=
  ∃ color : G.EdgeLabeling (Fin n), Function.Surjective color ∧
    ∀ e f : G.edgeSet, e ≠ f → color e = color f →
      (∀ v : Fin n, v ∈ e.val → v ∉ f.val) ∧
      Nat.card {xy : Fin n × Fin n // xy.1 ∈ e.val ∧ xy.2 ∈ f.val ∧ G.Adj xy.1 xy.2} ≤
        crossEdgeLimit

theorem main : ∃ C N : ℕ, 0 < C ∧
    ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n), HasMatchingPartition G 1 →
      ∃ H : SimpleGraph (Fin n), HasMatchingPartition H 0 ∧
        Nat.card G.edgeSet ≤ C * Nat.card H.edgeSet := by
  sorry

end OMA.S_mo_243358
