import Mathlib

/-!
LeftToSolve bujtas-et-al-majority-coloring-edge-critical
Source: https://arxiv.org/html/2604.20752v1
Credit: @asieke
-/

namespace OMA.S_bujtas_et_al_majority_coloring_edge_critical

open scoped Classical

variable {V : Type*} [Fintype V]

/-- Labels can be taken from the vertex set, one representative per used color. -/
def Admissible (G : SimpleGraph V) (c : V → V) : Prop :=
  ∀ v, G.degree v ≤ 2 * ((G.neighborFinset v).filter fun w => c w = c v).card

/-- Maximum number of colors used in an admissible coloring. -/
noncomputable def mc (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (Admissible G)).sup fun c => (Finset.univ.image c).card

theorem main : ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
    2 ≤ G.edgeFinset.card →
    (∀ e ∈ G.edgeSet, mc (G.deleteEdges {e}) ≠ mc G) →
    ¬ ∃ e ∈ G.edgeSet, ∃ f ∈ G.edgeSet,
      mc (G.deleteEdges {e}) < mc G ∧ mc G < mc (G.deleteEdges {f}) := by
  sorry

end OMA.S_bujtas_et_al_majority_coloring_edge_critical
