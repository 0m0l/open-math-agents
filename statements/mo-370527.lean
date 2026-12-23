import Mathlib

/-!
# Connected set of vertices having large boundary in a subset

Source: https://mathoverflow.net/questions/370527

H. A. Helfgott asks for a vertex set connected in the larger of two nested
graphs, with an external vertex boundary in the smaller graph that is at
least a fixed positive fraction of all vertices. The answer is yes. The
fraction 1/16 works.

The two simple undirected graphs share a finite vertex type, as in the
cardinal-fraction question. The edge inclusion is the graph order. The
neighbor-set cardinalities impose the two minimum-degree hypotheses.
The boundary counts each outside vertex once if it has a smaller-graph
edge to the selected set. The source page has no posted answer.
-/

namespace OMA.S_mo_370527

noncomputable def boundary {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => x ∉ S ∧ ∃ y ∈ S, G.Adj x y

theorem main :
    ∀ (V : Type*) [Fintype V] (G H : SimpleGraph V),
      G.Connected → G ≤ H →
      (∀ v, 2 ≤ (G.neighborSet v).ncard) →
      (∀ v, 4 ≤ (H.neighborSet v).ncard) →
      ∃ S : Finset V, (H.induce (S : Set V)).Connected ∧
        Fintype.card V ≤ 16 * (boundary G S).card := by
  sorry

end OMA.S_mo_370527
