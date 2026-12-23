import Mathlib

namespace OMA.S_mo_227370

/-- A simple graph `G` admits a proper `2 * k`-coloring if and only if its vertex set can be
partitioned into `k` parts each inducing a 2-colorable (bipartite) subgraph. This characterizes
the exact number of bipartite-peeling rounds needed in the iterative 2-coloring scheme. -/
theorem main :
    ∀ {V : Type} (G : SimpleGraph V) (k : ℕ),
      Nonempty (G.Coloring (Fin (2 * k))) ↔
        ∃ p : V → Fin k,
          ∀ i : Fin k, Nonempty ((G.induce {v : V | p v = i}).Coloring (Fin 2)) := by
  sorry

end OMA.S_mo_227370
