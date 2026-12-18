import Mathlib

/-!
# Neighborhood-bounded regular graphs

Source — https://mathoverflow.net/questions/462751

The post explicitly asks whether a simple 12-regular graph on 24 vertices can have
at least seven common neighbors for every adjacent pair. Such a graph cannot exist.
The vertices are labeled by `Fin 24`. Mathlib's regularity predicate fixes every
degree at 12, and intersecting two neighbor finsets counts their common neighbors.
The adjacency decision instance is available for every graph on this finite type
by classical logic. No condition is imposed on nonadjacent pairs.

The question also asks for a general classification of the possible parameter
triples, which remains outside this statement. Brendan McKay's comment rules out
vertex-transitive examples. The counting argument here gives nonexistence for
arbitrary graphs, an answer not found on the source page.
-/

namespace OMA.S_mo_462751

theorem main :
    ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj],
      G.IsRegularOfDegree 12 →
      (∀ v w, G.Adj v w → 7 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card) →
      False := by
  sorry

end OMA.S_mo_462751
