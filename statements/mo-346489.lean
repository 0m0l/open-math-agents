import Mathlib

/-!
# Graphs with the same Laplacian eigenvalues

Source: https://mathoverflow.net/questions/346489
Credit: @zarnab222-dev

The question asks how many n-vertex graphs share the Laplacian eigenvalues of a given graph G,
says: Presumably G is not uniquely determined by its eigenvalues, and asks for examples of pairs
of graphs with the same eigenvalues. Stated here: that presumption holds, already for n = 6:
there are two simple graphs on 6 vertices whose Laplacian matrices L = D - A have the same
characteristic polynomial (hence the same eigenvalues with multiplicity) but which are not
isomorphic. The Laplacian is Mathlib's `SimpleGraph.lapMatrix` taken over the rationals; its
characteristic polynomial has the Laplacian eigenvalues as its roots.
-/

namespace OMA.S_mo_346489

theorem main : ∃ (G H : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
    (G.lapMatrix ℚ).charpoly = (H.lapMatrix ℚ).charpoly ∧ IsEmpty (G ≃g H) := by
  sorry

end OMA.S_mo_346489
