import Mathlib

/-!
# Sharpness of the vertex-cover partition bound

Source: https://mathoverflow.net/questions/221562
Credit: @kent234535

This addresses the proposed improvement of the upper bound on H(G) alone.
For d > 0 and d dividing n, there is a simple d-regular bipartite graph on
two parts of size n attaining (d!)^(n/d). Take n = k*d and use k disjoint
copies of K_(d,d), the equality case identified by Ilya Bogdanov in the
source discussion. Adjacency in this graph is equality of the block indices.

The d classes of an ordered partition of the right part are the fibers of its
color map. Each fiber must have size k and meet the neighborhood of every
left vertex, which is precisely the vertex-cover condition. The question
about a bound involving the number of edge colorings is separate.
-/

namespace OMA.S_mo_221562

abbrev Vertex (k d : ℕ) := Fin k × Fin d

def CoverPartition (k d : ℕ) :=
  { c : Vertex k d → Fin d //
    (∀ (x : Vertex k d) (a : Fin d),
      ∃ y : Vertex k d, x.1 = y.1 ∧ c y = a) ∧
    (∀ a : Fin d, Nat.card { y : Vertex k d // c y = a } = k) }

/-- The graph of k complete blocks attains the stated upper bound on H. -/
theorem main : ∀ (k d : ℕ), 0 < d →
    Nat.card (CoverPartition k d) = (d.factorial) ^ k := by
  sorry

end OMA.S_mo_221562
