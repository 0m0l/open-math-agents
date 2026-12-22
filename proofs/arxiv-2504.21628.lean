import OMAStatements.S_arxiv_2504_21628

/-!
Counterexample on 5 vertices: arcs in both directions between `{0, 1}` and `{2, 3}`, and arcs from each of
`0, 1, 2, 3` into the sink `4`. Written compactly as `u < 4 ∧ u / 2 ≠ v / 2`.

* The nonadjacent pairs are `{0, 1}` (common out-neighbour `2`) and `{2, 3}` (common out-neighbour `0`);
  each of `0, 1, 2, 3` has out-degree 3 and in-degree 2, so `d(u) = 5 = n`. Vertex `4` is adjacent to all.
* There is no directed 3-cycle (the digraph minus the sink is bipartite and the sink has no out-arc),
  so `D` is not pancyclic.
* `D` is not locally semicomplete: `0` and `1` are both in-neighbours of `4` but are not adjacent.
* `n = 5` is odd, so the vertex set has no two halves of equal size.
-/

open OMA.S_arxiv_2504_21628 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21628.main) := fun h ↦ by
  obtain h | h | ⟨-, S, h⟩ := h (Fin 5) ⟨fun u v ↦ u < 4 ∧ u / 2 ≠ v / 2⟩ (by simp) (by simp)
    (by delta InNonadjacentPair Adjacent deg; decide)
  · exact absurd (h 3 le_rfl (by simp)) (by delta HasCycleOfLength; decide +kernel)
  · exact absurd (h.1 4 0 1) (by simp [Adjacent])
  simp at *; omega
