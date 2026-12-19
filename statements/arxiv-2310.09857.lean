import Mathlib

/-!
# Ubiquity of the consistently oriented double ray

Source: https://arxiv.org/abs/2310.09857 (Florian Gut, Thilo Krill, and Florian Reich, 15 October 2023, arXiv abstract metadata CC0).
Credit: @Toolbloxindex

It remains an open problem to determine whether the consistently oriented double ray is ubiquitous.
The affirmative assertion is that every digraph containing arbitrarily many pairwise vertex-disjoint
copies of the consistently oriented double ray contains infinitely many pairwise vertex-disjoint copies.

Conventions: The double ray has vertex set ℤ and arcs from each integer to its successor. A host is
a Mathlib `Digraph` on a vertex type of arbitrary universe and size. Its `Adj` relation records arc
presence. Loops and arc multiplicities have no effect on existence of copies of this loopless ray
with one arc per consecutive pair. A copy as a subdigraph uses a `Function.Embedding` of the
vertices that preserves arcs. Extra host arcs are allowed. Vertex disjointness uses `Pairwise`
and `Disjoint` on the `Set.range` of the embeddings. For each n : ℕ the finite family is indexed
by `Fin n` (including n = 0), and the infinite family is indexed by ℕ.

Not stated here: The ubiquity classification for oriented double rays with at least one turn, the
oriented and undirected ray results and the undirected double-ray result cited in the paper, and
the auxiliary results used for the classification.
-/

namespace OMA.S_arxiv_2310_09857

universe u v

/-- The double ray directed from each integer to its successor. -/
def directedDoubleRay : Digraph ℤ :=
  ⟨fun x y => y = x + 1⟩

/-- The host contains a family of pairwise vertex-disjoint copies indexed by `ι`. -/
def HasDisjointDoubleRays {V : Type u} (G : Digraph V) (ι : Type v) : Prop :=
  ∃ copies : ι → (ℤ ↪ V),
    (∀ i x y, (directedDoubleRay.Adj x y → G.Adj (copies i x) (copies i y))) ∧
      Pairwise (fun i j => Disjoint (Set.range (copies i)) (Set.range (copies j)))

theorem main :
    ∀ (V : Type u) (G : Digraph V),
      ((∀ n : ℕ, HasDisjointDoubleRays G (Fin n)) → HasDisjointDoubleRays G ℕ) := by
  sorry

end OMA.S_arxiv_2310_09857
