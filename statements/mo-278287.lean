import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Odd-minor Robertson-Seymour theorem

A graph H is an odd minor of G if H arises (up to isomorphism) from G by deleting some
vertices and edges to obtain a subgraph G' and then contracting all edges in some edge cut
of G'. Is every graph property characterized by a family of forbidden odd minors already
characterized by a finite subfamily of forbidden odd minors?

Source: https://mathoverflow.net/questions/278287
-/

namespace OMA.S_mo_278287

/-- Given a graph G' on U and a 2-coloring c : U → Bool defining an edge cut
{uv ∈ E(G') | c u ≠ c v}, the cut-subgraph has only the bichromatic edges of G'. -/
def cutSubgraph {U : Type} (G' : SimpleGraph U) (c : U → Bool) : SimpleGraph U where
  Adj u v := G'.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨h.symm, hc.symm⟩⟩
  loopless := ⟨fun u ⟨h, _⟩ => G'.loopless.irrefl u h⟩

/-- H is an odd minor of G if there exist a vertex subset U ⊆ V, a subgraph G' ≤ G.induce U,
and a cut c : U → Bool such that H is isomorphic to the simple graph obtained from G' by
contracting each connected component of cutSubgraph G' c to a single vertex. -/
def IsOddMinor {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (U : Set V) (G' : SimpleGraph U) (c : U → Bool)
    (q : U → W),
    G' ≤ G.induce U ∧
    Function.Surjective q ∧
    (∀ u v : U, q u = q v ↔ (cutSubgraph G' c).Reachable u v) ∧
    (∀ x y : W, H.Adj x y ↔ x ≠ y ∧ ∃ u v : U, q u = x ∧ q v = y ∧ G'.Adj u v)

/-- Every class of finite graphs defined by a list of forbidden odd minors is defined by
a finite sublist of forbidden odd minors. -/
theorem main :
    ∀ ℱ : Set ((n : ℕ) × SimpleGraph (Fin n)),
      ∃ ℱ₀ : Finset ((n : ℕ) × SimpleGraph (Fin n)),
        (↑ℱ₀ : Set ((n : ℕ) × SimpleGraph (Fin n))) ⊆ ℱ ∧
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
          (∀ F ∈ ℱ, ¬ IsOddMinor F.2 G) ↔ (∀ F ∈ ℱ₀, ¬ IsOddMinor F.2 G) := by
  sorry

end OMA.S_mo_278287

