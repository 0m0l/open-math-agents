import Mathlib

/-!
# Counting graphs whose vertex induced subgraphs are members of a fixed set

Source: https://mathoverflow.net/questions/20135
Credit: @bry789123-star

The post opens with a characterisation of the class of graphs of girth `g` or more:
a graph `G` has girth `g` or more if and only if each of its vertex-induced subgraphs
on fewer than `g` vertices is a forest. That equivalence is what is stated here.
Girth is the extended girth `egirth` (a graph without cycles has infinite girth, hence
girth `g` or more for every `g`). The post's wider question, counting the graphs in the
generalised classes `C_A(k)`, is not what is stated.
-/

namespace OMA.S_mo_20135

theorem main : ∀ (V : Type) (G : SimpleGraph V) (g : ℕ),
    (g : ℕ∞) ≤ G.egirth ↔
      ∀ s : Finset V, s.card < g → (G.induce (s : Set V)).IsAcyclic := by
  sorry

end OMA.S_mo_20135
