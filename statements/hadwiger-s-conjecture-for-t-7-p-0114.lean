import Mathlib

/-!
# Hadwiger's conjecture for t = 7

Source: https://laxarchive.org/lax-332265/index.html
Credit: @SkylerIreland

Let `G = (V, E)` be any finite simple undirected graph. Prove or disprove the following statement:
if `K_7` is not a minor of `G`, then there exists a function `c : V → {1, 2, 3, 4, 5, 6}` such that
`c(u) ≠ c(v)` whenever `uv ∈ E`.

Here `K_7` is the complete graph on seven vertices. A `K_7` minor is equivalently a collection of
seven pairwise disjoint, nonempty connected vertex sets in `G` such that every pair of sets is
joined by at least one edge of `G`. A proper colouring with six colours is `G.Colorable 6`.
-/

namespace OMA.S_hadwiger_s_conjecture_for_t_7_p_0114

/-- `G` has a `K_t` minor: `t` pairwise disjoint, nonempty vertex sets, each inducing a connected
subgraph, every two of them joined by an edge of `G`. -/
def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i, (B i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧ ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ HasCliqueMinor G 7 →
    G.Colorable 6 := by
  sorry

end OMA.S_hadwiger_s_conjecture_for_t_7_p_0114
