import Mathlib

/-!
# Existence of maximal EF1 allocations for three agents with additive valuations on conflict graphs

Source: https://arxiv.org/abs/2506.14149
Credit: @SkylerIreland

Let `M = {1, …, m}` (`m ≥ 1`) be a set of indivisible goods, `N = {1, 2, 3}` a set of three
agents, and `G = (M, E)` a finite simple conflict graph, an edge forbidding its two goods to go to
the same agent. Each agent `i` has a non-negative additive valuation `v_i(S) = ∑_{g ∈ S} v_{i,g}`.
A feasible allocation is a triple `(A_1, A_2, A_3)` of pairwise disjoint independent sets of `G`.
It is maximal if no unallocated good can be added to any bundle keeping it independent, and EF1
if for all `i, j` either `A_j = ∅` or some `g ∈ A_j` has `v_i(A_i) ≥ v_i(A_j ∖ {g})`. For every
`M`, every conflict graph `G` and all non-negative additive valuations `v_1, v_2, v_3`, does there
exist a feasible allocation that is both maximal and EF1?

The goods are `Fin m` and the agents `Fin 3`; `v i g` is `v_{i,g}`.
-/

namespace OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs

/-- `(A 0, A 1, A 2)` is a feasible allocation: pairwise disjoint independent sets of `G`. -/
def IsFeasible {m : ℕ} (G : SimpleGraph (Fin m)) (A : Fin 3 → Finset (Fin m)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ ∀ i, ∀ u ∈ A i, ∀ w ∈ A i, ¬ G.Adj u w

/-- No unallocated good can be added to any bundle keeping it independent. -/
def IsMaximal {m : ℕ} (G : SimpleGraph (Fin m)) (A : Fin 3 → Finset (Fin m)) : Prop :=
  ∀ u : Fin m, (∀ i, u ∉ A i) → ∀ i, ∃ w ∈ A i, G.Adj u w

/-- Envy-freeness up to one good. -/
def IsEF1 {m : ℕ} (v : Fin 3 → Fin m → ℝ) (A : Fin 3 → Finset (Fin m)) : Prop :=
  ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, v i h ≤ ∑ h ∈ A i, v i h

theorem main : ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (v : Fin 3 → Fin m → ℝ),
    (∀ i g, 0 ≤ v i g) → ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧ IsEF1 v A := by
  sorry

end OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
