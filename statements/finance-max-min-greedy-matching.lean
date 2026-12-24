import Mathlib

/-!
# Max-min greedy matching: is the best price-order guarantee two thirds?

Source: https://arxiv.org/abs/1803.05501
Credit: @SkylerIreland

Prove or disprove: `ρ = 2/3`, i.e. every bipartite graph `G = (U, V; E)` with `|U| = |V| = n` and a
perfect matching has an order `π` on `V` with `|M_G[σ, π]| ≥ 2n/3` for every order `σ` on `U`.
For a total order `π` on `V` and a total order `σ` on `U`, `M_G[σ, π]` is the matching obtained
when the vertices of `U` arrive in order `σ` and each takes its `π`-first unmatched neighbour, if
any.

`U = V = Fin n` and `E ⊆ U × V`. An order is a permutation listing the vertices from first to last
(`σ 0` arrives first, `π 0` is the `π`-first item). The size of the matching is the number of
matched items. The 6-cycle shows that `2/3` cannot be improved, so the question is this bound.
-/

namespace OMA.S_finance_max_min_greedy_matching

/-- The items matched in `M_G[σ, π]`. -/
def greedy {n : ℕ} (E : Finset (Fin n × Fin n)) (σ π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  ((List.finRange n).map σ).foldl (fun taken u =>
    match ((List.finRange n).map π).find? (fun v => decide ((u, v) ∈ E ∧ v ∉ taken)) with
    | some v => insert v taken
    | none => taken) ∅

theorem main : ∀ n : ℕ, ∀ E : Finset (Fin n × Fin n), (∃ τ : Equiv.Perm (Fin n), ∀ u, (u, τ u) ∈ E) →
    ∃ π : Equiv.Perm (Fin n), ∀ σ : Equiv.Perm (Fin n), 2 * n ≤ 3 * (greedy E σ π).card := by
  sorry

end OMA.S_finance_max_min_greedy_matching
