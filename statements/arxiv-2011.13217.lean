import Mathlib

/-! Maxime Larcher, *Maker-Breaker Games on Random Hypergraphs*,
arXiv:2011.13217, Conjecture 5.1. -/

namespace OMA.S_arxiv_2011_13217

open Filter
open scoped Topology Classical

/-- Maker can complete a board edge within the remaining rounds under optimal
play. In a round Maker moves first and Breaker sees that move before responding.
Each player takes the remaining vertices if fewer than their quota are left. -/
def makerWins {n : ℕ} (edges : Finset (Finset (Fin n))) (m b : ℕ) :
    ℕ → Finset (Fin n) → Finset (Fin n) → Prop
  | 0, _, claimed => ∃ e ∈ edges, e ⊆ claimed
  | rounds + 1, free, claimed =>
      ∃ M : Finset (Fin n), M ⊆ free ∧ M.card = min m free.card ∧
        ∀ B : Finset (Fin n), B ⊆ free \ M → B.card = min b (free \ M).card →
          makerWins edges m b rounds ((free \ M) \ B) (claimed ∪ M)

/-- Winning probability on the independent-edge random s-uniform hypergraph.
With positive quotas, n rounds suffice to exhaust n vertices. Once the
board is empty both moves are forced to be empty. -/
noncomputable def winProbability (n s m b : ℕ) (p : ℝ) : ℝ :=
  let possible := (Finset.univ : Finset (Fin n)).powersetCard s
  let winning := possible.powerset.filter (fun E => makerWins E m b n Finset.univ ∅)
  ∑ E ∈ winning, p ^ E.card * (1 - p) ^ (possible.card - E.card)

/-- In the global regime a single constant separates asymptotically certain
Breaker wins from asymptotically certain Maker wins. -/
theorem main :
    ∀ m b s : ℕ, 0 < m → m ≤ b → m + 2 ≤ s →
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
        ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Icc (0 : ℝ) 1) →
          ((∀ᶠ n : ℕ in atTop, p n ≤ (C - ε) / (n : ℝ) ^ (s - 1)) →
            Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 0)) ∧
          ((∀ᶠ n : ℕ in atTop, (C + ε) / (n : ℝ) ^ (s - 1) ≤ p n) →
            Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 1)) := by
  sorry

end OMA.S_arxiv_2011_13217
