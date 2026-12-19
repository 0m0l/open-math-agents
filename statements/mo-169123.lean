import Mathlib

/-!
# Existence of unbalanced left `d`-regular `(k, ε)`-expander graphs

Source: https://mathoverflow.net/questions/169123

Given node sets `U = Fin n` and `V = Fin m` and a bipartite adjacency relation
`adj : Fin n → Fin m → Prop`, the neighborhood of a subset `S ⊆ U` is
`{v : Fin m | ∃ u ∈ S, adj u v}`. The graph is left `d`-regular if every `u : Fin n`
has `d` neighbors, and is a `(k, ε)`-expander if for every nonempty `S ⊆ U` with
`|S| ≤ k`, `|N(S)| > (1 - ε) * d * |S|`.

The post asks for a proof that whenever `n ≥ 2k ≥ 2` and `ε > 0`, there exists a
`(k, ε)`-expander with `d = O(log(n / k) / ε)` and `m = O(k * log(n / k) / ε^2)`.

Formalization domain notes:
- We require `S.Nonempty`, since `|N(∅)| = 0 > (1 - ε) * d * 0 = 0` is impossible.
- We require `ε < 1`, since `d = O(log(n / k) / ε)` vanishes for large `ε` while
  `d ≥ 1` is needed for expansion, and `(1 - ε)`-expansion is non-trivial only for
  `0 < ε < 1`.
- The post's preamble mentions `n > m`, which holds in the unbalanced regime
  `C₂ * k * log(n / k) / ε^2 < n` (for small `ε` with `k = n / 2`, e.g. `n = 4, k = 2, ε = 1/4`,
  no `(k, ε)`-expander with `m < n` exists at all). We state the full parameter-free
  existence bound `d ≤ C₁ * log(n / k) / ε` and `m ≤ C₂ * k * log(n / k) / ε^2`,
  which in particular gives `m < n` whenever `C₂ * k * log(n / k) / ε^2 < n`.
-/

namespace OMA.S_mo_169123

noncomputable section

/-- The neighborhood of a left subset `S ⊆ Fin n` in a bipartite graph `adj : Fin n → Fin m → Prop`. -/
def neighbors {n m : ℕ} (adj : Fin n → Fin m → Prop) (S : Set (Fin n)) : Set (Fin m) :=
  {v : Fin m | ∃ u ∈ S, adj u v}

/-- Left `d`-regularity: every vertex in `Fin n` has exactly `d` neighbors in `Fin m`. -/
def IsLeftDRegular {n m : ℕ} (adj : Fin n → Fin m → Prop) (d : ℕ) : Prop :=
  ∀ u : Fin n, {v : Fin m | adj u v}.ncard = d

/-- `(k, ε)`-expansion for a bipartite graph: every nonempty subset `S` of `Fin n` of size at
most `k` has strictly more than `(1 - ε) * d * |S|` neighbors in `Fin m`. -/
def IsExpander {n m : ℕ} (adj : Fin n → Fin m → Prop) (d k : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Set (Fin n), S.Nonempty → S.ncard ≤ k →
    (1 - ε) * (d : ℝ) * (S.ncard : ℝ) < ((neighbors adj S).ncard : ℝ)

/-- For all `n ≥ 2k ≥ 2` and `0 < ε < 1`, there exists a left `d`-regular `(k, ε)`-expander
with `d ≤ C₁ * log(n / k) / ε` and `m ≤ C₂ * k * log(n / k) / ε^2` (and hence `m < n`
in the unbalanced regime `C₂ * k * log(n / k) / ε^2 < n`). -/
theorem main :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n k : ℕ) (ε : ℝ), 2 ≤ 2 * k → 2 * k ≤ n → 0 < ε → ε < 1 →
        ∃ (m d : ℕ) (adj : Fin n → Fin m → Prop),
          (d : ℝ) ≤ C₁ * Real.log ((n : ℝ) / k) / ε ∧
          (m : ℝ) ≤ C₂ * (k : ℝ) * Real.log ((n : ℝ) / k) / ε ^ 2 ∧
          (C₂ * (k : ℝ) * Real.log ((n : ℝ) / k) / ε ^ 2 < n → m < n) ∧
          IsLeftDRegular adj d ∧
          IsExpander adj d k ε := by
  sorry

end

end OMA.S_mo_169123
