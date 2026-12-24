import Mathlib

/-!
# Does every rational solvency game have a computable optimal strategy?

Source: https://arxiv.org/abs/2609.19438
Credit: @SkylerIreland

Prove or disprove: every rational solvency game has an optimal memoryless strategy `σ` that is a
computable function (for each game separately).

* A rational solvency game is a finite nonempty set `𝓐` of actions with integers `ℓ, m ≥ 1`; each
  action `A` is a probability distribution `P_A` on `{-ℓ, …, m}` with rational values.
* An investor with fortune `n ∈ ℤ`, while `n > 0`, picks an action `A`, draws a gain `k ∼ P_A`
  independently of the past, and the fortune becomes `n + k`. Ruin occurs when the fortune is
  `≤ 0`. `p(n)` is the infimum over all strategies of the probability of ever being ruined from
  `n`.
* A memoryless strategy is `σ : ℕ>0 → 𝓐`; it is optimal if its ruin probability from every `n > 0`
  equals `p(n)`. An optimal memoryless strategy always exists.

The actions are `Fin a` (`a ≥ 1`) and `P A k` is the probability of the gain `k`. A memoryless
strategy is a map `ℕ → Fin a` whose value at `0` is never used. The ruin probability is the limit
of the probability of ruin within `T` steps, computed by the one-step recursion. Since an optimal
memoryless strategy exists, `p(n)` is also the infimum over memoryless strategies, which is how it
is written here.
-/

namespace OMA.S_finance_solvency_game_computable_strategy

/-- The probability of ruin within `T` steps from fortune `n` when `σ` is played. -/
noncomputable def ruinWithin {a : ℕ} (ℓ m : ℕ) (P : Fin a → ℤ → ℚ) (σ : ℕ → Fin a) :
    ℕ → ℤ → ℝ
  | 0, n => if n ≤ 0 then 1 else 0
  | T + 1, n => if n ≤ 0 then 1 else
      ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) m, (P (σ n.toNat) k : ℝ) * ruinWithin ℓ m P σ T (n + k)

/-- The probability of ever being ruined from `n` when `σ` is played. -/
noncomputable def ruin {a : ℕ} (ℓ m : ℕ) (P : Fin a → ℤ → ℚ) (σ : ℕ → Fin a) (n : ℤ) : ℝ :=
  ⨆ T, ruinWithin ℓ m P σ T n

/-- `p(n)`: the infimum of the ruin probabilities from `n`. -/
noncomputable def optRuin {a : ℕ} (ℓ m : ℕ) (P : Fin a → ℤ → ℚ) (n : ℤ) : ℝ :=
  ⨅ σ : ℕ → Fin a, ruin ℓ m P σ n

theorem main : ∀ a : ℕ, 1 ≤ a → ∀ ℓ m : ℕ, 1 ≤ ℓ → 1 ≤ m → ∀ P : Fin a → ℤ → ℚ,
    (∀ A k, 0 ≤ P A k) → (∀ A, ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) m, P A k = 1) →
      ∃ σ : ℕ → Fin a, Computable σ ∧ ∀ n : ℕ, 0 < n → ruin ℓ m P σ n = optRuin ℓ m P n := by
  sorry

end OMA.S_finance_solvency_game_computable_strategy
