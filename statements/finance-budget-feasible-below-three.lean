import Mathlib

/-!
# Can a deterministic budget-feasible procurement auction beat ratio 3 for an additive buyer?

Source: https://arxiv.org/abs/1902.04635
Credit: @SkylerIreland

A buyer with budget `B > 0` faces sellers `1, …, n`. Seller `i` offers one item of publicly known
value `v_i ≥ 0` and has a private cost `c_i ∈ [0, B]`; `v(S) = ∑_{i ∈ S} v_i`. A deterministic
mechanism for `(n, v, B)` maps each reported cost vector `c ∈ [0, B]^n` to a winner set
`W(c) ⊆ {1, …, n}` and payments `p_i(c) ≥ 0`. It is admissible if for all `c`, all `i` and all
`c_i' ∈ [0, B]`: `p_i(c) = 0` if `i ∉ W(c)` and `p_i(c) ≥ c_i` if `i ∈ W(c)`; (truthfulness)
`p_i(c) - c_i 1{i ∈ W(c)} ≥ p_i(c_i', c_{-i}) - c_i 1{i ∈ W(c_i', c_{-i})}`; (budget)
`∑_i p_i(c) ≤ B`. Let `OPT(c) = max {v(S) : ∑_{i ∈ S} c_i ≤ B}`. Prove or disprove: there is a
constant `α < 3` such that for all `n ≥ 1`, `v ∈ ℝ≥0^n` and `B > 0` some admissible deterministic
mechanism satisfies `OPT(c) ≤ α v(W(c))` for every `c ∈ [0, B]^n`. No running-time requirement.

Sellers are `Fin n`. The mechanism is given on all of `ℝ^n` but only its values on `[0, B]^n`
matter; `(c_i', c_{-i})` is `Function.update c i c'`.
-/

namespace OMA.S_finance_budget_feasible_below_three

/-- The mechanism `(W, p)` is admissible for the budget `B`. -/
def Admissible {n : ℕ} (B : ℝ) (W : (Fin n → ℝ) → Finset (Fin n))
    (p : (Fin n → ℝ) → Fin n → ℝ) : Prop :=
  ∀ c : Fin n → ℝ, (∀ i, c i ∈ Set.Icc 0 B) →
    (∀ i, 0 ≤ p c i) ∧ (∀ i, i ∉ W c → p c i = 0) ∧ (∀ i ∈ W c, c i ≤ p c i) ∧
      (∀ i, ∀ c' ∈ Set.Icc 0 B,
        p (Function.update c i c') i - (if i ∈ W (Function.update c i c') then c i else 0) ≤
          p c i - (if i ∈ W c then c i else 0)) ∧
      ∑ i, p c i ≤ B

/-- `OPT(c)`, the integral knapsack optimum. -/
noncomputable def OPT {n : ℕ} (v : Fin n → ℝ) (B : ℝ) (c : Fin n → ℝ) : ℝ :=
  sSup {x | ∃ S : Finset (Fin n), ∑ i ∈ S, c i ≤ B ∧ x = ∑ i ∈ S, v i}

theorem main : ∃ α : ℝ, α < 3 ∧ ∀ n : ℕ, 1 ≤ n → ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) →
    ∀ B : ℝ, 0 < B → ∃ (W : (Fin n → ℝ) → Finset (Fin n)) (p : (Fin n → ℝ) → Fin n → ℝ),
      Admissible B W p ∧ ∀ c : Fin n → ℝ, (∀ i, c i ∈ Set.Icc 0 B) →
        OPT v B c ≤ α * ∑ i ∈ W c, v i := by
  sorry

end OMA.S_finance_budget_feasible_below_three
