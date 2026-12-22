import OMAReductions.R_RiemannZetaValues_irrational_odd_R1

-- Credit: @Oceanswave

/-!
# Irrationality of Odd Zeta Values `ζ(2n + 1)` (`n ≥ 3`): Real Series and Apéry–Dirichlet Criterion

`RiemannZetaValues.irrational_odd.R1.H3` asks that for every `n ≥ 3`, there exists an irrational
real number `x` such that `riemannZeta (2 * n + 1) = x`.

This reduction eliminates `ℂ`, `riemannZeta`, `∃ x`, and `Irrational` via two classical pillars:
1. **Real Dirichlet-series identification**: for every `n ≥ 1`,
   `riemannZeta (2 * n + 1) = ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) : ℂ)`.
2. **Apéry–Dirichlet linear-forms irrationality criterion**: any real number `α` admitting
   arbitrarily small nonzero integer linear forms `0 < |q * α - p| < ε` is irrational.

* `H1`: Real Dirichlet-series representation of `riemannZeta (2 * n + 1)` (`n ≥ 1`) and the
  Apéry–Dirichlet linear-forms irrationality criterion for arbitrary `α : ℝ`.
* `H2`: Existence of arbitrarily small nonzero integer linear forms
  `0 < |q * (∑' k : ℕ, 1 / (k + 1) ^ (2 * n + 1)) - p| < ε` for every `n ≥ 3` and `ε > 0`.
-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1

/-- Classical bridge: `riemannZeta (2 * n + 1)` (`n ≥ 1`) equals the real Dirichlet series
`∑' k : ℕ, 1 / (k + 1) ^ (2 * n + 1)`, and any real number admitting arbitrarily small nonzero
integer linear forms `0 < |q * α - p| < ε` is irrational. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    riemannZeta (2 * (n : ℂ) + 1) =
      ((∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) : ℂ)) ∧
  (∀ α : ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ p q : ℤ,
      0 < |(q : ℝ) * α - (p : ℝ)| ∧ |(q : ℝ) * α - (p : ℝ)| < ε) →
    Irrational α)

/-- Linear-forms irrationality target for odd zeta values `n ≥ 3`: for every `ε > 0`, there exist
integers `p, q` with `0 < |q * ∑' k, 1 / (k + 1) ^ (2 * n + 1) - p| < ε`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ,
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| < ε

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1.H3 := by
  intro h1 h2 n hn
  refine ⟨∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1), h1.2 _ (h2 n hn), ?_⟩
  push_cast
  exact h1.1 n (by omega)

end OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1
