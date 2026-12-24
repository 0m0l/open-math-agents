import Mathlib

/-!
# Primes in Short Intervals [x - x^theta, x], Bertrand's Postulate, and Lowering x_0

Source: https://mathoverflow.net/q/402398 (question body on explicit `x_0` for
`[x - x^theta, x]` containing a prime for all `x > x_0`, lowering `x_0` by
checking finite prime gaps, Baker-Harman-Pintz `theta = 0.525`, and comment `[1]`
on `[x, 2x]` containing a prime for all `x >= 1`).

This statement formalizes the exact proved theorems behind the question:

1. Real Bertrand's postulate (comment `[1]`): for every real `x >= 1`,
   there exists a prime `p : N` such that `x <= p <= 2 * x`.
2. Monotonicity in `theta`: for `1 <= x` and `theta_1 <= theta_2`, if
   `[x - x^(theta_1), x]` contains a prime then so does `[x - x^(theta_2), x]`.
3. Exact finite-gap lowering lemma (question body): given `0 <= theta < 1`,
   an asymptotic threshold `x_0`, and a finite list of primes `p_0, ..., p_k`
   with `1 <= p_0`, `p_i <= p_{i+1}`, `x_0 <= p_k`, and every gap satisfying
   `p_{i+1} - p_{i+1}^theta <= p_i`, every real `x >= p_0` has a prime in
   `[x - x^theta, x]`.
4. Explicit Baker-Harman-Pintz (`theta = 0.525 = 21/40`) lower bound on `x_0`:
   at `x = 126`, the interval `[126 - 126^(21/40), 126]` contains NO prime
   (since `113 < 126 - 126^(21/40)` and `114..126` are all composite), hence
   any valid threshold `x_0` for `theta = 21/40` must satisfy `126 <= x_0`.

What is not formalized: the Baker-Harman-Pintz theorem itself (`theta = 0.525`
for sufficiently large `x`) or computing an explicit upper bound on `x_0`.

Credit: @yhay81
-/

namespace OMA.S_mo_402398

theorem main :
    (∀ (x : ℝ), 1 ≤ x → ∃ p : ℕ, Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x) ∧
    (∀ (x θ₁ θ₂ : ℝ), 1 ≤ x → θ₁ ≤ θ₂ →
      (∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) →
      (∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ₂ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x)) ∧
    (∀ (θ x₀ : ℝ) (ps : ℕ → ℕ) (k : ℕ),
      0 ≤ θ → θ < 1 →
      (∀ x : ℝ, x₀ < x → ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) →
      (∀ i ≤ k, Nat.Prime (ps i)) →
      (∀ i < k, ps i ≤ ps (i + 1)) →
      (∀ i < k, (ps (i + 1) : ℝ) - (ps (i + 1) : ℝ) ^ θ ≤ (ps i : ℝ)) →
      x₀ ≤ (ps k : ℝ) →
      ∀ x : ℝ, (ps 0 : ℝ) ≤ x →
        ∃ p : ℕ, Nat.Prime p ∧ x - x ^ θ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) ∧
    ((∀ p : ℕ, Nat.Prime p → ¬ ((126 : ℝ) - (126 : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 126)) ∧
      ∀ x₀ : ℝ,
        (∀ x : ℝ, x₀ < x →
          ∃ p : ℕ, Nat.Prime p ∧ x - x ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ∧ (p : ℝ) ≤ x) →
        126 ≤ x₀) := by
  sorry

end OMA.S_mo_402398
