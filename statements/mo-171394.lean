import Mathlib

/-!
# MO 171394: positive, unimodal, log-concave sequences and a sign change

Source: https://mathoverflow.net/questions/171394
Credit: Sudharsan Rajendiran

A real sequence `(a_n)_{n ≥ 0}` is unimodal if for some `m` we have `a_0 < a_1 < ⋯ < a_m` and
`a_m > a_{m+1} > a_{m+2} > ⋯`, and log-concave if `a_k / a_{k+1} > a_{k-1} / a_k` for all `k ≥ 1`.
The asker asks whether, for every positive unimodal log-concave sequence, there is an `n` with
`(Σ_{k=0}^n C(n,k) (a_{k+1} - a_k) (-1)^{n-k}) · (Σ_{k=0}^n C(n,k) (a_{k+1} + a_k) (-1)^{n-k}) < 0`,
i.e. whether `e^{-x}(f' - f)` and `e^{-x}(f' + f)` (with `f = Σ a_k x^k / k!`) must have a pair of
Taylor coefficients of opposite sign at the same index. The asker's wording (can we prove that
they must) suggests the affirmative answer, which is what is stated here.

Conventions: log-concavity is written for positive terms as `a_{k-1} a_{k+1} < a_k^2` for `k ≥ 1`
(equivalent to the ratio form since all terms are positive).
-/

namespace OMA.S_mo_171394

/-- Strict unimodality: strictly increasing up to some index `m`, strictly decreasing after it. -/
def Unimodal (a : ℕ → ℝ) : Prop :=
  ∃ m : ℕ, (∀ k, k < m → a k < a (k + 1)) ∧ (∀ k, m ≤ k → a (k + 1) < a k)

/-- Strict log-concavity `a_k / a_{k+1} > a_{k-1} / a_k` for `k ≥ 1`, for positive terms. -/
def LogConcave (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → a (k - 1) * a (k + 1) < a k ^ 2

/-- `Σ_{k=0}^n C(n,k) (a_{k+1} - a_k) (-1)^{n-k}`. -/
def S1 (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (a (k + 1) - a k) * (-1) ^ (n - k)

/-- `Σ_{k=0}^n C(n,k) (a_{k+1} + a_k) (-1)^{n-k}`. -/
def S2 (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (a (k + 1) + a k) * (-1) ^ (n - k)

theorem main :
    ∀ a : ℕ → ℝ, (∀ k, 0 < a k) → Unimodal a → LogConcave a →
      ∃ n : ℕ, S1 a n * S2 a n < 0 := by
  sorry

end OMA.S_mo_171394
