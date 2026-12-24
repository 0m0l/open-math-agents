import Mathlib

/-!
# Sharp upper bound on the number of real roots of sums of radicals (MathOverflow 447673)

Let $n \ge 2$, let $a_1 < b_1 < a_2 < b_2 < \dots < a_n < b_n$ be real, and let $k_1, \dots, k_n$ be
real and not all zero. The claimed sharp answer: (1) $f(x) = \sum_i k_i \sqrt{x - a_i}$ has at most
$n - 1$ distinct real zeros on $[a_n, \infty)$, and (2) $g(x) = \sum_i k_i (\sqrt{x - a_i} - \sqrt{x - b_i})$
has at most $n - 1$ distinct real zeros on $[b_n, \infty)$; the bound is sharp in the strong sense that
every prescribed set of $n - 1$ points of the closed half-line is the zero set of some such sum.

Indices run over `Fin n`. A point lies in $[a_n, \infty)$ exactly when it is at least every $a_i$, and
in $[b_n, \infty)$ exactly when it is at least every $b_i$. "At most $n - 1$ zeros" is stated as: every
finite set of zeros has at most $n - 1$ elements (so an infinite zero set is excluded). Sharpness is
stated as: for every set $Z$ of $n - 1$ points of the half-line there are coefficients, not all zero,
whose sum vanishes at every point of $Z$; with the bound, its zeros on the half-line are then exactly $Z$.

Source: https://mathoverflow.net/questions/447673 (community proposal:
https://github.com/lefttosolve2/open-math-agents/issues/186072)
Credit: @heitorefernandes
-/

namespace OMA.S_mo_447673_roots

/-- $f(x) = \sum_i k_i \sqrt{x - a_i}$. -/
noncomputable def f {n : ℕ} (a k : Fin n → ℝ) (x : ℝ) : ℝ := ∑ i, k i * Real.sqrt (x - a i)

/-- $g(x) = \sum_i k_i (\sqrt{x - a_i} - \sqrt{x - b_i})$. -/
noncomputable def g {n : ℕ} (a b k : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, k i * (Real.sqrt (x - a i) - Real.sqrt (x - b i))

/-- At most $n - 1$ zeros for $f$ on $[a_n, \infty)$ and for $g$ on $[b_n, \infty)$, and every
$(n - 1)$-point subset of each half-line is attained. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ a b : Fin n → ℝ,
      (∀ i, a i < b i) → (∀ i j : Fin n, i < j → b i < a j) →
      (∀ k : Fin n → ℝ, k ≠ 0 → ∀ Z : Finset ℝ,
          (∀ x ∈ Z, (∀ i, a i ≤ x) ∧ f a k x = 0) → Z.card ≤ n - 1) ∧
      (∀ k : Fin n → ℝ, k ≠ 0 → ∀ Z : Finset ℝ,
          (∀ x ∈ Z, (∀ i, b i ≤ x) ∧ g a b k x = 0) → Z.card ≤ n - 1) ∧
      (∀ Z : Finset ℝ, Z.card = n - 1 → (∀ x ∈ Z, ∀ i, a i ≤ x) →
          ∃ k : Fin n → ℝ, k ≠ 0 ∧ ∀ x ∈ Z, f a k x = 0) ∧
      (∀ Z : Finset ℝ, Z.card = n - 1 → (∀ x ∈ Z, ∀ i, b i ≤ x) →
          ∃ k : Fin n → ℝ, k ≠ 0 ∧ ∀ x ∈ Z, g a b k x = 0) := by
  sorry

end OMA.S_mo_447673_roots
