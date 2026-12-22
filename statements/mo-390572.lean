import Mathlib

/-!
# Existence of $\{0,1\}$-solution to a system of linear equations with coefficients in $\{0,1\}$

Source: https://mathoverflow.net/questions/390572
Credit: @marcusbuffett
-/

namespace OMA.S_mo_390572

open scoped BigOperators

open Finset

/-- A sufficient condition for exact cover. Rows are encoded by the sets of
columns whose coefficients are one. The columns admit a cyclic order in
which each row is an interval, and the fractional solution has integral total
weight. The integral solution can be chosen to preserve that total weight. -/
theorem main : ∀ (m n : ℕ) (rows : Fin m → Finset ℕ),
    (∀ i, ∃ l r : ℕ, l ≤ r ∧ r ≤ n ∧
        (rows i = Ico l r ∨ rows i = range n \ Ico l r)) →
    ∀ (x : ℕ → ℝ) (q : ℤ),
      (∀ j < n, x j ∈ Set.Icc 0 1) →
      (∀ i, ∑ j ∈ rows i, x j = 1) →
      (∑ j ∈ range n, x j) = (q : ℝ) →
      ∃ y : ℕ → ℤ, (∀ j < n, y j = 0 ∨ y j = 1) ∧
        (∀ i, ∑ j ∈ rows i, y j = 1) ∧ (∑ j ∈ range n, y j) = q := by
  sorry

end OMA.S_mo_390572
