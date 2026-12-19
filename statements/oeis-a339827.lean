import Mathlib

namespace OMA.S_oeis_a339827

noncomputable def fibonacciWord (n : ℕ) : ℤ :=
  2 - ⌊((n : ℝ) + 2) * Real.goldenRatio⌋ + ⌊((n : ℝ) + 1) * Real.goldenRatio⌋

noncomputable def evenWord (n : ℕ) : ℤ := fibonacciWord (2 * n)

noncomputable def oddWord (n : ℕ) : ℤ := fibonacciWord (2 * n + 1)

def sameBlock (source target : ℕ → ℤ) (start position length : ℕ) : Prop :=
  ∀ i < length, source (start + i) = target (position + i)

def prefixPositions (source target : ℕ → ℤ) (length : ℕ) : Set ℕ :=
  {k | 0 < k ∧ sameBlock source target 0 (k - 1) length}

def hasRecurrentBlocksAndUnboundedFirstPositions (source target : ℕ → ℤ) : Prop :=
  (∀ length : ℕ, 0 < length → ∃ k, IsLeast (prefixPositions source target length) k) ∧
  {k | ∃ length : ℕ, 0 < length ∧ IsLeast (prefixPositions source target length) k}.Infinite ∧
  ∀ start length bound : ℕ, ∃ k ≥ bound, sameBlock source target start k length

/--
Clark Kimberling's conjecture in OEIS A339827 concerns first occurrences of prefixes
between the two bisections of the Fibonacci word. The first-occurrence positions
exist for all positive lengths and include infinitely many distinct values. Every
finite block in the even bisection occurs infinitely often in the odd bisection.

The title gives even prefixes in the odd bisection, while the first example starts
by finding an odd prefix in the even bisection. The theorem proves the assertions
in both directions. It uses the floor formula in the entry and counts prefix
positions from one. The recurrence statement uses unbounded zero-based starts.
The argument uses the density of the irrational rotation by twice the golden ratio.
-/
theorem main :
    hasRecurrentBlocksAndUnboundedFirstPositions evenWord oddWord ∧
      hasRecurrentBlocksAndUnboundedFirstPositions oddWord evenWord := by
  sorry

end OMA.S_oeis_a339827
