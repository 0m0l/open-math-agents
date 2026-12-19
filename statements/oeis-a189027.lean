import Mathlib

/-!
# A189027: There appear to be at least n primes in the range (x-2*sqrt(x), x] for all x >= a(n).

Source: https://oeis.org/A189027
Credit: @stoyanov-x

The source's sequence A189025 counts primes in `(x - 2 * sqrt x, x]`, with
the lower endpoint excluded and the upper endpoint included. Its offset is
`x = 1, 2, ...`, so the quantification below is over positive natural
numbers. By the OEIS sequence convention, `a(n)` is the least prime `R`
such that every interval starting at `x = R` contains at least `n` primes.

The theorem asserts that this threshold exists for every `n > 0`, which is
the precise content of the sequence's conjecture.
-/

namespace OMA.S_oeis_a189027

/-- Number of primes `p` satisfying `x - 2 * sqrt x < p <= x`. -/
noncomputable def count (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun p : ℕ =>
    Nat.Prime p ∧ (x : ℝ) - 2 * Real.sqrt (x : ℝ) < (p : ℝ)).card

/-- `R` is a prime threshold for the conjecture indexed by `n`. -/
def IsThreshold (n R : ℕ) : Prop :=
  R.Prime ∧ ∀ x : ℕ, R ≤ x → n ≤ count x

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ R : ℕ, IsLeast {R : ℕ | IsThreshold n R} R := by
  sorry

end OMA.S_oeis_a189027
