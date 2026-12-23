import OMAStatements.S_oeis_a261653

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a261653.R1: positivity after 6 and the prime-or-practical witness claim of A261653

A261653 counts the primes `p < n` for which `n - p - 1` and `n + p + 1` are both prime or both
practical.  The entry states two claims, and `main` is their conjunction:

* `H1`: the count is positive for every `n > 6`.
* `H2`: every `n > 2` has a prime `p < n` with `n - (p-1)` and `n + (p-1)` both prime or both
  practical.

`H2` shifts the two arguments by `p - 1` instead of `p + 1`, so it is a separate witness claim.
-/

namespace OMA.R_oeis_a261653_R1

open OMA.S_oeis_a261653

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 6 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (((n - (p - 1)).Prime ∧
      (n + (p - 1)).Prime) ∨
        (Practical (n - (p - 1)) ∧ Practical (n + (p - 1)))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261653.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a261653_R1
