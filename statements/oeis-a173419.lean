import Mathlib.Data.Nat.Prime.Basic

/-!
# OEIS A173419: shortest arithmetic computations

Source: https://oeis.org/A173419

Dmitry Kamenetsky conjectured that computing a prime from 1 takes at least
as many operations as computing its predecessor. Each operation may add,
subtract, or multiply any two previously available integers, including
using the same integer twice.

An operation returning a value already available can be deleted from a
computation without changing the available values. Accordingly, the
search for a computation of at most (k) operations only adds fresh values.
-/

namespace OMA.S_oeis_a173419

/-- `reachable k t xs` means that `t` can be obtained from the available values
`xs` using at most `k` additional operations. -/
def reachable : ℕ → ℤ → List ℤ → Prop
  | 0, t, xs => t ∈ xs
  | k + 1, t, xs =>
      t ∈ xs ∨ ∃ a ∈ xs, ∃ b ∈ xs, ∃ c : ℤ,
        (c = a + b ∨ c = a - b ∨ c = a * b) ∧
        c ∉ xs ∧ reachable k t (c :: xs)

/-- Whenever a prime can be computed within a given budget, so can its predecessor.
This is equivalent to comparing the two minimum numbers of operations. -/
theorem main : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
    reachable k (p : ℤ) [1] → reachable k ((p : ℤ) - 1) [1] := by
  sorry

end OMA.S_oeis_a173419
