import Mathlib

namespace OMA.S_oeis_a259934

/-- `d n` is the number of divisors of `n` (A000005). -/
def d (n : ℕ) : ℕ := (Nat.divisors n).card

/-- If `a(k), a(k+1), a(k+2)` form an arithmetic progression for a sequence `a`
satisfying the A259934 recurrence `a(n) = a(n-1) + d(a(n))`, then `a(k+1)` lies in
A175304, i.e. `d(a(k+1) + d(a(k+1))) = d(a(k+1))`. -/
theorem main :
    ∀ (a : ℕ → ℕ),
      a 0 = 0 →
      (∀ n, 1 ≤ n → a n = a (n - 1) + d (a n)) →
      ∀ k : ℕ, a k + a (k + 2) = 2 * a (k + 1) →
        d (a (k + 1) + d (a (k + 1))) = d (a (k + 1)) := by
  sorry

end OMA.S_oeis_a259934
