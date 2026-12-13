import OMAStatements.S_oeis_a224197

/-!
# Reduction of OEIS A224197

For every `n ≥ 2` the target combines one **existence/density** claim with two **quantitative bounds**:

1. `Set.Infinite {b | p n ^ 2 < b ∧ (val n b).Prime}` — **infinitely many** `b > p n ²` have `val n b` prime: a
   Euclid-style infinitude statement inside a shifted range.
2. `a n ≤ (n + 1)^2 * (n + 2)^2` — an explicit **upper bound** on `a n`.
3. `a n < p (n+1) * p (n+2)` — a sharper **comparison** against the product of the next two primes.

These are independent in kind: (1) is an infinitude statement about an auxiliary predicate `val`, while (2) and (3) are
different upper bounds on `a n` (one explicit polynomial, one in terms of neighbouring primes). Neither bound implies the
other, and the infinitude claim says nothing about `a`. Splitting gives three separately attackable claims; `main`
regroups them.
-/

namespace OMA.R_oeis_a224197_R1

open OMA.S_oeis_a224197

/-- Infinitely many `b` above `p n ²` give a prime `val n b`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Set.Infinite {b : ℕ | p n ^ 2 < b ∧ (val n b).Prime}

/-- The explicit polynomial upper bound on `a n`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → a n ≤ (n + 1) ^ 2 * (n + 2) ^ 2

/-- The bound against the product of the next two primes. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → a n < p (n + 1) * p (n + 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a224197.main := by
  intro h1 h2 h3 n hn
  exact ⟨h1 n hn, h2 n hn, h3 n hn⟩

end OMA.R_oeis_a224197_R1
