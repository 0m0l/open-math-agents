import OMAStatements.S_oeis_a335225

/-!
# Reduction of OEIS A335225 (every 2n with n >= 3 is p + q with odd primes p <= q and q - p < n)

`OMA.S_oeis_a335225.main` states the conjecture of the entry. We split the range:

* `H1`: for 3 ≤ n ≤ 22000, 2n = p + q with p ≤ q odd primes and q - p < n. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness p = n - w per n, tested
  against a bitset prime sieve).
* `H2`: the same for every n > 22000. This is the open part of the conjecture (a strengthening of the
  binary Goldbach conjecture); the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a335225_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 22000 → 1 ≤ OMA.S_oeis_a335225.a n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 22000 < n → 1 ≤ OMA.S_oeis_a335225.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335225.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 22000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a335225_R1
