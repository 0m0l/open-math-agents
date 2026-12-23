import OMAStatements.S_oeis_a117054

/-!
# Reduction of OEIS A117054 (every odd number 2n + 1 >= 5 is a prime plus k(k+1) with k >= 1)

`OMA.S_oeis_a117054.main` states the conjecture of the entry. We split the range:

* `H1`: for 2 ≤ n ≤ 35000, 2n + 1 = p + k(k+1) with p prime and k ≥ 1. This is a finite computation;
  the step proof checks it in the Lean kernel (one witness k per n, tested against a bitset prime
  sieve).
* `H2`: the same for every n > 35000. This is the open part of the conjecture (it is equivalent to
  2n + 1 = p + 2T with T a positive triangular number, a sibling of Sun's prime plus triangular
  conjecture); the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a117054_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 35000 → 0 < OMA.S_oeis_a117054.a (2 * n + 1)

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 35000 < n → 0 < OMA.S_oeis_a117054.a (2 * n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a117054.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 35000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a117054_R1
