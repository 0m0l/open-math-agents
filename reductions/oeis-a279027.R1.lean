import OMAStatements.S_oeis_a279027

/-!
# Reduction of OEIS A279027 (every 2n with n >= 3 is p + q with primes p, q and p = 3 mod 4)

`OMA.S_oeis_a279027.main` states the conjecture of the entry. We split the range:

* `H1`: every 2n with 3 ≤ n ≤ 40000 is p + q with p, q prime and p ≡ 3 (mod 4). This is a finite
  computation; the step proof checks it in the Lean kernel (one witness p per n, tested against a
  bitset prime sieve).
* `H2`: the same for every n > 40000. This is the open part: it strengthens the binary Goldbach
  conjecture, and the entry gives no proof (only data).
-/

namespace OMA.R_oeis_a279027_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 40000 → 0 < OMA.S_oeis_a279027.primeCount n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 40000 < n → 0 < OMA.S_oeis_a279027.primeCount n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279027.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 40000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a279027_R1
