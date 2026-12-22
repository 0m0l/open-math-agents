import FormalConjectures.Wikipedia.Mersenne

/-!
# Reduction R3 for the New Mersenne Conjecture at odd prime exponents

The statement is split at the exponent 127, the largest exponent for which all three
conditions of the conjecture are known to hold together.

* `H1` is the finite verification: the statement for every odd prime `p ≤ 127`. This is a
  computation (Lucas-Lehmer tests, Lucas primality certificates for the Wagstaff numbers,
  explicit divisors for the composite cases).
* `H2` is the statement beyond 127 on the special exponents `2 ^ k ± 1`, `4 ^ k ± 3`: there the
  Mersenne number is prime exactly when the Wagstaff number is.
* `H3` is the statement beyond 127 off the special exponents: the Mersenne number and the
  Wagstaff number are never both prime.

`H2` and `H3` together are the open part; `H1` is not needed for them and they do not
overlap with it. Reduction R2 of the same problem cuts at 23 and keeps the range above 23 as
one hypothesis; here the verified range reaches 127 and the open range is separated into its
special and non-special exponents.
-/

namespace OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R3

open Mersenne

/-- The finite range: every odd prime exponent up to 127. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → p ≤ 127 → NewMersenneConjectureStatement p

/-- Beyond 127, on special exponents the two primality conditions agree. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → 127 < p → Nat.IsSpecialForm p →
  ((mersenne p).Prime ↔ Nat.GivesWagstaffPrime p)

/-- Beyond 127, off the special exponents the two primality conditions never hold together. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → Odd p → 127 < p → ¬ Nat.IsSpecialForm p →
  ¬ ((mersenne p).Prime ∧ Nat.GivesWagstaffPrime p)

theorem main : H1 → H2 → H3 → type_of% @Mersenne.new_mersenne_conjecture.variants.prime := by
  intro h1 h2 h3 p hp h
  rcases Nat.lt_or_ge 127 p with hlt | hle
  · by_cases hs : Nat.IsSpecialForm p
    · have hiff := h2 p hp h hlt hs
      exact ⟨fun _ => hs, fun hm => hiff.mp hm.1, fun hw => hiff.mpr hw.1⟩
    · have hno := h3 p hp h hlt hs
      exact ⟨fun hmw => absurd hmw hno, fun hm => absurd hm.2 hs, fun hw => absurd hw.2 hs⟩
  · exact h1 p hp h hle

end OMA.R_Mersenne_new_mersenne_conjecture_variants_prime_R3
