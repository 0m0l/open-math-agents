import Mathlib

/-!
# x^2 + 71 y^2 and Weber's Lehrbuch

Source: https://mathoverflow.net/questions/504582
Credit: @zarnab222-dev

This states the source's assertion for the primes q <= 1000 only (the source claims it up to 12345).
The source asserts: the primes p = u^2 + 71 v^2 (other than 71 itself), up to 12345, are precisely
the primes q up to that bound for which x^7 - 2x^6 - x^5 + x^4 + x^3 + x^2 - x - 1 = 0 (mod q) has
seven distinct roots, and asks: is it really true? Representability uses natural numbers u, v (signs do not matter); the number of distinct
roots mod q is the number of residues x in [0, q) with q dividing f(x), computed in the integers.
-/

namespace OMA.S_mo_504582

/-- The septic polynomial of the source. -/
def f (x : ℤ) : ℤ := x ^ 7 - 2 * x ^ 6 - x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 - x - 1

/-- The number of distinct roots of f modulo q. -/
def rootCount (q : ℕ) : ℕ := ((Finset.range q).filter (fun x : ℕ => (q : ℤ) ∣ f (x : ℤ))).card

theorem main : ∀ q : ℕ, q ≤ 1000 → q.Prime → q ≠ 71 →
    ((∃ u v : ℕ, q = u ^ 2 + 71 * v ^ 2) ↔ rootCount q = 7) := by
  sorry

end OMA.S_mo_504582
