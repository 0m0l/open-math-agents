import Mathlib

/-!
# A248370: a(n+1) is the smallest prime beyond a(n) such that a(n+1) modulo a(n) is (congruent to) a prime; start with a(0)=1.

Source: https://oeis.org/A248370
Credit: @jagraj28

Source formula (OEIS A248370, entry by Eric Angelini and M. F. Hasler, Oct 05 2014):
  If a(n)+2 is prime, then a(n+1) = a(n)+2, else a(n+1) > 2*a(n), since a(n)+p is even
  for primes a(n), p > 2.

The comment selected for this problem (Shevelev cites El Bachraoui, Lemoine-Levy's
conjecture and A046927) only cites references and states no claim of its own; the formula
above is the precise mathematical claim of the entry, and it is what is formalized here.

Interpretation choices:
- a(n+1) modulo a(n) is read as the least nonnegative residue `a (n+1) % a n`, which must be
  a prime (with the weaker reading congruent to a prime the condition would hold for every
  prime beyond a(n) > 1, by Dirichlet, and the listed data would be the primes).
- a(0) = 1 and a(1) = 3 are taken from the data: for n = 0 every residue modulo 1 is 0, so
  the rule cannot produce a(1); the rule defines a(n+1) for every n >= 1.
- The sequence is described by its defining properties: any a : ℕ → ℕ with a(0) = 1,
  a(1) = 3 and a(n+1) the least prime p > a(n) with p % a(n) prime (n >= 1) satisfies the
  formula for every n >= 0. Such a sequence exists by Dirichlet's theorem (primes congruent
  to 2 modulo a(n)).
-/

namespace OMA.S_oeis_a248370

/-- The defining property of A248370 (a(0) = 1, a(1) = 3, and for n >= 1 the next term is the
smallest prime beyond a(n) whose residue modulo a(n) is prime). -/
def IsA248370 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 3 ∧
    ∀ n : ℕ, 1 ≤ n → IsLeast {p : ℕ | p.Prime ∧ a n < p ∧ (p % a n).Prime} (a (n + 1))

theorem main : ∀ a : ℕ → ℕ, IsA248370 a → ∀ n : ℕ,
    ((a n + 2).Prime → a (n + 1) = a n + 2) ∧
    (¬ (a n + 2).Prime → a (n + 1) > 2 * a n) := by
  sorry

end OMA.S_oeis_a248370
