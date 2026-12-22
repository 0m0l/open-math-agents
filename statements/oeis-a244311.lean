import Mathlib

/-!
# The two- and three-digit terms of OEIS A244311

Source: https://oeis.org/A244311 (name, comments and example; data `13, 19, 31, 37, 79, 109,
113, 139, 193, 317, 331, 911, 991, 1453, ...`).
A244311 lists the primes with `d` digits that give another prime when acted on by the
standard superpermutation of `d` symbols: the digits of the prime are selected in the order
the superpermutation lists the positions. The standard superpermutations used here are
`121` for `d = 2` and `123121321` for `d = 3`; the example of the entry: `109` is a term since
`109101901` is prime.

Conventions: for a two digit number `p` with digits `a b` the transform is the number with
digits `a b a`; for a three digit number with digits `a b c` it is the number with digits
`a b c a b a c b a`. Primality is Mathlib's `Nat.Prime`.

Stated here: for `10 ≤ p < 1000`, `p` is prime with a prime transform if and only if `p` is
one of `13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991`; these are exactly the
terms of the sequence below `1000`.

Credit: @yhay81

Not stated: the terms with four or more digits, whose superpermutations are longer (and, for
five or more symbols, depend on the choice the entry's comments discuss).
-/

namespace OMA.S_oeis_a244311

/-- The transform of a two or three digit number by the standard superpermutation
(`121` for two digits, `123121321` for three digits). -/
def transform (p : ℕ) : ℕ :=
  if p < 100 then
    100 * (p / 10) + 10 * (p % 10) + p / 10
  else
    let a := p / 100
    let b := p / 10 % 10
    let c := p % 10
    a * 10 ^ 8 + b * 10 ^ 7 + c * 10 ^ 6 + a * 10 ^ 5 + b * 10 ^ 4 + a * 10 ^ 3 + c * 10 ^ 2 +
      b * 10 + a

theorem main : ∀ p : ℕ, 10 ≤ p → p < 1000 →
    (p.Prime ∧ (transform p).Prime ↔
      p ∈ ({13, 19, 31, 37, 79, 109, 113, 139, 193, 317, 331, 911, 991} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a244311
