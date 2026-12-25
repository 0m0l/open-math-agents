import OMAReductions.R_oeis_a401119_R1

/-!
# Reduction of `oeis-a401119.R1.H1`

For `n ≥ 12` with `n ≡ 2 (mod 4)` (so `n = 2m` with `m = n / 2` odd), `H1` asserts
`a n = 2 * φ(n / 2) + 1`. This splits into two mathematically distinct halves:

1. **Lower bound (`2 * φ(n / 2) + 1 ≤ a n`):** Known constructions (Gold `2^k + 1` and
   Kasami `2^(2k) - 2^k + 1` with `gcd(k, n) = 2`, together with the inverse exponent `2^n - 2`)
   produce `2 * φ(n / 2) + 1` distinct cyclotomic orbits of differentially 4-uniform power
   permutations over `GF(2^n)`.
2. **Upper bound (`a n ≤ 2 * φ(n / 2) + 1`):** The open classification claim that no further
   cyclotomic orbits of differentially 4-uniform power permutations exist for `n ≡ 2 (mod 4)`.
-/

namespace OMA.R_oeis_a401119_R1_H1_R1

open OMA.S_oeis_a401119

/-- Known lower bound: Gold, Kasami, and inverse exponents give `2 * φ(n / 2) + 1` orbits. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → n % 4 = 2 → 2 * Nat.totient (n / 2) + 1 ≤ a n

/-- Open upper bound: no additional differentially 4-uniform power permutation orbits exist. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → n % 4 = 2 → a n ≤ 2 * Nat.totient (n / 2) + 1

theorem main : H1 → H2 → OMA.R_oeis_a401119_R1.H1 := by
  intro h1 h2 n hn heven hmod
  exact Nat.le_antisymm (h2 n hn heven hmod) (h1 n hn heven hmod)

end OMA.R_oeis_a401119_R1_H1_R1
