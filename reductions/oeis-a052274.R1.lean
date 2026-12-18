import OMAStatements.S_oeis_a052274

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a052274.R1: Mathar's three formulas for distinct 5th powers modulo prime powers

A052274 counts the distinct 5th powers modulo `n`.  R. J. Mathar's formula section conjectures the
value at every prime power, in three branches:

* `H1`: `a(5^e) = 1 + 4 * 5^(e+3) / (5^5 - 1)` when `e % 5` is not `1`.
* `H2`: `a(5^e) = 5 + 4 * 5^(e+3) / (5^5 - 1)` when `e % 5 = 1`.
* `H3`: `a(p^e) = 1 + (p-1) * p^(e+4) / (gcd(p-1, 5) * (p^5 - 1))` for primes `p != 5`.

These are the three conjuncts of `main`; the division is the floor of the integer quotient, as in
the entry.
-/

namespace OMA.R_oeis_a052274_R1

open OMA.S_oeis_a052274

/-- Step H1: the exponent class 0, 2, 3, 4 mod 5 for the prime 5 -/
def H1 : Prop :=
  (∀ e : ℕ, e % 5 ≠ 1 → a (5 ^ e) = 1 + (5 - 1) * 5 ^ (e + 3) / (5 ^ 5 - 1))

/-- Step H2: the exponent class 1 mod 5 for the prime 5 -/
def H2 : Prop :=
  (∀ e : ℕ, e % 5 = 1 → a (5 ^ e) = 5 + (5 - 1) * 5 ^ (e + 3) / (5 ^ 5 - 1))

/-- Step H3: every prime p other than 5 -/
def H3 : Prop :=
  (∀ p e : ℕ, p.Prime → p ≠ 5 → a (p ^ e) = 1 + (p - 1) * p ^ (e + 4) / (Nat.gcd (p - 1) 5 * (p ^ 5 - 1)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a052274.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a052274_R1
