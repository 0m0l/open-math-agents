import OMAStatements.S_mo_83435

-- Reduction mo-83435.R1 of Linear independence over Q of logarithmic powers of prime numbers
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-83435 (powers of the logarithms of the primes)

The target says that for every exponent `q ≥ 1` the powers `(log pₖ) ^ q` of the logarithms of
the primes are linearly independent over `ℚ`. The exponent splits the statement into a known
first case and the open general case.

* H1: the first powers `q = 1`. The logarithms of the primes are linearly independent over `ℚ`:
  a rational linear relation among them exponentiates to a product of prime powers equal to `1`,
  and unique factorization forces every exponent to vanish.
* H2: the higher powers `q ≥ 2`. This is open already for `q = 2` (a Schanuel-type statement).

`main` splits on `q`: the case `q = 1` is `H1`, the case `q ≥ 2` is `H2`.
-/

namespace OMA.R_mo_83435_R1

open OMA.S_mo_83435

/-- First powers: the logarithms of the primes are linearly independent over `ℚ`. -/
def H1 : Prop :=
  LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 1)

/-- Higher powers: for `q ≥ 2` the `q`-th powers of the logarithms of the primes are linearly
independent over `ℚ`. -/
def H2 : Prop :=
  ∀ q : ℕ, 2 ≤ q → LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)

theorem main : H1 → H2 → type_of% @OMA.S_mo_83435.main := by
  intro h1 h2 q hq
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    exact h1
  · exact h2 q hq2

end OMA.R_mo_83435_R1
