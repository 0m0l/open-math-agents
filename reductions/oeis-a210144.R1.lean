import OMAStatements.S_oeis_a210144

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a210144.R1: the least modulus separating primorials: primality of every term and the quadratic bound

A210144 is the least `m > 1` for which the primorials `p(1)#, ..., p(n)#` are pairwise distinct
modulo `m`.  The entry states two conjectures (Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: every term is prime.
* `H2`: `a(n) < n^2` for every `n > 1`.

The prime `a(n)` is the least splitter, so `H1` says the obstruction is always a prime modulus; `H2`
bounds how far that modulus can be.  Each can hold without the other.
-/

namespace OMA.R_oeis_a210144_R1

open OMA.S_oeis_a210144

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n).Prime)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → a n < n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210144.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a210144_R1
