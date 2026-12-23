import OMAStatements.S_oeis_a072779

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a072779.R1: the threshold at 2n^2 and the semiprime identity of A072779

A072779 is `a(n) = sigma_2(n) + phi(n) * sigma(n)`.  The entry states two conjectures, the two
conjuncts of `main`:

* `H1`: `2 n^2 <= a(n)` for every `n > 0`, with equality exactly for `n = 1` and the primes.
* `H2`: `a(n) = 2 + 2 n^2` exactly when `n` is a product of two distinct primes.

`H1` is the lower bound together with its equality case; `H2` is the corresponding identity one
step above it.
-/

namespace OMA.R_oeis_a072779_R1

open OMA.S_oeis_a072779

/-- Step H1: the bound 2n^2 with its equality case -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 2 * n ^ 2 ≤ a n ∧ (a n = 2 * n ^ 2 ↔ n = 1 ∨ Nat.Prime n))

/-- Step H2: the identity a(n) = 2 + 2n^2 for products of two distinct primes -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (a n = 2 + 2 * n ^ 2 ↔ IsProductOfTwoDistinctPrimes n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072779.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a072779_R1
