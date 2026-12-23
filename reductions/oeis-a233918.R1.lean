import OMAStatements.S_oeis_a233918

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a233918.R1: positivity and the three further halves of A233918

A233918 counts the `0 < k <= n/2` for which `(phi(k) + phi(n-k))/2` is prime.  The entry states
four parts:

* `H1`: the count is positive for every `n > 5`.
* `H2`: for `n > 5`, `n != 19`, some `0 < k < n` makes `phi(k) + phi(n-k) -+ 1` both prime.
* `H3`: for `n > 5` some `0 < k < n` makes `(phi(k)/2)^2 + (phi(n-k)/2)^2` prime.
* `H4`: for `n > 8` some `0 < k < n` makes `(sigma(k) + phi(n-k))/2` prime.

These are the four conjuncts of `main`.
-/

namespace OMA.R_oeis_a233918_R1

open ArithmeticFunction

open OMA.S_oeis_a233918

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 5 < n → n ≠ 19 → ∃ k, 0 < k ∧ k < n ∧
            (Nat.totient k + Nat.totient (n - k) - 1).Prime ∧
            (Nat.totient k + Nat.totient (n - k) + 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ k, 0 < k ∧ k < n ∧ Even (Nat.totient k) ∧ Even (Nat.totient (n - k)) ∧
            ((Nat.totient k / 2) ^ 2 + (Nat.totient (n - k) / 2) ^ 2).Prime)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, 8 < n → ∃ k, 0 < k ∧ k < n ∧ Even (sigma 1 k + Nat.totient (n - k)) ∧
            ((sigma 1 k + Nat.totient (n - k)) / 2).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a233918.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a233918_R1
