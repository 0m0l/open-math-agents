import OMAStatements.S_oeis_a235728

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a235728.R1: positivity, the single value-one case, and the sigma-form claim of A235728

A235728 counts the `k` with `0 < k < n - 2` for which `2m + 1`, `m(m+1) - prime(m)` and
`m(m+1) + prime(m)` are prime with `m = phi(k) + phi(n-k)/2`.  The entry states three claims, and
`main` is their conjunction:

* `H1`: the count is positive for every `n > 5`.
* `H2`: the count is `1` exactly for `n = 191`.
* `H3`: every `n > 8` with `n != 32` has `0 < k < n - 2` with `m = sigma(k) + phi(n-k)/2`
  satisfying the same three primality conditions.

`H3` replaces `phi(k)` by `sigma(k)`, so it is a separate claim.
-/

namespace OMA.R_oeis_a235728_R1

open OMA.S_oeis_a235728

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n = 191))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 8 < n → n ≠ 32 → ∃ k : ℕ, 0 < k ∧ k + 2 < n ∧
        Good (ArithmeticFunction.sigma 1 k + Nat.totient (n - k) / 2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a235728.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a235728_R1
