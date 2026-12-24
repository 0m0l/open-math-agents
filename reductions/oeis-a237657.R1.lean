import OMAStatements.S_oeis_a237657

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237657.R1: positivity and the three prime-existence variants of A237657

A237657 counts the `n < m < 2*n` for which `pi(m)` and `pi(m^2)` are both prime.  The entry
states:

* `H1`: the count is positive for every `n > 8`.
* `H2`: for `n > 1` some prime `p <= n` makes `n + pi(p)` prime.
* `H3`: for `n > 5` some prime `p` with `n < p < 2*n` makes `pi(p)` prime.
* `H4`: for `n > 20` some prime `p` with `n < p < 2*n` makes `pi(p^2)` prime.

These are the four conjuncts of `main`.
-/

namespace OMA.R_oeis_a237657_R1

open OMA.S_oeis_a237657

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 8 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ p, p.Prime ∧ p ≤ n ∧ (n + Nat.primeCounting p).Prime)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting p).Prime)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, 20 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (Nat.primeCounting (p ^ 2)).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a237657.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a237657_R1
