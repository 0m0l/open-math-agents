import OMAStatements.S_oeis_a238890

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238890.R1: the count of prime-minus-prime-count witnesses split into positivity and the value-one exception

A238890 counts, for each `n`, the `k` in `1, ..., n` for which
`prime(k * n) - π(k * n)` is prime, where `prime(m)` is the `m`-th prime.  The entry states two
conjectures (Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: the count is always positive.  Every `n` has at least one witness.
* `H2`: the count is never `1` once `n > 28`; a single witness cannot be the last one.

The two claims are independent: a sequence of counts can be everywhere positive and still take the
value `1` at large `n`, and it can avoid `1` after 28 and still vanish somewhere.
-/

namespace OMA.R_oeis_a238890_R1

open OMA.S_oeis_a238890

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < countPrimeDifferences n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 28 < n → countPrimeDifferences n ≠ 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238890.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238890_R1
