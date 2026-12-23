import OMAStatements.S_oeis_a291191

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a291191.R1: four-part conjecture on four-square representations of 2n+1

A291191 counts the quadruples `(x, y, z, w)` with `x <= y`, `z <= w`, `x + y < z + w`,
`x^2 + y^2 + z^2 + w^2 = 2n + 1` and `2^(x+y) + 2^(z+w) + 1` prime.  The entry states four claims,
and `main` is their conjunction:

* `H1`: the count is positive for every `n > 0`.
* `H2`: the count is `1` exactly for the fifteen listed `n`.
* `H3`: every `n > 1` is a sum of four squares with `2^(x+y) + 2^(z+w)` a practical number.
* `H4`: every odd `n > 0` is a sum of four squares with `2^(x+y) + 3^(z+w)` prime.
* `H5`: every `n > 0` not divisible by 32 is a sum of four squares with `2^x + 3^y + 4^z` prime.

`H1` and `H2` are about the counting function; `H3`-`H5` are representation claims with three
different arithmetic side conditions, and the extra condition in `H5` (`32 ∤ n`) is part of the
stated claim.
-/

namespace OMA.R_oeis_a291191_R1

open OMA.S_oeis_a291191

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < a n) ∧ (∀ n : ℕ, 0 < n →
        (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ)))

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        IsPractical (2 ^ (x + y) + 2 ^ (z + w)))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 0 < n → Odd n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        (2 ^ (x + y) + 3 ^ (z + w)).Prime)

/-- Step H4. -/
def H4 : Prop :=
  (∀ n : ℕ, 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        (2 ^ x + 3 ^ y + 4 ^ z).Prime)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a291191.main := by
  intro h1 h2 h3 h4
  exact ⟨h1.1, h1.2, h2, h3, h4⟩

end OMA.R_oeis_a291191_R1
