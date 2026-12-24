import OMAStatements.S_oeis_a275738

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275738.R1: positivity and the 449 exception of A275738

A275738 counts the quadruples `(w, x, y, z)` of nonnegative integers with `x > 0`, `y <= z`,
`y ≡ z (mod 2)` and `n = w^2 + x^2 (1 + y^2 + z^2)`.  The entry states two claims:

* `H1`: the count is positive for every `n > 0`.
* `H2`: every `n > 0` with `n != 449` is `4^k (1 + x^2 + y^2) + z^2` with `x ≡ y (mod 2)`.

`H2` is a separate representation claim about a different form, so it does not follow from `H1`.
-/

namespace OMA.R_oeis_a275738_R1

open OMA.S_oeis_a275738

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n → n ≠ 449 → ∃ k x y z : ℕ, x % 2 = y % 2 ∧
        4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275738.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a275738_R1
