import OMAStatements.S_oeis_a264010

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a264010.R1: positivity, the value-one list and the two triangular variants of A264010

A264010 counts the triples `(x, y, z)` of naturals with `y` or `y+1` prime, `z` or `z+1` prime, and
`n = x^2 + y(y+1) + z(z+1)/2`.  The entry states:

* `H1`: the count is positive for every `n > 2`.
* `H2`: the count is `1` exactly for the ten listed values (including `1125`).
* `H3`: every `n > 2` is `x(x+1) + y(y+1)/2 + z(z+1)/2` with `x` or `x+1` prime and `y` or `y+1`
  prime.
* `H4`: every `n > 7` is `x(x+1) + y(y+1)/2 + 3*z(z+1)/2` with `y` or `y+1` prime and `z` or `z+1`
  prime.

These are the four conjuncts of `main`.
-/

namespace OMA.R_oeis_a264010_R1

open OMA.S_oeis_a264010

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ({3, 4, 5, 6, 10, 11, 15, 20, 29, 1125} : Finset ℕ)))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, PP x ∧ PP y ∧
          x * (x + 1) + y * (y + 1) / 2 + z * (z + 1) / 2 = n)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, 7 < n → ∃ x y z : ℕ, PP y ∧ PP z ∧
          x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a264010.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a264010_R1
