import OMAStatements.S_oeis_a262887

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a262887.R1: five stated representation claims for x^3 + y^2 + pi(z^2) and its relatives

A262887 counts the ordered ways to write `n` as `x^3 + y^2 + pi(z^2)` with `z > 0` and `z-1` or
`z+1` prime.  The entry states five separate claims, and `main` is their conjunction:

* `H1`: every `n > 0` has such a representation.
* `H2`: every `n` is `x^2 + y^2 + pi(z^2)` with `x ≤ y`, `z > 0` and `z-1` or `z+1` prime.
* `H3`: every `n > 1` has a representation with `y` or `z` prime.
* `H4`: every `n > 1` is `x^3 + pi(y^2) + pi(z^2)` with `y, z > 0` and `y` or `z` prime.
* `H5`: every `n > 1` is `x^2 + pi(p^2) + pi(q^2)` with `0 < q ≤ p` and `p` prime.

Five different forms and side conditions: `H1` and `H3` share a form but differ in the extra
condition, and `H2`, `H4`, `H5` are statements about other polynomials entirely.
-/

namespace OMA.R_oeis_a262887_R1

open OMA.S_oeis_a262887

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ∃ x y z : ℕ, 0 < z ∧ ((z - 1).Prime ∨ (z + 1).Prime) ∧
        x ^ 3 + y ^ 2 + Nat.primeCounting (z ^ 2) = n) ∧ (∀ n : ℕ, ∃ x y z : ℕ, x ≤ y ∧ 0 < z ∧ ((z - 1).Prime ∨ (z + 1).Prime) ∧
        x ^ 2 + y ^ 2 + Nat.primeCounting (z ^ 2) = n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ x y z : ℕ, 0 < z ∧ (y.Prime ∨ z.Prime) ∧
        x ^ 3 + y ^ 2 + Nat.primeCounting (z ^ 2) = n)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ (y.Prime ∨ z.Prime) ∧
        x ^ 3 + Nat.primeCounting (y ^ 2) + Nat.primeCounting (z ^ 2) = n) ∧ (∀ n : ℕ, 1 < n → ∃ x p q : ℕ, 0 < q ∧ q ≤ p ∧ p.Prime ∧
        x ^ 2 + Nat.primeCounting (p ^ 2) + Nat.primeCounting (q ^ 2) = n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262887.main := by
  intro h1 h2 h3
  exact ⟨h1.1, h1.2, h2, h3.1, h3.2⟩

end OMA.R_oeis_a262887_R1
