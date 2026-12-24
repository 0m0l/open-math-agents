import OMAStatements.S_oeis_a229166

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a229166.R1: triangular plus y with a prime triangular successor: existence everywhere, and with x, y positive

A229166 counts the ordered pairs `(x, y)` of nonnegative integers with
`x(x+1)/2 + y = n` and `y(y+1)/2 + 1` prime.  The entry states two conjectures (Zhi-Wei Sun), and
`main` is their conjunction:

* `H1`: every `n > 0` has such a pair, with `x` and `y` allowed to be zero.
* `H2`: off the list `1, 3, 60`, every `n > 0` has such a pair with both `x` and `y` positive.

`H2` is strictly stronger on its range: `x = 0` gives `n = y`, so `H1` also counts the solutions on
the `x = 0` axis, which is why the three exceptions are excluded in `H2` only.
-/

namespace OMA.R_oeis_a229166_R1

open OMA.S_oeis_a229166

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n →
        ∃ x y : ℕ, x * (x + 1) / 2 + y = n ∧ Nat.Prime (y * (y + 1) / 2 + 1))

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n → n ∉ ({1, 3, 60} : Finset ℕ) →
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * (x + 1) / 2 + y = n ∧
          Nat.Prime (y * (y + 1) / 2 + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229166.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a229166_R1
