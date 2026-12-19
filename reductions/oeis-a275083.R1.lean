import OMAStatements.S_oeis_a275083

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a275083.R1: the exceptional list and the infinitude in the missing classes

A275083 lists the `n = 0, 1 mod 4` not of the form `x^3 + y^2 + z^2`.  Zhi-Wei Sun's conjecture has
two parts, the two conjuncts of `main`:

* `H1`: within `1, 0 mod 4`, `n` is not represented exactly when it is one of the eighteen listed
  terms.
* `H2`: for `r = 2` and `r = 3` there are infinitely many `n = r mod 4` that are not represented.

`H1` is the complete list, `H2` the infinitude in the other two classes.
-/

namespace OMA.R_oeis_a275083_R1

open OMA.S_oeis_a275083

/-- Step H1: the complete list of unrepresented n = 0, 1 mod 4 -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → (n % 4 = 0 ∨ n % 4 = 1) → (¬ Rep n ↔ n ∈ known))

/-- Step H2: infinitely many unrepresented n in the classes 2 and 3 mod 4 -/
def H2 : Prop :=
  (∀ r : ℕ, (r = 2 ∨ r = 3) → Set.Infinite {n : ℕ | 0 < n ∧ n % 4 = r ∧ ¬ Rep n})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275083.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a275083_R1
