import OMAStatements.S_oeis_a238459

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238459.R1: q(n-p) + 1 and q(n-p) - 1 with the strict partition function

A238459 is the strict-partition analogue of A238458: `q(m)` counts the partitions of `m` into
distinct parts, and the entry states two conjectures (Zhi-Wei Sun), whose conjunction is `main`:

* `H1`: for every `n > 2` some prime `p < n` makes `q(n - p) + 1` prime.
* `H2`: for every `n > 6` some prime `p < n` makes `q(n - p) - 1` prime.

The thresholds differ (`2` against `6`) and the two sets of witnesses are unrelated.
-/

namespace OMA.R_oeis_a238459_R1

open OMA.S_oeis_a238459

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (q (n - p) + 1).Prime)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 6 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (q (n - p) - 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238459.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238459_R1
