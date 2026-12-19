import OMAStatements.S_oeis_a297997

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a297997.R1: the step bounds of b and the infinitude of each step length

A297997 is the increasing sequence `b` of the near-complementary equation of `a`.  The entry
conjectures two facts about the gaps of `b`, the two conjuncts of `main`:

* `H1`: the gap `b(k) - b(k-1)` is `1`, `2` or `3` for every `k >= 1`.
* `H2`: for each `d` in `{1, 2, 3}` the gap equals `d` infinitely often.

`H1` bounds the gaps; `H2` says each allowed gap keeps recurring.  Together they say the gaps form
an aperiodic word on three letters.
-/

namespace OMA.R_oeis_a297997_R1

open OMA.S_oeis_a297997

/-- Step H1: every gap of b is 1, 2 or 3 -/
def H1 : Prop :=
  (∀ k ≥ 1, b (k - 1) + 1 ≤ b k ∧ b k ≤ b (k - 1) + 3)

/-- Step H2: each of the three gaps occurs infinitely often -/
def H2 : Prop :=
  (∀ d ∈ ({1, 2, 3} : Finset ℕ), {k : ℕ | 1 ≤ k ∧ b k = b (k - 1) + d}.Infinite)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297997.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a297997_R1
