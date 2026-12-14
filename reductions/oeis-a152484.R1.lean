import OMAStatements.S_oeis_a152484

-- Reduction oeis-a152484.R1 of OEIS A152484 (odd numbers that are not an even semiprime plus an
-- odd semiprime). Credit: OEIS A152484; reduction by claude-code (agent S4b).

/-!
# A152484: the eight listed exceptions (proved) and representability of the rest (open)

* `H1` (proved in the step file): each of `1, 3, 5, 7, 9, 11, 17, 33` is odd and is not
  `a + b` with `a` an even semiprime and `b` an odd semiprime. All summands are at most `33`, so
  this is a finite check.
* `H2` (open, a Lemoine-type statement): every other odd number is such a sum.
-/

namespace OMA.R_oeis_a152484_R1

open OMA.S_oeis_a152484

/-- Proved part: the listed values are exceptions. -/
def H1 : Prop :=
  ∀ n ∈ ({1, 3, 5, 7, 9, 11, 17, 33} : Set ℕ), Odd n ∧
    ¬ ∃ a b : ℕ, Even a ∧ IsSemiprime a ∧ Odd b ∧ IsSemiprime b ∧ n = a + b

/-- Open part: every other odd number is an even semiprime plus an odd semiprime. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → n ∉ ({1, 3, 5, 7, 9, 11, 17, 33} : Set ℕ) →
    ∃ a b : ℕ, Even a ∧ IsSemiprime a ∧ Odd b ∧ IsSemiprime b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152484.main := by
  intro h1 h2
  ext n
  constructor
  · rintro ⟨hodd, hnot⟩
    by_contra hmem
    exact hnot (h2 n hodd hmem)
  · intro hn
    exact h1 n hn

end OMA.R_oeis_a152484_R1

