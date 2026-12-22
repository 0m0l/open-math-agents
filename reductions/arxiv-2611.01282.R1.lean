import OMAStatements.S_arxiv_2611_01282

/-!
# Conjunction split of `arxiv-2611.01282`

The target `main` is a conjunction of 4 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2611_01282_R1

open OMA.S_arxiv_2611_01282

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∃ S, IsDistinctCoveringSystem S ∧ HasMinModulusAndLcm S 8 20160)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∃ S, IsDistinctCoveringSystem S ∧ HasMinModulusAndLcm S 9 75600)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  (∃ S, IsDistinctCoveringSystem S ∧ HasMinModulusAndLcm S 10 302400)

/-- The fourth conjunct of `main`. -/
def H4 : Prop :=
  (∃ S, IsDistinctCoveringSystem S ∧ HasMinModulusAndLcm S 11 3326400)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_01282.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_arxiv_2611_01282_R1
