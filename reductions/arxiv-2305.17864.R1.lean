import OMAStatements.S_arxiv_2305_17864

/-!
# Conjunction split of `arxiv-2305.17864`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_arxiv_2305_17864_R1

open OMA.S_arxiv_2305_17864

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  ¬ Conjecture62

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  ¬ Conjecture61

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2305_17864.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2305_17864_R1
