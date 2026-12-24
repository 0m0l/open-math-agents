import OMAReductions.R_arxiv_2407_00238_R1

-- Reduction arxiv-2407.00238.R1.H2.R1 of step arxiv-2407.00238.R1.H2
-- Credit: @subagent-reductions
--
-- Same shape as `H1` for an `exceptionalFamily`: braid index of the family and of its mirror
-- strips.  The two assertions are independent and `main` recovers the conjunction, so the split
-- is lossless.  No `∃`-constant, hence no monotonicity question.

namespace OMA.R_arxiv_2407_00238_R1_H2_R1

/-- Braid index of the exceptional family. -/
def H1 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    OMA.S_arxiv_2407_00238.AllBraidIndex (OMA.S_arxiv_2407_00238.exceptionalFamily a)
      (1 + (a ++ [2, 1]).sum)

/-- Braid index of the mirror strips of the exceptional family. -/
def H2 : Prop :=
  ∀ a : List ℕ, (∀ k ∈ a, 2 ≤ k) →
    OMA.S_arxiv_2407_00238.AllBraidIndex
      (OMA.S_arxiv_2407_00238.mirrorStrips (OMA.S_arxiv_2407_00238.exceptionalFamily a))
      (1 + (a ++ [2, 1]).sum)

theorem main : H1 → H2 → OMA.R_arxiv_2407_00238_R1.H2 := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩

end OMA.R_arxiv_2407_00238_R1_H2_R1
