import OMAReductions.R_arxiv_2407_00238_R1

-- Reduction arxiv-2407.00238.R1.H1.R1 of step arxiv-2407.00238.R1.H1
-- Credit: @subagent-reductions
--
-- The step asserts the braid index of two closures attached to a `largerFamily`: the family
-- itself and its mirror strips.  The two assertions are independent and `main` recovers the
-- conjunction, so the split is lossless.  No `∃`-constant, hence no monotonicity question.

namespace OMA.R_arxiv_2407_00238_R1_H1_R1

/-- Braid index of the larger family. -/
def H1 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    OMA.S_arxiv_2407_00238.AllBraidIndex (OMA.S_arxiv_2407_00238.largerFamily m a) (2 + a.sum)

/-- Braid index of the mirror strips of the larger family. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a : List ℕ), 1 < m → (∀ k ∈ a, 1 < k) → (∃ k ∈ a, k ≤ m) →
    OMA.S_arxiv_2407_00238.AllBraidIndex
      (OMA.S_arxiv_2407_00238.mirrorStrips (OMA.S_arxiv_2407_00238.largerFamily m a)) (2 + a.sum)

theorem main : H1 → H2 → OMA.R_arxiv_2407_00238_R1.H1 := by
  intro h1 h2 m a hm ha hk
  exact ⟨h1 m a hm ha hk, h2 m a hm ha hk⟩

end OMA.R_arxiv_2407_00238_R1_H1_R1
