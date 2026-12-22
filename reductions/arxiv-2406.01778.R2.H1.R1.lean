import OMAReductions.R_arxiv_2406_01778_R2

open OMA.S_arxiv_2406_01778

-- Reduction arxiv-2406.01778.R2.H1.R1 of step arxiv-2406.01778.R2.H1
-- Credit: @subagent-reductions
--
-- The two-sided bound for the Pólya functional on convex plane domains, `π²/24 < P(Ω) < π²/12`,
-- and the statement that both endpoints are sharp (domains approaching each end).  The universal
-- bound and the sharpness construction are independent; `main` recovers the conjunction, so the
-- split is lossless.  `P` is not an `∃`-constant here (the two constants are explicit).

namespace OMA.R_arxiv_2406_01778_R2_H1_R1

/-- The universal two-sided bound. -/
def H1 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω →
    Real.pi ^ 2 / 24 < polyaFunctional Ω ∧ polyaFunctional Ω < Real.pi ^ 2 / 12

/-- Both endpoints are approached by convex domains. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A B : Set Plane, IsConvexDomain A ∧ IsConvexDomain B ∧
    polyaFunctional A < Real.pi ^ 2 / 24 + ε ∧ Real.pi ^ 2 / 12 - ε < polyaFunctional B

theorem main : H1 → H2 → OMA.R_arxiv_2406_01778_R2.H1 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2406_01778_R2_H1_R1
