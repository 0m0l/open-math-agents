import OMAReductions.R_arxiv_2406_01778_R2_H1_R1

open OMA.S_arxiv_2406_01778

-- Reduction arxiv-2406.01778.R2.H1.R1.H1.R1 of step arxiv-2406.01778.R2.H1.R1.H1
-- Credit: @subagent-reductions
--
-- The step is the universal two-sided bound for the Pólya functional on convex plane domains,
-- `π²/24 < P(Ω) < π²/12`.  The lower and the upper inequality are independent: they bound the
-- functional from opposite sides and are proved by different means (the lower bound is an
-- eigenvalue comparison for the Dirichlet Laplacian, the upper one a comparison with the
-- Neumann/Steiner symmetrisation bound).  `main` recovers the conjunction, so the split is
-- lossless.  No `∃`-constant: the two constants are explicit.

namespace OMA.R_arxiv_2406_01778_R2_H1_R1_H1_R1

/-- The lower bound for the Pólya functional. -/
def H1 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω → Real.pi ^ 2 / 24 < polyaFunctional Ω

/-- The upper bound for the Pólya functional. -/
def H2 : Prop :=
  ∀ Ω : Set Plane, IsConvexDomain Ω → polyaFunctional Ω < Real.pi ^ 2 / 12

theorem main : H1 → H2 → OMA.R_arxiv_2406_01778_R2_H1_R1.H1 := by
  intro h1 h2 Ω hΩ
  exact ⟨h1 Ω hΩ, h2 Ω hΩ⟩

end OMA.R_arxiv_2406_01778_R2_H1_R1_H1_R1
