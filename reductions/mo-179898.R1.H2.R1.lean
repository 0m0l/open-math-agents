import OMAReductions.R_mo_179898_R1

-- Reduction mo-179898.R1.H2.R1 of step mo-179898.R1.H2
-- Credit: @subagent-reductions
--
-- The step says that both composites of two chart maps on the four-sphere are symplectic limits.
-- The two composites are independent and `main` recovers the conjunction, so the split is
-- lossless.  No `∃`-constant.

namespace OMA.R_mo_179898_R1_H2_R1

/-- The composite in the first order. -/
def H1 : Prop :=
  ∀ e₀ e₁ : OpenPartialHomeomorph OMA.S_mo_179898.FourSphere OMA.S_mo_179898.Model,
    OMA.S_mo_179898.IsSymplecticLimit (e₀.symm.trans e₁)

/-- The composite in the reverse order. -/
def H2 : Prop :=
  ∀ e₀ e₁ : OpenPartialHomeomorph OMA.S_mo_179898.FourSphere OMA.S_mo_179898.Model,
    OMA.S_mo_179898.IsSymplecticLimit (e₁.symm.trans e₀)

theorem main : H1 → H2 → OMA.R_mo_179898_R1.H2 := by
  intro h1 h2 e₀ e₁
  exact ⟨h1 e₀ e₁, h2 e₀ e₁⟩

end OMA.R_mo_179898_R1_H2_R1
