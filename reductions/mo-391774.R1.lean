import OMAStatements.S_mo_391774

/-! Separate the two questions in MathOverflow 391774. -/

namespace OMA.R_mo_391774_R1

open OMA.S_mo_391774

/-- Every bounded Diophantine representation can be replaced by a unique one. -/
def H1 : Prop :=
  ∀ S : Set ℤ, boundedDiophantine S ↔ representedWithBound S 1

/-- The nonnegative integers admit a uniformly bounded Diophantine representation. -/
def H2 : Prop :=
  boundedDiophantine {n : ℤ | 0 ≤ n}

theorem main : H1 → H2 → type_of% @OMA.S_mo_391774.main := by
  intro h₁ h₂
  exact ⟨h₁, h₂⟩

end OMA.R_mo_391774_R1
