import OMAStatements.S_mo_389752

/-! Split the finite Hex boundary-witness question from the asymptotic question. -/

namespace OMA.R_mo_389752_R1

open OMA.S_mo_389752

/-- A winning first move exists on the boundary of some board of size greater than two. -/
def H1 : Prop :=
  ∃ (n : ℕ) (x : Cell n), 2 < n ∧ edgeCell x ∧ winsOpening x

/-- The fraction of winning openings tends to zero or to one. -/
def H2 : Prop :=
  Filter.Tendsto fraction Filter.atTop (nhds 0) ∨
    Filter.Tendsto fraction Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_mo_389752.main := by
  intro h₁ h₂
  exact ⟨h₁, h₂⟩

end OMA.R_mo_389752_R1
