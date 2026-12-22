import OMAStatements.S_mo_404618

namespace OMA.R_mo_404618_R1

open OMA.S_mo_404618

-- Credit: @bigdegenenergy.

/-- Horizontally adjacent ants have least positive return time 28. -/
def H1 : Prop :=
  ∀ p q : Cell, (p.1 - q.1).natAbs = 1 → p.2 = q.2 →
    IsLeast {t : ℕ | 0 < t ∧ Returns p q t} 28

/-- The congruence for the remaining admissible separations. -/
def H2 : Prop :=
  ∀ p q : Cell, Odd (p.1 - q.1).natAbs → Even (p.2 - q.2).natAbs →
    ((p.1 - q.1).natAbs ≠ 1 ∨ p.2 ≠ q.2) →
    ∀ T : ℕ, IsLeast {t | 0 < t ∧ Returns p q t} T → T % 8 = 4

theorem main : H1 → H2 → type_of% @OMA.S_mo_404618.main := by
  intro h1 h2 p q ho he T hT
  by_cases h : (p.1 - q.1).natAbs = 1 ∧ p.2 = q.2
  · have h28 := h1 p q h.1 h.2
    have e : T = 28 := le_antisymm (hT.2 h28.1) (h28.2 hT.1)
    exact ⟨3, e⟩
  · have hn : (p.1 - q.1).natAbs ≠ 1 ∨ p.2 ≠ q.2 := not_and_or.mp h
    have hm := h2 p q ho he hn T hT
    refine ⟨T / 8, ?_⟩
    omega

end OMA.R_mo_404618_R1
