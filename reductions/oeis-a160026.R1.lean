import OMAStatements.S_oeis_a160026
import Mathlib

namespace OMA.R_oeis_a160026_R1

def H1 : Prop :=
  ∃ p : ℕ, 25 ≤ p ∧ (p.Prime ∧ (p ^ 4 + 17 ^ 4 + 3 ^ 4).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 25 ≤ M → ∃ p : ℕ, M < p ∧ (p.Prime ∧ (p ^ 4 + 17 ^ 4 + 3 ^ 4).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160026.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 25
  · obtain ⟨p, hge, hp⟩ := h1
    exact ⟨p, hp, by omega⟩
  · obtain ⟨p, hgt, hp⟩ := h2 a (by omega)
    exact ⟨p, hp, hgt⟩

end OMA.R_oeis_a160026_R1
