import OMAStatements.S_oeis_a259645
import Mathlib

namespace OMA.R_oeis_a259645_R1

def H1 : Prop :=
  ∃ m : ℕ, 1000 ≤ m ∧ ((m ^ 2 + 1).Prime ∧ (3 * m - 1).Prime ∧ (m ^ 2 + m + 41).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ m : ℕ, M < m ∧ ((m ^ 2 + 1).Prime ∧ (3 * m - 1).Prime ∧ (m ^ 2 + m + 41).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259645.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨m, hge, hp⟩ := h1
    exact ⟨m, hp, by omega⟩
  · obtain ⟨m, hgt, hp⟩ := h2 a (by omega)
    exact ⟨m, hp, hgt⟩

end OMA.R_oeis_a259645_R1
