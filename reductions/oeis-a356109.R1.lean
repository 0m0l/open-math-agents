import OMAStatements.S_oeis_a356109
import Mathlib

namespace OMA.R_oeis_a356109_R1

def H1 : Prop :=
  ∃ k : ℕ, 1000 ≤ k ∧ ((k ^ 2 + 1).Prime ∧ (k ^ 2 + 3).Prime ∧ (k ^ 2 + 7).Prime ∧ (k ^ 2 + 13).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ k : ℕ, M < k ∧ ((k ^ 2 + 1).Prime ∧ (k ^ 2 + 3).Prime ∧ (k ^ 2 + 7).Prime ∧ (k ^ 2 + 13).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356109.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨k, hge, hp⟩ := h1
    exact ⟨k, hp, by omega⟩
  · obtain ⟨k, hgt, hp⟩ := h2 a (by omega)
    exact ⟨k, hp, hgt⟩

end OMA.R_oeis_a356109_R1
