import OMAStatements.S_oeis_a245305
import Mathlib

namespace OMA.R_oeis_a245305_R1

def H1 : Prop :=
  ∃ k : ℕ, 1000 ≤ k ∧ ((4 * k + 1).Prime ∧ (4 * k + 3).Prime ∧ (6 * k + 5).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ k : ℕ, M < k ∧ ((4 * k + 1).Prime ∧ (4 * k + 3).Prime ∧ (6 * k + 5).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245305.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨k, hge, hp⟩ := h1
    exact ⟨k, hp, by omega⟩
  · obtain ⟨k, hgt, hp⟩ := h2 a (by omega)
    exact ⟨k, hp, hgt⟩

end OMA.R_oeis_a245305_R1
