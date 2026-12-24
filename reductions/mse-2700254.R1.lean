import OMAStatements.S_mse_2700254
import Mathlib

namespace OMA.R_mse_2700254_R1

def H1 : Prop :=
  ∃ n : ℕ, 1000 ≤ n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ n : ℕ, M < n ∧ (0 < n ∧ (n ^ 2 + n + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_mse_2700254.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨n, hge, hp⟩ := h1
    exact ⟨n, hp, by omega⟩
  · obtain ⟨n, hgt, hp⟩ := h2 a (by omega)
    exact ⟨n, hp, hgt⟩

end OMA.R_mse_2700254_R1
