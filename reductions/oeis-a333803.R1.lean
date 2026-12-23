import OMAStatements.S_oeis_a333803
import Mathlib

namespace OMA.R_oeis_a333803_R1

def H1 : Prop :=
  ∃ p : ℕ, 1000 ≤ p ∧ (p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p ^ 2 + 1).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → ∃ p : ℕ, M < p ∧ (p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p ^ 2 + 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333803.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro a
  by_cases ha : a < 1000
  · obtain ⟨p, hge, hp⟩ := h1
    exact ⟨p, hp, by omega⟩
  · obtain ⟨p, hgt, hp⟩ := h2 a (by omega)
    exact ⟨p, hp, hgt⟩

end OMA.R_oeis_a333803_R1
