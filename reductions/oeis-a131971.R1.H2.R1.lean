import OMAReductions.R_oeis_a131971_R1

/-!
Split tail 3 < k at k = 20.
-/

namespace OMA.R_oeis_a131971_R1_H2_R1

open OMA.S_oeis_a131971

def H1 : Prop :=
  ∀ k : ℕ, 3 < k → k ≤ 20 → ∃ g : ℕ, 2 ≤ g ∧ ∀ h : ℕ, 1 ≤ h → h ≤ k → a (g + h) = a (g + h - 1) + a (g + h - 2) + a (g + h - 3)

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ g : ℕ, 2 ≤ g ∧ ∀ h : ℕ, 1 ≤ h → h ≤ k → a (g + h) = a (g + h - 1) + a (g + h - 2) + a (g + h - 3)

theorem main : H1 → H2 → OMA.R_oeis_a131971_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 20
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a131971_R1_H2_R1
