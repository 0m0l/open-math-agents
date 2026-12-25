import OMAReductions.R_oeis_a245305_R1

/-!
Split tail 1000 ≤ M at M = 2000.
-/

namespace OMA.R_oeis_a245305_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 1000 ≤ M → M ≤ 2000 → ∃ k : ℕ, M < k ∧ ((4 * k + 1).Prime ∧ (4 * k + 3).Prime ∧ (6 * k + 5).Prime)

def H2 : Prop :=
  ∀ M : ℕ, 2000 < M → ∃ k : ℕ, M < k ∧ ((4 * k + 1).Prime ∧ (4 * k + 3).Prime ∧ (6 * k + 5).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a245305_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 2000
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_oeis_a245305_R1_H2_R1
