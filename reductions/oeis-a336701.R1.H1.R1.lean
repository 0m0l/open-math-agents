import OMAReductions.R_oeis_a336701_R1

-- Reduction oeis-a336701.R1.H1.R1 of step oeis-a336701.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a336701_R1_H1_R1

/-- The `v = 0` branch, after clearing the two powers of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → ArithmeticFunction.sigma 1 k ≠ 4 * k + 3

/-- The `v = 1` branch, after clearing the two powers of two. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → ArithmeticFunction.sigma 1 k ≠ 4 * k + 2

theorem main : H1 → H2 → OMA.R_oeis_a336701_R1.H1 := by
  intro h1 h2 k v w hk he _ hvw _ _ heq
  rcases (show (v = 0 ∧ w = 2) ∨ (v = 1 ∧ w = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · apply h1 k hk he
    norm_num at heq
    omega
  · apply h2 k hk he
    norm_num at heq
    omega

end OMA.R_oeis_a336701_R1_H1_R1
