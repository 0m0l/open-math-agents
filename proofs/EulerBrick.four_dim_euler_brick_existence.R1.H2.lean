import OMAReductions.R_EulerBrick_four_dim_euler_brick_existence_R1

-- Step EulerBrick.four_dim_euler_brick_existence.R1.H2: hypothesis H2 of reduction EulerBrick.four_dim_euler_brick_existence.R1
-- Credit: @emirhanbakir
-- H2 := (∀ n > 3, ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides) → ∃ sides : Fin 4 → ℕ+, IsEulerHyperBrick 4 sides

theorem OMA.solution : OMA.R_EulerBrick_four_dim_euler_brick_existence_R1.H2 := by
  intro h
  exact h 4 (by decide)
