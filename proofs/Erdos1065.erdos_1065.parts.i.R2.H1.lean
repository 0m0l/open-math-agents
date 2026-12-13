import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R2

-- Step Erdos1065.erdos_1065.parts.i.R2.H1: hypothesis H1 of reduction Erdos1065.erdos_1065.parts.i.R2
-- Credit: @AaronChapman
-- H1 := ∃ p : ℕ, p ∈ {p | ∃ q k, p.Prime ∧ q.Prime ∧ p = 2 ^ k * q + 1}

/-- Seed: `7 = 2^1 · 3 + 1`. -/
theorem OMA.solution : OMA.R_Erdos1065_erdos_1065_parts_i_R2.H1 := by
  refine ⟨7, ?_⟩
  refine ⟨3, 1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
