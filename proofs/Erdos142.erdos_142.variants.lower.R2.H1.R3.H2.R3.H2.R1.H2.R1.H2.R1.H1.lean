import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro n x hx
  exact (Nat.le_floor_iff hx).symm
