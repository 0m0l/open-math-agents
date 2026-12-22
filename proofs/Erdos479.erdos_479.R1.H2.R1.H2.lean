import OMAReductions.R_Erdos479_erdos_479_R1_H2_R1

-- Step Erdos479.erdos_479.R1.H2.R1.H2: hypothesis H2 of reduction Erdos479.erdos_479.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ k : ℤ, { n : ℕ | n.Prime ∧ (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] } ⊆ { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }

theorem OMA.solution : OMA.R_Erdos479_erdos_479_R1_H2_R1.H2 :=
  fun _ _ h => h.2
