import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2

-- Step Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.R2
-- Credit: @andreafulcheri
-- H2 := ∀ a b h : ℕ, Odd (a + b) → h = (a + b) / 2 → a + b = 2 * h + 1

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2.H2 := by
  rintro a b h ⟨k, hk⟩ hh
  omega
