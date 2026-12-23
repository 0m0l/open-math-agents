import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1

/-! Restrict uniqueness of the common point to the embedded rows. -/

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro N h embed r s hrs p q hrp hsp hrq hsq
  have hne : embed r ≠ embed s := by
    cases r <;> cases s <;> simp [embed] at hrs ⊢ <;> assumption
  exact (h _ _ hne).unique ⟨hrp, hsp⟩ ⟨hrq, hsq⟩
