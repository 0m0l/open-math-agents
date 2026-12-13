import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1.H1 := by
  intro ⟨hlo, hhi⟩ xs ys _ ⟨hfa, hfold, hlen⟩ hpw n hlt hweird hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    by_cases hcut : y.1 < 1525
    · exact hlo xs (y :: ys) (Or.inr (by simpa using hcut)) ⟨hfa, hfold, hlen⟩ hpw hlt hweird hprim
    · exact hhi xs (y :: ys) (Or.inl rfl)
        ⟨hfa, ⟨Nat.le_of_not_gt hcut, hfold.2⟩, hlen⟩ hpw hlt hweird hprim
