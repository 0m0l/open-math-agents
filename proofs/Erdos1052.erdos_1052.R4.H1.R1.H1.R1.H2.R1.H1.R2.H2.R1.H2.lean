import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-! A divisibility antichain contains at most one element for each coefficient in `b * q ^ e`. -/

-- Credit: @longvvy
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q K S hS hanti
  choose! b hb hrep using hS
  rw [← Finset.card_range (K + 1)]
  refine Finset.card_le_card_of_injOn b (fun d hd => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hb d hd))) ?_
  intro x hx y hy hxy
  obtain ⟨i, hi⟩ := hrep x hx
  obtain ⟨j, hj⟩ := hrep y hy
  by_contra hne
  rcases le_total i j with hij | hji
  · apply hanti hx hy hne
    rw [hi, hj, hxy]
    exact mul_dvd_mul_left _ (pow_dvd_pow _ hij)
  · apply hanti hy hx (Ne.symm hne)
    rw [hi, hj, hxy]
    exact mul_dvd_mul_left _ (pow_dvd_pow _ hji)
