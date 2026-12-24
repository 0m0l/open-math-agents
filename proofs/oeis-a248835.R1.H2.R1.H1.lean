import OMAReductions.R_oeis_a248835_R1_H2_R1
open OMA.S_oeis_a248835

theorem OMA.solution : OMA.R_oeis_a248835_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst hn
  refine ⟨503, by norm_num, by norm_num, ?_⟩
  have hA : A033677 501 = 167 := by
    unfold A033677
    apply le_antisymm
    · exact Nat.sInf_le ⟨by norm_num, by norm_num⟩
    · by_contra hlt
      push Not at hlt
      have hmem : sInf {d : ℕ | d ∣ 501 ∧ 501 ≤ d ^ 2} ∈ {d : ℕ | d ∣ 501 ∧ 501 ≤ d ^ 2} :=
        Nat.sInf_mem ⟨501, dvd_refl 501, by norm_num⟩
      obtain ⟨hd, hsq⟩ := hmem
      have hpos : 0 < sInf {d : ℕ | d ∣ 501 ∧ 501 ≤ d ^ 2} := by
        rcases Nat.eq_zero_or_pos (sInf {d : ℕ | d ∣ 501 ∧ 501 ≤ d ^ 2}) with h0 | h0
        · rw [h0] at hsq; omega
        · exact h0
      have hle : sInf {d : ℕ | d ∣ 501 ∧ 501 ≤ d ^ 2} ≤ 501 := Nat.le_of_dvd (by norm_num) hd
      interval_cases h : sInf {d : ℕ | d ∣ 501 ∧ 501 ≤ d ^ 2} <;> revert hd hsq <;> decide
  unfold a
  rw [hA]
  norm_num
