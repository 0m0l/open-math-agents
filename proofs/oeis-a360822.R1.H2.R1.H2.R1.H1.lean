import OMAReductions.R_oeis_a360822_R1_H2_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a360822

theorem OMA.solution : OMA.R_oeis_a360822_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn h
  subst n
  have hc := h.2
  unfold HasSmallSquareDigitCount at hc
  exact (by decide +kernel : ¬ ((Nat.digits 10 (1000000001 ^ 2)).filter fun d => d < 8).length ≤ 2) hc
