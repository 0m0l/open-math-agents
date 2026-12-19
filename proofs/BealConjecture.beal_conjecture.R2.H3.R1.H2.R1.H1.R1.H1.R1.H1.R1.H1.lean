import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Credit: @Anthial

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro x y z _ _ _ heq hs
  by_contra hz
  nlinarith [Odd.pow_nonpos (by decide : Odd 5) (not_lt.1 hz), pow_pos hs 3, mul_nonneg hs.le (sq_nonneg (x - y))]
