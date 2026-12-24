import OMAReductions.R_arxiv_2509_21253_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2509_21253_R1_H3_R1.H1 := by
  intro m w p s K hp hs upper hk gain
  have pos := hp.trans_le hs
  have hK : 0 ≤ K := by linarith
  have aux : w * p * s ≤ K^2*(s-p) := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = (w*p^2)*s := by ring
      _ ≤ (K*(s-p))*s := mul_le_mul_of_nonneg_right gain pos.le
      _ ≤ (K*(s-p))*(K*p) :=
        mul_le_mul_of_nonneg_left upper (mul_nonneg hK (sub_nonneg.mpr hs))
      _ = _ := by ring
  rw [show m^2/p - m^2/s = m^2*(s-p)/(p*s) by field_simp, ← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hp pos)).mpr
  linarith only [mul_le_mul_of_nonneg_left aux (sq_nonneg m)]
