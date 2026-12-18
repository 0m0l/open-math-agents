import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2
import Mathlib

/-! If `h3 = (1 - s1) h1 + s1 h2` and `t h3 = s1 h2`, then
`(1 - t) h3 = h3 - s1 h2 = (1 - s1) h1`. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 s1 t e1 e2
  linarith
