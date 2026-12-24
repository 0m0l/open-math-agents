import OMAReductions.R_Erdos7_erdos_7_R2_H1_R1
import Mathlib

/-!
Step H1 of reduction Erdos7.erdos_7.R2.H1.R1: the witness `M = 3`, `p = 5`, `q = 7`, `h1 = h2 = 0`.
-/

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R2_H1_R1.H1 :=
  ⟨3, 5, 7, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, by norm_num, by norm_num, by decide, by decide⟩
