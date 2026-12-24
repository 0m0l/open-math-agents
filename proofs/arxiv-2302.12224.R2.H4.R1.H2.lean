import OMAReductions.R_arxiv_2302_12224_R2_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H4_R1.H2 := by
  intro C α h
  have hs := (Real.summable_one_div_nat_add_rpow 1 (α-1)).mpr (by linarith)
  refine (hs.mul_left C).congr fun n => ?_
  have hn : 0 < (n:ℝ) + 1 := by positivity
  rw [abs_of_pos hn,Real.rpow_sub hn,Real.rpow_one,div_div_eq_mul_div]
  ring
