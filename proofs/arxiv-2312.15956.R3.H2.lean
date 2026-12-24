import OMAReductions.R_arxiv_2312_15956_R3
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2312_15956_R3.H2 := by
  intro n m P c v d t mass norm row common
  calc
    t = ∑ j, c j * t := by rw [← sum_mul,norm,one_mul]
    _ = ∑ j, c j * (2 * ∑ i, v i * P j i) := by simp only [common]
    _ = ∑ j, ∑ i, (2*v i) * (c j * P j i) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      ring
    _ = ∑ i, (2*v i) * d := by rw [sum_comm]; simp only [← mul_sum,row]
    _ = 0 := by rw [← sum_mul,← mul_sum,mass,mul_zero,zero_mul]
