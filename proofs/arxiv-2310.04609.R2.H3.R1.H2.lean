import OMAReductions.R_arxiv_2310_04609_R2_H3_R1
import Mathlib
open Finset Real

theorem OMA.solution : OMA.R_arxiv_2310_04609_R2_H3_R1.H2 := by
  intro X inst P w p g pos wp stat hold hp
  let f := fun i => √(p i / w i)
  let v := fun i => √(g i)
  let B := fun i j => w i * P i j * (f i - v j) ^ 2
  have n (i j) : 0 ≤ w i * P i j := mul_nonneg (wp i).le (pos i j)
  have h (i j) : (√(p i * P i j) - √(w i * P i j * g j)) ^ 2 = B i j := by
    have e : p i * P i j = w i * P i j * (p i / w i) := by
      have := wp i
      field_simp
    rw [e,Real.sqrt_mul (n i j),Real.sqrt_mul (n i j),← mul_sub,mul_pow,sq_sqrt (n i j)]
  rw [Fintype.sum_prod_type]
  dsimp only
  simp_rw [h]
  rw [sum_comm, sum_comm (f := B), mul_sum]
  apply sum_le_sum
  intro i _
  have aux (j) : 0 ≤ B j i := mul_nonneg (n j i) (sq_nonneg _)
  have diag := single_le_sum (f := fun j => B j i) (fun j _ => aux j) (mem_univ i)
  have hmain (j) : w j * P j i * (f j - f i)^2 ≤
      2 * B j i + (w j * P j i) * (2 * (f i - v i)^2) := by
    have z : (f j-f i)^2 ≤ 2*(f j-v i)^2+2*(f i-v i)^2 := by
      nlinarith [sq_nonneg (f j+f i-2*v i)]
    unfold B
    linarith only [mul_le_mul_of_nonneg_left z (n j i)]
  apply (sum_le_sum (s := univ) (fun j _ => hmain j)).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul,stat]
  have hdi : w i * (2 * (f i - v i)^2) ≤ 4 * B i i := by
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hold i) (wp i).le) (sq_nonneg (f i-v i))]
  linarith
