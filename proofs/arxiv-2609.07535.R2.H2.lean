import OMAReductions.R_arxiv_2609_07535_R2
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2609_07535_R2.H2 := by
  intro M P e o x y A B hm hp ho he hx hy ha hb hj
  have le : P ≤ 1 := by linarith [sq_nonneg y]
  have small : y^2 ≤ 0.045 := by linarith
  have size : (x*y)^2 ≤ 0.045 := by
    rw [mul_pow, hx]
    exact (mul_le_of_le_one_left (sq_nonneg y) le).trans small
  have prod : x*y ≤ 0.214 := by
    by_contra! h
    linarith [sq_nonneg (x*y-0.214)]
  have he0 : 0 ≤ e := by linarith [sq_nonneg y]
  have gap : 1.49*P + 1.776*x*y + 3.30*y^2 < 2*M*e := by
    linarith [mul_le_mul_of_nonneg_right hm he0]
  by_contra hn
  have strict := mul_lt_mul_of_pos_left gap (lt_of_le_of_ne ho (Ne.symm hn))
  have mass : (e^2 + 2*e*o + o^2)*M = M := by
    rw [show e^2 + 2*e*o + o^2 = (e+o)^2 by ring, he]
    ring
  linarith only [mass, hj, strict, mul_le_mul_of_nonneg_left ha (sq_nonneg e),
    mul_le_mul_of_nonneg_left hb (sq_nonneg o)]
