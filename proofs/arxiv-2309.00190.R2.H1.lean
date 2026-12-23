import OMAReductions.R_arxiv_2309_00190_R2
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2309_00190_R2.H1 := by
  intro I s w L y e ep nn h k
  have bound :
      4*e*(∑ i ∈ s, w i * L i * |y i - 1|) ≤
      e^2*(∑ i ∈ s, w i * (L i)^2) + 4*(∑ i ∈ s, w i * (y i - 1)^2) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have a := mul_nonneg (nn i hi) (sq_nonneg (e * L i - 2*|y i-1|))
    rw [sub_sq,mul_pow,mul_pow,sq_abs] at a
    linarith only [a]
  apply le_of_mul_le_mul_left _ (show 0 < 4*e by positivity)
  linarith only [bound,mul_le_mul_of_nonneg_left h (sq_nonneg e),k]
