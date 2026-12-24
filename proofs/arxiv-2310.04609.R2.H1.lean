import OMAReductions.R_arxiv_2310_04609_R2
import Mathlib

open Finset Real

private theorem point (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y = 0 → x = 0) :
    (√x - √y) ^ 2 ≤ x * log (x / y) - x + y := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]
    simp [sq_sqrt hy]
  have k := hy.lt_of_ne (fun he => h.ne (hs he.symm).symm)
  have a := sqrt_pos.2 h
  have b := sqrt_pos.2 k
  have m := log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne',log_sqrt hy,log_sqrt hx] at m
  have z := mul_le_mul_of_nonneg_left m hx
  have e : x * (√y / √x) = √x * √y := by
    field_simp
    nlinarith [congrArg (fun r : ℝ => r * √y) (sq_sqrt hx)]
  rw [mul_sub x _ 1, e] at z
  rw [Real.log_div h.ne' k.ne']
  nlinarith [sq_sqrt hx, sq_sqrt hy]

theorem OMA.solution : OMA.R_arxiv_2310_04609_R2.H1 := by
  intro X inst p q hp hq hs np nq
  constructor
  · let f := fun i => |√(p i) - √(q i)|
    let g := fun i => √(p i) + √(q i)
    have h (i) : |p i - q i| = f i * g i := by
      unfold f g
      have m := congrArg abs (show (√(p i) - √(q i)) * (√(p i) + √(q i)) = p i - q i by
        nlinarith [sq_sqrt (hp i),sq_sqrt (hq i)])
      rw [abs_mul,abs_of_nonneg (show 0 ≤ √(p i) + √(q i) by positivity)] at m
      exact m.symm
    have hg : ∑ i, g i ^ 2 ≤ 4 := by
      calc
        _ ≤ ∑ i, (2 * p i + 2 * q i) := by
          apply sum_le_sum
          intro i _
          unfold g
          nlinarith [sq_sqrt (hp i),sq_sqrt (hq i),sq_nonneg (√(p i)-√(q i))]
        _ = 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum,np,nq]; norm_num
    simp_rw [h]
    apply (sum_mul_sq_le_sq_mul_sq univ f g).trans
    rw [mul_comm]
    unfold f
    simp_rw [sq_abs]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  · have H := sum_le_sum (s := univ) (fun i _ => point (p i) (q i) (hp i) (hq i) (hs i))
    rwa [sum_add_distrib,sum_sub_distrib,np,nq,sub_add_cancel] at H
