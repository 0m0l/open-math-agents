import OMAReductions.R_oeis_a121087_R1_H2_R1
import Mathlib
open Finset Filter

theorem OMA.solution : OMA.R_oeis_a121087_R1_H2_R1.H3 := by
  intro f W K hk slope mean
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨d,hd,hmin⟩ := exists_between (show 0 < min 1 (ε/K) by positivity)
  have hd1 := (lt_min_iff.mp hmin).1
  have he : d*K < ε := (lt_div_iff₀ hk).mp (lt_min_iff.mp hmin).2
  have mid := mean 1 (by norm_num) (by norm_num)
  have lo := mid.sub (mean (1-d) (by linarith) (by linarith))
  have hi := (mean (1+d) (by linarith) (by linarith)).sub mid
  have hlo : d * (2*K-ε) < K*1^2 - K*(1-d)^2 := by
    nlinarith [mul_lt_mul_of_pos_left he hd]
  have hhi : K*(1+d)^2 - K*1^2 < d * (2*K+ε) := by
    nlinarith [mul_lt_mul_of_pos_left he hd]
  filter_upwards [eventually_gt_atTop 0, lo.eventually (lt_mem_nhds hlo),
    hi.eventually (gt_mem_nhds hhi)] with n hn ln un
  have hn' := slope n hn d hd hd1
  have l : d * (2*K-ε) < d * f n := lt_of_lt_of_le ln hn'.1
  have u : d * f n < d * (2*K+ε) := lt_of_le_of_lt hn'.2 un
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [lt_of_mul_lt_mul_left l hd.le, lt_of_mul_lt_mul_left u hd.le]
