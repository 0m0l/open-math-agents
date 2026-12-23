import OMAReductions.R_arxiv_2603_00344_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1_H4_R1.H2 := by
  intro u ε C hu he hc
  let T (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
  let a := u^2/2
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < 2 by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2*C/ε^2)),
    ht.eventually (eventually_ge_atTop (a*(a+ε)/ε))] with n ht hc' ha'
  let t := T n
  have h : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hcub : t^3 = 2 * (n:ℝ) := by
    unfold t T
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  have h' : a*(a+ε) ≤ ε*t^2 := by
    have := (div_le_iff₀ he).mp ha'
    change a*(a+ε) ≤ t*ε at this
    nlinarith [mul_le_mul_of_nonneg_right (show t ≤ t^2 by nlinarith [show 1 ≤ t from ht]) he.le]
  let L := 1 - u^2 / (2*t^2)
  have heq : L = 1 - a/t^2 := by unfold L a; ring
  have hl : Real.exp (-((a+ε)/t^2)) ≤ L := by
    rw [Real.exp_neg,heq]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have hsub : 0 ≤ 1 - a/t^2 := sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hsub)
    field_simp
    nlinarith
  refine ⟨h,(Real.exp_pos _).trans_le hl,?_,?_⟩
  · have c := (div_le_iff₀ (by positivity)).mp hc'
    change 2*C ≤ t*ε^2 at c
    change C*t ≤ Real.exp (ε*t)
    apply le_trans _ (Real.quadratic_le_exp_of_nonneg (by positivity))
    nlinarith [mul_le_mul_of_nonneg_right c h.le]
  · change Real.exp (-(a+ε)*t) ≤ L^(2*n)
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le hl _)
    rw [← Real.exp_nat_mul]
    push_cast
    rw [← hcub]
    apply le_of_eq
    congr 1
    field_simp
