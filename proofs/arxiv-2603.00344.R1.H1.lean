import OMAReductions.R_arxiv_2603_00344_R1
import Mathlib

open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2603_00344_R1.H1 := by
  rintro t R ht u hu ⟨G,h0,he,hg⟩ b hb
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  obtain ⟨m,hm⟩ := exists_nat_gt (4*u^2 / (3*u^2/2-c))
  have hm0 : 0 < (m:ℝ) := lt_trans (div_pos (by positivity) (by linarith)) hm
  let d := 2*u/m
  have hd : 0 < d := by unfold d; positivity
  have md : (m:ℝ)*d = 2*u := by unfold d; field_simp
  have hs : 2*u*d < 3*u^2/2-c := by
    unfold d
    rw [← mul_div_assoc,div_lt_iff₀ hm0]
    nlinarith [(div_lt_iff₀ (show 0 < 3*u^2/2-c by linarith)).mp hm]
  have cost (x : ℝ) (hx : 0 ≤ x) (h : x+d ≤ 2*u) :
      c ≤ x^2/2 + u^3/(x+d) := by
    have hz : 0 < x+d := by positivity
    have hv : 3*u^2/2 ≤ (x+d)^2/2 + u^3/(x+d) := by
      rw [← sub_le_iff_le_add',le_div_iff₀ hz]
      nlinarith [mul_nonneg (sq_nonneg (x+d-u)) (by positivity : 0 ≤ x+d+2*u)]
    nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  have sum (k : ℕ) (hk : k ≤ m) : ∀ᶠ n in atTop,
      R n ≤ G ((k:ℝ)*d) n + k * Real.exp (-c * t n) := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have h : (k:ℝ)*d + d ≤ 2*u := by
        rw [← md,← add_one_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd.le
      filter_upwards [ih (by omega),hg (k*d) (k*d+d) (by positivity) (by linarith),
        ht.eventually (eventually_gt_atTop 0)] with n hn hstep hpos
      have hbnd := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (cost (k*d) (by positivity) h)) hpos.le)
      push_cast
      rw [add_one_mul]
      linarith
  filter_upwards [sum m le_rfl,he (2*u) (by positivity),
    ht.eventually (eventually_gt_atTop (Real.log (1+m)/(c-b))),
    ht.eventually (eventually_gt_atTop 0)] with n hn hlast hlarge hpos
  rw [md] at hn
  have hv := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show -((2*u)^2/2) ≤ -c by nlinarith) hpos.le)
  calc
    R n ≤ (1+m) * Real.exp (-c*t n) := by linarith
    _ ≤ _ := by
      rw [← Real.exp_log (by positivity : (0:ℝ) < 1+m),← Real.exp_add,Real.exp_le_exp]
      nlinarith [(div_lt_iff₀ (sub_pos.mpr hbc)).mp hlarge]
