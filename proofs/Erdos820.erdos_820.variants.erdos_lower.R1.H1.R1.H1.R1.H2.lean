import OMAReductions.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1
import Mathlib

-- Chebyshev's lower bound in Mathlib: theta(n) >= n log 2 - log(n+1) - 2 sqrt(n) log n.
-- The error terms are o(n) and log 2 > 1/2, so theta(n) >= n/2 for all large n.

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_erdos_lower_R1_H1_R1_H1_R1.H2 := by
  have hc : (0 : ℝ) < Real.log 2 - 1 / 2 := by
    have := Real.log_two_gt_d9; linarith
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x => x ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have h2' : (fun x : ℝ => √x * Real.log x) =o[atTop] (fun x => √x * x ^ (1 / 2 : ℝ)) :=
    (isBigO_refl (fun x : ℝ => √x) atTop).mul_isLittleO h1
  have heq : (fun x : ℝ => √x * x ^ (1 / 2 : ℝ)) =ᶠ[atTop] (fun x => x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  have h2 : (fun x : ℝ => 2 * √x * Real.log x) =o[atTop] (fun x => x) := by
    have := (h2'.trans_eventuallyEq heq).const_mul_left 2
    simpa [mul_assoc] using this
  have h3 : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x => x) := by
    have hl : (fun x : ℝ => Real.log x) =o[atTop] (fun x => x) := Real.isLittleO_log_id_atTop
    have ht : Tendsto (fun x : ℝ => x + 1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_id
    have hc1 := hl.comp_tendsto ht
    have hb : (fun x : ℝ => x + 1) =O[atTop] (fun x => x) := by
      apply IsBigO.of_bound 2
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    exact hc1.trans_isBigO hb
  have h4 := h2.add h3
  have ev := h4.def hc
  have evN := tendsto_natCast_atTop_atTop.eventually (ev.and (eventually_ge_atTop (1 : ℝ)))
  filter_upwards [evN] with n hn
  obtain ⟨hn, hn1⟩ := hn
  have hθ := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have hab := le_abs_self (2 * √(n : ℝ) * Real.log n + Real.log ((n : ℝ) + 1))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)] at hn
  linarith
