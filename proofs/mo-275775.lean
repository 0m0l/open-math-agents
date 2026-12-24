import OMAStatements.S_mo_275775
import Mathlib
open Real Filter OMA.S_mo_275775

lemma aux (n : ℝ) (hn : 5 ≤ n) : 4 * cos (π/n)^2 < 4^(1 - 6/((n-1)*n)) := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have l2 := log_two_lt_d9
  have l1 := log_two_gt_d9
  have hx : π/n*n = π := by field_simp
  have h0 : 0 < π/n := by positivity
  have cb := cos_bound (x := π/n) (by rw [abs_of_pos h0]; nlinarith)
  rw [abs_of_pos h0, abs_le] at cb
  generalize π/n = x at *
  have h1 : x ≤ 0.62832 := by nlinarith
  have c0 : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c1 := cos_le_one x
  have e : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have q := le_log_one_add_of_nonneg (x := 1/cos x - 1) (by rw [sub_nonneg, le_div_iff₀ c0]; linarith)
  rw [lt_rpow_iff_log_lt (by positivity) (by norm_num), log_mul (by norm_num) (by positivity), log_pow, e]
  have k : 6/((n-1)*n)*log 2 < 2 * (1/cos x - 1) / (1/cos x - 1 + 2) := by
    generalize cos x = c at *
    have : 2 * (1/c - 1) / (1/c - 1 + 2) = 2*(1-c)/(1+c) := by
      rw [div_eq_div_iff]
      · field_simp; ring
      · have := one_div_pos.2 c0; linarith
      · linarith
    rw [this, div_mul_eq_mul_div, div_lt_div_iff₀ (by nlinarith) (by linarith)]
    have h2 : x^2 ≤ 0.4 := by nlinarith
    have a1 : (x^2/2 - x^4*(5/96)) * ((n-1)*n) ≤ (1-c) * ((n-1)*n) := by
      apply mul_le_mul_of_nonneg_right <;> nlinarith
    have a2 : (x^2/2 - x^4*(5/96)) * ((n-1)*n) = (1/2 - x^2*(5/96))*(π*(π-x)) := by
      rw [← hx]; ring
    have a3 : 2.0794415424 * (2 - x^2/2 + x^4*(5/96)) < (1/2 - x^2*(5/96))*(3.1415*(3.1415-x)) := by
      nlinarith [pow_pos h0 2, pow_pos h0 3]
    have a4 : (1/2 - x^2*(5/96))*(3.1415*(3.1415-x)) ≤ (1/2 - x^2*(5/96))*(π*(π-x)) := by
      apply mul_le_mul_of_nonneg_left <;> nlinarith
    nlinarith
  simp only [add_sub_cancel, one_div, log_inv] at q k
  push_cast
  linarith

lemma aux2 : Tendsto (fun m : ℕ ↦ (m:ℝ)*(m+1)*(power m - berahaNext m)) atTop (nhds (4*(π^2 - 6*log 4))) := by
  have t : Tendsto (fun m : ℕ ↦ (m:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have a := (hasStrictDerivAt_const_rpow (a := 4) (by simp) 1).hasDerivAt.hasFDerivAt.lim (-6) (c := fun m : ℕ ↦ (m:ℝ)*(m+1)) (l := atTop) (by
    simp only [norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ t))
  have b := (hasDerivAt_sin 0).hasFDerivAt.lim π (c := fun m : ℕ ↦ (m+1:ℝ)) (l := atTop) (by
    simp only [norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp t)
  have d : Tendsto (fun m : ℕ ↦ sin (π/((m:ℝ)+1))) atTop (nhds (sin 0)) := (continuous_sin.tendsto 0).comp (t.const_div_atTop π)
  have := a.add ((b.mul (b.sub d)).const_mul 4)
  convert this using 2 with m
  · simp [power, berahaNext, charge, cos_sq', div_eq_mul_inv, mul_comm π]
    ring_nf
  · simp
    ring

theorem OMA.solution : type_of% @OMA.S_mo_275775.main := by
  refine ⟨fun m h ↦ ?_, aux2⟩
  match m, h with
  | 2, _ => norm_num [berahaNext, power, charge]
  | 3, _ => norm_num [berahaNext, power, charge, div_pow, ← sqrt_eq_rpow]
  | m+4, _ =>
    have : berahaNext (m+4) < power (m+4) := by
      have := aux (m+5) (by linarith [m.cast_nonneg (α := ℝ)])
      simp only [berahaNext, power, charge]
      push_cast
      convert this using 4 <;> ring
    grind
