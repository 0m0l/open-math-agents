import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1.H2 := by
  intro C D hC hD
  refine ⟨Real.exp 2, C ^ (-(1 / D)), 1 / D, by positivity, by positivity, by positivity, ?_⟩
  intro x y hx hy hyx hbound
  have hxpos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hxy_ge : 1 ≤ x / y := (one_le_div hy).mpr hyx
  have hlogxy_nonneg : 0 ≤ Real.log (x / y) := Real.log_nonneg hxy_ge
  have h2log_pos : 0 < 2 + Real.log (x / y) := by linarith
  have hlog_bound : Real.log (x ^ 2 * Real.exp (-C * (2 + Real.log (x / y)) ^ D)) ≤ Real.log y :=
    Real.log_le_log (by positivity) hbound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp] at hlog_bound
  have hlog_div : Real.log (x / y) = Real.log x - Real.log y := Real.log_div hxpos.ne' hy.ne'
  have hstep1 : Real.log x ≤ C * (2 + Real.log (x / y)) ^ D := by
    push_cast at hlog_bound
    linarith
  have hstep2 : Real.log x / C ≤ (2 + Real.log (x / y)) ^ D := (div_le_iff₀ hC).mpr (by linarith)
  have hstep3 : (Real.log x / C) ^ (1 / D) ≤ ((2 + Real.log (x / y)) ^ D) ^ (1 / D) :=
    Real.rpow_le_rpow (by positivity) hstep2 (by positivity)
  rw [← Real.rpow_mul h2log_pos.le, mul_one_div_cancel hD.ne', Real.rpow_one] at hstep3
  have hrpow_div : (Real.log x / C) ^ (1 / D) = C ^ (-(1 / D)) * (Real.log x) ^ (1 / D) := by
    rw [div_eq_mul_inv, Real.mul_rpow hlogx_pos.le (by positivity),
      Real.inv_rpow hC.le, ← Real.rpow_neg hC.le, mul_comm]
  rw [hrpow_div] at hstep3
  have hexp_le : Real.exp (-(Real.log (x / y))) ≤
      Real.exp (2 - C ^ (-(1 / D)) * (Real.log x) ^ (1 / D)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hxy_inv : Real.exp (-(Real.log (x / y))) = y / x := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [hxy_inv, sub_eq_add_neg, Real.exp_add] at hexp_le
  have hmul := (div_le_iff₀ hxpos).mp hexp_le
  calc y ≤ Real.exp 2 * Real.exp (-(C ^ (-(1 / D)) * Real.log x ^ (1 / D))) * x := hmul
    _ = Real.exp 2 * x * Real.exp (-(C ^ (-(1 / D))) * Real.log x ^ (1 / D)) := by
        rw [neg_mul]; ring
