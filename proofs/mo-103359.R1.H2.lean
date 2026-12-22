import OMAReductions.R_mo_103359_R1

-- Credit: @deepqntm

open Filter
open scoped Topology

/-- Bound the error of normalizing a difference by the logarithm of the lower endpoint. -/
private theorem normalization_error {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) :
    let d := (p - q) / Real.log q
    0 ≤ d - (p / Real.log p - q / Real.log q) ∧
      d - (p / Real.log p - q / Real.log q) ≤ d * ((Real.log p)⁻¹ + d / q) := by
  intro d
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp0 : 0 < p := hq0.trans_le hqp
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hlogp : 0 < Real.log p := Real.log_pos (hq.trans_le hqp)
  have hlogs : Real.log q ≤ Real.log p := Real.log_le_log hq0 hqp
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hqp) hlogq.le
  have hlog_diff : Real.log p - Real.log q ≤ (p - q) / q := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    rw [Real.log_div hp0.ne' hq0.ne'] at h
    rwa [sub_div, div_self hq0.ne']
  have error_eq : d - (p / Real.log p - q / Real.log q) =
      (p / Real.log p) * ((Real.log p - Real.log q) / Real.log q) := by
    dsimp [d]
    field_simp
    ring
  constructor
  · rw [error_eq]
    exact mul_nonneg (div_nonneg hp0.le hlogp.le)
      (div_nonneg (sub_nonneg.mpr hlogs) hlogq.le)
  · calc
      d - (p / Real.log p - q / Real.log q) =
          (p / Real.log p) * ((Real.log p - Real.log q) / Real.log q) := error_eq
      _ ≤ (p / Real.log p) * (((p - q) / q) / Real.log q) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_diff hlogq.le)
          (div_nonneg hp0.le hlogp.le)
      _ = d * ((Real.log p)⁻¹ + ((p - q) / Real.log p) / q) := by
        dsimp [d]
        field_simp
        ring
      _ ≤ d * ((Real.log p)⁻¹ + d / q) := by
        apply mul_le_mul_of_nonneg_left _ hd
        gcongr
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hqp) hlogq hlogs

theorem OMA.solution : OMA.R_mo_103359_R1.H2 := by
  intro p q α hq hp horder hgap
  let d : ℕ → ℝ := fun i => (p i - q i) / Real.log (q i)
  let r : ℕ → ℝ := fun i => p i / Real.log (p i) - q i / Real.log (q i)
  have hgap' : Tendsto d atTop (𝓝 α) := hgap
  have hq_inv : Tendsto (fun i => (q i)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hq
  have hlogp_inv : Tendsto (fun i => (Real.log (p i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hp)
  have hd_div : Tendsto (fun i => d i / q i) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hgap'.mul hq_inv
  have hupper : Tendsto (fun i => d i * ((Real.log (p i))⁻¹ + d i / q i)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using hgap'.mul (hlogp_inv.add hd_div)
  have herr : Tendsto (fun i => d i - r i) atTop (𝓝 0) :=
    squeeze_zero (fun i => (normalization_error (horder i).1 (horder i).2).1)
      (fun i => (normalization_error (horder i).1 (horder i).2).2) hupper
  simpa only [r, sub_zero, sub_sub_cancel] using hgap'.sub herr
