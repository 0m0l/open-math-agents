import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2_H2

open Polynomial Asymptotics Filter Set

/-- A polynomial in log x is eventually at most c x^η. -/
theorem poly_log_bound (Q : Polynomial ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, ∀ x : ℝ, a ≤ x → |Q.eval (Real.log x)| ≤ c * x ^ η := by
  have h1 : (fun y : ℝ => Q.eval y) =O[atTop] (fun y : ℝ => (X ^ Q.natDegree : ℝ[X]).eval y) :=
    isBigO_atTop_of_degree_le Q (X ^ Q.natDegree) (by
      rw [degree_X_pow]
      exact degree_le_natDegree)
  have h2 : (fun x : ℝ => Q.eval (Real.log x)) =O[atTop]
      (fun x : ℝ => Real.log x ^ Q.natDegree) := by
    have := h1.comp_tendsto Real.tendsto_log_atTop
    simpa [Function.comp_def, eval_X_pow] using this
  have h3 : (fun x : ℝ => Real.log x ^ Q.natDegree) =O[atTop] (fun x : ℝ => x ^ η) := by
    have := (isLittleO_log_rpow_rpow_atTop (Q.natDegree : ℝ) hη).isBigO
    simpa [Real.rpow_natCast] using this
  obtain ⟨c, hc, hw⟩ := (h2.trans h3).exists_pos
  obtain ⟨a, ha⟩ := eventually_atTop.mp (hw.bound.and (eventually_ge_atTop (0 : ℝ)))
  refine ⟨c, hc, a, fun x hx => ?_⟩
  obtain ⟨hb, hx0⟩ := ha x hx
  have hn : ‖x ^ η‖ = x ^ η := Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)
  rw [hn, Real.norm_eq_abs] at hb
  exact hb

theorem main_term_deriv (P : Polynomial ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y * P.eval (Real.log y))
      (P.eval (Real.log x) + P.derivative.eval (Real.log x)) x := by
  have hl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hp : HasDerivAt (fun y : ℝ => P.eval (Real.log y))
      (P.derivative.eval (Real.log x) * x⁻¹) x :=
    (P.hasDerivAt (Real.log x)).comp x hl
  have hm := (hasDerivAt_id' x).mul hp
  have e : 1 * P.eval (Real.log x) + x * (P.derivative.eval (Real.log x) * x⁻¹)
      = P.eval (Real.log x) + P.derivative.eval (Real.log x) := by
    rw [mul_comm (P.derivative.eval (Real.log x)) x⁻¹, ← mul_assoc, mul_inv_cancel₀ hx.ne',
      one_mul, one_mul]
  rw [e] at hm
  exact hm

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2_H2

open OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2_H2 Set in
theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R2.H2 := by
  intro P η hη
  obtain ⟨c₁, hc₁, a₁, hb₁⟩ := poly_log_bound P hη
  obtain ⟨c₂, hc₂, a₂, hb₂⟩ := poly_log_bound P.derivative hη
  refine ⟨(c₁ + c₂) * (2 : ℝ) ^ η, by positivity, max (max a₁ a₂) 2, le_max_right _ _, ?_⟩
  intro T hT H hH hHT
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT
  have ha₁ : a₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have ha₂ : a₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT0 : 0 < T := by linarith
  have hTη : 0 ≤ T ^ η := Real.rpow_nonneg hT0.le _
  have hd : ∀ x ∈ Icc T (T + H), HasDerivWithinAt (fun y : ℝ => y * P.eval (Real.log y))
      (P.eval (Real.log x) + P.derivative.eval (Real.log x)) (Icc T (T + H)) x := by
    intro x hx
    exact (main_term_deriv P (by linarith [hx.1])).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico T (T + H),
      ‖P.eval (Real.log x) + P.derivative.eval (Real.log x)‖ ≤ (c₁ + c₂) * (2 : ℝ) ^ η * T ^ η := by
    intro x hx
    have hxT : T ≤ x := hx.1
    have hx0 : 0 ≤ x := by linarith
    have hx2 : x ≤ 2 * T := by linarith [hx.2]
    have e1 := hb₁ x (by linarith)
    have e2 := hb₂ x (by linarith)
    have hxη : x ^ η ≤ (2 * T) ^ η := Real.rpow_le_rpow hx0 hx2 hη.le
    have h2T : (2 * T) ^ η = (2 : ℝ) ^ η * T ^ η := Real.mul_rpow (by norm_num) hT0.le
    rw [h2T] at hxη
    rw [Real.norm_eq_abs]
    have htri := abs_add_le (P.eval (Real.log x)) (P.derivative.eval (Real.log x))
    have hm1 : c₁ * x ^ η ≤ c₁ * ((2 : ℝ) ^ η * T ^ η) := mul_le_mul_of_nonneg_left hxη hc₁.le
    have hm2 : c₂ * x ^ η ≤ c₂ * ((2 : ℝ) ^ η * T ^ η) := mul_le_mul_of_nonneg_left hxη hc₂.le
    nlinarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hd hbound (T + H)
    ⟨by linarith, le_refl _⟩
  rw [Real.norm_eq_abs] at hmvt
  have : (c₁ + c₂) * (2 : ℝ) ^ η * T ^ η * (T + H - T) = (c₁ + c₂) * (2 : ℝ) ^ η * H * T ^ η := by
    ring
  rw [this] at hmvt
  exact hmvt
