import OMAStatements.S_arxiv_2110_07148
import Mathlib

open Complex Real Metric

lemma OMA.P2110.zero_int (b : ℂ) (hb : 1 < ‖b‖) : (∮ z in C(0, 1), (z - b)⁻¹) = 0 := by
  apply circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one Set.countable_empty
  · refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro z hz h
    rw [sub_eq_zero] at h
    subst h
    simp at hz
    linarith
  · intro z hz
    refine DifferentiableAt.inv (by fun_prop) ?_
    intro h
    rw [sub_eq_zero] at h
    subst h
    simp at hz
    linarith

lemma OMA.P2110.ci (c d : ℂ) (hd : ‖d‖ ≠ 1) :
    CircleIntegrable (fun z : ℂ => c * (z - d)⁻¹) 0 1 := by
  apply ContinuousOn.circleIntegrable zero_le_one
  refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ (by fun_prop) ?_)
  intro z hz h
  rw [sub_eq_zero] at h
  subst h
  simp at hz
  exact hd hz

lemma OMA.P2110.inner (q : ℝ) (hq : 1 < q) (w : ℂ) (hw : ‖w‖ = 1) :
    (∮ z₁ in C(0, 1),
      (q : ℂ) * (z₁ - w) ^ 2 / ((z₁ - (q : ℂ)⁻¹ * w) * (z₁ - (q : ℂ) * w)) / z₁) =
      2 * π * I * (2 * q / (q + 1)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : q + 1 ≠ 0)
  have h1q : (1 : ℂ) + q ≠ 0 := by rw [add_comm]; exact hq1
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have hna : ‖(q : ℂ)⁻¹ * w‖ < 1 := by
    rw [norm_mul, hw, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [mul_one]; exact inv_lt_one_of_one_lt₀ hq
  have hnb : 1 < ‖(q : ℂ) * w‖ := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    simpa using hq
  have hcongr : Set.EqOn
      (fun z₁ : ℂ => (q : ℂ) * (z₁ - w) ^ 2 / ((z₁ - (q : ℂ)⁻¹ * w) * (z₁ - (q : ℂ) * w)) / z₁)
      (fun z₁ : ℂ => (q : ℂ) * (z₁ - 0)⁻¹ + ((q : ℂ) * (1 - q) / (1 + q)) * (z₁ - (q : ℂ)⁻¹ * w)⁻¹ +
        ((q : ℂ) * (q - 1) / (q + 1)) * (z₁ - (q : ℂ) * w)⁻¹) (sphere (0 : ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz1
    have hza : z - (q : ℂ)⁻¹ * w ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hz1; linarith
    have hzb : z - (q : ℂ) * w ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hz1; linarith
    have hza' : (q : ℂ) * z - w ≠ 0 := by
      intro h; apply hza; field_simp; linear_combination h
    simp only [sub_zero]
    field_simp
    ring
  rw [circleIntegral.integral_congr zero_le_one hcongr]
  have i1 := OMA.P2110.ci (q : ℂ) 0 (by simp)
  have i2 := OMA.P2110.ci ((q : ℂ) * (1 - q) / (1 + q)) ((q : ℂ)⁻¹ * w) (by linarith)
  have i3 := OMA.P2110.ci ((q : ℂ) * (q - 1) / (q + 1)) ((q : ℂ) * w) (by linarith)
  have i12 : CircleIntegrable (fun z : ℂ => (q : ℂ) * (z - 0)⁻¹ +
      ((q : ℂ) * (1 - q) / (1 + q)) * (z - (q : ℂ)⁻¹ * w)⁻¹) 0 1 := i1.add i2
  rw [circleIntegral.integral_add i12 i3, circleIntegral.integral_add i1 i2]
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1),
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hna),
    OMA.P2110.zero_int _ hnb]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07148.main := by
  intro q hq
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : q + 1 ≠ 0)
  have hcongr : Set.EqOn
      (fun z₂ : ℂ => (∮ z₁ in C(0, 1),
          (q : ℂ) * (z₁ - z₂) ^ 2 / ((z₁ - (q : ℂ)⁻¹ * z₂) * (z₁ - (q : ℂ) * z₂)) / z₁) / z₂)
      (fun z₂ : ℂ => (2 * π * I * (2 * q / (q + 1))) * (z₂ - 0)⁻¹) (sphere (0 : ℂ) 1) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    simp only [sub_zero]
    rw [OMA.P2110.inner q hq z hz1, div_eq_mul_inv]
  rw [circleIntegral.integral_congr zero_le_one hcongr, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
