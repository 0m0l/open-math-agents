import OMAStatements.S_arxiv_2506_09840
import Mathlib

open scoped InnerProductSpace
open OMA.S_arxiv_2506_09840

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_09840.main := by
  intro n e he θ hθ0 hθπ r hr
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  ext x
  simp only [Set.mem_setOf_eq]
  set s := Real.sin θ with hsdef
  set c := Real.cos θ with hcdef
  set t := ⟪e, x⟫_ℝ with htdef
  have hCS : t ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm e x
    rw [he, one_mul] at h1
    have h2 : |t| ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  have hnorm : ‖x - (r * c) • e‖ ^ 2 = ‖x‖ ^ 2 - 2 * r * c * t + r ^ 2 * c ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs,
      real_inner_comm]
    rw [mul_one, sq_abs]
    ring
  have hgauge : dualGauge e θ x =
      (Real.sqrt (‖x‖ ^ 2 + (c / s) ^ 2 * t ^ 2) - (c / s) * t) / s := rfl
  rw [hgauge]
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    have hsq : Real.sqrt (‖x‖ ^ 2 + (c / s) ^ 2 * t ^ 2) = r * s + (c / s) * t := by
      rw [div_eq_iff hs.ne'] at h
      linarith
    have hpos : 0 ≤ ‖x‖ ^ 2 + (c / s) ^ 2 * t ^ 2 := by positivity
    have h2 := Real.sq_sqrt hpos
    rw [hsq] at h2
    have hexp : (r * s + (c / s) * t) ^ 2 = r ^ 2 * s ^ 2 + 2 * r * c * t + (c / s) ^ 2 * t ^ 2 := by
      field_simp
      ring
    have hN : ‖x‖ ^ 2 = r ^ 2 * s ^ 2 + 2 * r * c * t := by
      linarith [h2, hexp]
    have : ‖x - (r * c) • e‖ ^ 2 = r ^ 2 := by
      rw [hnorm, hN]
      nlinarith [hcs]
    exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 this
  · rintro ⟨ht, h⟩
    refine ⟨ht, ?_⟩
    have h2 : ‖x - (r * c) • e‖ ^ 2 = r ^ 2 := by rw [h]
    rw [hnorm] at h2
    have hN : ‖x‖ ^ 2 = r ^ 2 * s ^ 2 + 2 * r * c * t := by nlinarith [hcs]
    have hsq2 : (t - r * c) ^ 2 ≤ r ^ 2 := by nlinarith [hCS, hN, hcs]
    have hlow : r * c - r ≤ t := by
      have := (abs_le_of_sq_le_sq' hsq2 hr.le).1
      linarith
    have hnn : 0 ≤ r * s ^ 2 + c * t := by
      rcases le_or_gt 0 c with hc | hc
      · nlinarith [mul_le_mul_of_nonneg_left hlow hc]
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos hc.le ht]
    have hnn' : 0 ≤ r * s + (c / s) * t := by
      have : r * s + (c / s) * t = (r * s ^ 2 + c * t) / s := by
        field_simp
      rw [this]
      positivity
    have hsq : ‖x‖ ^ 2 + (c / s) ^ 2 * t ^ 2 = (r * s + (c / s) * t) ^ 2 := by
      rw [hN]
      field_simp
      ring
    rw [hsq, Real.sqrt_sq hnn']
    field_simp
    ring
