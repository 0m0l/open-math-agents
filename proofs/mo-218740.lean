import OMAStatements.S_mo_218740
import Mathlib
open MeasureTheory Set
 theorem OMA.solution : type_of% @OMA.S_mo_218740.main := by
  intro p q hp hq
  let g : ℝ → ℝ := fun x => (1-x^p)^q⁻¹
  have cg : Continuous g := (Real.continuous_rpow_const (inv_pos.mpr hq).le).comp (continuous_const.sub (Real.continuous_rpow_const hp.le))
  have hn (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 0 ≤ 1-x^p := by
    have := Real.rpow_le_rpow hx.1.le hx.2 hp.le
    simpa using (sub_nonneg.mpr this)
  have he : {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ^ p + z.2 ^ q < 1} = regionBetween (fun _ => 0) g (Ioc 0 1) := by
    ext ⟨x,y⟩
    change (0<x ∧ 0<y ∧ x^p+y^q<1) ↔ (x ∈ Ioc 0 1 ∧ 0<y ∧ y<g x)
    constructor
    · rintro ⟨hx,hy,h⟩
      have hxp : x^p < 1 := by linarith [Real.rpow_pos_of_pos hy q]
      have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨hx, ((Real.rpow_lt_one_iff_of_pos hx).mp hxp).resolve_left (by simp [hp.not_gt]) |>.1.le⟩
      refine ⟨hx',hy,(Real.rpow_lt_rpow_iff hy.le (Real.rpow_nonneg (hn x hx') _) hq).mp ?_⟩
      rw [Real.rpow_inv_rpow (hn x hx') hq.ne']; linarith
    · rintro ⟨hx,hy,hy'⟩
      have h := Real.rpow_lt_rpow hy.le hy' hq
      change y^q < ((1-x^p)^q⁻¹)^q at h
      rw [Real.rpow_inv_rpow (hn x hx) hq.ne'] at h
      exact ⟨hx.1,hy,by linarith⟩
  rw [he]
  change ((volume.prod volume) _).toReal = _
  rw [volume_regionBetween_eq_integral (by simp) (cg.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc (fun x hx => Real.rpow_nonneg (hn x hx) _)]
  simp only [Pi.sub_apply, sub_zero]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc (fun x hx => Real.rpow_nonneg (hn x hx) _))]
  let f := (Iic (1:ℝ)).indicator g
  have H := integral_comp_rpow_Ioi_of_pos (g := f) (inv_pos.mpr hp)
  have restr (v : ℝ → ℝ) : (∫ x in Ioi (0:ℝ), (Iic 1).indicator v x) = ∫ x in Ioc 0 1, v x := by
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm]; rfl
  rw [show (∫ x in Ioi (0:ℝ), f x) = _ from restr g] at H
  rw [← H, intervalIntegral.integral_of_le (by norm_num), ← inv_mul_eq_div, ← integral_const_mul]
  let b : ℝ → ℝ := fun x => p⁻¹ * (x ^ (p⁻¹-1) * (1-x)^q⁻¹)
  change _ = ∫ x in Ioc 0 1, b x
  rw [← restr b]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := hx
  have iff1 : x^p⁻¹ ≤ 1 ↔ x ≤ 1 := by simpa using Real.rpow_le_rpow_iff hx0.le (by norm_num : (0:ℝ) ≤ 1) (inv_pos.mpr hp)
  change (p⁻¹ * x^(p⁻¹-1)) * (Iic 1).indicator g (x^p⁻¹) = (Iic 1).indicator b x
  by_cases h : x ≤ 1
  · simp [Set.indicator, iff1, h, g, b, Real.rpow_inv_rpow hx0.le hp.ne', mul_assoc]
  · simp [Set.indicator, iff1, h]
