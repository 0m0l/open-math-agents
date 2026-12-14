import OMAStatements.S_arxiv_2609_21794
import Mathlib

open OMA.S_arxiv_2609_21794


theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794.main := by
  intro f t hf hconc ht0 ht1 hf0 hf1
  have ht0' : t ≠ 0 := ht0.ne'
  have h1t : 0 < 1 - t := by linarith
  have h1t' : 1 - t ≠ 0 := h1t.ne'
  have hint : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b => hf.intervalIntegrable a b
  have h1 : ∀ x ∈ Set.Icc (0:ℝ) t, f t / t * x ≤ f x := by
    intro x hx
    have hxt : x / t ≤ 1 := (div_le_one ht0).mpr hx.2
    have := hconc.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht0.le, ht1.le⟩) (show (0:ℝ) ≤ 1 - x/t by linarith)
      (div_nonneg hx.1 ht0.le) (show 1 - x/t + x/t = 1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    rw [div_mul_cancel₀ x ht0'] at this
    have e : f t / t * x = x / t * f t := by ring
    rw [e]
    linarith [mul_nonneg (sub_nonneg.mpr hxt) hf0]
  have h2 : ∀ x ∈ Set.Icc t 1, f t / (1 - t) * (1 - x) ≤ f x := by
    intro x hx
    have := hconc.2 (show t ∈ Set.Icc (0:ℝ) 1 from ⟨ht0.le, ht1.le⟩)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
      (div_nonneg (by linarith [hx.2] : (0:ℝ) ≤ 1 - x) h1t.le) (div_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x - t) h1t.le)
      (show (1-x)/(1-t) + (x-t)/(1-t) = 1 by rw [← add_div, div_eq_one_iff_eq h1t']; ring)
    simp only [smul_eq_mul, mul_one] at this
    rw [show (1-x)/(1-t) * t + (x-t)/(1-t) = x by
      rw [div_mul_eq_mul_div, ← add_div, div_eq_iff h1t']; ring] at this
    have e : f t / (1 - t) * (1 - x) = (1-x)/(1-t) * f t := by ring
    rw [e]
    linarith [mul_nonneg (div_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x - t) h1t.le) hf1]
  have I1 := intervalIntegral.integral_mono_on (f := fun x => f t / t * x) (g := f) ht0.le
    ((continuous_const.mul continuous_id).intervalIntegrable 0 t) (hint 0 t) h1
  rw [intervalIntegral.integral_const_mul, integral_id] at I1
  have I2 := intervalIntegral.integral_mono_on (f := fun x => f t / (1 - t) * (1 - x)) (g := f) ht1.le
    ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable t 1) (hint t 1) h2
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id, smul_eq_mul] at I2
  have e1 : f t / t * ((t^2 - 0^2)/2) = f t * t / 2 := by field_simp <;> ring
  have e2 : f t / (1 - t) * ((1 - t) * 1 - (1^2 - t^2)/2) = f t * (1 - t) / 2 := by field_simp <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t 1)]
  linarith
