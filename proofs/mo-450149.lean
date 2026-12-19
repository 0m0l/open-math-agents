import OMAStatements.S_mo_450149
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_450149.main := by
  intro a ha f
  have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
  have h1 : (fun x : ℝ => f (a * x) * |x|⁻¹) = (fun x : ℝ => |a| * (f (a * x) * |a * x|⁻¹)) := by
    ext x
    rw [abs_mul, mul_inv]
    calc f (a * x) * |x|⁻¹
        = f (a * x) * 1 * |x|⁻¹ := by rw [mul_one]
      _ = f (a * x) * (|a| * |a|⁻¹) * |x|⁻¹ := by rw [mul_inv_cancel₀ habs]
      _ = |a| * (f (a * x) * (|a|⁻¹ * |x|⁻¹)) := by ring
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ => f x * |x|⁻¹) a,
    abs_inv, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ habs, one_mul]
