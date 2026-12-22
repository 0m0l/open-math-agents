import OMAStatements.S_mo_488516
import Mathlib
open MeasureTheory OMA.S_mo_488516
theorem OMA.solution : type_of% @OMA.S_mo_488516.main := by
  intro f μ k
  have h s (hs : 0 < s) : scaledMoment f μ s k = s ^ k * referenceMoment f k := by
    have := hs.ne'
    rw [scaledMoment, integral_sub_right_eq_self (fun x => x ^ k * (s⁻¹ * f (x / s))), show (fun x : ℝ => x ^ k * (s⁻¹ * f (x / s))) = fun x => s ^ k * s⁻¹ * ((x / s) ^ k * f (x / s)) by ext; rw [div_pow]; field_simp, integral_const_mul, Measure.integral_comp_div (fun y => y ^ k * f y), abs_of_pos hs, smul_eq_mul, referenceMoment]
    field_simp
  exact ⟨h, fun scale hpos ha => ⟨_, ha.mul analyticAt_const, fun t ht => (h _ (hpos t ht)).symm⟩⟩
