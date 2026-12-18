import OMAStatements.S_mo_461197
import Mathlib
open OMA.S_mo_461197 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_461197.main := by
  have hb (p : ℂ) (hp : ‖p‖ = 1) (hn : p ≠ 1) : Upper (fun z => (2 * (1 - z)⁻¹ - 1).re) p := by
    have := Complex.sq_norm p
    have hd : (1 - p.re) ^ 2 + p.im ^ 2 ≠ 0 := by contrapose! hn; apply Complex.ext <;> simp <;> nlinarith
    refine fun ε hε => Filter.Tendsto.eventually_lt_const ?_ (Complex.continuous_re.continuousAt.comp (f := fun z : ℂ => 2 * (1 - z)⁻¹ - 1) (by fun_prop (disch := exact sub_ne_zero.2 hn.symm))).continuousWithinAt
    simp [Complex.inv_re, Complex.normSq_apply, hp] at *
    field_simp
    nlinarith [mul_pos ((Ne.symm hd).lt_of_le (by positivity)) hε]
  refine ⟨_, fun z hz => ?_, hb, fun μ _ => ?_, by norm_num⟩
  · exact (by fun_prop (disch := exact sub_ne_zero.2 (by rintro rfl; simp at hz)) : AnalyticAt ℂ (fun z : ℂ => 2 * (1 - z)⁻¹ - 1) z).harmonicAt_re
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := μ) 1)] with p hp h using hb p h hp
