import OMAStatements.S_arxiv_2311_04347
import Mathlib

namespace OMA.P_arxiv_2311_04347

open MeasureTheory Set

theorem solution_main : type_of% @OMA.S_arxiv_2311_04347.main := by
  intro α scale s hα hscale hs
  have ha : 0 < ((α : ℂ) + s - 1).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re]
    linarith
  have hr : (0 : ℝ) < 1 / scale := by positivity
  have key := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have hsc0 : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hG : Complex.Gamma (α : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using hα)
  have hcongr : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) • OMA.S_arxiv_2311_04347.gammaWeight α scale t
      = ∫ t : ℝ in Ioi 0, ((t : ℂ) ^ ((α : ℂ) + s - 1 - 1) *
          Complex.exp (-(((1 / scale : ℝ) : ℂ) * (t : ℂ)))) /
          ((scale : ℂ) ^ (α : ℂ) * Complex.Gamma α) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (mem_Ioi.mp ht))
    have harg : (((-(t / scale) : ℝ)) : ℂ) = -(((1 / scale : ℝ) : ℂ) * (t : ℂ)) := by
      push_cast; ring
    simp only [OMA.S_arxiv_2311_04347.gammaWeight, smul_eq_mul]
    rw [show (α : ℂ) + s - 1 - 1 = (s - 1) + ((α : ℂ) - 1) by ring, Complex.cpow_add _ _ ht0,
      Complex.ofReal_exp, harg]
    ring
  rw [mellin, hcongr, integral_div, key]
  have h1 : (1 / (((1 / scale : ℝ)) : ℂ)) = (scale : ℂ) := by
    push_cast; field_simp
  rw [h1, show (α : ℂ) + s - 1 = (α : ℂ) + (s - 1) by ring, Complex.cpow_add _ _ hsc0]
  have hp : (scale : ℂ) ^ (α : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  field_simp

end OMA.P_arxiv_2311_04347

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_04347.main :=
  OMA.P_arxiv_2311_04347.solution_main
