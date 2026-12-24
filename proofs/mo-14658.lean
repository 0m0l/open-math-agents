import OMAStatements.S_mo_14658
/- References:
Averroes, Joint Law with 2 marginals and marginal of the spread, 2010, https://mathoverflow.net/questions/14658
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace SpreadLaw

abbrev form (c d : ℝ) (p : ℝ × ℝ) := c * p.1 + d * p.2

lemma variance_form (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] (c d : ℝ) :
    Var[form c d; ρ] = c^2 * Var[Prod.fst; ρ] +
      2 * (c * (d * cov[Prod.fst, Prod.snd; ρ])) + d^2 * Var[Prod.snd; ρ] := by
  have hx : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 ρ :=
    IsGaussian.memLp_dual ρ (ContinuousLinearMap.fst ℝ ℝ ℝ) 2 (by norm_num)
  have hy : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 ρ :=
    IsGaussian.memLp_dual ρ (ContinuousLinearMap.snd ℝ ℝ ℝ) 2 (by norm_num)
  exact (variance_add (hx.const_mul c) (hy.const_mul d)).trans (by
    rw [variance_const_mul, variance_const_mul, covariance_const_mul_left,
      covariance_const_mul_right])

lemma integral_form (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] (c d : ℝ) :
    ∫ p, form c d p ∂ρ = c * (∫ p, p.1 ∂ρ) + d * (∫ p, p.2 ∂ρ) := by
  have hx : Integrable (Prod.fst : ℝ × ℝ → ℝ) ρ :=
    IsGaussian.integrable_dual ρ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hy : Integrable (Prod.snd : ℝ × ℝ → ℝ) ρ :=
    IsGaussian.integrable_dual ρ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (integral_add (hx.const_mul c) (hy.const_mul d)).trans (by
    rw [integral_const_mul, integral_const_mul])

end SpreadLaw

open SpreadLaw

theorem OMA.solution : type_of% @OMA.S_mo_14658.main := by
  intro μ ν _ _ a b ha hb h₁ h₂ h₃
  have hx : IdentDistrib Prod.fst Prod.fst μ ν :=
    ⟨measurable_fst.aemeasurable, measurable_fst.aemeasurable, h₁⟩
  have hy : IdentDistrib Prod.snd Prod.snd μ ν :=
    ⟨measurable_snd.aemeasurable, measurable_snd.aemeasurable, h₂⟩
  have hz : IdentDistrib (form a b) (form a b) μ ν := ⟨by unfold form; fun_prop,
    by unfold form; fun_prop, h₃⟩
  have hv := hz.variance_eq
  rw [variance_form, variance_form, hx.variance_eq, hy.variance_eq] at hv
  have hc : cov[Prod.fst, Prod.snd; μ] = cov[Prod.fst, Prod.snd; ν] := by
    apply (mul_left_cancel₀ (mul_ne_zero ha hb) : _)
    linarith only [hv]
  apply Measure.ext_of_charFunDual
  funext L
  have hL : ⇑L = form (L (1, 0)) (L (0, 1)) := by
    funext p
    have he : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    calc
      L p = L (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) := congrArg L he
      _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul, form, mul_comm]
  have hm : (∫ p, L p ∂μ) = ∫ p, L p ∂ν := by
    rw [hL, integral_form, integral_form, hx.integral_eq, hy.integral_eq]
  have hvar : Var[⇑L; μ] = Var[⇑L; ν] := by
    rw [hL, variance_form, variance_form, hx.variance_eq, hy.variance_eq, hc]
  have hcast (ρ : Measure (ℝ × ℝ)) [IsGaussian ρ] :
      (∫ p, (L p : ℂ) ∂ρ) = (↑(∫ p, L p ∂ρ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (IsGaussian.integrable_dual ρ L)
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, hcast, hcast, hm, hvar]
