import OMAStatements.S_mo_321041
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

namespace X213w1H

lemma norm_exp_le (z : ℂ) (x c : ℝ) (hz : |z.im| ≤ c) :
    ‖Complex.exp (-Complex.I * z * (x : ℂ))‖ ≤ Real.exp (c * |x|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have : (-Complex.I * z * (x : ℂ)).re = z.im * x := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this]
  calc z.im * x ≤ |z.im * x| := le_abs_self _
    _ = |z.im| * |x| := abs_mul _ _
    _ ≤ c * |x| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)

lemma norm_weight (b x : ℝ) (f : ℝ → ℂ) :
    ‖(Real.exp (b * |x|) : ℂ) * f x‖ = Real.exp (b * |x|) * ‖f x‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma abs_le_exp (δ : ℝ) (hδ : 0 < δ) (x : ℝ) : |x| ≤ (1 / δ) * Real.exp (δ * |x|) := by
  have h := Real.add_one_le_exp (δ * |x|)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ]
  nlinarith [abs_nonneg x]

end X213w1H

theorem OMA.solution : type_of% @OMA.S_mo_321041.main := by
  intro a ha f hf hint z₀ hz₀
  change |z₀.im| < a at hz₀
  set δ := (a - |z₀.im|) / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set b' := |z₀.im| + δ
  set b := |z₀.im| + 2 * δ
  have hb : b < a := by simp only [b, hδdef]; linarith
  let F : ℂ → ℝ → ℂ := fun z x => Complex.exp (-Complex.I * z * (x : ℂ)) * f x
  let F' : ℂ → ℝ → ℂ := fun z x => (-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z * (x : ℂ)) * f x
  have cont : ∀ z : ℂ, Continuous fun x : ℝ => Complex.exp (-Complex.I * z * (x : ℂ)) := by
    intro z; fun_prop
  have imb : ∀ z ∈ Metric.ball z₀ δ, |z.im| ≤ b' := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h2 := abs_sub_abs_le_abs_sub z.im z₀.im
    simp only [b']; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (x₀ := z₀) (s := Metric.ball z₀ δ)
    (bound := fun x => (1 / δ) * ‖(Real.exp (b * |x|) : ℂ) * f x‖) (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun z => (cont z).aestronglyMeasurable.mul hf)
    (by
      refine (hint b hb).norm.mono' ((cont z₀).aestronglyMeasurable.mul hf)
        (Filter.Eventually.of_forall fun x => ?_)
      show ‖Complex.exp (-Complex.I * z₀ * (x : ℂ)) * f x‖ ≤ _
      rw [X213w1H.norm_weight, norm_mul]
      refine mul_le_mul_of_nonneg_right ((X213w1H.norm_exp_le z₀ x b (by
        simp only [b]; linarith)) ) (norm_nonneg _))
    (by
      refine Continuous.aestronglyMeasurable ?_ |>.mul hf
      fun_prop)
    (Filter.Eventually.of_forall fun x z hz => by
      show ‖(-Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * z * (x : ℂ)) * f x‖ ≤ _
      rw [X213w1H.norm_weight]
      simp only [norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have e1 := X213w1H.norm_exp_le z x b' (imb z hz)
      have e2 := X213w1H.abs_le_exp δ hδ x
      have e3 : Real.exp (b * |x|) = Real.exp (δ * |x|) * Real.exp (b' * |x|) := by
        rw [← Real.exp_add]; congr 1; simp only [b, b']; ring
      rw [e3]
      have hf0 := norm_nonneg (f x)
      have := mul_le_mul e2 e1 (norm_nonneg _) (by positivity)
      calc |x| * ‖Complex.exp (-Complex.I * z * (x : ℂ))‖ * ‖f x‖
          ≤ (1 / δ * Real.exp (δ * |x|)) * Real.exp (b' * |x|) * ‖f x‖ :=
            mul_le_mul_of_nonneg_right this hf0
        _ = _ := by ring)
    ((hint b hb).norm.const_mul _)
    (Filter.Eventually.of_forall fun x z _ => by
      have h := ((((hasDerivAt_id z).const_mul (-Complex.I)).mul_const (x : ℂ)).cexp).mul_const
        (f x)
      refine h.congr_deriv ?_
      simp only [F', id]
      ring)
  exact key.2.differentiableAt.differentiableWithinAt
