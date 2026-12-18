import OMAStatements.S_mo_136511
import Mathlib

-- Problem: mo-136511
-- Upstream: https://mathoverflow.net/questions/136511
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux136511
open OMA.S_mo_136511 Real

theorem cs : ContDiff ℝ ⊤ (fun z : ℂ => ((Real.cos (2 * π * z.im) / 8 : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ ⊤ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have h2 : ContDiff ℝ ⊤ (fun z : ℂ => Real.cos (2 * π * z.im) / 8) :=
    ((Real.contDiff_cos.comp (contDiff_const.mul h1))).div_const 8
  exact Complex.ofRealCLM.contDiff.comp h2

theorem im_shear (z : ℂ) : (shear z).im = z.im := by
  simp only [shear, Complex.add_im, Complex.ofReal_im, add_zero]
theorem im_unshear (z : ℂ) : (unshear z).im = z.im := by
  simp only [unshear, Complex.sub_im, Complex.ofReal_im, sub_zero]

theorem dist_half (u v : ℝ) :
    liftedDist (0 + (u : ℂ) + (v : ℂ) * Complex.I) (Complex.I / 2 + (u : ℂ) + (v : ℂ) * Complex.I) =
      ‖((Real.cos (2 * π * v) / 4 : ℝ) : ℂ) - Complex.I / 2‖ := by
  unfold liftedDist shear
  congr 1
  have h1 : (0 + (u : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  have h2 : (Complex.I / 2 + (u : ℂ) + (v : ℂ) * Complex.I).im = v + 1 / 2 := by simp; ring
  rw [h1, h2, show 2 * π * (v + 1 / 2) = 2 * π * v + π by ring, Real.cos_add_pi]
  apply Complex.ext <;> simp <;> ring

theorem dist_one (u v : ℝ) :
    liftedDist (0 + (u : ℂ) + (v : ℂ) * Complex.I) (Complex.I + (u : ℂ) + (v : ℂ) * Complex.I) = 1 := by
  unfold liftedDist shear
  have h1 : (0 + (u : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  have h2 : (Complex.I + (u : ℂ) + (v : ℂ) * Complex.I).im = v + 1 := by simp; ring
  rw [h1, h2, show 2 * π * (v + 1) = 2 * π * v + 2 * π by ring, Real.cos_add_two_pi]
  have : (0 + (u : ℂ) + (v : ℂ) * Complex.I + ((Real.cos (2 * π * v) / 8 : ℝ) : ℂ)) -
      (Complex.I + (u : ℂ) + (v : ℂ) * Complex.I + ((Real.cos (2 * π * v) / 8 : ℝ) : ℂ)) =
      -Complex.I := by ring
  rw [this, norm_neg, Complex.norm_I]

theorem lower (v : ℝ) :
    1 / 2 + Real.cos (2 * π * v) ^ 2 / 20 ≤ ‖((Real.cos (2 * π * v) / 4 : ℝ) : ℂ) - Complex.I / 2‖ := by
  set c := Real.cos (2 * π * v)
  have hc : c ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _
  rw [Complex.norm_def, Complex.normSq_apply]
  apply Real.le_sqrt_of_sq_le
  simp
  nlinarith [sq_nonneg c]

end OMA.Aux136511

open OMA.Aux136511 OMA.S_mo_136511 Real in
theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  refine ⟨contDiff_id.add cs, contDiff_id.sub cs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z; simp only [unshear]; rw [im_shear]; simp only [shear]; ring
  · intro z; simp only [shear]; rw [im_unshear]; simp only [unshear]; ring
  · intro z m n
    have : (z + latticePoint m n).im = z.im + n := by simp [latticePoint]
    simp only [shear, this]
    rw [show 2 * π * (z.im + n) = 2 * π * z.im + (n : ℤ) * (2 * π) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
    ring
  · intro z w
    unfold liftedDist shear
    have e : z + ((Real.cos (2 * π * z.im) / 8 : ℝ) : ℂ) - (w + ((Real.cos (2 * π * w.im) / 8 : ℝ) : ℂ)) =
        (z - w) + (((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ) := by
      push_cast; ring
    rw [e]
    have hb : ‖(((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ)‖ ≤ 1 / 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
      have := abs_sub (Real.cos (2 * π * z.im)) (Real.cos (2 * π * w.im))
      have h1 := Real.abs_cos_le_one (2 * π * z.im)
      have h2 := Real.abs_cos_le_one (2 * π * w.im)
      rw [abs_of_pos (by norm_num : (0:ℝ) < 8)]
      linarith
    rw [abs_le]
    constructor
    · have := norm_sub_norm_le (z - w + (((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ))
        ((((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ))
      simp only [add_sub_cancel_right] at this
      have := norm_add_le (z - w) ((((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ))
      have h3 := norm_sub_norm_le (z - w) (-((((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ)))
      rw [sub_neg_eq_add, norm_neg] at h3
      linarith
    · have := norm_add_le (z - w) ((((Real.cos (2 * π * z.im) - Real.cos (2 * π * w.im)) / 8 : ℝ) : ℂ))
      linarith
  · unfold haarAverage
    simp only [dist_one]
    simp
  · unfold haarAverage
    simp only [dist_half]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    have hcont : Continuous fun v : ℝ => ‖((Real.cos (2 * π * v) / 4 : ℝ) : ℂ) - Complex.I / 2‖ := by
      fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((by fun_prop : Continuous fun v : ℝ => 1 / 2 + Real.cos (2 * π * v) ^ 2 / 20).intervalIntegrable 0 1)
      (hcont.intervalIntegrable 0 1) (fun v _ => lower v)
    have hsub := intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2)
      (c := 2 * π) (a := 0) (b := 1) (by positivity)
    have hc2 : ∫ v in (0 : ℝ)..1, Real.cos (2 * π * v) ^ 2 / 20 = 1 / 40 := by
      rw [intervalIntegral.integral_div, hsub, integral_cos_sq]
      simp
      field_simp
      ring
    have hval : ∫ v in (0 : ℝ)..1, (1 / 2 + Real.cos (2 * π * v) ^ 2 / 20) = 1 / 2 + 1 / 40 := by
      rw [intervalIntegral.integral_add (by simp) ((by fun_prop : Continuous fun v : ℝ =>
        Real.cos (2 * π * v) ^ 2 / 20).intervalIntegrable 0 1), hc2]
      simp
    linarith
