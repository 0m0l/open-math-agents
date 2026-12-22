import OMAStatements.S_mo_320541
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_320541 MeasureTheory
open scoped ContDiff Interval

private theorem mass_pos {f : ℝ → ℝ} (hf : PositivePeriodic f) : 0 < mass f :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((hf.1.continuous.pow 2).intervalIntegrable _ _)
    (fun x => sq_pos_of_pos (hf.2.2 x)) zero_lt_one

private theorem rescale {f : ℝ → ℝ} (hf : PositivePeriodic f) {t : ℝ} (ht : 0 < t) :
    let u := fun x => Real.sqrt t * f x
    PositivePeriodic u ∧ mass u = t * mass f ∧
      energy u = t * energy f - (t * Real.log t / 2) * mass f := by
  let c := Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.2 ht
  have hc2 : c ^ 2 = t := Real.sq_sqrt ht.le
  have hlog : Real.log c = Real.log t / 2 := Real.log_sqrt ht.le
  refine ⟨⟨contDiff_const.mul hf.1, fun x => congrArg (c * ·) (hf.2.1 x),
    fun x => mul_pos hc (hf.2.2 x)⟩, ?_, ?_⟩
  · simp only [mass, mul_pow, Real.sq_sqrt ht.le, intervalIntegral.integral_const_mul]
  · have split : (fun x => (c * f x)^2 * Real.log (c * f x)) =
        fun x => t * (f x ^ 2 * Real.log (f x)) + (t * Real.log c) * f x ^ 2 := by
      funext x
      rw [mul_pow, hc2, Real.log_mul hc.ne' (hf.2.2 x).ne']
      ring
    have hf2 := hf.1.continuous.pow 2
    have hfl := hf.1.continuous.log (fun x => (hf.2.2 x).ne')
    unfold energy mass
    change (∫ x in (0 : ℝ)..1, (deriv (fun y => c * f y) x)^2) -
      (∫ x in (0 : ℝ)..1, (c * f x)^2 * Real.log (c * f x)) = _
    simp only [deriv_const_mul_field, mul_pow, hc2]
    have split' := congrArg (fun h : ℝ → ℝ => ∫ x in (0 : ℝ)..1, h x) split
    simp only [mul_pow, hc2] at split'
    have hA : IntervalIntegrable (fun x => t * (f x ^ 2 * Real.log (f x))) volume 0 1 :=
      (continuous_const.mul (hf2.mul hfl)).intervalIntegrable _ _
    have hB : IntervalIntegrable (fun x => (t * Real.log c) * f x ^ 2) volume 0 1 :=
      (continuous_const.mul hf2).intervalIntegrable _ _
    rw [split', intervalIntegral.integral_add hA hB]
    simp only [intervalIntegral.integral_const_mul, hlog]
    ring

private theorem improve {f g : ℝ → ℝ} (hf : PositivePeriodic f) (hg : PositivePeriodic g)
    (hm : mass f + mass g = 1) (order : energy f * mass g ≤ energy g * mass f) :
    ∃ u v : ℝ → ℝ, PositivePeriodic u ∧ PositivePeriodic v ∧
      mass u + mass v = 1 ∧ energy u + energy v < energy f + energy g := by
  have hF := mass_pos hf
  have hG := mass_pos hg
  let t := 1 + mass g / (2 * mass f)
  have ht : 1 < t := lt_add_of_pos_right _ (div_pos hG (mul_pos (by norm_num) hF))
  have hbal : (t - 1) * mass f = mass g / 2 := by dsimp [t]; field_simp; ring
  have hlin : (t - 1) * energy f ≤ energy g / 2 := by
    apply le_of_mul_le_mul_right (a := mass f) _ hF
    calc
      (t - 1) * energy f * mass f = energy f * ((t - 1) * mass f) := by ring
      _ = energy f * (mass g / 2) := by rw [hbal]
      _ ≤ energy g / 2 * mass f := by linarith
  obtain ⟨hu, hum, hue⟩ := rescale hf (zero_lt_one.trans ht)
  obtain ⟨hv, hvm, hve⟩ := rescale hg (show 0 < (1/2 : ℝ) by norm_num)
  refine ⟨_, _, hu, hv, ?_, ?_⟩
  · rw [hum, hvm]; linarith
  · have h₁ := mul_lt_mul_of_pos_right
        (Real.self_sub_one_lt_mul_log (zero_lt_one.trans ht).le ht.ne') hF
    have h₂ := mul_lt_mul_of_pos_right
        (Real.self_sub_one_lt_mul_log (x := (1/2 : ℝ)) (by norm_num) (by norm_num)) hG
    rw [hue, hve]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_320541.main := by
  intro f g hf hg hm
  rcases le_total (energy f * mass g) (energy g * mass f) with h | h
  · exact improve hf hg hm h
  · obtain ⟨v, u, hv, hu, hmass, henergy⟩ := improve hg hf (by linarith) h
    exact ⟨u, v, hu, hv, by linarith, by linarith⟩
