import OMAStatements.S_mo_422244
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open OMA.S_mo_422244 Complex Filter
open scoped Topology

namespace OMA.P_mo_422244

noncomputable def wave (k r : ℝ) : ℂ := exp (I * ((k * r : ℝ) : ℂ))
noncomputable def waveSlope (k : ℝ) (a : ℂ) (r : ℝ) : ℂ := I * (k : ℂ) - a / (r : ℂ)

lemma dr (r : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r :=
  (hasDerivAt_id r).ofReal_comp

lemma dw (k r : ℝ) : HasDerivAt (wave k) (wave k r * (I * (k : ℂ))) r := by
  unfold wave
  simpa [ofReal_mul, mul_assoc] using ((dr r).const_mul (I * (k : ℂ))).cexp

lemma ds (k : ℝ) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (waveSlope k a) (a / (r : ℂ)^2) r := by
  have hx := ofReal_ne_zero.mpr hr.ne'
  have h := (((dr r).inv hx).const_mul a).const_sub (I * (k : ℂ))
  simp only [waveSlope, div_eq_mul_inv]
  refine h.congr_deriv ?_
  simp only [div_eq_mul_inv]
  ring

lemma d3 (k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green3D k) (waveSlope k 1 r * green3D k r) r := by
  have hx := ofReal_ne_zero.mpr hr.ne'
  have hp := ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ((dw k r).div ((dr r).const_mul (4 * (Real.pi : ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) hp) hx)).congr_deriv ?_
  simp only [green3D, waveSlope, wave, mul_one]
  field_simp
  <;> ring

lemma d2 (k : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (green2DFar k c) (waveSlope k (1/2) r * green2DFar k c r) r := by
  have hx := ofReal_ne_zero.mpr hr.ne'
  have hs := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne'
  have hsq : ((Real.sqrt r : ℝ) : ℂ)^2 = (r : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hr.le]
  refine (((dw k r).const_mul c).div (Real.hasDerivAt_sqrt hr.ne').ofReal_comp hs).congr_deriv ?_
  simp only [green2DFar, waveSlope, wave, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
  rw [← hsq]
  field_simp
  <;> ring

lemma ode (k : ℝ) (a g : ℂ) {r : ℝ} (hr : 0 < r) :
    a / (r : ℂ)^2 * g + waveSlope k a r * (waveSlope k a r * g) +
        (2 * a / (r : ℂ)) * (waveSlope k a r * g) + ((k ^ 2 : ℝ) : ℂ) * g =
      (a * (1 - a) / (r : ℂ)^2) * g := by
  have hx := ofReal_ne_zero.mpr hr.ne'
  calc
    _ = (((I * (k : ℂ))^2 + (k : ℂ)^2) + a * (1 - a) / (r : ℂ)^2) * g := by
      simp only [waveSlope, ofReal_pow]
      field_simp
      <;> ring
    _ = _ := by rw [mul_pow, I_sq]; ring

lemma tail (k : ℝ) (c : ℂ) :
    Tendsto (fun r : ℝ => c * wave k r / (r : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun r : ℝ => ‖c‖ * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ‖c‖
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [norm_div, norm_mul, show ‖wave k r‖ = 1 from norm_exp_I_mul_ofReal _, mul_one,
    norm_real, Real.norm_eq_abs, abs_of_pos hr, div_eq_mul_inv]

lemma coefficients (m : ℕ) :
    (0 ≤ harmonicNum m ∧ harmonicNum m ≤ (m : ℝ)) ∧ |besselJ0Coeff m| ≤ 1 / (4 : ℝ)^m := by
  induction m with
  | zero => norm_num [harmonicNum, besselJ0Coeff]
  | succ m ih =>
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    have hp : (4 : ℝ) ≤ 4 * ((m : ℝ) + 1)^2 := by nlinarith
    simp only [harmonicNum, besselJ0Coeff, Nat.cast_succ, abs_div, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ 4 * ((m : ℝ) + 1)^2 by positivity)]
    rw [pow_succ (4 : ℝ) m]
    refine ⟨⟨add_nonneg ih.1.1 (by positivity), by linarith [ih.1.2]⟩, ?_⟩
    calc
      _ ≤ |besselJ0Coeff m| / 4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hp
      _ ≤ 1 / (4 ^ m * 4) := by
        simpa only [div_div] using div_le_div_of_nonneg_right ih.2 (show (0 : ℝ) ≤ 4 by norm_num)

end OMA.P_mo_422244

open OMA.P_mo_422244

theorem OMA.solution : type_of% @OMA.S_mo_422244.main := by
  have hp := ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ⟨?_, ⟨by norm_num, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k
    refine ⟨fun r => waveSlope k 1 r * green3D k r,
      fun r => 1 / (r : ℂ)^2 * green3D k r + waveSlope k 1 r * (waveSlope k 1 r * green3D k r),
      fun r hr => ⟨d3 k hr, (ds k 1 hr).mul (d3 k hr), ?_⟩, ?_, ?_⟩
    · simpa using ode k 1 (green3D k r) hr
    · have h : ContinuousAt (fun r : ℝ => (1 - I * (k : ℂ) * (r : ℂ)) * wave k r) 0 := by
        unfold wave
        fun_prop
      have ht := h.continuousWithinAt (s := Set.Ioi (0 : ℝ))
      unfold ContinuousWithinAt at ht
      simp only [wave, ofReal_zero, mul_zero, sub_zero, exp_zero, mul_one] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hx := ofReal_ne_zero.mpr hr.ne'
      simp only [green3D, wave, waveSlope, ofReal_pow]
      field_simp
      <;> ring
    · refine (tail k (-1 / (4 * (Real.pi : ℂ)))).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hx := ofReal_ne_zero.mpr hr.ne'
      simp only [green3D, wave, waveSlope]
      field_simp
      <;> ring
  · intro k c hc
    refine ⟨fun r => waveSlope k (1/2) r * green2DFar k c r,
      fun r => (1/2) / (r : ℂ)^2 * green2DFar k c r +
        waveSlope k (1/2) r * (waveSlope k (1/2) r * green2DFar k c r), fun r hr => ?_⟩
    have hs := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne'
    have hx := ofReal_ne_zero.mpr hr.ne'
    have h := ode k (1/2) (green2DFar k c r) hr
    rw [show (2 : ℂ) * (1/2) = 1 by norm_num,
      show (1/2 : ℂ) * (1 - 1/2) = 1/4 by norm_num] at h
    refine ⟨d2 k c hr, (ds k (1/2) hr).mul (d2 k c hr), by simpa only [ofReal_pow, div_div] using h, ?_⟩
    simp only [ofReal_pow, div_div] at h ⊢
    rw [h]
    exact mul_ne_zero (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)))
      (div_ne_zero (mul_ne_zero hc (exp_ne_zero _)) hs)
  · intro r hr
    have p := Real.pi_pos.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert (Real.hasDerivAt_log hr.ne').neg.div_const (2 * Real.pi) using 1
      all_goals first | rfl | (field_simp <;> ring)
    · have hd := ((hasDerivAt_id r).const_mul (2 * Real.pi)).inv
        (mul_ne_zero (mul_ne_zero (by norm_num) p) hr.ne')
      refine (hd.neg.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
      · simp [one_div]
      · simp only [id_eq, mul_one]
        field_simp
        <;> ring
    all_goals field_simp <;> ring
  · intro k g r hk hr
    have harg : k * r / 2 ≠ 0 := by positivity
    have hd := (((hasDerivAt_id r).const_mul k).div_const 2).log harg
    have h := ((hd.add_const g).const_mul (2 / Real.pi)).ofReal_comp
    refine ⟨_, ((h.const_mul I).const_add 1).const_mul (I / 4), ?_⟩
    simp only [id_eq, mul_one, ofReal_mul, ofReal_div, ofReal_ofNat, ofReal_inv]
    have hx := ofReal_ne_zero.mpr hr.ne'
    have hk' := ofReal_ne_zero.mpr hk.ne'
    field_simp
    ring_nf
    rw [I_sq]
    ring
  · intro m
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h := coefficients m
    refine ⟨?_, ?_, h.2, ?_⟩
    · push_cast
      rw [besselJ0Coeff]
      push_cast
      field_simp
      <;> ring
    · simp only [neumannS0Coeff, besselJ0Coeff, harmonicNum, Nat.cast_succ, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      <;> ring
    · rw [neumannS0Coeff, abs_mul, abs_neg, abs_of_nonneg h.1.1]
      calc
        _ ≤ (1 / (4 : ℝ)^m) * (m : ℝ) := mul_le_mul h.2 h.1.2 h.1.1 (by positivity)
        _ = _ := by ring
  · intro k c hk
    refine ⟨fun r => waveSlope k (1/2) r * green2DFar k c r,
      fun r => waveSlope (-k) (1/2) r * green2DFar (-k) c r,
      fun r hr => ⟨d2 k c hr, d2 (-k) c hr⟩, ?_, ?_⟩
    · refine (tail k (-(1/2) * c)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hx := ofReal_ne_zero.mpr hr.ne'
      have hs := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr).ne'
      simp only [waveSlope, green2DFar, wave]
      field_simp
      <;> ring
    · intro _
      refine ⟨1, by norm_num, fun r hr => ?_⟩
      have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
      have hx := ofReal_ne_zero.mpr hr'.ne'
      have hs := ofReal_ne_zero.mpr (Real.sqrt_pos.2 hr').ne'
      let z : ℂ := -(2 * (k : ℂ)) * I - (1 : ℂ) / (2 * (r : ℂ))
      have hz : z.im = -(2 * k) := by
        simp [z, mul_assoc, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_div, ← ofReal_one]
      have hb : k ≤ ‖z‖ := by
        have h := abs_im_le_norm z
        rw [hz, abs_neg, abs_of_nonneg (by positivity)] at h
        linarith
      have he : ((Real.sqrt r : ℝ) : ℂ) *
          (waveSlope (-k) (1/2) r * green2DFar (-k) c r - I * (k : ℂ) * green2DFar (-k) c r) =
          c * wave (-k) r * z := by
        simp only [z, waveSlope, green2DFar, wave, ofReal_neg]
        field_simp
        <;> ring
      rw [he, norm_mul, norm_mul, show ‖wave (-k) r‖ = 1 from norm_exp_I_mul_ofReal _, mul_one]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hb (norm_nonneg c)
