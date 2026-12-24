import OMAStatements.S_mo_316164
import Mathlib
namespace OMA_H_O
open Complex Filter

lemma nrm (r a b : ℝ) (hr : 0 < r) (h : a^2+b^2 = 1) (z : ℂ) (h1 : z.re = r*a) (h2 : z.im = r*b) : ‖z‖ = r := by
  have : ‖z‖^2 = r^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
    linear_combination r^2*h
  exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 this

lemma p1 (c : ℝ) (t : ℝ) : deriv (fun t : ℝ => (t : ℂ) + (c : ℂ) * I) t = 1 := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by simpa using (hasDerivAt_id t).ofReal_comp
  exact (h.add_const _).deriv

lemma p2 (x₀ r : ℝ) (hr : 0 < r) (θ : ℝ) :
    ‖deriv (fun θ : ℝ => (x₀ : ℂ) + (r : ℂ) * Real.sin θ + (r * (1 - Real.cos θ) : ℂ) * I) θ‖ = r := by
  have h1 := (Real.hasDerivAt_sin θ).ofReal_comp
  have h2 := (Real.hasDerivAt_cos θ).ofReal_comp
  have h := ((h1.const_mul (r:ℂ)).const_add (x₀:ℂ)).add (((h2.const_sub 1).const_mul (r:ℂ)).mul_const I)
  have h' := h.deriv
  refine nrm r (Real.cos θ) (Real.sin θ) hr (Real.cos_sq_add_sin_sq θ) _ ?_ ?_
  · erw [h']; simp [-ofReal_cos, -ofReal_sin]
  · erw [h']; simp [-ofReal_cos, -ofReal_sin]

lemma p3 (z₀ : ℂ) (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    ‖deriv (fun θ : ℝ => z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) θ‖ = r := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by simpa using (hasDerivAt_id θ).ofReal_comp
  have h' := (((h.mul_const I).cexp.const_mul (r:ℂ)).const_add z₀).deriv
  rw [h']
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]

lemma cospos (θ : ℝ) (h0 : 0 < θ) (h1 : θ < 2*Real.pi) : 0 < Real.sin (θ/2) ∧ 1 - Real.cos θ = 2 * Real.sin (θ/2)^2 := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), ?_⟩
  have h := Real.cos_two_mul (θ/2)
  rw [show 2*(θ/2) = θ by ring] at h
  have := Real.sin_sq_add_cos_sq (θ/2)
  linarith

lemma integ (ε : ℝ) (h0 : 0 < ε) (h1 : ε < Real.pi) :
    (∫ θ in ε..(2 * Real.pi - ε), 1 / (1 - Real.cos θ)) = 2 * (Real.cos (ε / 2) / Real.sin (ε / 2)) := by
  have hm : ∀ x ∈ Set.uIcc ε (2*Real.pi - ε), 0 < x ∧ x < 2*Real.pi := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -(Real.cos (x/2) / Real.sin (x/2)))]
  · rw [show (2*Real.pi - ε)/2 = Real.pi - ε/2 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
    ring
  · intro x hx
    obtain ⟨hs, hc⟩ := cospos x (hm x hx).1 (hm x hx).2
    have hd := (hasDerivAt_id x).div_const 2
    have h := (hd.cos.div hd.sin hs.ne').neg
    refine h.congr_deriv ?_
    rw [hc]
    simp only [id]
    have := Real.sin_sq_add_cos_sq (x/2)
    have hs' := hs.ne'
    rw [← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.sin (x/2))^2 * this
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    obtain ⟨hs, hc⟩ := cospos x (hm x hx).1 (hm x hx).2
    rw [hc]; positivity

lemma lim : Tendsto (fun ε : ℝ => 2 * (Real.cos (ε / 2) / Real.sin (ε / 2))) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hc : Tendsto (fun ε : ℝ => Real.cos (ε/2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have : Continuous (fun ε : ℝ => Real.cos (ε/2)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun ε : ℝ => Real.sin (ε/2)) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have : Continuous (fun ε : ℝ => Real.sin (ε/2)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
      exact (cospos x hx.1 (by linarith [hx.2, Real.pi_pos])).1
  exact (hc.pos_mul_atTop one_pos (tendsto_inv_nhdsGT_zero.comp hs)).const_mul_atTop two_pos

end OMA_H_O
open OMA_H_O Complex Filter in
theorem OMA.solution : type_of% @OMA.S_mo_316164.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc γ
    have him : ∀ t, (γ t).im = c := fun t => by simp [γ]
    have hn : ∀ t, ‖deriv γ t‖ = 1 := fun t => by
      rw [show deriv γ t = 1 from p1 c t]; simp
    have hI : ∀ R : ℝ, (∫ t in (-R)..R, ‖deriv γ t‖ / (γ t).im) = 2 * R / c := by
      intro R
      simp only [him, hn, intervalIntegral.integral_const, smul_eq_mul]
      ring
    refine ⟨fun t => by rw [him]; exact hc, fun R _ => hI R, ?_⟩
    simp only [hI]
    exact (tendsto_id.const_mul_atTop two_pos).atTop_div_const hc
  · intro x₀ r hr η
    have him : ∀ t, (η t).im = r * (1 - Real.cos t) := fun t => by simp [η, -ofReal_cos, -ofReal_sin]
    have hn : ∀ t, ‖deriv η t‖ = r := fun t => p2 x₀ r hr t
    have hq : ∀ t, ‖deriv η t‖ / (η t).im = 1 / (1 - Real.cos t) := fun t => by
      rw [hn, him, ← div_div, div_self hr.ne']
    simp only [hq]
    refine ⟨fun θ h0 h1 => ⟨?_, ?_⟩, integ, ?_⟩
    · obtain ⟨hs, hc⟩ := cospos θ h0 h1
      rw [him, hc]; positivity
    · refine nrm r (Real.sin θ) (-Real.cos θ) hr (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq θ) _ ?_ ?_
      · simp [η, -ofReal_cos, -ofReal_sin]
      · rw [sub_im, him]; simp; ring
    · refine lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with x hx
      exact (integ x hx.1 hx.2).symm
  · intro z₀ r hr ζ
    have hn : ∀ t, ‖deriv ζ t‖ = r := fun t => p3 z₀ r hr t
    have him : ∀ t, (ζ t).im = z₀.im + r * Real.sin t := fun t => by
      simp [ζ, Complex.exp_ofReal_mul_I_im]
    simp only [hn, him]
    refine ⟨by simp, fun h => ?_⟩
    have hl : ∀ t, z₀.im - r ≤ z₀.im + r * Real.sin t := fun t => by
      nlinarith [Real.neg_one_le_sin t]
    have hp : 0 < z₀.im - r := by linarith
    calc _ ≤ ∫ θ in (0:ℝ)..(2*Real.pi), r / (z₀.im - r) := by
          apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
          · apply Continuous.intervalIntegrable
            exact continuous_const.div (by fun_prop) (fun t => (hp.trans_le (hl t)).ne')
          · exact intervalIntegrable_const
          · intro t _
            exact div_le_div_of_nonneg_left hr.le hp (hl t)
      _ = _ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
