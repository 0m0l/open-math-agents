import OMAStatements.S_mo_373572
import Mathlib

-- Problem: mo-373572
-- Upstream: https://mathoverflow.net/questions/373572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux373572

theorem d1 (c : ℝ) : deriv (fun u : ℝ => (Real.cos u - c) ^ 3)
    = fun u => 3 * (Real.cos u - c) ^ 2 * (-Real.sin u) := by
  funext u
  have := ((Real.hasDerivAt_cos u).sub_const c).pow 3
  exact this.deriv

theorem d2 (c u : ℝ) : deriv (deriv (fun u : ℝ => (Real.cos u - c) ^ 3)) u
    = 3 * (2 * (Real.cos u - c) * (-Real.sin u)) * (-Real.sin u)
      + 3 * (Real.cos u - c) ^ 2 * (-Real.cos u) := by
  rw [d1]
  have h := ((((Real.hasDerivAt_cos u).sub_const c).pow 2).const_mul 3).mul
    (Real.hasDerivAt_sin u).neg
  refine Eq.trans h.deriv ?_
  norm_num [Pi.pow_apply, Pi.neg_apply]

theorem re_exp (u : ℝ) : ((Circle.exp u : Circle) : ℂ).re = Real.cos u := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

end OMA.Aux373572

open scoped Manifold ContDiff in
open MeasureTheory Set OMA.S_mo_373572 OMA.Aux373572 in
theorem OMA.solution : type_of% @OMA.S_mo_373572.main := by
  have hF : ∀ (t u : ℝ), (((Circle.exp u : Circle) : ℂ).re - 2 * t ^ 2) ^ 3
      = (Real.cos u - 2 * t ^ 2) ^ 3 := fun t u => by rw [re_exp]
  refine ⟨fun p => ((p.2 : ℂ).re - 2 * p.1 ^ 2) ^ 3, ?_, ?_, ?_, ?_, ?_⟩
  · have := finrank_real_complex_fact'
    have h1 : ContDiff ℝ ω (fun q : ℝ × ℂ => (q.2.re - 2 * q.1 ^ 2) ^ 3) := by
      have hre : ContDiff ℝ ω (fun q : ℝ × ℂ => q.2.re) :=
        Complex.reCLM.contDiff.comp contDiff_snd
      exact (hre.sub (contDiff_const.mul (contDiff_fst.pow 2))).pow 3
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) ω
        (fun p : ℝ × Circle => (p.1, (p.2 : ℂ))) :=
      contMDiff_fst.prodMk_space (hc.comp contMDiff_snd)
    have h3 := h1.contMDiff.comp h2
    exact h3
  · intro t _
    refine ⟨Circle.exp 0, Circle.exp Real.pi, ?_⟩
    simp only [re_exp, Real.cos_zero, Real.cos_pi]
    intro h
    have h4 : (1 - 2 * t ^ 2) = (-1 - 2 * t ^ 2) :=
      (Odd.strictMono_pow (by decide : Odd 3)).injective h
    linarith
  · intro θ
    simp only [hF]
    rw [d2, d1]
    intro h1
    have hc : Real.cos θ - 2 * (-1) ^ 2 ≠ 0 := by
      have := Real.cos_le_one θ
      intro h; linarith
    have hs : Real.sin θ = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h) hc
      · linarith
    have hcos : Real.cos θ ≠ 0 := by
      intro h0
      have := Real.sin_sq_add_cos_sq θ
      rw [hs, h0] at this
      norm_num at this
    rw [hs]
    simp only [neg_zero, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (neg_ne_zero.mpr hcos)
  · intro θ
    simp only [hF]
    rw [d2, d1]
    intro h1
    have hc : Real.cos θ - 2 * 1 ^ 2 ≠ 0 := by
      have := Real.cos_le_one θ
      intro h; linarith
    have hs : Real.sin θ = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · norm_num at h
        · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp h) hc
      · linarith
    have hcos : Real.cos θ ≠ 0 := by
      intro h0
      have := Real.sin_sq_add_cos_sq θ
      rw [hs, h0] at this
      norm_num at this
    rw [hs]
    simp only [neg_zero, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc)) (neg_ne_zero.mpr hcos)
  · intro h
    rw [ae_restrict_iff' measurableSet_Icc] at h
    have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ {t : ℝ | ¬ (t ∈ Icc (-1 : ℝ) 1 →
        MorseOnCircle (fun z => (fun p : ℝ × Circle => ((p.2 : ℂ).re - 2 * p.1 ^ 2) ^ 3) (t, z)))} := by
      intro t ht hM
      have hM' := hM ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht2 : 2 * t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have ht0 : 0 ≤ 2 * t ^ 2 := by positivity
      have hcos : Real.cos (Real.arccos (2 * t ^ 2)) = 2 * t ^ 2 :=
        Real.cos_arccos (by linarith) ht2
      have := hM' (Real.arccos (2 * t ^ 2))
      simp only [hF] at this
      rw [d2, d1] at this
      simp only [hcos, sub_self] at this
      simp at this
    have h0 := measure_mono_null hsub (ae_iff.mp h)
    rw [Real.volume_Icc] at h0
    norm_num at h0
