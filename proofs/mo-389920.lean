import OMAStatements.S_mo_389920
import Mathlib

-- Problem: mo-389920
-- Upstream: https://mathoverflow.net/questions/389920
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_389920

open Complex

noncomputable def wave (a t : ℝ) := exp (a * I * t)

lemma dw (a t : ℝ) : HasDerivAt (wave a) (wave a t * (a * I)) t := by
  simpa [wave] using! (((hasDerivAt_id' t).ofReal_comp.const_mul ((a : ℂ) * I)).cexp)

lemma eigen (a t : ℝ) : -I * deriv (wave a) t = a * wave a t := by
  rw [(dw a t).deriv]
  linear_combination - (a : ℂ) * wave a t * I_mul_I

lemma boundary (a b : ℝ) :
    (∃ u : ℝ → ℂ, Differentiable ℝ u ∧
      (∀ t : ℝ, -I * deriv u t = a * u t) ∧
      u 1 = exp (b * I) * u 0 ∧ ∃ t : ℝ, u t ≠ 0) ↔
    ∃ n : ℤ, a = b + 2 * Real.pi * n := by
  have hn (t : ℝ) : wave a t ≠ 0 := exp_ne_zero _
  have phase : wave a 1 = exp (b * I) ↔ ∃ n : ℤ, a = b + 2 * Real.pi * n := by
    simp only [wave, ofReal_one, mul_one, exp_eq_exp_iff_exists_int]
    apply exists_congr
    intro n
    constructor
    · intro h
      have e := congrArg Complex.im h
      simp [Complex.mul_im, Complex.mul_re] at e
      linarith
    · intro h
      rw [h]
      push_cast
      ring
  rw [← phase]
  have hz : wave a 0 = 1 := by simp [wave]
  constructor
  · rintro ⟨u, hu, he, hb, t, ht⟩
    have hd (x : ℝ) : HasDerivAt (fun y => u y / wave a y) 0 x := by
      have d : deriv u x = u x * (a * I) := by
        linear_combination I * he x + deriv u x * I_mul_I
      have h := (hu x).hasDerivAt.div (dw a x) (hn x)
      rw [d, show u x * (a * I) * wave a x - u x * (wave a x * (a * I)) = 0 by ring,
        zero_div] at h
      exact h
    have eq (x : ℝ) : u x = u 0 * wave a x := by
      have h := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
        (fun y => (hd y).deriv) x 0
      rw [hz, div_one] at h
      exact (div_eq_iff (hn x)).mp h
    have h0 : u 0 ≠ 0 := fun h => ht (by rw [eq t, h, zero_mul])
    exact mul_left_cancel₀ h0 ((eq 1).symm.trans (hb.trans (mul_comm _ _)))
  · intro h
    exact ⟨wave a, fun t => (dw a t).differentiableAt, eigen a,
      by rw [hz, mul_one, h], 0, hn 0⟩

end OMA.Aux_mo_389920

open OMA.Aux_mo_389920 in
theorem OMA.solution : type_of% @OMA.S_mo_389920.main := by
  refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
  · simpa using boundary a 0
  · have h := boundary a Real.pi
    simp only [Complex.exp_pi_mul_I, neg_one_mul] at h
    refine h.trans (exists_congr fun n => ?_)
    rw [show Real.pi + 2 * Real.pi * n = (2 * (n : ℝ) + 1) * Real.pi by ring]
  · refine ⟨wave a, fun t => (dw a t).differentiableAt, eigen a, fun t => ?_⟩
    simp [wave, Complex.norm_exp, Complex.mul_re]
