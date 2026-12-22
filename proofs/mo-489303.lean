import OMAStatements.S_mo_489303
import Mathlib

-- Problem: mo-489303
-- Upstream: https://mathoverflow.net/questions/489303
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Complex Filter MeasureTheory Topology
namespace OMA.Aux_mo_489303

def f (z : ℂ) := I * ((z - I)^4 + 2 * (z - I)^2)
noncomputable def g (n : ℝ) (z : ℂ) := Complex.exp (I * n * f z)

lemma df : deriv f = fun z => I * (4 * (z-I)^3 + 4 * (z-I)) := by
  funext z
  have h := (hasDerivAt_id' z).sub_const I
  unfold f
  refine (((h.pow 4).add ((h.pow 2).const_mul 2)).const_mul I).deriv.trans ?_
  norm_num
  ring

lemma ddf : deriv (deriv f) = fun z => I * (12 * (z-I)^2 + 4) := by
  rw [df]
  funext z
  have h := (hasDerivAt_id' z).sub_const I
  convert ((((h.pow 3).const_mul 4).add (h.const_mul 4)).const_mul I).deriv using 1
  norm_num
  ring

lemma bnd {n : ℝ} (hn : 0 < n) (x y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ‖g n (x + y * I)‖ ≤ Real.exp (10*n + -n*x^2) := by
  have h : (y-1)^2 ≤ 1 := by nlinarith [hy.1, hy.2]
  have e : (I * (n : ℂ) * f (x + y * I)).re =
      n * (-x^4 + 6*x^2*(y-1)^2 - (y-1)^4 - 2*x^2 + 2*(y-1)^2) := by
    simp [f, pow_succ, mul_re, mul_im]
    ring
  rw [g, norm_exp, Real.exp_le_exp, e]
  rw [show 10*n + -n*x^2 = n*(10-x^2) by ring]
  apply mul_le_mul_of_nonneg_left _ hn.le
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg x), sq_nonneg (x^2-5/2),
    sq_nonneg ((y-1)^2)]

lemma integ {n : ℝ} (hn : 0 < n) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Integrable fun x : ℝ => g n (x + y * I) := by
  apply ((integrable_exp_neg_mul_sq hn).const_mul (Real.exp (10*n))).mono'
  · unfold g f
    fun_prop
  exact Eventually.of_forall fun x => by simpa [Real.exp_add] using bnd hn x y hy

noncomputable def v (n x : ℝ) := ∫ y : ℝ in (0 : ℝ)..1, g n (x + y * I)

lemma vert {n : ℝ} (hn : 0 < n) {a : ℝ → ℝ}
    (ha : Tendsto (fun t => (a t)^2) atTop atTop) :
    Tendsto (fun t => v n (a t)) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun t => Real.exp (10*n + -n*(a t)^2))
  · intro t
    unfold v
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (f := fun y : ℝ => g n (a t + y * I))
      (C := Real.exp (10*n + -n*(a t)^2)) (fun y hy =>
        bnd hn _ _ (by simpa [Set.uIcc_of_le zero_le_one] using Set.uIoc_subset_uIcc hy))
  · simp_rw [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
        ((tendsto_const_mul_atTop_of_pos hn).mpr ha)))

lemma shift {n : ℝ} (hn : 0 < n) :
    (∫ x : ℝ, g n x) = ∫ x : ℝ, g n (x + I) := by
  have h0 : Integrable fun x : ℝ => g n x := by simpa using integ hn 0 (by simp)
  have h1 : Integrable fun x : ℝ => g n (x + I) := by simpa using integ hn 1 (by simp)
  have hp : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hm : Tendsto (fun t : ℝ => (-t)^2) atTop atTop := by simp [hp]
  have h := (((intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral h1 tendsto_neg_atTop_atBot tendsto_id)).add
    ((vert hn (a := fun t => t) hp).const_mul I)).sub
    ((vert hn (a := fun t => -t) hm).const_mul I)
  simp only [mul_zero, add_zero, sub_zero] at h
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
  intro t
  symm
  have hd : Differentiable ℂ (g n) := by unfold g f; fun_prop
  simpa [v, smul_eq_mul] using
    integral_boundary_rect_eq_zero_of_differentiableOn (g n) (-(t : ℂ))
      (t + I) hd.differentiableOn

lemma line (n x : ℝ) :
    g n (x + I) = ↑(Real.exp (-n * (x^4 + 2*x^2))) := by
  rw [g, Complex.ofReal_exp]
  congr 1
  simp [f]
  linear_combination (n : ℂ) * ((x : ℂ)^4 + 2*(x : ℂ)^2) * Complex.I_sq

lemma asymp : Tendsto (fun n : ℝ => (Real.sqrt n : ℂ) * ∫ x : ℝ, g n x)
    atTop (𝓝 (↑(Real.sqrt (Real.pi / 2)) : ℂ)) := by
  let F := fun n x : ℝ => Real.exp (-2*x^2 - x^4/n)
  have h : Tendsto (fun n : ℝ => ∫ x : ℝ, F n x) atTop
      (𝓝 (∫ x : ℝ, Real.exp (-2*x^2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => Real.exp (-2*x^2)) ?_ ?_ (integrable_exp_neg_mul_sq (by norm_num)) ?_
    · exact Eventually.of_forall fun n => by unfold F; fun_prop
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
      exact Eventually.of_forall fun x => by
        unfold F
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_exp]
        exact sub_le_self _ (by positivity)
    · exact Eventually.of_forall fun x => by
        have ht := (tendsto_const_nhds (x := -2*x^2)).sub
          (tendsto_const_nhds (x := x^4) |>.div_atTop tendsto_id)
        simpa [F] using ht.rexp
  rw [integral_gaussian] at h
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  simp only [Function.comp_apply, shift hn, line, integral_complex_ofReal, ← ofReal_mul]
  have hs : Real.sqrt n ≠ 0 := by positivity
  have he : F n = fun x => Real.exp (-n * (( (Real.sqrt n)⁻¹*x)^4 +
      2*((Real.sqrt n)⁻¹*x)^2)) := by
    funext x
    unfold F
    congr 1
    field_simp
    ring_nf
    simp [Real.sq_sqrt hn.le, show Real.sqrt n ^ 4 = n^2 by
      rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hn.le]]
    ring
  rw [he, Measure.integral_comp_mul_left
    (fun x : ℝ => Real.exp (-n*(x^4+2*x^2))) (Real.sqrt n)⁻¹,
    inv_inv, abs_of_nonneg (Real.sqrt_nonneg _), smul_eq_mul]

lemma decay : Tendsto (fun n : ℝ => ∫ x : ℝ, g n x) atTop (𝓝 0) := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  have h := ht.mul asymp
  simp only [ofReal_zero, zero_mul, Function.comp_apply, ofReal_inv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (show Real.sqrt n ≠ 0 by positivity)),
    one_mul]

lemma crit (x : ℝ) (hx : deriv f x = 0) : x = 0 := by
  rw [df] at hx
  have h := congrArg Complex.re hx
  simp [pow_succ, mul_re, mul_im] at h
  nlinarith

lemma val (x : ℝ) : I * f (x + I) = Complex.ofReal (-(x^4 + 2*x^2)) := by
  simp [f, ← mul_assoc, I_mul_I]

lemma origin : I * f 0 = 1 := by
  apply Complex.ext <;> norm_num [f, pow_succ, mul_re, mul_im]

end OMA.Aux_mo_489303

open OMA.Aux_mo_489303 OMA.S_mo_489303

theorem OMA.solution : type_of% @OMA.S_mo_489303.main := by
  constructor
  · refine ⟨f, by unfold f; fun_prop, ⟨0, ?_, ?_⟩, 0, 1, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [df]
      apply Complex.ext <;> norm_num [pow_succ, mul_re, mul_im]
    · rw [ddf]
      intro h
      have := congrArg Complex.im h
      norm_num [pow_succ, mul_re, mul_im] at this
    · simp [ddf]
    · unfold IsSteepestDescentLine
      simp only [ofReal_one, one_mul, val, ofReal_im, ofReal_re]
      refine ⟨by simp [df], fun _ => trivial, ?_⟩
      intro x hx
      norm_num only [zero_pow, Nat.ofNat_pos, mul_zero, add_zero, neg_zero, neg_lt_zero]
      positivity
    · intro n hn
      refine ⟨?_, ?_⟩
      · change Integrable (fun x : ℝ => g n x)
        simpa using integ hn 0 (by simp)
      · simp only [ofReal_one, one_mul]
        exact shift hn
    · simpa [f, g] using asymp
    · intro x hx
      obtain rfl := crit x hx
      simp only [ofReal_zero, ofReal_one, one_mul, zero_add, origin, mul_one]
      constructor
      · norm_num [f]
      · have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
        simpa [g] using ht.mul decay
  · constructor
    · unfold IsSteepestDescentLine
      simp only [ofReal_zero, zero_mul, add_zero, ← mul_assoc, I_mul_I]
      refine ⟨?_, ?_, ?_⟩
      · simp
      · intro x
        simp [sq]
      · intro x hx
        simp [sq]
        exact hx
    · intro n _
      rw [← integral_gaussian, ← integral_complex_ofReal]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [ofReal_exp]
        congr 1
        push_cast
        linear_combination (n : ℂ) * (x : ℂ)^2 * Complex.I_sq
