import OMAStatements.S_mo_395934
import Mathlib

open MeasureTheory Filter Set Real OMA.S_mo_395934
open scoped Topology
namespace OMA_Helpers

noncomputable section

def G (r : ℝ) (z : ℂ) (x : ℝ) :=
  Complex.exp (-((r / 2 : ℝ) : ℂ) * (x : ℂ)^2 + z * x)

lemma gnorm (r : ℝ) (z : ℂ) (x : ℝ) :
    ‖G r z x‖ = exp (-(r / 2) * x^2 + z.re * x) := by
  rw [G, Complex.norm_exp, ← Complex.ofReal_pow]
  simp [sq]

lemma gint {r : ℝ} (hr : 0 < r) (z : ℂ) : Integrable (G r z) := by
  simpa only [add_zero] using! integrable_cexp_quadratic' (b := -((r / 2 : ℝ) : ℂ))
    (by simp; positivity) z 0

lemma geval {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (∫ x, G r z x) = (√(2 * π / r) : ℂ) * Complex.exp (z^2 / (2 * r)) := by
  have h := integral_cexp_quadratic (b := -((r / 2 : ℝ) : ℂ))
    (by simp; positivity) z 0
  simp only [add_zero, neg_neg, zero_sub] at h
  unfold G
  rw [h, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2 <;> ring

def P (β e b : ℝ) := Complex.exp (-((e * b^2 / 2 : ℝ) : ℂ) +
  Complex.I * ((β * b : ℝ) : ℂ))

lemma pnorm (β e b : ℝ) : ‖P β e b‖ = exp (-(e / 2) * b^2) := by
  simp [P, Complex.norm_exp, sq]
  ring_nf

lemma factor (q : ℝ → ℝ) (l α β : ℝ) (z : ℂ) (e a b x : ℝ) :
    integrand q l α β z e a b x =
    G e (Complex.I * ((l*b+α : ℝ) : ℂ)) a * (P β e b * G (q b) z x) := by
  unfold integrand G P
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 1
  ring

variable {q : ℝ → ℝ} {c : ℝ} (l α β : ℝ) (z : ℂ)

lemma swap (hq : Continuous q) (hc : 0 < c) (hb : ∀ b, c ≤ q b)
    (e : ℝ) (he : 0 < e) :
    integratePhaseFirst q l α β z e = integrateQuadraticFirst q l α β z e := by
  let f := fun (x : ℝ) (p : ℝ × ℝ) => integrand q l α β z e p.2 p.1 x
  have hg := integrable_exp_neg_mul_sq (half_pos he)
  have hi : Integrable (Function.uncurry f) (volume.prod (volume.prod volume)) := by
    refine ((gint hc z).norm.mul_prod (hg.mul_prod hg)).mono'
      (Continuous.aestronglyMeasurable (by unfold f Function.uncurry integrand; fun_prop)) ?_
    filter_upwards with ⟨x,b,a⟩
    simp only [Function.uncurry, f, factor, norm_mul, gnorm, pnorm,
      Complex.I_re, Complex.mul_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [mul_comm (exp (-(c / 2) * x^2 + z.re*x)),
      mul_comm (exp (-(e / 2) * b^2)) (exp (-(e / 2) * a^2)), mul_assoc]
    gcongr
    exact hb b
  unfold integratePhaseFirst integrateQuadraticFirst
  calc
    _ = ∫ x, ∫ p, f x p ∂(volume.prod volume) := by
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with x hx
      exact (integral_prod _ hx).symm
    _ = _ := by
      rw [integral_integral_swap hi]
      exact integral_prod _ hi.integral_prod_right

def A (q : ℝ → ℝ) (β : ℝ) (z : ℂ) (e b : ℝ) :=
  P β e b * ∫ x, G (q b) z x

lemma acont (hq : Continuous q) (hp : ∀ b, 0 < q b) :
    Continuous (fun p : ℝ × ℝ => A q β z p.1 p.2) := by
  simp only [A, geval (hp _), P]
  have hn : ∀ b, q b ≠ 0 := fun b => (hp b).ne'
  fun_prop (disch := simp [hn])

def W (y : ℝ) := exp (-(1 / 2) * y^2)

lemma scale {e : ℝ} (he : 0 < e) (hl : l ≠ 0) :
    integrateQuadraticFirst q l α β z e =
      (↑(√(2*π) / |l|) : ℂ) * ∫ y : ℝ, (W y : ℂ) *
        A q β z e (-α/l + √e/l*y) := by
  let F := fun b => ∫ a, ∫ x, integrand q l α β z e a b x
  let s := √e / l
  have hs : s ≠ 0 := div_ne_zero (by positivity) hl
  have hc : (↑|s| : ℂ) * ↑(√(2 * π / e)) = ↑(√(2 * π) / |l|) := by
    rw [← Complex.ofReal_mul, show |s| = √e / |l| by
      unfold s; rw [abs_div, abs_of_pos (sqrt_pos.2 he)],
      sqrt_div (by positivity)]
    congr 1
    field_simp
  have ht := Measure.integral_comp_mul_left (fun b => F (-α/l + b)) s
  rw [integral_add_left_eq_self F, Complex.real_smul, abs_inv, Complex.ofReal_inv] at ht
  change (∫ b, F b) = _
  rw [← hc, mul_assoc, ← integral_const_mul]
  rw [← mul_inv_cancel_left₀ (show (↑|s| : ℂ) ≠ 0 by simp [hs]) (∫ b, F b)]
  rw [← ht]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  let b := -α/l + s*y
  have h : l*b+α = √e*y := by unfold b s; field_simp; ring
  change F b = _ * (_ * A q β z e b)
  unfold F A
  simp only [factor, integral_const_mul, integral_mul_const, geval he, h]
  rw [mul_assoc]
  congr 2
  rw [W, Complex.ofReal_exp]
  congr 1
  push_cast
  rw [mul_pow, Complex.I_sq, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt he.le]
  field_simp [show (e : ℂ) ≠ 0 by exact_mod_cast he.ne']

lemma lim (hq : Continuous q) (hc : 0 < c) (hb : ∀ b, c ≤ q b) :
    Tendsto (fun e : ℝ => ∫ y : ℝ, (W y : ℂ) * A q β z e (-α/l + √e/l*y))
      (𝓝[>] 0) (𝓝 (↑(√(2*π)) * A q β z 0 (-α/l))) := by
  have ha := acont β z hq (fun b => hc.trans_le (hb b))
  have hw : (∫ y : ℝ, (W y : ℂ)) = ↑(√(2*π)) := by
    unfold W
    rw [integral_complex_ofReal, integral_gaussian]
    ring_nf
  rw [← hw, ← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => W y * ∫ x, ‖G c z x‖) ?_ ?_ ?_ ?_
  · filter_upwards with e
    exact (show Continuous (fun y : ℝ => (W y : ℂ) * A q β z e (-α/l + √e/l*y)) from
      (by unfold W; fun_prop : Continuous (fun y => (W y : ℂ))).mul
        (ha.comp (show Continuous (fun y : ℝ => (e,-α/l + √e/l*y)) by fun_prop))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    filter_upwards with y
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ W y from (exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [A, norm_mul, pnorm]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))))
    apply norm_integral_le_of_norm_le (gint hc z).norm
    filter_upwards with x
    rw [gnorm, gnorm]
    gcongr
    exact hb _
  · exact (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).mul_const _
  · filter_upwards with y
    have H := ha.comp (show Continuous (fun e : ℝ => (e,-α/l + √e/l*y)) by fun_prop)
    apply Tendsto.const_mul
    simpa [ContinuousWithinAt, Function.comp_def] using H.continuousWithinAt (x := 0) (s := Ioi 0)

end
end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_395934.main := by
  rintro q l α β z hq ⟨c,hc,hb⟩ hl
  have hs := OMA_Helpers.swap l α β z hq hc hb
  refine ⟨hs, ?_⟩
  have h := (lim l α β z hq hc hb).const_mul ((↑(√(2*π) / |l|)) : ℂ)
  have heq : integratePhaseFirst q l α β z =ᶠ[𝓝[>] 0]
      (fun e => (↑(√(2*π) / |l|) : ℂ) * ∫ y : ℝ, (W y : ℂ) *
        A q β z e (-α/l + √e/l*y)) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (hs e he).trans (scale l α β z he hl)
  apply (tendsto_congr' heq).mpr
  convert h using 2
  rw [A, geval (hc.trans_le (hb _)), P, Complex.exp_add]
  simp only [zero_mul, zero_div, Complex.ofReal_zero, neg_zero, zero_add]
  push_cast
  have hr : (↑(√(2*π)) : ℂ)^2 = 2 * ↑π := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [← hr]
  ring
