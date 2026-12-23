import OMAStatements.S_mo_453889
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Eigenfunctions of the reciprocal quadratic kernel

Proof for MathOverflow 453889: constructs a holomorphic Mellin transform on
`1/2 < Re(s) < 2`, proves its shift identity and uniform exponential decay,
evaluates the kernel Mellin integral, and dilates to any `0 < lam`.
-/

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Topology Real FourierTransform

namespace MO453889Proof

/-! ## Part 1. The normalized holomorphic primitive -/

private def strip : Set ℂ := {z | (1 / 2 : ℝ) < z.re ∧ z.re < 2}

private def line (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I

@[simp] private lemma line_re (a t : ℝ) : (line a t).re = a := by simp [line]
@[simp] private lemma line_im (a t : ℝ) : (line a t).im = t := by simp [line]
@[simp] private lemma line_zero (a : ℝ) : line a 0 = a := by simp [line]

private lemma line_mem {a : ℝ} (ha : 1 / 2 < a) (hb : a < 2) (t : ℝ) :
    line a t ∈ strip := by simpa [strip] using And.intro ha hb

private lemma strip_open : IsOpen strip :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

private lemma strip_convex : Convex ℝ strip := by
  change Convex ℝ (reCLM ⁻¹' Ioo (1 / 2 : ℝ) 2)
  exact (convex_Ioo _ _).linear_preimage reCLM.toLinearMap

private lemma sin_pi_ne {z : ℂ} (hz : z ∈ strip) (hn : z ≠ 1) :
    sin (π * z) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzk : z = k := mul_left_cancel₀ hp (hk.trans (mul_comm _ _))
  have hkr : z.re = (k : ℝ) := by rw [hzk]; simp
  have hki : k = 1 := by
    change (1 / 2 : ℝ) < z.re ∧ z.re < 2 at hz
    rw [hkr] at hz
    have h₁ : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hz.1])
    have h₂ : k < (2 : ℤ) := by exact_mod_cast hz.2
    omega
  exact hn (by simp [hzk, hki])

private lemma sin_half_pi_ne {z : ℂ} (hz : z ∈ strip) : sin (π * z / 2) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzk : z = 2 * k := by
    apply mul_left_cancel₀ hp
    linear_combination (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hk
  have hkr : z.re = 2 * (k : ℝ) := by rw [hzk]; simp
  change (1 / 2 : ℝ) < z.re ∧ z.re < 2 at hz
  rw [hkr] at hz
  have h₁ : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith [hz.1])
  have h₂ : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hz.2])
  omega

private def sineSlope : ℂ → ℂ := dslope (fun z : ℂ => sin (π * z)) 1

private lemma sineSlope_eq {z : ℂ} (hz : z ≠ 1) :
    sineSlope z = sin (π * z) / (z - 1) := by
  simp [sineSlope, dslope_of_ne _ hz, slope_def_field]

private lemma sineSlope_ne {z : ℂ} (hz : z ∈ strip) : sineSlope z ≠ 0 := by
  by_cases h : z = 1
  · subst z
    have hd : HasDerivAt (fun z : ℂ => sin (π * z)) (-(π : ℂ)) 1 := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((π : ℂ) * 1)).comp 1
        ((hasDerivAt_id (1 : ℂ)).const_mul (π : ℂ))
    simp [sineSlope, hd.deriv, Real.pi_ne_zero]
  · exact sineSlope_eq h ▸ div_ne_zero (sin_pi_ne hz h) (sub_ne_zero.mpr h)

private def logDerivative (z : ℂ) : ℂ :=
  -(π : ℂ) / 2 *
    (cos (π * z) / sineSlope z + cos (π * z / 2) / sin (π * z / 2) / 2)

private lemma logDerivative_eq {z : ℂ} (hz : z ≠ 1) :
    logDerivative z = -(π : ℂ) / 2 *
      ((z - 1) * (cos (π * z) / sin (π * z)) + cos (π * z / 2) / sin (π * z / 2) / 2) := by
  rw [logDerivative, sineSlope_eq hz, div_div_eq_mul_div, mul_div_assoc, mul_comm (cos _)]
  ring

private lemma logDerivative_diff : DifferentiableOn ℂ logDerivative strip := by
  have h1 : (1 : ℂ) ∈ strip := by norm_num [strip]
  have hs : DifferentiableOn ℂ sineSlope strip :=
    (Complex.differentiableOn_dslope (strip_open.mem_nhds h1)).2 (by fun_prop)
  intro z hz
  unfold logDerivative
  refine (differentiableWithinAt_const _).mul
    ((((by fun_prop : DifferentiableAt ℂ (fun w => cos (π * w)) z).differentiableWithinAt).div
      (hs z hz) (sineSlope_ne hz)).add
      ((((by fun_prop : DifferentiableAt ℂ (fun w => cos (π * w / 2)) z).differentiableWithinAt).div
        ((by fun_prop : DifferentiableAt ℂ (fun w => sin (π * w / 2)) z).differentiableWithinAt)
        (sin_half_pi_ne hz)).div_const _))

private lemma exists_logPrimitive :
    ∃ L : ℂ → ℂ, L 1 = 0 ∧ ∀ z ∈ strip, HasDerivAt L (logDerivative z) z := by
  obtain ⟨L, hL⟩ := strip_convex.exists_forall_hasDerivWithinAt logDerivative_diff
  refine ⟨fun z => L z - L 1, by simp, fun z hz => ?_⟩
  exact ((hL z hz).hasDerivAt (strip_open.mem_nhds hz)).sub_const _


private lemma logDerivative_conj {z : ℂ} (hz : z ∈ strip) :
    logDerivative (starRingEnd ℂ z) = starRingEnd ℂ (logDerivative z) := by
  by_cases h : z = 1
  · subst z
    have hd : HasDerivAt (fun z : ℂ => sin (π * z)) (-(π : ℂ)) 1 := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((π : ℂ) * 1)).comp 1
        ((hasDerivAt_id (1 : ℂ)).const_mul (π : ℂ))
    simp [logDerivative, sineSlope, hd.deriv, map_ofNat]
  · have hc : starRingEnd ℂ z ≠ 1 := by
      intro e
      apply h
      simpa using congrArg (starRingEnd ℂ) e
    rw [logDerivative_eq h, logDerivative_eq hc]
    simp only [map_mul, map_div₀, map_neg, map_add, map_sub, map_one, map_ofNat,
      Complex.conj_ofReal, ← Complex.sin_conj, ← Complex.cos_conj]

private lemma primitive_conj {L : ℂ → ℂ} (hL0 : L 1 = 0)
    (hL : ∀ z ∈ strip, HasDerivAt L (logDerivative z) z) {z : ℂ} (hz : z ∈ strip) :
    L (starRingEnd ℂ z) = starRingEnd ℂ (L z) := by
  let g : ℂ → ℂ := fun w => starRingEnd ℂ (L (starRingEnd ℂ w)) - L w
  have hd (w : ℂ) (hw : w ∈ strip) : HasDerivAt g 0 w := by
    have hc : starRingEnd ℂ w ∈ strip := by simpa [strip] using hw
    have h := (hL _ hc).conj_conj
    have hv : HasDerivAt (fun u => starRingEnd ℂ (L (starRingEnd ℂ u)))
        (logDerivative w) w := by
      change HasDerivAt (starRingEnd ℂ ∘ L ∘ starRingEnd ℂ)
        (starRingEnd ℂ (logDerivative (starRingEnd ℂ w))) (starRingEnd ℂ (starRingEnd ℂ w)) at h
      simpa [Function.comp_def, logDerivative_conj hw] using h
    exact (hv.sub (hL w hw)).congr_deriv (sub_self _)
  have eq := strip_open.is_const_of_deriv_eq_zero strip_convex.isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (show (1 : ℂ) ∈ strip by norm_num [strip])
  have h : starRingEnd ℂ (L (starRingEnd ℂ z)) = L z := by
    simpa [g, hL0, sub_eq_zero] using eq
  simpa using congrArg (starRingEnd ℂ) h

/-! ## Part 2. The shift identity -/

private lemma logDerivative_shift (t : ℝ) :
    let z := line (3 / 4) t
    (logDerivative (z + 1) - logDerivative z) * cos (π * z / 2) =
      (π : ℂ) / 2 * sin (π * z / 2) := by
  dsimp only
  set z := line (3 / 4) t with hz
  have hzre : z.re = 3 / 4 := by simp [hz]
  have hzne : z ≠ 1 := by intro e; simp [e] at hzre; norm_num at hzre
  have hz1ne : z + 1 ≠ 1 := by
    intro e
    have := congrArg Complex.re e
    norm_num [hzre] at this
  have hsin := sin_pi_ne (line_mem (by norm_num) (by norm_num) t) hzne
  have hsh := sin_half_pi_ne (line_mem (a := 3 / 4) (by norm_num) (by norm_num) t)
  change sin (π * z) ≠ 0 at hsin
  change sin (π * z / 2) ≠ 0 at hsh
  have hπ : (π : ℂ) * (z + 1) = π * z + π := by ring
  have hπ₂ : (π : ℂ) * (z + 1) / 2 = π * z / 2 + π / 2 := by ring
  have hdouble : sin (π * z) = 2 * sin (π * z / 2) * cos (π * z / 2) := by
    nth_rw 1 [show (π : ℂ) * z = 2 * (π * z / 2) by ring]
    rw [Complex.sin_two_mul]
  have hch : cos (π * z / 2) ≠ 0 := by
    intro e
    exact hsin (by simp [hdouble, e])
  have hc : cos (π * z) =
      cos (π * z / 2) ^ 2 - sin (π * z / 2) ^ 2 := by
    nth_rw 1 [show (π : ℂ) * z = (π * z / 2) + (π * z / 2) by ring]
    rw [Complex.cos_add]
    ring
  rw [logDerivative_eq hzne, logDerivative_eq hz1ne, hπ₂, hπ, Complex.sin_add_pi,
    Complex.cos_add_pi, Complex.sin_add_pi_div_two, Complex.cos_add_pi_div_two,
    neg_div_neg_eq, hc, hdouble]
  field_simp
  ring

private lemma hasDerivAt_line (a t : ℝ) : HasDerivAt (line a) I t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt
  change HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * I) I t
  simpa [line, one_mul] using (h.mul_const I).const_add (a : ℂ)

private lemma exists_shift_constant {L : ℂ → ℂ} (hL0 : L 1 = 0)
    (hL : ∀ z ∈ strip, HasDerivAt L (logDerivative z) z) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ,
      exp (L (line (7 / 4) t)) * cos (π * line (3 / 4) t / 2) =
        (c : ℂ) * exp (L (line (3 / 4) t)) := by
  let a : ℝ := 3 / 4
  let b : ℝ := 7 / 4
  let g : ℝ → ℂ := fun t => exp (L (line b t) - L (line a t)) * cos (π * line a t / 2)
  have hdiff (t : ℝ) : HasDerivAt g 0 t := by
    have ha := (hL _ (line_mem (a := a) (by norm_num [a]) (by norm_num [a]) t)).comp
      t (hasDerivAt_line a t)
    have hb := (hL _ (line_mem (a := b) (by norm_num [b]) (by norm_num [b]) t)).comp
      t (hasDerivAt_line b t)
    have hc := (Complex.hasDerivAt_cos (π * line a t / 2)).comp t
      (((hasDerivAt_line a t).const_mul (π : ℂ)).div_const 2)
    have hExp := (Complex.hasDerivAt_exp (L (line b t) - L (line a t))).comp t (hb.sub ha)
    have hprod := hExp.mul hc
    have hs := logDerivative_shift t
    change (logDerivative (line a t + 1) - logDerivative (line a t)) *
      cos (π * line a t / 2) = (π : ℂ) / 2 * sin (π * line a t / 2) at hs
    have he : line a t + 1 = line b t := by unfold line a b; push_cast; ring
    rw [he] at hs
    have hd : exp (L (line b t) - L (line a t)) *
          (logDerivative (line b t) * I - logDerivative (line a t) * I) *
          cos (π * line a t / 2) +
        exp (L (line b t) - L (line a t)) *
          (-sin (π * line a t / 2) * ((π : ℂ) * I / 2)) = 0 := by
      linear_combination exp (L (line b t) - L (line a t)) * I * hs
    exact hd ▸ hprod
  have hconst (t : ℝ) : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun t => (hdiff t).differentiableAt) (fun t => (hdiff t).deriv) t 0
  have ha0 : (a : ℂ) ∈ strip := by norm_num [a, strip]
  have hb0 : (b : ℂ) ∈ strip := by norm_num [b, strip]
  have hLa : (↑(L a).re : ℂ) = L a := by
    apply Complex.conj_eq_iff_re.mp
    simpa using (primitive_conj hL0 hL ha0).symm
  have hLb : (↑(L b).re : ℂ) = L b := by
    apply Complex.conj_eq_iff_re.mp
    simpa using (primitive_conj hL0 hL hb0).symm
  let c := Real.exp ((L b).re - (L a).re) * Real.cos (π * a / 2)
  have hc0 : g 0 = (c : ℂ) := by
    simp only [g, c, line_zero, ofReal_mul, ofReal_exp, ofReal_sub, hLb, hLa, ofReal_cos,
      ofReal_div, ofReal_ofNat]
  refine ⟨c, mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩), fun t => ?_⟩
  · have hp := Real.pi_pos
    dsimp [a]
    linarith
  · have hp := Real.pi_pos
    dsimp [a]
    linarith
  · have h := hconst t
    rw [hc0] at h
    change exp (L (line b t) - L (line a t)) * cos (π * line a t / 2) = _ at h
    rw [Complex.exp_sub] at h
    exact (div_eq_iff (Complex.exp_ne_zero _)).mp
      (by simpa only [div_mul_eq_mul_div, mul_comm (c : ℂ)] using h)


/-! ## Part 3. Uniform exponential decay -/

/-- Cotangent of `π * z` expressed as a ratio of complex exponentials. -/
private lemma cot_pi_eq_exp_ratio (z : ℂ) :
    cot (π * z) = (exp (2 * π * I * z) + 1) / (I * (1 - exp (2 * π * I * z))) := by
  have h0 : cot (π * z) =
      (exp (2 * I * (π * z)) + 1) / (I * (1 - exp (2 * I * (π * z)))) := by
    rw [Complex.cot, Complex.sin, Complex.cos]
    have h1 : exp (π * z * I) + exp (-(π * z) * I) =
        exp (-(π * z * I)) * (exp (2 * I * (π * z)) + 1) := by
      rw [mul_add, ← Complex.exp_add]
      ring_nf
    have h2 : exp (-(π * z) * I) - exp (π * z * I) =
        exp (-(π * z * I)) * (1 - exp (2 * I * (π * z))) := by
      ring_nf
      rw [mul_assoc, ← Complex.exp_add]
      ring_nf
    rw [h1, h2]
    field
  rw [h0]
  ring_nf

/-- The error in replacing cotangent by its limit in the upper half-plane. -/
private lemma cot_error {z : ℂ} (hz : Real.exp (-2 * π * z.im) ≤ 1 / 2) :
    ‖cot (π * z) + I‖ ≤ 4 * Real.exp (-2 * π * z.im) := by
  let q := exp (2 * π * I * z)
  have hq : ‖q‖ = Real.exp (-2 * π * z.im) := by
    dsimp only [q]
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hn : 1 / 2 ≤ ‖1 - q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one, hq] at h
    linarith
  have h0 : 1 - q ≠ 0 := by
    intro e
    simp only [e, norm_zero] at hn
    norm_num at hn
  have he : cot (π * z) + I = (2 * q) / (I * (1 - q)) := by
    rw [cot_pi_eq_exp_ratio]
    change (q + 1) / (I * (1 - q)) + I = (2 * q) / (I * (1 - q))
    field_simp [h0, I_ne_zero]
    linear_combination (1 - q) * I_mul_I
  rw [he, norm_div, norm_mul, norm_mul, norm_I, one_mul, norm_ofNat, hq]
  apply (div_le_iff₀ (by linarith : 0 < ‖1 - q‖)).2
  nlinarith [Real.exp_pos (-2 * π * z.im)]

private lemma logDerivative_error {a t : ℝ} (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4))
    (ht : 0 < t) (he : Real.exp (-π * t) ≤ 1 / 2) :
    ‖logDerivative (line a t) - (π : ℂ) / 2 * I * (line a t - 1 / 2)‖ ≤
      2 * π * (t + 2) * Real.exp (-π * t) := by
  let z := line a t
  have hz : z ≠ 1 := by intro h; have := congrArg Complex.im h; simp [z] at this; linarith
  have hqa : Real.exp (-2 * π * z.im) ≤ Real.exp (-π * t) := by
    rw [show z.im = t by simp [z]]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hqb : Real.exp (-2 * π * (z / 2).im) = Real.exp (-π * t) := by
    congr 1
    simp [z, Complex.div_ofNat_im]
    ring
  have ha' := cot_error (hqa.trans he)
  have hb' := cot_error (z := z / 2) (by rw [hqb]; exact he)
  have hzbound : ‖z - 1‖ ≤ t + 1 := by
    have h : z - 1 = ((a - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
      unfold z line
      push_cast
      ring
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht]
    have : |a - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    linarith
  change ‖logDerivative z - (π : ℂ) / 2 * I * (z - 1 / 2)‖ ≤ _
  rw [logDerivative_eq hz]
  have heq : -(π : ℂ) / 2 *
        ((z - 1) * (cos (π * z) / sin (π * z)) + cos (π * z / 2) / sin (π * z / 2) / 2) -
        (π : ℂ) / 2 * I * (z - 1 / 2) =
      -(π : ℂ) / 2 * ((z - 1) * (cot (π * z) + I) + (cot (π * (z / 2)) + I) / 2) := by
    rw [Complex.cot, Complex.cot, show (π : ℂ) * (z / 2) = π * z / 2 by ring]
    ring
  rw [heq, norm_mul, norm_div, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    norm_ofNat]
  calc
    _ ≤ π / 2 * (‖z - 1‖ * ‖cot (π * z) + I‖ + ‖cot (π * (z / 2)) + I‖ / 2) := by
      gcongr
      simpa [norm_mul, norm_div] using norm_add_le
        ((z - 1) * (cot (π * z) + I)) ((cot (π * (z / 2)) + I) / 2)
    _ ≤ π / 2 * ((t + 1) * (4 * Real.exp (-π * t)) + (4 * Real.exp (-π * t)) / 2) := by
      rw [hqb] at hb'
      gcongr
      exact ha'.trans (by gcongr)
    _ ≤ _ := by nlinarith [mul_pos Real.pi_pos (Real.exp_pos (-π * t))]

private lemma exists_decay {L : ℂ → ℂ} (hL0 : L 1 = 0)
    (hL : ∀ z ∈ strip, HasDerivAt L (logDerivative z) z) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (3 / 4 : ℝ) (7 / 4), ∀ t : ℝ,
      ‖exp (L (line a t))‖ ≤ C * Real.exp (-(π / 16) * |t|) := by
  have hp := Real.pi_pos
  have hExp : Tendsto (fun t : ℝ => Real.exp (-π * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hErr : Tendsto (fun t : ℝ => 2 * π * (t + 2) * Real.exp (-π * t)) atTop (𝓝 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 π hp
    have ht' : Tendsto (fun t : ℝ => t * Real.exp (-π * t)) atTop (𝓝 0) := by
      simpa [Real.rpow_one, neg_mul] using ht
    convert (ht'.add (hExp.const_mul 2)).const_mul (2 * π) using 1
    · ext t
      ring
    · simp
  obtain ⟨T, hT⟩ := eventually_atTop.1 <|
    (eventually_gt_atTop (0 : ℝ)).and
      ((hExp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (hErr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < π / 16))))
  have hT0 := (hT T le_rfl).1
  let k : ℝ := π / 16
  let g : ℝ → ℝ → ℝ := fun a t => (L (line a t)).re + k * t
  have hmem (a : ℝ) (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4)) (t : ℝ) :
      line a t ∈ strip := line_mem (by linarith [ha.1]) (by linarith [ha.2]) t
  have hd (a : ℝ) (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4)) (t : ℝ) :
      HasDerivAt (g a) ((logDerivative (line a t) * I).re + k) t := by
    have h := (hL _ (hmem a ha t)).comp t (hasDerivAt_line a t)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).add
      ((hasDerivAt_id t).const_mul k) |>.congr_deriv
      (by simp)
  have hanti (a : ℝ) (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4)) :
      AntitoneOn (g a) (Ici T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => (hd a ha t).continuousAt.continuousWithinAt)
      (fun t _ => (hd a ha t).differentiableAt.differentiableWithinAt)
    intro t ht
    have hTt : T ≤ t := (interior_subset ht : t ∈ Ici T)
    have ⟨ht, hqt, het⟩ := hT t hTt
    have herr := logDerivative_error ha ht hqt.le
    have hnorm : ‖(logDerivative (line a t) -
        (π : ℂ) / 2 * I * (line a t - 1 / 2)) * I‖ ≤ k := by
      simpa [norm_mul, k] using herr.trans het.le
    have hRe := (Complex.re_le_norm _).trans hnorm
    have he : (((π : ℂ) / 2 * I * (line a t - 1 / 2)) * I).re =
        -(π / 2) * (a - 1 / 2) := by
      have eq : (π : ℂ) / 2 * I * (line a t - 1 / 2) * I =
          -(π : ℂ) / 2 * (line a t - 1 / 2) := by
        linear_combination ((π : ℂ) / 2 * (line a t - 1 / 2)) * I_mul_I
      rw [eq]
      simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im, line]
    rw [sub_mul, sub_re, he] at hRe
    rw [(hd a ha t).deriv]
    dsimp [k] at hRe ⊢
    nlinarith [ha.1]
  let K := Icc (3 / 4 : ℝ) (7 / 4) ×ˢ Icc (0 : ℝ) T
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmap : MapsTo (fun p : ℝ × ℝ => line p.1 p.2) K strip :=
    fun p hp => hmem p.1 hp.1 p.2
  have hcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) K := by
    have hLc : ContinuousOn L strip :=
      fun z hz => (hL z hz).continuousAt.continuousWithinAt
    exact (continuous_re.comp_continuousOn
      (hLc.comp (by unfold line; fun_prop) hmap)).add (by fun_prop)
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hcont).bddAbove
  have hpos (a : ℝ) (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4)) (t : ℝ) (ht : 0 ≤ t) :
      g a t ≤ M := by
    by_cases h : t ≤ T
    · exact hM ⟨(a, t), ⟨ha, ht, h⟩, rfl⟩
    · exact (hanti a ha self_mem_Ici (le_of_not_ge h) (le_of_not_ge h)).trans
        (hM ⟨(a, T), ⟨ha, hT0.le, le_rfl⟩, rfl⟩)
  refine ⟨Real.exp M, Real.exp_pos _, fun a ha t => ?_⟩
  have hz : line a |t| = line a t ∨ line a |t| = starRingEnd ℂ (line a t) := by
    rcases le_or_gt 0 t with h | h
    · exact Or.inl (by rw [abs_of_nonneg h])
    · exact Or.inr (by apply Complex.ext <;> simp [line, abs_of_neg h])
  have hr : (L (line a |t|)).re = (L (line a t)).re := by
    rcases hz with e | e
    · rw [e]
    · rw [e, primitive_conj hL0 hL (hmem a ha t)]
      simp
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := hpos a ha |t| (abs_nonneg t)
  change (L (line a |t|)).re + k * |t| ≤ M at h
  rw [hr] at h
  change (L (line a t)).re ≤ M + -k * |t|
  linarith


private lemma decay_integrable : Integrable (fun t : ℝ => Real.exp (-(π / 16) * |t|)) := by
  have hk : 0 < π / 16 := by positivity
  have hp : IntegrableOn (fun t : ℝ => Real.exp (-(π / 16) * t)) (Ioi 0) := by
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) _
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-(π / 16) * |t|)) (Ioi 0) :=
    hp.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hn : IntegrableOn (fun t : ℝ => Real.exp ((π / 16) * t)) (Iic 0) :=
    integrableOn_exp_mul_Iic hk _
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-(π / 16) * |t|)) (Iic 0) :=
    hn.congr_fun (fun t ht => by rw [abs_of_nonpos ht]; ring_nf) measurableSet_Iic
  have hu := hneg.union hpos
  rw [Iic_union_Ioi] at hu
  exact integrableOn_univ.mp hu

/-- A uniform bound over the strip makes the horizontal sides disappear. -/
private lemma vertical_integral_eq {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G strip)
    {C : ℝ} (_ : 0 ≤ C)
    (hb : ∀ a ∈ Icc (3 / 4 : ℝ) (7 / 4), ∀ t : ℝ,
      ‖G (line a t)‖ ≤ C * Real.exp (-(π / 16) * |t|)) :
    (∫ t : ℝ, G (line (3 / 4) t)) = ∫ t : ℝ, G (line (7 / 4) t) := by
  let a : ℝ := 3 / 4
  let b : ℝ := 7 / 4
  have hI (s : ℝ) (hs : s ∈ Icc a b) : Integrable (fun t : ℝ => G (line s t)) := by
    apply (decay_integrable.const_mul C).mono'
    · dsimp only [a, b] at hs
      exact (hG.continuousOn.comp_continuous (by unfold line; fun_prop)
        (fun t => line_mem (by linarith [hs.1]) (by linarith [hs.2]) t)).aestronglyMeasurable
    · exact Eventually.of_forall (hb s hs)
  have hrect (t : ℝ) :
      ((∫ s : ℝ in a..b, G (line s (-t))) - ∫ s : ℝ in a..b, G (line s t)) +
        I * (∫ y : ℝ in -t..t, G (line b y)) -
        I * (∫ y : ℝ in -t..t, G (line a y)) = 0 := by
    have hab : a ≤ b := by norm_num [a, b]
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      (line a (-t)) (line b t) (hG.mono ?_)
    · simpa [line, smul_eq_mul] using h
    · intro z hz
      simp only [Complex.mem_reProdIm, line_re, uIcc_of_le hab] at hz
      dsimp only [a, b] at hz
      exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hH (s : ℝ) : ‖∫ p : ℝ in a..b, G (line p s)‖ ≤
      C * Real.exp (-(π / 16) * |s|) := by
    have hab : a ≤ b := by norm_num [a, b]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (fun p hp => hb p (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hp)) s)
    simpa [a, b, show |(7 / 4 : ℝ) - 3 / 4| = 1 by norm_num] using h
  have hlim (sgn : ℝ) (hs : |sgn| = 1) :
      Tendsto (fun t : ℝ => ∫ p : ℝ in a..b, G (line p (sgn * t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ => C * Real.exp (-(π / 16) * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa [abs_mul, hs, abs_of_nonneg ht] using hH (sgn * t)
    · have hk : -(π / 16) < 0 := by have := Real.pi_pos; linarith
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg hk)).const_mul C)
  have hL := intervalIntegral_tendsto_integral (hI a ⟨le_rfl, by norm_num [a, b]⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have hR := intervalIntegral_tendsto_integral (hI b ⟨by norm_num [a, b], le_rfl⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have h0 := ((hlim (-1) (by norm_num)).sub (hlim 1 (by norm_num))).add
    (hR.const_mul I) |>.sub (hL.const_mul I)
  simp only [neg_one_mul, one_mul, sub_self, zero_add] at h0
  have hzero : Tendsto (fun t : ℝ =>
      (((∫ s : ℝ in a..b, G (line s (-t))) - ∫ s : ℝ in a..b, G (line s t)) +
        I * (∫ y : ℝ in -t..t, G (line b y)) -
        I * (∫ y : ℝ in -t..t, G (line a y)))) atTop (𝓝 0) := by
    simp only [hrect]
    exact tendsto_const_nhds
  have he := tendsto_nhds_unique h0 hzero
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp he).symm

private def wave (F : ℂ → ℂ) (a u : ℝ) : ℂ :=
  ∫ t : ℝ, exp (-(line a t) * (u : ℂ)) * F (line a t)

private lemma wave_bound {F : ℂ → ℂ} {a u : ℝ} :
    ‖wave F a u‖ ≤ Real.exp (-a * u) * ∫ t : ℝ, ‖F (line a t)‖ := by
  unfold wave
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul, Complex.norm_exp, Complex.mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, neg_re, line_re]
  rw [integral_const_mul]

private lemma wave_eq {L : ℂ → ℂ} (hL : ∀ z ∈ strip, HasDerivAt L (logDerivative z) z)
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ a ∈ Icc (3 / 4 : ℝ) (7 / 4), ∀ t : ℝ,
      ‖exp (L (line a t))‖ ≤ C * Real.exp (-(π / 16) * |t|)) (u : ℝ) :
    wave (exp ∘ L) (3 / 4) u = wave (exp ∘ L) (7 / 4) u := by
  let G : ℂ → ℂ := fun z => exp (-z * (u : ℂ)) * exp (L z)
  have hd : DifferentiableOn ℂ G strip := by
    intro z hz
    exact ((by fun_prop : DifferentiableAt ℂ (fun w => exp (-w * (u : ℂ))) z).mul
      (Complex.differentiableAt_exp.comp z (hL z hz).differentiableAt)).differentiableWithinAt
  apply vertical_integral_eq hd (C := Real.exp (2 * |u|) * C) (by positivity)
  intro a ha t
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have ha2 : a ≤ 2 := by linarith [ha.2]
  have hu : -a * u ≤ 2 * |u| := by
    calc
      -a * u ≤ a * |u| := by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs u) ha0
      _ ≤ _ := mul_le_mul_of_nonneg_right ha2 (abs_nonneg u)
  have hG : ‖G (line a t)‖ = Real.exp (-a * u) * ‖exp (L (line a t))‖ := by
    simp [G, Complex.norm_exp, Complex.mul_re]
  rw [hG, mul_assoc]
  exact mul_le_mul ((Real.exp_le_exp).2 hu) (hb a ha t) (norm_nonneg _) (by positivity)


private lemma beta_halfline {w : ℂ} (hw : 0 < w.re) (hw' : w.re < 1) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (w - 1) / (1 + (y : ℂ))) =
      (π : ℂ) / sin (π * w) := by
  let m : ℝ → ℝ := fun y => y / (1 + y)
  let g : ℝ → ℂ := fun v => (v : ℂ) ^ (w - 1) * (1 - (v : ℂ)) ^ (-w)
  have hm : m '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 < y at hy
      exact ⟨div_pos hy (by positivity), (div_lt_one (by positivity : 0 < 1 + y)).2 (by linarith)⟩
    · intro hx
      have hx0 : 0 < x := hx.1
      have hx1 : x < 1 := hx.2
      refine ⟨x / (1 - x), div_pos hx0 (by linarith), ?_⟩
      dsimp [m]
      have hn : 1 - x ≠ 0 := by linarith
      rw [show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring]
      field_simp
  have hminj : InjOn m (Ioi 0) := by
    intro x hx y hy h
    change 0 < x at hx
    change 0 < y at hy
    have he := (div_eq_div_iff (by positivity : 1 + x ≠ 0) (by positivity : 1 + y ≠ 0)).mp h
    linarith
  have hmd (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt m ((1 + y) ^ (-2 : ℤ)) (Ioi 0) y := by
    change 0 < y at hy
    have h := (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) (by positivity : 1 + y ≠ 0)
    exact (h.congr_deriv (by
      simp only [id, zpow_neg, zpow_ofNat]
      field_simp
      ring)).hasDerivWithinAt
  have hint := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hmd hminj g
  rw [hm] at hint
  have hleft : (∫ v in Ioo (0 : ℝ) 1, g v) = betaIntegral w (1 - w) := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, ←
      setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
    simp [g, show 1 - w - 1 = -w by ring]
  have hright : (∫ y in Ioi (0 : ℝ), |(1 + y) ^ (-2 : ℤ)| • g (m y)) =
      ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (w - 1) / (1 + (y : ℂ)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [g, m]
    change 0 < y at hy
    have hp : 0 < 1 + y := by positivity
    have he : 1 - y / (1 + y) = 1 / (1 + y) := by field_simp; ring
    have H : (1 + (y : ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
    have hsum : (↑(1 + y) : ℂ) = 1 + (y : ℂ) := by push_cast; rfl
    have hexp : -(w - 1) + w = 1 := by ring
    rw [abs_of_nonneg (zpow_nonneg hp.le _),
      show (1 : ℂ) - ↑(y / (1 + y)) = ↑(1 - y / (1 + y)) by push_cast; rfl,
      he, ofReal_div, ofReal_div,
      ← hsum, div_cpow_ofReal_nonneg hy.le hp.le, div_cpow_ofReal_nonneg zero_le_one hp.le,
      ofReal_one, one_cpow, real_smul, zpow_neg, zpow_ofNat, ofReal_inv, ofReal_pow]
    rw [div_eq_mul_inv ((y : ℂ) ^ (w - 1)), div_eq_mul_inv (1 : ℂ), one_mul,
      ← cpow_neg, ← cpow_neg, ← inv_pow, neg_neg w]
    calc
      _ = (↑(1 + y) : ℂ)⁻¹ ^ 2 *
          ((y : ℂ) ^ (w - 1) * ((↑(1 + y) : ℂ) ^ (-(w - 1)) *
            (↑(1 + y) : ℂ) ^ w)) := by ring
      _ = _ := by
        rw [← cpow_add _ _ (by simpa [hsum] using H), hexp, cpow_one, hsum]
        field_simp
  rw [hleft, hright] at hint
  rw [← hint, ← Complex.Gamma_mul_Gamma_one_sub]
  symm
  simpa using Complex.Gamma_mul_Gamma_eq_betaIntegral hw
    (show 0 < (1 - w).re by simpa using hw')

private lemma quadratic_integral {z : ℂ} (hz : -1 < z.re) (hz' : z.re < 1) :
    (∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (-z) / (1 + (y : ℂ) ^ 2)) =
      (π : ℂ) / (2 * cos (π * z / 2)) := by
  let w : ℂ := (1 - z) / 2
  have hwre : w.re = (1 - z.re) / 2 := by simp [w, Complex.div_ofNat_re]
  have hb := beta_halfline (w := w) (by rw [hwre]; linarith) (by rw [hwre]; linarith)
  have hs : sin (π * w) = cos (π * z / 2) := by
    rw [show (π : ℂ) * w = π / 2 - π * z / 2 by unfold w; ring, sin_pi_div_two_sub]
  rw [hs] at hb
  have hcv := integral_comp_rpow_Ioi_of_pos
    (g := fun y => (y : ℂ) ^ (w - 1) / (1 + (y : ℂ))) (by norm_num : (0 : ℝ) < 2)
  have hInt : (∫ x in Ioi (0 : ℝ), (2 * x ^ ((2 : ℝ) - 1)) •
        (((x ^ (2 : ℝ) : ℝ) : ℂ) ^ (w - 1) / (1 + ((x ^ (2 : ℝ) : ℝ) : ℂ)))) =
      2 * ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (-z) / (1 + (y : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
      real_smul, ofReal_mul, ofReal_ofNat, ofReal_pow]
    have hk : ((x : ℂ) ^ (2 : ℕ)) ^ (w - 1) = (x : ℂ) ^ ((2 : ℂ) * (w - 1)) := by
      rw [← ofReal_pow, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero 2 hx.ne')),
        cpow_def_of_ne_zero hx0, ← ofReal_log (pow_nonneg hx.le 2), ← ofReal_log hx.le,
        Real.log_pow]
      push_cast
      ring_nf
    have hxpow : (x : ℂ) * (x : ℂ) ^ ((2 : ℂ) * (w - 1)) = (x : ℂ) ^ (-z) := by
      nth_rw 1 [← cpow_one (x : ℂ)]
      rw [← cpow_add _ _ hx0]
      congr 1; unfold w; ring
    rw [hk, mul_assoc, ← mul_div_assoc, hxpow]
  rw [hInt, hb] at hcv
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  rw [hcv, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]


private lemma kernel_bound_integrable :
    IntegrableOn (fun y : ℝ => y ^ (-(3 / 4) : ℝ) / (1 + y ^ 2)) (Ioi 0) := by
  have hcont : ContinuousOn (fun y : ℝ => y ^ (-(3 / 4) : ℝ) / (1 + y ^ 2)) (Ioi 0) :=
    (continuousOn_id.rpow_const (fun _ hy => Or.inl (ne_of_gt hy))).div
      (by fun_prop) (fun _ _ => by positivity)
  have hsmall : IntegrableOn (fun y : ℝ => y ^ (-(3 / 4) : ℝ)) (Ioc 0 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
      (s := (-(3 / 4) : ℝ)) zero_lt_one).2 (by norm_num)
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact h
  have hbig := integrableOn_Ioi_rpow_of_lt (a := (-(11 / 4) : ℝ))
    (by norm_num) (c := 1) zero_lt_one
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  refine IntegrableOn.union (hsmall.mono' ?_ ?_) (hbig.mono' ?_ ?_)
  · exact (hcont.mono (fun _ hy => hy.1)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hy.1.le _) (by positivity))]
    exact div_le_self (Real.rpow_nonneg hy.1.le _) (by nlinarith [sq_nonneg y])
  · exact (hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hy0.le _) (by positivity))]
    calc
      _ ≤ y ^ (-(3 / 4) : ℝ) / y ^ 2 := by
        gcongr
        linarith
      _ = y ^ (-(11 / 4) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hy0]
        norm_num

private lemma exp_log_eq_cpow {x : ℝ} (hx : 0 < x) (z : ℂ) :
    exp (-z * (Real.log x : ℂ)) = (x : ℂ) ^ (-z) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
    mul_comm]

private lemma wave_fourier {F : ℂ → ℂ} (a u : ℝ) :
    wave F a u = (Real.exp (-a * u) : ℂ) *
      𝓕 (fun t : ℝ => F (line a t)) (u / (2 * π)) := by
  rw [wave, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  congr 1
  ext t
  rw [smul_eq_mul, ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold line
  push_cast
  field_simp
  ring

private lemma kernel_wave {F : ℂ → ℂ} {c x : ℝ} (hx : 0 < x) (hc : c ≠ 0)
    (hF : Continuous (fun t : ℝ => F (line (3 / 4) t)))
    (hFi : Integrable (fun t : ℝ => F (line (3 / 4) t)))
    (hshift : ∀ t : ℝ, F (line (7 / 4) t) * cos (π * line (3 / 4) t / 2) =
      (c : ℂ) * F (line (3 / 4) t)) :
    (∫ y in Ioi (0 : ℝ), wave F (3 / 4) (Real.log y) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) =
      (π : ℂ) / 2 * (c : ℂ)⁻¹ * wave F (7 / 4) (Real.log x) := by
  let z : ℝ → ℂ := line (3 / 4)
  let m : ℝ → ℝ → ℂ := fun y t =>
    exp (-(z t) * (Real.log (x * y) : ℂ)) * F (z t) / (1 + (y : ℂ) ^ 2)
  have hmnorm (y t : ℝ) (hy : 0 < y) :
      ‖m y t‖ = x ^ (-(3 / 4) : ℝ) * (y ^ (-(3 / 4) : ℝ) / (1 + y ^ 2)) * ‖F (z t)‖ := by
    dsimp only [m]
    rw [exp_log_eq_cpow (mul_pos hx hy), norm_div, norm_mul,
      norm_cpow_eq_rpow_re_of_pos (mul_pos hx hy), neg_re, show (z t).re = 3 / 4 by simp [z],
      Real.mul_rpow hx.le hy.le, ← ofReal_pow, ← ofReal_one, ← ofReal_add, norm_real,
      Real.norm_of_nonneg (by positivity)]
    ring
  have hprod : Integrable (fun p : ℝ × ℝ => m p.1 p.2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    have hB : Integrable (fun y : ℝ => x ^ (-(3 / 4) : ℝ) *
        (y ^ (-(3 / 4) : ℝ) / (1 + y ^ 2))) (volume.restrict (Ioi 0)) :=
      kernel_bound_integrable.const_mul _
    have hprod := hB.mul_prod hFi.norm
    apply hprod.mono'
    · have hm1 : Measurable (fun p : ℝ × ℝ =>
          exp (-(z p.2) * (Real.log (x * p.1) : ℂ)) / (1 + (p.1 : ℂ) ^ 2)) := by
        unfold z line; fun_prop
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => F (z p.2))
          ((volume.restrict (Ioi 0)).prod volume) :=
        hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (hm1.aestronglyMeasurable.mul hm2).congr
        (Eventually.of_forall fun p => by simp [m, div_eq_mul_inv]; ring)
    · have hpos : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioi (0 : ℝ))).prod volume, 0 < p.1 := by
        exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hpos] with p hp
      exact (hmnorm p.1 p.2 hp).le
  have hcomp : (∫ y in Ioi (0 : ℝ), wave F (3 / 4) (Real.log y) /
      ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) =
      (x : ℂ)⁻¹ * ∫ y in Ioi (0 : ℝ), ∫ t : ℝ, m y t := by
    let g : ℝ → ℂ := fun y => wave F (3 / 4) (Real.log y) /
      ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)
    have h := integral_comp_mul_left_Ioi g 0 hx
    rw [mul_zero, real_smul, ofReal_inv] at h
    apply mul_left_cancel₀ (inv_ne_zero (ofReal_ne_zero.mpr hx.ne'))
    change (x : ℂ)⁻¹ * (∫ y in Ioi (0 : ℝ), g y) = _
    rw [← h, ← mul_assoc, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only [m]
    rw [integral_div]
    dsimp only [g]
    have H : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    have H' : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by
      rw [← ofReal_pow, ← ofReal_one, ← ofReal_add]
      exact ofReal_ne_zero.mpr (by positivity)
    change wave F (3 / 4) (Real.log (x * y)) / _ = _
    push_cast
    change wave F (3 / 4) (Real.log (x * y)) / _ =
      ((x : ℂ)⁻¹ * (x : ℂ)⁻¹) * (wave F (3 / 4) (Real.log (x * y)) / _)
    field_simp
  rw [hcomp, integral_integral_swap hprod]
  unfold wave
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have hcos : cos (π * z t / 2) ≠ 0 := by
    intro h
    apply sin_pi_ne (line_mem (by norm_num) (by norm_num) t)
      (show line (3 / 4) t ≠ 1 by intro e; have := congrArg Complex.re e; norm_num at this)
    rw [show (π : ℂ) * line (3 / 4) t = 2 * (π * z t / 2) by unfold z; ring,
      Complex.sin_two_mul, h, mul_zero]
  have hq := quadratic_integral (z := z t) (by norm_num [z]) (by norm_num [z])
  have heval : (∫ y in Ioi (0 : ℝ), m y t) =
      (exp (-z t * (Real.log x : ℂ)) * F (z t)) * ((π : ℂ) / (2 * cos (π * z t / 2))) := by
    rw [← hq, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change 0 < y at hy
    dsimp only [m]
    rw [Real.log_mul hx.ne' hy.ne', ofReal_add, mul_add, Complex.exp_add,
      ← exp_log_eq_cpow hy]
    ring
  rw [heval]
  have hexp : (x : ℂ)⁻¹ * exp (-z t * (Real.log x : ℂ)) =
      exp (-line (7 / 4) t * (Real.log x : ℂ)) := by
    rw [exp_log_eq_cpow hx, exp_log_eq_cpow hx, ← cpow_neg_one,
      ← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
    congr 1
    unfold z line
    push_cast
    ring
  have hshift' := hshift t
  change F (line (7 / 4) t) * cos (π * z t / 2) = _ at hshift'
  rw [show (x : ℂ)⁻¹ * ((exp (-z t * (Real.log x : ℂ)) * F (z t)) *
      ((π : ℂ) / (2 * cos (π * z t / 2)))) =
    ((x : ℂ)⁻¹ * exp (-z t * (Real.log x : ℂ))) *
      (F (z t) * ((π : ℂ) / (2 * cos (π * z t / 2)))) by ring, hexp]
  have hcn : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  rw [mul_left_comm ((π : ℂ) / 2 * (c : ℂ)⁻¹)]
  congr 1
  dsimp only [z] at hcos hshift' ⊢
  field_simp [hcos, hcn]
  rw [mul_comm (cos _), hshift', mul_comm]


private lemma wave_eigenfunction :
    ∃ c : ℝ, 0 < c ∧ ∃ f : ℝ → ℂ, ContinuousOn f (Ioi 0) ∧
      IntegrableOn f (Ioi 0) ∧ (∃ x : ℝ, 0 < x ∧ f x ≠ 0) ∧
      ∀ x : ℝ, 0 < x → (∫ y in Ioi (0 : ℝ), f y / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) =
        (π : ℂ) / 2 * (c : ℂ)⁻¹ * f x := by
  obtain ⟨L, hL0, hL⟩ := exists_logPrimitive
  obtain ⟨c, hc, hshift⟩ := exists_shift_constant hL0 hL
  obtain ⟨C, hC, hb⟩ := exists_decay hL0 hL
  let F : ℂ → ℂ := exp ∘ L
  let f : ℝ → ℂ := fun x => wave F (3 / 4) (Real.log x)
  have hFcont (a : ℝ) (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4)) :
      Continuous (fun t : ℝ => F (line a t)) := by
    have hLc : ContinuousOn L strip :=
      fun z hz => (hL z hz).continuousAt.continuousWithinAt
    exact continuous_exp.comp (hLc.comp_continuous (by unfold line; fun_prop)
      (fun t => line_mem (by linarith [ha.1]) (by linarith [ha.2]) t))
  have hFi (a : ℝ) (ha : a ∈ Icc (3 / 4 : ℝ) (7 / 4)) :
      Integrable (fun t : ℝ => F (line a t)) :=
    (decay_integrable.const_mul C).mono' (hFcont a ha).aestronglyMeasurable
      (Eventually.of_forall (hb a ha))
  have ha : (3 / 4 : ℝ) ∈ Icc (3 / 4 : ℝ) (7 / 4) := by constructor <;> norm_num
  have hb' : (7 / 4 : ℝ) ∈ Icc (3 / 4 : ℝ) (7 / 4) := by constructor <;> norm_num
  let m : ℝ → ℂ := fun t => F (line (3 / 4) t)
  have hmc : Continuous m := hFcont _ ha
  have hmi : Integrable m := hFi _ ha
  have hwave : Continuous (wave F (3 / 4)) := by
    have hweq : wave F (3 / 4) =
        fun u => (Real.exp (-(3 / 4) * u) : ℂ) * 𝓕 m (u / (2 * π)) :=
      funext (wave_fourier (3 / 4))
    rw [hweq]
    exact (by fun_prop : Continuous (fun u : ℝ => (Real.exp (-(3 / 4) * u) : ℂ))).mul
      ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hmi).comp (by fun_prop))
  have hfC : ContinuousOn f (Ioi 0) := hwave.comp_continuousOn <|
    fun x hx => (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt
  let M : ℝ → ℝ := fun a => ∫ t : ℝ, ‖F (line a t)‖
  have hbound (x : ℝ) (hx : 0 < x) {a : ℝ} (he : f x = wave F a (Real.log x)) :
      ‖f x‖ ≤ M a * x ^ (-a) := by
    rw [he, mul_comm, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
    exact wave_bound
  have hfb (x : ℝ) (hx : 0 < x) : f x = wave F (7 / 4) (Real.log x) :=
    wave_eq hL hC hb _
  have hfs (x : ℝ) : f x = wave F (3 / 4) (Real.log x) := rfl
  have hfI : IntegrableOn f (Ioi 0) := by
    have hsmall : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) := by
      have h := (intervalIntegral.integrableOn_Ioo_rpow_iff
        (s := (-(3 / 4) : ℝ)) zero_lt_one).2 (by norm_num)
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact h
    have hlarge := integrableOn_Ioi_rpow_of_lt (a := (-(7 / 4) : ℝ))
      (by norm_num) (c := 1) zero_lt_one
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
    refine IntegrableOn.union ((hsmall.const_mul (M (3 / 4))).mono' ?_ ?_)
      ((hlarge.const_mul (M (7 / 4))).mono' ?_ ?_)
    · exact (hfC.mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hbound x hx.1 (hfs x)
    · exact (hfC.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      exact hbound x hx0 (hfb x hx0)
  have hfnz : ∃ x > 0, f x ≠ 0 := by
    by_contra! h
    have hzero : 𝓕 m = 0 := by
      funext u
      let v : ℝ := (2 * π) * u
      have hv : v / (2 * π) = u := by
        dsimp [v]
        field_simp [Real.pi_ne_zero]
      have hh := h (Real.exp v) (Real.exp_pos _)
      change wave F (3 / 4) (Real.log (Real.exp v)) = 0 at hh
      rw [Real.log_exp, wave_fourier, hv, mul_eq_zero] at hh
      exact hh.resolve_left (ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    have hFourierI : Integrable (𝓕 m) := by rw [hzero]; exact integrable_zero _ _ _
    have hh := hmi.fourierInv_fourier_eq hFourierI (v := 0) hmc.continuousAt
    rw [hzero] at hh
    have hz : m 0 = 0 := by simpa [Real.fourierInv_eq] using hh.symm
    exact Complex.exp_ne_zero _ hz
  refine ⟨c, hc, f, hfC, hfI, hfnz, fun x hx => ?_⟩
  rw [kernel_wave hx hc.ne' (hFcont _ ha) (hFi _ ha) hshift, ← hfb x hx]

private lemma exists_base :
    ∃ l : ℝ, 0 < l ∧ ∃ f : ℝ → ℝ,
      ContinuousOn f (Ioi 0) ∧ IntegrableOn f (Ioi 0) ∧
      (∃ x > 0, f x ≠ 0) ∧
      ∀ x > 0, l * f x =
        (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2) := by
  obtain ⟨c, hc, g, hgc, hgi, ⟨x₀, hx₀, hgz⟩, hg⟩ := wave_eigenfunction
  let d := starRingEnd ℂ (g x₀)
  let f : ℝ → ℝ := fun x => (d * g x).re
  refine ⟨(4 * c)⁻¹, by positivity, f, continuous_re.comp_continuousOn (continuousOn_const.mul hgc),
    reCLM.integrable_comp (hgi.const_mul d), ⟨x₀, hx₀, ?_⟩, fun x hx => ?_⟩
  · change (starRingEnd ℂ (g x₀) * g x₀).re ≠ 0
    rw [← Complex.normSq_eq_conj_mul_self, ofReal_re, ne_eq, Complex.normSq_eq_zero]
    exact hgz
  · have he : (∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2)) =
        (d * (∫ y in Ioi (0 : ℝ), g y / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2))).re := by
      rw [← integral_const_mul]
      have hi : IntegrableOn (fun y : ℝ => d * (g y / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2))) (Ioi 0) := by
        apply Integrable.const_mul
        apply (hgi.norm.div_const (x ^ 2)).mono'
        · exact ((hgc.div (by fun_prop) (fun y hy => by
              rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add]
              exact ofReal_ne_zero.mpr (by positivity))).aestronglyMeasurable measurableSet_Ioi)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
          rw [norm_div, ← ofReal_pow, ← ofReal_pow, ← ofReal_add, norm_real,
            Real.norm_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (le_add_of_nonneg_right (sq_nonneg y))
      have hre := integral_re hi
      simp only [RCLike.re_to_complex] at hre
      rw [← hre]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change _ = (d * (g y / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2))).re
      rw [← mul_div_assoc, ← ofReal_pow, ← ofReal_pow, ← ofReal_add, Complex.div_ofReal_re]
    rw [he, hg x hx]
    rw [← mul_assoc, mul_comm d, mul_assoc]
    rw [show (π : ℂ) / 2 * (c : ℂ)⁻¹ = ((π / 2 * c⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.re_ofReal_mul]
    change (4 * c)⁻¹ * f x = (2 * π)⁻¹ * (π / 2 * c⁻¹ * f x)
    field_simp [hc.ne', Real.pi_ne_zero]
    ring

/-- Every positive number is an eigenvalue after a positive dilation. -/
private theorem eigenfunction_exists :
    ∀ lam : ℝ, 0 < lam →
      ∃ f : ℝ → ℝ,
        ContinuousOn f (Ioi 0) ∧ IntegrableOn f (Ioi 0) ∧
        (∃ x > 0, f x ≠ 0) ∧
        ∀ x > 0, lam * f x =
          (2 * Real.pi)⁻¹ * ∫ y in Ioi (0 : ℝ), f y / (x ^ 2 + y ^ 2) := by
  intro lam hlam
  obtain ⟨l, hl, f, hfc, hfi, ⟨x₀, hx₀, hfn⟩, hf⟩ := exists_base
  let a := lam / l
  have ha : 0 < a := div_pos hlam hl
  have hal : a * l = lam := div_mul_cancel₀ _ hl.ne'
  let g : ℝ → ℝ := fun x => f (a * x)
  refine ⟨g, hfc.comp (by fun_prop : Continuous fun x : ℝ => a * x).continuousOn
      (fun x hx => mul_pos ha hx),
    ?_, ⟨x₀ / a, div_pos hx₀ ha, ?_⟩, fun x hx => ?_⟩
  · exact (integrableOn_Ioi_comp_mul_left_iff f 0 ha).2 (by simpa using hfi)
  · simpa [g, mul_div_cancel₀ _ ha.ne', mul_comm] using hfn
  · have he : (∫ y in Ioi (0 : ℝ), g y / (x ^ 2 + y ^ 2)) =
        a * ∫ y in Ioi (0 : ℝ), f y / ((a * x) ^ 2 + y ^ 2) := by
      let H : ℝ → ℝ := fun y => f y / ((a * x) ^ 2 + y ^ 2)
      have hh := integral_comp_mul_left_Ioi' H 0 ha
      rw [mul_zero, smul_eq_mul] at hh
      change _ = a * ∫ y in Ioi (0 : ℝ), H y
      rw [← hh, ← mul_assoc, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      change g y / (x ^ 2 + y ^ 2) = (a * a) * H (a * y)
      have hs : x ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hs' : (a * x) ^ 2 + (a * y) ^ 2 ≠ 0 := by positivity
      unfold g H
      field_simp
    rw [he]
    change lam * f (a * x) = _
    calc
      _ = a * (l * f (a * x)) := by rw [← hal]; ring
      _ = _ := by rw [hf _ (mul_pos ha hx)]; ring

end MO453889Proof

theorem OMA.solution : type_of% @OMA.S_mo_453889.main :=
  MO453889Proof.eigenfunction_exists

