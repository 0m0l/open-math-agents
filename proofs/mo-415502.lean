import OMAStatements.S_mo_415502
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fourier singularities, positive-time tails, and parameter recovery

Source: https://mathoverflow.net/questions/415502
Credit: @samuelmichelich
Agent: codex
Model: gpt-6.2-astra

Narrow continuous spikes preserve all polar parts but destroy every nonzero
exponential-power profile. A null-set modification even preserves the whole
transform. For continuous integrable signals a shrinking smooth Fourier test
characterizes the full error estimate. A fixed translated test recovers the
rates and complex amplitude when the leading tail exists. For positive decay
rates, differentiating the bilateral transform inside its strip gives a second
recovery using the boundary singularity.

The gamma evaluation uses Mathlib's positive-real integral and the complex
identity theorem. The spectral tests use Mathlib's Fourier pairing and normalized
bump convolution. Time and angular frequency use the sign in the source.
-/

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace MO415502Bumps

noncomputable def width (n : ℕ) : ℝ := Real.exp (-((n:ℝ)^2))/4
noncomputable def height (n : ℕ) : ℝ := Real.exp ((n:ℝ)*(-1/2))
noncomputable def bump (n : ℕ) (t : ℝ) : ℝ :=
  height n * max 0 (1 - |t-(n:ℝ)|/width n)
noncomputable def h (t : ℝ) : ℝ := ∑' n : ℕ, bump n t

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
private theorem width_le (n : ℕ) : width n ≤ 1/4 := by
  unfold width
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (n:ℝ)))
  linarith
private theorem height_nonneg (n : ℕ) : 0 ≤ height n := (Real.exp_pos _).le
private theorem sum_height : Summable height := Real.summable_exp_nat_mul_iff.mpr (by norm_num)
private theorem bump_nonneg (n : ℕ) (t : ℝ) : 0 ≤ bump n t :=
  mul_nonneg (height_nonneg _) (le_max_left _ _)
private theorem bump_le (n : ℕ) (t : ℝ) : bump n t ≤ height n := by
  have hb : max 0 (1-|t-(n:ℝ)|/width n) ≤ (1:ℝ) :=
    max_le (by norm_num) (sub_le_self _ (div_nonneg (abs_nonneg _) (width_pos _).le))
  simpa only [bump,mul_one] using mul_le_mul_of_nonneg_left hb (height_nonneg n)

private theorem bump_zero (n : ℕ) {t : ℝ} (ht : width n ≤ |t-(n:ℝ)|) : bump n t = 0 := by
  have hratio : 1 ≤ |t-(n:ℝ)| / width n := (one_le_div (width_pos _)).mpr ht
  simp [bump,max_eq_left (sub_nonpos.mpr hratio)]

theorem continuous_h : Continuous h := by
  apply continuous_tsum (u := height)
  · intro n
    unfold bump
    fun_prop
  · exact sum_height
  · intro n t
    simpa only [Real.norm_of_nonneg (bump_nonneg _ _)] using bump_le n t

theorem h_nonneg (t : ℝ) : 0 ≤ h t := tsum_nonneg fun n => bump_nonneg n t
private theorem h_bound (t : ℝ) : h t ≤ ∑' n, height n :=
  (sum_height.of_norm_bounded (fun n => by
    simpa only [Real.norm_of_nonneg (bump_nonneg _ _)] using bump_le n t)).tsum_le_tsum
      (fun n => bump_le n t) sum_height

theorem h_nat (n : ℕ) : h (n:ℝ) = height n := by
  change (∑' j : ℕ, bump j (n:ℝ)) = height n
  rw [tsum_eq_single n]
  · simp [bump]
  · intro j hj
    apply bump_zero
    refine (width_le j).trans ?_
    rcases lt_or_gt_of_ne hj with hj | hj
    · have gap : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-j)]
      linarith
    · have gap : (n:ℝ)+1 ≤ j := by exact_mod_cast hj
      rw [abs_of_nonpos (by linarith : (n:ℝ)-j ≤ 0)]
      linarith

theorem h_half_nat (n : ℕ) : h ((n:ℝ)+1/2) = 0 := by
  change (∑' j : ℕ, bump j ((n:ℝ)+1/2)) = 0
  refine (tsum_congr fun j => ?_).trans (show (∑' _ : ℕ, (0:ℝ)) = 0 from tsum_zero)
  apply bump_zero
  refine (width_le j).trans ?_
  rcases le_or_gt j n with hj | hj
  · have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
    rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)+1/2-j)]
    linarith
  · have gap : (n:ℝ)+1 ≤ j := by exact_mod_cast hj
    rw [abs_of_nonpos (by linarith : (n:ℝ)+1/2-j ≤ 0)]
    linarith

theorem nat_scaled (n : ℕ) : Real.exp n * h (n:ℝ) = Real.exp ((n:ℝ)/2) := by
  rw [h_nat,height,← Real.exp_add]
  congr 1
  ring

theorem integrable_weighted (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun t : ℝ => Real.exp (A*|t|) * h t) := by
  let F (t : ℝ) := Real.exp (A*|t|)*h t
  let K := ∑' n : ℕ, height n
  let s (n : ℕ) := Icc ((n:ℝ)-width n) ((n:ℝ)+width n)
  have hK : 0 ≤ K := tsum_nonneg height_nonneg
  have hF : Continuous F := (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul continuous_h
  have hFi (n : ℕ) : IntegrableOn F (s n) := hF.integrableOn_Icc
  have hsm (n : ℕ) : MeasurableSet (s n) := measurableSet_Icc
  have hcon (n : ℕ) (x : ℝ) (hx : x ∈ s n) : ‖F x‖ ≤ Real.exp (A*((n:ℝ)+1))*K := by
    have hw := width_le n
    change (n:ℝ)-width n ≤ x ∧ x ≤ (n:ℝ)+width n at hx
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have hxm : |x| ≤ (n:ℝ)+1 := by
      apply abs_le.mpr
      exact ⟨by linarith only [hn,hw,hx.1], by linarith only [hw,hx.2]⟩
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (h_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxm hA)) (h_bound x)
      (h_nonneg x) (Real.exp_pos _).le
  let C := Real.exp (A+(A+1)^2)*K
  have hmass (n : ℕ) : (∫ x in s n, ‖F x‖) ≤ C * Real.exp (-(n:ℝ)) := by
    have hab : (n:ℝ)-width n ≤ n+width n := by linarith [width_pos n]
    calc
      _ ≤ ∫ _x in s n, Real.exp (A*((n:ℝ)+1))*K :=
        setIntegral_mono_on (hFi n).norm (continuous_const.integrableOn_Icc)
          (hsm n) (hcon n)
      _ = (2*width n)*(Real.exp (A*((n:ℝ)+1))*K) := by
        rw [setIntegral_const,smul_eq_mul]
        dsimp only [s]
        rw [Real.volume_real_Icc_of_le hab]
        ring
      _ ≤ C * Real.exp (-(n:ℝ)) := by
        have he : Real.exp (-((n:ℝ)^2) + A*((n:ℝ)+1)) ≤ Real.exp ((A+(A+1)^2) + -(n:ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg ((n:ℝ)-(A+1)/2),sq_nonneg (A+1)])
        rw [Real.exp_add (-((n:ℝ)^2)) (A*((n:ℝ)+1)),Real.exp_add (A+(A+1)^2) (-(n:ℝ))] at he
        dsimp only [width,C]
        have hh := mul_le_mul_of_nonneg_right he hK
        have hh' : 0 ≤ Real.exp (-((n:ℝ)^2)) * Real.exp (A*((n:ℝ)+1)) * K :=
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hK
        nlinarith only [hh,hh']
  have hsum : Summable (fun n => ∫ x in s n, ‖F x‖) :=
    (Real.summable_exp_neg_nat.mul_left C).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hmass
  have hu := integrableOn_iUnion_of_summable_integral_norm hFi hsum
  have hind := hu.integrable_indicator (MeasurableSet.iUnion hsm)
  have heq : (⋃ n, s n).indicator F = F := by
    funext t
    by_cases ht : t ∈ ⋃ n, s n
    · simp [ht]
    · rw [indicator_of_notMem ht]
      have hh : h t = 0 := by
        refine (tsum_congr fun n => bump_zero n ?_).trans (show (∑' _ : ℕ, (0:ℝ)) = 0 from tsum_zero)
        by_contra! ha
        apply ht
        apply mem_iUnion.mpr
        refine ⟨n,?_⟩
        change (n:ℝ)-width n ≤ t ∧ t ≤ (n:ℝ)+width n
        rcases abs_lt.mp ha with ⟨h1,h2⟩
        constructor <;> linarith
      simp [F,hh]
  rwa [heq] at hind

theorem integrable_h : Integrable h := by simpa using integrable_weighted 0 le_rfl

end MO415502Bumps

open Filter MeasureTheory Set
open scoped Topology

namespace MO415502

noncomputable def fourierLaplace (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (h t : ℂ) * Complex.exp (Complex.I * z * (t : ℂ))

/-- Absolute exponential moments give a complex differentiable transform on the whole plane. -/
theorem entire_of_exp_moments (h : ℝ → ℝ) (hc : Continuous h)
    (hn : ∀ t, 0 ≤ h t)
    (hm : ∀ A : ℝ, 0 ≤ A → Integrable (fun t : ℝ => Real.exp (A * |t|) * h t)) :
    Differentiable ℂ (fourierLaplace h) := by
  intro z₀
  let g (z : ℂ) (t : ℝ) := (h t : ℂ) * Complex.exp (Complex.I * z * (t : ℂ))
  let g' (z : ℂ) (t : ℝ) := g z t * (Complex.I * (t : ℂ))
  let A := ‖z₀‖ + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let U : Set ℂ := {z | ‖z‖ < A}
  have hU : U ∈ 𝓝 z₀ := (isOpen_lt continuous_norm continuous_const).mem_nhds (by dsimp [A]; linarith)
  have hgc (z : ℂ) : Continuous (g z) := by dsimp [g]; fun_prop
  have hmajor (z : ℂ) (t : ℝ) : ‖g z t‖ ≤ Real.exp (‖z‖ * |t|) * h t := by
    have he := Complex.re_le_norm (Complex.I * z * (t : ℂ))
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at he
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn t), Complex.norm_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (hn t)
  have hgi : Integrable (g z₀) := (hm _ (norm_nonneg _)).mono' (hgc _).aestronglyMeasurable
    (ae_of_all _ (hmajor z₀))
  have bound : ∀ᵐ t : ℝ, ∀ z ∈ U, ‖g' z t‖ ≤ Real.exp ((A + 1) * |t|) * h t := by
    refine ae_of_all _ fun t z hz => ?_
    have hza : ‖z‖ ≤ A := le_of_lt hz
    have hta : |t| ≤ Real.exp |t| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    dsimp only [g']
    rw [norm_mul (g z t), norm_mul Complex.I (t : ℂ), Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul (hmajor z t) hta (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (hn t))
    refine h1.trans ?_
    rw [mul_right_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (hn t)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hza (abs_nonneg t)]
  have d : ∀ᵐ t : ℝ, ∀ z ∈ U, HasDerivAt (fun w => g w t) (g' z t) z := by
    refine ae_of_all _ fun t z _ => ?_
    simpa [g,g',mul_assoc] using
      (((((hasDerivAt_id z).const_mul Complex.I).mul_const (t : ℂ)).cexp).const_mul (h t : ℂ))
  have hdc : Continuous (g' z₀) := by dsimp [g']; fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (.of_forall fun z => (hgc z).aestronglyMeasurable) hgi hdc.aestronglyMeasurable
    bound (hm _ (by linarith)) d).2.differentiableAt

end MO415502

open Filter
open scoped Topology

namespace MO415502

private theorem exponential_rate_algebra (a v t L U : ℝ) (ht : t ≠ 0) :
    a + v * (L / t) - U / t = -(U - a * t - v * L) / t := by
  apply (eq_div_iff ht).2
  rw [sub_mul, add_mul, mul_assoc v (L / t) t, div_mul_cancel₀ L ht, div_mul_cancel₀ U ht]
  ring

private theorem power_rate_algebra (v L U b : ℝ) (hL : L ≠ 0) :
    v - U / L = -(U - b - v * L + b) / L := by
  apply (eq_div_iff hL).2
  rw [sub_mul, div_mul_cancel₀ U hL]
  ring

/-- Recover a nonoscillatory exponential rate and a real power from a prescribed
complex-valued inverse representative. The multiplicative limit retains its phase. -/
theorem recover_from_normalized_tail (f : ℝ → ℂ) (a ν : ℝ) (C : ℂ) (hC : C ≠ 0)
    (h : Tendsto (fun t : ℝ => f t / ((Real.exp (-a * t) * t ^ (-ν) : ℝ) : ℂ))
      atTop (𝓝 C)) :
    Tendsto (fun t : ℝ => -Real.log ‖f t‖ / t) atTop (𝓝 a) ∧
    Tendsto (fun t : ℝ => -(Real.log ‖f t‖ + a * t) / Real.log t) atTop (𝓝 ν) ∧
    Tendsto (fun t : ℝ => f t / ((Real.exp (-a * t) * t ^ (-ν) : ℝ) : ℂ))
      atTop (𝓝 C) := by
  let u (t : ℝ) : ℂ := f t / ((Real.exp (-a * t) * t ^ (-ν) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝 C) := h
  have hu_ne : ∀ᶠ t : ℝ in atTop, u t ≠ 0 := hu.eventually (isOpen_ne.mem_nhds hC)
  have hlog : Tendsto (fun t => Real.log ‖u t‖) atTop (𝓝 (Real.log ‖C‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hC)).tendsto.comp hu.norm
  have hid : ∀ᶠ t : ℝ in atTop,
      Real.log ‖f t‖ = Real.log ‖u t‖ - a * t - ν * Real.log t := by
    filter_upwards [hu_ne, eventually_gt_atTop (0 : ℝ)] with t hut ht
    have hpow : 0 < t ^ (-ν) := Real.rpow_pos_of_pos ht _
    have hscale : 0 < Real.exp (-a * t) * t ^ (-ν) := mul_pos (Real.exp_pos _) hpow
    have hscaleC : ((Real.exp (-a * t) * t ^ (-ν) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hscale.ne'
    have heq : f t = u t * ((Real.exp (-a * t) * t ^ (-ν) : ℝ) : ℂ) :=
      (div_mul_cancel₀ _ hscaleC).symm
    calc
      Real.log ‖f t‖ = Real.log ‖u t * ((Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ)‖ :=
        congrArg (fun z : ℂ => Real.log ‖z‖) heq
      _ = Real.log ‖u t‖ - a*t - ν*Real.log t := by
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hut) (norm_ne_zero_iff.mpr hscaleC),
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale,
          Real.log_mul (Real.exp_pos _).ne' hpow.ne', Real.log_exp, Real.log_rpow ht]
        ring
  have h_inv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero
  have h_log_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hr₁ : Tendsto (fun t : ℝ => Real.log ‖u t‖ / t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hlog.mul h_inv
  have hr₂ : Tendsto (fun t : ℝ => Real.log ‖u t‖ / Real.log t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      hlog.mul (h_inv.comp Real.tendsto_log_atTop)
  refine ⟨?_, ?_, h⟩
  · have hl : Tendsto (fun t : ℝ => a + ν * (Real.log t / t) - Real.log ‖u t‖ / t)
        atTop (𝓝 a) := by
      simpa only [mul_zero, add_zero, sub_zero] using ((tendsto_const_nhds (x := a)).add
        ((tendsto_const_nhds (x := ν)).mul h_log_div)).sub hr₁
    refine hl.congr' ?_
    filter_upwards [hid, eventually_gt_atTop (0 : ℝ)] with t ht htpos
    rw [ht]
    exact exponential_rate_algebra a ν t (Real.log t) (Real.log ‖u t‖) htpos.ne'
  · have hl : Tendsto (fun t : ℝ => ν - Real.log ‖u t‖ / Real.log t)
        atTop (𝓝 ν) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := ν)).sub hr₂
    refine hl.congr' ?_
    filter_upwards [hid, eventually_gt_atTop (1 : ℝ)] with t ht htpos
    rw [ht]
    exact power_rate_algebra ν (Real.log t) (Real.log ‖u t‖) (a * t) (Real.log_pos htpos).ne'

end MO415502

/- Append after MO415502.recover_from_normalized_tail. -/
open Filter
open scoped Topology

namespace MO415502

/-- Integer lower bounds and exact half-integer values force incompatible
exponential decay rates, regardless of the proposed power and nonzero amplitude. -/
theorem no_normalized_tail_of_integer_half_values (g : ℝ → ℝ)
    (hint : ∀ n : ℕ, Real.exp (-(n : ℝ) / 2) ≤ g (n : ℝ))
    (hhalf : ∀ n : ℕ, g ((n : ℝ) + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2))) :
    ¬ ∃ (a v : ℝ) (C : ℂ), C ≠ 0 ∧
      Tendsto (fun t : ℝ => (g t : ℂ) / ((Real.exp (-a * t) * t ^ (-v) : ℝ) : ℂ))
        atTop (𝓝 C) := by
  rintro ⟨a, v, C, hC, htail⟩
  have hrate : Tendsto (fun t : ℝ => -Real.log |g t| / t) atTop (𝓝 a) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (recover_from_normalized_tail (fun t => (g t : ℂ)) a v C hC htail).1
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnrate : Tendsto (fun n : ℕ => -Real.log |g (n : ℝ)| / (n : ℝ)) atTop (𝓝 a) :=
    hrate.comp hnat
  have hbound : ∀ᶠ n : ℕ in atTop, -Real.log |g (n : ℝ)| / (n : ℝ) ≤ 1 / 2 := by
    filter_upwards [hnat.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    have hpos : 0 < g (n : ℝ) := (Real.exp_pos _).trans_le (hint n)
    have hlog := Real.log_le_log (Real.exp_pos _) (hint n)
    rw [Real.log_exp] at hlog
    rw [abs_of_pos hpos, div_le_iff₀ hn]
    linarith only [hlog]
  have ha_le : a ≤ 1 / 2 := le_of_tendsto hnrate hbound
  let mid (n : ℕ) : ℝ := (n : ℝ) + 1 / 2
  have hmid : Tendsto mid atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [hnat.eventually (eventually_ge_atTop b)] with n hn
    change b ≤ (n : ℝ) + 1 / 2
    linarith only [hn]
  have hmrate : Tendsto (fun n : ℕ => -Real.log |g (mid n)| / mid n) atTop (𝓝 a) :=
    hrate.comp hmid
  have hlog_div : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hmodel : Tendsto (fun n : ℕ => 1 - Real.log (mid n) / mid n) atTop (𝓝 1) := by
    simpa only [sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hlog_div.comp hmid)
  have hmone : Tendsto (fun n : ℕ => -Real.log |g (mid n)| / mid n) atTop (𝓝 1) := by
    refine hmodel.congr' (Eventually.of_forall fun n => ?_)
    have hx : 0 < mid n := by dsimp [mid]; positivity
    have heq : g (mid n) = mid n * Real.exp (-mid n) := hhalf n
    change 1 - Real.log (mid n) / mid n = -Real.log |g (mid n)| / mid n
    rw [heq, abs_of_pos (mul_pos hx (Real.exp_pos _)),
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    apply (eq_div_iff hx.ne').2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    ring
  have ha : a = 1 := tendsto_nhds_unique hmrate hmone
  linarith only [ha, ha_le]

end MO415502

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace MO415502

def gammaKernel (r a : ℝ) : ℝ → ℝ :=
  (Ioi 0).indicator (fun t : ℝ => t ^ (r - 1) * Real.exp (-a * t))

private theorem integrable_real_weight {b s : ℝ} (hb : 0 < b) (hs : -1 < s) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-b * t)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow hs (show (0 : ℝ) < 1 by norm_num) hb)

theorem integrable_gammaKernel {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    Integrable (gammaKernel r a) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (integrable_real_weight ha (by linarith))

private def laplaceTerm (r : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (↑(t ^ (r - 1) : ℝ) : ℂ) * Complex.exp (z * (-(t : ℂ)))

private def laplace (r : ℝ) (z : ℂ) : ℂ := ∫ t : ℝ in Ioi 0, laplaceTerm r z t

private theorem norm_laplaceTerm (r : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖laplaceTerm r z t‖ = t ^ (r - 1) * Real.exp (-z.re * t) := by
  simp only [laplaceTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _), Complex.norm_exp, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, mul_zero, sub_zero, mul_neg, neg_mul]

private theorem diff_laplace (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (laplace r) z := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let b : ℝ := z.re / 2
  have hb : 0 < b := half_pos hz
  let U : Set ℂ := {w | b < w.re}
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show b < z.re from half_lt_self hz)
  let D (w : ℂ) (t : ℝ) := laplaceTerm r w t * (-(t : ℂ))
  have hmeas (w : ℂ) : AEStronglyMeasurable (laplaceTerm r w) μ := by
    unfold laplaceTerm
    fun_prop
  have dmeas : AEStronglyMeasurable (D z) μ := by
    exact (hmeas z).mul (by fun_prop)
  have hint : Integrable (laplaceTerm r z) μ := by
    apply (integrable_real_weight hz (show -1 < r - 1 by linarith)).mono' (hmeas z)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    exact (norm_laplaceTerm r z (mem_Ioi.mp ht)).le
  have bound : ∀ᵐ t ∂μ, ∀ w ∈ U, ‖D w t‖ ≤ t ^ r * Real.exp (-b * t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    intro w hw
    have hrw : b < w.re := hw
    have hx : t ^ (r - 1) * t = t ^ r := by
      rw [← Real.rpow_add_one ht'.ne']; congr 1; ring
    have hcmp : Real.exp (-w.re * t) ≤ Real.exp (-b * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrw.le) ht'.le)
    dsimp only [D]
    rw [norm_mul, norm_laplaceTerm r w ht', norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht', mul_right_comm, hx]
    exact mul_le_mul_of_nonneg_left hcmp (Real.rpow_nonneg ht'.le r)
  have dterm : ∀ᵐ t ∂μ, ∀ w ∈ U, HasDerivAt (fun v : ℂ => laplaceTerm r v t) (D w t) w := by
    exact ae_of_all _ (fun t w _ => by
      simpa [D, laplaceTerm, mul_assoc] using
        (((hasDerivAt_mul_const (-(t : ℂ)) (x := w)).cexp).const_mul (↑(t ^ (r - 1) : ℝ) : ℂ)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU (.of_forall hmeas) hint dmeas
    bound (integrable_real_weight hb (by linarith : -1 < r)) dterm).2.differentiableAt

private theorem laplace_real (r : ℝ) (hr : 0 < r) (b : ℝ) (hb : 0 < b) :
    laplace r b = (Real.Gamma r : ℂ) * (b : ℂ) ^ (-(r : ℂ)) := by
  calc
    laplace r b = ∫ t : ℝ in Ioi 0,
        (↑(t ^ (r - 1) * Real.exp (-b * t) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [laplaceTerm, Complex.ofReal_exp, mul_neg, neg_mul]
    _ = ↑(∫ t : ℝ in Ioi 0, t ^ (r - 1) * Real.exp (-b * t)) := integral_ofReal
    _ = _ := by
      rw [show (∫ t : ℝ in Ioi 0, t ^ (r - 1) * Real.exp (-b * t)) =
          (1 / b) ^ r * Real.Gamma r by
        simpa only [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi hr hb]
      rw [one_div, ← Real.rpow_neg_eq_inv_rpow, Complex.ofReal_mul,
        Complex.ofReal_cpow hb.le, Complex.ofReal_neg, mul_comm]

theorem laplace_gamma_right_halfplane {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, laplaceTerm r z t) =
    (Real.Gamma r : ℂ) * z ^ (-(r : ℂ)) := by
  let U : Set ℂ := {w | 0 < w.re}
  have hop : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hleft : AnalyticOnNhd ℂ (laplace r) U := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hop).mpr
    exact fun w hw => (diff_laplace r hr hw).differentiableWithinAt
  have hright : AnalyticOnNhd ℂ (fun w : ℂ => (Real.Gamma r : ℂ) * w ^ (-(r : ℂ))) U := by
    apply (Complex.analyticOnNhd_iff_differentiableOn hop).mpr
    intro w hw
    exact ((differentiableAt_id (𝕜 := ℂ)).cpow_const (Or.inl hw) |>.const_mul
      (Real.Gamma r : ℂ)).differentiableWithinAt
  have hreal : ∃ᶠ (b : ℝ) in 𝓝[≠] (1 : ℝ),
      laplace r b = (Real.Gamma r : ℂ) * (b : ℂ) ^ (-(r : ℂ)) := by
    have hpos : ∀ᶠ (b : ℝ) in 𝓝[≠] 1, 0 < b :=
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    exact (hpos.mono (fun b hb => laplace_real r hr b hb)).frequently
  apply hleft.eqOn_of_preconnected_of_frequently_eq hright
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := ((1 : ℝ) : ℂ))
    (by simp [U]) _ hz
  rw [frequently_iff_seq_forall] at hreal ⊢
  obtain ⟨s, hs, h⟩ := hreal
  refine ⟨fun n => (s n : ℂ), ?_, h⟩
  rw [tendsto_nhdsWithin_iff] at hs ⊢
  exact ⟨Filter.tendsto_ofReal_iff.mpr hs.1, by simpa using hs.2⟩

/-- Positive-sign Fourier transform, without a factor of 2π. -/
theorem positive_gamma_transform (r a ω : ℝ) (hr : 0 < r) (ha : 0 < a) :
    (∫ t : ℝ, (gammaKernel r a t : ℂ) *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
    (Real.Gamma r : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)) ^ (-(r : ℂ)) := by
  let z := (a : ℂ) - Complex.I * (ω : ℂ)
  have hz : 0 < z.re := by simpa [z, Complex.mul_re] using ha
  calc
    _ = ∫ t : ℝ, (Ioi 0).indicator (laplaceTerm r z) t := by
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · simp only [gammaKernel, Set.indicator_of_mem ht, laplaceTerm, Complex.ofReal_mul,
            Complex.ofReal_exp, Complex.ofReal_neg, mul_assoc, ← Complex.exp_add]
          congr 2
          dsimp [z]
          ring
        · simp [gammaKernel, Set.indicator_of_notMem ht])
    _ = _ := by rw [integral_indicator measurableSet_Ioi]; exact laplace_gamma_right_halfplane hr hz

theorem positive_gamma_transform_two (a ω : ℝ) (ha : 0 < a) :
    (∫ t : ℝ, (gammaKernel 2 a t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
    (((a : ℂ) - Complex.I * (ω : ℂ)) ^ 2)⁻¹ := by
  simpa [Complex.cpow_neg] using positive_gamma_transform 2 a ω (by norm_num) ha

end MO415502

open MeasureTheory Set Filter
open scoped Topology

namespace MO415502

noncomputable def baseSignal (t : ℝ) : ℝ := max t 0 * Real.exp (-t)

theorem base_eq_gamma : baseSignal = gammaKernel 2 1 := by
  funext t
  by_cases ht : 0 < t
  · simp [baseSignal, gammaKernel, Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
      max_eq_left ht.le] <;> norm_num
  · simp [baseSignal, gammaKernel, Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht),
      max_eq_right (le_of_not_gt ht)]

theorem base_nonneg (t : ℝ) : 0 ≤ baseSignal t := by
  exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

private theorem integrable_modulate {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    Integrable (fun t : ℝ => (f t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
  have hf' : Integrable (fun t => (f t : ℂ)) := hf.ofReal
  have hm : AEStronglyMeasurable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) volume := by fun_prop
  apply hf.norm.mono' (hf'.aestronglyMeasurable.mul hm)
  exact ae_of_all _ (fun t => by
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])

/-- A continuous pair with identical polar parts, together with an almost-everywhere
modification showing the stronger obstruction to any criterion in terms of all real frequencies. -/
theorem contrast :
    ∃ f g q : ℝ → ℝ, ∃ H : ℂ → ℂ,
      Continuous f ∧ Continuous g ∧ Integrable f ∧ Integrable g ∧ Integrable q ∧ q =ᵐ[volume] f ∧
      Differentiable ℂ H ∧
      (∀ t : ℝ, 0 < t → f t = t * Real.exp (-t)) ∧
      (∀ ω : ℝ, fourierLaplace f ω = (((1 : ℂ) - Complex.I * ω) ^ 2)⁻¹ ∧
        fourierLaplace g ω = fourierLaplace f ω + H ω ∧ fourierLaplace q ω = fourierLaplace f ω) ∧
      (∀ u ∈ ({g, q} : Set (ℝ → ℝ)), ¬ ∃ (a v : ℝ) (C : ℂ), C ≠ 0 ∧
        Tendsto (fun t : ℝ => (u t : ℂ) / ((Real.exp (-a*t) * t^(-v) : ℝ) : ℂ)) atTop (𝓝 C)) := by
  classical
  let g := fun t : ℝ => baseSignal t + MO415502Bumps.h t
  let S : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))
  let q := fun t : ℝ => baseSignal t + S.indicator MO415502Bumps.h t
  have hf : Integrable baseSignal := base_eq_gamma ▸ integrable_gammaKernel (by norm_num) (by norm_num)
  have heq : q =ᵐ[volume] baseSignal := by
    have h0 : volume S = 0 := (Set.countable_range _).measure_zero _
    have hout : ∀ᵐ t : ℝ, t ∉ S := by
      apply ae_iff.mpr
      simpa only [not_not, Set.setOf_mem_eq] using h0
    filter_upwards [hout] with t ht'
    simp [q, Set.indicator_of_notMem ht']
  refine ⟨baseSignal,g,q,fourierLaplace MO415502Bumps.h, ?_, ?_, hf,
    hf.add MO415502Bumps.integrable_h, hf.congr heq.symm, heq,
    entire_of_exp_moments _ MO415502Bumps.continuous_h MO415502Bumps.h_nonneg
      MO415502Bumps.integrable_weighted, ?_, ?_, ?_⟩
  · unfold baseSignal; fun_prop
  · exact (show Continuous baseSignal by unfold baseSignal; fun_prop).add MO415502Bumps.continuous_h
  · intro t ht; simp [baseSignal,max_eq_left ht.le]
  · intro ω
    refine ⟨?_,?_,?_⟩
    · simpa only [fourierLaplace,base_eq_gamma,Complex.ofReal_one] using
        positive_gamma_transform_two 1 ω one_pos
    · unfold fourierLaplace
      simp only [g,Complex.ofReal_add,add_mul]
      exact integral_add (integrable_modulate hf _) (integrable_modulate MO415502Bumps.integrable_h _)
    · exact integral_congr_ae (heq.mono fun t ht => congrArg (fun v : ℝ => (v:ℂ) * Complex.exp (Complex.I * (ω:ℂ) * (t:ℂ))) ht)
  · intro u hu
    have hNat (n : ℕ) : (n : ℝ) ∈ S := ⟨n,rfl⟩
    have hmid (n : ℕ) : (n : ℝ) + 1/2 ∉ S := by
      rintro ⟨m,hm⟩
      have hn : n < m := by exact_mod_cast (show (n:ℝ) < (m:ℝ) by linarith)
      have hle : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hn
      linarith
    have hmidpos (n : ℕ) : 0 ≤ (n:ℝ)+1/2 := by positivity
    have hbound (n : ℕ) : Real.exp (-(n:ℝ)/2) ≤ g n := by
      have hh : MO415502Bumps.h (n:ℝ) = Real.exp (-(n:ℝ)/2) := by
        rw [MO415502Bumps.h_nat,MO415502Bumps.height]; congr 1; ring
      dsimp only [g]; rw [hh]; linarith [base_nonneg (n:ℝ)]
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · apply no_normalized_tail_of_integer_half_values _ hbound
      intro n; simp only [g,MO415502Bumps.h_half_nat,add_zero,baseSignal,max_eq_left (hmidpos n)]
    · obtain rfl := Set.mem_singleton_iff.mp hu
      apply no_normalized_tail_of_integer_half_values
      · intro n
        simpa only [q, Set.indicator_of_mem (hNat n),g] using hbound n
      · intro n
        simp only [q, Set.indicator_of_notMem (hmid n),add_zero,baseSignal,max_eq_left (hmidpos n)]

end MO415502

open MeasureTheory Filter Set
open scoped Topology

namespace MO415502

/-- The positive exponential weights for an L¹ function with a positive limiting
logarithmic decay rate. No assertion is made at the boundary. -/
theorem integrable_exponential_weight_iff_of_log_rate {f : ℝ → ℂ} (hf : Integrable f)
    {a : ℝ} (ha : 0 < a)
    (hrate : Tendsto (fun t : ℝ => -Real.log ‖f t‖ / t) atTop (𝓝 a))
    {b : ℝ} (hb : 0 < b) (hne : b ≠ a) :
    Integrable (fun t : ℝ => Real.exp (b*t) • f t) ↔ b < a := by
  let g (t : ℝ) := Real.exp (b*t) • f t
  have hmeas : AEStronglyMeasurable g volume :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  have hnorm (t : ℝ) : ‖g t‖ = Real.exp (b*t) * ‖f t‖ := by
    simp only [g,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnormlog (t : ℝ) (ht : f t ≠ 0) :
      ‖g t‖ = Real.exp (b*t + Real.log ‖f t‖) := by
    rw [hnorm, Real.exp_add, Real.exp_log (norm_pos_iff.mpr ht)]
  change Integrable g ↔ b < a
  constructor
  · intro hg
    by_contra hba
    have hab : a < b := lt_of_le_of_ne (le_of_not_gt hba) hne.symm
    have he : ∀ᶠ t : ℝ in atTop, 1 ≤ ‖g t‖ := by
      filter_upwards [hrate.eventually_const_lt ha,hrate.eventually_lt_const hab,
        eventually_gt_atTop (0:ℝ)] with t hpos hlt ht
      have hft : f t ≠ 0 := by
        intro hz
        simp [hz] at hpos
      rw [hnormlog t hft, Real.one_le_exp_iff]
      have hlog := (div_lt_iff₀ ht).mp hlt
      linarith
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    have hconst : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioi T) := by
      apply hg.norm.integrableOn.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      simpa only [norm_one] using hT t (mem_Ioi.mp ht).le
    have hbad := (integrableOn_const_iff (by finiteness)).mp hconst
    simpa [Real.volume_Ioi] using hbad
  · intro hba
    let m := (a+b)/2
    have hma : m < a := by dsimp [m]; linarith
    have hbm : b < m := by dsimp [m]; linarith
    have he : ∀ᶠ t : ℝ in atTop, ‖g t‖ ≤ Real.exp ((b-m)*t) := by
      filter_upwards [hrate.eventually_const_lt hma,eventually_gt_atTop (0:ℝ)] with t hl ht
      by_cases hz : f t = 0
      · rw [hnorm,hz,norm_zero,mul_zero]
        exact (Real.exp_pos _).le
      · rw [hnormlog t hz,Real.exp_le_exp]
        have hlog := (lt_div_iff₀ ht).mp hl
        linarith
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    have hleft : IntegrableOn g (Iic T) := by
      have hbase := hf.norm.const_mul (Real.exp (b*T))
      apply hbase.integrableOn.mono' hmeas.restrict
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iic] with t ht
      rw [hnorm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mem_Iic.mp ht) hb.le)) (norm_nonneg _)
    have hright : IntegrableOn g (Ioi T) := by
      apply (integrableOn_exp_mul_Ioi (sub_neg.mpr hbm) T).mono' hmeas.restrict
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact hT t (mem_Ioi.mp ht).le
    simpa only [Iic_union_Ioi,integrableOn_univ] using hleft.union hright

-- Append below the existing MO415502.recover_from_normalized_tail.
theorem normalized_tail_abscissa {f : ℝ → ℂ} (hf : Integrable f)
    {a ν : ℝ} (ha : 0 < a) {C : ℂ} (hC : C ≠ 0)
    (h : Tendsto (fun t : ℝ => f t / ((Real.exp (-a*t)*t^(-ν) : ℝ) : ℂ)) atTop (𝓝 C))
    {b : ℝ} (hb : 0 < b) (hne : b ≠ a) :
    Integrable (fun t : ℝ => Real.exp (b*t) • f t) ↔ b < a :=
  integrable_exponential_weight_iff_of_log_rate hf ha
    (recover_from_normalized_tail f a ν C hC h).1 hb hne

end MO415502

open Filter MeasureTheory Set
open scoped Topology

namespace MO415502

/-- Abelian boundary limit for a bounded normalized tail profile. A general
locally integrable tail with this asymptotic can be cut off below a fixed T. -/
theorem scaled_laplace_profile_limit {α : ℝ} (hα : 0 < α) (R : ℝ → ℂ) {C : ℂ} {B : ℝ}
    (hR : Measurable R) (hB : ∀ t : ℝ, 0 < t → ‖R t‖ ≤ B)
    (hlim : Tendsto R atTop (𝓝 C)) :
    Tendsto (fun s : ℝ => s ^ α • ∫ t : ℝ in Ioi 0,
      (Real.exp (-(s * t)) * t ^ (α - 1)) • R t)
      (𝓝[>] 0) (𝓝 (Real.Gamma α • C)) := by
  let g (u : ℝ) : ℝ := Real.exp (-u) * u ^ (α - 1)
  have hg : IntegrableOn g (Ioi 0) := Real.GammaIntegral_convergent hα
  have hpos (u : ℝ) (hu : 0 < u) : 0 ≤ g u :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _)
  have hspos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hdom : Tendsto (fun s : ℝ => ∫ u : ℝ in Ioi 0, g u • R (u / s)) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ in Ioi 0, g u • C)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => g u * B)
    · exact .of_forall (fun s => by dsimp [g]; fun_prop)
    · filter_upwards [hspos] with s hs
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos u hu)]
      exact mul_le_mul_of_nonneg_left (hB _ (div_pos hu hs)) (hpos u hu)
    · exact hg.mul_const B
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
      have hinf : Tendsto (fun s : ℝ => u / s) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using
          (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (mem_Ioi.mp hu)
      exact (hlim.comp hinf).const_smul (g u)
  rw [integral_smul_const, show (∫ u : ℝ in Ioi 0, g u) = Real.Gamma α from
    (Real.Gamma_eq_integral hα).symm] at hdom
  refine hdom.congr' ?_
  filter_upwards [hspos] with s hs
  let F (u : ℝ) := g u • R (u / s)
  have hcov : (∫ u : ℝ in Ioi 0, F u) = s • ∫ t : ℝ in Ioi 0, F (s*t) := by
    simpa only [mul_zero] using (integral_comp_mul_left_Ioi' F 0 hs).symm
  have hpart : (∫ t : ℝ in Ioi 0, F (s*t)) =
      s ^ (α - 1) • ∫ t : ℝ in Ioi 0, (Real.exp (-(s*t)) * t ^ (α-1)) • R t := by
    rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only [F, g]
    rw [mul_div_cancel_left₀ _ hs.ne', Real.mul_rpow hs.le (mem_Ioi.mp ht).le, smul_smul]
    congr 1
    ring
  change (∫ u : ℝ in Ioi 0, F u) = _
  rw [hcov, hpart, smul_smul, mul_comm s _, ← Real.rpow_add_one hs.ne', sub_add_cancel]

end MO415502

-- Additional import: Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open MeasureTheory Set Filter
open scoped Topology

namespace MO415502

private theorem tail_moment_cancel (a ν s : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) (v : ℂ) :
    (Real.exp (-(s*t)) * t ^ ((k : ℝ) + 1 - ν - 1)) •
      (v / (↑(Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ)) =
      (Real.exp ((a-s)*t) * t ^ k) • v := by
  have hpow : t ^ ((k : ℝ) + 1 - ν - 1) = t ^ k * t ^ (-ν) := by
    rw [show (k : ℝ) + 1 - ν - 1 = (k : ℝ) + (-ν) by ring,
      Real.rpow_add ht, Real.rpow_natCast]
  have hexp : Real.exp (-(s*t)) = Real.exp ((a-s)*t) * Real.exp (-a*t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcoef : Real.exp (-(s*t)) * t ^ ((k : ℝ) + 1 - ν - 1) =
      (Real.exp ((a-s)*t) * t ^ k) * (Real.exp (-a*t) * t ^ (-ν)) := by
    rw [hpow, hexp]; ring
  have hden : (↑(Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)).ne'
  rw [hcoef, ← smul_smul, Complex.real_smul (x := Real.exp (-a*t) * t ^ (-ν)),
    ← mul_div_assoc, mul_div_cancel_left₀ _ hden]

/-- One cutoff, common to all moments with k+1 greater than the tail exponent.
The first conclusion provides integrability for later splitting of the bilateral transform. -/
theorem positive_tail_moment_limit (f : ℝ → ℂ) (hf : Measurable f) (a ν : ℝ) (C : ℂ)
    (h : Tendsto (fun t : ℝ => f t / (↑(Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ))
      atTop (𝓝 C)) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ k : ℕ, ν < (k : ℝ) + 1 →
      (∀ᶠ s : ℝ in 𝓝[>] 0, IntegrableOn
        (fun t : ℝ => (Real.exp ((a-s)*t) * t^k) • f t) (Ioi T)) ∧
      Tendsto (fun s : ℝ => s ^ ((k : ℝ) + 1 - ν) • ∫ t : ℝ in Ioi T,
        (Real.exp ((a-s)*t) * t^k) • f t)
        (𝓝[>] 0) (𝓝 (Real.Gamma ((k : ℝ) + 1 - ν) • C)) := by
  let u (t : ℝ) := f t / (↑(Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝 C) := h
  let B : ℝ := ‖C‖ + 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hclose : ∀ᶠ t : ℝ in atTop, ‖u t‖ < B :=
    hu.norm.eventually (eventually_lt_nhds (show ‖C‖ < B by dsimp [B]; linarith))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hclose
  let T := max 1 T₀
  have hT : 1 ≤ T := le_max_left _ _
  have hsub : Ioi T ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (zero_le_one.trans hT)
  let R : ℝ → ℂ := (Ioi T).indicator u
  have hm : Measurable R := by
    apply Measurable.indicator _ measurableSet_Ioi
    dsimp only [u]; fun_prop
  have hb (t : ℝ) (_ : 0 < t) : ‖R t‖ ≤ B := by
    by_cases ht : t ∈ Ioi T
    · simpa only [R, Set.indicator_of_mem ht] using
        (hT₀ t ((le_max_right 1 T₀).trans (mem_Ioi.mp ht).le)).le
    · simpa only [R, Set.indicator_of_notMem ht, norm_zero] using hB
  have hRlim : Tendsto R atTop (𝓝 C) := by
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop T] with t ht
    exact (Set.indicator_of_mem (show t ∈ Ioi T from ht) u).symm
  refine ⟨T, hT, ?_⟩
  intro k hk
  let q := (k : ℝ) + 1 - ν
  have hq : 0 < q := sub_pos.mpr hk
  let W (s t : ℝ) := Real.exp (-(s*t)) * t ^ (q-1)
  let V (s t : ℝ) := (Real.exp ((a-s)*t) * t^k) • f t
  have hpoint (s : ℝ) {t : ℝ} (ht : t ∈ Ioi T) : W s t • R t = V s t := by
    dsimp only [R]
    rw [Set.indicator_of_mem ht]
    exact tail_moment_cancel a ν s k (hsub ht) (f t)
  constructor
  · filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin] with s hs
    have hw0 : IntegrableOn (W s) (Ioi (0 : ℝ)) := by
      simpa only [W, Real.rpow_one, neg_mul, mul_neg, mul_comm] using
        (_root_.integrableOn_rpow_mul_exp_neg_mul_rpow
          (show -1 < q-1 by linarith) (show (0 : ℝ) < 1 by norm_num) hs)
    have hw : IntegrableOn (W s) (Ioi T) := hw0.mono_set hsub
    have hmV : Measurable (V s) := by dsimp only [V]; fun_prop
    apply (hw.mul_const B).mono' hmV.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi T) measurableSet_Ioi]
      with t ht
    have ht' : 0 < t := hsub ht
    have hW : 0 ≤ W s t := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht'.le _)
    change ‖V s t‖ ≤ W s t * B
    rw [← hpoint s ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg hW]
    exact mul_le_mul_of_nonneg_left (hb t ht') hW
  · have hInt (s : ℝ) : (∫ t : ℝ in Ioi 0, W s t • R t) = ∫ t : ℝ in Ioi T, V s t := by
      calc
        _ = ∫ t : ℝ in Ioi 0, (Ioi T).indicator (V s) t := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t _
          by_cases ht : t ∈ Ioi T
          · rw [Set.indicator_of_mem ht]
            exact hpoint s ht
          · simp only [R, Set.indicator_of_notMem ht, smul_zero]
        _ = _ := by rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hsub]
    refine (scaled_laplace_profile_limit hq R hm hb hRlim).congr' ?_
    exact .of_forall (fun s => congrArg (fun x : ℂ => (s ^ q) • x) (hInt s))

end MO415502

open Filter Set MeasureTheory
open scoped Topology

namespace MO415502

private theorem left_moment_multiplier_bound {a T : ℝ} (ha : 0 < a) (hT : 1 ≤ T)
    (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Ioo 0 (a / 2), ∀ t ≤ T,
      |Real.exp ((a - s) * t) * t ^ k| ≤ B := by
  let l := (a / 2) / ((k : ℝ) + 1)
  have hl : 0 < l := by dsimp [l]; positivity
  have hlk : l * ((k : ℝ) + 1) = a / 2 := div_mul_cancel₀ _ (by positivity)
  let D := (l⁻¹) ^ k
  let E := Real.exp (a * T) * T ^ k
  have hD : 0 ≤ D := pow_nonneg (inv_nonneg.mpr hl.le) _
  refine ⟨max D E, hD.trans (le_max_left _ _), ?_⟩
  intro s hs t ht
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  by_cases ht0 : t ≤ 0
  · refine le_trans ?_ (le_max_left D E)
    have hsmall : |t| ≤ l⁻¹ * Real.exp (-l * t) := by
      rw [abs_of_nonpos ht0, mul_comm l⁻¹, ← div_eq_mul_inv]
      apply (le_div_iff₀ hl).2
      linarith only [Real.add_one_le_exp (-l * t)]
    have hc : 0 ≤ a - s - (k : ℝ) * l := by
      nlinarith only [hlk, hs.2, hl.le]
    have halg : (a - s) * t + (k : ℝ) * (-l * t) = (a - s - (k : ℝ) * l) * t := by
      ring
    calc
      _ ≤ Real.exp ((a - s) * t) * (l⁻¹ * Real.exp (-l * t)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) hsmall k)
          (Real.exp_pos _).le
      _ = D * Real.exp ((a - s - (k : ℝ) * l) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← halg, Real.exp_add]
        dsimp [D]
        ring
      _ ≤ D * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc ht0)) hD
      _ = D := mul_one _
  · have htn : 0 ≤ t := (lt_of_not_ge ht0).le
    refine le_trans ?_ (le_max_right D E)
    rw [abs_of_nonneg htn]
    have harg : (a - s) * t ≤ a * T :=
      (mul_le_mul_of_nonneg_right (sub_le_self _ hs.1.le) htn).trans
        (mul_le_mul_of_nonneg_left ht ha.le)
    exact mul_le_mul (Real.exp_le_exp.mpr harg) (pow_le_pow_left₀ htn ht k)
      (pow_nonneg htn k) (Real.exp_pos _).le

/-- A common bound for all truncated moments as the exponential parameter
approaches its positive endpoint from below. -/
theorem integrableOn_left_moment_uniform (f : ℝ → ℂ) (hf : Integrable f volume)
    {a T : ℝ} (ha : 0 < a) (hT : 1 ≤ T) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioo 0 (a / 2),
      IntegrableOn (fun t : ℝ => (Real.exp ((a - s) * t) * t ^ k) • f t) (Iic T) volume ∧
      ‖∫ t in Iic T, (Real.exp ((a - s) * t) * t ^ k) • f t‖ ≤ K := by
  obtain ⟨B, hB, hdom⟩ := left_moment_multiplier_bound ha hT k
  have hmajor : Integrable (fun t : ℝ => B * ‖f t‖) (volume.restrict (Iic T)) :=
    (hf.norm.const_mul B).integrableOn
  refine ⟨∫ t in Iic T, B * ‖f t‖, integral_nonneg (fun _ => mul_nonneg hB (norm_nonneg _)), ?_⟩
  intro s hs
  have hcont : Continuous (fun t : ℝ => Real.exp ((a - s) * t) * t ^ k) := by fun_prop
  have hf' : IntegrableOn f (Iic T) volume := hf.integrableOn
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (Real.exp ((a - s) * t) * t ^ k) • f t) (volume.restrict (Iic T)) :=
    hcont.aestronglyMeasurable.smul hf'.aestronglyMeasurable
  have hle : ∀ᵐ t ∂volume.restrict (Iic T),
      ‖(Real.exp ((a - s) * t) * t ^ k) • f t‖ ≤ B * ‖f t‖ := by
    refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hdom s hs t ht) (norm_nonneg _)
  have hi := hmajor.mono' hmeas hle
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  exact integral_mono_ae hi.norm hmajor hle

/-- The bounded-left part contributes zero to the normalized transform moment. -/
theorem tendsto_scaled_left_moment (f : ℝ → ℂ) (hf : Integrable f volume)
    {a T q : ℝ} (ha : 0 < a) (hT : 1 ≤ T) (hq : 0 < q) (k : ℕ) :
    Tendsto (fun s : ℝ => s ^ q • ∫ t in Iic T, (Real.exp ((a - s) * t) * t ^ k) • f t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨K, _, hbound⟩ := integrableOn_left_moment_uniform f hf ha hT k
  have hcont : Continuous (fun s : ℝ => s ^ q) := by fun_prop (disch := positivity)
  have hcont0 : ContinuousAt (fun s : ℝ => s ^ q) 0 := hcont.continuousAt
  have hpow : Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hq.ne'] using
      hcont0.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim : Tendsto (fun s : ℝ => ‖s ^ q‖ * K) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using hpow.norm.mul (tendsto_const_nhds (x := K))
  have hspos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hssmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < a / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos ha))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
  filter_upwards [hspos, hssmall] with s hs hs'
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hbound s ⟨hs, hs'⟩).2 (norm_nonneg _)

end MO415502

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace MO415502

/-- The bilateral Laplace transform, with the Fourier frequency recovered at z=iω. -/
noncomputable def bilateral (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (z * (t : ℂ)) * f t

private noncomputable def spectralMoment (f : ℝ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (t : ℂ)^k * Complex.exp (z * (t:ℂ)) * f t

private lemma spectral_bound (f : ℝ → ℂ) (hf : Measurable f) {a : ℝ}
    (weights : ∀ b ∈ Ioo 0 a, Integrable (fun t : ℝ => Real.exp (b*t) • f t))
    {b : ℝ} (hb : b ∈ Ioo 0 a) (k : ℕ) :
    Integrable (fun t : ℝ => ‖f t‖ * (|t|^k * Real.exp (b*t))) := by
  let μ : Measure ℝ := volume.withDensity (fun t : ℝ => (‖f t‖₊ : ℝ≥0∞))
  have hset : Ioo 0 a ⊆ ProbabilityTheory.integrableExpSet (fun t : ℝ => t) μ := by
    intro c hc
    change Integrable (fun t : ℝ => Real.exp (c*t)) μ
    rw [show μ = volume.withDensity (fun t : ℝ => (‖f t‖₊ : ℝ≥0∞)) from rfl,
      integrable_withDensity_iff_integrable_coe_smul₀ hf.nnnorm.aemeasurable]
    simpa only [smul_eq_mul, coe_nnnorm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_comm] using (weights c hc).norm
  have hint := mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) hset)
  have hpow := ProbabilityTheory.integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hint k
  change Integrable (fun t : ℝ => |t|^k * Real.exp (b*t)) μ at hpow
  rw [show μ = volume.withDensity (fun t : ℝ => (‖f t‖₊ : ℝ≥0∞)) from rfl,
    integrable_withDensity_iff_integrable_coe_smul₀ hf.nnnorm.aemeasurable] at hpow
  exact hpow

private theorem spectral_moment_deriv (f : ℝ → ℂ) (hf : Measurable f) {a : ℝ}
    (weights : ∀ b ∈ Ioo 0 a, Integrable (fun t : ℝ => Real.exp (b*t) • f t))
    (k : ℕ) (z : ℂ) (hz : z.re ∈ Ioo 0 a) :
    HasDerivAt (spectralMoment f k) (spectralMoment f (k+1) z) z := by
  let K (j : ℕ) (w : ℂ) (t : ℝ) := (t:ℂ)^j * Complex.exp (w * (t:ℂ)) * f t
  have hmeas (j : ℕ) (w : ℂ) : AEStronglyMeasurable (K j w) volume := by
    dsimp [K]; fun_prop
  have hnorm (j : ℕ) (w : ℂ) (t : ℝ) : ‖K j w t‖ = ‖f t‖ * (|t|^j * Real.exp (w.re*t)) := by
    simp only [K, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  let l := z.re/2
  let u := (z.re+a)/2
  have hl : l ∈ Ioo 0 a := by constructor <;> dsimp [l] <;> linarith [hz.1,hz.2]
  have hu : u ∈ Ioo 0 a := by constructor <;> dsimp [u] <;> linarith [hz.1,hz.2]
  let U := Complex.re ⁻¹' Ioo l u
  have hU : U ∈ 𝓝 z := (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
    (show l < z.re ∧ z.re < u by dsimp [l,u]; constructor <;> linarith [hz.1,hz.2])
  have hint : Integrable (K k z) := (spectral_bound f hf weights hz k).mono' (hmeas _ _)
    (ae_of_all _ fun t => (hnorm k z t).le)
  have hbound := (spectral_bound f hf weights hl (k+1)).add (spectral_bound f hf weights hu (k+1))
  have hbnd : ∀ᵐ t : ℝ, ∀ w ∈ U, ‖K (k+1) w t‖ ≤
      ‖f t‖ * (|t|^(k+1) * Real.exp (l*t)) + ‖f t‖ * (|t|^(k+1) * Real.exp (u*t)) := by
    refine ae_of_all _ fun t w hw => ?_
    change l < w.re ∧ w.re < u at hw
    rw [hnorm]
    rcases le_total 0 t with ht | ht
    · apply le_add_of_nonneg_of_le (by positivity)
      gcongr
      exact hw.2.le
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hw.1.le ht)
  have hd : ∀ᵐ t : ℝ, ∀ w ∈ U, HasDerivAt (fun v => K k v t) (K (k+1) w t) w := by
    refine ae_of_all _ fun t w _ => ?_
    have d := (((hasDerivAt_mul_const (x:=w) (t:ℂ)).cexp).const_mul ((t:ℂ)^k)).mul_const (f t)
    change HasDerivAt (fun v : ℂ => (t:ℂ)^k * Complex.exp (v * (t:ℂ)) * f t) _ w
    apply d.congr_deriv
    simp only [K,pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (.of_forall (hmeas k)) hint (hmeas _ _) hbnd hbound hd).2

/-- Taking derivatives inside the strip recovers Laplace moments from the transform. -/
theorem bilateral_deriv (f : ℝ → ℂ) (hf : Measurable f) {a : ℝ}
    (weights : ∀ b ∈ Ioo 0 a, Integrable (fun t : ℝ => Real.exp (b*t) • f t))
    (k : ℕ) {z : ℂ} (hz : z.re ∈ Ioo 0 a) :
    iteratedDeriv k (bilateral f) z = spectralMoment f k z := by
  induction k generalizing z with
  | zero => simp [bilateral, spectralMoment]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (bilateral f) =ᶠ[𝓝 z] spectralMoment f k := by
      filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz] with w hw
      exact ih hw
    exact heq.deriv_eq.trans (spectral_moment_deriv f hf weights k z hz).deriv

theorem real_spectral_moment (f : ℝ → ℂ) (k : ℕ) (b : ℝ) :
    spectralMoment f k (b : ℂ) = ∫ t : ℝ, (Real.exp (b*t) * t^k) • f t := by
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
  ring

end MO415502

open MeasureTheory Filter Set
open scoped Topology

namespace MO415502

theorem derivative_boundary_limits (f : ℝ → ℂ) (hf : Integrable f) (hm : Measurable f)
    (a ν : ℝ) (ha : 0 < a) (C : ℂ) (hC : C ≠ 0)
    (htail : Tendsto (fun t : ℝ => f t / ((Real.exp (-a*t)*t^(-ν) : ℝ) : ℂ)) atTop (𝓝 C)) :
    ∀ k : ℕ, ν < (k : ℝ)+1 →
      Tendsto (fun s : ℝ => s^((k:ℝ)+1-ν) • iteratedDeriv k (bilateral f) ((a-s:ℝ):ℂ))
        (𝓝[>]0) (𝓝 (Real.Gamma ((k:ℝ)+1-ν) • C)) := by
  have weights : ∀ b ∈ Ioo 0 a, Integrable (fun t : ℝ => Real.exp (b*t) • f t) :=
    fun b hb => (normalized_tail_abscissa hf ha hC htail hb.1 hb.2.ne).2 hb.2
  obtain ⟨T,hT,hpos⟩ := positive_tail_moment_limit f hm a ν C htail
  intro k hk
  have hq : 0 < (k:ℝ)+1-ν := sub_pos.mpr hk
  obtain ⟨K,_,hI⟩ := integrableOn_left_moment_uniform f hf ha hT k
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>]0, s ∈ Ioo 0 (a/2) :=
    by
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
        eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (half_pos ha))] with s h1 h2
      exact ⟨h1,h2⟩
  have hboth := (tendsto_scaled_left_moment f hf ha hT hq k).add (hpos k hk).2
  rw [zero_add] at hboth
  refine hboth.congr' ?_
  filter_upwards [hsmall,(hpos k hk).1] with s hs hright
  have hin : (a-s:ℝ) ∈ Ioo 0 a := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rw [bilateral_deriv f hm weights k (show ((a-s:ℝ):ℂ).re ∈ Ioo 0 a from hin),
    real_spectral_moment, ← smul_add]
  congr 1
  let m := fun t : ℝ => (Real.exp ((a-s)*t)*t^k) • f t
  have hleft : IntegrableOn m (Iic T) := (hI s hs).1
  have hall : Integrable m := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a:=T), integrableOn_union]
    exact ⟨hleft,hright⟩
  simpa only [compl_Iic] using integral_add_compl (s:=Iic T) measurableSet_Iic hall

/-- The ratio eliminates the unknown amplitude and identifies the order of the singularity. -/
theorem derivative_boundary_ratio (f : ℝ → ℂ) (hf : Integrable f) (hm : Measurable f)
    (a ν : ℝ) (ha : 0 < a) (C : ℂ) (hC : C ≠ 0)
    (htail : Tendsto (fun t : ℝ => f t / ((Real.exp (-a*t)*t^(-ν) : ℝ) : ℂ)) atTop (𝓝 C))
    (k : ℕ) (hk : ν < (k : ℝ)+1) :
    Tendsto (fun s : ℝ => (s:ℂ) * iteratedDeriv (k+1) (bilateral f) ((a-s:ℝ):ℂ) /
      iteratedDeriv k (bilateral f) ((a-s:ℝ):ℂ)) (𝓝[>]0) (𝓝 (((k:ℝ)+1-ν:ℝ):ℂ)) := by
  let q := (k:ℝ)+1-ν
  have hq : 0 < q := sub_pos.mpr hk
  let M (j : ℕ) (s : ℝ) := iteratedDeriv j (bilateral f) ((a-s:ℝ):ℂ)
  have h0 : Tendsto (fun s : ℝ => ((s^q:ℝ):ℂ)*M k s) (𝓝[>]0) (𝓝 ((Real.Gamma q:ℂ)*C)) := by
    simpa only [Complex.real_smul] using derivative_boundary_limits f hf hm a ν ha C hC htail k hk
  have he : ((k+1:ℕ):ℝ)+1-ν = q+1 := by dsimp [q]; push_cast; ring
  have h1 : Tendsto (fun s : ℝ => ((s^(q+1):ℝ):ℂ)*M (k+1) s) (𝓝[>]0) (𝓝 ((Real.Gamma (q+1):ℂ)*C)) := by
    have hk' : ν < ((k+1:ℕ):ℝ)+1 := by push_cast; linarith
    simpa only [he,Complex.real_smul] using derivative_boundary_limits f hf hm a ν ha C hC htail (k+1) hk'
  have hGa : (Real.Gamma q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hq).ne'
  have hr := h1.div h0 (mul_ne_zero hGa hC)
  have hval : (Real.Gamma (q+1):ℂ)*C / ((Real.Gamma q:ℂ)*C) = (q:ℂ) := by
    rw [Real.Gamma_add_one hq.ne',Complex.ofReal_mul]
    field_simp
  rw [hval] at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
  have hsp : 0 < s := hs
  have hsq : ((s^q:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hsp _).ne'
  change ((s^(q+1):ℝ):ℂ)*M (k+1) s / (((s^q:ℝ):ℂ)*M k s) = (s:ℂ) * M (k+1) s / M k s
  rw [Real.rpow_add_one hsp.ne', Complex.ofReal_mul]
  by_cases hzero : M k s = 0
  · simp [hzero]
  · field_simp

end MO415502

open Filter Set MeasureTheory
open scoped Topology

namespace MO415502

theorem bilateral_imaginary_axis (f : ℝ → ℂ) (ω : ℝ) :
    bilateral f (Complex.I * (ω:ℂ)) =
      ∫ t : ℝ, f t * Complex.exp (Complex.I * (ω:ℂ) * (t:ℂ)) := by
  unfold bilateral
  apply integral_congr_ae
  exact ae_of_all _ (fun t => mul_comm _ _)

theorem bilateral_analytic_strip (f : ℝ → ℂ) (hm : Measurable f) {a : ℝ}
    (weights : ∀ b ∈ Ioo 0 a, Integrable (fun t : ℝ => Real.exp (b*t) • f t)) :
    AnalyticOnNhd ℂ (bilateral f) (Complex.re ⁻¹' Ioo 0 a) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_Ioo.preimage Complex.continuous_re)
  intro z hz
  have hd := (spectral_moment_deriv f hm weights 0 z hz).differentiableAt
  have he : spectralMoment f 0 = bilateral f := by
    funext w
    simp [spectralMoment, bilateral]
  rw [he] at hd
  exact hd.differentiableWithinAt

/-- An analytic germ agreeing with the transform on the neighboring open strip
would have every derivative bounded along the real approach from the left. -/
theorem bilateral_no_extension (f : ℝ → ℂ) (hf : Integrable f) (hm : Measurable f)
    (a ν : ℝ) (ha : 0 < a) (C : ℂ) (hC : C ≠ 0)
    (htail : Tendsto (fun t : ℝ => f t / ((Real.exp (-a*t)*t^(-ν) : ℝ) : ℂ)) atTop (𝓝 C))
    (U : Set ℂ) (hU : IsOpen U) (haU : (a:ℂ) ∈ U) (G : ℂ → ℂ) (hG : AnalyticAt ℂ G (a:ℂ)) :
    ¬ EqOn G (bilateral f) (U ∩ Complex.re ⁻¹' Ioo 0 a) := by
  intro hmatch
  obtain ⟨k,hk₀⟩ := exists_nat_gt ν
  have hk : ν < (k:ℝ)+1 := by linarith
  let q := (k:ℝ)+1-ν
  have hq : 0 < q := sub_pos.mpr hk
  have hD (j : ℕ) : AnalyticAt ℂ (iteratedDeriv j G) (a:ℂ) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hG
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv
  let z (s : ℝ) : ℂ := ((a-s : ℝ) : ℂ)
  have hz : Tendsto z (𝓝[>]0) (𝓝 (a:ℂ)) := by
    have hc : Continuous z := by dsimp [z]; fun_prop
    have hz0 : Tendsto z (𝓝 0) (𝓝 (z 0)) := hc.continuousAt
    simpa only [z,sub_zero] using hz0.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hside : ∀ᶠ s : ℝ in 𝓝[>]0, z s ∈ U ∩ Complex.re ⁻¹' Ioo 0 a := by
    filter_upwards [hz (hU.mem_nhds haU),self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha)] with s hsu hsp hsa
    exact ⟨hsu,show 0 < a-s ∧ a-s < a from ⟨sub_pos.mpr hsa,sub_lt_self a hsp⟩⟩
  have heq : (fun s : ℝ => iteratedDeriv k (bilateral f) (z s)) =ᶠ[𝓝[>]0]
      (fun s : ℝ => iteratedDeriv k G (z s)) := by
    filter_upwards [hside] with s hs
    apply Filter.EventuallyEq.iteratedDeriv_eq k
    filter_upwards [(hU.inter (isOpen_Ioo.preimage Complex.continuous_re)).mem_nhds hs] with w hw
    exact (hmatch hw).symm
  have hDlim : Tendsto (fun s : ℝ => iteratedDeriv k (bilateral f) (z s))
      (𝓝[>]0) (𝓝 (iteratedDeriv k G (a:ℂ))) :=
    ((hD k).continuousAt.tendsto.comp hz).congr' heq.symm
  have hs0 : Tendsto (fun s : ℝ => s) (𝓝[>]0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun s : ℝ => s^q • iteratedDeriv k (bilateral f) (z s))
      (𝓝[>]0) (𝓝 (0:ℂ)) := by
    simpa only [zero_smul] using (hs0.rpow_const_nhds_zero hq).smul hDlim
  have hactual : Tendsto (fun s : ℝ => s^q • iteratedDeriv k (bilateral f) (z s))
      (𝓝[>]0) (𝓝 (Real.Gamma q • C)) := derivative_boundary_limits f hf hm a ν ha C hC htail k hk
  exact (smul_ne_zero (Real.Gamma_pos_of_pos hq).ne' hC) (tendsto_nhds_unique hactual hzero)

end MO415502

open Filter
open scoped Topology

namespace MO415502

theorem normalized_of_source_bound (u : ℝ → ℂ) (C : ℂ)
    (h : ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in atTop,
      ‖u t - C‖ ≤ ‖C‖ * K * t ^ (-μ)) : Tendsto u atTop (𝓝 C) := by
  obtain ⟨μ, hμ, K, _, hK⟩ := h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) hK
  simpa only [mul_zero] using (tendsto_const_nhds (x := ‖C‖ * K)).mul (tendsto_rpow_neg_atTop hμ)

end MO415502

open MeasureTheory Set Real
open scoped FourierTransform SchwartzMap ContDiff

namespace MO415502

/-- Mathlib's unit-frequency Fourier convention and the angular-frequency spectrum. -/
theorem fourier_eq_bilateral_frequency (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = bilateral f (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, bilateral]
  apply integral_congr_ae
  filter_upwards with x
  have harg : ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I =
      (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) * (x : ℂ) := by
    push_cast
    ring
  simp only [smul_eq_mul, harg]

/-- Recover the pairing with a Schwartz test from the values on the imaginary axis. -/
theorem schwartz_window_from_spectrum (f : ℝ → ℂ) (hf : Integrable f) (v : 𝓢(ℝ, ℂ)) :
    (∫ x : ℝ, f x * v x) =
      ∫ ξ : ℝ, bilateral f (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) * (𝓕⁻ v) ξ := by
  let u : 𝓢(ℝ, ℂ) := 𝓕⁻ v
  have pair : (∫ ξ : ℝ, 𝓕 f ξ * u ξ) = ∫ x : ℝ, f x * (𝓕 u) x := by
    simpa [smul_eq_mul] using!
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner hf u.integrable)
  have hu : 𝓕 u = v := FourierTransform.fourier_fourierInv_eq v
  rw [hu] at pair
  simpa only [fourier_eq_bilateral_frequency, u] using pair.symm

/-- The translated real window can be fixed in advance, independently of the signal. -/
theorem translated_window_from_spectrum (f : ℝ → ℂ) (hf : Integrable f)
    (φ : ℝ → ℝ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) (t : ℝ) :
    (∫ x : ℝ, f x * (φ (x-t) : ℂ)) =
      ∫ ξ : ℝ, bilateral f (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) *
        (𝓕⁻ (fun x : ℝ => (φ (x-t) : ℂ))) ξ := by
  have hc' : HasCompactSupport (fun x : ℝ => (φ (x-t) : ℂ)) :=
    (hc.comp_homeomorph (Homeomorph.subRight t)).comp_left Complex.ofReal_zero
  have hs' : ContDiff ℝ ∞ (fun x : ℝ => (φ (x-t) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hs.comp (contDiff_id.sub contDiff_const))
  let v : 𝓢(ℝ, ℂ) := hc'.toSchwartzMap hs'
  calc
    _ = ∫ x : ℝ, f x * v x := rfl
    _ = ∫ ξ : ℝ, bilateral f (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) *
          (𝓕⁻ v) ξ := schwartz_window_from_spectrum f hf v
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with ξ
      exact congrArg (fun w => bilateral f (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) * w)
        (congrFun (SchwartzMap.fourierInv_coe v) ξ)

/-- For windows supported on the unit interval, this is exactly the local statistic
`∫ u ∈ [0,1], φ(u) f(t+u)`. Only the Fourier spectrum of the signal enters the right side. -/
theorem interval_window_from_spectrum (f : ℝ → ℂ) (hf : Integrable f)
    (φ : ℝ → ℝ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
    (hsupp : Function.support φ ⊆ Icc (0 : ℝ) 1) (t : ℝ) :
    (∫ u : ℝ in Icc 0 1, (φ u : ℂ) * f (t+u)) =
      ∫ ξ : ℝ, bilateral f (Complex.I * ((-2 * Real.pi * ξ : ℝ) : ℂ)) *
        (𝓕⁻ (fun x : ℝ => (φ (x-t) : ℂ))) ξ := by
  calc
    _ = ∫ u : ℝ, (φ u : ℂ) * f (t+u) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      have hz : φ u = 0 := not_ne_iff.mp (fun h => hu (hsupp h))
      simp [hz]
    _ = ∫ x : ℝ, f x * (φ (x-t) : ℂ) := by
      simpa only [add_sub_cancel_left, mul_comm] using
        (integral_add_left_eq_self (μ := (volume : Measure ℝ))
          (fun x : ℝ => f x * (φ (x-t) : ℂ)) t)
    _ = _ := translated_window_from_spectrum f hf φ hc hs t

end MO415502

open Filter MeasureTheory Set
open scoped Topology

namespace MO415502

/-- The coefficient in the window limit is nonzero for a nonnegative,
nontrivial window, even when the exponential parameter is negative. -/
theorem window_tilt_pos (φ : ℝ → ℝ) (hφ : Continuous φ) (a : ℝ)
    (hn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ φ u) (hi : 0 < ∫ u : ℝ in Icc 0 1, φ u) :
    0 < ∫ u : ℝ in Icc 0 1, φ u * Real.exp (-a*u) := by
  have hw : Continuous (fun u : ℝ => φ u * Real.exp (-a*u)) := by fun_prop
  have hsmall : Continuous (fun u : ℝ => Real.exp (-|a|) * φ u) := by fun_prop
  calc
    0 < Real.exp (-|a|) * ∫ u : ℝ in Icc 0 1, φ u := mul_pos (Real.exp_pos _) hi
    _ = ∫ u : ℝ in Icc 0 1, Real.exp (-|a|) * φ u := (integral_const_mul _ _).symm
    _ ≤ _ := by
      apply setIntegral_mono_on hsmall.continuousOn.integrableOn_Icc
        hw.continuousOn.integrableOn_Icc measurableSet_Icc
      intro u hu
      have hau : a*u ≤ |a| :=
        (mul_le_mul_of_nonneg_right (le_abs_self a) hu.1).trans
          (by simpa using mul_le_mul_of_nonneg_left hu.2 (abs_nonneg a))
      rw [mul_comm (Real.exp (-|a|))]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by simpa only [neg_mul] using neg_le_neg hau)) (hn u hu)

/-- Moving a compact window to the right preserves a prescribed leading
exponential-power tail, with coefficient equal to the tilted window integral. -/
theorem normalized_window_limit (f : ℝ → ℂ) (hf : Measurable f) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (a ν : ℝ) (C : ℂ)
    (htail : Tendsto (fun t : ℝ => f t / (↑(Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ))
      atTop (𝓝 C)) :
    Tendsto (fun t : ℝ => (∫ u : ℝ in Icc 0 1, (φ u : ℂ) * f (t+u)) /
      (↑(Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ))
      atTop (𝓝 ((↑(∫ u : ℝ in Icc 0 1, φ u * Real.exp (-a*u)) : ℂ) * C)) := by
  let D (t : ℝ) := Real.exp (-a*t) * t^(-ν)
  let v (t : ℝ) := f t / (D t : ℂ)
  let W (u : ℝ) := φ u * Real.exp (-a*u)
  let X (t u : ℝ) := (1 + u/t)^(-ν)
  let F (t u : ℝ) := (W u : ℂ) * (X t u : ℂ) * v (t+u)
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  have hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hv : Tendsto v atTop (𝓝 C) := htail
  have hm : Measurable v := by dsimp only [v,D]; fun_prop
  have hw : Continuous W := by dsimp only [W]; fun_prop
  have hfm (t : ℝ) : Measurable (F t) := by dsimp only [F,X]; fun_prop
  have close : ∀ᶠ t : ℝ in atTop, ‖v t‖ < ‖C‖ + 1 :=
    hv.norm.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 close
  have hbint : Integrable (fun u => |W u| * (2:ℝ)^|ν| * (‖C‖+1)) μ := by
    have hc : Continuous (fun u : ℝ => |W u| * (2:ℝ)^|ν| * (‖C‖+1)) := by fun_prop
    exact hc.continuousOn.integrableOn_Icc
  have hlim : Tendsto (fun t => ∫ u, F t u ∂μ) atTop (𝓝 (∫ u, (W u : ℂ)*C ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => |W u| * (2:ℝ)^|ν| * (‖C‖+1)) (.of_forall fun t => (hfm t).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (max (1:ℝ) T)] with t ht
      filter_upwards [hμ] with u hu
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have htpos : 0 < t := zero_lt_one.trans_le ht1
      have htu : T ≤ t+u := ((le_max_right _ _).trans ht).trans (le_add_of_nonneg_right hu.1)
      have h1 : 1 ≤ 1 + u/t := le_add_of_nonneg_right (div_nonneg hu.1 htpos.le)
      have h2 : 1 + u/t ≤ 2 := by
        have : u/t ≤ 1 := (div_le_one htpos).mpr (hu.2.trans ht1)
        linarith
      have hx : 0 ≤ X t u := Real.rpow_nonneg (zero_le_one.trans h1) _
      have hxb : X t u ≤ (2:ℝ)^|ν| :=
        (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_abs ν)).trans
          (Real.rpow_le_rpow (zero_le_one.trans h1) h2 (abs_nonneg ν))
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxb (abs_nonneg _)) (hT _ htu).le
        (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _))
    · exact hbint
    · filter_upwards [hμ] with u hu
      have hshift : Tendsto (fun t : ℝ => t+u) atTop atTop :=
        tendsto_atTop_mono (fun t : ℝ => le_add_of_nonneg_right hu.1) tendsto_id
      have hdiv : Tendsto (fun t : ℝ => u/t) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds (x := u)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      have hbase : Tendsto (fun t : ℝ => 1+u/t) atTop (𝓝 1) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add hdiv
      have hpow : Tendsto (fun t => X t u) atTop (𝓝 1) := by
        simpa only [X, Real.one_rpow, Function.comp_def] using
          (Real.continuousAt_rpow_const 1 (-ν) (Or.inl one_ne_zero)).tendsto.comp hbase
      have hpowC := Complex.continuous_ofReal.continuousAt.tendsto.comp hpow
      simpa only [F, Function.comp_apply, Complex.ofReal_one, mul_one] using
        ((tendsto_const_nhds (x := (W u : ℂ))).mul hpowC).mul (hv.comp hshift)
  rw [integral_mul_const, integral_complex_ofReal (f := W)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (∫ u : ℝ in Icc 0 1, F t u) = (∫ u : ℝ in Icc 0 1, (φ u : ℂ)*f (t+u)) / (D t : ℂ)
  rw [← integral_div]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  have htu : 0 < t+u := add_pos_of_pos_of_nonneg ht hu.1
  have hr : 0 ≤ 1+u/t := add_nonneg zero_le_one (div_nonneg hu.1 ht.le)
  have hsplit : t+u = t*(1+u/t) := by field_simp [ht.ne'] <;> ring
  have hpow : (t+u)^(-ν) = t^(-ν) * X t u := by
    calc
      _ = (t*(1+u/t))^(-ν) := congrArg (fun x : ℝ => x^(-ν)) hsplit
      _ = _ := Real.mul_rpow ht.le hr
  have hexp : Real.exp (-a*(t+u)) = Real.exp (-a*t)*Real.exp (-a*u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hD : D (t+u) = D t * (Real.exp (-a*u) * X t u) := by
    dsimp only [D]
    rw [hpow,hexp]; ring
  have hne {x : ℝ} (hx : 0 < x) : (D x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)).ne'
  have heq : v (t+u) * (D (t+u) : ℂ) = f (t+u) := div_mul_cancel₀ _ (hne htu)
  apply (eq_div_iff (hne ht)).2
  rw [← heq, hD]
  simp only [F, W, Complex.ofReal_mul]
  ring

end MO415502

open Filter MeasureTheory Set
open scoped Topology
namespace MO415502

/-- A smooth, nonnegative unit-mass averaging window supported in [0,1]. -/
noncomputable def unitBump : ContDiffBump (1 / 2 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

noncomputable def unitWindow : ℝ → ℝ := unitBump.normed volume

theorem window_support : Function.support unitWindow ⊆ Icc (0:ℝ) 1 := by
  rw [unitWindow, unitBump.support_normed_eq]
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  change -(1/2:ℝ) < x-1/2 ∧ x-1/2 < 1/2 at hx
  constructor <;> linarith [hx.1,hx.2]

theorem window_integral : (∫ u : ℝ in Icc 0 1, unitWindow u) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hn
    exact hx (window_support hn))]
  exact unitBump.integral_normed

theorem window_tilt_ne_zero (a : ℝ) :
    0 < ∫ u : ℝ in Icc 0 1, unitWindow u * Real.exp (-a*u) :=
  window_tilt_pos unitWindow unitBump.continuous_normed a (fun u _ => unitBump.nonneg_normed u)
    (by rw [window_integral]; norm_num)

end MO415502

open Filter
open scoped Topology

namespace MO415502

/-- The positive slack lets a condition on frequency observations express a closed error bound. -/
theorem bound_iff_observed (M : ℕ → ℂ) (z d C : ℂ) (B : ℝ) (h : Tendsto M atTop (𝓝 z)) :
    ‖z / d - C‖ ≤ B ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ‖M n / d - C‖ ≤ B + ε := by
  have hV : Tendsto (fun n => ‖M n / d - C‖) atTop (𝓝 ‖z / d - C‖) :=
    ((h.div_const d).sub_const C).norm
  constructor
  · intro hB ε hε
    exact (hV.eventually_lt_const (by linarith : ‖z / d - C‖ < B + ε)).mono (fun _ hn => hn.le)
  · intro hB
    by_contra! hlt
    have hε : 0 < (‖z / d - C‖ - B) / 2 := by linarith
    have hh := le_of_tendsto hV (hB _ hε)
    linarith

end MO415502

open Filter MeasureTheory
open scoped Convolution Topology

namespace MO415502

noncomputable def shrinkingBump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1 / ((n : ℝ) + 1)) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- A continuous signal is determined pointwise by its observations against
the unit-mass bumps centered at t. No global integrability of f is required. -/
theorem shrinkingBump_observation_tendsto (f : ℝ → ℂ) (hf : Continuous f) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ x : ℝ, f x * ((shrinkingBump n).normed volume (x - t) : ℂ))
      atTop (𝓝 (f t)) := by
  have hr : Tendsto (fun n : ℕ => (shrinkingBump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hr hf t).congr
    (fun n => ?_)
  rw [convolution_lsmul_swap]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    have hev : (shrinkingBump n).normed volume (t - x) =
        (shrinkingBump n).normed volume (x - t) := by
      simpa only [neg_sub] using (shrinkingBump n).normed_neg (μ := volume) (x - t)
    change (shrinkingBump n).normed volume (t-x) • f x = f x * _
    rw [hev, Complex.real_smul, mul_comm])

end MO415502

open Filter MeasureTheory Set
open scoped Topology FourierTransform
open OMA.S_mo_415502

namespace MO415502Answer

private theorem observed_value (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f) (t : ℝ) :
    Tendsto (fun n => observe (frequency f) ((shrinkingBump n).normed volume) t) atTop (𝓝 (f t)) := by
  refine (MO415502.shrinkingBump_observation_tendsto f hf t).congr (fun n => ?_)
  exact MO415502.translated_window_from_spectrum f hi ((shrinkingBump n).normed volume)
    (shrinkingBump n).hasCompactSupport_normed (shrinkingBump n).contDiff_normed t

theorem continuous_tail_iff (f : ℝ → ℂ) (hf : Continuous f) (hi : Integrable f)
    (a ν : ℝ) (C : ℂ) : HasSourceTail f a ν C ↔ HasFrequencyTail (frequency f) a ν C := by
  have test (t μ K : ℝ) :=
    MO415502.bound_iff_observed (fun n => observe (frequency f) ((shrinkingBump n).normed volume) t)
      (f t) ((Real.exp (-a*t) * t ^ (-ν) : ℝ) : ℂ) C (‖C‖ * K * t ^ (-μ)) (observed_value f hf hi t)
  constructor
  · rintro ⟨μ,hμ,K,hK,h⟩
    refine ⟨μ,hμ,K,hK,?_⟩
    filter_upwards [h] with t ht
    exact (test t μ K).mp ht
  · rintro ⟨μ,hμ,K,hK,h⟩
    refine ⟨μ,hμ,K,hK,?_⟩
    filter_upwards [h] with t ht
    exact (test t μ K).mpr ht

theorem fixed_window_tail (f : ℝ → ℂ) (hi : Integrable f) (hm : Measurable f) (a ν : ℝ)
    (C : ℂ) (h : HasLeadingTail f a ν C) :
    HasLeadingTail (observe (frequency f) unitWindow) a ν ((tilt a : ℂ) * C) := by
  refine (MO415502.normalized_window_limit f hm unitWindow unitBump.continuous_normed a ν C h).congr
    (fun t => ?_)
  exact congrArg (fun z : ℂ => z / ((Real.exp (-a*t)*t^(-ν) : ℝ) : ℂ))
    (MO415502.interval_window_from_spectrum f hi unitWindow unitBump.hasCompactSupport_normed
      unitBump.contDiff_normed MO415502.window_support t)

end MO415502Answer

theorem OMA.solution : type_of% @OMA.S_mo_415502.main := by
  refine ⟨?_, MO415502.contrast, ?_, MO415502.recover_from_normalized_tail, ?_,
    MO415502Answer.continuous_tail_iff, ?_⟩
  · intro r a hr ha
    exact ⟨MO415502.integrable_gammaKernel hr ha, fun freq : ℝ => MO415502.positive_gamma_transform r a freq hr ha⟩
  · intro f a ν C h
    exact MO415502.normalized_of_source_bound (normalized f a ν) C h
  · intro f hf hm a ν ha C hC h
    have weights : ∀ b ∈ Ioo 0 a, Integrable (fun t : ℝ => Real.exp (b*t) • f t) :=
      fun b hb => (MO415502.normalized_tail_abscissa hf ha hC h hb.1 hb.2.ne).2 hb.2
    refine ⟨MO415502.bilateral_analytic_strip f hm weights,
      MO415502.bilateral_no_extension f hf hm a ν ha C hC h,
      fun b hb hne => MO415502.normalized_tail_abscissa hf ha hC h hb hne, ?_⟩
    intro k hk
    exact ⟨MO415502.derivative_boundary_limits f hf hm a ν ha C hC h k hk,
      MO415502.derivative_boundary_ratio f hf hm a ν ha C hC h k hk⟩
  · intro f hi hm a ν C hC h
    have ht : 0 < tilt a := MO415502.window_tilt_ne_zero a
    have hc : (tilt a : ℂ) * C ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hC
    have hlim := MO415502Answer.fixed_window_tail f hi hm a ν C h
    have rates := MO415502.recover_from_normalized_tail _ a ν _ hc hlim
    exact ⟨ht, hlim, rates.1, rates.2.1⟩
