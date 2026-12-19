import OMAStatements.S_mo_206366
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp

open MeasureTheory Set
open scoped FourierTransform Interval

namespace CWSpectral

noncomputable def window : ℝ → ℂ :=
  (Icc (0 : ℝ) 1).indicator (fun _ => 1)

noncomputable def phaseScale : ℂ := ((-2 * Real.pi : ℝ) : ℂ) * Complex.I

noncomputable def spectralWindow (x : ℝ) : ℂ :=
  ((|x| ^ (1 / 4 : ℝ) : ℝ) : ℂ) * 𝓕 window x

theorem window_memLp_one : MemLp window 1 volume := by
  unfold window
  exact memLp_indicator_const _ measurableSet_Icc _ (Or.inr (by simp))

theorem window_transform_continuous : Continuous (𝓕 window) := by
  rw [← Real.fourierTransform_toLp window_memLp_one]
  exact (Real.Lp.fourierTransform (window_memLp_one.toLp window)).continuous

theorem window_transform_formula (x : ℝ) (hx : x ≠ 0) :
    𝓕 window x = (Complex.exp (phaseScale * (x : ℂ)) - 1) / (phaseScale * (x : ℂ)) := by
  have hreal : -2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hscale : phaseScale ≠ 0 := by
    unfold phaseScale
    exact mul_ne_zero (by exact_mod_cast hreal) Complex.I_ne_zero
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hc : phaseScale * (x : ℂ) ≠ 0 := mul_ne_zero hscale hx'
  calc
    𝓕 window x = ∫ v : ℝ in Icc (0 : ℝ) 1,
        Complex.exp ((phaseScale * (x : ℂ)) * (v : ℂ)) := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun v => by
        by_cases hv : v ∈ Icc (0 : ℝ) 1
        · simp only [window, indicator_of_mem hv, smul_eq_mul, mul_one]
          congr 1
          simp only [phaseScale, Complex.ofReal_mul]
          ring
        · simp [window, hv]
    _ = ∫ v in (0 : ℝ)..1, Complex.exp ((phaseScale * (x : ℂ)) * (v : ℂ)) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
    _ = _ := by rw [integral_exp_mul_complex hc]; simp

theorem window_transform_tail (x : ℝ) (hx : x ≠ 0) :
    ‖𝓕 window x‖ ≤ (2 / ‖phaseScale‖) / |x| := by
  rw [window_transform_formula x hx, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hphase : ‖Complex.exp (phaseScale * (x : ℂ))‖ = 1 := by
    have heq : phaseScale * (x : ℂ) = ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      simp only [phaseScale, Complex.ofReal_mul]
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (phaseScale * (x : ℂ)) - 1‖ ≤ 2 :=
    (norm_sub_le _ 1).trans (by rw [hphase, norm_one] <;> norm_num)
  rw [div_div]
  exact div_le_div_of_nonneg_right hnum (mul_nonneg (norm_nonneg _) (abs_nonneg _))

theorem weighted_tail_sq {z : ℂ} {x C s : ℝ} (hx : x ≠ 0) (ht : ‖z‖ ≤ C / |x|) :
    ‖((|x| ^ s : ℝ) : ℂ) * z‖ ^ 2 ≤ C ^ 2 * |x| ^ ((s - 1) * 2) := by
  have hx' : |x| ≠ 0 := (abs_pos.mpr hx).ne'
  have hnon : 0 ≤ |x| ^ s := Real.rpow_nonneg (abs_nonneg _) _
  have hnorm : ‖((|x| ^ s : ℝ) : ℂ) * z‖ ≤ C * |x| ^ (s - 1) := by
    calc
      ‖((|x| ^ s : ℝ) : ℂ) * z‖ = |x| ^ s * ‖z‖ := by
        simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnon]
      _ ≤ |x| ^ s * (C / |x|) := mul_le_mul_of_nonneg_left ht hnon
      _ = C * |x| ^ (s - 1) := by
        rw [Real.rpow_sub_one hx']
        simp only [div_eq_mul_inv]
        ring
  have hrp : (|x| ^ (s - 1)) ^ (2 : ℕ) = |x| ^ ((s - 1) * 2) := by
    simpa using (Real.rpow_mul_natCast (abs_nonneg x) (s - 1) 2).symm
  calc
    _ ≤ (C * |x| ^ (s - 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ := by rw [mul_pow, hrp]

private theorem integrable_positive_tail {H : ℝ → ℝ} {D a : ℝ}
    (hH : Continuous H) (ha : a < -1)
    (htail : ∀ x : ℝ, x ≠ 0 → ‖H x‖ ≤ D * |x| ^ a) :
    IntegrableOn H (Ioi 1) (volume : Measure ℝ) := by
  have hp : IntegrableOn (fun x : ℝ => x ^ a) (Ioi 1) (volume : Measure ℝ) :=
    integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  have hpD : Integrable (fun x : ℝ => D * x ^ a)
      ((volume : Measure ℝ).restrict (Ioi 1)) := hp.const_mul D
  have hm : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi 1), ‖H x‖ ≤ D * x ^ a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    simpa only [abs_of_pos hx'] using htail x hx'.ne'
  exact hpD.mono' hH.aestronglyMeasurable hm

private theorem integrable_reflected_power {a : ℝ} (ha : a < -1) :
    IntegrableOn (fun x : ℝ => (-x) ^ a) (Iio (-1)) (volume : Measure ℝ) := by
  have hp : IntegrableOn (fun x : ℝ => x ^ a) (Ioi 1) (volume : Measure ℝ) :=
    integrableOn_Ioi_rpow_of_lt ha zero_lt_one
  have hreflect : IntegrableOn (fun x : ℝ => x ^ a) (Ioi (-(-1 : ℝ))) (volume : Measure ℝ) := by
    simpa only [neg_neg] using hp
  exact hreflect.comp_neg_Iio (c := -1)

private theorem integrable_negative_tail {H : ℝ → ℝ} {D a : ℝ}
    (hH : Continuous H) (ha : a < -1)
    (htail : ∀ x : ℝ, x ≠ 0 → ‖H x‖ ≤ D * |x| ^ a) :
    IntegrableOn H (Iio (-1)) (volume : Measure ℝ) := by
  have hnD : Integrable (fun x : ℝ => D * (-x) ^ a)
      ((volume : Measure ℝ).restrict (Iio (-1))) :=
    (integrable_reflected_power ha).const_mul D
  have hm : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Iio (-1)), ‖H x‖ ≤ D * (-x) ^ a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Iio] with x hx
    have hx' : x < 0 := hx.trans (by norm_num)
    simpa only [abs_of_neg hx'] using htail x hx'.ne
  exact hnD.mono' hH.aestronglyMeasurable hm

private theorem cover_real_interval : Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
  ext x
  simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
  rcases lt_or_ge x (-1) with hx | hx
  · exact Or.inl (Or.inl hx)
  rcases le_or_gt x 1 with hy | hy
  · exact Or.inl (Or.inr ⟨hx, hy⟩)
  · exact Or.inr hy

theorem integrable_of_tail_bound {H : ℝ → ℝ} {D a : ℝ}
    (hH : Continuous H) (ha : a < -1)
    (htail : ∀ x : ℝ, x ≠ 0 → ‖H x‖ ≤ D * |x| ^ a) :
    Integrable H volume := by
  have hl := integrable_negative_tail hH ha htail
  have hr := integrable_positive_tail hH ha htail
  have hc : IntegrableOn H (Icc (-1) 1) (volume : Measure ℝ) :=
    hH.continuousOn.integrableOn_compact isCompact_Icc
  have hlc : IntegrableOn H (Iio (-1) ∪ Icc (-1) 1) (volume : Measure ℝ) :=
    hl.union hc
  have hall : IntegrableOn H (Iio (-1) ∪ Icc (-1) 1 ∪ Ioi 1) (volume : Measure ℝ) :=
    hlc.union hr
  rw [cover_real_interval] at hall
  exact integrableOn_univ.mp hall

theorem memLp_weighted_of_tail {g : ℝ → ℂ} {C s : ℝ}
    (hg : Continuous g) (hs : 0 ≤ s) (hs' : s < 1 / 2)
    (ht : ∀ x : ℝ, x ≠ 0 → ‖g x‖ ≤ C / |x|) :
    MemLp (fun x : ℝ => ((|x| ^ s : ℝ) : ℂ) * g x) 2 volume := by
  let G : ℝ → ℂ := fun x => ((|x| ^ s : ℝ) : ℂ) * g x
  have hw : Continuous (fun x : ℝ => |x| ^ s) :=
    continuous_abs.rpow_const (fun _ => Or.inr hs)
  have hG : Continuous G := (Complex.continuous_ofReal.comp hw).mul hg
  change MemLp G 2 volume
  apply (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).2
  apply integrable_of_tail_bound (hG.norm.pow 2) (D := C ^ 2) (a := (s - 1) * 2)
    (by linarith)
  intro x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact weighted_tail_sq hx (ht x hx)

theorem memLp_fourier_window : MemLp (𝓕 window) 2 volume := by
  simpa using memLp_weighted_of_tail (s := 0) window_transform_continuous
    (by norm_num) (by norm_num) window_transform_tail

theorem memLp_spectralWindow : MemLp spectralWindow 2 volume :=
  memLp_weighted_of_tail (s := 1 / 4) window_transform_continuous
    (by norm_num) (by norm_num) window_transform_tail

end CWSpectral

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace SchwartzMap

namespace ChristWeinstein

/-- The Bochner Fourier integral agrees with Plancherel on their common domain.
This identifies the explicit transform used for the interval witness with the
standard Fourier multiplier in the original proposition. -/
theorem bochner_fourier_eq_plancherel {u : ℝ → ℂ}
    (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume)
    (hFourier : MemLp (𝓕 u) 2 volume) :
    𝓕 (hu₂.toLp u) = hFourier.toLp (𝓕 u) := by
  let embed := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
  have hinj : Function.Injective embed := by
    have hker : embed.ker = ⊥ := Lp.ker_toTemperedDistributionCLM_eq_bot
    exact LinearMap.ker_eq_bot.mp hker
  apply hinj
  change ((𝓕 (hu₂.toLp u) : Lp (α := ℝ) ℂ 2 volume) : 𝓢'(ℝ, ℂ)) =
    (hFourier.toLp (𝓕 u) : 𝓢'(ℝ, ℂ))
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext g
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  have hpair : (∫ x, (𝓕 u x) • g x) = ∫ x, u x • (𝓕 (g : ℝ → ℂ) x) := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hu₁ g.integrable
  calc
    _ = ∫ x, (𝓕 (g : ℝ → ℂ) x) • u x := by
      apply integral_congr_ae
      filter_upwards [hu₂.coeFn_toLp] with x hx
      simp [hx, SchwartzMap.fourier_coe]
    _ = ∫ x, g x • (𝓕 u x) := by
      simpa only [smul_eq_mul, mul_comm] using hpair.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hFourier.coeFn_toLp] with x hx
      rw [hx]

end ChristWeinstein

open MeasureTheory Set
open scoped FourierTransform ENNReal

namespace ChristWeinstein


def poly (z : ℂ) : ℂ := 3 * z ^ 2 - 2 * z ^ 3

theorem poly_deriv (z : ℂ) : deriv poly z = 6 * z - 6 * z ^ 2 := by
  have h := (((hasDerivAt_id z).pow 2).const_mul (3 : ℂ)).sub
    (((hasDerivAt_id z).pow 3).const_mul (2 : ℂ))
  have hf : poly = ((fun y : ℂ => 3 * (id ^ 2) y) - fun y => 2 * (id ^ 3) y) := by
    funext y
    simp [poly, Pi.sub_apply, Pi.pow_apply]
  have hd : 3 * ((↑(2 : ℕ) : ℂ) * id z ^ (2 - 1 : ℕ) * 1) -
      2 * ((↑(3 : ℕ) : ℂ) * id z ^ (3 - 1 : ℕ) * 1) = 6 * z - 6 * z ^ 2 := by
    norm_num [id] <;> ring
  rw [← hf, hd] at h
  exact h.deriv

theorem poly_comp_window : poly ∘ CWSpectral.window = CWSpectral.window := by
  classical
  funext x
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> norm_num [poly, CWSpectral.window, hx]

theorem deriv_poly_comp_window : deriv poly ∘ CWSpectral.window = 0 := by
  classical
  funext x
  by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> norm_num [poly_deriv, CWSpectral.window, hx]

/-- A witness to failure of Proposition 3.1 at a permitted choice of exponents:
s = 1/4, p = 4, q = 2, r = 4/3.  Its outer derivative vanishes on the range,
but the fractional derivative of the composition has strictly positive L^r seminorm. -/
theorem fractional_chain_rule_counterexample :
    ∃ (F : ℂ → ℂ) (u v : ℝ → ℂ)
      (hu : MemLp u 2 volume) (hv : MemLp v 2 volume),
      ContDiff ℂ 1 F ∧ F 0 = 0 ∧ MemLp u ∞ volume ∧
      IsFractionalDerivative (1 / 4) (hu.toLp u) (hv.toLp v) ∧
      F ∘ u = u ∧ deriv F ∘ u = 0 ∧
      MemLp (deriv F ∘ u) 4 volume ∧
      ∀ C : ℝ≥0∞, ¬ eLpNorm v (ENNReal.ofReal (4 / 3)) volume ≤
        C * eLpNorm (deriv F ∘ u) 4 volume * eLpNorm v 2 volume := by
  have hwindow (p : ℝ≥0∞) : MemLp CWSpectral.window p volume :=
    memLp_indicator_const p measurableSet_Icc 1 (Or.inr measure_Icc_lt_top.ne)
  have hu₁ : Integrable CWSpectral.window := memLp_one_iff_integrable.mp (hwindow 1)
  let u := (hwindow 2).toLp CWSpectral.window
  let c : ℂ := ↑((2 * Real.pi) ^ (1 / 4 : ℝ))
  have hsp : MemLp (fun ξ => c * CWSpectral.spectralWindow ξ) 2 volume :=
    CWSpectral.memLp_spectralWindow.const_mul c
  let spec := hsp.toLp _
  let v : Lp (α := ℝ) ℂ 2 volume := 𝓕⁻ spec
  have huF := bochner_fourier_eq_plancherel hu₁ (hwindow 2) CWSpectral.memLp_fourier_window
  have heq : IsFractionalDerivative (1 / 4) u v := by
    unfold IsFractionalDerivative v
    rw [FourierTransform.fourier_fourierInv_eq]
    filter_upwards [hsp.coeFn_toLp, CWSpectral.memLp_fourier_window.coeFn_toLp] with ξ hξ hF
    have hFu : (𝓕 u : Lp (α := ℝ) ℂ 2 volume) ξ = (𝓕 CWSpectral.window) ξ := by
      change (𝓕 ((hwindow 2).toLp CWSpectral.window) : Lp (α := ℝ) ℂ 2 volume) ξ = _
      rw [huF]
      exact hF
    have hp0 : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
    have hmul : (2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ) =
        (2 * Real.pi) ^ (1 / 4 : ℝ) * |ξ| ^ (1 / 4 : ℝ) :=
      Real.mul_rpow hp0 (abs_nonneg ξ)
    rw [hFu, hξ, hmul]
    simp only [c, CWSpectral.spectralWindow, Complex.ofReal_mul, mul_assoc]
  have huNe : u ≠ 0 := by
    intro hz
    have hzero : u =ᵐ[volume] (0 : ℝ → ℂ) := Lp.eq_zero_iff_ae_eq_zero.mp hz
    have hwind : CWSpectral.window =ᵐ[volume] (0 : ℝ → ℂ) :=
      (hwindow 2).coeFn_toLp.symm.trans hzero
    have hint := integral_congr_ae hwind
    simp [CWSpectral.window, integral_indicator measurableSet_Icc] at hint
  have hvNe : v ≠ 0 := by
    intro hvzero
    have heqa := heq
    unfold IsFractionalDerivative at heqa
    rw [hvzero, FourierTransform.fourier_zero] at heqa
    have hzeroAE : (0 : Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume] (0 : ℝ → ℂ) :=
      Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
    have hfreq : (𝓕 u : Lp (α := ℝ) ℂ 2 volume) =ᵐ[volume] (0 : ℝ → ℂ) := by
      have hnot : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by simp [ae_iff]
      filter_upwards [heqa, hnot, hzeroAE] with ξ hξ hn h₀
      have hp : 0 < 2 * Real.pi * |ξ| :=
        mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hn)
      have hweight : (↑((2 * Real.pi * |ξ|) ^ (1 / 4 : ℝ)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.rpow_pos_of_pos hp (1 / 4 : ℝ)).ne'
      exact (mul_eq_zero.mp (hξ.symm.trans h₀)).resolve_left hweight
    have hz := Lp.eq_zero_iff_ae_eq_zero.mpr hfreq
    apply huNe
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
    change 𝓕 u = 𝓕 (0 : Lp (α := ℝ) ℂ 2 volume)
    rw [FourierTransform.fourier_zero]
    exact hz
  refine ⟨poly, CWSpectral.window, v, hwindow 2, Lp.memLp v, ?_, by simp [poly], hwindow ∞,
    ?_, poly_comp_window, deriv_poly_comp_window, ?_, ?_⟩
  · unfold poly
    fun_prop
  · rw [Lp.toLp_coeFn]
    exact heq
  · rw [deriv_poly_comp_window]
    exact MemLp.zero
  · intro C hbound
    have hz : eLpNorm (⇑v) (ENNReal.ofReal (4 / 3)) volume = 0 :=
      nonpos_iff_eq_zero.mp (by simpa [deriv_poly_comp_window] using hbound)
    exact hvNe (Lp.eq_zero_iff_ae_eq_zero.mpr
      ((eLpNorm_eq_zero_iff (Lp.aestronglyMeasurable v) (by norm_num)).mp hz))

end ChristWeinstein


theorem OMA.solution : type_of% @OMA.S_mo_206366.main := by
  rcases ChristWeinstein.fractional_chain_rule_counterexample with
    ⟨F, u, v, hu, hv, hF, hF₀, huBounded, hD, hFu, _, hF', hfail⟩
  have hp : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  have hq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  refine ⟨1 / 4, 4, 2, 4 / 3, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, F, u, v, v, hF, hF₀, huBounded, ?_, ?_, ⟨hu, hv, hD⟩, ?_, ?_⟩
  · simpa only [hp] using hF'
  · simpa only [hq] using hv
  · rw [hFu]
    exact ⟨hu, hv, hD⟩
  · simpa only [hp, hq] using hfail
