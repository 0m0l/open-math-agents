import OMAStatements.S_mo_281083
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
A compactly supported real example has both required moments zero. Its two
Fourier sums each have just one term for 3/4 < x < 1. The product there is
x² / (576 (1-x)), independently of the angle.
-/

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate
open OMA.S_mo_281083

namespace FourierIntegralCounterexample

private noncomputable def cusp (x : ℝ) : ℝ := (1 - x) ^ (-(1 / 2) : ℝ)

private noncomputable def base (x : ℝ) : ℝ :=
  (Ioo (0 : ℝ) (1 / 2)).indicator id x + (Ioo (1 / 2 : ℝ) 1).indicator cusp x

private noncomputable def mix (a b c : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  a * h x + b * h (2 * x) + c * h (3 * x)

private noncomputable def exampleReal : ℝ → ℝ := mix (1 / 24) (-8 / 15) (27 / 40) base

private noncomputable def exampleFun (x : ℝ) : ℂ := (exampleReal x : ℂ)

private lemma base_left {x : ℝ} (h₁ : 0 < x) (h₂ : x < 1 / 2) : base x = x := by
  rw [base, Set.indicator_of_mem (show x ∈ Ioo 0 (1 / 2) from ⟨h₁, h₂⟩),
    Set.indicator_of_notMem (show x ∉ Ioo (1 / 2) 1 from fun h => h.1.not_gt h₂), add_zero, id_eq]

private lemma base_right {x : ℝ} (h₁ : 1 / 2 < x) (h₂ : x < 1) : base x = cusp x := by
  rw [base, Set.indicator_of_mem (show x ∈ Ioo (1 / 2) 1 from ⟨h₁, h₂⟩),
    Set.indicator_of_notMem (show x ∉ Ioo 0 (1 / 2) from fun h => h.2.not_gt h₁), zero_add]

private lemma base_vanishes {x : ℝ} (h₁ : 1 ≤ x) : base x = 0 := by
  rw [base, Set.indicator_of_notMem (show x ∉ Ioo 0 (1 / 2) from fun h => by linarith [h.2]),
    Set.indicator_of_notMem (show x ∉ Ioo (1 / 2) 1 from fun h => h.2.not_ge h₁), zero_add]

private lemma asymptotic :
    Tendsto (fun x : ℝ => exampleFun x / (x : ℂ)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)] with x hx
  have h₁ := hx.1
  have h₂ := hx.2
  have he : exampleReal x = x := by
    rw [exampleReal, mix, base_left h₁ (by linarith), base_left (x := 2*x) (by linarith)
      (by linarith), base_left (x := 3*x) (by linarith) (by linarith)]
    ring
  simp [exampleFun, he, ne_of_gt h₁]

private lemma weighted_base_integrable (p : ℝ → ℝ) (hp : Continuous p) :
    IntegrableOn (fun x => p x * base x) (Ioi 0) := by
  have hc : IntervalIntegrable cusp volume (1 / 2 : ℝ) 1 := by
    have hh := (intervalIntegral.intervalIntegrable_rpow' (a := (1 / 2 : ℝ)) (b := 0)
      (r := -(1 / 2)) (by norm_num)).comp_sub_left 1
    norm_num [cusp] at hh ⊢
    exact hh
  have hi₁ : IntegrableOn (fun x => p x * x) (Ioo (0 : ℝ) (1 / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      ((hp.mul continuous_id).intervalIntegrable ..)
  have hi₂ : IntegrableOn (fun x => p x * cusp x) (Ioo (1 / 2 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)).mp
      (hc.continuousOn_mul hp.continuousOn)
  have hs := ((integrable_indicator_iff measurableSet_Ioo).mpr hi₁).add
    ((integrable_indicator_iff measurableSet_Ioo).mpr hi₂)
  apply hs.integrableOn.congr_fun _ measurableSet_Ioi
  intro x _
  unfold base
  simp only [Pi.add_apply, mul_add, Set.indicator, id_eq]
  split_ifs <;> simp_all

private lemma mix_moment (a b c : ℝ) (h : ℝ → ℝ) (hi : IntegrableOn h (Ioi 0))
    (hz : a + b / 2 + c / 3 = 0) :
    IntegrableOn (mix a b c h) (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), mix a b c h x) = 0 := by
  have scale (k : ℝ) (hk : 0 < k) : IntegrableOn (fun x => h (k * x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff h 0 hk).mpr (by simpa using hi)
  have hi₁ := hi.const_mul a
  have hi₂ := (scale 2 (by norm_num)).const_mul b
  have hi₃ := (scale 3 (by norm_num)).const_mul c
  have hi₁₂ : IntegrableOn (fun x => a * h x + b * h (2 * x)) (Ioi 0) := hi₁.add hi₂
  refine ⟨(hi₁.add hi₂).add hi₃, ?_⟩
  unfold mix
  rw [integral_add hi₁₂ hi₃, integral_add hi₁ hi₂]
  simp only [integral_const_mul, integral_comp_mul_left_Ioi h 0 (by norm_num : (0 : ℝ) < 2),
    integral_comp_mul_left_Ioi h 0 (by norm_num : (0 : ℝ) < 3), mul_zero, smul_eq_mul]
  linear_combination (∫ x in Ioi (0 : ℝ), h x) * hz

private lemma moments :
    HasOrdinaryIntegral exampleFun (Ioi 0) (𝓝[>] 0) atTop 0 ∧
    HasOrdinaryIntegral (fun x : ℝ => (x : ℂ)^2 * exampleFun x) (Ioi 0) (𝓝[>] 0) atTop 0 := by
  have hb : IntegrableOn base (Ioi 0) := by
    simpa using weighted_base_integrable (fun _ => 1) continuous_const
  have h₀ := mix_moment (1 / 24) (-8 / 15) (27 / 40) base hb (by norm_num)
  let w (x : ℝ) := x ^ 2 * base x
  have hw : IntegrableOn w (Ioi 0) :=
    weighted_base_integrable (fun x => x^2) (continuous_id.pow 2)
  have h₂ := mix_moment (1 / 24) (-2 / 15) (3 / 40) w hw (by norm_num)
  have he : (fun x : ℝ => (x : ℂ)^2 * exampleFun x) =
      (fun x => (mix (1 / 24) (-2 / 15) (3 / 40) w x : ℂ)) := by
    funext x
    simp only [exampleFun, exampleReal, w, mix, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    ring
  constructor
  · exact Or.inl ⟨h₀.1.ofReal, by
      change (∫ x in Ioi (0 : ℝ), (mix _ _ _ base x : ℂ)) = 0
      rw [integral_complex_ofReal, h₀.2, Complex.ofReal_zero]⟩
  · rw [he]
    exact Or.inl ⟨h₂.1.ofReal, by rw [integral_complex_ofReal, h₂.2, Complex.ofReal_zero]⟩

private noncomputable def density (x : ℝ) : ℝ := x ^ 2 / (576 * (1 - x))

private lemma integrand_at_pole {x : ℝ} (hx : x ∈ Ioo (3 / 4 : ℝ) 1) (y : ℝ) :
    integrand exampleFun x y = (density x : ℂ) := by
  have zeroTerm : ∀ n : ℕ, n ≠ 0 → fourierTerm exampleFun x y n = 0 := by
    intro n hn
    have h₂ : (2 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    have hx₀ : 0 < x := by linarith [hx.1]
    have htt : 1 ≤ (n + 1 : ℕ) * x := by nlinarith [mul_le_mul_of_nonneg_right h₂ hx₀.le, hx.1]
    simp only [fourierTerm, exampleFun, exampleReal, mix, base_vanishes htt,
      base_vanishes (by linarith : 1 ≤ 2 * ((n + 1 : ℕ) * x)),
      base_vanishes (by linarith : 1 ≤ 3 * ((n + 1 : ℕ) * x)), mul_zero, add_zero,
      Complex.ofReal_zero, zero_mul]
  have h₁ : exampleReal x = (1 / 24) * cusp x := by
    simp [exampleReal, mix, base_right (by linarith [hx.1]) hx.2,
      base_vanishes (by linarith [hx.1] : 1 ≤ 2 * x),
      base_vanishes (by linarith [hx.1] : 1 ≤ 3 * x)]
  have hs : cusp x ^ 2 = (1 - x)⁻¹ := by
    rw [cusp, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hx.2])]
    norm_num [Real.rpow_neg_one]
  have hn : ‖fourierTerm exampleFun x y 0‖ ^ 2 = exampleReal x ^ 2 := by
    simp only [fourierTerm, exampleFun, zero_add, Nat.cast_one, one_mul, mul_one, Complex.norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold integrand
  rw [tsum_eq_single 0 (fun n hn => by simp [weightedTerm, zeroTerm n hn]),
    tsum_eq_single 0 (fun n hn => by simp [zeroTerm n hn])]
  simp only [weightedTerm, zero_add, Nat.cast_one, one_mul, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hn, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [h₁, mul_pow, hs]
  congr 1
  unfold density
  field_simp [show 1 - x ≠ 0 by linarith [hx.2]]
  ring

private noncomputable def primitive (x : ℝ) : ℝ :=
  (-Real.log (1 - x) - x - x ^ 2 / 2) / 576

private lemma density_derivative {x : ℝ} (hx : x < 1) :
    HasDerivAt primitive (density x) x := by
  have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hl := (hs.log (by linarith : 1 - x ≠ 0)).neg
  have hq := ((hasDerivAt_id x).pow 2).div_const 2
  convert! (((hl.sub (hasDerivAt_id x)).sub hq).div_const 576) using 1
  unfold density
  simp only [id_eq]
  field_simp [show 1 - x ≠ 0 by linarith]
  ring

private lemma local_integral (y : ℝ) {a b : ℝ}
    (ha : 3 / 4 < a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun x => integrand exampleFun x y) volume a b ∧
      (∫ x in a..b, integrand exampleFun x y) = ((primitive b - primitive a : ℝ) : ℂ) := by
  have hr {x : ℝ} (hx : x ∈ uIcc a b) : x ∈ Ioo (3 / 4 : ℝ) 1 := by
    rw [uIcc_of_le hab] at hx
    exact ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hc : ContinuousOn density (uIcc a b) := by
    unfold density
    exact (continuousOn_id.pow 2).div
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      (fun x hx => mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hr hx).2.ne'))
  have he : EqOn (fun x => integrand exampleFun x y) (fun x => (density x : ℂ)) (uIcc a b) :=
    fun _ hx => integrand_at_pole (hr hx) y
  refine ⟨((Complex.continuous_ofReal.comp_continuousOn hc).congr he).intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_ofReal]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => density_derivative (hr hx).2)
    hc.intervalIntegrable

/-- A finite integral would force a finite left limit of the truncated integral at 1.
On this interval the explicit antiderivative has a logarithmic divergence. -/
private lemma no_inner_integral (y : ℝ) (z : ℂ) :
    ¬ HasOrdinaryIntegral (fun x => integrand exampleFun x y) (Ioi 0) (𝓝[>] 0) atTop z := by
  intro hint
  let a : ℝ := 7 / 8
  let g : ℝ → ℂ := fun x => integrand exampleFun x y
  have ha : 3 / 4 < a := by norm_num [a]
  have ha₀ : 0 < a := by norm_num [a]
  have near : Ioo a 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num [a])
  have hfinite : ∃ w : ℂ, Tendsto (fun t => ∫ x in a..t, g x) (𝓝[<] 1) (𝓝 w) := by
    rcases hint with ⟨hi, _⟩ | ⟨P, hc, _, hadd, _, _⟩
    · let G := (Ioi (0 : ℝ)).indicator g
      have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr hi
      refine ⟨∫ x in a..1, G x, ((hG.continuous_primitive a).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [near] with t ht
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ht.1.le] at hx
      exact indicator_of_mem (ha₀.trans_le hx.1) _
    · have hc₁ : ContinuousAt P 1 := hc.continuousAt (Ioi_mem_nhds (by norm_num))
      refine ⟨P 1 - P a, ((hc₁.sub continuousAt_const).tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [near] with t ht
      exact (hadd a ha₀ t (ha₀.trans ht.1) ht.1.le (local_integral y ha ht.1.le ht.2).1).symm
  obtain ⟨w, hw⟩ := hfinite
  have hreal : Tendsto (fun t => primitive t - primitive a) (𝓝[<] 1) (𝓝 w.re) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp hw).congr'
    filter_upwards [near] with t ht
    dsimp [Function.comp_def, g]
    rw [(local_integral y ha ht.1.le ht.2).2, Complex.ofReal_re]
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlogfin : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[<] 1)
      (𝓝 ((-576) * (w.re + primitive a) - 1 - 1 ^ 2 / 2)) := by
    apply ((((hreal.add_const (primitive a)).const_mul (-576)).sub ht).sub
      ((ht.pow 2).div_const 2)).congr
    intro t
    simp only [primitive]
    ring
  have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using ht.const_sub 1, ?_⟩
    filter_upwards [near] with t ht' using sub_pos.mpr ht'.2
  exact not_tendsto_nhds_of_tendsto_atBot (Real.tendsto_log_nhdsGT_zero.comp hsub) _ hlogfin

end FourierIntegralCounterexample

open FourierIntegralCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281083.main) := by
  intro h
  obtain ⟨J, _, hin, _⟩ := h exampleFun asymptotic moments.1 moments.2
  have hn : (volume : Measure ℝ) (Ioo 0 1) ≠ 0 := by simp
  have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨fun h => hn (Measure.restrict_eq_zero.mp h)⟩
  obtain ⟨y, hy⟩ := hin.exists
  exact no_inner_integral y (J y) hy.2

