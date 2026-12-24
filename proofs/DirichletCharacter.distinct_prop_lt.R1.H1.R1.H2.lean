import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1
import Mathlib

-- Step DirichletCharacter.distinct_prop_lt.R1.H1.R1.H2
-- Credit: @longvvy

/-!
# Character-free Fourier grid estimates for the Montgomery–Taylor window

After rescaling the tapered profile from `[-width/2, width/2]` to `[-1/2, 1/2]`:
1. Parseval on `[-1/2, 1/2]` gives the column `ℓ²`-norm bound `∑ k, sample(k, u)^2 ≤ 1` for all `u`.
2. Polarizing Parseval gives the exact `ℤ`-sum overlap identity
   `∑' k : ℤ, sample(k, u) * sample(k, v) = overlap(band, width⁻¹, α_u - α_v)`,
   and Dini's theorem on the compact parameter box `[0, 1] × [0, 1]` yields a uniform finite band
   `J ⊆ ℤ` capturing all but `radius / 2` of the Fourier energy, which lies inside `Fin (grid T band)`
   whenever `u, v ∈ [T + √T, 2T - √T]` and `T` is large.
3. Uniform continuity of the normalized overlap on `[1/2, 1] × [0, 1] × [-100, 100]` and the exact
   cosine integral evaluation at `(band, v) = (1, 0)` recover `kernel gap` within `radius / 2`.
-/

namespace OMA.DirichletFourierGrid

open Filter Set MeasureTheory Complex
open scoped Topology BigOperators Interval

noncomputable section

private abbrev a : ℝ := -(1 / 2)
private abbrev b : ℝ := 1 / 2

private lemma hab : a < b := by norm_num [a, b]

private def phase (r x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * r * x : ℝ) : ℂ) * I)

private def amp (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ x in a..b, w x * Real.cos (2 * Real.pi * r * x)

private def energy (w : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, w x ^ 2

private def overlapNum (w : ℝ → ℝ) (δ : ℝ) : ℝ :=
  ∫ x in a..b, w x ^ 2 * Real.cos (2 * Real.pi * δ * x)

private def overlap (w : ℝ → ℝ) (δ : ℝ) : ℝ :=
  overlapNum w δ / energy w

private lemma phase_norm (r x : ℝ) : ‖phase r x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private lemma phase_sub (r s x : ℝ) : phase (r - s) x = phase (-s) x * phase r x := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_phase_eq_amp {w : ℝ → ℝ} (hw : Continuous w)
    (he : Function.Even w) (r : ℝ) :
    (∫ x in a..b, (w x : ℂ) * phase r x) = (amp w r : ℂ) := by
  have hc : Continuous (fun x => (w x : ℂ) * phase r x) := by
    unfold phase
    fun_prop
  apply Complex.ext
  · change Complex.reCLM (∫ x in a..b, (w x : ℂ) * phase r x) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable a b)]
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, phase, Complex.exp_ofReal_mul_I_re, amp]
  · change Complex.imCLM (∫ x in a..b, (w x : ℂ) * phase r x) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable a b)]
    simp only [Complex.imCLM_apply, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, phase, Complex.exp_ofReal_mul_I_im]
    let f : ℝ → ℝ := fun x => w x * Real.sin (2 * Real.pi * r * x)
    change (∫ x in a..b, f x) = 0
    have hodd : Function.Odd f := by
      intro x
      simp only [f, he x, mul_neg, Real.sin_neg]
    have hn := intervalIntegral.integral_comp_neg (a := a) (b := b) f
    have ha : -b = a := rfl
    have hb : -a = b := neg_neg _
    rw [ha, hb] at hn
    have heq : (fun x => f (-x)) = fun x => -f x := funext hodd
    rw [heq, intervalIntegral.integral_neg] at hn
    linarith

private lemma fourierCoeffOn_mod {w : ℝ → ℝ} (hw : Continuous w) (he : Function.Even w)
    (θ : ℝ) (j : ℤ) :
    fourierCoeffOn hab (fun x : ℝ => (w x : ℂ) * phase θ x) j = (amp w (θ - j) : ℂ) := by
  rw [fourierCoeffOn_eq_integral]
  have hba : b - a = 1 := by norm_num [a, b]
  have hscalar : 1 / (b - a) = 1 := by rw [hba]; simp
  rw [hscalar, one_smul, ← integral_phase_eq_amp hw he]
  apply intervalIntegral.integral_congr
  intro x _
  have hfour : fourier (-j) (x : AddCircle (b - a)) = phase (-(j : ℝ)) x := by
    rw [fourier_coe_apply, phase]
    push_cast
    norm_num [a, b]
    congr 1
    ring
  simp only [hfour, smul_eq_mul, phase_sub]
  ring

private lemma hasSum_amp {w : ℝ → ℝ} (hw : Continuous w) (he : Function.Even w)
    (hw1 : ∀ x, |w x| ≤ 1) (θ : ℝ) :
    HasSum (fun j : ℤ => amp w (θ - j) ^ 2) (energy w) := by
  let f : ℝ → ℂ := fun x => (w x : ℂ) * phase θ x
  have hf : Continuous f := by
    unfold f phase
    fun_prop
  have hLp : MemLp f 2 (volume.restrict (Ioc a b)) := by
    apply MemLp.of_bound hf.aestronglyMeasurable 1
    filter_upwards with x
    simpa [f, norm_mul, phase_norm, Real.norm_eq_abs] using hw1 x
  have h := hasSum_sq_fourierCoeffOn hab hLp
  simp only [f, fourierCoeffOn_mod hw he θ, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  have hba : (b - a)⁻¹ = 1 := by norm_num [a, b]
  simpa only [hba, one_smul, norm_mul, Complex.norm_real, phase_norm, mul_one,
    Real.norm_eq_abs, sq_abs, energy] using h

private lemma hasSum_amp_mul {w : ℝ → ℝ} (hw : Continuous w) (he : Function.Even w)
    (hw1 : ∀ x, |w x| ≤ 1) (θ₁ θ₂ : ℝ) :
    HasSum (fun j : ℤ => amp w (θ₁ - j) * amp w (θ₂ - j)) (overlapNum w (θ₁ - θ₂)) := by
  let f₁ : ℝ → ℂ := fun x => (w x : ℂ) * phase θ₁ x
  let f₂ : ℝ → ℂ := fun x => (w x : ℂ) * phase θ₂ x
  let fp : ℝ → ℂ := fun x => f₁ x + f₂ x
  let fm : ℝ → ℂ := fun x => f₁ x - f₂ x
  have hf₁ : Continuous f₁ := by unfold f₁ phase; fun_prop
  have hf₂ : Continuous f₂ := by unfold f₂ phase; fun_prop
  have hfp : Continuous fp := hf₁.add hf₂
  have hfm : Continuous fm := hf₁.sub hf₂
  have hbound₁ : ∀ x, ‖f₁ x‖ ≤ 1 := fun x => by
    simpa [f₁, norm_mul, phase_norm, Real.norm_eq_abs] using hw1 x
  have hbound₂ : ∀ x, ‖f₂ x‖ ≤ 1 := fun x => by
    simpa [f₂, norm_mul, phase_norm, Real.norm_eq_abs] using hw1 x
  have hLpp : MemLp fp 2 (volume.restrict (Ioc a b)) := by
    apply MemLp.of_bound hfp.aestronglyMeasurable 2
    filter_upwards with x
    exact (norm_add_le (f₁ x) (f₂ x)).trans (by linarith [hbound₁ x, hbound₂ x])
  have hLpm : MemLp fm 2 (volume.restrict (Ioc a b)) := by
    apply MemLp.of_bound hfm.aestronglyMeasurable 2
    filter_upwards with x
    exact (norm_sub_le (f₁ x) (f₂ x)).trans (by linarith [hbound₁ x, hbound₂ x])
  have hcp (j : ℤ) : fourierCoeffOn hab fp j = ((amp w (θ₁ - j) + amp w (θ₂ - j) : ℝ) : ℂ) := by
    rw [fourierCoeffOn_eq_integral]
    have hba : b - a = 1 := by norm_num [a, b]
    have hscalar : 1 / (b - a) = 1 := by rw [hba]; simp
    rw [hscalar, one_smul]
    have hi1 : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a)) • f₁ x) := by
      have : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a))) :=
        (fourier (-j)).continuous.comp (QuotientAddGroup.continuous_mk)
      exact this.smul hf₁
    have hi2 : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a)) • f₂ x) := by
      have : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a))) :=
        (fourier (-j)).continuous.comp (QuotientAddGroup.continuous_mk)
      exact this.smul hf₂
    have heq : (∫ x in a..b, fourier (-j) (x : AddCircle (b - a)) • fp x) =
        (∫ x in a..b, fourier (-j) (x : AddCircle (b - a)) • f₁ x) +
        (∫ x in a..b, fourier (-j) (x : AddCircle (b - a)) • f₂ x) := by
      simp_rw [fp, smul_add]
      exact intervalIntegral.integral_add (hi1.intervalIntegrable a b) (hi2.intervalIntegrable a b)
    rw [heq]
    have h1 := fourierCoeffOn_mod hw he θ₁ j
    have h2 := fourierCoeffOn_mod hw he θ₂ j
    rw [fourierCoeffOn_eq_integral, hscalar, one_smul] at h1 h2
    rw [h1, h2]
    push_cast
    rfl
  have hcm (j : ℤ) : fourierCoeffOn hab fm j = ((amp w (θ₁ - j) - amp w (θ₂ - j) : ℝ) : ℂ) := by
    rw [fourierCoeffOn_eq_integral]
    have hba : b - a = 1 := by norm_num [a, b]
    have hscalar : 1 / (b - a) = 1 := by rw [hba]; simp
    rw [hscalar, one_smul]
    have hi1 : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a)) • f₁ x) := by
      have : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a))) :=
        (fourier (-j)).continuous.comp (QuotientAddGroup.continuous_mk)
      exact this.smul hf₁
    have hi2 : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a)) • f₂ x) := by
      have : Continuous (fun x : ℝ => fourier (-j) (x : AddCircle (b - a))) :=
        (fourier (-j)).continuous.comp (QuotientAddGroup.continuous_mk)
      exact this.smul hf₂
    have heq : (∫ x in a..b, fourier (-j) (x : AddCircle (b - a)) • fm x) =
        (∫ x in a..b, fourier (-j) (x : AddCircle (b - a)) • f₁ x) -
        (∫ x in a..b, fourier (-j) (x : AddCircle (b - a)) • f₂ x) := by
      simp_rw [fm, smul_sub]
      exact intervalIntegral.integral_sub (hi1.intervalIntegrable a b) (hi2.intervalIntegrable a b)
    rw [heq]
    have h1 := fourierCoeffOn_mod hw he θ₁ j
    have h2 := fourierCoeffOn_mod hw he θ₂ j
    rw [fourierCoeffOn_eq_integral, hscalar, one_smul] at h1 h2
    rw [h1, h2]
    push_cast
    rfl
  have hp := hasSum_sq_fourierCoeffOn hab hLpp
  have hm := hasSum_sq_fourierCoeffOn hab hLpm
  have hba : (b - a)⁻¹ = 1 := by norm_num [a, b]
  simp only [hcp, hba, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  simp only [hcm, hba, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hm
  have hdiff := (hp.sub hm).div_const 4
  have hterm : (fun j : ℤ => ((amp w (θ₁ - j) + amp w (θ₂ - j)) ^ 2 -
      (amp w (θ₁ - j) - amp w (θ₂ - j)) ^ 2) / 4) =
      fun j : ℤ => amp w (θ₁ - j) * amp w (θ₂ - j) := by
    funext j
    ring
  rw [hterm] at hdiff
  have hint : ((∫ x in a..b, ‖fp x‖ ^ 2) - (∫ x in a..b, ‖fm x‖ ^ 2)) / 4 =
      overlapNum w (θ₁ - θ₂) := by
    have hfp2 : Continuous (fun x : ℝ => ‖fp x‖ ^ 2) := by fun_prop
    have hfm2 : Continuous (fun x : ℝ => ‖fm x‖ ^ 2) := by fun_prop
    rw [← intervalIntegral.integral_sub (hfp2.intervalIntegrable a b) (hfm2.intervalIntegrable a b),
      ← intervalIntegral.integral_div]
    unfold overlapNum
    apply intervalIntegral.integral_congr
    intro x _
    have hpt : (‖fp x‖ ^ 2 - ‖fm x‖ ^ 2) / 4 = w x ^ 2 * Real.cos (2 * Real.pi * (θ₁ - θ₂) * x) := by
      have h1 : ‖fp x‖ ^ 2 = (fp x).re ^ 2 + (fp x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      have h2 : ‖fm x‖ ^ 2 = (fm x).re ^ 2 + (fm x).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
      rw [h1, h2]
      simp only [fp, fm, f₁, f₂, phase, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      have hcos : Real.cos (2 * Real.pi * (θ₁ - θ₂) * x) =
          Real.cos (2 * Real.pi * θ₁ * x) * Real.cos (2 * Real.pi * θ₂ * x) +
          Real.sin (2 * Real.pi * θ₁ * x) * Real.sin (2 * Real.pi * θ₂ * x) := by
        have harg : 2 * Real.pi * (θ₁ - θ₂) * x = 2 * Real.pi * θ₁ * x - 2 * Real.pi * θ₂ * x := by
          ring
        rw [harg, Real.cos_sub]
      rw [hcos]
      ring
    exact hpt
  rwa [hint] at hdiff

private lemma abs_sub_finset_sum_le_defects {u v : ℤ → ℝ} {O : ℝ} (s : Finset ℤ)
    (hu : HasSum (fun k : ℤ => u k ^ 2) 1)
    (hv : HasSum (fun k : ℤ => v k ^ 2) 1)
    (huv : HasSum (fun k : ℤ => u k * v k) O) :
    |O - ∑ k ∈ s, u k * v k| ≤ ((1 - ∑ k ∈ s, u k ^ 2) + (1 - ∑ k ∈ s, v k ^ 2)) / 2 := by
  let fu : ℤ → ℝ := fun k => if k ∈ s then 0 else u k ^ 2
  let fv : ℤ → ℝ := fun k => if k ∈ s then 0 else v k ^ 2
  let fuv : ℤ → ℝ := fun k => if k ∈ s then 0 else u k * v k
  let g : ℤ → ℝ := fun k => (fu k + fv k) / 2
  have hsu : HasSum (fun k => if k ∈ s then u k ^ 2 else 0) (∑ k ∈ s, u k ^ 2) := by
    simpa [Set.indicator] using hasSum_sum_of_ne_finset_zero (f := fun k => if k ∈ s then u k ^ 2 else 0)
      (s := s) (fun k hk => if_neg hk)
  have hsv : HasSum (fun k => if k ∈ s then v k ^ 2 else 0) (∑ k ∈ s, v k ^ 2) := by
    simpa [Set.indicator] using hasSum_sum_of_ne_finset_zero (f := fun k => if k ∈ s then v k ^ 2 else 0)
      (s := s) (fun k hk => if_neg hk)
  have hsuv : HasSum (fun k => if k ∈ s then u k * v k else 0) (∑ k ∈ s, u k * v k) := by
    simpa [Set.indicator] using hasSum_sum_of_ne_finset_zero (f := fun k => if k ∈ s then u k * v k else 0)
      (s := s) (fun k hk => if_neg hk)
  have hfu : HasSum fu (1 - ∑ k ∈ s, u k ^ 2) := by
    have heq : (fun k : ℤ => u k ^ 2 - if k ∈ s then u k ^ 2 else 0) = fu := by
      funext k
      dsimp only [fu]
      split_ifs <;> ring
    exact heq ▸ hu.sub hsu
  have hfv : HasSum fv (1 - ∑ k ∈ s, v k ^ 2) := by
    have heq : (fun k : ℤ => v k ^ 2 - if k ∈ s then v k ^ 2 else 0) = fv := by
      funext k
      dsimp only [fv]
      split_ifs <;> ring
    exact heq ▸ hv.sub hsv
  have hfuv : HasSum fuv (O - ∑ k ∈ s, u k * v k) := by
    have heq : (fun k : ℤ => u k * v k - if k ∈ s then u k * v k else 0) = fuv := by
      funext k
      dsimp only [fuv]
      split_ifs <;> ring
    exact heq ▸ huv.sub hsuv
  have hg : HasSum g (((1 - ∑ k ∈ s, u k ^ 2) + (1 - ∑ k ∈ s, v k ^ 2)) / 2) :=
    (hfu.add hfv).div_const 2
  have hle : O - ∑ k ∈ s, u k * v k ≤ ((1 - ∑ k ∈ s, u k ^ 2) + (1 - ∑ k ∈ s, v k ^ 2)) / 2 := by
    apply hasSum_le _ hfuv hg
    intro k
    dsimp only [fuv, g, fu, fv]
    split_ifs
    · norm_num
    · nlinarith [sq_nonneg (u k - v k)]
  have hge : -(((1 - ∑ k ∈ s, u k ^ 2) + (1 - ∑ k ∈ s, v k ^ 2)) / 2) ≤ O - ∑ k ∈ s, u k * v k := by
    apply hasSum_le _ hg.neg hfuv
    intro k
    dsimp only [fuv, g, fu, fv]
    split_ifs
    · norm_num
    · nlinarith [sq_nonneg (u k + v k)]
  exact abs_le.mpr ⟨hge, hle⟩

private def base (band x : ℝ) : ℝ :=
  Real.sqrt (Real.cos (Real.sqrt 2 * band * x))

private def cutoff (v x : ℝ) : ℝ :=
  if 0 < v then Real.smoothTransition ((b - |x|) / v) else 1

private def window (band v x : ℝ) : ℝ :=
  base band x * cutoff v x

private lemma continuous_window (band v : ℝ) : Continuous (window band v) := by
  change Continuous (fun x => window band v x)
  by_cases hv : 0 < v
  · simp only [window, cutoff, if_pos hv, base]
    fun_prop
  · simp only [window, cutoff, if_neg hv, mul_one, base]
    fun_prop

private lemma even_window (band v : ℝ) : Function.Even (window band v) := by
  intro x
  simp [window, base, cutoff, mul_neg, abs_neg]

private lemma window_nonneg (band v x : ℝ) : 0 ≤ window band v x := by
  apply mul_nonneg (Real.sqrt_nonneg _)
  unfold cutoff
  split_ifs
  · exact Real.smoothTransition.nonneg _
  · norm_num

private lemma window_le_one (band v x : ℝ) : window band v x ≤ 1 := by
  apply mul_le_one₀
  · exact (Real.sqrt_le_one).2 (Real.cos_le_one _)
  · unfold cutoff
    split_ifs
    · exact Real.smoothTransition.nonneg _
    · norm_num
  · unfold cutoff
    split_ifs
    · exact Real.smoothTransition.le_one _
    · norm_num

private lemma abs_window_le_one (band v x : ℝ) : |window band v x| ≤ 1 := by
  rw [abs_of_nonneg (window_nonneg band v x)]
  exact window_le_one band v x

private lemma window_pos {band v x : ℝ} (hb0 : 0 < band) (hb1 : band ≤ 1)
    (hx : x ∈ Ioo a b) : 0 < window band v x := by
  have hx' : |x| < b := abs_lt.mpr hx
  have harg : |Real.sqrt 2 * band * x| < Real.pi / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hb0]
    have h1 : Real.sqrt 2 * band ≤ 2 := by
      calc Real.sqrt 2 * band ≤ Real.sqrt 2 := mul_le_of_le_one_right (Real.sqrt_nonneg _) hb1
           _ ≤ 2 := by linarith [Real.sqrt_two_lt_three_halves]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg x)).trans_lt
      (by dsimp [b] at hx'; linarith [Real.pi_gt_three])
  have hbase : 0 < base band x := Real.sqrt_pos_of_pos (Real.cos_pos_of_mem_Ioo (abs_lt.mp harg))
  apply mul_pos hbase
  unfold cutoff
  split_ifs with hv
  · exact Real.smoothTransition.pos_of_pos (div_pos (sub_pos.mpr hx') hv)
  · norm_num

private lemma energy_pos {band : ℝ} (hb0 : 0 < band) (hb1 : band ≤ 1) (v : ℝ) :
    0 < energy (window band v) :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    (((continuous_window band v).pow 2).intervalIntegrable a b)
    (fun _ hx => sq_pos_of_pos (window_pos hb0 hb1 hx)) hab

private lemma continuous_cutoff_param (x : ℝ) (hx : x ∈ Ioo a b) :
    Continuous (fun v : ℝ => cutoff v x) := by
  have hp : 0 < b - |x| := sub_pos.mpr (abs_lt.mpr hx)
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : 0 < v
  · have hcont : ContinuousAt (fun u => Real.smoothTransition ((b - |x|) / u)) v :=
      Real.smoothTransition.continuous.continuousAt.comp
        (continuousAt_const.div continuousAt_id hv.ne')
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact (if_pos hu : cutoff u x = _).symm
  · have hc : ContinuousAt (fun _ : ℝ => (1 : ℝ)) v := continuousAt_const
    refine hc.congr ?_
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt (le_of_not_gt hv) hp)] with u hu
    symm
    unfold cutoff
    split_ifs with hu0
    · apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ hu0, one_mul]
      exact (show u < b - |x| from hu).le
    · rfl

private lemma continuous_window_param2 (x : ℝ) (hx : x ∈ Ioo a b) :
    Continuous (fun p : ℝ × ℝ => window p.1 p.2 x) := by
  have hb : Continuous (fun p : ℝ × ℝ => base p.1 x) := by
    unfold base
    fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => cutoff p.2 x) :=
    (continuous_cutoff_param x hx).comp continuous_snd
  exact hb.mul hc

private lemma ae_interior : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → x ∈ Ioo a b := by
  rw [uIoc_of_le hab.le]
  exact (Ioo_ae_eq_Ioc (μ := volume) (a := a) (b := b)).mono fun _ h => h.mpr

private lemma continuous_energy_window2 :
    Continuous (fun p : ℝ × ℝ => energy (window p.1 p.2)) := by
  apply intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => 1)
  · exact fun p => ((continuous_window p.1 p.2).pow 2).aestronglyMeasurable
  · intro p
    filter_upwards with x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _)
  · exact intervalIntegrable_const
  · filter_upwards [ae_interior] with x hx hxab
    exact (continuous_window_param2 x (hx hxab)).pow 2

private lemma continuous_overlapNum_window :
    Continuous (fun q : (ℝ × ℝ) × ℝ => overlapNum (window q.1.1 q.1.2) q.2) := by
  apply intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => 1)
  · intro q
    have hc : Continuous (fun x : ℝ => window q.1.1 q.1.2 x ^ 2 * Real.cos (2 * Real.pi * q.2 * x)) :=
      ((continuous_window q.1.1 q.1.2).pow 2).mul (by fun_prop)
    exact hc.aestronglyMeasurable
  · intro q
    filter_upwards with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_one₀ (pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _))
      (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact intervalIntegrable_const
  · filter_upwards [ae_interior] with x hx hxab
    have h1 : Continuous (fun q : (ℝ × ℝ) × ℝ => window q.1.1 q.1.2 x ^ 2) :=
      ((continuous_window_param2 x (hx hxab)).comp continuous_fst).pow 2
    have h2 : Continuous (fun q : (ℝ × ℝ) × ℝ => Real.cos (2 * Real.pi * q.2 * x)) := by fun_prop
    exact h1.mul h2

private lemma continuous_amp_window (band : ℝ) :
    Continuous (fun p : ℝ × ℝ => amp (window band p.1) p.2) := by
  apply intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => 1)
  · intro p
    have hc : Continuous (fun x : ℝ => window band p.1 x * Real.cos (2 * Real.pi * p.2 * x)) :=
      (continuous_window band p.1).mul (by fun_prop)
    exact hc.aestronglyMeasurable
  · intro p
    filter_upwards with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (window_nonneg _ _ _)]
    exact mul_le_one₀ (window_le_one _ _ _) (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact intervalIntegrable_const
  · filter_upwards [ae_interior] with x hx hxab
    have h1 : Continuous (fun p : ℝ × ℝ => window band p.1 x) :=
      continuous_const.mul ((continuous_cutoff_param x (hx hxab)).comp continuous_fst)
    exact h1.mul (by fun_prop)

private lemma continuous_energy_window (band : ℝ) :
    Continuous (fun v : ℝ => energy (window band v)) := by
  apply intervalIntegral.continuous_of_dominated_interval (μ := volume) (bound := fun _ => 1)
  · exact fun v => ((continuous_window band v).pow 2).aestronglyMeasurable
  · intro v
    filter_upwards with x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (window_nonneg _ _ _) (window_le_one _ _ _)
  · exact intervalIntegrable_const
  · filter_upwards [ae_interior] with x hx hxab
    have h1 : Continuous (fun v : ℝ => window band v x) :=
      continuous_const.mul (continuous_cutoff_param x (hx hxab))
    exact h1.pow 2

private lemma finite_band {band η : ℝ} (hb0 : 0 < band) (hb1 : band < 1) (hη : 0 < η) :
    ∃ J : Finset ℤ, ∀ v ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - η) * energy (window band v) ≤ ∑ j ∈ J, amp (window band v) (θ - j) ^ 2 := by
  let F (J : Finset ℤ) (p : ℝ × ℝ) := ∑ j ∈ J, amp (window band p.1) (p.2 - j) ^ 2
  let G (p : ℝ × ℝ) := energy (window band p.1)
  have hF (J : Finset ℤ) : Continuous (F J) :=
    continuous_finsetSum _ fun j _ =>
      ((continuous_amp_window band).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const))).pow _
  have hm (p : ℝ × ℝ) : Monotone (fun J => F J p) := fun _ _ hJK =>
    Finset.sum_le_sum_of_subset_of_nonneg hJK fun _ _ _ => sq_nonneg _
  have hG : Continuous G := (continuous_energy_window band).comp continuous_fst
  have hu : TendstoUniformlyOn F G atTop (Icc 0 1 ×ˢ Icc 0 1) :=
    Monotone.tendstoUniformlyOn_of_forall_tendsto (isCompact_Icc.prod isCompact_Icc)
      (fun J => (hF J).continuousOn) (fun p _ => hm p) hG.continuousOn
      (fun p _ => hasSum_amp (continuous_window band _) (even_window band _)
        (abs_window_le_one band _) p.2)
  obtain ⟨v₀, _, hv₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) (continuous_energy_window band).continuousOn
  have hpos := energy_pos hb0 hb1.le v₀
  obtain ⟨J, hJ⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ (mul_pos hη hpos)).exists
  refine ⟨J, fun v hv θ hθ => ?_⟩
  have hh := hJ (v, θ) (mk_mem_prod hv hθ)
  rw [Real.dist_eq, abs_lt] at hh
  have hle := mul_le_mul_of_nonneg_left (hv₀ hv) hη.le
  dsimp only [F, G] at hh
  linarith

private lemma abs_le_band (J : Finset ℤ) :
    ∃ M : ℕ, ∀ j ∈ J, -(M : ℤ) ≤ j ∧ j ≤ M := by
  refine ⟨J.sup Int.natAbs, fun j hj => ?_⟩
  have hjM : j.natAbs ≤ J.sup Int.natAbs := Finset.le_sup hj
  omega

private lemma integral_cos_two_mul_eq_sinc (c : ℝ) :
    (∫ x in a..b, Real.cos (2 * c * x)) = Real.sinc c := by
  by_cases hc : c = 0
  · subst hc
    simp [Real.sinc_zero, a, b]
    norm_num
  · have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ => Real.sin (2 * c * t) / (2 * c)) (Real.cos (2 * c * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * c)
      have h2 := (Real.hasDerivAt_sin (2 * c * x)).comp x h1
      have h3 := h2.div_const (2 * c)
      have h2c : (2 * c : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hc
      have h4 : Real.cos (2 * c * x) * (2 * c) / (2 * c) = Real.cos (2 * c * x) :=
        mul_div_cancel_right₀ _ h2c
      simpa only [Function.comp_def, h4] using h3
    have hcont : Continuous (fun x : ℝ => Real.cos (2 * c * x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
    rw [Real.sinc_of_ne_zero hc]
    have h2b : 2 * c * b = c := by dsimp [b]; ring
    have h2a : 2 * c * a = -c := by dsimp [a]; ring
    rw [h2b, h2a, Real.sin_neg]
    ring

private lemma overlap_at_one_zero (t : ℝ) :
    overlap (window 1 0) t =
      (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) /
        (2 * Real.sinc (1 / Real.sqrt 2)) := by
  have hcos_nonneg : ∀ x ∈ Set.uIcc a b, 0 ≤ Real.cos (Real.sqrt 2 * x) := by
    intro x hx
    rw [Set.uIcc_of_le hab.le] at hx
    have hax : |x| ≤ 1 / 2 := abs_le.mpr hx
    have harg : |Real.sqrt 2 * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt 2 * |x| ≤ Real.sqrt 2 * (1 / 2) :=
        mul_le_mul_of_nonneg_left hax (Real.sqrt_nonneg _)
      linarith [Real.sqrt_two_lt_three_halves, Real.pi_gt_three]
    exact Real.cos_nonneg_of_mem_Icc (abs_le.mp harg)
  have hwsq : ∀ x ∈ Set.uIcc a b, window 1 0 x ^ 2 = Real.cos (Real.sqrt 2 * x) := by
    intro x hx
    simp only [window, base, cutoff, lt_irrefl, ↓reduceIte, mul_one]
    exact Real.sq_sqrt (hcos_nonneg x hx)
  have hden : energy (window 1 0) = Real.sinc (1 / Real.sqrt 2) := by
    unfold energy
    have heq : (∫ x in a..b, window 1 0 x ^ 2) = ∫ x in a..b, Real.cos (2 * (1 / Real.sqrt 2) * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [hwsq x hx]
      congr 1
      have h2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        have hs : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hs]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h2]
    rw [heq, integral_cos_two_mul_eq_sinc]
  have hnum : overlapNum (window 1 0) t =
      (Real.sinc (Real.pi * t - 1 / Real.sqrt 2) + Real.sinc (Real.pi * t + 1 / Real.sqrt 2)) / 2 := by
    unfold overlapNum
    have h1 : (∫ x in a..b, window 1 0 x ^ 2 * Real.cos (2 * Real.pi * t * x)) =
        ∫ x in a..b, (Real.cos (2 * (Real.pi * t - 1 / Real.sqrt 2) * x) +
          Real.cos (2 * (Real.pi * t + 1 / Real.sqrt 2) * x)) / 2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [hwsq x hx]
      have h2 : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
        have hs : Real.sqrt 2 ≠ 0 := by positivity
        field_simp [hs]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have harg1 : 2 * (Real.pi * t - 1 / Real.sqrt 2) * x =
          2 * Real.pi * t * x - Real.sqrt 2 * x := by
        calc 2 * (Real.pi * t - 1 / Real.sqrt 2) * x
            = 2 * Real.pi * t * x - (2 * (1 / Real.sqrt 2)) * x := by ring
          _ = 2 * Real.pi * t * x - Real.sqrt 2 * x := by rw [h2]
      have harg2 : 2 * (Real.pi * t + 1 / Real.sqrt 2) * x =
          2 * Real.pi * t * x + Real.sqrt 2 * x := by
        calc 2 * (Real.pi * t + 1 / Real.sqrt 2) * x
            = 2 * Real.pi * t * x + (2 * (1 / Real.sqrt 2)) * x := by ring
          _ = 2 * Real.pi * t * x + Real.sqrt 2 * x := by rw [h2]
      rw [harg1, harg2, Real.cos_sub, Real.cos_add]
      ring
    rw [h1, intervalIntegral.integral_div, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => Real.cos (2 * (Real.pi * t - 1 / Real.sqrt 2) * x)).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x : ℝ => Real.cos (2 * (Real.pi * t + 1 / Real.sqrt 2) * x)).intervalIntegrable a b),
      integral_cos_two_mul_eq_sinc, integral_cos_two_mul_eq_sinc]
  unfold overlap
  rw [hnum, hden, div_div, mul_comm (2 : ℝ)]

private lemma scale_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ∀ t ∉ Ioc (a * L) (b * L), f t = 0) :
    (∫ t, f t) = L * ∫ x in a..b, f (x * L) := by
  have h := intervalIntegral.smul_integral_comp_mul_right (f := f) (a := a) (b := b) L
  rw [smul_eq_mul, intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right hab.le hL.le)] at h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  exact h.symm

private def profileFun (scale width : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) * Real.smoothTransition (width / 2 - |u|)

private lemma profileFun_scale {scale band : ℝ} (hscale : 0 < scale) (hband : 0 < band) (x : ℝ) :
    profileFun scale (band * scale) (x * (band * scale)) = window band (band * scale)⁻¹ x := by
  have hwidth : 0 < band * scale := mul_pos hband hscale
  simp only [profileFun, window, base, cutoff, inv_pos.mpr hwidth, ↓reduceIte,
    abs_mul, abs_of_pos hwidth, div_inv_eq_mul]
  congr 2
  · field_simp [hscale.ne']
  · dsimp [b]
    ring

private lemma profileFun_zero {scale width : ℝ} {u : ℝ}
    (hu : u ∉ Ioc (a * width) (b * width)) :
    profileFun scale width u = 0 := by
  have hu' : width / 2 ≤ |u| := by
    rcases not_and_or.mp hu with h | h
    · have h' : u ≤ a * width := le_of_not_gt h
      dsimp [a] at h'
      linarith [neg_le_abs u]
    · have h' : b * width < u := lt_of_not_ge h
      dsimp [b] at h'
      linarith [le_abs_self u]
  simp [profileFun, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu')]

private lemma sample_eq_amp {T band : ℝ} (hscale : 0 < Real.log (T / (2 * Real.pi)))
    (hband : 0 < band) (k : ℕ) (ordinate : ℝ) :
    let scale := Real.log (T / (2 * Real.pi))
    let width := band * scale
    let profile := fun u : ℝ => Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
      Real.smoothTransition (width / 2 - |u|)
    let center := T + 2 * Real.pi * k / width
    (∫ u : ℝ, profile u * Real.cos ((ordinate - center) * u)) /
        Real.sqrt (width * ∫ u : ℝ, profile u ^ 2) =
      amp (window band width⁻¹) ((ordinate - T) * width / (2 * Real.pi) - (k : ℝ)) /
        Real.sqrt (energy (window band width⁻¹)) := by
  intro scale width profile center
  have hwidth : 0 < width := mul_pos hband hscale
  have hprof : profile = profileFun scale width := rfl
  have henergy : (∫ u : ℝ, profile u ^ 2) = width * energy (window band width⁻¹) := by
    rw [hprof, scale_integral hwidth (f := fun u => profileFun scale width u ^ 2)]
    · congr 1
      unfold energy
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show width = band * scale from rfl, profileFun_scale hscale hband]
    · intro u hu
      rw [profileFun_zero hu]
      norm_num
  have hnum : (∫ u : ℝ, profile u * Real.cos ((ordinate - center) * u)) =
      width * amp (window band width⁻¹) ((ordinate - T) * width / (2 * Real.pi) - (k : ℝ)) := by
    rw [hprof, scale_integral hwidth (f := fun u => profileFun scale width u * Real.cos ((ordinate - center) * u))]
    · congr 1
      unfold amp
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [show width = band * scale from rfl, profileFun_scale hscale hband]
      congr 2
      dsimp only [center, width]
      have hw : band * scale ≠ 0 := hwidth.ne'
      have hsc : scale ≠ 0 := hscale.ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hw, hsc, hband.ne', hpi]
      ring
    · intro u hu
      rw [profileFun_zero hu, zero_mul]
  rw [hnum, henergy]
  rw [← mul_assoc width width, Real.sqrt_mul (mul_nonneg hwidth.le hwidth.le),
    Real.sqrt_mul_self hwidth.le, mul_div_mul_left _ _ hwidth.ne']

private lemma finite_band_tail_bound {band width T ordinate η : ℝ}
    (hb0 : 0 < band) (hb1 : band < 1)
    (hwidth1 : 1 ≤ width) (hT : 0 ≤ T)
    (hord_lo : T + 1 ≤ ordinate) (hord_hi : ordinate ≤ 2 * T - 1)
    {J : Finset ℤ} {M : ℕ} (hM : ∀ j ∈ J, -(M : ℤ) ≤ j ∧ j ≤ M)
    (hsize : (M : ℝ) + 1 ≤ width / (2 * Real.pi))
    (hJ : ∀ v ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - η) * energy (window band v) ≤ ∑ j ∈ J, amp (window band v) (θ - j) ^ 2) :
    1 - η ≤ ∑ k : Fin ⌊T * width / (2 * Real.pi)⌋₊,
      (amp (window band width⁻¹) ((ordinate - T) * width / (2 * Real.pi) - (k : ℝ)) /
        Real.sqrt (energy (window band width⁻¹))) ^ 2 := by
  let d := ⌊T * width / (2 * Real.pi)⌋₊
  let α := (ordinate - T) * width / (2 * Real.pi)
  let β := T * width / (2 * Real.pi)
  have hwidth0 : 0 < width := by linarith
  have hq : 0 ≤ width / (2 * Real.pi) := by positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hd : (d : ℤ) = ⌊β⌋ := Int.natCast_floor_eq_floor hβ
  have hαl : (M : ℝ) ≤ α := by
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ ordinate - T by linarith) hq
    rw [one_mul, ← mul_div_assoc] at hh
    dsimp [α]
    linarith
  have hαr : α + (M : ℝ) + 1 ≤ β := by
    have hh := mul_le_mul_of_nonneg_right (show ordinate - T + 1 ≤ T by linarith) hq
    rw [add_mul, one_mul, ← mul_div_assoc, ← mul_div_assoc] at hh
    dsimp [α, β]
    linarith
  have hidx0 (j : J) : 0 ≤ ⌊α⌋ + j.val := by
    have hMf : (M : ℤ) ≤ ⌊α⌋ := Int.le_floor.mpr (by simpa using hαl)
    have hj := (hM _ j.property).1
    omega
  have hidxd (j : J) : ⌊α⌋ + j.val < (d : ℤ) := by
    have hj : (j.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (hM _ j.property).2
    have hreal : ((⌊α⌋ + j.val + 1 : ℤ) : ℝ) ≤ β := by
      push_cast
      linarith [Int.floor_le α]
    have hfloor := Int.le_floor.mpr hreal
    omega
  let emb : J ↪ Fin d :=
    ⟨fun j => ⟨(⌊α⌋ + j.val).toNat, by
      have hj₀ := hidx0 j
      have hjd := hidxd j
      omega⟩, by
      intro i j hij
      have h := congrArg Fin.val hij
      change (⌊α⌋ + i.val).toNat = (⌊α⌋ + j.val).toNat at h
      apply Subtype.ext
      have hi := hidx0 i
      have hj := hidx0 j
      omega⟩
  have hemb (j : J) : ((emb j).val : ℝ) = (⌊α⌋ : ℝ) + (j.val : ℝ) := by
    have h : ((emb j).val : ℤ) = ⌊α⌋ + j.val := Int.toNat_of_nonneg (hidx0 j)
    exact_mod_cast h
  have hv : width⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨(inv_pos.mpr hwidth0).le, inv_le_one_of_one_le₀ hwidth1⟩
  have hθ : Int.fract α ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hmass := hJ _ hv _ hθ
  have hE := energy_pos hb0 hb1.le width⁻¹
  calc
    1 - η ≤ (∑ j ∈ J, amp (window band width⁻¹) (Int.fract α - j) ^ 2) /
        energy (window band width⁻¹) := (le_div_iff₀ hE).mpr hmass
    _ = ∑ j : J, (amp (window band width⁻¹) (α - ((emb j).val : ℝ)) /
          Real.sqrt (energy (window band width⁻¹))) ^ 2 := by
      rw [← Finset.sum_coe_sort, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, Real.sq_sqrt hE.le, hemb]
      have hsub : Int.fract α - (j.val : ℝ) = α - ((⌊α⌋ : ℝ) + (j.val : ℝ)) := by
        unfold Int.fract
        ring
      rw [hsub]
    _ = ∑ u ∈ Finset.univ.map emb,
          (amp (window band width⁻¹) (α - (u.val : ℝ)) /
            Real.sqrt (energy (window band width⁻¹))) ^ 2 :=
      (Finset.sum_map Finset.univ emb (fun u : Fin d =>
        (amp (window band width⁻¹) (α - (u.val : ℝ)) /
          Real.sqrt (energy (window band width⁻¹))) ^ 2)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

theorem prove_H2 : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1.H2 := by
  dsimp only [OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1.H2]
  intro radius hradius
  let η : ℝ := radius / 2
  have hη : 0 < η := by positivity
  -- Compact parameter box K = ([1/2, 1] × [0, 1]) × [-100, 100]
  let K : Set ((ℝ × ℝ) × ℝ) := (Icc (1 / 2 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (-100 : ℝ) 100
  have hKcomp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  let Φ : (ℝ × ℝ) × ℝ → ℝ := fun q => overlap (window q.1.1 q.1.2) q.2
  have hΦcont : ContinuousOn Φ K := by
    refine ContinuousOn.div continuous_overlapNum_window.continuousOn
      (continuous_energy_window2.comp continuous_fst).continuousOn ?_
    intro q hq
    exact (energy_pos (by linarith [hq.1.1.1] : (0 : ℝ) < q.1.1) hq.1.1.2 q.1.2).ne'
  have hΦunif : UniformContinuousOn Φ K := hKcomp.uniformContinuousOn_of_continuous hΦcont
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hΦunif η hη
  let δband : ℝ := min (1 / 4) (min (ρ / 2) (ρ / 200))
  have hδband_pos : 0 < δband := by
    dsimp only [δband]
    positivity
  have hδband_le14 : δband ≤ 1 / 4 := min_le_left _ _
  have hδband_le_ρ2 : δband ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδband_le_ρ200 : δband ≤ ρ / 200 := (min_le_right _ _).trans (min_le_right _ _)
  let lower : ℝ := 1 - δband
  have hlower_pos : 0 < lower := by dsimp [lower]; linarith
  have hlower_lt : lower < 1 := by dsimp [lower]; linarith
  refine ⟨lower, hlower_pos, hlower_lt, fun band hband_lo hband_hi => ?_⟩
  have hband_pos : 0 < band := hlower_pos.trans hband_lo
  have hband_half : (1 / 2 : ℝ) ≤ band := by dsimp [lower] at hband_lo; linarith
  have hband_close : 1 - band < ρ / 2 := by dsimp [lower] at hband_lo; linarith
  have hband_gap : 100 * (1 - band) < ρ / 2 := by dsimp [lower] at hband_lo; linarith
  obtain ⟨J, hJ⟩ := finite_band hband_pos hband_hi hη
  obtain ⟨M, hM⟩ := abs_le_band J
  let scaleFun : ℝ → ℝ := fun T => Real.log (T / (2 * Real.pi))
  let widthFun : ℝ → ℝ := fun T => band * scaleFun T
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hscale_top : Tendsto scaleFun atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const h2pi)
  have hwidth_top : Tendsto widthFun atTop atTop :=
    hscale_top.const_mul_atTop hband_pos
  have hinv_width : Tendsto (fun T => (widthFun T)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hwidth_top
  have hlog_ratio : Tendsto (fun T => Real.log (2 * Real.pi) / Real.log T) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log (2 * Real.pi))
  filter_upwards [
    eventually_ge_atTop (4 : ℝ),
    eventually_gt_atTop (2 * Real.pi),
    hscale_top.eventually_gt_atTop 0,
    hwidth_top.eventually_ge_atTop 1,
    (hwidth_top.atTop_div_const h2pi).eventually_ge_atTop ((M : ℝ) + 1),
    hinv_width.eventually (Iio_mem_nhds hρ_pos),
    hlog_ratio.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ρ / 200))
  ] with T hT4 hT2pi hscale_pos hwidth1 hsize hwidth_inv_lt hlog_err_lt
  set scale := Real.log (T / (2 * Real.pi)) with hscale_def
  set width := band * scale with hwidth_def
  have hwidth_pos : 0 < width := by linarith
  have hE_pos : 0 < energy (window band width⁻¹) := energy_pos hband_pos hband_hi.le width⁻¹
  have hsqrtE_pos : 0 < Real.sqrt (energy (window band width⁻¹)) := Real.sqrt_pos.2 hE_pos
  let d := ⌊T * width / (2 * Real.pi)⌋₊
  let finEmb : Fin d ↪ ℤ := ⟨fun k => (k.val : ℤ), fun i j h => Fin.ext (Int.ofNat_inj.mp h)⟩
  let s : Finset ℤ := Finset.univ.map finEmb
  -- Helper: normalized Fourier sequence for any ordinate
  let seq (ord : ℝ) (k : ℤ) : ℝ :=
    amp (window band width⁻¹) ((ord - T) * width / (2 * Real.pi) - (k : ℝ)) /
      Real.sqrt (energy (window band width⁻¹))
  have hseq_hasSum (ord : ℝ) : HasSum (fun k : ℤ => seq ord k ^ 2) 1 := by
    have h := (hasSum_amp (continuous_window band width⁻¹) (even_window band width⁻¹)
      (abs_window_le_one band width⁻¹) ((ord - T) * width / (2 * Real.pi))).div_const
      (energy (window band width⁻¹))
    rw [div_self hE_pos.ne'] at h
    have heq : (fun k : ℤ => amp (window band width⁻¹) ((ord - T) * width / (2 * Real.pi) - (k : ℝ)) ^ 2 /
        energy (window band width⁻¹)) = fun k : ℤ => seq ord k ^ 2 := by
      funext k
      dsimp only [seq]
      rw [div_pow, Real.sq_sqrt hE_pos.le]
    exact heq ▸ h
  have hsample_eq (k : Fin d) (ord : ℝ) :
      (∫ u : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
        Real.smoothTransition (width / 2 - |u|)) *
        Real.cos ((ord - (T + 2 * Real.pi * (k.val : ℝ) / width)) * u)) /
      Real.sqrt (width * ∫ u : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * u / scale)) *
        Real.smoothTransition (width / 2 - |u|)) ^ 2) =
      seq ord (k.val : ℤ) := by
    have h := sample_eq_amp hscale_pos hband_pos k.val ord
    simpa only [seq, Int.cast_natCast, hscale_def, hwidth_def] using h
  constructor
  · -- Part 1: Column ℓ² norm ≤ 1 for every ordinate u
    intro u
    have hsum_eq : (∑ k : Fin d,
        ((∫ x : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * x / scale)) *
          Real.smoothTransition (width / 2 - |x|)) *
          Real.cos ((u - (T + 2 * Real.pi * (k.val : ℝ) / width)) * x)) /
        Real.sqrt (width * ∫ x : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * x / scale)) *
          Real.smoothTransition (width / 2 - |x|)) ^ 2)) ^ 2) =
        ∑ k ∈ s, seq u k ^ 2 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsample_eq k u]
      rfl
    rw [hsum_eq]
    have hs_le := (hseq_hasSum u).summable.sum_le_tsum s (fun k _ => sq_nonneg _)
    rwa [(hseq_hasSum u).tsum_eq] at hs_le
  · -- Part 2: Inner product recovers kernel gap within radius
    intro u v hu hv hgap_le
    have hsqrtT : 1 ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hu_lo : T + 1 ≤ u := by linarith [hu.1]
    have hu_hi : u ≤ 2 * T - 1 := by linarith [hu.2]
    have hv_lo : T + 1 ≤ v := by linarith [hv.1]
    have hv_hi : v ≤ 2 * T - 1 := by linarith [hv.2]
    have hwidth1' : 1 ≤ width := hwidth1
    have hsize' : (M : ℝ) + 1 ≤ width / (2 * Real.pi) := hsize
    have hfinEmb (k : Fin d) : ((finEmb k : ℤ) : ℝ) = (k.val : ℝ) := Int.cast_natCast k.val
    have htail_u : 1 - η ≤ ∑ k ∈ s, seq u k ^ 2 := by
      have h := finite_band_tail_bound hband_pos hband_hi hwidth1' (by linarith : 0 ≤ T)
        hu_lo hu_hi hM hsize' hJ
      refine h.trans_eq ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [seq]
      rw [hfinEmb k]
    have htail_v : 1 - η ≤ ∑ k ∈ s, seq v k ^ 2 := by
      have h := finite_band_tail_bound hband_pos hband_hi hwidth1' (by linarith : 0 ≤ T)
        hv_lo hv_hi hM hsize' hJ
      refine h.trans_eq ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [seq]
      rw [hfinEmb k]
    let αu := (u - T) * width / (2 * Real.pi)
    let αv := (v - T) * width / (2 * Real.pi)
    let δ := αu - αv
    have hmul_hasSum : HasSum (fun k : ℤ => seq u k * seq v k) (overlap (window band width⁻¹) δ) := by
      have h := (hasSum_amp_mul (continuous_window band width⁻¹) (even_window band width⁻¹)
        (abs_window_le_one band width⁻¹) αu αv).div_const (energy (window band width⁻¹))
      have heq : (fun k : ℤ => amp (window band width⁻¹) (αu - (k : ℝ)) *
          amp (window band width⁻¹) (αv - (k : ℝ)) / energy (window band width⁻¹)) =
          fun k : ℤ => seq u k * seq v k := by
        funext k
        dsimp only [seq, αu, αv]
        rw [div_mul_div_comm, Real.mul_self_sqrt hE_pos.le]
      exact heq ▸ h
    have hinner_err : |overlap (window band width⁻¹) δ - ∑ k ∈ s, seq u k * seq v k| ≤ η := by
      have h := abs_sub_finset_sum_le_defects s (hseq_hasSum u) (hseq_hasSum v) hmul_hasSum
      linarith
    -- Now compare overlap (window band width⁻¹) δ with kernel gap via uniform continuity of Φ on K
    let gap := u * (Real.log T / (2 * Real.pi)) - v * (Real.log T / (2 * Real.pi))
    have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith : (1 : ℝ) < T)
    have hlog2pi_pos : 0 < Real.log (2 * Real.pi) :=
      Real.log_pos (by linarith [Real.pi_gt_three] : (1 : ℝ) < 2 * Real.pi)
    have hscale_eq : scale = Real.log T - Real.log (2 * Real.pi) :=
      Real.log_div (by linarith : T ≠ 0) h2pi.ne'
    have hratio_pos : 0 < scale / Real.log T := div_pos hscale_pos hlogT_pos
    have hratio_lt : scale / Real.log T < 1 := by
      rw [div_lt_one hlogT_pos, hscale_eq]
      linarith
    have hδ_eq : δ = band * (scale / Real.log T) * gap := by
      dsimp only [δ, αu, αv, gap, width]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hlogT_pos.ne']
      ring
    have hδ_abs : |δ| ≤ 100 := by
      rw [hδ_eq, abs_mul, abs_mul, abs_of_pos hband_pos, abs_of_pos hratio_pos]
      have hprod : band * (scale / Real.log T) ≤ 1 :=
        mul_le_one₀ hband_hi.le hratio_pos.le hratio_lt.le
      calc band * (scale / Real.log T) * |gap| ≤ 1 * |gap| :=
            mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        _ = |gap| := one_mul _
        _ ≤ 100 := hgap_le
    have hδ_dist : |δ - gap| < ρ := by
      have hsub : δ - gap = -(1 - band * (scale / Real.log T)) * gap := by
        rw [hδ_eq]; ring
      have h1 : 0 ≤ 1 - band * (scale / Real.log T) := by
        have : band * (scale / Real.log T) ≤ 1 :=
          mul_le_one₀ hband_hi.le hratio_pos.le hratio_lt.le
        linarith
      rw [hsub, abs_mul, abs_neg, abs_of_nonneg h1]
      have hdecomp : 1 - band * (scale / Real.log T) =
          (1 - band) + band * (Real.log (2 * Real.pi) / Real.log T) := by
        rw [hscale_eq, sub_div, div_self hlogT_pos.ne']
        ring
      have hcoef : 1 - band * (scale / Real.log T) < ρ / 100 := by
        rw [hdecomp]
        have hterm2 : band * (Real.log (2 * Real.pi) / Real.log T) < ρ / 200 := by
          calc band * (Real.log (2 * Real.pi) / Real.log T)
              ≤ 1 * (Real.log (2 * Real.pi) / Real.log T) :=
                mul_le_mul_of_nonneg_right hband_hi.le (div_nonneg hlog2pi_pos.le hlogT_pos.le)
            _ = Real.log (2 * Real.pi) / Real.log T := one_mul _
            _ < ρ / 200 := hlog_err_lt
        linarith
      calc (1 - band * (scale / Real.log T)) * |gap|
          ≤ (1 - band * (scale / Real.log T)) * 100 :=
            mul_le_mul_of_nonneg_left hgap_le h1
        _ < (ρ / 100) * 100 := by linarith
        _ = ρ := by ring
    have hq1_mem : ((band, width⁻¹), δ) ∈ K := by
      refine ⟨⟨⟨hband_half, hband_hi.le⟩, ⟨(inv_pos.mpr hwidth_pos).le, inv_le_one_of_one_le₀ hwidth1⟩⟩,
        abs_le.mp hδ_abs⟩
    have hq2_mem : ((1, 0), gap) ∈ K := by
      refine ⟨⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩, abs_le.mp hgap_le⟩
    have hdist : dist (((band, width⁻¹), δ) : (ℝ × ℝ) × ℝ) ((1, 0), gap) < ρ := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Real.dist_eq, abs_of_neg (by linarith : band - 1 < 0)]
        linarith
      · rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hwidth_pos)]
        exact hwidth_inv_lt
      · rw [Real.dist_eq]
        exact hδ_dist
    have hΦ_err : |overlap (window band width⁻¹) δ -
        (Real.sinc (Real.pi * gap - 1 / Real.sqrt 2) + Real.sinc (Real.pi * gap + 1 / Real.sqrt 2)) /
          (2 * Real.sinc (1 / Real.sqrt 2))| < η := by
      have h := hρ _ hq1_mem _ hq2_mem hdist
      rw [Real.dist_eq] at h
      simpa only [Φ, overlap_at_one_zero] using h
    have hinner_eq : (∑ k : Fin d,
        ((∫ x : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * x / scale)) *
          Real.smoothTransition (width / 2 - |x|)) *
          Real.cos ((u - (T + 2 * Real.pi * (k.val : ℝ) / width)) * x)) /
        Real.sqrt (width * ∫ x : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * x / scale)) *
          Real.smoothTransition (width / 2 - |x|)) ^ 2)) *
        ((∫ x : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * x / scale)) *
          Real.smoothTransition (width / 2 - |x|)) *
          Real.cos ((v - (T + 2 * Real.pi * (k.val : ℝ) / width)) * x)) /
        Real.sqrt (width * ∫ x : ℝ, (Real.sqrt (Real.cos (Real.sqrt 2 * x / scale)) *
          Real.smoothTransition (width / 2 - |x|)) ^ 2))) =
        ∑ k ∈ s, seq u k * seq v k := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsample_eq k u, hsample_eq k v]
      rfl
    rw [hinner_eq]
    have htri1 := abs_sub_abs_le_abs_sub
      ((Real.sinc (Real.pi * gap - 1 / Real.sqrt 2) + Real.sinc (Real.pi * gap + 1 / Real.sqrt 2)) /
        (2 * Real.sinc (1 / Real.sqrt 2))) (overlap (window band width⁻¹) δ)
    have htri2 := abs_sub_abs_le_abs_sub (overlap (window band width⁻¹) δ) (∑ k ∈ s, seq u k * seq v k)
    rw [abs_sub_comm] at hΦ_err
    dsimp only [η] at hΦ_err hinner_err
    linarith

end

end OMA.DirichletFourierGrid

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R1_H1_R1.H2 :=
  OMA.DirichletFourierGrid.prove_H2
