import OMAStatements.S_mo_123074
import Mathlib

open OMA.S_mo_123074
open MeasureTheory Set Real Filter Topology
open scoped Interval

noncomputable section

private lemma beta_dens_pos (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < betaDens a b x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)

private lemma beta_dens_ofReal (a b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((betaDens a b x : ℝ) : ℂ) =
      (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) := by
  rw [betaDens, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  push_cast
  rfl

private lemma beta_complex_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ =>
      (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)) (Ioo 0 1) := by
  have h := Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h

private lemma beta_dens_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (betaDens a b) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
  refine (beta_complex_integrable ha hb).re.congr
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => ?_))
  dsimp only
  rw [← beta_dens_ofReal a b hx, RCLike.re_to_complex, Complex.ofReal_re]

private lemma beta_dens_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0 : ℝ)..1, betaDens a b x) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  rw [← ProbabilityTheory.beta, ProbabilityTheory.beta_eq_betaIntegralReal a b ha hb,
    Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← RCLike.re_to_complex,
    ← integral_re (beta_complex_integrable ha hb)]
  refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
  rw [← beta_dens_ofReal a b hx, RCLike.re_to_complex, Complex.ofReal_re]

private lemma beta_dens_continuousAt {a b x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (betaDens a b) x := by
  apply ContinuousAt.mul
  · exact continuousAt_rpow_const x _ (.inl hx.1.ne')
  · exact (continuousAt_rpow_const (1 - x) _ (.inl (sub_pos.mpr hx.2).ne')).comp
      (continuousAt_const.sub continuousAt_id)

private lemma beta_dens_subinterval {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    IntervalIntegrable (betaDens a b) volume x y :=
  (beta_dens_integrable ha hb).mono_set (by
    rw [uIcc_of_le hxy, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hx hy)

private lemma beta_dens_integral_pos {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) :
    0 < ∫ t in x..y, betaDens a b t := by
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (beta_dens_subinterval ha hb hx hxy.le hy)
    (fun t ht => beta_dens_pos a b ⟨hx.trans_lt ht.1, ht.2.trans_le hy⟩) hxy

private lemma beta_dens_centered {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in (0 : ℝ)..1, betaDens a b x * (x - a / (a + b))) = 0 := by
  have hint : IntervalIntegrable (fun x => betaDens a b x * (x - a / (a + b))) volume 0 1 :=
    (beta_dens_integrable ha hb).mul_continuousOn (by fun_prop)
  have hc : Continuous (fun x : ℝ => x ^ a * (1 - x) ^ b) :=
    (continuous_rpow_const ha.le).mul ((continuous_rpow_const hb.le).comp
      (continuous_const.sub continuous_id))
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x : ℝ => x ^ a * (1 - x) ^ b)
        (-(a + b) * (betaDens a b x * (x - a / (a + b)))) x := by
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    have h₁ := (hasDerivAt_id x).rpow_const (p := a) (.inl hx.1.ne')
    have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
      (p := b) (.inl hx'.ne')
    have hr (z p : ℝ) (hz : 0 < z) : z ^ p = z ^ (p - 1) * z := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [Real.rpow_add hz, Real.rpow_one]
    convert h₁.mul h₂ using 1 <;> try rfl
    simp only [Pi.sub_apply, id_eq, one_mul, zero_sub, betaDens]
    rw [hr x a hx.1, hr (1 - x) b hx']
    field_simp [ne_of_gt (add_pos ha hb)]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hc.continuousOn hd (hint.const_mul (-(a + b)))
  rw [intervalIntegral.integral_const_mul] at he
  simp [Real.zero_rpow ha.ne', Real.zero_rpow hb.ne'] at he
  exact he.resolve_left (by linarith)

private lemma antitone_deriv_tangent {D : Set ℝ} (hD : Convex ℝ D) {f g : ℝ → ℝ}
    (hd : ∀ x ∈ D, HasDerivAt f (g x) x) (hanti : AntitoneOn g D)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    f y ≤ f x + g x * (y - x) := by
  have hc : ConcaveOn ℝ D f := by
    refine AntitoneOn.concaveOn_of_deriv hD
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt) ?_
    intro z hz w hw hzw
    rw [(hd z (interior_subset hz)).deriv, (hd w (interior_subset hw)).deriv]
    exact hanti (interior_subset hz) (interior_subset hw) hzw
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h := hc.slope_le_of_hasDerivAt hx hy hxy (hd x hx)
    rw [slope_def_field] at h
    linarith [(div_le_iff₀ (sub_pos.mpr hxy)).mp h]
  · simp
  · have h := hc.le_slope_of_hasDerivAt hy hx hyx (hd x hx)
    rw [slope_def_field] at h
    linarith [(le_div_iff₀ (sub_pos.mpr hyx)).mp h]

private lemma beta_tail_ratio {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    AntitoneOn (fun x => (∫ t in x..1, betaDens a b t) / betaDens a b x) (Ioo 0 1) := by
  let f := betaDens a b
  let S := fun x : ℝ => ∫ t in x..1, f t
  have ha₀ : 0 < a := by linarith
  have hpos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < f x := beta_dens_pos a b hx
  intro x hx y hy hxy
  change S y / f y ≤ S x / f x
  have htail (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) : S v ≤ S u := by
    have hu₁ := beta_dens_subinterval ha₀ hb hu huv hv
    have hv₁ := beta_dens_subinterval ha₀ hb (hu.trans huv) hv le_rfl
    have hn : 0 ≤ ∫ t in u..v, f t := by
      rw [intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
        (hpos t ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩).le
    have h := intervalIntegral.integral_add_adjacent_intervals hu₁ hv₁
    change (∫ t in u..v, f t) + S v = S u at h
    linarith
  rcases le_total b 1 with hb₁ | hb₁
  · have hmono : f x ≤ f y := by
      dsimp [f, betaDens]
      exact mul_le_mul (Real.rpow_le_rpow hx.1.le hxy (by linarith))
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2) (by linarith) (by linarith))
        (Real.rpow_nonneg (sub_pos.mpr hx.2).le _) (Real.rpow_nonneg hy.1.le _)
    calc
      S y / f y ≤ S x / f y :=
        div_le_div_of_nonneg_right (htail x y hx.1.le hxy hy.2.le) (hpos y hy).le
      _ ≤ S x / f x := div_le_div_of_nonneg_left
        (beta_dens_integral_pos ha₀ hb hx.1.le hx.2 le_rfl).le (hpos x hx) hmono
  · have hfi (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
        IntervalIntegrable (fun t => f (t + z) / f z) volume 0 (1 - z) := by
      have h := ((beta_dens_subinterval ha₀ hb hz.1.le hz.2.le le_rfl).comp_add_right z).div_const
        (f z)
      simpa [f] using h
    have hrep (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) :
        S z / f z = ∫ t in (0 : ℝ)..(1 - z), f (t + z) / f z := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_add_right]
      simp [S]
    have hshort : 0 ≤ 1 - y := by linarith [hy.2]
    have hlong : 1 - y ≤ 1 - x := by linarith
    have hix := (hfi x hx).mono_set (by
      rw [uIcc_of_le hshort, uIcc_of_le (hshort.trans hlong)]
      exact Icc_subset_Icc_right hlong)
    have hratio (z t : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo 0 (1 - z)) :
        f (t + z) / f z =
          ((t + z) / z) ^ (a - 1) * ((1 - (t + z)) / (1 - z)) ^ (b - 1) := by
      dsimp [f, betaDens]
      rw [Real.div_rpow (by linarith [hz.1, ht.1]) hz.1.le,
        Real.div_rpow (by linarith [ht.2]) (sub_pos.mpr hz.2).le, div_mul_div_comm]
    calc
      S y / f y = ∫ t in (0 : ℝ)..(1 - y), f (t + y) / f y := hrep y hy
      _ ≤ ∫ t in (0 : ℝ)..(1 - y), f (t + x) / f x := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hshort (hfi y hy) hix
        intro t ht
        rw [hratio y t hy ht, hratio x t hx ⟨ht.1, ht.2.trans_le hlong⟩]
        have h₁ : (t + y) / y ≤ (t + x) / x := by
          apply (div_le_div_iff₀ hy.1 hx.1).mpr
          nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hxy)]
        have h₂ : (1 - (t + y)) / (1 - y) ≤ (1 - (t + x)) / (1 - x) := by
          apply (div_le_div_iff₀ (sub_pos.mpr hy.2) (sub_pos.mpr hx.2)).mpr
          nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hxy)]
        have ht₁ : 0 ≤ (t + y) / y := div_nonneg (by linarith [ht.1, hy.1]) hy.1.le
        have ht₂ : 0 ≤ (1 - (t + y)) / (1 - y) :=
          div_nonneg (by linarith [ht.2]) (sub_pos.mpr hy.2).le
        exact mul_le_mul (Real.rpow_le_rpow ht₁ h₁ (by linarith))
          (Real.rpow_le_rpow ht₂ h₂ (by linarith)) (Real.rpow_nonneg ht₂ _)
          (Real.rpow_nonneg (ht₁.trans h₁) _)
      _ ≤ ∫ t in (0 : ℝ)..(1 - x), f (t + x) / f x := by
        have hi := (hfi x hx).mono_set (by
          rw [uIcc_of_le hlong, uIcc_of_le (hshort.trans hlong)]
          exact Icc_subset_Icc hshort le_rfl)
        have hn : 0 ≤ ∫ t in (1 - y)..(1 - x), f (t + x) / f x := by
          rw [intervalIntegral.integral_of_le hlong, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
            div_nonneg (hpos _ ⟨by linarith [ht.1, hx.1, hy.2], by linarith [ht.2]⟩).le
              (hpos x hx).le
        linarith [intervalIntegral.integral_add_adjacent_intervals hix hi]
      _ = S x / f x := (hrep x hx).symm

/-- An increasing hazard rate gives exponential mass at or above the mean. -/
private lemma beta_cdf_le_exp {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    betaCdf a b (a / (a + b)) ≤ 1 - Real.exp (-1) := by
  let f := betaDens a b
  let S := fun x : ℝ => ∫ t in x..1, f t
  let m := a / (a + b)
  let g := fun x => -f x / S x
  have ha₀ : 0 < a := by linarith
  have hm : m ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha₀ (add_pos ha₀ hb), (div_lt_one (add_pos ha₀ hb)).mpr (by linarith)⟩
  have hS (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) : 0 < S x :=
    beta_dens_integral_pos ha₀ hb hx hx' le_rfl
  have hFm : Measurable f := by unfold f betaDens; fun_prop
  have hdf (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt S (-f x) x :=
    intervalIntegral.integral_hasDerivAt_left
      (beta_dens_subinterval ha₀ hb hx.1.le hx.2.le le_rfl)
      hFm.stronglyMeasurable.stronglyMeasurableAtFilter
      (beta_dens_continuousAt hx)
  have hg (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => Real.log (S x)) (g x) x :=
    (hdf x hx).log (hS x hx.1.le hx.2).ne'
  have hganti : AntitoneOn g (Ioo 0 1) := by
    intro x hx y hy hxy
    have h := beta_tail_ratio ha hb hx hy hxy
    change S y / f y ≤ S x / f x at h
    have hh := (div_le_div_iff₀ (beta_dens_pos a b hy) (beta_dens_pos a b hx)).mp h
    change -f y / S y ≤ -f x / S x
    apply (div_le_div_iff₀ (hS y hy.1.le hy.2) (hS x hx.1.le hx.2)).mpr
    linarith
  let H := fun x : ℝ =>
    S x * Real.log (S x) - S x +
      Real.log (S m) * (∫ t in (0 : ℝ)..x, f t) +
      g m * (∫ t in (0 : ℝ)..x, f t * (t - m))
  have hI : IntervalIntegrable f volume 0 1 := beta_dens_integrable ha₀ hb
  have hIc : IntervalIntegrable (fun t => f t * (t - m)) volume 0 1 :=
    hI.mul_continuousOn (by fun_prop)
  have hcontS : ContinuousOn S (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    apply intervalIntegral.continuousOn_primitive_interval_left
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hI
  have hcontF := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
  have hcontC := intervalIntegral.continuousOn_primitive_interval' hIc left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hcontF hcontC
  have hcont : ContinuousOn H (Icc 0 1) :=
    (((Real.continuous_mul_log.comp_continuousOn hcontS).sub hcontS).add
      (continuousOn_const.mul hcontF)).add (continuousOn_const.mul hcontC)
  have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt H
      (f x * (Real.log (S m) + g m * (x - m) - Real.log (S x))) x := by
    have hsub : [[(0 : ℝ), x]] ⊆ [[(0 : ℝ), 1]] := by
      rw [uIcc_of_le hx.1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2.le
    have hCm : Measurable (fun t => f t * (t - m)) := by fun_prop
    have hF := intervalIntegral.integral_hasDerivAt_right (hI.mono_set hsub)
      hFm.stronglyMeasurable.stronglyMeasurableAtFilter (beta_dens_continuousAt hx)
    have hC := intervalIntegral.integral_hasDerivAt_right (hIc.mono_set hsub)
      hCm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((beta_dens_continuousAt hx).mul (continuousAt_id.sub_const _))
    have hlog := (Real.hasDerivAt_mul_log (hS x hx.1.le hx.2).ne').comp x (hdf x hx)
    convert ((hlog.sub (hdf x hx)).add (hF.const_mul (Real.log (S m)))).add
      (hC.const_mul (g m)) using 1 <;> first | rfl | ring
  have hM : MonotoneOn H (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · rw [interior_Icc]
      exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hderiv x hx).deriv]
      exact mul_nonneg (beta_dens_pos a b hx).le (sub_nonneg.mpr
        (antitone_deriv_tangent (convex_Ioo 0 1) hg hganti hm hx))
  have hEnds := hM (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hH₀ : H 0 = S 0 * Real.log (S 0) - S 0 := by simp [H]
  have hH₁ : H 1 = Real.log (S m) * S 0 := by
    have hC : (∫ t in (0 : ℝ)..1, f t * (t - m)) = 0 := beta_dens_centered ha₀ hb
    simp [H, hC, S]
  rw [hH₀, hH₁] at hEnds
  have hB := hS 0 le_rfl zero_lt_one
  have hlog : Real.log (S 0) - 1 ≤ Real.log (S m) := by
    apply (mul_le_mul_iff_right₀ hB).mp
    linarith only [hEnds]
  have hmass : Real.exp (-1) ≤ S m / S 0 := by
    rw [← Real.log_le_log_iff (Real.exp_pos _) (div_pos (hS m hm.1.le hm.2) hB),
      Real.log_exp, Real.log_div (hS m hm.1.le hm.2).ne' hB.ne']
    linarith only [hlog]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (beta_dens_subinterval ha₀ hb le_rfl hm.1.le hm.2.le)
    (beta_dens_subinterval ha₀ hb hm.1.le hm.2.le le_rfl)
  change (∫ t in (0 : ℝ)..m, f t) + S m = S 0 at hadd
  change (∫ t in (0 : ℝ)..m, f t) / S 0 ≤ _
  apply (div_le_iff₀ hB).mpr
  linarith only [hadd, (le_div_iff₀ hB).mp hmass]

private def gammaKernel (a x : ℝ) : ℝ :=
  x ^ (a - 1) * Real.exp (-x)

private def gammaPrimitive (a x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, gammaKernel a t

private lemma gamma_kernel_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (gammaKernel a) (Ioi 0) := by
  change IntegrableOn (fun x => x ^ (a - 1) * Real.exp (-x)) (Ioi 0)
  simpa only [mul_comm] using Real.GammaIntegral_convergent ha

private lemma gamma_kernel_integral {a : ℝ} (ha : 0 < a) :
    (∫ y in Ioi (0 : ℝ), gammaKernel a y) = Real.Gamma a := by
  simpa only [gammaKernel, mul_comm] using (Real.Gamma_eq_integral ha).symm

private lemma gamma_kernel_pos (a : ℝ) {y : ℝ} (hy : 0 < y) : 0 < gammaKernel a y :=
  mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _)

private def mixtureKernel (a b t y : ℝ) : ℝ :=
  (t ^ (a - 1) * (1 - t) ^ (-a - 1)) *
    (y ^ (a + b - 1) * Real.exp (-(1 / (1 - t) * y)))

private lemma mixture_kernel_subst (a b : ℝ) {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : 0 < y) :
    gammaKernel b y * (gammaKernel a (y * t / (1 - t)) * (y / (1 - t) ^ 2)) =
      mixtureKernel a b t y := by
  have ht' : 0 < 1 - t := sub_pos.mpr ht.2
  have hyexp : y * y ^ (a - 1) * y ^ (b - 1) = y ^ (a + b - 1) := by
    calc
      _ = y ^ (1 : ℝ) * y ^ (a - 1) * y ^ (b - 1) := by rw [Real.rpow_one]
      _ = y ^ (1 + (a - 1) + (b - 1)) := by rw [Real.rpow_add hy, Real.rpow_add hy]
      _ = _ := by congr 1; ring
  have htexp : (1 - t) ^ 2 * (1 - t) ^ (a - 1) = (1 - t) ^ (a + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht']
    congr 1
    norm_num
    ring
  have hexp : -y + -(y * t / (1 - t)) = -(1 / (1 - t) * y) := by
    field_simp [ht'.ne']
    ring
  simp only [gammaKernel, mixtureKernel]
  rw [Real.div_rpow (mul_nonneg hy.le ht.1.le) ht'.le, Real.mul_rpow hy.le ht.1.le,
    show -a - 1 = -(a + 1) by ring, Real.rpow_neg ht'.le]
  calc
    _ = ((y * y ^ (a - 1) * y ^ (b - 1)) * t ^ (a - 1)) /
        ((1 - t) ^ 2 * (1 - t) ^ (a - 1)) *
        (Real.exp (-y) * Real.exp (-(y * t / (1 - t)))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [hyexp, htexp, ← Real.exp_add, hexp]; ring

/-- Substitution in the product of two Gamma densities gives the Beta integral. -/
private lemma beta_gamma_mixture {a b m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : m ∈ Ioo (0 : ℝ) 1) :
    betaCdf a b m =
      (∫ y in Ioi (0 : ℝ), gammaKernel b y * gammaPrimitive a (y * m / (1 - m))) /
        (Real.Gamma a * Real.Gamma b) := by
  let c := fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (-a - 1)
  have hsmall (t : ℝ) (ht : t ∈ Ioo 0 m) : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨ht.1, ht.2.trans hm.2⟩
  have hnonneg (t y : ℝ) (ht : t ∈ Ioo 0 m) (hy : y ∈ Ioi (0 : ℝ)) :
      0 ≤ mixtureKernel a b t y := by
    have ht' := (hsmall t ht).2
    have ht₀ := ht.1
    have hy₀ : 0 < y := hy
    unfold mixtureKernel
    positivity
  have hyInt (t : ℝ) (ht : t ∈ Ioo 0 m) :
      IntegrableOn (mixtureKernel a b t) (Ioi 0) := by
    have hr : 0 < 1 / (1 - t) := one_div_pos.mpr (sub_pos.mpr (hsmall t ht).2)
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := a + b - 1) (by linarith) zero_lt_one hr
    simp only [Real.rpow_one, neg_mul] at h
    exact h.const_mul (c t)
  have hyEval (t : ℝ) (ht : t ∈ Ioo 0 m) :
      (∫ y in Ioi (0 : ℝ), mixtureKernel a b t y) =
        Real.Gamma (a + b) * betaDens a b t := by
    have ht' : 0 < 1 - t := sub_pos.mpr (hsmall t ht).2
    change (∫ y in Ioi (0 : ℝ), c t *
      (y ^ (a + b - 1) * Real.exp (-(1 / (1 - t) * y)))) = _
    rw [integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (add_pos ha hb) (one_div_pos.mpr ht'),
      one_div_one_div]
    have hpow : (1 - t) ^ (-a - 1) * (1 - t) ^ (a + b) = (1 - t) ^ (b - 1) := by
      rw [← Real.rpow_add ht']
      congr 1
      ring
    change t ^ (a - 1) * (1 - t) ^ (-a - 1) *
      ((1 - t) ^ (a + b) * Real.Gamma (a + b)) = _
    calc
      _ = (1 - t) ^ (-a - 1) * (1 - t) ^ (a + b) *
        (Real.Gamma (a + b) * t ^ (a - 1)) := by ring
      _ = _ := by rw [hpow, betaDens]; ring
  have hfprod : Integrable (Function.uncurry (mixtureKernel a b))
      ((volume.restrict (Ioo 0 m)).prod (volume.restrict (Ioi 0))) := by
    have hfmeas : Measurable (Function.uncurry (mixtureKernel a b)) := by
      unfold Function.uncurry mixtureKernel
      fun_prop
    apply (integrable_prod_iff hfmeas.aestronglyMeasurable).mpr
    constructor
    · exact ae_restrict_of_forall_mem measurableSet_Ioo hyInt
    · have hBeta := (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.1.le).mp
        (beta_dens_subinterval ha hb le_rfl hm.1.le hm.2.le)
      refine (hBeta.const_mul (Real.Gamma (a + b))).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht => ?_))
      change Real.Gamma (a + b) * betaDens a b t =
        ∫ y in Ioi (0 : ℝ), ‖mixtureKernel a b t y‖
      rw [← hyEval t ht]
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
        (Real.norm_of_nonneg (hnonneg t y ht hy)).symm)
  have hsub (y : ℝ) (hy : 0 < y) :
      gammaKernel b y * gammaPrimitive a (y * m / (1 - m)) =
        ∫ t in Ioo 0 m, mixtureKernel a b t y := by
    let u : ℝ → ℝ := fun t => y * t / (1 - t)
    let u' : ℝ → ℝ := fun t => y / (1 - t) ^ 2
    have hud (t : ℝ) (ht : t < 1) : HasDerivAt u (u' t) t := by
      have h := ((hasDerivAt_id t).const_mul y).div
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) (sub_pos.mpr ht).ne'
      convert h using 1 <;> try rfl
      dsimp [u']
      ring
    have huc : ContinuousOn u [[(0 : ℝ), m]] := by
      rw [uIcc_of_le hm.1.le]
      exact fun t ht => (hud t (ht.2.trans_lt hm.2)).continuousAt.continuousWithinAt
    have hder (t : ℝ) (ht : t ∈ Ioo (min 0 m) (max 0 m)) :
        HasDerivAt u (u' t) t := by
      rw [min_eq_left hm.1.le, max_eq_right hm.1.le] at ht
      exact hud t (ht.2.trans hm.2)
    have hnon (t : ℝ) (_ : t ∈ Ioo (min 0 m) (max 0 m)) : 0 ≤ u' t := by
      dsimp [u']
      positivity
    have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := gammaKernel a) huc hder hnon
    have hz : u 0 = 0 := by simp [u]
    rw [hz] at hchange
    change gammaKernel b y * (∫ t in (0 : ℝ)..u m, gammaKernel a t) = _
    rw [← hchange, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hm.1.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun t ht =>
      mixture_kernel_subst a b (hsmall t ht) hy)
  have hnum :
      (∫ y in Ioi (0 : ℝ), gammaKernel b y * gammaPrimitive a (y * m / (1 - m))) =
        Real.Gamma (a + b) * (∫ t in (0 : ℝ)..m, betaDens a b t) := by
    calc
      _ = ∫ y in Ioi (0 : ℝ), ∫ t in Ioo 0 m, mixtureKernel a b t y :=
        setIntegral_congr_fun measurableSet_Ioi (fun y hy => hsub y hy)
      _ = ∫ t in Ioo 0 m, ∫ y in Ioi (0 : ℝ), mixtureKernel a b t y :=
        (integral_integral_swap hfprod).symm
      _ = _ := by
        rw [intervalIntegral.integral_of_le hm.1.le, integral_Ioc_eq_integral_Ioo,
          ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo hyEval
  rw [betaCdf, beta_dens_integral ha hb, hnum, div_div_eq_mul_div, mul_comm (Real.Gamma (a + b))]

private lemma beta_gamma_mixture_mean {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaCdf a b (a / (a + b)) =
      (∫ y in Ioi (0 : ℝ), gammaKernel b y * gammaPrimitive a (a * y / b)) /
        (Real.Gamma a * Real.Gamma b) := by
  have hab := add_pos ha hb
  have hm : a / (a + b) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ha hab, (div_lt_one hab).mpr (by linarith)⟩
  rw [beta_gamma_mixture ha hb hm]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  have hh : 1 - a / (a + b) = b / (a + b) := by field_simp; ring
  rw [hh]
  field_simp [hab.ne', hb.ne']

private def gaussianPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2 / 2)

private lemma gaussian_kernel_continuous : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by
  fun_prop

private lemma gamma_half_primitive {x : ℝ} (hx : 0 ≤ x) :
    gammaPrimitive (1 / 2) x = Real.sqrt 2 * gaussianPrimitive (Real.sqrt (2 * x)) := by
  let z := Real.sqrt (2 * x)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hs : z ^ 2 / 2 = x := by
    change Real.sqrt (2 * x) ^ 2 / 2 = x
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1 <;>
      (try simp only [id_eq]) <;> first | rfl | ring
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun t : ℝ => t ^ 2 / 2) (f' := fun t => t) (g := gammaKernel (1 / 2))
      (a := 0) (b := z) (by fun_prop) (fun t _ => hd t) (fun t ht => by
        rw [min_eq_left hz] at ht
        exact ht.1.le)
  rw [hs] at hsub
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at hsub
  rw [gammaPrimitive, ← hsub, gaussianPrimitive, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le hz
  intro t ht
  have htpos : 0 < t ^ 2 / 2 := div_pos (sq_pos_of_pos ht.1) (by norm_num)
  have hp : (t ^ 2 / 2) ^ ((1 / 2 : ℝ) - 1) * t = Real.sqrt 2 := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg htpos.le,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht.1.le]
    field_simp [ht.1.ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  change (t ^ 2 / 2) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(t ^ 2 / 2)) * t =
    Real.sqrt 2 * Real.exp (-t ^ 2 / 2)
  rw [neg_div, mul_right_comm, hp]

private lemma normalMass_eq_gamma :
    normalMass = gammaPrimitive (1 / 2) (1 / 2) / Real.Gamma (1 / 2) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t ^ 2 / 2)
  have hf : Continuous f := gaussian_kernel_continuous
  have hsymm : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := 1)
    have he : (fun t => f (-t)) = f := by
      funext t
      simp [f]
    rw [he, neg_zero] at h
    exact h.symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1)
  change (∫ t in (-1 : ℝ)..1, f t / Real.sqrt (2 * Real.pi)) = _
  rw [intervalIntegral.integral_div, ← hadd, hsymm,
    gamma_half_primitive (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.Gamma_one_half_eq]
  have hz : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hz, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  change (gaussianPrimitive 1 + gaussianPrimitive 1) / (Real.sqrt 2 * Real.sqrt Real.pi) = _
  have htwo : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
    Real.sqrt_ne_zero'.mpr Real.pi_pos]
  linear_combination -gaussianPrimitive 1 * htwo

private lemma exp_bound_le_normalMass : 1 - Real.exp (-1) ≤ normalMass := by
  have hD : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos_of_pos (by positivity)
  have hD' : Real.sqrt (2 * Real.pi) ≤ 13 / 5 := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    linarith [Real.pi_lt_d2]
  have he : 1 - Real.exp (-1) ≤ 7 / 11 := by
    have h := one_div_le_one_div_of_le (Real.exp_pos 1)
      (show Real.exp 1 ≤ 11 / 4 by linarith [Real.exp_one_lt_d9])
    rw [Real.exp_neg, ← one_div]
    linarith
  have hpoly : (∫ t in (-1 : ℝ)..1, 1 - t ^ 2 / 2) = 5 / 3 := by
    have hp : Continuous (fun t : ℝ => t ^ 2 / 2) := by fun_prop
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
      (hp.intervalIntegrable ..), intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_pow]
    norm_num
  unfold normalMass
  rw [intervalIntegral.integral_div]
  apply (le_div_iff₀ hD).mpr
  calc
    _ ≤ (7 / 11 : ℝ) * (13 / 5) := mul_le_mul he hD' hD.le (by norm_num)
    _ ≤ (5 / 3 : ℝ) := by norm_num
    _ = _ := hpoly.symm
    _ ≤ _ := by
      have hp : Continuous (fun t : ℝ => 1 - t ^ 2 / 2) := by fun_prop
      apply intervalIntegral.integral_mono_on (by norm_num) (hp.intervalIntegrable ..)
        (gaussian_kernel_continuous.intervalIntegrable ..)
      intro t _
      linarith [Real.add_one_le_exp (-t ^ 2 / 2)]

private lemma gamma_kernel_mul_pow (b : ℝ) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    gammaKernel b y * y ^ n = gammaKernel (b + n) y := by
  rw [gammaKernel, gammaKernel, mul_right_comm, ← Real.rpow_natCast y n,
    ← Real.rpow_add hy]
  congr 2
  ring

private lemma gamma_kernel_moment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (fun y => gammaKernel b y * y ^ n) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), gammaKernel b y * y ^ n) = Real.Gamma (b + n) := by
  have hp : 0 < b + (n : ℝ) := by positivity
  have h (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) := gamma_kernel_mul_pow b n hy
  exact ⟨(gamma_kernel_integrable hp).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => (h y hy).symm)),
    (setIntegral_congr_fun measurableSet_Ioi h).trans (gamma_kernel_integral hp)⟩

private lemma gamma_centered_first {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => gammaKernel b y * (y / b - 1)) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), gammaKernel b y * (y / b - 1)) = 0 := by
  have hI : IntegrableOn (fun y => gammaKernel b y * y) (Ioi 0) :=
    by simpa using (gamma_kernel_moment hb 1).1
  have hV : (∫ y in Ioi (0 : ℝ), gammaKernel b y * y) = Real.Gamma (b + 1) :=
    by simpa using (gamma_kernel_moment hb 1).2
  have he (y : ℝ) : gammaKernel b y * (y / b - 1) = b⁻¹ * (gammaKernel b y * y) -
      gammaKernel b y := by ring
  simp_rw [he]
  refine ⟨(hI.const_mul b⁻¹).sub (gamma_kernel_integrable hb), ?_⟩
  rw [integral_sub (hI.const_mul b⁻¹) (gamma_kernel_integrable hb),
    integral_const_mul, hV, gamma_kernel_integral hb, Real.Gamma_add_one hb.ne']
  field_simp [hb.ne']
  ring

private lemma gamma_centered_second {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => gammaKernel b y * (y / b - 1) ^ 2) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), gammaKernel b y * (y / b - 1) ^ 2) = Real.Gamma b / b := by
  have hI₀ := gamma_kernel_integrable hb
  have hI₁ : IntegrableOn (fun y => gammaKernel b y * y) (Ioi 0) :=
    by simpa using (gamma_kernel_moment hb 1).1
  have hV₁ : (∫ y in Ioi (0 : ℝ), gammaKernel b y * y) = Real.Gamma (b + 1) :=
    by simpa using (gamma_kernel_moment hb 1).2
  have hI₂ : IntegrableOn (fun y => gammaKernel b y * y ^ 2) (Ioi 0) :=
    (gamma_kernel_moment hb 2).1
  have hV₂ : (∫ y in Ioi (0 : ℝ), gammaKernel b y * y ^ 2) = Real.Gamma ((b + 1) + 1) := by
    rw [show (b + 1) + 1 = b + 2 by ring]
    simpa using (gamma_kernel_moment hb 2).2
  have he (y : ℝ) : gammaKernel b y * (y / b - 1) ^ 2 =
      (b⁻¹) ^ 2 * (gammaKernel b y * y ^ 2) -
        (2 * b⁻¹) * (gammaKernel b y * y) + gammaKernel b y := by ring
  simp_rw [he]
  have hJ₁ := hI₁.const_mul (2 * b⁻¹)
  have hJ₂ := hI₂.const_mul (b⁻¹ ^ 2)
  refine ⟨(hJ₂.sub hJ₁).add hI₀, ?_⟩
  calc
    _ = (∫ y in Ioi (0 : ℝ), b⁻¹ ^ 2 * (gammaKernel b y * y ^ 2) -
          (2 * b⁻¹) * (gammaKernel b y * y)) + ∫ y in Ioi (0 : ℝ), gammaKernel b y := by
      simpa only [Pi.sub_apply] using integral_add (hJ₂.sub hJ₁) hI₀
    _ = _ := by
      rw [integral_sub hJ₂ hJ₁, integral_const_mul, integral_const_mul,
        hV₁, hV₂, gamma_kernel_integral hb, Real.Gamma_add_one (by linarith : b + 1 ≠ 0),
        Real.Gamma_add_one hb.ne']
      field_simp [hb.ne']
      ring

private lemma gamma_primitive_bounds {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    0 ≤ gammaPrimitive a x ∧ gammaPrimitive a x ≤ Real.Gamma a := by
  rw [gammaPrimitive, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo,
    ← gamma_kernel_integral ha]
  exact ⟨setIntegral_nonneg measurableSet_Ioo (fun y hy => (gamma_kernel_pos a hy.1).le),
    setIntegral_mono_set (gamma_kernel_integrable ha)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => (gamma_kernel_pos a hy).le))
      (ae_of_all _ Ioo_subset_Ioi_self)⟩

private lemma gamma_primitive_deriv {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (gammaPrimitive a) (gammaKernel a x) x := by
  have hI : IntervalIntegrable (gammaKernel a) volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mpr
      ((gamma_kernel_integrable ha).mono_set Ioo_subset_Ioi_self)
  have hm : Measurable (gammaKernel a) := by
    show Measurable (fun y => y ^ (a - 1) * Real.exp (-y))
    fun_prop
  have hc : ContinuousAt (gammaKernel a) x :=
    (continuousAt_rpow_const x _ (.inl hx.ne')).mul (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right hI
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hc

private lemma half_gamma_mixture_integrable {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun y => gammaKernel b y * gammaPrimitive (1 / 2) ((1 / 2) * y / b))
      (Ioi 0) := by
  have hG : Continuous gaussianPrimitive :=
    intervalIntegral.continuous_primitive
      (fun a z => gaussian_kernel_continuous.intervalIntegrable a z) 0
  have hS : Continuous (fun y : ℝ => Real.sqrt (2 * ((1 / 2) * y / b))) := by fun_prop
  have hP : ContinuousOn (fun y => gammaPrimitive (1 / 2) ((1 / 2) * y / b)) (Ioi 0) := by
    refine ((continuous_const (y := Real.sqrt 2)).mul (hG.comp hS)).continuousOn.congr ?_
    intro y hy
    have hy' : 0 < y := hy
    exact gamma_half_primitive (by positivity)
  have hm : Measurable (gammaKernel b) := by
    show Measurable (fun y => y ^ (b - 1) * Real.exp (-y))
    fun_prop
  apply ((gamma_kernel_integrable hb).const_mul (Real.Gamma (1 / 2))).mono'
    (hm.aestronglyMeasurable.mul (hP.aestronglyMeasurable measurableSet_Ioi))
  refine ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => ?_)
  have hy' : 0 < y := hy
  have h := gamma_primitive_bounds (a := 1 / 2) (x := (1 / 2) * y / b) (by norm_num)
    (by positivity)
  change ‖gammaKernel b y * gammaPrimitive (1 / 2) ((1 / 2) * y / b)‖ ≤
    Real.Gamma (1 / 2) * gammaKernel b y
  rw [Real.norm_of_nonneg (mul_nonneg (gamma_kernel_pos b hy').le h.1)]
  exact (mul_le_mul_of_nonneg_left h.2 (gamma_kernel_pos b hy').le).trans_eq (mul_comm ..)

private lemma beta_half_le_normalMass {b : ℝ} (hb : 0 < b) :
    betaCdf (1 / 2) b ((1 / 2) / ((1 / 2) + b)) ≤ normalMass := by
  let c : ℝ := gammaPrimitive (1 / 2) (1 / 2)
  let m : ℝ := gammaKernel (1 / 2) (1 / 2) * (1 / 2)
  have hanti : AntitoneOn (gammaKernel (1 / 2)) (Ioi 0) := by
    intro x hx y hy hxy
    have hx₀ : 0 < x := hx
    unfold gammaKernel
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx₀ hxy (by norm_num))
      (Real.exp_le_exp.mpr (neg_le_neg hxy)) (Real.exp_pos _).le (Real.rpow_nonneg hx₀.le _)
  have htan (y : ℝ) (hy : 0 < y) :
      gammaPrimitive (1 / 2) ((1 / 2) * y / b) ≤ c + m * (y / b - 1) := by
    have h := antitone_deriv_tangent (convex_Ioi (0 : ℝ))
      (fun _ hx => gamma_primitive_deriv (by norm_num : (0 : ℝ) < 1 / 2) hx)
      hanti (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (1 / 2 : ℝ) * y / b ∈ Ioi 0 from div_pos (by positivity) hb)
    have he : gammaPrimitive (1 / 2) (1 / 2) +
        gammaKernel (1 / 2) (1 / 2) * ((1 / 2) * y / b - 1 / 2) =
          c + m * (y / b - 1) := by dsimp [c, m]; ring
    exact h.trans_eq he
  have hc := (gamma_kernel_integrable hb).const_mul c
  have hm := (gamma_centered_first hb).1.const_mul m
  have hInt : (∫ y in Ioi (0 : ℝ),
      gammaKernel b y * gammaPrimitive (1 / 2) ((1 / 2) * y / b)) ≤
        c * Real.Gamma b := by
    have h := integral_mono_ae (half_gamma_mixture_integrable hb) (hc.add hm)
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => by
        change gammaKernel b y * gammaPrimitive (1 / 2) ((1 / 2) * y / b) ≤
          c * gammaKernel b y + m * (gammaKernel b y * (y / b - 1))
        calc
          _ ≤ gammaKernel b y * (c + m * (y / b - 1)) :=
            mul_le_mul_of_nonneg_left (htan y hy) (gamma_kernel_pos b hy).le
          _ = _ := by ring))
    simp only [Pi.add_apply] at h
    rw [integral_add hc hm, integral_const_mul, integral_const_mul,
      gamma_kernel_integral hb, (gamma_centered_first hb).2, mul_zero, add_zero] at h
    exact h
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  rw [beta_gamma_mixture_mean (by norm_num) hb, normalMass_eq_gamma]
  apply (div_le_iff₀ (mul_pos hg (Real.Gamma_pos_of_pos hb))).mpr
  refine hInt.trans_eq ?_
  change c * Real.Gamma b = c / Real.Gamma (1 / 2) * (Real.Gamma (1 / 2) * Real.Gamma b)
  field_simp [hg.ne']

private lemma gaussian_primitive_lipschitz (x y : ℝ) :
    |gaussianPrimitive x - gaussianPrimitive y| ≤ |x - y| := by
  let f : ℝ → ℝ := fun t => Real.exp (-t ^ 2 / 2)
  have hf : Continuous f := gaussian_kernel_continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable 0 y) (hf.intervalIntegrable y x)
  have he : gaussianPrimitive x - gaussianPrimitive y = ∫ t in y..x, f t := by
    change (∫ t in (0 : ℝ)..x, f t) - (∫ t in (0 : ℝ)..y, f t) = _
    linarith only [h]
  rw [he, ← Real.norm_eq_abs, ← one_mul |x - y|]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))

private lemma gamma_half_gap_pointwise {r : ℝ} (hr : 0 ≤ r) :
    gammaPrimitive (1 / 2) (1 / 2) - gammaPrimitive (1 / 2) ((1 / 2) * r) ≤
      Real.sqrt 2 * |r - 1| := by
  have h₁ : Real.sqrt (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have h₂ : (2 : ℝ) * ((1 / 2) * r) = r := by ring
  have hfact : r - 1 = (1 - Real.sqrt r) * (-(Real.sqrt r + 1)) := by
    nlinarith only [Real.sq_sqrt hr]
  have hS : |1 - Real.sqrt r| ≤ |r - 1| := by
    have hs := Real.sqrt_nonneg r
    rw [hfact, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt r + 1)]
    nlinarith [mul_nonneg (abs_nonneg (1 - Real.sqrt r)) hs]
  rw [gamma_half_primitive (by norm_num : (0 : ℝ) ≤ 1 / 2),
    gamma_half_primitive (mul_nonneg (by norm_num) hr), h₁, h₂, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (le_abs_self _).trans ((gaussian_primitive_lipschitz 1 (Real.sqrt r)).trans hS)

private lemma abs_le_quadratic {s : ℝ} (hs : 0 < s) (z : ℝ) :
    |z| ≤ (1 / s + s * z ^ 2) / 2 := by
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * s by positivity)).mp
  have h : (s * |z| - 1) ^ 2 = s ^ 2 * z ^ 2 - 2 * s * |z| + 1 := by
    rw [sub_sq, mul_pow, sq_abs]
    ring
  have he : (2 * s) * ((1 / s + s * z ^ 2) / 2) = 1 + s ^ 2 * z ^ 2 := by
    field_simp [hs.ne']
  rw [he]
  linarith only [sq_nonneg (s * |z| - 1), h]

private lemma beta_half_gap_le {b : ℝ} (hb : 0 < b) :
    normalMass - betaCdf (1 / 2) b ((1 / 2) / ((1 / 2) + b)) ≤
      Real.sqrt 2 / (Real.Gamma (1 / 2) * Real.sqrt b) := by
  let s := Real.sqrt b
  let c := gammaPrimitive (1 / 2) (1 / 2)
  let c₁ := Real.sqrt 2 / (2 * s)
  let c₂ := Real.sqrt 2 * s / 2
  have hs : 0 < s := Real.sqrt_pos_of_pos hb
  have hpoint (y : ℝ) (hy : 0 < y) :
      c - gammaPrimitive (1 / 2) ((1 / 2) * y / b) ≤ c₁ + c₂ * (y / b - 1) ^ 2 := by
    have he : (1 / 2 : ℝ) * y / b = (1 / 2) * (y / b) := by ring
    rw [he]
    calc
      _ ≤ Real.sqrt 2 * |y / b - 1| := gamma_half_gap_pointwise (div_nonneg hy.le hb.le)
      _ ≤ Real.sqrt 2 * ((1 / s + s * (y / b - 1) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (abs_le_quadratic hs _) (Real.sqrt_nonneg _)
      _ = _ := by
        dsimp [c₁, c₂]
        simp only [div_eq_mul_inv, mul_inv]
        ring
  have hc := (gamma_kernel_integrable hb).const_mul c
  have hInt := half_gamma_mixture_integrable hb
  have h₁ := (gamma_kernel_integrable hb).const_mul c₁
  have h₂ := (gamma_centered_second hb).1.const_mul c₂
  have h := integral_mono_ae (hc.sub hInt) (h₁.add h₂)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun y hy => by
      change c * gammaKernel b y - gammaKernel b y * gammaPrimitive (1 / 2) ((1 / 2) * y / b) ≤
        c₁ * gammaKernel b y + c₂ * (gammaKernel b y * (y / b - 1) ^ 2)
      calc
        _ = gammaKernel b y * (c - gammaPrimitive (1 / 2) ((1 / 2) * y / b)) := by ring
        _ ≤ gammaKernel b y * (c₁ + c₂ * (y / b - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpoint y hy) (gamma_kernel_pos b hy).le
        _ = _ := by ring))
  simp only [Pi.sub_apply, Pi.add_apply] at h
  rw [integral_sub hc hInt, integral_add h₁ h₂, integral_const_mul, integral_const_mul,
    integral_const_mul, gamma_kernel_integral hb, (gamma_centered_second hb).2] at h
  have hsum : c₁ * Real.Gamma b + c₂ * (Real.Gamma b / b) = Real.sqrt 2 * Real.Gamma b / s := by
    have hsq : s ^ 2 = b := Real.sq_sqrt hb.le
    have hdiv : s / b = 1 / s := by
      apply (div_eq_div_iff hb.ne' hs.ne').mpr
      simpa only [pow_two, one_mul] using hsq
    calc
      _ = (Real.sqrt 2 * Real.Gamma b / 2) * (1 / s + s / b) := by
        dsimp [c₁, c₂]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      _ = _ := by rw [hdiv]; ring
  rw [hsum] at h
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  have hgb := Real.Gamma_pos_of_pos hb
  have hh := div_le_div_of_nonneg_right h (mul_pos hg hgb).le
  rw [normalMass_eq_gamma, beta_gamma_mixture_mean (by norm_num) hb]
  calc
    _ = (c * Real.Gamma b -
        (∫ y in Ioi (0 : ℝ), gammaKernel b y * gammaPrimitive (1 / 2) ((1 / 2) * y / b))) /
          (Real.Gamma (1 / 2) * Real.Gamma b) := by
      change c / Real.Gamma (1 / 2) - _ = _
      field_simp [hg.ne', hgb.ne']
    _ ≤ _ := hh
    _ = _ := by change _ = Real.sqrt 2 / (Real.Gamma (1 / 2) * s)
                field_simp [hg.ne', hgb.ne', hs.ne']

private lemma prob_eq_beta_mean (k d : ℕ) :
    prob k d = betaCdf ((k : ℝ) / 2) (((d : ℝ) - k) / 2)
      (((k : ℝ) / 2) / (((k : ℝ) / 2) + (((d : ℝ) - k) / 2))) := by
  unfold prob
  rw [show (k : ℝ) / 2 + ((d : ℝ) - k) / 2 = (d : ℝ) / 2 by ring,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma prob_one_eq (d : ℕ) :
    prob 1 d = betaCdf (1 / 2) (((d : ℝ) - 1) / 2)
      ((1 / 2) / ((1 / 2) + (((d : ℝ) - 1) / 2))) := by
  simpa only [Nat.cast_one] using prob_eq_beta_mean 1 d

theorem OMA.solution : type_of% @OMA.S_mo_123074.main := by
  constructor
  · intro k d hk hkd
    have hkd' : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkd
    have hb : 0 < ((d : ℝ) - k) / 2 := by linarith
    by_cases h : k = 1
    · subst k
      simp only [Nat.cast_one] at hb
      exact (prob_one_eq d).le.trans (beta_half_le_normalMass hb)
    · have h₂ : (2 : ℕ) ≤ k := by omega
      have ha : 1 ≤ (k : ℝ) / 2 := by
        have h₂' : (2 : ℝ) ≤ k := by exact_mod_cast h₂
        linarith
      rw [prob_eq_beta_mean]
      exact (beta_cdf_le_exp ha hb).trans exp_bound_le_normalMass
  · let B : ℕ → ℝ := fun d => ((d : ℝ) - 1) / 2
    have hB : Tendsto B atTop atTop := by
      apply Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      simpa only [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
    let e : ℕ → ℝ := fun d => Real.sqrt 2 / (Real.Gamma (1 / 2) * Real.sqrt (B d))
    have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have he : Tendsto e atTop (𝓝 0) := by
      have h := (Real.tendsto_sqrt_atTop.comp hB).const_mul_atTop hg
      exact h.const_div_atTop (Real.sqrt 2)
    have hlow : Tendsto (fun d => normalMass - e d) atTop (𝓝 normalMass) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub he
    have hbpos : ∀ᶠ d : ℕ in atTop, 0 < B d := by
      filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp [B]
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hbpos] with d hd
      have h := beta_half_gap_le hd
      rw [prob_one_eq]
      change normalMass - e d ≤ betaCdf (1 / 2) (B d) ((1 / 2) / ((1 / 2) + B d))
      linarith only [h]
    · filter_upwards [hbpos] with d hd
      exact (prob_one_eq d).le.trans (beta_half_le_normalMass hd)
