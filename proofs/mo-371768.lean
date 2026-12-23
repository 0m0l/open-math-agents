import OMAStatements.S_mo_371768

namespace OMA.P_mo_371768

open OMA.S_mo_371768 MeasureTheory Set Filter
open scoped ENNReal
open intervalIntegral

private theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem kernel_measurable : Measurable kernel :=
  (Real.continuous_sqrt.measurable.comp continuous_abs.measurable).inv

private theorem nearPower {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) =
      ENNReal.ofReal (2 * Real.sqrt r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (intervalIntegrable_rpow' (a := 0) (b := r) (by norm_num : (-1 : ℝ) < -(1 / 2))).1]
  · rw [← integral_of_le hr.le, integral_rpow (Or.inl (by norm_num)), Real.sqrt_eq_rpow]
    norm_num [Real.zero_rpow]
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 r))]
      with t ht
    exact Real.rpow_nonneg ht.1.le _

private theorem farPower {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (-(3 / 2) : ℝ))) =
      ENNReal.ofReal (2 / Real.sqrt r) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 / 2) : ℝ) < -1) hr)]
  · rw [integral_Ioi_rpow_of_lt (by norm_num) hr,
      show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num,
      Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi r))]
      with t ht
    exact Real.rpow_nonneg (hr.trans ht).le _

private theorem radial (g : ℝ → ℝ≥0∞) (hg : Measurable g) (h0 : g 0 = 0) :
    (∫⁻ x, g |x|) = 2 * ∫⁻ x in Ioi (0 : ℝ), g x := by
  let G := (Ioi (0 : ℝ)).indicator g
  have hG : Measurable G := hg.indicator measurableSet_Ioi
  have hpoint (x : ℝ) : g |x| = G x + G (-x) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [G, abs_of_neg hx, hx.not_gt, neg_pos.mpr hx]
    · simp [G, h0]
    · simp [G, abs_of_pos hx, hx, (neg_neg_of_pos hx).not_gt]
  simp_rw [hpoint]
  rw [lintegral_add_right _ (show Measurable (fun x : ℝ => G (-x)) from hG.comp measurable_neg), lintegral_neg_eq_self,
    show (∫⁻ x, G x) = ∫⁻ x in Ioi (0 : ℝ), g x from
      lintegral_indicator measurableSet_Ioi _, two_mul]

private noncomputable def near (r : ℝ) (x : ℝ) : ℝ≥0∞ :=
  if |x| ≤ r then ENNReal.ofReal (kernel x) else 0

private theorem near_measurable (r : ℝ) : Measurable (near r) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    kernel_measurable.ennreal_ofReal measurable_const

private theorem near_integral {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, near r x) = ENNReal.ofReal (4 * Real.sqrt r) := by
  let g : ℝ → ℝ≥0∞ := fun t =>
    if t ≤ r then ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) else 0
  have hg : Measurable g := Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_id.pow_const _).ennreal_ofReal measurable_const
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow, hr.le]
  have heq (x : ℝ) : near r x = g |x| := by
    rw [near, kernel, Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg x)]
  simp_rw [heq]
  rw [radial g hg hg0]
  have hrestrict : (∫⁻ x in Ioi (0 : ℝ), g x) =
      ∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) := by
    change (∫⁻ x in Ioi (0 : ℝ), (Iic r).indicator
      (fun t => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) x) = _
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    rw [show Iic r ∩ Ioi 0 = Ioc 0 r by ext x; exact and_comm]
  rw [hrestrict, nearPower hr, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem far_integral {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (∫⁻ x in {x : ℝ | r < |x - c|}, ENNReal.ofReal (|x - c| ^ (-(3 / 2) : ℝ))) =
      ENNReal.ofReal (4 / Real.sqrt r) := by
  let g := (Ioi r).indicator (fun t : ℝ => ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)))
  have hg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal.indicator measurableSet_Ioi
  have hm : MeasurableSet {x : ℝ | r < |x - c|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const c))
  rw [← lintegral_indicator hm]
  change (∫⁻ x, g |x - c|) = _
  rw [lintegral_sub_right_eq_self (fun t => g |t|) c, radial g hg (by simp [g, hr.not_gt])]
  rw [show (∫⁻ x in Ioi (0 : ℝ), g x) =
      ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (-(3 / 2) : ℝ)) by
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]]
  rw [farPower hr, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem atom_lintegral (a : Atom) : (∫⁻ x, ‖a.f x‖ₑ) ≤ 1 := by
  have hr := a.radius_pos
  let I := Icc (a.center - a.radius) (a.center + a.radius)
  calc
    (∫⁻ x, ‖a.f x‖ₑ) ≤ ∫⁻ x, I.indicator (fun _ => ENNReal.ofReal (2 * a.radius)⁻¹) x := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (a.bound x)
      · simp [indicator_of_notMem hx, a.zero_outside x hx]
    _ = 1 := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, show a.center + a.radius - (a.center - a.radius) = 2 * a.radius by ring,
        ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_mul_cancel]
      · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · exact ENNReal.ofReal_ne_top

private theorem atom_integrable (a : Atom) : Integrable a.f :=
  ⟨a.measurable.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
    ((atom_lintegral a).trans_lt (by simp))⟩

private theorem atom_kernel_bound (a : Atom) (x : ℝ) :
    (∫⁻ y, ‖kernel (x - y) * a.f y‖ₑ) ≤ ENNReal.ofReal (3 / Real.sqrt a.radius) := by
  let r := a.radius
  have hr : 0 < r := a.radius_pos
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hb (y : ℝ) : ‖kernel (x - y) * a.f y‖ₑ ≤
      ENNReal.ofReal (2 * r)⁻¹ * near r (x - y) +
        ENNReal.ofReal (Real.sqrt r)⁻¹ * ‖a.f y‖ₑ := by
    rw [enorm_mul, Real.enorm_of_nonneg (kernel_nonneg _)]
    by_cases hy : |x - y| ≤ r
    · apply le_add_right
      rw [near, if_pos hy, mul_comm]
      exact mul_le_mul_left (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (a.bound y)) _
    · rw [near, if_neg hy, mul_zero, zero_add]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal <|
        inv_anti₀ hs (Real.sqrt_le_sqrt (le_of_not_ge hy))) _
  refine (lintegral_mono hb).trans ?_
  have hF : Measurable (fun y => ENNReal.ofReal (Real.sqrt r)⁻¹ * ‖a.f y‖ₑ) :=
    measurable_const.mul a.measurable.enorm
  rw [lintegral_add_right _ hF,
    lintegral_const_mul _ (show Measurable (fun y => near r (x - y)) from
      (near_measurable r).comp (measurable_const.sub measurable_id)),
    lintegral_const_mul _ a.measurable.enorm, lintegral_sub_left_eq_self (near r) x, near_integral hr]
  refine (add_le_add_right (mul_le_mul_right (atom_lintegral a) _) _).trans_eq ?_
  rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  change (2 * r)⁻¹ * (4 * Real.sqrt r) + (Real.sqrt r)⁻¹ = 3 / Real.sqrt r
  have hsq := Real.sq_sqrt hr.le
  field_simp
  nlinarith

private theorem atom_ri_integrable (a : Atom) (x : ℝ) :
    Integrable (fun y => kernel (x - y) * a.f y) := by
  refine ⟨((kernel_measurable.comp (measurable_const.sub measurable_id)).mul
    a.measurable).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact (atom_kernel_bound a x).trans_lt ENNReal.ofReal_lt_top

private theorem riesz_measurable {u : ℝ → ℝ} (hu : Measurable u) : Measurable (riesz u) :=
  (((kernel_measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hu.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable

private theorem absInvSqrt_diff {r x c y : ℝ} (hr : 0 < r)
    (hx : 2 * r < |x - c|) (hy : |y - c| ≤ r) :
    ‖kernel (x - y) - kernel (x - c)‖ ≤ 2 * r * |x - c| ^ (-(3 / 2) : ℝ) := by
  let d := |x - c|
  let e := |x - y|
  have hdiff : |e - d| ≤ r :=
    (abs_abs_sub_abs_le_abs_sub (x - y) (x - c)).trans (by
      rwa [show x - y - (x - c) = -(y - c) by ring, abs_neg])
  have hd : 0 < d := by dsimp [d] at *; linarith
  have hhalf : d / 2 ≤ e := by
    have h := (abs_le.mp hdiff).1
    linarith
  have he : 0 < e := by linarith
  let s := Real.sqrt d
  let t := Real.sqrt e
  have hs : 0 < s := Real.sqrt_pos.2 hd
  have ht : 0 < t := Real.sqrt_pos.2 he
  have hss : s ^ 2 = d := Real.sq_sqrt hd.le
  have htt : t ^ 2 = e := Real.sq_sqrt he.le
  have hts : s / 2 ≤ t := by
    by_contra! h
    have h' := mul_pos (sub_pos.mpr h) (show 0 < s / 2 + t by positivity)
    nlinarith
  have hroot : |s - t| ≤ r / (s + t) := by
    apply (le_div_iff₀ (by positivity)).2
    rw [← abs_of_nonneg (show 0 ≤ s + t by positivity), ← abs_mul,
      show (s - t) * (s + t) = d - e by nlinarith, abs_sub_comm]
    exact hdiff
  have hden : d * s ≤ 2 * ((s + t) * (t * s)) := by
    have h1 := mul_le_mul_of_nonneg_right hts hs.le
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ s + t by positivity)
    have h3 := mul_le_mul_of_nonneg_right (show s ≤ s + t by linarith)
      (show 0 ≤ s / 2 * s by positivity)
    nlinarith
  have hp : d ^ (-(3 / 2) : ℝ) = (d * s)⁻¹ := by
    rw [Real.rpow_neg hd.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hd, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change |t⁻¹ - s⁻¹| ≤ 2 * r * d ^ (-(3 / 2) : ℝ)
  rw [hp, show t⁻¹ - s⁻¹ = (s - t) / (t * s) by
    field_simp, abs_div, abs_of_pos (mul_pos ht hs)]
  refine ((div_le_div_iff_of_pos_right (mul_pos ht hs)).2 hroot).trans ?_
  rw [div_div, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_left hden hr.le]

private theorem atom_ri_uniform (a : Atom) (x : ℝ) :
    ‖riesz a.f x‖ₑ ≤ ENNReal.ofReal (3 / Real.sqrt a.radius) :=
  (enorm_integral_le_lintegral_enorm _).trans (atom_kernel_bound a x)

private theorem atom_ri_far (a : Atom) (x : ℝ) (hx : 2 * a.radius < |x - a.center|) :
    ‖riesz a.f x‖ₑ ≤
      ENNReal.ofReal (2 * a.radius * |x - a.center| ^ (-(3 / 2) : ℝ)) := by
  have heq : riesz a.f x = ∫ y, (kernel (x - y) - kernel (x - a.center)) * a.f y := by
    simp only [sub_mul]
    rw [integral_sub (atom_ri_integrable a x) ((atom_integrable a).const_mul _),
      MeasureTheory.integral_const_mul, a.mean_zero, mul_zero, sub_zero]
    rfl
  rw [heq]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  set b := 2 * a.radius * |x - a.center| ^ (-(3 / 2) : ℝ)
  have h (y : ℝ) : ‖(kernel (x - y) - kernel (x - a.center)) * a.f y‖ₑ ≤
      ENNReal.ofReal b * ‖a.f y‖ₑ := by
    rw [enorm_mul]
    by_cases hy : y ∈ Icc (a.center - a.radius) (a.center + a.radius)
    · apply mul_le_mul_left _ _
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (absInvSqrt_diff a.radius_pos hx (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))
    · simp [a.zero_outside y hy]
  refine (lintegral_mono h).trans ?_
  rw [lintegral_const_mul _ a.measurable.enorm]
  exact (mul_le_mul_right (atom_lintegral a) _).trans_eq (mul_one _)

private theorem atom_ri_lintegral (a : Atom) :
    (∫⁻ x, ‖riesz a.f x‖ₑ) ≤ ENNReal.ofReal (20 * Real.sqrt a.radius) := by
  let r := a.radius
  let c := a.center
  let I := Icc (c - 2 * r) (c + 2 * r)
  have hr : 0 < r := a.radius_pos
  have hs := Real.sqrt_pos.2 hr
  have h₁ : (∫⁻ x in I, ‖riesz a.f x‖ₑ) ≤ ENNReal.ofReal (12 * Real.sqrt r) := by
    refine (lintegral_mono (μ := volume.restrict I) (atom_ri_uniform a)).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
      show c + 2 * r - (c - 2 * r) = 4 * r by ring, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change 3 / Real.sqrt r * (4 * r) = 12 * Real.sqrt r
    field_simp
    nlinarith [Real.sq_sqrt hr.le]
  have hI : Iᶜ = {x : ℝ | 2 * r < |x - c|} := by
    ext x
    change (¬ (c - 2 * r ≤ x ∧ x ≤ c + 2 * r)) ↔ 2 * r < |x - c|
    rw [← not_le, abs_le]
    apply not_congr
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h₂ : (∫⁻ x in Iᶜ, ‖riesz a.f x‖ₑ) ≤ ENNReal.ofReal (8 * Real.sqrt r) := by
    rw [hI]
    have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (|x - c| ^ (-(3 / 2) : ℝ))) :=
      ((continuous_abs.measurable.comp (measurable_id.sub_const c)).pow_const _).ennreal_ofReal
    have hfar : MeasurableSet {x : ℝ | 2 * r < |x - c|} := by rw [← hI]; exact measurableSet_Icc.compl
    calc
      (∫⁻ x in {x : ℝ | 2 * r < |x - c|}, ‖riesz a.f x‖ₑ) ≤
          ∫⁻ x in {x : ℝ | 2 * r < |x - c|},
            ENNReal.ofReal (2 * r) * ENNReal.ofReal (|x - c| ^ (-(3 / 2) : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) hfar] with x hx
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact atom_ri_far a x hx
      _ = ENNReal.ofReal (2 * r) * ENNReal.ofReal (4 / Real.sqrt (2 * r)) := by
        rw [lintegral_const_mul _ hmeas, far_integral (by positivity) c]
      _ ≤ ENNReal.ofReal (8 * Real.sqrt r) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hmono : Real.sqrt r ≤ Real.sqrt (2 * r) := Real.sqrt_le_sqrt (by linarith)
        rw [show 2 * r * (4 / Real.sqrt (2 * r)) = (8 * r) / Real.sqrt (2 * r) by ring]
        apply (div_le_iff₀ (hs.trans_le hmono)).2
        nlinarith [Real.sq_sqrt hr.le, mul_le_mul_of_nonneg_left hmono (show 0 ≤ 8 * Real.sqrt r by positivity)]
  rw [← lintegral_add_compl _ (measurableSet_Icc : MeasurableSet I)]
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

private theorem atomic_convolution {u : ℝ → ℝ} (hu : Measurable u)
    (a : ℕ → Atom) (c : ℕ → ℝ) (hc : Summable (fun n => ‖c n‖))
    (he : ∀ᵐ y ∂volume, Summable (fun n => c n * (a n).f y) ∧
      u y = ∑' n, c n * (a n).f y) :
    ∀ᵐ x ∂volume, Integrable (fun y => kernel (x - y) * u y) ∧
      ‖riesz u x‖ₑ ≤ ∑' n, ‖c n‖ₑ * ‖riesz (a n).f x‖ₑ := by
  let A (y : ℝ) : ℝ≥0∞ := ∑' n, ‖c n * (a n).f y‖ₑ
  have hA : Measurable A := Measurable.tsum fun n =>
    (measurable_const.mul (a n).measurable).enorm
  have hc' : (∑' n, ‖c n‖ₑ) < ∞ := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (c n)) hc]
    exact ENNReal.ofReal_lt_top
  have hAi : (∫⁻ y, A y) < ∞ := by
    change (∫⁻ y, ∑' n, ‖c n * (a n).f y‖ₑ) < ∞
    have hm (n : ℕ) : Measurable (fun y => ‖c n * (a n).f y‖ₑ) :=
      (measurable_const.mul (a n).measurable).enorm
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hc'
    simp_rw [enorm_mul]
    rw [lintegral_const_mul _ (a n).measurable.enorm]
    exact (mul_le_mul_right (atom_lintegral (a n)) _).trans_eq (mul_one _)
  let N (x y : ℝ) := near 1 (x - y) * A y
  have hN : Measurable (Function.uncurry N) :=
    ((near_measurable 1).comp (measurable_fst.sub measurable_snd)).mul
      (hA.comp measurable_snd)
  have hNi : (∫⁻ x, ∫⁻ y, N x y) < ∞ := by
    rw [lintegral_lintegral_swap hN.aemeasurable]
    have hinner (y : ℝ) : (∫⁻ x, N x y) = ENNReal.ofReal 4 * A y := by
      change (∫⁻ x, near 1 (x - y) * A y) = _
      rw [lintegral_mul_const _ (show Measurable (fun x => near 1 (x - y)) from
        (near_measurable 1).comp (measurable_id.sub_const y)),
        lintegral_sub_right_eq_self (near 1) y, near_integral (by norm_num : (0 : ℝ) < 1)]
      simp
    simp_rw [hinner]
    rw [lintegral_const_mul _ hA]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAi
  have hn : ∀ᵐ x ∂volume, (∫⁻ y, N x y) < ∞ :=
    ae_lt_top (Measurable.lintegral_prod_right hN) hNi.ne
  filter_upwards [hn] with x hx
  let F (n : ℕ) (y : ℝ) := kernel (x - y) * (c n * (a n).f y)
  have hF (n : ℕ) : Measurable (F n) :=
    (kernel_measurable.comp (measurable_const.sub measurable_id)).mul
      (measurable_const.mul (a n).measurable)
  have hpoint (y : ℝ) : (∑' n, ‖F n y‖ₑ) ≤ N x y + A y := by
    simp only [F, enorm_mul (kernel (x - y)), ENNReal.tsum_mul_left,
      Real.enorm_of_nonneg (kernel_nonneg _)]
    change ENNReal.ofReal (kernel (x - y)) * A y ≤ N x y + A y
    by_cases hy : |x - y| ≤ 1
    · exact le_add_right (show ENNReal.ofReal (kernel (x - y)) * A y ≤ N x y by
        simp [N, near, hy])
    · have hb : kernel (x - y) ≤ 1 := by
        have hk := inv_anti₀ (show 0 < Real.sqrt (1 : ℝ) by simp)
          (Real.sqrt_le_sqrt (le_of_not_ge hy))
        simpa [kernel] using hk
      simpa [N, near, hy] using
        (mul_le_mul_left (show ENNReal.ofReal (kernel (x - y)) ≤ 1 by simpa using ENNReal.ofReal_le_ofReal hb) (A y))
  have hsum : (∫⁻ y, ∑' n, ‖F n y‖ₑ) < ∞ := by
    refine (lintegral_mono hpoint).trans_lt ?_
    rw [lintegral_add_right _ hA]
    exact ENNReal.add_lt_top.mpr ⟨hx, hAi⟩
  have husum : (fun y => kernel (x - y) * u y) =ᵐ[volume] (fun y => ∑' n, F n y) := by
    filter_upwards [he] with y hy
    rw [hy.2, ← tsum_mul_left]
  constructor
  · refine ⟨((kernel_measurable.comp (measurable_const.sub measurable_id)).mul
      hu).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    calc
      (∫⁻ y, ‖kernel (x - y) * u y‖ₑ) = ∫⁻ y, ‖∑' n, F n y‖ₑ :=
        lintegral_congr_ae (husum.fun_comp enorm)
      _ ≤ ∫⁻ y, ∑' n, ‖F n y‖ₑ := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
      _ < ∞ := hsum
  · have hswap : riesz u x = ∑' n, c n * riesz (a n).f x := by
      rw [riesz, integral_congr_ae husum, integral_tsum (fun n => (hF n).aestronglyMeasurable)]
      · congr 1
        funext n
        simp only [F, mul_left_comm (kernel (x - _)) (c n), MeasureTheory.integral_const_mul, riesz]
      · rw [← lintegral_tsum (fun n => (hF n).enorm.aemeasurable)]
        exact hsum.ne
    rw [hswap]
    simpa only [enorm_mul] using
      (enorm_tsum_le_tsum_enorm : ‖∑' n, c n * riesz (a n).f x‖ₑ ≤
        ∑' n, ‖c n * riesz (a n).f x‖ₑ)

private noncomputable def cap (r t : ℝ) : ℝ≥0∞ :=
  if t ≤ r then ENNReal.ofReal (3 / Real.sqrt r) * ENNReal.ofReal t
  else ENNReal.ofReal (20 * Real.sqrt r)

private theorem cap_measurable (r : ℝ) : Measurable (cap r) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.mul measurable_id.ennreal_ofReal) measurable_const

private theorem atom_cap (a : Atom) (t : ℝ) (E : Set ℝ) (hE : volume E ≤ ENNReal.ofReal t) :
    (∫⁻ x in E, ‖riesz a.f x‖ₑ) ≤ cap a.radius t := by
  unfold cap
  split_ifs with ht
  · refine (lintegral_mono (μ := volume.restrict E) (atom_ri_uniform a)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact mul_le_mul_right hE _
  · exact (setLIntegral_le_lintegral _ _).trans (atom_ri_lintegral a)

private noncomputable def weight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(3 / 2) : ℝ))

private theorem weight_measurable : Measurable weight := (measurable_id.pow_const _).ennreal_ofReal

private theorem cap_integral {r : ℝ} (hr : 0 < r) :
    (∫⁻ t in Ioi (0 : ℝ), weight t * cap r t) = 46 := by
  rw [← lintegral_inter_add_sdiff _ (Ioi 0) (measurableSet_Iic (a := r)),
    show Ioi (0 : ℝ) ∩ Iic r = Ioc 0 r by rfl,
    show Ioi (0 : ℝ) \ Iic r = Ioi r by
      ext t
      change (0 < t ∧ ¬ t ≤ r) ↔ r < t
      exact ⟨fun h => lt_of_not_ge h.2, fun h => ⟨hr.trans h, h.not_ge⟩⟩]
  have h₁ : (∫⁻ t in Ioc 0 r, weight t * cap r t) =
      ENNReal.ofReal (3 / Real.sqrt r) * ENNReal.ofReal (2 * Real.sqrt r) := by
    rw [← nearPower hr, ← lintegral_const_mul _
      (show Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / 2) : ℝ))) from
        (measurable_id.pow_const _).ennreal_ofReal)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc : MeasurableSet (Ioc 0 r))]
      with t ht
    have hpow : t ^ (-(3 / 2) : ℝ) * t = t ^ (-(1 / 2) : ℝ) := by
      calc
        t ^ (-(3 / 2) : ℝ) * t = t ^ (-(3 / 2) : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add ht.1, show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num]
    rw [cap, if_pos ht.2, mul_left_comm, weight, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), hpow]
  have h₂ : (∫⁻ t in Ioi r, weight t * cap r t) =
      ENNReal.ofReal (2 / Real.sqrt r) * ENNReal.ofReal (20 * Real.sqrt r) := by
    rw [← farPower hr]
    change _ = (∫⁻ t in Ioi r, weight t) * ENNReal.ofReal (20 * Real.sqrt r)
    rw [← lintegral_mul_const _ weight_measurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi r))]
      with t ht
    rw [cap, if_neg ht.not_ge]
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  rw [h₁, h₂, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat (n := 46)]
  congr 1
  field_simp
  ring

theorem solve : ∀ u : ℝ → ℝ, HardyOne u →
    (∀ᵐ x ∂volume, Integrable (fun y => kernel (x - y) * u y)) ∧
      LorentzTwoOne (riesz u) := by
  intro u ⟨hu, a, c, hc, he⟩
  have h := atomic_convolution hu a c hc he
  refine ⟨h.mono fun _ hx => hx.1, (riesz_measurable hu).aemeasurable, ?_⟩
  have hp (t : ℝ) : profile (riesz u) t ≤ ∑' n, ‖c n‖ₑ * cap (a n).radius t := by
    unfold profile
    refine iSup_le fun E => iSup_le fun _ => iSup_le fun hE => ?_
    have hAE : ∀ᵐ x ∂volume.restrict E,
        ‖riesz u x‖ₑ ≤ ∑' n, ‖c n‖ₑ * ‖riesz (a n).f x‖ₑ :=
      ae_restrict_of_ae (h.mono fun _ hx => hx.2)
    have hm (n : ℕ) : Measurable (fun x => ‖c n‖ₑ * ‖riesz (a n).f x‖ₑ) :=
      measurable_const.mul (riesz_measurable (a n).measurable).enorm
    refine (lintegral_mono_ae hAE).trans ?_
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_const_mul _ (riesz_measurable (a n).measurable).enorm]
    exact mul_le_mul_right (atom_cap (a n) t E hE) _
  change (∫⁻ t in Ioi (0 : ℝ), weight t * profile (riesz u) t) < ∞
  have hw (t : ℝ) : weight t * profile (riesz u) t ≤
      ∑' n, ‖c n‖ₑ * (weight t * cap (a n).radius t) := by
    refine (mul_le_mul_right (hp t) _).trans_eq ?_
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext n
    exact mul_left_comm _ _ _
  have hm (n : ℕ) : Measurable (fun t => ‖c n‖ₑ * (weight t * cap (a n).radius t)) :=
    measurable_const.mul (weight_measurable.mul (cap_measurable _))
  refine (lintegral_mono hw).trans_lt ?_
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  simp_rw [lintegral_const_mul _ (show Measurable (fun t => weight t * cap (a _).radius t) from
    weight_measurable.mul (cap_measurable _)), cap_integral (Atom.radius_pos _),
    ENNReal.tsum_mul_right, ← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (c n)) hc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

end OMA.P_mo_371768

theorem OMA.solution : type_of% @OMA.S_mo_371768.main := by
  exact OMA.P_mo_371768.solve
