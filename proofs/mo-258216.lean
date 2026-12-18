import OMAStatements.S_mo_258216

namespace Mo258216Proof

open Real MeasureTheory Set Finset Filter Topology
open OMA.S_mo_258216
open OMA.S_mo_258216.CatalanInverse
open OMA.S_mo_258216.MeixnerMeasure
open OMA.S_mo_258216.MeixnerSign
open OMA.S_mo_258216.MeixnerLaw
open OMA.S_mo_258216.MeixnerChange

/-! ### Part 1: Normalization and density of the Meixner/Kesten-McKay law -/

private lemma denom_eq (d u t : ℝ) :
    d ^ 2 - 4 * u * (d - u) * cos t ^ 2 = (d - 2 * u) ^ 2 + 4 * u * (d - u) * sin t ^ 2 := by
  have hcs : cos t ^ 2 = 1 - sin t ^ 2 := by
    have := sin_sq_add_cos_sq t
    linarith
  rw [hcs]
  ring

private lemma denom_pos {d u : ℝ} (hu : 0 < u) (hud : u < d) (hne : d ≠ 2 * u) (t : ℝ) :
    0 < d ^ 2 - 4 * u * (d - u) * cos t ^ 2 := by
  rw [denom_eq]
  have h1 : 0 < (d - 2 * u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h2 : 0 ≤ 4 * u * (d - u) * sin t ^ 2 := by
    have : 0 < d - u := sub_pos.mpr hud
    positivity
  linarith

private lemma angleWeight_nonneg {d u : ℝ} (hu : 0 < u) (hud : u < d) (t : ℝ) :
    0 ≤ angleWeight d u t := by
  unfold angleWeight
  split_ifs with h
  · positivity
  · have hden := denom_pos hu hud h t
    have hnum : 0 ≤ 2 * d * u / π * sin t ^ 2 := by
      have hd : 0 < d := lt_trans hu hud
      positivity
    exact div_nonneg hnum hden.le

private lemma continuous_angleWeight {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    Continuous (angleWeight d u) := by
  unfold angleWeight
  split_ifs with h
  · exact continuous_const
  · refine Continuous.div ?_ ?_ (fun t => (denom_pos hu hud h t).ne')
    · exact continuous_const.mul (continuous_sin.pow 2)
    · exact continuous_const.sub (continuous_const.mul (continuous_cos.pow 2))

private lemma angleWeight_decomp {d u : ℝ} (hu : 0 < u) (hud : u < d) (hne : d ≠ 2 * u) (t : ℝ) :
    angleWeight d u t =
      d / (2 * π * (d - u)) *
        (1 - (d - 2 * u) ^ 2 / ((d - 2 * u) ^ 2 + 4 * u * (d - u) * sin t ^ 2)) := by
  unfold angleWeight
  rw [if_neg hne, denom_eq]
  have hden : (d - 2 * u) ^ 2 + 4 * u * (d - u) * sin t ^ 2 ≠ 0 := by
    rw [← denom_eq]
    exact (denom_pos hu hud hne t).ne'
  have hdu : d - u ≠ 0 := (sub_pos.mpr hud).ne'
  have hpi : π ≠ 0 := pi_ne_zero
  have h1 : 1 - (d - 2 * u) ^ 2 / ((d - 2 * u) ^ 2 + 4 * u * (d - u) * sin t ^ 2) =
      4 * u * (d - u) * sin t ^ 2 / ((d - 2 * u) ^ 2 + 4 * u * (d - u) * sin t ^ 2) := by
    rw [one_sub_div hden]
    congr 1
    ring
  rw [h1]
  field_simp [hden, hdu, hpi]
  ring

private lemma inv_sq_add_sin_sq_ne_zero {α β2 : ℝ} (hα : 0 < α) (hβ2 : 0 < β2) (t : ℝ) :
    α ^ 2 + β2 * sin t ^ 2 ≠ 0 := by
  have h1 : 0 < α ^ 2 := sq_pos_of_pos hα
  have h2 : 0 ≤ β2 * sin t ^ 2 := by positivity
  linarith

private lemma integral_inv_sq_add_sin_sq {α β2 : ℝ} (hα : 0 < α) (hβ2 : 0 < β2) :
    ∫ t in (0 : ℝ)..(π / 2), (α ^ 2 + β2 * sin t ^ 2)⁻¹ =
      π / (2 * α * √(α ^ 2 + β2)) := by
  set γ : ℝ := √(α ^ 2 + β2) with hγ_def
  have hγ2 : γ ^ 2 = α ^ 2 + β2 := sq_sqrt (by positivity)
  have hγ : 0 < γ := sqrt_pos.mpr (by positivity)
  let F : ℝ → ℝ := fun t => (1 / (α * γ)) * arctan ((γ / α) * tan t)
  have hF_deriv : ∀ t ∈ Ico (0 : ℝ) (π / 2),
      HasDerivAt F ((α ^ 2 + β2 * sin t ^ 2)⁻¹) t := by
    intro t ht
    have hcos_pos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have htan : HasDerivAt tan (1 / cos t ^ 2) t := hasDerivAt_tan hcos_pos.ne'
    have hmul : HasDerivAt (fun x => (γ / α) * tan x) ((γ / α) * (1 / cos t ^ 2)) t :=
      htan.const_mul (γ / α)
    have harc := (hasDerivAt_arctan ((γ / α) * tan t)).comp t hmul
    have hF' := harc.const_mul (1 / (α * γ))
    change HasDerivAt F _ t at hF'
    refine hF'.congr_deriv ?_
    have hden1 : α ^ 2 * cos t ^ 2 + γ ^ 2 * sin t ^ 2 = α ^ 2 + β2 * sin t ^ 2 := by
      have hcs : cos t ^ 2 = 1 - sin t ^ 2 := by
        have := sin_sq_add_cos_sq t
        linarith
      rw [hcs, hγ2]
      ring
    have hden2 : α ^ 2 + β2 * sin t ^ 2 ≠ 0 := inv_sq_add_sin_sq_ne_zero hα hβ2 t
    have hc : cos t ≠ 0 := hcos_pos.ne'
    have hden_inner : 1 + (γ / α * tan t) ^ 2 = (α ^ 2 + β2 * sin t ^ 2) / (α ^ 2 * cos t ^ 2) := by
      rw [tan_eq_sin_div_cos]
      field_simp [hc, hα.ne']
      linarith [hden1]
    rw [hden_inner]
    field_simp [hc, hα.ne', hγ.ne', hden2]
  have hcont_f : Continuous (fun t : ℝ => (α ^ 2 + β2 * sin t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_const.mul (continuous_sin.pow 2))).inv₀
      (inv_sq_add_sin_sq_ne_zero hα hβ2)
  have hF_tendsto_left : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hF_cont0 : ContinuousAt F 0 := by
      have hcos0 : cos 0 ≠ 0 := by simp
      exact (continuousAt_const.mul
        (continuous_arctan.continuousAt.comp
          (continuousAt_const.mul (continuousAt_tan.mpr hcos0))))
    have hF0 : F 0 = 0 := by simp [F]
    have ht0 : Tendsto F (𝓝 0) (𝓝 0) := by simpa [hF0] using hF_cont0.tendsto
    exact ht0.mono_left nhdsWithin_le_nhds
  have hF_tendsto_right : Tendsto F (𝓝[<] (π / 2)) (𝓝 (π / (2 * α * γ))) := by
    have htan_inf : Tendsto tan (𝓝[<] (π / 2)) atTop := tendsto_tan_pi_div_two
    have hmul_inf : Tendsto (fun t => (γ / α) * tan t) (𝓝[<] (π / 2)) atTop :=
      Tendsto.const_mul_atTop (div_pos hγ hα) htan_inf
    have harc_lim : Tendsto (fun t => arctan ((γ / α) * tan t)) (𝓝[<] (π / 2)) (𝓝 (π / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul_inf
    have hmul_lim := harc_lim.const_mul (1 / (α * γ))
    convert hmul_lim using 2
    ring
  have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (half_pos pi_pos)
    (fun t ht => hF_deriv t ⟨ht.1.le, ht.2⟩)
    (hcont_f.intervalIntegrable _ _) hF_tendsto_left hF_tendsto_right
  simpa using h_eq

private lemma integral_inv_sq_add_sin_sq_pi {α β2 : ℝ} (hα : 0 < α) (hβ2 : 0 < β2) :
    ∫ t in (0 : ℝ)..π, (α ^ 2 + β2 * sin t ^ 2)⁻¹ =
      π / (α * √(α ^ 2 + β2)) := by
  have hcont : Continuous (fun t : ℝ => (α ^ 2 + β2 * sin t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_const.mul (continuous_sin.pow 2))).inv₀
      (inv_sq_add_sin_sq_ne_zero hα hβ2)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := π / 2) (c := π)
    (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)).symm
  have hsymm : ∫ t in (π / 2)..π, (α ^ 2 + β2 * sin t ^ 2)⁻¹ =
      ∫ t in (0 : ℝ)..(π / 2), (α ^ 2 + β2 * sin t ^ 2)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ => (α ^ 2 + β2 * sin t ^ 2)⁻¹) π (a := (0 : ℝ)) (b := π / 2)
    have hsimp : ∀ t : ℝ, (α ^ 2 + β2 * sin (π - t) ^ 2)⁻¹ = (α ^ 2 + β2 * sin t ^ 2)⁻¹ := by
      intro t; rw [sin_pi_sub]
    simp_rw [hsimp] at hsub
    have h1 : π - π / 2 = π / 2 := by ring
    have h2 : π - 0 = π := by ring
    rw [h1, h2] at hsub
    exact hsub.symm
  rw [hsplit, hsymm, integral_inv_sq_add_sin_sq hα hβ2]
  ring

private lemma integral_angleWeight {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    ∫ t in (0 : ℝ)..π, angleWeight d u t =
      if 2 * u < d then u / (d - u) else 1 := by
  by_cases heq : d = 2 * u
  · have hlt : ¬ (2 * u < d) := by linarith
    rw [if_neg hlt]
    have hfun : ∀ t : ℝ, angleWeight d u t = 1 / π := fun t => by simp [angleWeight, heq]
    simp_rw [hfun]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hpi : π ≠ 0 := pi_ne_zero
    field_simp [hpi]
    ring
  · have hdecomp : ∀ t : ℝ, angleWeight d u t =
        d / (2 * π * (d - u)) *
          (1 - (d - 2 * u) ^ 2 * ((d - 2 * u) ^ 2 + 4 * u * (d - u) * sin t ^ 2)⁻¹) := by
      intro t
      rw [angleWeight_decomp hu hud heq t]
      simp only [div_eq_mul_inv]
    simp_rw [hdecomp]
    rw [intervalIntegral.integral_const_mul]
    set α : ℝ := |d - 2 * u| with hα_def
    set β2 : ℝ := 4 * u * (d - u) with hβ2_def
    have hα : 0 < α := abs_pos.mpr (sub_ne_zero.mpr heq)
    have hβ2 : 0 < β2 := by have := sub_pos.mpr hud; positivity
    have hα2 : α ^ 2 = (d - 2 * u) ^ 2 := sq_abs (d - 2 * u)
    have hcont : Continuous (fun t : ℝ => (α ^ 2 + β2 * sin t ^ 2)⁻¹) :=
      (continuous_const.add (continuous_const.mul (continuous_sin.pow 2))).inv₀
        (inv_sq_add_sin_sq_ne_zero hα hβ2)
    simp_rw [← hα2]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont.intervalIntegrable (0 : ℝ) π).const_mul (α ^ 2))]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_sq_add_sin_sq_pi hα hβ2]
    have hsqrt : √(α ^ 2 + β2) = d := by
      have hd : 0 ≤ d := (lt_trans hu hud).le
      have hsq : α ^ 2 + β2 = d ^ 2 := by rw [hα2, hβ2_def]; ring
      rw [hsq, sqrt_sq hd]
    rw [hsqrt]
    have hd : d ≠ 0 := (lt_trans hu hud).ne'
    have hdu : d - u ≠ 0 := (sub_pos.mpr hud).ne'
    have hpi : π ≠ 0 := pi_ne_zero
    split_ifs with hlt
    · have hα_eq : α = d - 2 * u := abs_of_pos (by linarith)
      rw [hα_eq, smul_eq_mul]
      field_simp [hd, hdu, hpi]
      ring
    · have hgt : d < 2 * u := lt_of_le_of_ne (not_lt.mp hlt) heq
      have hα_eq : α = 2 * u - d := by
        rw [hα_def, abs_of_neg (by linarith)]
        ring
      rw [hα_eq, smul_eq_mul]
      field_simp [hd, hdu, hpi]
      ring

private lemma angleBase_univ {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    angleBase d u univ = ENNReal.ofReal (∫ t in (0 : ℝ)..π, angleWeight d u t) := by
  unfold angleBase
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [intervalIntegral.integral_of_le pi_pos.le]
  · exact (continuous_angleWeight hu hud).integrableOn_Ioc
  · exact ae_of_all _ (angleWeight_nonneg hu hud)

private lemma isFiniteMeasure_angleBase {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    IsFiniteMeasure (angleBase d u) :=
  ⟨by rw [angleBase_univ hu hud]; exact ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_angleLaw {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    IsFiniteMeasure (angleLaw d u) := by
  have := isFiniteMeasure_angleBase hu hud
  unfold angleLaw
  exact Measure.isFiniteMeasure_map (angleBase d u) (angleX u)

private lemma angleLaw_real_univ {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    (angleLaw d u).real univ = ∫ t in (0 : ℝ)..π, angleWeight d u t := by
  unfold angleLaw
  have hmeas : Measurable (angleX u) := (continuous_const.mul continuous_cos).measurable
  rw [Measure.real_def, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
    angleBase_univ hu hud, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg pi_pos.le (fun t _ => angleWeight_nonneg hu hud t)

private lemma isFiniteMeasure_canonical {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    IsFiniteMeasure (canonical d u) := by
  have := isFiniteMeasure_angleLaw hu hud
  unfold canonical MeixnerLaw.law
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply]
  exact ENNReal.add_lt_top.mpr ⟨measure_lt_top _ _, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)⟩

private lemma canonical_real_univ {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    (canonical d u).real univ = 1 := by
  have := isFiniteMeasure_angleLaw hu hud
  unfold canonical MeixnerLaw.law
  rw [Measure.real_def]
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply]
  have hmul : 2 * atomMass d u / 2 = atomMass d u := by ring
  rw [hmul]
  have h1 : angleLaw d u univ ≠ ⊤ := measure_ne_top _ _
  have h2 : ENNReal.ofReal (atomMass d u) * (1 + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  · have hreal : (angleLaw d u univ).toReal = (angleLaw d u).real univ := rfl
    rw [hreal, angleLaw_real_univ hu hud, integral_angleWeight hu hud]
    have htwo : ((1 : ENNReal) + 1).toReal = 2 := by norm_num
    rw [htwo]
    unfold atomMass
    split_ifs with hlt
    · have hdu : d - u ≠ 0 := (sub_pos.mpr hud).ne'
      field_simp [hdu]
      ring
    · ring
  · unfold atomMass
    split_ifs with hlt
    · have hdu : 0 < d - u := sub_pos.mpr hud
      have hnum : 0 < d - 2 * u := sub_pos.mpr hlt
      positivity
    · exact le_rfl

private lemma density_mul_deriv_eq_neg_angleWeight {d u t : ℝ} (hu : 0 < u) (hud : u < d)
    (ht0 : 0 < t) (htpi : t < π) :
    density d u (angleX u t) * (-(2 * √u) * sin t) = -angleWeight d u t := by
  have hsin_pos : 0 < sin t := sin_pos_of_pos_of_lt_pi ht0 htpi
  have hsq : 4 * u - angleX u t ^ 2 = (2 * √u * sin t) ^ 2 := by
    unfold angleX
    have h1 : (2 * √u) ^ 2 = 4 * u := by rw [mul_pow, sq_sqrt hu.le]; ring
    have h2 : 1 - cos t ^ 2 = sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
    calc 4 * u - (2 * √u * cos t) ^ 2 = 4 * u * (1 - cos t ^ 2) := by rw [mul_pow, h1]; ring
      _ = 4 * u * sin t ^ 2 := by rw [h2]
      _ = (2 * √u * sin t) ^ 2 := by rw [mul_pow, h1]
  have hsqrt : √(4 * u - angleX u t ^ 2) = 2 * √u * sin t := by
    rw [hsq, sqrt_sq (by positivity)]
  have hax2 : angleX u t ^ 2 = 4 * u * cos t ^ 2 := by
    unfold angleX
    rw [mul_pow, mul_pow, sq_sqrt hu.le]
    ring
  unfold density angleWeight
  rw [hsqrt, hax2]
  split_ifs with heq
  · have hden : d ^ 2 - (d - u) * (4 * u * cos t ^ 2) = 4 * u ^ 2 * sin t ^ 2 := by
      rw [heq]; nlinarith [sin_sq_add_cos_sq t]
    rw [hden, heq]
    have hsu : (√u) ^ 2 = u := sq_sqrt hu.le
    field_simp [hu.ne', hsin_pos.ne', pi_ne_zero]
    nlinarith [hsu]
  · have hsu : (√u) ^ 2 = u := sq_sqrt hu.le
    have hden_eq : d ^ 2 - (d - u) * (4 * u * cos t ^ 2) =
        d ^ 2 - 4 * u * (d - u) * cos t ^ 2 := by ring
    rw [hden_eq]
    field_simp [(denom_pos hu hud heq t).ne', pi_ne_zero]
    nlinarith [hsu]

private lemma angleLaw_real_Icc {d u l r : ℝ} (hu : 0 < u) (hud : u < d)
    (hl : -(2 * √u) < l) (hlr : l ≤ r) (hr : r < 2 * √u) :
    (angleLaw d u).real (Icc l r) = ∫ x in l..r, density d u x := by
  have h2u : 0 < 2 * √u := by positivity
  set a : ℝ := arccos (r / (2 * √u)) with ha_def
  set b : ℝ := arccos (l / (2 * √u)) with hb_def
  have hr_lt : r / (2 * √u) < 1 := (div_lt_one h2u).mpr hr
  have hl_gt : -1 < l / (2 * √u) := by
    rw [lt_div_iff₀ h2u]; linarith
  have hlr_div : l / (2 * √u) ≤ r / (2 * √u) := div_le_div_of_nonneg_right hlr h2u.le
  have ha_pos : 0 < a := arccos_pos.mpr hr_lt
  have hb_lt : b < π := arccos_lt_pi.mpr hl_gt
  have hab : a ≤ b := arccos_le_arccos hlr_div
  have hga : angleX u a = r := by
    unfold angleX
    rw [ha_def, cos_arccos (by linarith) hr_lt.le]
    field_simp [h2u.ne']
  have hgb : angleX u b = l := by
    unfold angleX
    rw [hb_def, cos_arccos hl_gt.le (by linarith)]
    field_simp [h2u.ne']
  have hpre : angleX u ⁻¹' Icc l r ∩ Ioc 0 π = Icc a b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨htl, htr⟩, ht0, htpi⟩
      have h1 : cos b ≤ cos t := by
        have htl' : l / (2 * √u) ≤ cos t := by
          unfold angleX at htl
          rwa [div_le_iff₀' h2u]
        rw [hb_def, cos_arccos hl_gt.le (by linarith)]
        exact htl'
      have h2 : cos t ≤ cos a := by
        have htr' : cos t ≤ r / (2 * √u) := by
          unfold angleX at htr
          rwa [le_div_iff₀' h2u]
        rw [ha_def, cos_arccos (by linarith) hr_lt.le]
        exact htr'
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact not_lt.mpr h2 (strictAntiOn_cos ⟨ht0.le, htpi⟩ ⟨ha_pos.le, le_trans hab hb_lt.le⟩ (not_le.mp hlt))
      · by_contra hlt
        exact not_lt.mpr h1 (strictAntiOn_cos ⟨le_trans ha_pos.le hab, hb_lt.le⟩ ⟨ht0.le, htpi⟩ (not_le.mp hlt))
    · rintro ⟨hta, htb⟩
      refine ⟨⟨?_, ?_⟩, lt_of_lt_of_le ha_pos hta, le_trans htb hb_lt.le⟩
      · rw [← hgb]
        unfold angleX
        exact mul_le_mul_of_nonneg_left
          (strictAntiOn_cos.antitoneOn ⟨le_trans ha_pos.le hta, le_trans htb hb_lt.le⟩
            ⟨le_trans ha_pos.le hab, hb_lt.le⟩ htb) h2u.le
      · rw [← hga]
        unfold angleX
        exact mul_le_mul_of_nonneg_left
          (strictAntiOn_cos.antitoneOn ⟨ha_pos.le, le_trans hab hb_lt.le⟩
            ⟨le_trans ha_pos.le hta, le_trans htb hb_lt.le⟩ hta) h2u.le
  have hmeas : Measurable (angleX u) := (continuous_const.mul continuous_cos).measurable
  have hstep1 : (angleLaw d u).real (Icc l r) = ∫ t in a..b, angleWeight d u t := by
    unfold angleLaw angleBase
    rw [Measure.real_def, Measure.map_apply hmeas measurableSet_Icc,
      withDensity_apply _ (hmeas measurableSet_Icc),
      Measure.restrict_restrict (hmeas measurableSet_Icc), hpre]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc (fun t _ => angleWeight_nonneg hu hud t))]
      rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    · exact (continuous_angleWeight hu hud).integrableOn_Icc
    · exact ae_of_all _ (angleWeight_nonneg hu hud)
  rw [hstep1]
  have hdens_cont : ContinuousOn (density d u) (uIcc r l) := by
    rw [uIcc_of_ge hlr]
    unfold density
    refine ContinuousOn.div ?_ ?_ (fun x hx => ?_)
    · exact continuousOn_const.mul (continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_pow 2)))
    · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))
    · have hx2 : x ^ 2 < 4 * u := by
        have h1 : |x| < 2 * √u := abs_lt.mpr ⟨lt_of_lt_of_le hl hx.1, lt_of_le_of_lt hx.2 hr⟩
        have h2 : |x| ^ 2 < (2 * √u) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg x]) h1
        rw [sq_abs] at h2
        have h3 : (2 * √u) ^ 2 = 4 * u := by rw [mul_pow, sq_sqrt hu.le]; ring
        linarith
      have hdu : 0 < d - u := sub_pos.mpr hud
      have hpos : 0 < d ^ 2 - (d - u) * x ^ 2 := by
        have h4 : (d - u) * x ^ 2 < (d - u) * (4 * u) := mul_lt_mul_of_pos_left hx2 hdu
        have h5 : 0 ≤ (d - 2 * u) ^ 2 := sq_nonneg _
        nlinarith
      exact hpos.ne'
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (angleX u) (-(2 * √u) * sin t) t := by
    intro t _
    unfold angleX
    have := (hasDerivAt_cos t).const_mul (2 * √u)
    refine this.congr_deriv ?_
    ring
  have hderiv_cont : ContinuousOn (fun t => -(2 * √u) * sin t) (uIcc a b) :=
    (continuous_const.mul continuous_sin).continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
    (f := angleX u) (f' := fun t => -(2 * √u) * sin t) (g := density d u)
    hderiv hderiv_cont (by
      have himg : angleX u '' uIcc a b ⊆ uIcc r l := by
        rw [uIcc_of_le hab, uIcc_of_ge hlr]
        rintro x ⟨t, ht, rfl⟩
        have ht_in : t ∈ angleX u ⁻¹' Icc l r ∩ Ioc 0 π := by rw [hpre]; exact ht
        exact ht_in.1
      exact hdens_cont.mono himg)
  rw [hga, hgb, intervalIntegral.integral_symm l r] at hsub
  have hpt : ∀ t ∈ uIcc a b,
      density d u (angleX u t) * (-(2 * √u) * sin t) = -angleWeight d u t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact density_mul_deriv_eq_neg_angleWeight hu hud
      (lt_of_lt_of_le ha_pos ht.1) (lt_of_le_of_lt ht.2 hb_lt)
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hpt
  simp only [Function.comp_apply] at hsub
  rw [hint_eq, intervalIntegral.integral_neg] at hsub
  linarith

/-! ### Part 2a: Exact moments via Wallis-Catalan integrals and ballot recurrence -/

private lemma integral_angleLaw {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂angleLaw d u = ∫ t in (0 : ℝ)..π, f (angleX u t) * angleWeight d u t := by
  have := isFiniteMeasure_angleBase hu hud
  unfold angleLaw
  have hmeas : Measurable (angleX u) := (continuous_const.mul continuous_cos).measurable
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
  unfold angleBase
  rw [integral_withDensity_eq_integral_toReal_smul]
  · simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (angleWeight_nonneg hu hud _),
      mul_comm (angleWeight d u _)]
    rw [intervalIntegral.integral_of_le pi_pos.le]
  · exact (continuous_angleWeight hu hud).measurable.ennreal_ofReal
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

private lemma integrable_canonical {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f (canonical d u) := by
  have := isFiniteMeasure_angleBase hu hud
  have := isFiniteMeasure_angleLaw hu hud
  unfold canonical MeixnerLaw.law
  refine Integrable.add_measure ?_ ?_
  · unfold angleLaw
    have hmeas : Measurable (angleX u) := (continuous_const.mul continuous_cos).measurable
    rw [integrable_map_measure hf.aestronglyMeasurable hmeas.aemeasurable]
    unfold angleBase
    rw [integrable_withDensity_iff_integrable_smul₀'
      (continuous_angleWeight hu hud).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    have hcont : Continuous (fun t => (ENNReal.ofReal (angleWeight d u t)).toReal • f (angleX u t)) := by
      have : (fun t => (ENNReal.ofReal (angleWeight d u t)).toReal • f (angleX u t)) =
          fun t => angleWeight d u t * f (angleX u t) := by
        ext t
        rw [smul_eq_mul, ENNReal.toReal_ofReal (angleWeight_nonneg hu hud t)]
      rw [this]
      exact (continuous_angleWeight hu hud).mul (hf.comp (continuous_const.mul continuous_cos))
    exact hcont.integrableOn_Ioc
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))

private lemma integral_canonical {d u : ℝ} (hu : 0 < u) (hud : u < d)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂canonical d u =
      (∫ t in (0 : ℝ)..π, f (angleX u t) * angleWeight d u t) +
        atomMass d u * (f (atomPoint d u) + f (-atomPoint d u)) := by
  have := isFiniteMeasure_angleLaw hu hud
  unfold canonical MeixnerLaw.law
  have h1 : Integrable f (angleLaw d u) := by
    have htot := integrable_canonical hu hud hf
    unfold canonical MeixnerLaw.law at htot
    exact htot.left_of_add_measure
  have h2 : Integrable f (ENNReal.ofReal (2 * atomMass d u / 2) •
      (Measure.dirac (atomPoint d u) + Measure.dirac (-atomPoint d u))) := by
    have htot := integrable_canonical hu hud hf
    unfold canonical MeixnerLaw.law at htot
    exact htot.right_of_add_measure
  rw [integral_add_measure h1 h2, integral_angleLaw hu hud hf]
  congr 1
  have hmul : 2 * atomMass d u / 2 = atomMass d u := by ring
  rw [hmul, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal]
  · rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
  · unfold atomMass
    split_ifs with hlt
    · have hdu : 0 < d - u := sub_pos.mpr hud
      have hnum : 0 < d - 2 * u := sub_pos.mpr hlt
      positivity
    · exact le_rfl

private lemma integral_canonical_odd {d u : ℝ} (hu : 0 < u) (hud : u < d) (s : ℕ) :
    ∫ x : ℝ, x ^ (2 * s + 1) ∂canonical d u = 0 := by
  rw [integral_canonical hu hud (continuous_pow (2 * s + 1))]
  have hatom : atomPoint d u ^ (2 * s + 1) + (-atomPoint d u) ^ (2 * s + 1) = 0 := by
    rw [Odd.neg_pow ⟨s, rfl⟩]
    ring
  rw [hatom, mul_zero, add_zero]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => angleX u t ^ (2 * s + 1) * angleWeight d u t) π (a := (0 : ℝ)) (b := π)
  have h1 : π - π = 0 := sub_self π
  have h2 : π - 0 = π := sub_zero π
  rw [h1, h2] at hsub
  have hneg : ∀ t : ℝ, angleX u (π - t) ^ (2 * s + 1) * angleWeight d u (π - t) =
      -(angleX u t ^ (2 * s + 1) * angleWeight d u t) := by
    intro t
    have hax : angleX u (π - t) = -angleX u t := by
      unfold angleX; rw [cos_pi_sub]; ring
    have haw : angleWeight d u (π - t) = angleWeight d u t := by
      unfold angleWeight
      split_ifs
      · rfl
      · rw [sin_pi_sub, cos_pi_sub, neg_sq]
    rw [hax, haw, Odd.neg_pow ⟨s, rfl⟩]
    ring
  simp_rw [hneg] at hsub
  rw [intervalIntegral.integral_neg] at hsub
  linarith

private lemma nat_succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢
      linarith

private lemma integral_cos_pow_mul_sin_sq :
    ∀ s : ℕ, ∫ t in (0 : ℝ)..π, cos t ^ (2 * s) * sin t ^ 2 =
      (π / 2) * (((2 * s).choose s : ℝ) / ((4 : ℝ) ^ s * (s + 1))) := by
  intro s
  induction s with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one]
    have hfun : ∀ t : ℝ, sin t ^ 2 = (1 - cos (2 * t)) / 2 := by
      intro t
      have := cos_two_mul t
      have := sin_sq_add_cos_sq t
      linarith
    simp_rw [hfun]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) π,
        HasDerivAt (fun x => x / 2 - sin (2 * x) / 4) ((1 - cos (2 * t)) / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have h2 : HasDerivAt (fun x : ℝ => sin (2 * x) / 4) (cos (2 * t) * (2 * 1) / 4) t :=
        (HasDerivAt.comp t (hasDerivAt_sin (2 * t)) ((hasDerivAt_id t).const_mul 2)).div_const 4
      refine (h1.sub h2).congr_deriv ?_
      ring
    have hcont0 : Continuous (fun t : ℝ => (1 - cos (2 * t)) / 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont0.intervalIntegrable _ _)]
    simp [sin_two_mul]
  | succ s ih =>
    have hrec : (2 * (s : ℝ) + 4) * (∫ t in (0 : ℝ)..π, cos t ^ (2 * (s + 1)) * sin t ^ 2) =
        (2 * (s : ℝ) + 1) * (∫ t in (0 : ℝ)..π, cos t ^ (2 * s) * sin t ^ 2) := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) π,
          HasDerivAt (fun x => cos x ^ (2 * s + 1) * sin x ^ 3)
            (-(2 * (s : ℝ) + 1) * cos t ^ (2 * s) * sin t ^ 4 +
              3 * cos t ^ (2 * s + 2) * sin t ^ 2) t := by
        intro t _
        have h1 := (hasDerivAt_cos t).pow (2 * s + 1)
        change HasDerivAt (fun x => cos x ^ (2 * s + 1)) _ t at h1
        have h2 := (hasDerivAt_sin t).pow 3
        change HasDerivAt (fun x => sin x ^ 3) _ t at h2
        refine (h1.mul h2).congr_deriv ?_
        push_cast
        ring
      have hcont : Continuous (fun t => -(2 * (s : ℝ) + 1) * cos t ^ (2 * s) * sin t ^ 4 +
          3 * cos t ^ (2 * s + 2) * sin t ^ 2) := by fun_prop
      have hzero : ∫ t in (0 : ℝ)..π,
          (-(2 * (s : ℝ) + 1) * cos t ^ (2 * s) * sin t ^ 4 +
            3 * cos t ^ (2 * s + 2) * sin t ^ 2) = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
        simp
      have hrew : ∀ t : ℝ,
          -(2 * (s : ℝ) + 1) * cos t ^ (2 * s) * sin t ^ 4 +
            3 * cos t ^ (2 * s + 2) * sin t ^ 2 =
          (2 * (s : ℝ) + 4) * (cos t ^ (2 * (s + 1)) * sin t ^ 2) -
            (2 * (s : ℝ) + 1) * (cos t ^ (2 * s) * sin t ^ 2) := by
        intro t
        have hcs : sin t ^ 2 = 1 - cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
        have hpow : cos t ^ (2 * (s + 1)) = cos t ^ (2 * s) * cos t ^ 2 := by ring
        have hpow2 : cos t ^ (2 * s + 2) = cos t ^ (2 * s) * cos t ^ 2 := by ring
        have hsin4 : sin t ^ 4 = sin t ^ 2 * (1 - cos t ^ 2) := by
          calc sin t ^ 4 = sin t ^ 2 * sin t ^ 2 := by ring
            _ = sin t ^ 2 * (1 - cos t ^ 2) := by rw [hcs]
        rw [hpow, hpow2, hsin4]
        ring
      simp_rw [hrew] at hzero
      have hc1 : Continuous (fun t => (2 * (s : ℝ) + 4) * (cos t ^ (2 * (s + 1)) * sin t ^ 2)) := by
        fun_prop
      have hc2 : Continuous (fun t => (2 * (s : ℝ) + 1) * (cos t ^ (2 * s) * sin t ^ 2)) := by
        fun_prop
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hzero
      linarith
    have hchoose : (((2 * (s + 1)).choose (s + 1) : ℝ) * ((s : ℝ) + 1)) =
        2 * (2 * (s : ℝ) + 1) * ((2 * s).choose s : ℝ) := by
      have hnat : (2 * s + 2).choose (s + 1) * (s + 1) = 2 * (2 * s + 1) * (2 * s).choose s := by
        have h3 : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
          have := Nat.choose_symm (show s ≤ 2 * s + 1 by omega)
          have hsub : 2 * s + 1 - s = s + 1 := by omega
          rwa [hsub] at this
        have h4 : (2 * s + 2).choose (s + 1) = (2 * s + 1).choose s + (2 * s + 1).choose (s + 1) :=
          Nat.choose_succ_succ (2 * s + 1) s
        have h5 : (2 * s + 1) * (2 * s).choose s = (2 * s + 1).choose (s + 1) * (s + 1) :=
          nat_succ_mul_choose_eq (2 * s) s
        rw [h3] at h4 h5
        nlinarith
      have hcast : (((2 * (s + 1)).choose (s + 1) * (s + 1) : ℕ) : ℝ) =
          ((2 * (2 * s + 1) * (2 * s).choose s : ℕ) : ℝ) := by
        exact_mod_cast (show (2 * (s + 1)).choose (s + 1) * (s + 1) =
            2 * (2 * s + 1) * (2 * s).choose s by simpa [Nat.mul_add] using hnat)
      push_cast at hcast
      linarith
    rw [ih] at hrec
    have hden1 : (2 * (s : ℝ) + 4) ≠ 0 := by positivity
    have hden2 : (4 : ℝ) ^ (s + 1) * ((s : ℝ) + 1 + 1) ≠ 0 := by positivity
    have hden3 : (4 : ℝ) ^ s * ((s : ℝ) + 1) ≠ 0 := by positivity
    have hmul : ∫ t in (0 : ℝ)..π, cos t ^ (2 * (s + 1)) * sin t ^ 2 =
        (2 * (s : ℝ) + 1) / (2 * (s : ℝ) + 4) *
          (π / 2 * (((2 * s).choose s : ℝ) / ((4 : ℝ) ^ s * ((s : ℝ) + 1)))) := by
      have hrec' := congr_arg (fun x => x / (2 * (s : ℝ) + 4)) hrec
      rw [mul_div_cancel_left₀ _ hden1] at hrec'
      rw [hrec']
      ring
    rw [hmul]
    push_cast
    have h4pow : (4 : ℝ) ^ (s + 1) = 4 * (4 : ℝ) ^ s := by rw [pow_succ]; ring
    field_simp [hden1, hden2, hden3]
    rw [h4pow]
    calc (2 * (s : ℝ) + 1) * ((2 * s).choose s : ℝ) * (4 * (4 : ℝ) ^ s) * ((s : ℝ) + 1 + 1)
        = (2 * (2 * (s : ℝ) + 1) * ((2 * s).choose s : ℝ)) * (2 * (4 : ℝ) ^ s * ((s : ℝ) + 1 + 1)) := by ring
      _ = (((2 * (s + 1)).choose (s + 1) : ℝ) * ((s : ℝ) + 1)) * (2 * (4 : ℝ) ^ s * ((s : ℝ) + 1 + 1)) := by
          rw [← hchoose]
      _ = (2 * (s : ℝ) + 4) * (4 : ℝ) ^ s * ((s : ℝ) + 1) * ((2 * (s + 1)).choose (s + 1) : ℝ) := by ring

private noncomputable def M (d u : ℝ) (s : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ (2 * s) ∂canonical d u

private lemma M_zero {d u : ℝ} (hu : 0 < u) (hud : u < d) : M d u 0 = 1 := by
  unfold M
  simp only [mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one]
  exact canonical_real_univ hu hud

private lemma M_recurrence {d u : ℝ} (hu : 0 < u) (hud : u < d) (s : ℕ) :
    d ^ 2 * M d u s - (d - u) * M d u (s + 1) =
      d * u ^ (s + 1) * (((2 * s).choose s : ℝ) / (s + 1)) := by
  have h1 : Integrable (fun x : ℝ => d ^ 2 * x ^ (2 * s)) (canonical d u) :=
    integrable_canonical hu hud (continuous_const.mul (continuous_pow (2 * s)))
  have h2 : Integrable (fun x : ℝ => (d - u) * x ^ (2 * (s + 1))) (canonical d u) :=
    integrable_canonical hu hud (continuous_const.mul (continuous_pow (2 * (s + 1))))
  have hcomb : d ^ 2 * M d u s - (d - u) * M d u (s + 1) =
      ∫ x : ℝ, (d ^ 2 - (d - u) * x ^ 2) * x ^ (2 * s) ∂canonical d u := by
    unfold M
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2]
    congr 1; ext x; ring
  rw [hcomb]
  have hf : Continuous (fun x : ℝ => (d ^ 2 - (d - u) * x ^ 2) * x ^ (2 * s)) := by fun_prop
  rw [integral_canonical hu hud hf]
  have hdu : 0 < d - u := sub_pos.mpr hud
  have hatom1 : (d ^ 2 - (d - u) * atomPoint d u ^ 2) = 0 := by
    unfold atomPoint
    rw [div_pow, sq_sqrt hdu.le]
    field_simp [hdu.ne']
    ring
  have hatom2 : (d ^ 2 - (d - u) * (-atomPoint d u) ^ 2) = 0 := by
    rw [neg_sq]; exact hatom1
  rw [hatom1, hatom2, zero_mul, zero_mul, add_zero, mul_zero, add_zero]
  have hpt : ∀ t : ℝ, (d ^ 2 - (d - u) * angleX u t ^ 2) * angleX u t ^ (2 * s) * angleWeight d u t =
      (2 * d * u / π) * (4 * u) ^ s * (cos t ^ (2 * s) * sin t ^ 2) := by
    intro t
    have hax2 : angleX u t ^ 2 = 4 * u * cos t ^ 2 := by
      unfold angleX; rw [mul_pow, mul_pow, sq_sqrt hu.le]; ring
    have hax2s : angleX u t ^ (2 * s) = (4 * u) ^ s * cos t ^ (2 * s) := by
      rw [pow_mul, hax2, mul_pow, ← pow_mul]
    rw [hax2, hax2s]
    unfold angleWeight
    split_ifs with heq
    · have hcs : 1 - cos t ^ 2 = sin t ^ 2 := by linarith [sin_sq_add_cos_sq t]
      rw [heq]
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp [hpi]
      calc (2 ^ 2 - (2 - 1) * 4 * cos t ^ 2) * cos t ^ (2 * s)
          = 4 * (1 - cos t ^ 2) * cos t ^ (2 * s) := by ring
        _ = 4 * sin t ^ 2 * cos t ^ (2 * s) := by rw [hcs]
        _ = 2 ^ 2 * cos t ^ (2 * s) * sin t ^ 2 := by ring
    · have hden_eq : d ^ 2 - (d - u) * (4 * u * cos t ^ 2) =
          d ^ 2 - 4 * u * (d - u) * cos t ^ 2 := by ring
      rw [hden_eq]
      have hden0 : d ^ 2 - 4 * u * (d - u) * cos t ^ 2 ≠ 0 := (denom_pos hu hud heq t).ne'
      have hpi : π ≠ 0 := pi_ne_zero
      field_simp [hden0, hpi]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_mul_sin_sq s]
  have hpi : π ≠ 0 := pi_ne_zero
  have h4s : (4 : ℝ) ^ s ≠ 0 := by positivity
  have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_pow]
  field_simp [hpi, h4s, hs1]
  ring

private lemma ballot_one (s : ℕ) :
    ballot (s + 1) 1 = ((2 * s).choose s : ℝ) / (s + 1) := by
  unfold ballot
  have hnat : (2 * s + 1).choose (s + 1) * (s + 1) = (2 * s + 1) * (2 * s).choose s :=
    (nat_succ_mul_choose_eq (2 * s) s).symm
  have hcast : ((2 * (s + 1) - 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) =
      ((2 * (s + 1) - 1 : ℕ) : ℝ) * ((2 * s).choose s : ℝ) := by
    have h2 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    rw [h2]
    have h' : (((2 * s + 1).choose (s + 1) * (s + 1) : ℕ) : ℝ) =
        (((2 * s + 1) * (2 * s).choose s : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at h' ⊢
    exact h'
  have hden1 : ((2 * (s + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 2 * (s + 1) - 1 := by omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hden2 : (s : ℝ) + 1 ≠ 0 := by positivity
  have hcast' : ((2 * (s + 1) - 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1) =
      ((2 * (s + 1) - 1 : ℕ) : ℝ) * ((2 * s).choose s : ℝ) := hcast
  field_simp [hden1, hden2]
  push_cast
  linarith [hcast']

private lemma ballot_self (s : ℕ) (hs : 1 ≤ s) : ballot s s = 1 := by
  unfold ballot
  have h1 : 2 * s - s = s := by omega
  rw [h1, Nat.choose_self]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs0]
  norm_num

private lemma ballot_sub_succ (s k : ℕ) (hs : 1 ≤ s) (hk : k ≤ s) :
    ballot (s + 1) (k + 1) - ballot (s + 1) (k + 2) =
      if k = 0 then 0 else ballot s k := by
  unfold ballot
  by_cases hk0 : k = 0
  · subst hk0
    simp only [zero_add, ↓reduceIte]
    have h2s1 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
    have h2s2 : 2 * (s + 1) - 2 = 2 * s := by omega
    rw [h2s1, h2s2]
    have hnat : (2 * s + 1).choose (s + 1) * (2 * s) = 2 * (2 * s + 1) * (2 * s).choose (s + 1) := by
      have h1 : (2 * s + 1) * (2 * s).choose s = (2 * s + 1).choose (s + 1) * (s + 1) :=
        nat_succ_mul_choose_eq (2 * s) s
      have h3 : (2 * s).choose s * s = (2 * s).choose (s + 1) * (s + 1) := by
        have := Nat.choose_succ_right_eq (2 * s) s
        have hsub : 2 * s - s = s := by omega
        rw [hsub] at this
        linarith
      have hmul : (2 * s + 1).choose (s + 1) * (2 * s) * (s + 1) =
          2 * (2 * s + 1) * (2 * s).choose (s + 1) * (s + 1) := by
        calc (2 * s + 1).choose (s + 1) * (2 * s) * (s + 1)
            = ((2 * s + 1).choose (s + 1) * (s + 1)) * (2 * s) := by ring
          _ = ((2 * s + 1) * (2 * s).choose s) * (2 * s) := by rw [← h1]
          _ = 2 * (2 * s + 1) * ((2 * s).choose s * s) := by ring
          _ = 2 * (2 * s + 1) * ((2 * s).choose (s + 1) * (s + 1)) := by rw [h3]
          _ = 2 * (2 * s + 1) * (2 * s).choose (s + 1) * (s + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) hmul
    have hden1 : ((2 * s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hden2 : ((2 * s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast : (((2 * s + 1).choose (s + 1) * (2 * s) : ℕ) : ℝ) =
        ((2 * (2 * s + 1) * (2 * s).choose (s + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast ⊢
    field_simp [hden1, hden2]
    linarith [hcast]
  · rw [if_neg hk0]
    set n := 2 * s - k with hn_def
    have hn_pos : 0 < n := by omega
    have h1 : 2 * (s + 1) - (k + 1) = n + 1 := by omega
    have h2 : 2 * (s + 1) - (k + 2) = n := by omega
    rw [h1, h2]
    have hnat1 : (n + 1).choose (s + 1) * (s + 1) = (n + 1) * n.choose s :=
      (nat_succ_mul_choose_eq n s).symm
    have hnat2 : n.choose (s + 1) * (s + 1) = n.choose s * (s - k) := by
      have := Nat.choose_succ_right_eq n s
      have hns : n - s = s - k := by omega
      rw [hns] at this
      linarith
    have hcast1 : (((n + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1)) =
        (((n : ℝ) + 1) * (n.choose s : ℝ)) := by
      have h' : (((n + 1).choose (s + 1) * (s + 1) : ℕ) : ℝ) =
          (((n + 1) * n.choose s : ℕ) : ℝ) := by exact_mod_cast hnat1
      push_cast at h'
      exact h'
    have hcast2 : ((n.choose (s + 1) : ℝ) * ((s : ℝ) + 1)) =
        ((n.choose s : ℝ) * ((s : ℝ) - k)) := by
      have h' : ((n.choose (s + 1) * (s + 1) : ℕ) : ℝ) =
          ((n.choose s * (s - k) : ℕ) : ℝ) := by exact_mod_cast hnat2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at h'
      push_cast at h'
      exact h'
    have hn_cast : (n : ℝ) = 2 * (s : ℝ) - k := by
      rw [hn_def, Nat.cast_sub (by omega)]
      push_cast; ring
    have hd1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hd2 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hs1 : (s : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    suffices hnum :
        (((n + 1).choose (s + 1) : ℝ) * ((k : ℝ) + 1) * (n : ℝ) -
          (n.choose (s + 1) : ℝ) * ((k : ℝ) + 2) * ((n : ℝ) + 1)) =
        (n.choose s : ℝ) * (k : ℝ) * ((n : ℝ) + 1) by
      field_simp [hd1, hd2]
      linarith [hnum]
    apply mul_right_cancel₀ hs1
    calc (((n + 1).choose (s + 1) : ℝ) * ((k : ℝ) + 1) * (n : ℝ) -
            (n.choose (s + 1) : ℝ) * ((k : ℝ) + 2) * ((n : ℝ) + 1)) * ((s : ℝ) + 1)
        = (((n + 1).choose (s + 1) : ℝ) * ((s : ℝ) + 1)) * ((k : ℝ) + 1) * (n : ℝ) -
            ((n.choose (s + 1) : ℝ) * ((s : ℝ) + 1)) * ((k : ℝ) + 2) * ((n : ℝ) + 1) := by ring
      _ = ((n : ℝ) + 1) * (n.choose s : ℝ) * ((k : ℝ) + 1) * (n : ℝ) -
            (n.choose s : ℝ) * ((s : ℝ) - k) * ((k : ℝ) + 2) * ((n : ℝ) + 1) := by rw [hcast1, hcast2]
      _ = (n.choose s : ℝ) * (k : ℝ) * ((n : ℝ) + 1) * ((s : ℝ) + 1) := by rw [hn_cast]; ring

private lemma M_closed_form {d u : ℝ} (hu : 0 < u) (hud : u < d) :
    ∀ s : ℕ, 1 ≤ s →
      M d u s = ∑ k ∈ range s, ballot s (k + 1) * d ^ (k + 1) * u ^ (s - 1 - k) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have hrec := M_recurrence hu hud 0
      rw [M_zero hu hud] at hrec
      simp only [pow_zero, zero_add, pow_one, mul_one, Nat.choose_zero_right, Nat.cast_one,
        range_one, sum_singleton, Nat.sub_self] at hrec ⊢
      have hdu : d - u ≠ 0 := (sub_pos.mpr hud).ne'
      have hM1 : M d u 1 = d := by
        apply mul_left_cancel₀ hdu
        linarith
      rw [hM1, ballot_self 1 le_rfl]
      ring
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hrec := M_recurrence hu hud s
      rw [ih hs1] at hrec
      have hdu : d - u ≠ 0 := (sub_pos.mpr hud).ne'
      suffices hsum : (d - u) *
          (∑ k ∈ range (s + 1), ballot (s + 1) (k + 1) * d ^ (k + 1) * u ^ (s - k)) =
          d ^ 2 * (∑ k ∈ range s, ballot s (k + 1) * d ^ (k + 1) * u ^ (s - 1 - k)) -
            d * u ^ (s + 1) * (((2 * s).choose s : ℝ) / (s + 1)) by
        have hEq : (d - u) * M d u (s + 1) =
            (d - u) * (∑ k ∈ range (s + 1), ballot (s + 1) (k + 1) * d ^ (k + 1) * u ^ (s - k)) := by
          linarith
        exact mul_left_cancel₀ hdu hEq
      rw [sub_mul, mul_sum, mul_sum, sum_range_succ, sum_range_succ']
      have hmid :
          (∑ x ∈ range s, d * (ballot (s + 1) (x + 1) * d ^ (x + 1) * u ^ (s - x))) -
          (∑ k ∈ range s, u * (ballot (s + 1) (k + 1 + 1) * d ^ (k + 1 + 1) * u ^ (s - (k + 1)))) =
          ∑ k ∈ range s, (ballot (s + 1) (k + 1) - ballot (s + 1) (k + 2)) * d ^ (k + 2) * u ^ (s - k) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl (fun k hk => ?_)
        have hklt : k < s := mem_range.mp hk
        have hpow : u * u ^ (s - (k + 1)) = u ^ (s - k) := by
          rw [← pow_succ']
          congr 1; omega
        calc d * (ballot (s + 1) (k + 1) * d ^ (k + 1) * u ^ (s - k)) -
              u * (ballot (s + 1) (k + 1 + 1) * d ^ (k + 1 + 1) * u ^ (s - (k + 1)))
            = ballot (s + 1) (k + 1) * d ^ (k + 2) * u ^ (s - k) -
              ballot (s + 1) (k + 2) * d ^ (k + 2) * (u * u ^ (s - (k + 1))) := by ring
          _ = (ballot (s + 1) (k + 1) - ballot (s + 1) (k + 2)) * d ^ (k + 2) * u ^ (s - k) := by
              rw [hpow]; ring
      have hmid2 :
          ∑ k ∈ range s, (ballot (s + 1) (k + 1) - ballot (s + 1) (k + 2)) * d ^ (k + 2) * u ^ (s - k) =
          ∑ k ∈ range (s - 1), ballot s (k + 1) * d ^ (k + 3) * u ^ (s - 1 - k) := by
        obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel hs1).symm⟩
        rw [sum_range_succ']
        have h0 := ballot_sub_succ (m + 1) 0 (Nat.succ_pos m) (Nat.zero_le _)
        simp only [↓reduceIte, zero_add] at h0
        rw [h0, zero_mul, zero_mul, add_zero]
        simp only [Nat.add_sub_cancel]
        refine sum_congr rfl (fun k hk => ?_)
        have hkle : k + 1 ≤ m + 1 := by have := mem_range.mp hk; omega
        have hsub := ballot_sub_succ (m + 1) (k + 1) (Nat.succ_pos m) hkle
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hsub
        rw [hsub]
        have heq1 : m + 1 - (k + 1) = m - k := by omega
        rw [heq1]
      have hlast : d * (ballot (s + 1) (s + 1) * d ^ (s + 1) * u ^ (s - s)) =
          d ^ 2 * (ballot s s * d ^ s * u ^ (s - 1 - (s - 1))) := by
        rw [ballot_self (s + 1) (by omega), ballot_self s hs1, Nat.sub_self, Nat.sub_self]
        ring
      have hfirst : u * (ballot (s + 1) (0 + 1) * d ^ (0 + 1) * u ^ (s - 0)) =
          d * u ^ (s + 1) * (((2 * s).choose s : ℝ) / (s + 1)) := by
        simp only [zero_add, Nat.sub_zero, pow_one]
        rw [ballot_one s]
        ring
      have hrhs : d ^ 2 * (∑ k ∈ range s, ballot s (k + 1) * d ^ (k + 1) * u ^ (s - 1 - k)) =
          (∑ k ∈ range (s - 1), ballot s (k + 1) * d ^ (k + 3) * u ^ (s - 1 - k)) +
            d ^ 2 * (ballot s s * d ^ s * u ^ (s - 1 - (s - 1))) := by
        obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel hs1).symm⟩
        rw [sum_range_succ, mul_add, mul_sum]
        simp only [Nat.add_sub_cancel]
        congr 1
        refine sum_congr rfl (fun k _ => ?_)
        ring
      linarith [hmid, hmid2, hlast, hfirst, hrhs]

private lemma inverseMoment_eq_postedMoment {d c : ℕ} (hc : 3 ≤ c) (hcd : c < d) (n : ℕ) :
    inverseMoment d c n = postedMoment d c n := by
  have hd_gt : (3 : ℝ) < d := by exact_mod_cast (show 3 < d by omega)
  have ha_pos : 0 < (d : ℝ) - 1 := by linarith
  have ha_lt : (d : ℝ) - 1 < d := by linarith
  have hb_pos : 0 < (c : ℝ) - 1 := by
    have : (3 : ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have hb_lt : (c : ℝ) - 1 < d := by
    have : (c : ℝ) < d := by exact_mod_cast hcd
    linarith
  have hab : ((d : ℝ) - 1) - ((c : ℝ) - 1) = (d : ℝ) - c := by ring
  have hdc : (d : ℝ) - c ≠ 0 := by
    have : (c : ℝ) < d := by exact_mod_cast hcd
    linarith
  unfold inverseMoment postedMoment
  by_cases hmod : n % 2 = 0
  · rw [if_pos hmod]
    obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s := ⟨n / 2, by omega⟩
    have hdiv : 2 * s / 2 = s := by omega
    rw [hdiv]
    by_cases hs0 : s = 0
    · subst hs0
      simp only [mul_zero, pow_zero, originalEven, range_zero, sum_empty]
      have h1 : (∫ _ : ℝ, (1 : ℝ) ∂canonical d ((d : ℝ) - 1)) = 1 := by
        simpa [M] using M_zero ha_pos ha_lt
      have h2 : (∫ _ : ℝ, (1 : ℝ) ∂canonical d ((c : ℝ) - 1)) = 1 := by
        simpa [M] using M_zero hb_pos hb_lt
      rw [h1, h2, hab]
      field_simp [hdc]
      ring
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have h0p : (0 : ℝ) ^ (2 * s) = 0 := zero_pow (by omega)
      rw [h0p, sub_zero]
      have hMa : (∫ x : ℝ, x ^ (2 * s) ∂canonical d ((d : ℝ) - 1)) =
          ∑ k ∈ range s, ballot s (k + 1) * (d : ℝ) ^ (k + 1) * ((d : ℝ) - 1) ^ (s - 1 - k) :=
        M_closed_form ha_pos ha_lt s hs1
      have hMb : (∫ x : ℝ, x ^ (2 * s) ∂canonical d ((c : ℝ) - 1)) =
          ∑ k ∈ range s, ballot s (k + 1) * (d : ℝ) ^ (k + 1) * ((c : ℝ) - 1) ^ (s - 1 - k) :=
        M_closed_form hb_pos hb_lt s hs1
      rw [hMa, hMb, hab, mul_sum, mul_sum, ← sum_sub_distrib]
      unfold originalEven
      refine sum_congr rfl (fun k hk => ?_)
      have hklt : k < s := mem_range.mp hk
      have hpow_a : ((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (s - 1 - k) = ((d : ℝ) - 1) ^ (s - k) := by
        rw [← pow_succ']
        congr 1; omega
      have hpow_b : ((c : ℝ) - 1) * ((c : ℝ) - 1) ^ (s - 1 - k) = ((c : ℝ) - 1) ^ (s - k) := by
        rw [← pow_succ']
        congr 1; omega
      have h1_sub : ((d : ℝ) - 1) ^ (s - k) * (1 - (((c : ℝ) - 1) / ((d : ℝ) - 1)) ^ (s - k)) =
          ((d : ℝ) - 1) ^ (s - k) - ((c : ℝ) - 1) ^ (s - k) := by
        rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ ha_pos.ne')]
      have h2_sub : ((d : ℝ) - 1) / ((d : ℝ) - c) *
            (ballot s (k + 1) * (d : ℝ) ^ (k + 1) * ((d : ℝ) - 1) ^ (s - 1 - k)) -
          ((c : ℝ) - 1) / ((d : ℝ) - c) *
            (ballot s (k + 1) * (d : ℝ) ^ (k + 1) * ((c : ℝ) - 1) ^ (s - 1 - k)) =
          ballot s (k + 1) * (d : ℝ) ^ (k + 1) *
            ((((d : ℝ) - 1) ^ (s - k) - ((c : ℝ) - 1) ^ (s - k)) / ((d : ℝ) - c)) := by
        calc ((d : ℝ) - 1) / ((d : ℝ) - c) *
              (ballot s (k + 1) * (d : ℝ) ^ (k + 1) * ((d : ℝ) - 1) ^ (s - 1 - k)) -
            ((c : ℝ) - 1) / ((d : ℝ) - c) *
              (ballot s (k + 1) * (d : ℝ) ^ (k + 1) * ((c : ℝ) - 1) ^ (s - 1 - k))
            = ballot s (k + 1) * (d : ℝ) ^ (k + 1) *
                ((((d : ℝ) - 1) * ((d : ℝ) - 1) ^ (s - 1 - k) -
                  ((c : ℝ) - 1) * ((c : ℝ) - 1) ^ (s - 1 - k)) / ((d : ℝ) - c)) := by ring
          _ = ballot s (k + 1) * (d : ℝ) ^ (k + 1) *
                ((((d : ℝ) - 1) ^ (s - k) - ((c : ℝ) - 1) ^ (s - k)) / ((d : ℝ) - c)) := by
              rw [hpow_a, hpow_b]
      rw [h2_sub, ← h1_sub]
      ring
  · rw [if_neg hmod]
    dsimp only
    obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s + 1 := ⟨n / 2, by omega⟩
    rw [integral_canonical_odd ha_pos ha_lt s, integral_canonical_odd hb_pos hb_lt s,
      zero_pow (by omega)]
    ring

/-! ### Part 2b: Nonexistence of a finite nonnegative representing measure -/

private lemma canonical_measure_compl_Icc {d u R : ℝ} (hu : 0 < u) (hud : u < d)
    (hR1 : 2 * √u ≤ R) (hR2 : 2 * u < d → atomPoint d u ≤ R) :
    canonical d u (Icc (-R) R)ᶜ = 0 := by
  unfold canonical MeixnerLaw.law
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h1 : angleLaw d u (Icc (-R) R)ᶜ = 0 := by
    unfold angleLaw
    have hmeas : Measurable (angleX u) := (continuous_const.mul continuous_cos).measurable
    rw [Measure.map_apply hmeas measurableSet_Icc.compl]
    have hempty : angleX u ⁻¹' (Icc (-R) R)ᶜ = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      unfold angleX
      have hc1 : -1 ≤ cos t := neg_one_le_cos t
      have hc2 : cos t ≤ 1 := cos_le_one t
      have h2u : 0 ≤ 2 * √u := by positivity
      constructor <;> nlinarith
    rw [hempty, measure_empty]
  rw [h1, zero_add]
  by_cases hlt : 2 * u < d
  · have hap : atomPoint d u ∈ Icc (-R) R := by
      have hp : 0 ≤ atomPoint d u := by
        unfold atomPoint
        have hd : 0 < d := lt_trans hu hud
        have hdu : 0 < d - u := sub_pos.mpr hud
        positivity
      exact ⟨by linarith [hR2 hlt], hR2 hlt⟩
    have hnap : -atomPoint d u ∈ Icc (-R) R := ⟨by linarith [hap.2], by linarith [hap.1]⟩
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl,
      Measure.dirac_apply' _ measurableSet_Icc.compl,
      indicator_of_notMem (by simpa using hap),
      indicator_of_notMem (by simpa using hnap)]
    simp
  · have hm : atomMass d u = 0 := by unfold atomMass; exact if_neg hlt
    rw [hm]
    simp

private lemma tau_supported_on_Icc {τ μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure τ] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {R : ℝ} (hR : 0 < R)
    (hμ₁ : μ₁ (Icc (-R) R)ᶜ = 0)
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) τ)
    (hmom : ∀ k : ℕ, (∫ x : ℝ, x ^ (k + 1) ∂τ) + (∫ x : ℝ, x ^ (k + 1) ∂μ₂) =
      ∫ x : ℝ, x ^ (k + 1) ∂μ₁) :
    τ (Icc (-R) R)ᶜ = 0 := by
  have hcompl : (Icc (-R) R)ᶜ = ⋃ n : ℕ, {x : ℝ | R + 1 / ((n : ℝ) + 1) ≤ |x|} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hgt : R < |x| := by
        rcases hx with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have hgt : R < |x| := by linarith
      rcases lt_or_ge x 0 with hx | hx
      · left; rw [abs_of_neg hx] at hgt; linarith
      · right; rw [abs_of_nonneg hx] at hgt; linarith
  rw [hcompl]
  refine measure_iUnion_null (fun n => ?_)
  set δ : ℝ := 1 / ((n : ℝ) + 1) with hδ_def
  have hδ : 0 < δ := by positivity
  set S : Set ℝ := {x : ℝ | R + δ ≤ |x|} with hS_def
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  suffices hreal : τ.real S = 0 by
    rw [Measure.real_def] at hreal
    exact (ENNReal.toReal_eq_zero_iff (τ S)).mp hreal |>.resolve_right (measure_ne_top τ S)
  have hbound : ∀ s : ℕ, 1 ≤ s →
      (R + δ) ^ (2 * s) * τ.real S ≤ R ^ (2 * s) * μ₁.real univ := by
    intro s hs
    have h1 : (R + δ) ^ (2 * s) * τ.real S ≤ ∫ x in S, x ^ (2 * s) ∂τ := by
      have hle : ∀ x ∈ S, (R + δ) ^ (2 * s) ≤ x ^ (2 * s) := by
        intro x hx
        have hax : R + δ ≤ |x| := hx
        have hpow : (R + δ) ^ (2 * s) ≤ |x| ^ (2 * s) :=
          pow_le_pow_left₀ (by linarith) hax (2 * s)
        simpa [pow_mul, sq_abs] using hpow
      calc (R + δ) ^ (2 * s) * τ.real S
          = ∫ _ in S, (R + δ) ^ (2 * s) ∂τ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in S, x ^ (2 * s) ∂τ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top τ S))
              (hint (2 * s)).integrableOn hS_meas hle
    have h2 : ∫ x in S, x ^ (2 * s) ∂τ ≤ ∫ x, x ^ (2 * s) ∂τ :=
      setIntegral_le_integral (hint (2 * s))
        (ae_of_all _ (fun x => by
          show (0 : ℝ) ≤ x ^ (2 * s)
          rw [pow_mul]; positivity))
    have h3 : ∫ x, x ^ (2 * s) ∂τ ≤ ∫ x, x ^ (2 * s) ∂μ₁ := by
      have hmom_s := hmom (2 * s - 1)
      have heq : 2 * s - 1 + 1 = 2 * s := by omega
      rw [heq] at hmom_s
      have hnonneg : 0 ≤ ∫ x, x ^ (2 * s) ∂μ₂ :=
        integral_nonneg (fun x => by rw [pow_mul]; positivity)
      linarith
    have h4 : ∫ x, x ^ (2 * s) ∂μ₁ ≤ R ^ (2 * s) * μ₁.real univ := by
      have hrestrict : μ₁.restrict (Icc (-R) R) = μ₁ :=
        Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμ₁)
      have hle : ∀ᵐ x ∂μ₁, x ^ (2 * s) ≤ R ^ (2 * s) := by
        filter_upwards [mem_ae_iff.mpr hμ₁] with x hx
        have hax : |x| ≤ R := abs_le.mpr hx
        have hpow : |x| ^ (2 * s) ≤ R ^ (2 * s) := pow_le_pow_left₀ (abs_nonneg x) hax (2 * s)
        simpa [pow_mul, sq_abs] using hpow
      have hint_μ₁ : Integrable (fun x : ℝ => x ^ (2 * s)) μ₁ := by
        rw [← hrestrict]
        exact (continuous_pow (2 * s)).continuousOn.integrableOn_compact isCompact_Icc
      calc ∫ x, x ^ (2 * s) ∂μ₁
          ≤ ∫ _, R ^ (2 * s) ∂μ₁ := integral_mono_ae hint_μ₁ (integrable_const _) hle
        _ = R ^ (2 * s) * μ₁.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
    linarith
  have hle_zero : τ.real S ≤ 0 := by
    have hratio : 0 ≤ R / (R + δ) ∧ R / (R + δ) < 1 :=
      ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
    have htend : Tendsto (fun s : ℕ => (R / (R + δ)) ^ (2 * s) * μ₁.real univ) atTop (𝓝 0) := by
      have hpow : Tendsto (fun s : ℕ => ((R / (R + δ)) ^ 2) ^ s) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
          (by nlinarith [hratio.1, hratio.2])
      simpa [pow_mul] using hpow.mul_const (μ₁.real univ)
    refine ge_of_tendsto htend (eventually_atTop.mpr ⟨1, fun s hs => ?_⟩)
    have hpos : 0 < (R + δ) ^ (2 * s) := by positivity
    have hb := hbound s hs
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  exact le_antisymm hle_zero ENNReal.toReal_nonneg

private lemma integral_eq_of_zero_continuous {τ μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure τ] [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {R : ℝ} (hR : 0 < R)
    (hτ : τ (Icc (-R) R)ᶜ = 0)
    (hμ₁ : μ₁ (Icc (-R) R)ᶜ = 0)
    (hμ₂ : μ₂ (Icc (-R) R)ᶜ = 0)
    (hmom : ∀ k : ℕ, (∫ x : ℝ, x ^ (k + 1) ∂τ) + (∫ x : ℝ, x ^ (k + 1) ∂μ₂) =
      ∫ x : ℝ, x ^ (k + 1) ∂μ₁)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0) :
    (∫ x, f x ∂τ) + (∫ x, f x ∂μ₂) = ∫ x, f x ∂μ₁ := by
  have hint_on : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν (Icc (-R) R)ᶜ = 0 →
      ∀ g : ℝ → ℝ, Continuous g → Integrable g ν := by
    intro ν _ hν g hg
    have hres : ν.restrict (Icc (-R) R) = ν :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν)
    rw [← hres]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  have hpoly : ∀ p : Polynomial ℝ, p.eval 0 = 0 →
      (∫ x, p.eval x ∂τ) + (∫ x, p.eval x ∂μ₂) = ∫ x, p.eval x ∂μ₁ := by
    intro p hp0
    have hrew : ∀ x : ℝ, p.eval x = ∑ i ∈ p.support, p.coeff i * x ^ i := fun x => by
      rw [Polynomial.eval_eq_sum]
      rfl
    have hcoeff0 : p.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hp0]
    have hnot0 : 0 ∉ p.support := by simp [Polynomial.mem_support_iff, hcoeff0]
    simp_rw [hrew]
    rw [integral_finsetSum p.support (fun i _ => hint_on τ hτ (fun x => p.coeff i * x ^ i)
          (continuous_const.mul (continuous_pow i))),
      integral_finsetSum p.support (fun i _ => hint_on μ₂ hμ₂ (fun x => p.coeff i * x ^ i)
          (continuous_const.mul (continuous_pow i))),
      integral_finsetSum p.support (fun i _ => hint_on μ₁ hμ₁ (fun x => p.coeff i * x ^ i)
          (continuous_const.mul (continuous_pow i))),
      ← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have hi0 : i ≠ 0 := fun h => hnot0 (h ▸ hi)
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)).symm⟩
    rw [integral_const_mul, integral_const_mul, integral_const_mul, ← mul_add, hmom k]
  set K : Set ℝ := Icc (-R) R
  let fK : C(K, ℝ) := ⟨fun x => f x.1, hf.comp continuous_subtype_val⟩
  have h0K : (0 : ℝ) ∈ K := ⟨by linarith, by linarith⟩
  have hclose : ∀ ε : ℝ, 0 < ε →
      ∃ p : Polynomial ℝ, p.eval 0 = 0 ∧ ∀ x ∈ K, |p.eval x - f x| < ε := by
    intro ε hε
    have hmem : fK ∈ closure ((polynomialFunctions K : Set C(K, ℝ))) := by
      have htop : (polynomialFunctions (Icc (-R) R)).topologicalClosure = ⊤ :=
        polynomialFunctions_closure_eq_top (-R) R
      have : fK ∈ (polynomialFunctions K).topologicalClosure := by rw [htop]; trivial
      exact this
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨g, hg_mem, hg_dist⟩ := hmem (ε / 2) (half_pos hε)
    rw [SetLike.mem_coe] at hg_mem
    obtain ⟨q, -, hqg⟩ := hg_mem
    rw [← hqg] at hg_dist
    refine ⟨q - Polynomial.C (q.eval 0), by simp, fun x hx => ?_⟩
    have hdist_x : |f x - q.eval x| < ε / 2 := by
      have h1 : dist (fK (⟨x, hx⟩ : K)) ((Polynomial.toContinuousMapOnAlgHom K q) (⟨x, hx⟩ : K)) ≤
          dist fK (Polynomial.toContinuousMapOnAlgHom K q) :=
        ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : K)
      rw [Real.dist_eq] at h1
      simpa [fK] using lt_of_le_of_lt h1 hg_dist
    have hdist_0 : |f 0 - q.eval 0| < ε / 2 := by
      have h1 : dist (fK (⟨0, h0K⟩ : K)) ((Polynomial.toContinuousMapOnAlgHom K q) (⟨0, h0K⟩ : K)) ≤
          dist fK (Polynomial.toContinuousMapOnAlgHom K q) :=
        ContinuousMap.dist_apply_le_dist (⟨0, h0K⟩ : K)
      rw [Real.dist_eq] at h1
      simpa [fK] using lt_of_le_of_lt h1 hg_dist
    rw [hf0, zero_sub, abs_neg] at hdist_0
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    calc |q.eval x - q.eval 0 - f x|
        = |(q.eval x - f x) - q.eval 0| := by ring_nf
      _ ≤ |q.eval x - f x| + |q.eval 0| := abs_sub _ _
      _ = |f x - q.eval x| + |q.eval 0| := by rw [abs_sub_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hdist_x hdist_0
      _ = ε := add_halves ε
  set C : ℝ := τ.real univ + μ₂.real univ + μ₁.real univ + 1
  have hC : 0 < C := by
    have h1 : 0 ≤ τ.real univ := ENNReal.toReal_nonneg
    have h2 : 0 ≤ μ₂.real univ := ENNReal.toReal_nonneg
    have h3 : 0 ≤ μ₁.real univ := ENNReal.toReal_nonneg
    linarith
  suffices hdiff : |(∫ x, f x ∂τ) + (∫ x, f x ∂μ₂) - ∫ x, f x ∂μ₁| = 0 by
    linarith [abs_eq_zero.mp hdiff]
  refine le_antisymm ?_ (abs_nonneg _)
  refine le_of_forall_pos_le_add (fun δ hδ => ?_)
  rw [zero_add]
  obtain ⟨p, hp0, hp⟩ := hclose (δ / C) (div_pos hδ hC)
  have hbound_ν : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν Kᶜ = 0 →
      |(∫ x, f x ∂ν) - (∫ x, p.eval x ∂ν)| ≤ (δ / C) * ν.real univ := by
    intro ν _ hν
    rw [← integral_sub (hint_on ν hν f hf) (hint_on ν hν _ p.continuous)]
    calc |∫ x, (f x - p.eval x) ∂ν|
        ≤ ∫ x, |f x - p.eval x| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _, δ / C ∂ν := by
          refine integral_mono_ae ((hint_on ν hν _ (hf.sub p.continuous)).abs)
            (integrable_const _) ?_
          filter_upwards [mem_ae_iff.mpr hν] with x hx
          rw [abs_sub_comm]
          exact (hp x hx).le
      _ = (δ / C) * ν.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hτ_b := hbound_ν τ hτ
  have hμ₂_b := hbound_ν μ₂ hμ₂
  have hμ₁_b := hbound_ν μ₁ hμ₁
  have hp_eq := hpoly p hp0
  have htri : |(∫ x, f x ∂τ) + (∫ x, f x ∂μ₂) - ∫ x, f x ∂μ₁| ≤
      |(∫ x, f x ∂τ) - ∫ x, p.eval x ∂τ| +
      |(∫ x, f x ∂μ₂) - ∫ x, p.eval x ∂μ₂| +
      |(∫ x, f x ∂μ₁) - ∫ x, p.eval x ∂μ₁| := by
    have hsplit : (∫ x, f x ∂τ) + (∫ x, f x ∂μ₂) - ∫ x, f x ∂μ₁ =
        ((∫ x, f x ∂τ) - ∫ x, p.eval x ∂τ) +
        ((∫ x, f x ∂μ₂) - ∫ x, p.eval x ∂μ₂) -
        ((∫ x, f x ∂μ₁) - ∫ x, p.eval x ∂μ₁) := by linarith
    rw [hsplit]
    have h1 := abs_sub
      (((∫ x, f x ∂τ) - ∫ x, p.eval x ∂τ) + ((∫ x, f x ∂μ₂) - ∫ x, p.eval x ∂μ₂))
      ((∫ x, f x ∂μ₁) - ∫ x, p.eval x ∂μ₁)
    have h2 := abs_add_le
      ((∫ x, f x ∂τ) - ∫ x, p.eval x ∂τ)
      ((∫ x, f x ∂μ₂) - ∫ x, p.eval x ∂μ₂)
    linarith
  have hsum_le : (δ / C) * τ.real univ + (δ / C) * μ₂.real univ + (δ / C) * μ₁.real univ ≤ δ := by
    have hlt : τ.real univ + μ₂.real univ + μ₁.real univ ≤ C := by linarith
    calc (δ / C) * τ.real univ + (δ / C) * μ₂.real univ + (δ / C) * μ₁.real univ
        = (δ / C) * (τ.real univ + μ₂.real univ + μ₁.real univ) := by ring
      _ ≤ (δ / C) * C := mul_le_mul_of_nonneg_left hlt (by positivity)
      _ = δ := div_mul_cancel₀ δ hC.ne'
  linarith

private lemma density_ineq_at_mid {d c : ℕ} (hc : 3 ≤ c) (hcd : c < d) (h2b : d ≤ 2 * (c - 1)) :
    let a : ℝ := (d : ℝ) - 1
    let b : ℝ := (c : ℝ) - 1
    let x0 : ℝ := √((3 * b + 2 * (d : ℝ)) / 2)
    0 < x0 ∧ x0 < 2 * √b ∧ a * density d a x0 < b * density d b x0 := by
  intro a b x0
  have hd_ge : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hc_ge : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hcd_r : (c : ℝ) < d := by exact_mod_cast hcd
  have hb_ge : (2 : ℝ) ≤ b := by linarith
  have ha_ge : (3 : ℝ) ≤ a := by linarith
  have h2b_r : (d : ℝ) ≤ 2 * b := by
    have : (d : ℝ) ≤ 2 * ((c - 1 : ℕ) : ℝ) := by exact_mod_cast h2b
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this
    exact this
  have hx0_sq : x0 ^ 2 = (3 * b + 2 * (d : ℝ)) / 2 := sq_sqrt (by positivity)
  have hx0_pos : 0 < x0 := sqrt_pos.mpr (by positivity)
  have hx0_lt : x0 < 2 * √b := by
    have hsq : x0 ^ 2 < (2 * √b) ^ 2 := by
      rw [hx0_sq, mul_pow, sq_sqrt (by linarith)]
      linarith
    nlinarith [hx0_pos, sqrt_nonneg b]
  refine ⟨hx0_pos, hx0_lt, ?_⟩
  unfold density
  have hpi : 0 < (d : ℝ) / (2 * π) := by positivity
  suffices hrat :
      a * √(4 * a - x0 ^ 2) / ((d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2) <
      b * √(4 * b - x0 ^ 2) / ((d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2) by
    have h1 : a * ((d : ℝ) / (2 * π) * √(4 * a - x0 ^ 2) / ((d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2)) =
        (d : ℝ) / (2 * π) * (a * √(4 * a - x0 ^ 2) / ((d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2)) := by
      ring
    have h2 : b * ((d : ℝ) / (2 * π) * √(4 * b - x0 ^ 2) / ((d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2)) =
        (d : ℝ) / (2 * π) * (b * √(4 * b - x0 ^ 2) / ((d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2)) := by
      ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hrat hpi
  have hden_a : 0 < (d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2 := by
    have : (d : ℝ) - a = 1 := by ring
    rw [this, one_mul, hx0_sq]
    nlinarith
  have hden_b : 0 < (d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2 := by
    have h1 : x0 ^ 2 < 4 * b := by rw [hx0_sq]; linarith
    have hdb : 0 < (d : ℝ) - b := by linarith
    have h2 : ((d : ℝ) - b) * x0 ^ 2 < ((d : ℝ) - b) * (4 * b) :=
      mul_lt_mul_of_pos_left h1 hdb
    nlinarith [sq_nonneg ((d : ℝ) - 2 * b)]
  rw [div_lt_div_iff₀ hden_a hden_b]
  have hLHS_nn : 0 ≤ a * √(4 * a - x0 ^ 2) * ((d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2) := by
    positivity
  have hRHS_nn : 0 ≤ b * √(4 * b - x0 ^ 2) * ((d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2) := by
    positivity
  suffices hsq_lt :
      (a * √(4 * a - x0 ^ 2) * ((d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2)) ^ 2 <
      (b * √(4 * b - x0 ^ 2) * ((d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2)) ^ 2 by
    nlinarith
  have h4b : 0 ≤ 4 * b - x0 ^ 2 := by rw [hx0_sq]; linarith
  have h4a : 0 ≤ 4 * a - x0 ^ 2 := by rw [hx0_sq]; linarith
  rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt h4a, sq_sqrt h4b, hx0_sq]
  set u : ℝ := 2 * b - (d : ℝ)
  set w : ℝ := (d : ℝ) - 2 - b
  have hu_nn : 0 ≤ u := by linarith
  have hw_nn : 0 ≤ w := by
    have hnat : c + 1 ≤ d := by omega
    have : (c : ℝ) + 1 ≤ d := by exact_mod_cast hnat
    linarith
  have hd_eq : (d : ℝ) = u + 2 * w + 4 := by linarith
  have hb_eq : b = u + w + 2 := by linarith
  have ha_eq : a = u + 2 * w + 3 := by linarith
  rw [ha_eq, hb_eq, hd_eq]
  have hpoly :
      8 * ((u + w + 2) ^ 2 * (4 * (u + w + 2) - (3 * (u + w + 2) + 2 * (u + 2 * w + 4)) / 2) *
            ((u + 2 * w + 4) ^ 2 - ((u + 2 * w + 4) - (u + 2 * w + 3)) *
              ((3 * (u + w + 2) + 2 * (u + 2 * w + 4)) / 2)) ^ 2 -
          (u + 2 * w + 3) ^ 2 * (4 * (u + 2 * w + 3) - (3 * (u + w + 2) + 2 * (u + 2 * w + 4)) / 2) *
            ((u + 2 * w + 4) ^ 2 - ((u + 2 * w + 4) - (u + w + 2)) *
              ((3 * (u + w + 2) + 2 * (u + 2 * w + 4)) / 2)) ^ 2) =
      4 * u ^ 6 * w + 4 * u ^ 6 + 49 * u ^ 5 * w ^ 2 + 148 * u ^ 5 * w + 99 * u ^ 5 +
      209 * u ^ 4 * w ^ 3 + 1020 * u ^ 4 * w ^ 2 + 1565 * u ^ 4 * w + 754 * u ^ 4 +
      415 * u ^ 3 * w ^ 4 + 2786 * u ^ 3 * w ^ 3 + 6779 * u ^ 3 * w ^ 2 + 7060 * u ^ 3 * w +
      2652 * u ^ 3 + 407 * u ^ 2 * w ^ 5 + 3488 * u ^ 2 * w ^ 4 + 11695 * u ^ 2 * w ^ 3 +
      19122 * u ^ 2 * w ^ 2 + 15204 * u ^ 2 * w + 4696 * u ^ 2 + 184 * u * w ^ 6 +
      1926 * u * w ^ 5 + 8270 * u * w ^ 4 + 18608 * u * w ^ 3 + 23088 * u * w ^ 2 +
      14944 * u * w + 3936 * u + 28 * w ^ 7 + 348 * w ^ 6 + 1832 * w ^ 5 + 5288 * w ^ 4 +
      9024 * w ^ 3 + 9088 * w ^ 2 + 4992 * w + 1152 := by
    ring
  have hpos : 0 <
      4 * u ^ 6 * w + 4 * u ^ 6 + 49 * u ^ 5 * w ^ 2 + 148 * u ^ 5 * w + 99 * u ^ 5 +
      209 * u ^ 4 * w ^ 3 + 1020 * u ^ 4 * w ^ 2 + 1565 * u ^ 4 * w + 754 * u ^ 4 +
      415 * u ^ 3 * w ^ 4 + 2786 * u ^ 3 * w ^ 3 + 6779 * u ^ 3 * w ^ 2 + 7060 * u ^ 3 * w +
      2652 * u ^ 3 + 407 * u ^ 2 * w ^ 5 + 3488 * u ^ 2 * w ^ 4 + 11695 * u ^ 2 * w ^ 3 +
      19122 * u ^ 2 * w ^ 2 + 15204 * u ^ 2 * w + 4696 * u ^ 2 + 184 * u * w ^ 6 +
      1926 * u * w ^ 5 + 8270 * u * w ^ 4 + 18608 * u * w ^ 3 + 23088 * u * w ^ 2 +
      14944 * u * w + 3936 * u + 28 * w ^ 7 + 348 * w ^ 6 + 1832 * w ^ 5 + 5288 * w ^ 4 +
      9024 * w ^ 3 + 9088 * w ^ 2 + 4992 * w + 1152 := by
    positivity
  linarith

private lemma integral_canonical_eq_density_of_supp {d u l r : ℝ} (hu : 0 < u) (hud : u < d)
    (h2u : ¬ (2 * u < d)) (hl : -(2 * √u) < l) (hlr : l ≤ r) (hr : r < 2 * √u)
    {f : ℝ → ℝ} (hf : Continuous f) (hfsupp : ∀ x, x ∉ Icc l r → f x = 0)
    (hfl : f l = 0) (hfr : f r = 0) :
    ∫ x, f x ∂canonical d u = ∫ x in l..r, f x * density d u x := by
  have h2u_pos : 0 < 2 * √u := by positivity
  rw [integral_canonical hu hud hf]
  have hm : atomMass d u = 0 := by unfold atomMass; exact if_neg h2u
  rw [hm, zero_mul, add_zero]
  set t1 : ℝ := arccos (r / (2 * √u))
  set t2 : ℝ := arccos (l / (2 * √u))
  have hr_div : r / (2 * √u) < 1 := (div_lt_one h2u_pos).mpr hr
  have hl_div : -1 < l / (2 * √u) := by rw [lt_div_iff₀ h2u_pos]; linarith
  have hlr_div : l / (2 * √u) ≤ r / (2 * √u) := div_le_div_of_nonneg_right hlr h2u_pos.le
  have ht1_pos : 0 < t1 := arccos_pos.mpr hr_div
  have ht2_lt : t2 < π := arccos_lt_pi.mpr hl_div
  have ht12 : t1 ≤ t2 := arccos_le_arccos hlr_div
  have hgt1 : angleX u t1 = r := by
    unfold angleX; rw [cos_arccos (by linarith) hr_div.le]
    field_simp [h2u_pos.ne']
  have hgt2 : angleX u t2 = l := by
    unfold angleX; rw [cos_arccos hl_div.le (by linarith)]
    field_simp [h2u_pos.ne']
  have hcont_integrand : Continuous (fun t => f (angleX u t) * angleWeight d u t) :=
    (hf.comp (continuous_const.mul continuous_cos)).mul (continuous_angleWeight hu hud)
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := t1) (c := π)
    (hcont_integrand.intervalIntegrable (μ := volume) _ _)
    (hcont_integrand.intervalIntegrable (μ := volume) _ _)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (a := t1) (b := t2) (c := π)
    (hcont_integrand.intervalIntegrable (μ := volume) _ _)
    (hcont_integrand.intervalIntegrable (μ := volume) _ _)).symm
  have hzero1 : ∫ t in (0 : ℝ)..t1, f (angleX u t) * angleWeight d u t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht1_pos.le] at ht
    by_cases hteq : t = t1
    · subst hteq; rw [hgt1, hfr, zero_mul]
    · have hlt' : t < t1 := lt_of_le_of_ne ht.2 hteq
      have hgt' : r < angleX u t := by
        rw [← hgt1]; unfold angleX
        exact mul_lt_mul_of_pos_left
          (strictAntiOn_cos ⟨ht.1, le_trans ht.2 (le_trans ht12 ht2_lt.le)⟩
            ⟨ht1_pos.le, le_trans ht12 ht2_lt.le⟩ hlt') h2u_pos
      rw [hfsupp _ (fun h => not_lt.mpr h.2 hgt'), zero_mul]
  have hzero2 : ∫ t in t2..π, f (angleX u t) * angleWeight d u t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_),
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht2_lt.le] at ht
    by_cases hteq : t = t2
    · subst hteq; rw [hgt2, hfl, zero_mul]
    · have hlt' : angleX u t < l := by
        rw [← hgt2]; unfold angleX
        exact mul_lt_mul_of_pos_left
          (strictAntiOn_cos ⟨le_trans ht1_pos.le ht12, ht2_lt.le⟩
            ⟨le_trans (le_trans ht1_pos.le ht12) ht.1, ht.2⟩ (lt_of_le_of_ne ht.1 (Ne.symm hteq))) h2u_pos
      rw [hfsupp _ (fun h => not_lt.mpr h.1 hlt'), zero_mul]
  rw [hsplit1, hsplit2, hzero1, hzero2, zero_add, add_zero]
  have hdens_cont : ContinuousOn (fun x => f x * density d u x) (uIcc r l) := by
    rw [uIcc_of_ge hlr]
    refine hf.continuousOn.mul ?_
    unfold density
    refine ContinuousOn.div ?_ ?_ (fun x hx => ?_)
    · exact continuousOn_const.mul (continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_pow 2)))
    · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))
    · have hx2 : x ^ 2 < 4 * u := by
        have h1 : |x| < 2 * √u := abs_lt.mpr ⟨lt_of_lt_of_le hl hx.1, lt_of_le_of_lt hx.2 hr⟩
        have h2 : |x| ^ 2 < (2 * √u) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg x]) h1
        rw [sq_abs, mul_pow, sq_sqrt hu.le] at h2; linarith
      have hdu : 0 < d - u := sub_pos.mpr hud
      have h4 : (d - u) * x ^ 2 < (d - u) * (4 * u) := mul_lt_mul_of_pos_left hx2 hdu
      have hpos : 0 < d ^ 2 - (d - u) * x ^ 2 := by nlinarith [sq_nonneg (d - 2 * u)]
      exact hpos.ne'
  have hderiv : ∀ t ∈ uIcc t1 t2, HasDerivAt (angleX u) (-(2 * √u) * sin t) t := fun t _ => by
    unfold angleX; refine ((hasDerivAt_cos t).const_mul (2 * √u)).congr_deriv (by ring)
  have hsub := intervalIntegral.integral_comp_mul_deriv' (a := t1) (b := t2)
    (f := angleX u) (f' := fun t => -(2 * √u) * sin t) (g := fun x => f x * density d u x)
    hderiv (continuous_const.mul continuous_sin).continuousOn (by
      refine hdens_cont.mono ?_
      rw [uIcc_of_le ht12, uIcc_of_ge hlr]
      rintro x ⟨t, ht, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← hgt2]; unfold angleX
        exact mul_le_mul_of_nonneg_left
          (strictAntiOn_cos.antitoneOn ⟨le_trans ht1_pos.le ht.1, le_trans ht.2 ht2_lt.le⟩
            ⟨le_trans ht1_pos.le ht12, ht2_lt.le⟩ ht.2) h2u_pos.le
      · rw [← hgt1]; unfold angleX
        exact mul_le_mul_of_nonneg_left
          (strictAntiOn_cos.antitoneOn ⟨ht1_pos.le, le_trans ht12 ht2_lt.le⟩
            ⟨le_trans ht1_pos.le ht.1, le_trans ht.2 ht2_lt.le⟩ ht.1) h2u_pos.le)
  rw [hgt1, hgt2, intervalIntegral.integral_symm l r] at hsub
  have hpt : ∀ t ∈ uIcc t1 t2,
      f (angleX u t) * density d u (angleX u t) * (-(2 * √u) * sin t) =
        -(f (angleX u t) * angleWeight d u t) := by
    intro t ht
    rw [uIcc_of_le ht12] at ht
    rw [mul_assoc, density_mul_deriv_eq_neg_angleWeight hu hud
      (lt_of_lt_of_le ht1_pos ht.1) (lt_of_le_of_lt ht.2 ht2_lt)]
    ring
  have hint_eq := intervalIntegral.integral_congr (μ := volume) hpt
  simp only [Function.comp_apply] at hsub
  rw [hint_eq, intervalIntegral.integral_neg] at hsub
  linarith

private lemma exists_neg_test_case1 {d c : ℕ} (hc : 3 ≤ c) (hcd : c < d)
    (h2b : 2 * ((c : ℝ) - 1) < (d : ℝ)) :
    let a : ℝ := (d : ℝ) - 1
    let b : ℝ := (c : ℝ) - 1
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧
      (a / (a - b)) * (∫ x, f x ∂canonical d a) < (b / (a - b)) * (∫ x, f x ∂canonical d b) := by
  intro a b
  have hd_ge : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hc_ge : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hcd_r : (c : ℝ) < d := by exact_mod_cast hcd
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < d := by linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt : b < d := by linarith
  have hab_pos : 0 < a - b := by linarith
  have h2a_gt : (d : ℝ) < 2 * a := by linarith
  set x0 : ℝ := atomPoint d b
  have hx0_pos : 0 < x0 := by
    unfold x0 atomPoint
    have hdb : 0 < (d : ℝ) - b := sub_pos.mpr hb_lt
    positivity
  have hmass_pos : 0 < (b / (a - b)) * atomMass d b := by
    unfold atomMass
    rw [if_pos h2b]
    have hdb : 0 < (d : ℝ) - b := sub_pos.mpr hb_lt
    have hnum : 0 < (d : ℝ) - 2 * b := sub_pos.mpr h2b
    positivity
  let tent : ℕ → ℝ → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * |x - x0| / x0)
  have htent_cont : ∀ n, Continuous (tent n) := fun n => by unfold tent; fun_prop
  have htent_nn : ∀ n x, 0 ≤ tent n x := fun n x => le_max_left _ _
  have htent_le1 : ∀ n x, tent n x ≤ 1 := fun n x => by
    unfold tent
    have hnn : 0 ≤ ((n : ℝ) + 1) * |x - x0| / x0 := by positivity
    exact max_le zero_le_one (by linarith)
  have htent_zero : ∀ n, tent n 0 = 0 := fun n => by
    unfold tent
    rw [zero_sub, abs_neg, abs_of_pos hx0_pos, mul_div_cancel_right₀ _ hx0_pos.ne']
    exact max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htent_x0 : ∀ n, tent n x0 = 1 := fun n => by unfold tent; simp
  have htend_a : Tendsto (fun n => ∫ x, tent n x ∂canonical d a) atTop (𝓝 0) := by
    have heq_int : ∀ n, ∫ x, tent n x ∂canonical d a =
        ∫ t in Ioc (0 : ℝ) π, tent n (angleX a t) * angleWeight d a t := by
      intro n
      rw [integral_canonical ha_pos ha_lt (htent_cont n)]
      have hm : atomMass d a = 0 := by unfold atomMass; exact if_neg (not_lt.mpr h2a_gt.le)
      rw [hm, zero_mul, add_zero, intervalIntegral.integral_of_le pi_pos.le]
    simp_rw [heq_int]
    have hbound_int : Integrable (fun t => angleWeight d a t) (volume.restrict (Ioc (0 : ℝ) π)) :=
      (continuous_angleWeight ha_pos ha_lt).integrableOn_Ioc
    have hae_lim : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) π)),
        Tendsto (fun n => tent n (angleX a t) * angleWeight d a t) atTop (𝓝 0) := by
      have hsing : volume {t ∈ Ioc (0 : ℝ) π | angleX a t = x0} = 0 := by
        have hsub : {t ∈ Ioc (0 : ℝ) π | angleX a t = x0}.Subsingleton := by
          intro t1 ht1 t2 ht2
          have hcos : cos t1 = cos t2 := by
            have h1 : angleX a t1 = angleX a t2 := ht1.2.trans ht2.2.symm
            unfold angleX at h1
            have h2a : 2 * √a ≠ 0 := by positivity
            exact mul_left_cancel₀ h2a h1
          exact strictAntiOn_cos.injOn ⟨ht1.1.1.le, ht1.1.2⟩ ⟨ht2.1.1.le, ht2.1.2⟩ hcos
        exact hsub.measure_zero volume
      have hae_ne : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) π)), angleX a t ≠ x0 := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        have hset : {t : ℝ | ¬ (t ∈ Ioc (0 : ℝ) π → angleX a t ≠ x0)} =
            {t ∈ Ioc (0 : ℝ) π | angleX a t = x0} := by
          ext t; simp [and_assoc]
        rw [hset]
        exact hsing
      filter_upwards [hae_ne] with t ht
      have hpos : 0 < |angleX a t - x0| / x0 := div_pos (abs_pos.mpr (sub_ne_zero.mpr ht)) hx0_pos
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (|angleX a t - x0| / x0))
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hle : 1 - ((n : ℝ) + 1) * |angleX a t - x0| / x0 ≤ 0 := by
        have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
        have h1 : 1 < ((n : ℝ) + 1) * (|angleX a t - x0| / x0) := by
          have := (div_lt_iff₀ hpos).mp hN
          nlinarith
        have h2 : ((n : ℝ) + 1) * |angleX a t - x0| / x0 =
            ((n : ℝ) + 1) * (|angleX a t - x0| / x0) := by ring
        linarith
      simp [tent, max_eq_left hle]
    have hdom := tendsto_integral_of_dominated_convergence (fun t => angleWeight d a t)
      (fun n => (show Continuous (fun t => tent n (angleX a t) * angleWeight d a t) by
        exact ((htent_cont n).comp (continuous_const.mul continuous_cos)).mul
          (continuous_angleWeight ha_pos ha_lt)).aestronglyMeasurable)
      hbound_int
      (fun n => ae_of_all _ (fun t => by
        rw [Real.norm_of_nonneg (mul_nonneg (htent_nn n _) (angleWeight_nonneg ha_pos ha_lt t))]
        exact mul_le_of_le_one_left (angleWeight_nonneg ha_pos ha_lt t) (htent_le1 n _)))
      hae_lim
    simpa using hdom
  have htend_scaled : Tendsto (fun n => (a / (a - b)) * ∫ x, tent n x ∂canonical d a) atTop (𝓝 0) := by
    simpa using htend_a.const_mul (a / (a - b))
  have hev := (tendsto_order.mp htend_scaled).2 ((b / (a - b)) * atomMass d b) hmass_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨tent N, htent_cont N, htent_zero N, htent_nn N, ?_⟩
  have hlt1 : (a / (a - b)) * ∫ x, tent N x ∂canonical d a < (b / (a - b)) * atomMass d b := hN N le_rfl
  have hge2 : (b / (a - b)) * atomMass d b ≤ (b / (a - b)) * ∫ x, tent N x ∂canonical d b := by
    rw [integral_canonical hb_pos hb_lt (htent_cont N), htent_x0 N]
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..π, tent N (angleX b t) * angleWeight d b t :=
      intervalIntegral.integral_nonneg pi_pos.le (fun t _ =>
        mul_nonneg (htent_nn N _) (angleWeight_nonneg hb_pos hb_lt t))
    have hmass_nn : 0 ≤ atomMass d b := by
      unfold atomMass; rw [if_pos h2b]
      have hdb : 0 < (d : ℝ) - b := sub_pos.mpr hb_lt
      have hnum : 0 < (d : ℝ) - 2 * b := sub_pos.mpr h2b
      positivity
    have hneg_nn : 0 ≤ tent N (-x0) := htent_nn N (-x0)
    nlinarith [div_nonneg hb_pos.le hab_pos.le]
  linarith

private lemma exists_neg_test_case2 {d c : ℕ} (hc : 3 ≤ c) (hcd : c < d)
    (h2b : ¬ (2 * ((c : ℝ) - 1) < (d : ℝ))) :
    let a : ℝ := (d : ℝ) - 1
    let b : ℝ := (c : ℝ) - 1
    ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧
      (a / (a - b)) * (∫ x, f x ∂canonical d a) < (b / (a - b)) * (∫ x, f x ∂canonical d b) := by
  intro a b
  have hd_ge : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hc_ge : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hcd_r : (c : ℝ) < d := by exact_mod_cast hcd
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < d := by linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt : b < d := by linarith
  have hab_pos : 0 < a - b := by linarith
  have h2a_gt : (d : ℝ) < 2 * a := by linarith
  have h2b_nat : d ≤ 2 * (c - 1) := by
    have hle : (d : ℝ) ≤ 2 * b := not_lt.mp h2b
    have hcast : (d : ℝ) ≤ ((2 * (c - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
      exact hle
    exact_mod_cast hcast
  obtain ⟨hx0_pos, hx0_lt, hdens_lt⟩ := density_ineq_at_mid hc hcd h2b_nat
  set x0 : ℝ := √((3 * b + 2 * (d : ℝ)) / 2)
  have hcont_g : ContinuousAt (fun x => a * density d a x - b * density d b x) x0 := by
    have hda : (d : ℝ) ^ 2 - ((d : ℝ) - a) * x0 ^ 2 ≠ 0 := by
      have h1 : x0 ^ 2 < 4 * a := by
        have : x0 ^ 2 < (2 * √b) ^ 2 := sq_lt_sq' (by linarith) hx0_lt
        rw [mul_pow, sq_sqrt hb_pos.le] at this; linarith
      have : (d : ℝ) - a = 1 := by ring
      rw [this, one_mul]
      have hpos : 0 < (d : ℝ) ^ 2 - x0 ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 2 * a)]
      exact hpos.ne'
    have hdb : (d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2 ≠ 0 := by
      have h1 : x0 ^ 2 < 4 * b := by
        have : x0 ^ 2 < (2 * √b) ^ 2 := sq_lt_sq' (by linarith) hx0_lt
        rw [mul_pow, sq_sqrt hb_pos.le] at this; linarith
      have hpos : 0 < (d : ℝ) - b := sub_pos.mpr hb_lt
      have h2 : ((d : ℝ) - b) * x0 ^ 2 < ((d : ℝ) - b) * (4 * b) := mul_lt_mul_of_pos_left h1 hpos
      have hpos' : 0 < (d : ℝ) ^ 2 - ((d : ℝ) - b) * x0 ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 2 * b)]
      exact hpos'.ne'
    unfold density
    refine ContinuousAt.sub ?_ ?_
    · exact continuousAt_const.mul (ContinuousAt.div
        (continuousAt_const.mul (continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub (continuousAt_id.pow 2))))
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) hda)
    · exact continuousAt_const.mul (ContinuousAt.div
        (continuousAt_const.mul (continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub (continuousAt_id.pow 2))))
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) hdb)
  have hneg_ev : ∀ᶠ x in 𝓝 x0, a * density d a x - b * density d b x < 0 :=
    hcont_g.eventually (gt_mem_nhds (sub_neg.mpr hdens_lt))
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.mp hneg_ev
  set δ : ℝ := min (min (δ1 / 2) (x0 / 2)) ((2 * √b - x0) / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ1_pos) (half_pos hx0_pos)) (half_pos (sub_pos.mpr hx0_lt))
  have hδ_le1 : δ ≤ δ1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le2 : δ ≤ x0 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le3 : δ ≤ (2 * √b - x0) / 2 := min_le_right _ _
  set l : ℝ := x0 - δ
  set r : ℝ := x0 + δ
  have hl_pos : 0 < l := by linarith
  have hr_lt : r < 2 * √b := by linarith
  have hlr : l ≤ r := by linarith
  have hr_a : r < 2 * √a := lt_of_lt_of_le hr_lt (by linarith [sqrt_le_sqrt (show b ≤ a by linarith)])
  have hneg_on : ∀ x ∈ Icc l r, a * density d a x - b * density d b x < 0 := by
    intro x hx
    apply hδ1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  let f : ℝ → ℝ := fun x => max 0 (1 - |x - x0| / δ)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_nn : ∀ x, 0 ≤ f x := fun x => le_max_left _ _
  have hf_zero : f 0 = 0 := by
    unfold f
    rw [zero_sub, abs_neg, abs_of_pos hx0_pos]
    exact max_eq_left (by rw [sub_nonpos, one_le_div hδ_pos]; linarith)
  have hf_l : f l = 0 := by
    unfold f
    rw [show l - x0 = -δ by ring, abs_neg, abs_of_pos hδ_pos, div_self hδ_pos.ne']
    simp
  have hf_r : f r = 0 := by
    unfold f
    rw [show r - x0 = δ by ring, abs_of_pos hδ_pos, div_self hδ_pos.ne']
    simp
  have hf_supp : ∀ x, x ∉ Icc l r → f x = 0 := by
    intro x hx
    unfold f
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    have hge : δ ≤ |x - x0| := by
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact max_eq_left (by rw [sub_nonpos, one_le_div hδ_pos]; exact hge)
  refine ⟨f, hf_cont, hf_zero, hf_nn, ?_⟩
  rw [integral_canonical_eq_density_of_supp ha_pos ha_lt (not_lt.mpr h2a_gt.le)
        (by linarith [sqrt_nonneg a]) hlr hr_a hf_cont hf_supp hf_l hf_r,
      integral_canonical_eq_density_of_supp hb_pos hb_lt h2b
        (by linarith [sqrt_nonneg b]) hlr hr_lt hf_cont hf_supp hf_l hf_r]
  have hcont_dens : ∀ u : ℝ, 0 < u → u < d → r < 2 * √u → ContinuousOn (density d u) (Icc l r) := by
    intro u hu hud hr_u
    unfold density
    refine ContinuousOn.div ?_ ?_ (fun x hx => ?_)
    · exact continuousOn_const.mul (continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_pow 2)))
    · exact continuousOn_const.sub (continuousOn_const.mul (continuousOn_pow 2))
    · have hx2 : x ^ 2 < 4 * u := by
        have h1 : |x| < 2 * √u := abs_lt.mpr ⟨by linarith [hx.1, sqrt_nonneg u], lt_of_le_of_lt hx.2 hr_u⟩
        have h2 : |x| ^ 2 < (2 * √u) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg x]) h1
        rw [sq_abs, mul_pow, sq_sqrt hu.le] at h2; linarith
      have hdu : 0 < (d : ℝ) - u := sub_pos.mpr hud
      have h4 : ((d : ℝ) - u) * x ^ 2 < ((d : ℝ) - u) * (4 * u) := mul_lt_mul_of_pos_left hx2 hdu
      have hpos : 0 < (d : ℝ) ^ 2 - ((d : ℝ) - u) * x ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 2 * u)]
      exact hpos.ne'
  have hca : ContinuousOn (fun x => f x * density d a x) (Icc l r) :=
    hf_cont.continuousOn.mul (hcont_dens a ha_pos ha_lt hr_a)
  have hcb : ContinuousOn (fun x => f x * density d b x) (Icc l r) :=
    hf_cont.continuousOn.mul (hcont_dens b hb_pos hb_lt hr_lt)
  have hpos : 0 < ∫ x in l..r, f x * (b * density d b x - a * density d a x) := by
    have hcont_pos : ContinuousOn (fun x => f x * (b * density d b x - a * density d a x)) (Icc l r) :=
      hf_cont.continuousOn.mul
        ((continuousOn_const.mul (hcont_dens b hb_pos hb_lt hr_lt)).sub
          (continuousOn_const.mul (hcont_dens a ha_pos ha_lt hr_a)))
    refine intervalIntegral.integral_pos (by linarith : l < r) hcont_pos
      (fun x hx => mul_nonneg (hf_nn x) (by linarith [hneg_on x ⟨hx.1.le, hx.2⟩]))
      ⟨x0, ⟨by linarith, by linarith⟩, ?_⟩
    have hfx0 : f x0 = 1 := by unfold f; simp
    rw [hfx0, one_mul]
    linarith
  have hcomb : (b / (a - b)) * (∫ x in l..r, f x * density d b x) -
      (a / (a - b)) * (∫ x in l..r, f x * density d a x) =
      (1 / (a - b)) * ∫ x in l..r, f x * (b * density d b x - a * density d a x) := by
    have hia : IntervalIntegrable (fun x => f x * density d a x) volume l r :=
      (uIcc_of_le hlr ▸ hca).intervalIntegrable
    have hib : IntervalIntegrable (fun x => f x * density d b x) volume l r :=
      (uIcc_of_le hlr ▸ hcb).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hib.const_mul _) (hia.const_mul _),
      ← intervalIntegral.integral_const_mul]
    congr 1; ext x; ring
  have hgt : 0 < (1 / (a - b)) * ∫ x in l..r, f x * (b * density d b x - a * density d a x) :=
    mul_pos (by positivity) hpos
  linarith

private lemma no_nonneg_measure {d c : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    ¬ ∃ τ : Measure ℝ, IsFiniteMeasure τ ∧
      (∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) τ) ∧
      (∀ k : ℕ, (∫ x : ℝ, x ^ (k + 1) ∂τ) = postedMoment d c (k + 1)) := by
  rintro ⟨τ, hτ_fin, hτ_int, hτ_mom⟩
  have := hτ_fin
  set a : ℝ := (d : ℝ) - 1
  set b : ℝ := (c : ℝ) - 1
  have hd_ge : (4 : ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
  have hc_ge : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hcd_r : (c : ℝ) < d := by exact_mod_cast hcd
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < d := by linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt : b < d := by linarith
  have hab_pos : 0 < a - b := by linarith
  have h2a_gt : (d : ℝ) < 2 * a := by linarith
  have := isFiniteMeasure_canonical ha_pos ha_lt
  have := isFiniteMeasure_canonical hb_pos hb_lt
  set μ₁ : Measure ℝ := ENNReal.ofReal (a / (a - b)) • canonical d a
  set μ₂ : Measure ℝ := ENNReal.ofReal (b / (a - b)) • canonical d b
  have : IsFiniteMeasure μ₁ := ⟨by
    simp only [μ₁, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure μ₂ := ⟨by
    simp only [μ₂, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hmom_eq : ∀ k : ℕ,
      (∫ x : ℝ, x ^ (k + 1) ∂τ) + (∫ x : ℝ, x ^ (k + 1) ∂μ₂) =
        ∫ x : ℝ, x ^ (k + 1) ∂μ₁ := by
    intro k
    rw [hτ_mom k, ← inverseMoment_eq_postedMoment hc hcd (k + 1)]
    unfold inverseMoment
    have h0p : (0 : ℝ) ^ (k + 1) = 0 := zero_pow (Nat.succ_ne_zero k)
    rw [h0p, sub_zero]
    simp only [μ₁, μ₂, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg ha_pos.le hab_pos.le),
      ENNReal.toReal_ofReal (div_nonneg hb_pos.le hab_pos.le)]
    ring
  set R : ℝ := max (2 * √a) (atomPoint d b) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ 2 * √a := by positivity
    linarith [le_max_left (2 * √a) (atomPoint d b)]
  have hμ₁_supp : μ₁ (Icc (-R) R)ᶜ = 0 := by
    simp only [μ₁, Measure.smul_apply, smul_eq_mul]
    rw [canonical_measure_compl_Icc ha_pos ha_lt
      (by linarith [le_max_left (2 * √a) (atomPoint d b)])
      (fun h => by linarith), mul_zero]
  have hμ₂_supp : μ₂ (Icc (-R) R)ᶜ = 0 := by
    simp only [μ₂, Measure.smul_apply, smul_eq_mul]
    have hsqrt_le : √b ≤ √a := sqrt_le_sqrt (by linarith)
    rw [canonical_measure_compl_Icc hb_pos hb_lt
      (by linarith [le_max_left (2 * √a) (atomPoint d b)])
      (fun _ => by linarith [le_max_right (2 * √a) (atomPoint d b)]), mul_zero]
  have hτ_supp : τ (Icc (-R) R)ᶜ = 0 :=
    tau_supported_on_Icc hR_pos hμ₁_supp hτ_int hmom_eq
  obtain ⟨f, hf_cont, hf_zero, hf_nn, hlt⟩ :
      ∃ f : ℝ → ℝ, Continuous f ∧ f 0 = 0 ∧ (∀ x, 0 ≤ f x) ∧
        (a / (a - b)) * (∫ x, f x ∂canonical d a) < (b / (a - b)) * (∫ x, f x ∂canonical d b) := by
    by_cases h2b : 2 * b < (d : ℝ)
    · exact exists_neg_test_case1 hc hcd h2b
    · exact exists_neg_test_case2 hc hcd h2b
  have heq := integral_eq_of_zero_continuous hR_pos hτ_supp hμ₁_supp hμ₂_supp hmom_eq hf_cont hf_zero
  have hτ_nn : 0 ≤ ∫ x, f x ∂τ := integral_nonneg hf_nn
  have hμ₁_eq : ∫ x, f x ∂μ₁ = (a / (a - b)) * ∫ x, f x ∂canonical d a := by
    simp [μ₁, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg ha_pos.le hab_pos.le)]
  have hμ₂_eq : ∫ x, f x ∂μ₂ = (b / (a - b)) * ∫ x, f x ∂canonical d b := by
    simp [μ₂, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg hb_pos.le hab_pos.le)]
  linarith

end Mo258216Proof

theorem OMA.solution : type_of% @OMA.S_mo_258216.main := by
  refine ⟨fun d u hu hud => ⟨Mo258216Proof.canonical_real_univ hu hud,
    fun l r hl hlr hr => Mo258216Proof.angleLaw_real_Icc hu hud hl hlr hr⟩,
    fun d c hc hcd => ⟨fun n => Mo258216Proof.inverseMoment_eq_postedMoment hc hcd n,
      Mo258216Proof.no_nonneg_measure hc hcd⟩⟩
