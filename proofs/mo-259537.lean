import OMAStatements.S_mo_259537
import Mathlib

open Function MeasureTheory Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_259537

private noncomputable def circleWeight (x : ℝ) : ℝ :=
  1 + Real.sqrt ‖(x : AddCircle (1 : ℝ))‖

private abbrev cuspInterval : Set ℝ := Ioo 0 (1 / 4)

private noncomputable def slope (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ)

private theorem weight_continuous : Continuous circleWeight :=
  continuous_const.add
    (Real.continuous_sqrt.comp (AddCircle.continuous_mk' (1 : ℝ)).norm)

private theorem weight_one_le (x : ℝ) : 1 ≤ circleWeight x :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem weight_pos (x : ℝ) : 0 < circleWeight x :=
  zero_lt_one.trans_le (weight_one_le x)

private theorem weight_eq_on_cusp {x : ℝ} (hx : x ∈ cuspInterval) :
    circleWeight x = 1 + Real.sqrt x := by
  have hnorm : ‖(x : AddCircle (1 : ℝ))‖ = |x| :=
    (AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero).2 (by
      rw [abs_of_pos hx.1, abs_one]
      linarith [hx.2])
  simp [circleWeight, hnorm, abs_of_pos hx.1]

-- Each periodized test is locally a single translate of the original test.
private theorem smooth_periodization {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ cuspInterval) :
    ∃ eta : ℝ → ℝ, ContDiff ℝ ∞ eta ∧ Periodic eta 1 ∧ EqOn eta f (Ioo 0 1) := by
  let eta : ℝ → ℝ := fun x => ∑' n : ℤ, f (x + (n : ℝ))
  have value {x : ℝ} {n : ℤ} (hlo : -(3 / 4) < x + (n : ℝ))
      (hhi : x + (n : ℝ) < 1) : eta x = f (x + (n : ℝ)) := by
    apply tsum_eq_single n
    intro m hm
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := hs hmem
    rcases lt_or_gt_of_ne hm with hmn | hnm
    · have hshift : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
      linarith [h.1]
    · have hshift : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
      linarith [h.2]
  refine ⟨eta, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro x
    let n : ℤ := -⌊x + 1 / 4⌋
    have hc : x + (n : ℝ) ∈ Ioo (-(3 / 4) : ℝ) 1 := by
      have hlo := Int.floor_le (x + 1 / 4)
      have hhi := Int.lt_floor_add_one (x + 1 / 4)
      dsimp [n]
      push_cast
      constructor <;> linarith
    have hlocal : eta =ᶠ[𝓝 x] fun y => f (y + (n : ℝ)) := by
      have hpre : IsOpen ((fun y : ℝ => y + (n : ℝ)) ⁻¹' Ioo (-(3 / 4) : ℝ) 1) :=
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
      filter_upwards [hpre.mem_nhds hc] with y hy
      exact value hy.1 hy.2
    exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq hlocal
  · intro x
    change (∑' n : ℤ, f (x + 1 + (n : ℝ))) = ∑' n : ℤ, f (x + (n : ℝ))
    calc
      _ = ∑' n : ℤ, f (x + ((n + 1 : ℤ) : ℝ)) := by
        apply tsum_congr
        intro n
        push_cast
        ring_nf
      _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => f (x + (n : ℝ)))
  · intro x hx
    have hlo : -(3 / 4 : ℝ) < x + ((0 : ℤ) : ℝ) := by
      push_cast
      linarith [hx.1]
    simpa using value (n := 0) hlo (by simpa using hx.2)

private theorem slope_integrable : IntegrableOn slope cuspInterval :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 4)).2
    (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul (1 / 2 : ℝ)

private theorem integrate_weight_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ cuspInterval) :
    (∫ x in cuspInterval, circleWeight x * deriv f x) =
      -(∫ x in cuspInterval, f x * slope x) := by
  have hab : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h0 : f 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl 0 (hs h).1)
  have h1 : f (1 / 4) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).2)
  have hs' : IntervalIntegrable slope volume 0 (1 / 4) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 slope_integrable
  have hd : ∀ x ∈ cuspInterval, HasDerivAt (fun y => 1 + Real.sqrt y) (slope x) x := by
    intro x hx
    simpa only [slope, ← Real.sqrt_eq_rpow, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] using
      (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.1.ne')).const_add 1
  have hf' : ∀ x, HasDerivAt f (deriv f x) x :=
    fun x => (hf.differentiable (by simp) x).hasDerivAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x => 1 + Real.sqrt x) (v := f) (a := 0) (b := 1 / 4)
    (continuous_const.add Real.continuous_sqrt).continuousOn hf.continuous.continuousOn
    (by simpa only [min_eq_left hab, max_eq_right hab] using hd)
    (fun x _ => hf' x)
    hs' ((hf.continuous_deriv (by simp)).intervalIntegrable _ _)
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    h0, h1, mul_zero, sub_self, zero_sub] at hparts
  calc
    _ = ∫ x in cuspInterval, (1 + Real.sqrt x) * deriv f x :=
      setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [weight_eq_on_cusp hx])
    _ = _ := by simpa only [mul_comm (slope _)] using hparts

private theorem density_memLp {μ : Measure ℝ} {delta : ℝ → ℝ}
    (hδ : MemLp delta 2 (μ.withDensity fun x => ENNReal.ofReal ((circleWeight x)⁻¹))) :
    MemLp (fun x => delta x / circleWeight x) 2 μ := by
  let D : ℝ → ℝ := fun x => delta x / circleWeight x
  let ρ : ℝ → ENNReal := fun x => ENNReal.ofReal ((circleWeight x)⁻¹)
  have hcont : Continuous (fun x => (circleWeight x)⁻¹) :=
    weight_continuous.inv₀ (fun x => (weight_pos x).ne')
  have hρ : Measurable ρ := hcont.measurable.ennreal_ofReal
  have hac : μ ≪ μ.withDensity ρ :=
    withDensity_absolutelyContinuous' hρ.aemeasurable <| ae_of_all _ fun x =>
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (weight_pos x))).ne'
  have hD : AEStronglyMeasurable D μ := by
    simpa only [D, Pi.div_def] using
      (hδ.aestronglyMeasurable.mono_ac hac).div₀ weight_continuous.aestronglyMeasurable
  have hscaled : Integrable (fun x => delta x ^ 2 * (circleWeight x)⁻¹) μ := by
    have h := (integrable_withDensity_iff hρ (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)).1 hδ.integrable_sq
    simpa only [ρ, ENNReal.toReal_ofReal (inv_nonneg.mpr (weight_pos _).le)] using h
  refine (memLp_two_iff_integrable_sq hD).2 (hscaled.mono (hD.pow 2) ?_)
  filter_upwards with x
  have hww : circleWeight x ≤ circleWeight x ^ 2 := by
    nlinarith [weight_one_le x, sq_nonneg (circleWeight x - 1)]
  calc
    ‖D x ^ 2‖ = delta x ^ 2 / circleWeight x ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact div_pow _ _ _
    _ ≤ delta x ^ 2 / circleWeight x :=
      div_le_div_of_nonneg_left (sq_nonneg _) (weight_pos x) hww
    _ = ‖delta x ^ 2 * (circleWeight x)⁻¹‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (weight_pos x).le)),
        div_eq_mul_inv]

private theorem slope_sq_not_integrable :
    ¬ IntegrableOn (fun x => slope x ^ 2) cuspInterval := by
  intro h
  have hp : IntegrableOn (fun x => (1 / 4 : ℝ) * x ^ (-1 : ℝ)) cuspInterval := by
    refine (integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioo).1 h
    rw [slope, mul_pow, pow_two (x ^ (-(1 / 2) : ℝ)), ← Real.rpow_add hx.1]
    norm_num
  have hpow : IntegrableOn (fun x => x ^ (-1 : ℝ)) cuspInterval := by
    change Integrable (fun x => x ^ (-1 : ℝ)) (volume.restrict cuspInterval)
    simpa only [← mul_assoc, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_mul] using
      hp.const_mul (4 : ℝ)
  have hlt :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 4)).1 hpow
  exact (lt_irrefl _ hlt)

private theorem adjoint_impossible {delta : ℝ → ℝ}
    (hδ : MemLp delta 2 ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity
      fun x => ENNReal.ofReal ((circleWeight x)⁻¹)))
    (hadj : ∀ eta : ℝ → ℝ, ContDiff ℝ ∞ eta → Periodic eta 1 →
      (∫ x in Ioo (0 : ℝ) 1, circleWeight x * deriv eta x) =
        ∫ x in Ioo (0 : ℝ) 1, eta x * (delta x / circleWeight x)) : False := by
  let D : ℝ → ℝ := fun x => delta x / circleWeight x
  have hsubset : cuspInterval ⊆ Ioo (0 : ℝ) 1 :=
    Ioo_subset_Ioo le_rfl (by norm_num)
  have hL2 : MemLp D 2 (volume.restrict cuspInterval) :=
    (density_memLp hδ).mono_measure (Measure.restrict_mono_set volume hsubset)
  let _ : IsFiniteMeasure (volume.restrict cuspInterval) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hD : IntegrableOn D cuspInterval := hL2.integrable (by norm_num)
  have hzero : ∀ᵐ x ∂volume, x ∈ cuspInterval → D x + slope x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hD.add slope_integrable).locallyIntegrableOn
    intro f hf hcompact hs
    obtain ⟨eta, heta, hperiod, hagree⟩ := smooth_periodization hf hs
    have hderiv : EqOn (deriv eta) (deriv f) (Ioo 0 1) := by
      intro x hx
      have hlocal : eta =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hagree hy
      exact hlocal.deriv_eq
    have hf_zero {x : ℝ} (hx : x ∉ cuspInterval) : f x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
    have hpair : (∫ x in cuspInterval, circleWeight x * deriv f x) =
        ∫ x in cuspInterval, f x * D x := by
      calc
        _ = ∫ x in Ioo (0 : ℝ) 1, circleWeight x * deriv f x := by
          symm
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsubset
          intro x hx
          have hz : deriv f x = 0 :=
            notMem_support.mp (fun h => hx.2 (hs (support_deriv_subset h)))
          rw [hz, mul_zero]
        _ = ∫ x in Ioo (0 : ℝ) 1, circleWeight x * deriv eta x :=
          setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [hderiv hx])
        _ = ∫ x in Ioo (0 : ℝ) 1, eta x * D x := hadj eta heta hperiod
        _ = ∫ x in Ioo (0 : ℝ) 1, f x * D x :=
          setIntegral_congr_fun measurableSet_Ioo (fun x hx => by rw [hagree hx])
        _ = _ :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsubset
            (fun x hx => by rw [hf_zero hx.2, zero_mul])
    have hDf := hD.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hf.continuous hcompact
    have hsf := slope_integrable.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hf.continuous hcompact
    calc
      _ = ∫ x in cuspInterval, f x • (D x + slope x) := by
        rw [← setIntegral_univ]
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
          (subset_univ _) (fun x hx => by rw [hf_zero hx.2, zero_smul])
      _ = (∫ x in cuspInterval, f x * D x) + ∫ x in cuspInterval, f x * slope x := by
        simp only [smul_eq_mul, mul_add]
        exact integral_add hDf hsf
      _ = 0 := by rw [← hpair, integrate_weight_deriv hf hs, neg_add_cancel]
  have heq : D =ᵐ[volume.restrict cuspInterval] fun x => -slope x := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hzero] with x hx hxmem
    linarith [hx hxmem]
  apply slope_sq_not_integrable
  apply hL2.integrable_sq.congr
  filter_upwards [heq] with x hx
  rw [hx, neg_sq]

end OMA.S_mo_259537

open OMA.S_mo_259537 in
theorem OMA.solution : type_of% @OMA.S_mo_259537.main := by
  change Continuous (fun x => (circleWeight x ^ 2)⁻¹) ∧
    Periodic (fun x => (circleWeight x ^ 2)⁻¹) 1 ∧
    (∀ x, 0 < (circleWeight x ^ 2)⁻¹) ∧ _
  refine ⟨(weight_continuous.pow 2).inv₀ (fun x => pow_ne_zero _ (weight_pos x).ne'),
    ?_, fun x => inv_pos.mpr (pow_pos (weight_pos x) _), ?_⟩
  · intro x
    simp only [circleWeight, AddCircle.coe_add_period]
  · rintro ⟨delta, hδ, hadj⟩
    exact adjoint_impossible hδ hadj
