import OMAStatements.S_mo_389436
open Filter MeasureTheory Set Topology
open Metric (ball closedBall sphere mem_ball mem_closedBall mem_sphere isOpen_ball isClosed_closedBall isClosed_sphere ball_subset_ball ball_subset_closedBall closedBall_subset_ball closedBall_subset_closedBall ball_union_sphere ball_mem_nhds isBounded_ball measure_ball_pos thickening cthickening mem_thickening_iff isOpen_thickening)
open ENNReal (ofReal ofReal_le_ofReal ofReal_le_ofReal_iff ofReal_mul ofReal_add ofReal_toReal ofReal_ne_top ofReal_lt_top ofReal_pos ofReal_zero ofReal_one ofReal_ofNat ofReal_pow ofReal_div_of_pos ofReal_natCast ofReal_eq_coe_nnreal ofReal_rpow_of_nonneg toReal_nonneg toReal_mul toReal_add toReal_mono toReal_pos toReal_ofReal toReal_natCast toReal_one toReal_inv toReal_ofNat toReal_eq_zero_iff mul_ne_top add_ne_top add_lt_top mul_lt_top pow_ne_top natCast_ne_top natCast_lt_top one_ne_top ofNat_ne_top div_le_div_right div_le_iff_le_mul div_lt_iff div_mul_cancel mul_div_mul_left coe_ne_top coe_ne_zero continuous_ofReal exists_inv_nat_lt tendsto_nhds_zero tsum_le_tsum tsum_geometric inv_lt_top smul_def)
open Real (norm_eq_abs dist_eq rpow_pos_of_pos rpow_nonneg rpow_le_rpow rpow_add rpow_mul rpow_natCast rpow_zero rpow_one rpow_sub volume_Ioo)
open MeasureTheory.Measure (restrict_apply_univ restrict_restrict restrict_smul restrict_eq_zero map_apply addHaar_ball_of_pos addHaar_preimage_smul addHaar_submodule measurePreserving_sub_left)
open Finset (sum_le_sum sum_add_distrib sum_const sum_congr sum_eq_single mul_sum)
open Function (notMem_support)
open VectorMeasure (variation_neg variation_smul variation_map_le)
open ContinuousLinearMap (lsmul lsmul_apply precompL opNorm_le_bound)
open Nat (cast_nonneg cast_pos cast_ne_zero cast_le le_ceil)
open InnerProductSpace (toDual)
open Eventually (of_forall)
open EuclideanSpace (single proj)
open PiLp (norm_single inner_apply neg_apply)
open scoped ENNReal NNReal BigOperators
namespace MO389436
open OMA.S_mo_389436
variable {n : ℕ}
noncomputable def l0 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : SignedMeasure (Space n) := Du.mapRange (proj (𝕜 := ℝ) (ι := Fin n) i).toAddMonoidHom (proj (𝕜 := ℝ) (ι := Fin n) i).continuous
lemma l1 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) (s : Set (Space n)) : l0 Du i s = (Du s) i := by
  exact VectorMeasure.mapRange_apply Du _
lemma l2 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) (s : Set (Space n)) : ‖l0 Du i s‖ₑ ≤ Du.variation s := by
  rw [l1]
  have h1 : ‖(Du s) i‖ₑ ≤ ‖Du s‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ofReal_le_ofReal (PiLp.norm_apply_le (Du s) i)
  exact h1.trans (Du.enorm_measure_le_variation s)
lemma l3 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : (l0 Du i).variation ≤ Du.variation := by
  refine VectorMeasure.variation_le_of_forall_enorm_le ?_
  intro t _
  exact l2 Du i t
noncomputable def l4 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : Measure (Space n) := (l0 Du i).toJordanDecomposition.posPart
noncomputable def l5 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : Measure (Space n) := (l0 Du i).toJordanDecomposition.negPart
lemma l6 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : l4 Du i ≤ Du.variation := by
  have h1 : l4 Du i ≤ (l0 Du i).totalVariation := by
    intro s
    simp only [l4, SignedMeasure.totalVariation, Measure.add_apply]
    exact le_self_add
  rw [SignedMeasure.totalVariation_eq_variation] at h1
  exact h1.trans (l3 Du i)
lemma l7 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : l5 Du i ≤ Du.variation := by
  have h1 : l5 Du i ≤ (l0 Du i).totalVariation := by
    intro s
    simp only [l5, SignedMeasure.totalVariation, Measure.add_apply]
    exact le_add_self
  rw [SignedMeasure.totalVariation_eq_variation] at h1
  exact h1.trans (l3 Du i)
lemma l8 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : l4 Du i ≪ Du.variation := Measure.absolutelyContinuous_of_le (l6 Du i)
lemma l9 (Du : VectorMeasure (Space n) (Space n)) (i : Fin n) : l5 Du i ≪ Du.variation := Measure.absolutelyContinuous_of_le (l7 Du i)
lemma l10 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] (i : Fin n) : IsFiniteMeasure (l4 Du i) := isFiniteMeasure_of_le Du.variation (l6 Du i)
lemma l11 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] (i : Fin n) : IsFiniteMeasure (l5 Du i) := isFiniteMeasure_of_le Du.variation (l7 Du i)
noncomputable def l12 (Du : VectorMeasure (Space n) (Space n)) (x : Space n) : Space n := (EuclideanSpace.equiv (Fin n) ℝ).symm fun i =>
    ((l4 Du i).rnDeriv Du.variation x).toReal -
      ((l5 Du i).rnDeriv Du.variation x).toReal
lemma l13 (Du : VectorMeasure (Space n) (Space n)) (x : Space n) (i : Fin n) : l12 Du x i = ((l4 Du i).rnDeriv Du.variation x).toReal -
        ((l5 Du i).rnDeriv Du.variation x).toReal := by
  simp [l12]
lemma l14 (Du : VectorMeasure (Space n) (Space n)) : Measurable (l12 Du) := by
  unfold l12
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  exact ((Measure.measurable_rnDeriv _ _).ennreal_toReal).sub ((Measure.measurable_rnDeriv _ _).ennreal_toReal)
lemma l15 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] (i : Fin n) : ∀ᵐ x ∂Du.variation, (l4 Du i).rnDeriv Du.variation x ≤ 1 := by
  have := l10 Du i
  exact Measure.rnDeriv_le_one_of_le (l6 Du i)
lemma l16 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] (i : Fin n) : ∀ᵐ x ∂Du.variation, (l5 Du i).rnDeriv Du.variation x ≤ 1 := by
  have := l11 Du i
  exact Measure.rnDeriv_le_one_of_le (l7 Du i)
lemma l17 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] (i : Fin n) {s : Set (Space n)} (hs : MeasurableSet s) : (Du s) i = ∫ x in s, l12 Du x i ∂Du.variation := by
  have := l10 Du i
  have := l11 Du i
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite (l4 Du i) Du.variation
  have := Measure.haveLebesgueDecomposition_of_sigmaFinite (l5 Du i) Du.variation
  have hJD := (l0 Du i).toSignedMeasure_toJordanDecomposition
  have happly : (Du s) i = ((l4 Du i) s).toReal - ((l5 Du i) s).toReal := by
    rw [← l1, ← hJD]
    simp [JordanDecomposition.toSignedMeasure, l4, l5, Measure.toSignedMeasure_apply, hs, Measure.real]
  rw [happly]
  have hp_eq : (l4 Du i) s = ∫⁻ x in s, (l4 Du i).rnDeriv Du.variation x ∂Du.variation := by
    have hwd := Measure.withDensity_rnDeriv_eq (l4 Du i) Du.variation (l8 Du i)
    conv_lhs => rw [← hwd]
    rw [withDensity_apply _ hs]
  have hn_eq : (l5 Du i) s = ∫⁻ x in s, (l5 Du i).rnDeriv Du.variation x ∂Du.variation := by
    have hwd := Measure.withDensity_rnDeriv_eq (l5 Du i) Du.variation (l9 Du i)
    conv_lhs => rw [← hwd]
    rw [withDensity_apply _ hs]
  have hp_fin : ∀ᵐ x ∂Du.variation.restrict s, (l4 Du i).rnDeriv Du.variation x < ⊤ := ae_restrict_of_ae (Measure.rnDeriv_lt_top (l4 Du i) Du.variation)
  have hn_fin : ∀ᵐ x ∂Du.variation.restrict s, (l5 Du i).rnDeriv Du.variation x < ⊤ := ae_restrict_of_ae (Measure.rnDeriv_lt_top (l5 Du i) Du.variation)
  have hp_int : Integrable (fun x => ((l4 Du i).rnDeriv Du.variation x).toReal) (Du.variation.restrict s) := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    rw [← hp_eq]
    exact measure_ne_top _ _
  have hn_int : Integrable (fun x => ((l5 Du i).rnDeriv Du.variation x).toReal) (Du.variation.restrict s) := by
    refine integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable ?_
    rw [← hn_eq]
    exact measure_ne_top _ _
  have hp_real : ((l4 Du i) s).toReal = ∫ x in s, ((l4 Du i).rnDeriv Du.variation x).toReal ∂Du.variation := by
    rw [hp_eq, integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable hp_fin]
  have hn_real : ((l5 Du i) s).toReal = ∫ x in s, ((l5 Du i).rnDeriv Du.variation x).toReal ∂Du.variation := by
    rw [hn_eq, integral_toReal (Measure.measurable_rnDeriv _ _).aemeasurable hn_fin]
  rw [hp_real, hn_real, ← integral_sub hp_int hn_int]
  simp only [l13]
lemma l18 (v : Space n) : ‖v‖ ≤ ∑ i : Fin n, ‖v i‖ := by
  have hv : v = ∑ i : Fin n, v i • single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  refine (norm_sum_le _ _).trans ?_
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, single, norm_single, norm_one, mul_one]
lemma l19 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] : Integrable (l12 Du) Du.variation := by
  have hbound : ∀ᵐ x ∂Du.variation, ‖l12 Du x‖ ≤ (n : ℝ) := by
    have hall : ∀ᵐ x ∂Du.variation, ∀ i : Fin n, (l4 Du i).rnDeriv Du.variation x ≤ 1 ∧ (l5 Du i).rnDeriv Du.variation x ≤ 1 := by
      rw [ae_all_iff]
      intro i
      exact (l15 Du i).and (l16 Du i)
    filter_upwards [hall] with x hx
    refine (l18 (l12 Du x)).trans ?_
    calc ∑ i : Fin n, ‖l12 Du x i‖
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          rw [l13, norm_eq_abs]
          have hp0 : 0 ≤ ((l4 Du i).rnDeriv Du.variation x).toReal := toReal_nonneg
          have hn0 : 0 ≤ ((l5 Du i).rnDeriv Du.variation x).toReal := toReal_nonneg
          have hp1 : ((l4 Du i).rnDeriv Du.variation x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (hx i).1)
          have hn1 : ((l5 Du i).rnDeriv Du.variation x).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (hx i).2)
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      _ = (n : ℝ) := by simp
  exact Integrable.of_bound (l14 Du).aestronglyMeasurable (n : ℝ) hbound
lemma l20 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] {s : Set (Space n)} (hs : MeasurableSet s) : Du s = ∫ x in s, l12 Du x ∂Du.variation := by
  ext i
  have hint : IntegrableOn (l12 Du) s Du.variation := (l19 Du).integrableOn
  have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hint
  exact (l17 Du i hs).trans hcomm
lemma l21 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] : ∀ᵐ x ∂Du.variation, ‖l12 Du x‖ ≤ 1 := by
  let hv := Besicovitch.vitaliFamily Du.variation
  have havg := VitaliFamily.ae_tendsto_average hv (l19 Du).locallyIntegrable
  have hpos := VitaliFamily.ae_eventually_measure_pos hv
  filter_upwards [havg, hpos] with x hx_avg hx_pos
  have hlim : Tendsto (fun r => ⨍ y in closedBall x r, l12 Du y ∂Du.variation) (𝓝[>] (0 : ℝ)) (𝓝 (l12 Du x)) := hx_avg.comp (Besicovitch.tendsto_filterAt Du.variation x)
  have hpos_r : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < Du.variation (closedBall x r) := (Besicovitch.tendsto_filterAt Du.variation x).eventually hx_pos
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖⨍ y in closedBall x r, l12 Du y ∂Du.variation‖ ≤ 1 := by
    filter_upwards [hpos_r] with r hr
    rw [setAverage_eq, norm_smul, norm_eq_abs, abs_inv, abs_of_nonneg measureReal_nonneg, ← l20 Du measurableSet_closedBall]
    have hfin : Du.variation (closedBall x r) ≠ ⊤ := measure_ne_top _ _
    have hreal_pos : 0 < Du.variation.real (closedBall x r) := toReal_pos hr.ne' hfin
    rw [inv_mul_le_iff₀ hreal_pos, mul_one]
    have hen := Du.enorm_measure_le_variation (closedBall x r)
    rw [← ofReal_norm] at hen
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hen
  exact le_of_tendsto hlim.norm hle
lemma l22 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] : ∀ᵐ x ∂Du.variation, ‖l12 Du x‖ = 1 := by
  have hle := l21 Du
  have hlint_ge : Du.variation univ ≤ ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation := by
    refine le_of_forall_lt fun a ha => ?_
    obtain ⟨P, _, hPdisj, hPmeas, haP⟩ := Du.exists_lt_sum_of_lt_variation MeasurableSet.univ ha
    refine haP.trans_le ?_
    calc ∑ p ∈ P, ‖Du p‖ₑ ≤ ∑ p ∈ P, ∫⁻ x in p, ‖l12 Du x‖ₑ ∂Du.variation := by
          refine sum_le_sum fun p hp => ?_
          rw [l20 Du (hPmeas p hp)]
          exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ x in ⋃ p ∈ P, id p, ‖l12 Du x‖ₑ ∂Du.variation := (lintegral_biUnion_finset hPdisj (fun p hp => hPmeas p hp) _).symm
      _ ≤ ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation := setLIntegral_le_lintegral _ _
  have hlint_le : ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation ≤ Du.variation univ := by
    calc ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂Du.variation := by
          refine lintegral_mono_ae ?_
          filter_upwards [hle] with x hx
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.mpr hx
      _ = Du.variation univ := by simp
  have heq_lint : ∫⁻ x, (1 - ‖l12 Du x‖ₑ) ∂Du.variation = 0 := by
    have hadd : ∫⁻ x, (1 - ‖l12 Du x‖ₑ) ∂Du.variation + ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation = ∫⁻ _x, (1 : ℝ≥0∞) ∂Du.variation := by
      have hm : Measurable (fun x => (1 : ℝ≥0∞) - ‖l12 Du x‖ₑ) := measurable_const.sub (l14 Du).enorm
      rw [← lintegral_add_left hm]
      refine lintegral_congr_ae ?_
      filter_upwards [hle] with x hx
      have hx1 : ‖l12 Du x‖ₑ ≤ 1 := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_one.mpr hx
      exact tsub_add_cancel_of_le hx1
    have hfin : ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) hlint_le
    have htop : ∫⁻ _x, (1 : ℝ≥0∞) ∂Du.variation = ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation := by
      simp [le_antisymm hlint_le hlint_ge]
    rw [htop] at hadd
    have h0 : ∫⁻ x, (1 - ‖l12 Du x‖ₑ) ∂Du.variation + ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation = 0 + ∫⁻ x, ‖l12 Du x‖ₑ ∂Du.variation := by simpa using hadd
    exact (ENNReal.add_left_inj hfin).mp h0
  have hzero : ∀ᵐ x ∂Du.variation, (1 : ℝ≥0∞) - ‖l12 Du x‖ₑ = 0 := (lintegral_eq_zero_iff (measurable_const.sub (l14 Du).enorm)).mp heq_lint
  filter_upwards [hle, hzero] with x hx_le hx_sub
  have hx1 : (1 : ℝ≥0∞) ≤ ‖l12 Du x‖ₑ := tsub_eq_zero_iff_le.mp hx_sub
  rw [← ofReal_norm] at hx1
  have hge : 1 ≤ ‖l12 Du x‖ := (ENNReal.one_le_ofReal).mp hx1
  exact le_antisymm hx_le hge
lemma l23 (Du : VectorMeasure (Space n) (Space n)) [IsFiniteMeasure Du.variation] {φ : Space n → ℝ} (hφ : Integrable φ Du.variation) : Du.integral φ (lsmul ℝ ℝ) = ∫ x, φ x • l12 Du x ∂Du.variation := by
  have hφ_int_smul : Integrable (fun x => φ x • l12 Du x) Du.variation := by
    refine Integrable.mono' hφ.norm (hφ.aestronglyMeasurable.smul (l14 Du).aestronglyMeasurable) ?_
    filter_upwards [l21 Du] with x hx
    rw [norm_smul, norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h_ind : ∀ (s : Set (Space n)) (hs : MeasurableSet s) (c : ℝ), Du.integral (s.indicator fun _ => c) (lsmul ℝ ℝ) = ∫ x, (s.indicator (fun _ => c) x) • l12 Du x ∂Du.variation := by
    intro s hs c
    rw [VectorMeasure.integral_indicator_const _ hs]
    simp only [lsmul_apply]
    rw [l20 Du hs, ← integral_smul]
    rw [← integral_indicator hs]
    congr 1
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  let fL1 : Lp ℝ 1 Du.variation := hφ.toL1 φ
  have h_eq_L1 : ∀ g : Lp ℝ 1 Du.variation, Du.integral g (lsmul ℝ ℝ) = ∫ x, (g x) • l12 Du x ∂Du.variation := by
    refine Lp.induction (α := Space n) (E := ℝ) (μ := Du.variation) (p := 1) (hp_ne_top := one_ne_top) (motive := fun g => Du.integral g (lsmul ℝ ℝ) = ∫ x, (g x) • l12 Du x ∂Du.variation) ?_ ?_ ?_
    · intro c s hs hfin
      have hae : ((Lp.simpleFunc.indicatorConst 1 hs hfin.ne c : Lp ℝ 1 Du.variation) : Space n → ℝ) =ᵐ[Du.variation] s.indicator (fun _ => c) := by
        rw [Lp.simpleFunc.coe_indicatorConst]
        exact indicatorConstLp_coeFn
      rw [VectorMeasure.integral_congr_ae hae, h_ind s hs c]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    · intro f g hf hg _ hf_eq hg_eq
      let f' : Lp ℝ 1 Du.variation := hf.toLp f
      let g' : Lp ℝ 1 Du.variation := hg.toLp g
      have hadd : ((f' + g' : Lp ℝ 1 Du.variation) : Space n → ℝ) =ᵐ[Du.variation]
          fun x => f' x + g' x := Lp.coeFn_add f' g'
      have hf_int : Integrable f' Du.variation := (Lp.memLp f').integrable le_rfl
      have hg_int : Integrable g' Du.variation := (Lp.memLp g').integrable le_rfl
      have hf_smul : Integrable (fun x => f' x • l12 Du x) Du.variation := by
        refine Integrable.mono' hf_int.norm (hf_int.aestronglyMeasurable.smul (l14 Du).aestronglyMeasurable) ?_
        filter_upwards [l21 Du] with x hx
        rw [norm_smul, norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hx
      have hg_smul : Integrable (fun x => g' x • l12 Du x) Du.variation := by
        refine Integrable.mono' hg_int.norm (hg_int.aestronglyMeasurable.smul (l14 Du).aestronglyMeasurable) ?_
        filter_upwards [l21 Du] with x hx
        rw [norm_smul, norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hx
      change Du.integral (↑(f' + g')) (lsmul ℝ ℝ) = ∫ x, (↑(f' + g') : Space n → ℝ) x • l12 Du x ∂Du.variation
      rw [VectorMeasure.integral_congr_ae hadd, VectorMeasure.integral_fun_add hf_int hg_int, hf_eq, hg_eq, ← integral_add hf_smul hg_smul]
      refine integral_congr_ae ?_
      filter_upwards [hadd] with x hx
      rw [hx, add_smul]
    ·
      refine isClosed_eq ?_ ?_
      ·
        refine continuous_iff_continuousAt.mpr fun g => Metric.continuousAt_iff.mpr fun ε hε => ?_
        refine ⟨ε / (‖lsmul ℝ ℝ (E := Space n)‖ + 1), by positivity, fun h hh => ?_⟩
        rw [dist_eq_norm]
        have hh_int : Integrable h Du.variation := (Lp.memLp h).integrable le_rfl
        have hg_int : Integrable g Du.variation := (Lp.memLp g).integrable le_rfl
        have h1 : Du.integral h (lsmul ℝ ℝ) -
            Du.integral g (lsmul ℝ ℝ) =
            Du.integral (fun x => h x - g x) (lsmul ℝ ℝ) :=
          (VectorMeasure.integral_fun_sub hh_int hg_int).symm
        rw [h1]
        have hen := Du.enorm_integral_le_lintegral_enorm (f := fun x => h x - g x) (B := lsmul ℝ ℝ)
        have hdist_eq : ∫⁻ x, ‖h x - g x‖ₑ ∂Du.variation = ofReal (dist h g) := by
          rw [Lp.dist_edist, ofReal_toReal (edist_ne_top h g), Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
          rfl
        rw [hdist_eq, ← ofReal_norm, ← ofReal_norm, ← ofReal_mul (norm_nonneg _)] at hen
        have hreal := (ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) dist_nonneg)).mp hen
        calc ‖Du.integral (fun x => h x - g x) (lsmul ℝ ℝ)‖
            ≤ ‖lsmul ℝ ℝ (E := Space n)‖ * dist h g := hreal
          _ ≤ ‖lsmul ℝ ℝ (E := Space n)‖ * (ε / (‖lsmul ℝ ℝ (E := Space n)‖ + 1)) := mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)
          _ < ε := by
                rw [mul_div_assoc']
                have hpos : 0 < ‖lsmul ℝ ℝ (E := Space n)‖ + 1 := by positivity
                rw [div_lt_iff₀ hpos]
                nlinarith
      ·
        refine continuous_iff_continuousAt.mpr fun g => Metric.continuousAt_iff.mpr fun ε hε => ?_
        refine ⟨ε, hε, fun h hh => ?_⟩
        rw [dist_eq_norm]
        have hh_int : Integrable h Du.variation := (Lp.memLp h).integrable le_rfl
        have hg_int : Integrable g Du.variation := (Lp.memLp g).integrable le_rfl
        have hf_smul : Integrable (fun x => h x • l12 Du x) Du.variation := by
          refine Integrable.mono' hh_int.norm (hh_int.aestronglyMeasurable.smul (l14 Du).aestronglyMeasurable) ?_
          filter_upwards [l21 Du] with x hx
          rw [norm_smul, norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) hx
        have hg_smul : Integrable (fun x => g x • l12 Du x) Du.variation := by
          refine Integrable.mono' hg_int.norm (hg_int.aestronglyMeasurable.smul (l14 Du).aestronglyMeasurable) ?_
          filter_upwards [l21 Du] with x hx
          rw [norm_smul, norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) hx
        rw [← integral_sub hf_smul hg_smul]
        have hle : ‖∫ x, (h x • l12 Du x - g x • l12 Du x) ∂Du.variation‖ ≤ ∫ x, ‖h x - g x‖ ∂Du.variation := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_ae (hf_smul.sub hg_smul).norm (hh_int.sub hg_int).norm ?_
          filter_upwards [l21 Du] with x hx
          rw [← sub_smul, norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg _) hx
        have hdist_eq : ∫ x, ‖h x - g x‖ ∂Du.variation = dist h g := by
          rw [Lp.dist_edist, Lp.edist_def, eLpNorm_one_eq_lintegral_enorm, integral_eq_lintegral_of_nonneg_ae (f := fun x => ‖h x - g x‖) (of_forall fun _ => norm_nonneg _) (hh_int.aestronglyMeasurable.sub hg_int.aestronglyMeasurable).norm]
          congr 1
          refine lintegral_congr_ae (of_forall fun x => ?_)
          exact ofReal_norm _
        rw [hdist_eq] at hle
        exact lt_of_le_of_lt hle hh
  have hae := hφ.coeFn_toL1
  have hres := h_eq_L1 fL1
  rw [VectorMeasure.integral_congr_ae hae] at hres
  rw [hres]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]
noncomputable def l24 (ψ : Space n → Space n) (x : Space n) : ℝ := ∑ i : Fin n, fderiv ℝ (fun y => ψ y i) x (single i 1)
noncomputable def bvVar (f : Space n → ℝ) (U : Set (Space n)) : ℝ≥0∞ := ⨆ (ψ : Space n → Space n) (_ : ContDiff ℝ (⊤ : ℕ∞) ψ) (_ : HasCompactSupport ψ) (_ : tsupport ψ ⊆ U) (_ : ∀ x, ‖ψ x‖ ≤ 1), ofReal (-(∫ x, f x * l24 ψ x))
lemma l25 {ψ : Space n → Space n} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ y i) := (proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hψ
lemma l26 {ψ : Space n → Space n} (hψ : HasCompactSupport ψ) (i : Fin n) : HasCompactSupport (fun y => ψ y i) := hψ.comp_left (map_zero (proj (𝕜 := ℝ) (ι := Fin n) i))
lemma l27 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Space n → ℝ} (hu : LocallyIntegrable u volume)
    {g : Space n → E} (hg_cont : Continuous g) (hg_comp : HasCompactSupport g) :
    Integrable (fun x => u x • g x) volume := by
  have hint_on : IntegrableOn (fun x => u x • g x) (tsupport g) volume := by
    obtain ⟨C, hC⟩ := hg_comp.exists_bound_of_continuousOn hg_cont.continuousOn
    refine Integrable.mono' ((hu.integrableOn_isCompact hg_comp).norm.const_mul (max C 0)) ((hu.aestronglyMeasurable.restrict).smul hg_cont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx
    rw [norm_smul, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (abs_nonneg _)
  rw [← integrableOn_univ]
  have hzero : ∀ x ∉ tsupport g, u x • g x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  rw [integrableOn_univ]
  have hind : (tsupport g).indicator (fun x => u x • g x) = fun x => u x • g x := by
    ext x
    by_cases hx : x ∈ tsupport g
    · simp [hx]
    · simp [hx, hzero x hx]
  rw [← hind]
  exact hint_on.integrable_indicator isClosed_closure.measurableSet
lemma l28 {ψ : Space n → Space n} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) : Continuous (l24 ψ) := by
  unfold l24
  refine continuous_finsetSum _ fun i _ => ?_
  have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => ψ y i) := (l25 hψ i).of_le (by simp)
  exact ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
lemma l29 {ψ : Space n → Space n} : tsupport (l24 ψ) ⊆ tsupport ψ := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hnot
  have hmem : x ∈ (tsupport ψ)ᶜ := hnot
  have hopen : IsOpen (tsupport ψ)ᶜ := isClosed_closure.isOpen_compl
  have hev : ∀ᶠ y in 𝓝 x, ψ y = 0 := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hzero : l24 ψ x = 0 := by
    unfold l24
    refine Finset.sum_eq_zero fun i _ => ?_
    have hevi : (fun y => ψ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hev] with y hy
      simp [hy]
    rw [hevi.fderiv_eq, fderiv_const_apply]
    simp
  exact hx hzero
lemma l30 {ψ : Space n → Space n}
    (hcomp : HasCompactSupport ψ) : HasCompactSupport (l24 ψ) :=
  HasCompactSupport.of_support_subset_isCompact hcomp (subset_closure.trans l29)
lemma l31 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    {ψ : Space n → Space n} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcomp : HasCompactSupport ψ) :
    ∫ x, u x * l24 ψ x = -∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation := by
  have : IsFiniteMeasure Du.variation := hu.1
  have hterm_int : ∀ i : Fin n, Integrable (fun x => u x * fderiv ℝ (fun y => ψ y i) x (single i 1)) volume := by
    intro i
    have hci : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ y i) := l25 hψ i
    have hcompi : HasCompactSupport (fun y => ψ y i) := l26 hcomp i
    have hcont : Continuous (fun x => fderiv ℝ (fun y => ψ y i) x (single i 1)) := by
      have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => ψ y i) := hci.of_le (by simp)
      exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x => fderiv ℝ (fun y => ψ y i) x (single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact hcompi fun x hx => ?_
      by_contra hnot
      have hev : (fun y => ψ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y i) hy
      exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    simpa [smul_eq_mul] using l27 hu_loc hcont hcs
  have hsum : ∫ x, u x * l24 ψ x = ∑ i : Fin n, ∫ x, u x * fderiv ℝ (fun y => ψ y i) x (single i 1) := by
    simp_rw [l24, mul_sum]
    exact integral_finsetSum _ fun i _ => hterm_int i
  rw [hsum]
  have heach : ∀ i : Fin n, ∫ x, u x * fderiv ℝ (fun y => ψ y i) x (single i 1) = -∫ x, (ψ x i) * (l12 Du x i) ∂Du.variation := by
    intro i
    have hci : ContDiff ℝ (⊤ : ℕ∞) (fun y => ψ y i) := l25 hψ i
    have hcompi : HasCompactSupport (fun y => ψ y i) := l26 hcomp i
    have hgrad := hu.2 (fun y => ψ y i) hci hcompi
    have hproj := congrArg (fun v : Space n => v i) hgrad
    have hφ_int : Integrable (fun y => ψ y i) Du.variation := hci.continuous.integrable_of_hasCompactSupport hcompi
    rw [l23 Du hφ_int] at hproj
    have hL : (∫ x, u x • gradient (fun y => ψ y i) x) i = ∫ x, u x * fderiv ℝ (fun y => ψ y i) x (single i 1) := by
      have hint_grad : Integrable (fun x => u x • gradient (fun y => ψ y i) x) volume := by
        have hcg : Continuous (gradient (fun y => ψ y i)) := by
          unfold gradient
          have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => ψ y i) := hci.of_le (by simp)
          exact (toDual ℝ (Space n)).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)
        have hcsg : HasCompactSupport (gradient (fun y => ψ y i)) := by
          refine HasCompactSupport.of_support_subset_isCompact hcompi fun x hx => ?_
          by_contra hnot
          have hev : (fun y => ψ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y i) hy
          have hg0 : gradient (fun y => ψ y i) x = 0 := by
            show (toDual ℝ (Space n)).symm (fderiv ℝ (fun y => ψ y i) x) = 0
            rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
          exact hx hg0
        exact l27 hu_loc hcg hcsg
      have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hint_grad
      change (proj (𝕜 := ℝ) (ι := Fin n) i) (∫ x, u x • gradient (fun y => ψ y i) x) = _
      rw [← hcomm]
      refine integral_congr_ae (of_forall fun x => ?_)
      show (u x • gradient (fun y => ψ y i) x) i = u x * fderiv ℝ (fun y => ψ y i) x (single i 1)
      simp only [PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hinner : inner ℝ (gradient (fun y => ψ y i) x) (single i 1) = fderiv ℝ (fun y => ψ y i) x (single i 1) := inner_gradient_left
      rw [← hinner, EuclideanSpace.inner_single_right]
      simp
    have hR : (-(∫ x, (ψ x i) • l12 Du x ∂Du.variation)) i = -∫ x, (ψ x i) * (l12 Du x i) ∂Du.variation := by
      have hsmul_int : Integrable (fun x => (ψ x i) • l12 Du x) Du.variation := by
        refine Integrable.mono' hφ_int.norm (hφ_int.aestronglyMeasurable.smul (l14 Du).aestronglyMeasurable) ?_
        filter_upwards [l21 Du] with x hx
        rw [norm_smul, norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hx
      have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hsmul_int
      rw [neg_apply]
      congr 1
      change (proj (𝕜 := ℝ) (ι := Fin n) i) (∫ x, (ψ x i) • l12 Du x ∂Du.variation) = _
      rw [← hcomm]
      rfl
    rw [← hL, hproj, hR]
  simp_rw [heach, Finset.sum_neg_distrib]
  congr 1
  have hrhs_int : ∀ i : Fin n, Integrable (fun x => (ψ x i) * (l12 Du x i)) Du.variation := by
    intro i
    have hci : Continuous (fun x => ψ x i) := (l25 hψ i).continuous
    have hφ_int : Integrable (fun x => ψ x i) Du.variation := hci.integrable_of_hasCompactSupport (l26 hcomp i)
    refine Integrable.mono' hφ_int.norm (hφ_int.aestronglyMeasurable.mul ((proj (𝕜 := ℝ) (ι := Fin n) i).continuous.measurable.comp (l14 Du)).aestronglyMeasurable) ?_
    filter_upwards [l21 Du] with x hx
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((PiLp.norm_apply_le _ i).trans hx)
  rw [← integral_finsetSum _ fun i _ => hrhs_int i]
  refine integral_congr_ae (of_forall fun x => ?_)
  dsimp only
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]
lemma l32 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    (U : Set (Space n)) : bvVar u U ≤ Du.variation U := by
  have : IsFiniteMeasure Du.variation := hu.1
  unfold bvVar
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hcomp => iSup_le fun hsub => iSup_le fun hnorm => ?_
  rw [l31 hu_loc hu hψ hcomp, neg_neg]
  have hint : Integrable (fun x => inner ℝ (ψ x) (l12 Du x)) Du.variation := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hψ.continuous.aestronglyMeasurable.inner (l14 Du).aestronglyMeasurable) ?_
    filter_upwards [l21 Du] with x hx
    calc ‖inner ℝ (ψ x) (l12 Du x)‖
        ≤ ‖ψ x‖ * ‖l12 Du x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (hnorm x) hx (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hsupp : ∀ x ∉ tsupport ψ, inner ℝ (ψ x) (l12 Du x) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
  have hle_real : ∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation ≤ (Du.variation (tsupport ψ)).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    calc ∫ x in tsupport ψ, inner ℝ (ψ x) (l12 Du x) ∂Du.variation ≤ ∫ _x in tsupport ψ, (1 : ℝ) ∂Du.variation := by
          refine setIntegral_mono_ae_restrict hint.integrableOn (integrableOn_const (measure_ne_top _ _)) ?_
          filter_upwards [ae_restrict_of_ae (l21 Du)] with x hx
          calc inner ℝ (ψ x) (l12 Du x) ≤ ‖inner ℝ (ψ x) (l12 Du x)‖ := le_abs_self _
            _ ≤ ‖ψ x‖ * ‖l12 Du x‖ := norm_inner_le_norm _ _
            _ ≤ 1 * 1 := mul_le_mul (hnorm x) hx (norm_nonneg _) zero_le_one
            _ = 1 := mul_one 1
      _ = (Du.variation (tsupport ψ)).toReal := by simp [Measure.real]
  calc ofReal (∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation) ≤ ofReal (Du.variation (tsupport ψ)).toReal := ofReal_le_ofReal hle_real
    _ = Du.variation (tsupport ψ) := ofReal_toReal (measure_ne_top _ _)
    _ ≤ Du.variation U := measure_mono hsub
lemma l33 {f : ℕ → Space n → ℝ} {g : Space n → ℝ} {U : Set (Space n)}
    (hlim : ∀ ψ : Space n → Space n, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → Tendsto (fun k => ∫ x, f k x * l24 ψ x) atTop (𝓝 (∫ x, g x * l24 ψ x))) :
    bvVar g U ≤ liminf (fun k => bvVar (f k) U) atTop := by
  unfold bvVar
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hcomp => iSup_le fun hsub => iSup_le fun hnorm => ?_
  have h1 : Tendsto (fun k => ofReal (-(∫ x, f k x * l24 ψ x))) atTop (𝓝 (ofReal (-(∫ x, g x * l24 ψ x)))) := (continuous_ofReal.comp continuous_neg).continuousAt.tendsto.comp (hlim ψ hψ hcomp hsub)
  rw [← h1.liminf_eq]
  refine liminf_le_liminf (of_forall fun k => ?_)
  exact le_iSup_of_le ψ (le_iSup_of_le hψ (le_iSup_of_le hcomp (le_iSup_of_le hsub (le_iSup_of_le hnorm le_rfl))))
lemma l34 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    {U : Set (Space n)} (hU : IsOpen U) :
    bvVar u U = Du.variation U := by
  have : IsFiniteMeasure Du.variation := hu.1
  refine le_antisymm (l32 hu_loc hu U) ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε8 : (0 : ℝ) < (ε : ℝ) / 8 := by positivity
  obtain ⟨K, hKU, hKcomp, hKdiff⟩ := hU.measurableSet.exists_isCompact_sdiff_lt (μ := Du.variation) (measure_ne_top _ _) (ofReal_pos.mpr hε8).ne'
  have hKmeas : Du.variation U ≤ Du.variation K + ofReal ((ε : ℝ) / 8) := by
    calc Du.variation U ≤ Du.variation K + Du.variation (U \ K) := by
          have hsub : U ⊆ K ∪ (U \ K) := fun x hx => by
            by_cases h : x ∈ K
            · exact Or.inl h
            · exact Or.inr ⟨hx, h⟩
          exact (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ Du.variation K + ofReal ((ε : ℝ) / 8) := add_le_add_right hKdiff.le _
  obtain ⟨χ, hχ_cont, hχ_comp, hχ_sub, hχ_range, hχ_one⟩ : ∃ χ : Space n → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, χ x = 1 := by
    by_cases hKne : K.Nonempty
    · obtain ⟨s₀, hs₀_pos, hs₀_sub⟩ : ∃ s₀ > (0 : ℝ), cthickening s₀ K ⊆ U := by
        by_cases hUc : Uᶜ.Nonempty
        · obtain ⟨r1, hr1, hr1_sub⟩ := hKcomp.exists_thickening_subset_open hU hKU
          refine ⟨r1 / 2, half_pos hr1, fun x hx => hr1_sub ?_⟩
          rw [Metric.mem_thickening_iff_infEDist_lt]
          exact lt_of_le_of_lt (Metric.mem_cthickening_iff.mp hx) ((ENNReal.ofReal_lt_ofReal_iff hr1).mpr (half_lt_self hr1))
        · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
          exact ⟨1, zero_lt_one, by simp [hUc]⟩
      have hK_cl : IsClosed K := hKcomp.isClosed
      have hV_cl : IsClosed (thickening (s₀ / 2) K)ᶜ := isOpen_thickening.isClosed_compl
      have hdisj : Disjoint K (thickening (s₀ / 2) K)ᶜ := Set.disjoint_compl_right_iff_subset.mpr (Metric.self_subset_thickening (half_pos hs₀_pos) K)
      obtain ⟨f, hf1, hf0, hfrange⟩ := exists_continuous_zero_one_of_isClosed hV_cl hK_cl hdisj.symm
      have hsupp_sub : tsupport f ⊆ cthickening s₀ K := by
        refine closure_minimal ?_ Metric.isClosed_cthickening
        intro x hx
        have hmem : x ∈ thickening (s₀ / 2) K := by
          by_contra hnot
          exact hx (hf1 hnot)
        exact Metric.thickening_subset_cthickening _ _ (Metric.thickening_mono (half_le_self hs₀_pos.le) K hmem)
      have hcomp_ct : IsCompact (cthickening s₀ K) := hKcomp.cthickening
      refine ⟨f, f.continuous, HasCompactSupport.of_support_subset_isCompact hcomp_ct (subset_closure.trans hsupp_sub), hsupp_sub.trans hs₀_sub, hfrange, fun x hx => hf0 hx⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      refine ⟨0, continuous_const, HasCompactSupport.zero, by simp, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun x hx => by simp [hKne] at hx⟩
  obtain ⟨g₀, _, hg₀_L1, hg₀_cont, hg₀_int⟩ := (l19 Du).exists_hasCompactSupport_integral_sub_le hε8
  let g_ball : Space n → Space n := fun x => (max (1 : ℝ) ‖g₀ x‖)⁻¹ • g₀ x
  let g : Space n → Space n := fun x => χ x • g_ball x
  have hg_ball_cont : Continuous g_ball := ((continuous_const.max hg₀_cont.norm).inv₀ fun x => by
      linarith [le_max_left (1 : ℝ) ‖g₀ x‖]).smul hg₀_cont
  have hg_cont : Continuous g := hχ_cont.smul hg_ball_cont
  have hg_supp : tsupport g ⊆ tsupport χ := by
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    apply subset_closure
    intro hχ0
    exact hx (by simp [g, hχ0])
  have hg_comp : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hχ_comp (subset_closure.trans hg_supp)
  have hg_sub : tsupport g ⊆ U := hg_supp.trans hχ_sub
  have hg_ball_norm : ∀ x, ‖g_ball x‖ ≤ 1 := fun x => by
    simp only [g_ball, norm_smul, norm_eq_abs, abs_inv]
    have hm : 0 < max (1 : ℝ) ‖g₀ x‖ := by linarith [le_max_left (1 : ℝ) ‖g₀ x‖]
    rw [abs_of_pos hm, inv_mul_le_iff₀ hm, mul_one]
    exact le_max_right _ _
  have hg_norm : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    simp only [g, norm_smul, norm_eq_abs, abs_of_nonneg (hχ_range x).1]
    calc χ x * ‖g_ball x‖ ≤ 1 * 1 := mul_le_mul (hχ_range x).2 (hg_ball_norm x) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hdist_pos : ∃ r₀ > (0 : ℝ), ∀ x ∈ tsupport g, closedBall x r₀ ⊆ U := by
    by_cases hne : (tsupport g).Nonempty
    · by_cases hUc : Uᶜ.Nonempty
      · obtain ⟨r₀, hr₀, hball⟩ := hg_comp.exists_thickening_subset_open hU hg_sub
        refine ⟨r₀ / 2, half_pos hr₀, fun x hx y hy => hball ?_⟩
        rw [mem_thickening_iff]
        exact ⟨x, hx, lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr₀)⟩
      · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
        exact ⟨1, zero_lt_one, fun _ _ _ _ => by simp [hUc]⟩
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun _ hx => by simp [hne] at hx⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hdist_pos
  have hg_uc : UniformContinuous g := hg_comp.uniformContinuous_of_continuous hg_cont
  let M_var : ℝ := (Du.variation univ).toReal + 1
  have hM_pos : 0 < M_var := by positivity
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc ((ε : ℝ) / (4 * M_var)) (by positivity)
  let r : ℝ := min (r₀ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (half_pos hδ_pos)
  let b : ContDiffBump (0 : Space n) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let ρ : Space n → ℝ := b.normed volume
  let ψ : Space n → Space n := convolution ρ g (lsmul ℝ ℝ) volume
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hg_cont.locallyIntegrable
  let K_sum : Set (Space n) := (fun p : Space n × Space n => p.1 + p.2) '' (closedBall (0 : Space n) r ×ˢ tsupport g)
  have hK_sum_comp : IsCompact K_sum := ((isCompact_closedBall (0 : Space n) r).prod hg_comp).image (continuous_fst.add continuous_snd)
  have hψ_supp_sub : tsupport ψ ⊆ K_sum := by
    refine closure_minimal ?_ hK_sum_comp.isClosed
    intro z hz
    by_contra hnot
    have hzero : ψ z = 0 := by
      show ∫ y, ρ y • g (z - y) = 0
      refine integral_eq_zero_of_ae (of_forall fun y => ?_)
      by_cases hy : y ∈ closedBall (0 : Space n) r
      · have hzy : z - y ∉ tsupport g := fun hmem =>
          hnot ⟨(y, z - y), ⟨hy, hmem⟩, add_sub_cancel y z⟩
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport hzy, smul_zero]
        rfl
      · have hρ0 : ρ y = 0 := by
          have hnot_s : y ∉ tsupport ρ := by rw [b.tsupport_normed_eq]; exact hy
          exact image_eq_zero_of_notMem_tsupport hnot_s
        dsimp only
        rw [hρ0, zero_smul]
        rfl
    exact hz hzero
  have hψ_comp : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hK_sum_comp (subset_closure.trans hψ_supp_sub)
  have hψ_sub_U : tsupport ψ ⊆ U := by
    intro z hz
    obtain ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ := hψ_supp_sub hz
    refine hr₀_sub y hy ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.mp ha).trans ((min_le_left _ _).trans (half_le_self hr₀_pos.le))
  have hψ_norm : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by
    show ‖∫ y, ρ y • g (x - y)‖ ≤ 1
    calc ‖∫ y, ρ y • g (x - y)‖
        ≤ ∫ y, ‖ρ y • g (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ρ y := by
          refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) b.integrable_normed (of_forall fun y => ?_)
          dsimp only
          rw [norm_smul, norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
          exact mul_le_of_le_one_right (b.nonneg_normed y) (hg_norm _)
      _ = 1 := b.integral_normed
  have hψ_close : ∀ x, ‖ψ x - g x‖ ≤ (ε : ℝ) / (4 * M_var) := fun x => by
    have hsub : ψ x - g x = ∫ y, ρ y • (g (x - y) - g x) := by
      have h1 : g x = ∫ y, ρ y • g x := (b.integral_normed_smul volume (g x)).symm
      conv_lhs => rw [h1]
      show (∫ y, ρ y • g (x - y)) - ∫ y, ρ y • g x = ∫ y, ρ y • (g (x - y) - g x)
      have hint1 : Integrable (fun y => ρ y • g (x - y)) volume := by
        refine Integrable.mono' b.integrable_normed (b.continuous_normed.aestronglyMeasurable.smul (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
        filter_upwards with y
        rw [norm_smul, norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
        exact mul_le_of_le_one_right (b.nonneg_normed y) (hg_norm _)
      have hint2 : Integrable (fun y => ρ y • g x) volume := b.integrable_normed.smul_const (g x)
      rw [← integral_sub hint1 hint2]
      refine integral_congr_ae (of_forall fun y => (smul_sub _ _ _).symm)
    rw [hsub]
    calc ‖∫ y, ρ y • (g (x - y) - g x)‖
        ≤ ∫ y, ‖ρ y • (g (x - y) - g x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ρ y * ((ε : ℝ) / (4 * M_var)) := by
          refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) (b.integrable_normed.mul_const _) (of_forall fun y => ?_)
          dsimp only
          rw [norm_smul, norm_eq_abs, abs_of_nonneg (b.nonneg_normed y)]
          by_cases hy : y ∈ ball (0 : Space n) r
          · refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed y)
            have hd : dist (x - y) x < δ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              exact (mem_ball_zero_iff.mp hy).trans_le ((min_le_right _ _).trans (half_le_self hδ_pos.le))
            exact (dist_eq_norm (g (x - y)) (g x) ▸ hδ_uc hd).le
          · have hρ0 : ρ y = 0 := by
              have hnot : y ∉ Function.support ρ := by
                rw [b.support_normed_eq]; exact hy
              exact notMem_support.mp hnot
            change ρ y * ‖g (x - y) - g x‖ ≤ ρ y * ((ε : ℝ) / (4 * M_var))
            rw [hρ0]; simp
      _ = (ε : ℝ) / (4 * M_var) := by rw [integral_mul_const, b.integral_normed, one_mul]
  have hbv_ge : ofReal (∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation) ≤ bvVar u U := by
    unfold bvVar
    refine le_iSup_of_le ψ (le_iSup_of_le hψ_smooth (le_iSup_of_le hψ_comp (le_iSup_of_le hψ_sub_U (le_iSup_of_le hψ_norm ?_))))
    rw [l31 hu_loc hu hψ_smooth hψ_comp, neg_neg]
  have hdiff_bound : ∀ᵐ x ∂Du.variation, χ x - inner ℝ (ψ x) (l12 Du x) ≤ 2 * ‖l12 Du x - g₀ x‖ + (ε : ℝ) / (4 * M_var) := by
    filter_upwards [l22 Du] with x hx1
    have hinner_eq : χ x - inner ℝ (ψ x) (l12 Du x) = inner ℝ (χ x • l12 Du x - ψ x) (l12 Du x) := by
      rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hx1]
      simp
    rw [hinner_eq]
    have hball_err : ‖g₀ x - g_ball x‖ ≤ ‖l12 Du x - g₀ x‖ := by
      by_cases h1 : ‖g₀ x‖ ≤ 1
      · have hm : max (1 : ℝ) ‖g₀ x‖ = 1 := max_eq_left h1
        simp [g_ball, hm]
      · push Not at h1
        have hm : max (1 : ℝ) ‖g₀ x‖ = ‖g₀ x‖ := max_eq_right h1.le
        have hpos : 0 < ‖g₀ x‖ := by linarith
        have heq : g₀ x - g_ball x = (1 - ‖g₀ x‖⁻¹) • g₀ x := by
          simp [g_ball, hm, sub_smul]
        rw [heq, norm_smul, norm_eq_abs, abs_of_nonneg (by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le)]
        have hmul : (1 - ‖g₀ x‖⁻¹) * ‖g₀ x‖ = ‖g₀ x‖ - 1 := by
          rw [sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
        rw [hmul, ← hx1]
        have htri : ‖g₀ x‖ - ‖l12 Du x‖ ≤ ‖g₀ x - l12 Du x‖ := norm_sub_norm_le _ _
        rwa [norm_sub_rev] at htri
    have h1 : ‖χ x • l12 Du x - g x‖ ≤ 2 * ‖l12 Du x - g₀ x‖ := by
      calc ‖χ x • l12 Du x - g x‖
          = ‖χ x • (l12 Du x - g_ball x)‖ := by simp [g, smul_sub]
        _ = χ x * ‖l12 Du x - g_ball x‖ := by
            rw [norm_smul, norm_eq_abs, abs_of_nonneg (hχ_range x).1]
        _ ≤ 1 * ‖l12 Du x - g_ball x‖ := mul_le_mul_of_nonneg_right (hχ_range x).2 (norm_nonneg _)
        _ = ‖l12 Du x - g_ball x‖ := one_mul _
        _ ≤ ‖l12 Du x - g₀ x‖ + ‖g₀ x - g_ball x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * ‖l12 Du x - g₀ x‖ := by linarith
    have h2 : ‖g x - ψ x‖ ≤ (ε : ℝ) / (4 * M_var) := by
      rw [norm_sub_rev]; exact hψ_close x
    calc inner ℝ (χ x • l12 Du x - ψ x) (l12 Du x) ≤ ‖χ x • l12 Du x - ψ x‖ * ‖l12 Du x‖ := (le_abs_self _).trans (norm_eq_abs _ ▸ norm_inner_le_norm _ _)
      _ = ‖χ x • l12 Du x - ψ x‖ := by rw [hx1, mul_one]
      _ ≤ ‖χ x • l12 Du x - g x‖ + ‖g x - ψ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * ‖l12 Du x - g₀ x‖ + (ε : ℝ) / (4 * M_var) := by linarith
  have hχ_int : Integrable χ Du.variation := hχ_cont.integrable_of_hasCompactSupport hχ_comp
  have hψ_inner_int : Integrable (fun x => inner ℝ (ψ x) (l12 Du x)) Du.variation := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (hψ_smooth.continuous.aestronglyMeasurable.inner (l14 Du).aestronglyMeasurable) ?_
    filter_upwards [l21 Du] with x hx
    calc ‖inner ℝ (ψ x) (l12 Du x)‖
        ≤ ‖ψ x‖ * ‖l12 Du x‖ := norm_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (hψ_norm x) hx (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hterm1_int : Integrable (fun x => 2 * ‖l12 Du x - g₀ x‖) Du.variation := ((l19 Du).sub hg₀_int).norm.const_mul 2
  have hrhs_int : Integrable (fun x => 2 * ‖l12 Du x - g₀ x‖ + (ε : ℝ) / (4 * M_var)) Du.variation := hterm1_int.add (integrable_const _)
  have hint_sub : ∫ x, χ x ∂Du.variation - ∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation ≤ (ε : ℝ) / 2 := by
    rw [← integral_sub hχ_int hψ_inner_int]
    refine (integral_mono_ae (hχ_int.sub hψ_inner_int) hrhs_int hdiff_bound).trans ?_
    rw [integral_add hterm1_int (integrable_const _), integral_const_mul, integral_const]
    have hM_bound : (Du.variation univ).toReal * ((ε : ℝ) / (4 * M_var)) ≤ (ε : ℝ) / 4 := by
      have hle : (Du.variation univ).toReal ≤ M_var := by simp [M_var]
      calc (Du.variation univ).toReal * ((ε : ℝ) / (4 * M_var)) ≤ M_var * ((ε : ℝ) / (4 * M_var)) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (ε : ℝ) / 4 := by field_simp
    simp only [Measure.real, smul_eq_mul]
    linarith
  have hK_le_χ : (Du.variation K).toReal ≤ ∫ x, χ x ∂Du.variation := by
    calc (Du.variation K).toReal = ∫ _x in K, (1 : ℝ) ∂Du.variation := by simp [Measure.real]
      _ = ∫ x in K, χ x ∂Du.variation := by
          refine setIntegral_congr_fun hKcomp.measurableSet fun x hx => (hχ_one x hx).symm
      _ ≤ ∫ x, χ x ∂Du.variation := setIntegral_le_integral hχ_int (of_forall fun x => (hχ_range x).1)
  have hreal_bound : (Du.variation K).toReal ≤ (∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation) + (ε : ℝ) / 2 := by linarith
  have hK_le_bv : Du.variation K ≤ bvVar u U + ofReal ((ε : ℝ) / 2) := by
    calc Du.variation K = ofReal (Du.variation K).toReal := (ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ofReal ((∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation) + (ε : ℝ) / 2) := ofReal_le_ofReal hreal_bound
      _ ≤ ofReal (∫ x, inner ℝ (ψ x) (l12 Du x) ∂Du.variation) + ofReal ((ε : ℝ) / 2) := ENNReal.ofReal_add_le
      _ ≤ bvVar u U + ofReal ((ε : ℝ) / 2) := add_le_add_left hbv_ge _
  calc Du.variation U ≤ Du.variation K + ofReal ((ε : ℝ) / 8) := hKmeas
    _ ≤ (bvVar u U + ofReal ((ε : ℝ) / 2)) + ofReal ((ε : ℝ) / 8) := add_le_add_left hK_le_bv _
    _ = bvVar u U + (ofReal ((ε : ℝ) / 2) + ofReal ((ε : ℝ) / 8)) := add_assoc _ _ _
    _ ≤ bvVar u U + (ε : ℝ≥0∞) := by
        refine add_le_add_right ?_ _
        rw [← ofReal_add (by positivity) (by positivity)]
        have hsum : (ε : ℝ) / 2 + (ε : ℝ) / 8 ≤ (ε : ℝ) := by linarith [ε.coe_nonneg]
        exact (ofReal_le_ofReal hsum).trans (by simp)
noncomputable def l35 (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : Space n) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
noncomputable def l36 (ε : ℝ) (hε : 0 < ε) : Space n → ℝ := (l35 ε hε).normed volume
noncomputable def l37 (ε : ℝ) (hε : 0 < ε) (f : Space n → ℝ) : Space n → ℝ := convolution (l36 ε hε) f (lsmul ℝ ℝ) volume
lemma l38 (ε : ℝ) (hε : 0 < ε) (x : Space n) : 0 ≤ l36 (n := n) ε hε x := (l35 (n := n) ε hε).nonneg_normed x
lemma l39 (ε : ℝ) (hε : 0 < ε) : ∫ x : Space n, l36 (n := n) ε hε x = 1 := (l35 (n := n) ε hε).integral_normed
lemma l40 (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (l36 (n := n) ε hε) := (l35 (n := n) ε hε).contDiff_normed
lemma l41 (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (l36 (n := n) ε hε) := (l35 (n := n) ε hε).hasCompactSupport_normed
lemma l42 (ε : ℝ) (hε : 0 < ε) : tsupport (l36 (n := n) ε hε) = closedBall (0 : Space n) ε := (l35 (n := n) ε hε).tsupport_normed_eq
lemma l43 (ε : ℝ) (hε : 0 < ε) : Function.support (l36 (n := n) ε hε) = ball (0 : Space n) ε := (l35 (n := n) ε hε).support_normed_eq
lemma l44 (ε : ℝ) (hε : 0 < ε) : Integrable (l36 (n := n) ε hε) volume := (l35 (n := n) ε hε).integrable_normed
lemma l45 (ε : ℝ) (hε : 0 < ε) {f : Space n → ℝ} (hf : LocallyIntegrable f volume) : ContDiff ℝ (⊤ : ℕ∞) (l37 ε hε f) := (l41 ε hε).contDiff_convolution_left _ (l40 ε hε) hf
lemma l46 (ε : ℝ) (hε : 0 < ε) {f : Space n → ℝ}
    (hf_comp : HasCompactSupport f) :
    tsupport (l37 ε hε f) ⊆
      (fun p : Space n × Space n => p.1 + p.2) '' (closedBall (0 : Space n) ε ×ˢ tsupport f) := by
  let K_sum : Set (Space n) := (fun p : Space n × Space n => p.1 + p.2) '' (closedBall (0 : Space n) ε ×ˢ tsupport f)
  have hK_comp : IsCompact K_sum := ((isCompact_closedBall (0 : Space n) ε).prod hf_comp).image (continuous_fst.add continuous_snd)
  refine closure_minimal ?_ hK_comp.isClosed
  intro z hz
  by_contra hnot
  have hzero : l37 ε hε f z = 0 := by
    show ∫ y, l36 ε hε y * f (z - y) = 0
    refine integral_eq_zero_of_ae (of_forall fun y => ?_)
    dsimp only
    by_cases hy : y ∈ closedBall (0 : Space n) ε
    · have hzy : z - y ∉ tsupport f := fun hmem =>
        hnot ⟨(y, z - y), ⟨hy, hmem⟩, add_sub_cancel y z⟩
      rw [image_eq_zero_of_notMem_tsupport hzy, mul_zero]; rfl
    · have hρ0 : l36 ε hε y = 0 := by
        have hnot_s : y ∉ tsupport (l36 ε hε) := by rw [l42]; exact hy
        exact image_eq_zero_of_notMem_tsupport hnot_s
      rw [hρ0, zero_mul]; rfl
  exact hz hzero
lemma l47 (ε : ℝ) (hε : 0 < ε) {f : Space n → ℝ}
    (hf_comp : HasCompactSupport f) : HasCompactSupport (l37 ε hε f) := by
  let K_sum : Set (Space n) := (fun p : Space n × Space n => p.1 + p.2) '' (closedBall (0 : Space n) ε ×ˢ tsupport f)
  have hK_comp : IsCompact K_sum := ((isCompact_closedBall (0 : Space n) ε).prod hf_comp).image (continuous_fst.add continuous_snd)
  exact HasCompactSupport.of_support_subset_isCompact hK_comp (subset_closure.trans (l46 ε hε hf_comp))
lemma l48 (ε : ℝ) (hε : 0 < ε) {f : Space n → ℝ} {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) (x : Space n) : |l37 ε hε f x| ≤ C := by
  show |∫ y, l36 ε hε y * f (x - y)| ≤ C
  calc |∫ y, l36 ε hε y * f (x - y)|
      ≤ ∫ y, ‖l36 ε hε y * f (x - y)‖ := by
        rw [← norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, l36 ε hε y * C := by
        refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) ((l44 ε hε).mul_const C) (of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
        exact mul_le_mul_of_nonneg_left (hf (x - y)) (l38 ε hε y)
    _ = C := by rw [integral_mul_const, l39, one_mul]
lemma l49 (ε : ℝ) (hε : 0 < ε) {g : Space n → ℝ} (hg_cont : Continuous g) {η : ℝ} (_hη : 0 ≤ η) (hosc : ∀ x y : Space n, ‖y‖ < ε → |g (x - y) - g x| ≤ η) (x : Space n) : |l37 ε hε g x - g x| ≤ η := by
  have hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closedBall (0 : Space n) ε, |g (x - y)| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space n) ε).exists_bound_of_continuousOn (hg_cont.comp (continuous_const.sub continuous_id)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun y hy => by
      simpa [norm_eq_abs] using (hM y hy).trans (le_max_left M 0)⟩
  obtain ⟨M, hM0, hM⟩ := hg_bdd
  have hint1 : Integrable (fun y => l36 ε hε y * g (x - y)) volume := by
    refine Integrable.mono' ((l44 ε hε).mul_const M) ((l40 ε hε).continuous.aestronglyMeasurable.mul (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
    by_cases hy : y ∈ closedBall (0 : Space n) ε
    · exact mul_le_mul_of_nonneg_left (hM y hy) (l38 ε hε y)
    · have h0 : l36 ε hε y = 0 := by
        have hnot : y ∉ tsupport (l36 ε hε) := by rw [l42]; exact hy
        exact image_eq_zero_of_notMem_tsupport hnot
      rw [h0]; simp
  have hint2 : Integrable (fun y : Space n => l36 (n := n) ε hε y * g x) volume := (l44 (n := n) ε hε).mul_const (g x)
  have hsub : l37 ε hε g x - g x = ∫ y, l36 ε hε y * (g (x - y) - g x) := by
    have h1 : g x = ∫ y : Space n, l36 (n := n) ε hε y * g x := by
      rw [integral_mul_const, l39, one_mul]
    conv_lhs => rw [h1]
    show (∫ y, l36 ε hε y * g (x - y)) - ∫ y, l36 ε hε y * g x = ∫ y, l36 ε hε y * (g (x - y) - g x)
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (of_forall fun y => (mul_sub _ _ _).symm)
  rw [hsub, ← norm_eq_abs]
  calc ‖∫ y, l36 ε hε y * (g (x - y) - g x)‖
      ≤ ∫ y, ‖l36 ε hε y * (g (x - y) - g x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, l36 ε hε y * η := by
        refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) ((l44 ε hε).mul_const η) (of_forall fun y => ?_)
        dsimp only
        rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
        by_cases hy : y ∈ ball (0 : Space n) ε
        · exact mul_le_mul_of_nonneg_left (hosc x y (mem_ball_zero_iff.mp hy)) (l38 ε hε y)
        · have h0 : l36 ε hε y = 0 := by
            have hnot : y ∉ Function.support (l36 ε hε) := by
              rw [l43]; exact hy
            exact notMem_support.mp hnot
          rw [h0]; simp
    _ = η := by rw [integral_mul_const, l39, one_mul]
lemma l50 (ε : ℝ) (hε : 0 < ε) {f : Space n → ℝ} (hf : Integrable f volume) : Integrable (l37 ε hε f) volume := (l44 ε hε).integrable_convolution (lsmul ℝ ℝ) hf
lemma l51 (ε : ℝ) (hε : 0 < ε) {f : Space n → ℝ} (hf : Integrable f volume) : ∫ x, ‖l37 ε hε f x‖ ≤ ∫ x, ‖f x‖ := by
  have hm_int : Integrable (l37 ε hε f) volume := l50 ε hε hf
  rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => norm_nonneg _) hm_int.norm.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => norm_nonneg _) hf.norm.aestronglyMeasurable]
  refine toReal_mono ?_ ?_
  · exact (lt_of_le_of_lt (lintegral_mono fun x => le_of_eq (ofReal_norm _)) hf.2).ne
  · calc ∫⁻ x, ofReal ‖l37 ε hε f x‖
        ≤ ∫⁻ x, ∫⁻ y, ofReal (l36 ε hε y) * ‖f (x - y)‖ₑ := by
          refine lintegral_mono fun x => ?_
          rw [ofReal_norm]
          show ‖∫ y, l36 ε hε y * f (x - y)‖ₑ ≤ _
          refine (enorm_integral_le_lintegral_enorm _).trans ?_
          refine lintegral_mono fun y => ?_
          rw [enorm_mul, ← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
      _ = ∫⁻ y, ∫⁻ x, ofReal (l36 ε hε y) * ‖f (x - y)‖ₑ := by
          refine lintegral_lintegral_swap ?_
          have h1 : AEMeasurable (fun p : Space n × Space n => ofReal (l36 ε hε p.2)) (volume.prod volume) := ((l40 ε hε).continuous.comp continuous_snd).measurable.ennreal_ofReal.aemeasurable
          have h2 : AEMeasurable (fun p : Space n × Space n => ‖f (p.1 - p.2)‖ₑ) (volume.prod volume) := by
            have hsub : MeasurePreserving (fun p : Space n × Space n => (p.1 - p.2, p.2)) (volume.prod volume) (volume.prod volume) := by
              have hshear := MeasureTheory.measurePreserving_sub_right (volume : Measure (Space n))
              refine ⟨by fun_prop, ?_⟩
              refine (Measure.prod_eq fun s t hs ht => ?_).symm
              rw [map_apply (by fun_prop) (hs.prod ht)]
              have hpre : (fun p : Space n × Space n => (p.1 - p.2, p.2)) ⁻¹' (s ×ˢ t) = {p | p.1 - p.2 ∈ s ∧ p.2 ∈ t} := rfl
              rw [hpre, Measure.prod_apply_symm (by
                exact (hs.preimage (measurable_fst.sub measurable_snd)).inter
                  (ht.preimage measurable_snd))]
              simp only [Set.preimage, mem_ofPred_eq]
              have hslice : ∀ y : Space n, volume {x : Space n | x - y ∈ s ∧ y ∈ t} = t.indicator (fun _ => volume s) y := by
                intro y
                by_cases hy : y ∈ t
                · simp only [hy, and_true, indicator_of_mem]
                  have heq : {x : Space n | x - y ∈ s} = (fun x => x - y) ⁻¹' s := rfl
                  rw [heq, (hshear y).measure_preimage hs.nullMeasurableSet]
                · simp [hy]
              simp_rw [hslice, lintegral_indicator ht, lintegral_const, restrict_apply_univ]
            have hfst : AEMeasurable (fun p : Space n × Space n => ‖f p.1‖ₑ) (volume.prod volume) := hf.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
            exact hfst.comp_quasiMeasurePreserving hsub.quasiMeasurePreserving
          exact h1.mul h2
      _ = ∫⁻ y, ofReal (l36 ε hε y) * ∫⁻ x, ‖f x‖ₑ := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul' _ _ ofReal_ne_top]
          congr 1
          exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ) y
      _ = (∫⁻ y, ofReal (l36 ε hε y)) * ∫⁻ x, ‖f x‖ₑ := lintegral_mul_const' _ _ hf.2.ne
      _ = ∫⁻ x, ofReal ‖f x‖ := by
          have hm1 : ∫⁻ y : Space n, ofReal (l36 (n := n) ε hε y) = 1 := by
            have h := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall (l38 (n := n) ε hε)) (l40 (n := n) ε hε).continuous.aestronglyMeasurable
            rw [l39 (n := n) ε hε] at h
            have hne : ∫⁻ y : Space n, ofReal (l36 (n := n) ε hε y) ≠ ⊤ := by
              have hi := (l44 (n := n) ε hε).2
              refine (lt_of_le_of_lt (lintegral_mono fun y => ?_) hi).ne
              rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 (n := n) ε hε y)]
            rw [← ofReal_toReal hne, ← h]
            simp
          rw [hm1, one_mul]
          exact lintegral_congr fun x => (ofReal_norm _).symm
lemma l52 {u : Space n → ℝ} (hu : Integrable u volume) : Tendsto (fun k : ℕ => ∫ x, ‖l37 (1 / (k + 1 : ℝ)) (by positivity) u x - u x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨g, hg_comp, hg_L1, hg_cont, hg_int⟩ := hu.exists_hasCompactSupport_integral_sub_le hδ3
  have hg_uc : UniformContinuous g := hg_comp.uniformContinuous_of_continuous hg_cont
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ closedBall (0 : Space n) R := by
    obtain ⟨R, hR⟩ := hg_comp.isBounded.subset_closedBall (0 : Space n)
    exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩
  let K : Set (Space n) := closedBall (0 : Space n) (R + 1)
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  let Mvol : ℝ := volume.real K + 1
  have hMvol_pos : 0 < Mvol := by positivity
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (δ / (3 * Mvol)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / r) 1)
  refine ⟨N, fun k hk => ?_⟩
  rw [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hε_lt_r : ε < r := by
    have hk_gt : max (1 / r) 1 < (k + 1 : ℝ) := by
      have h1 : (N : ℝ) ≤ (k : ℝ) := cast_le.mpr hk
      linarith
    have h2 : 1 / r < (k + 1 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_gt
    rw [div_lt_iff₀ hr_pos] at h2
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    linarith
  have hm_sub : ∀ x, l37 ε hε_pos u x - l37 ε hε_pos g x = l37 ε hε_pos (fun y => u y - g y) x := fun x => by
    show (∫ y, l36 ε hε_pos y * u (x - y)) - (∫ y, l36 ε hε_pos y * g (x - y)) = ∫ y, l36 ε hε_pos y * (u (x - y) - g (x - y))
    have h1 : Integrable (fun y => l36 ε hε_pos y * u (x - y)) volume := by
      have hcomp_m := l41 (n := n) ε hε_pos
      have hsub_u : Integrable (fun y => u (x - y)) volume := hu.comp_sub_left x
      obtain ⟨B, hB⟩ := hcomp_m.exists_bound_of_continuousOn (l40 ε hε_pos).continuous.continuousOn
      refine Integrable.mono' (hsub_u.norm.const_mul (max B 0)) ((l40 ε hε_pos).continuous.aestronglyMeasurable.mul hsub_u.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul]
      by_cases hy : y ∈ tsupport (l36 ε hε_pos)
      · exact mul_le_mul_of_nonneg_right ((hB y hy).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul]
        exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have h2 : Integrable (fun y => l36 ε hε_pos y * g (x - y)) volume := by
      have hsub_g : Integrable (fun y => g (x - y)) volume := hg_int.comp_sub_left x
      obtain ⟨B, hB⟩ := (l41 ε hε_pos).exists_bound_of_continuousOn (l40 ε hε_pos).continuous.continuousOn
      refine Integrable.mono' (hsub_g.norm.const_mul (max B 0)) ((l40 ε hε_pos).continuous.aestronglyMeasurable.mul hsub_g.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul]
      by_cases hy : y ∈ tsupport (l36 ε hε_pos)
      · exact mul_le_mul_of_nonneg_right ((hB y hy).trans (le_max_left _ _)) (norm_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul]
        exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (of_forall fun y => (mul_sub _ _ _).symm)
  have hterm1 : ∫ x, ‖l37 ε hε_pos (fun y => u y - g y) x‖ ≤ δ / 3 := (l51 ε hε_pos (hu.sub hg_int)).trans hg_L1
  have hterm2 : ∫ x, ‖l37 ε hε_pos g x - g x‖ < δ / 3 := by
    have hsupp : ∀ x ∉ K, ‖l37 ε hε_pos g x - g x‖ = 0 := by
      intro x hx
      have hgx : g x = 0 := by
        refine image_eq_zero_of_notMem_tsupport (fun hmem => hx ?_)
        exact closedBall_subset_closedBall (by linarith) (hR_sub hmem)
      have hmx : l37 ε hε_pos g x = 0 := by
        refine image_eq_zero_of_notMem_tsupport (fun hmem => hx ?_)
        obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := l46 ε hε_pos hg_comp hmem
        rw [mem_closedBall_zero_iff]
        calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
          _ ≤ ε + R := add_le_add (mem_closedBall_zero_iff.mp ha) (mem_closedBall_zero_iff.mp (hR_sub hb))
          _ ≤ R + 1 := by linarith
      simp [hgx, hmx]
    have hpt : ∀ x, ‖l37 ε hε_pos g x - g x‖ ≤ K.indicator (fun _ => δ / (3 * Mvol)) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, norm_eq_abs]
        refine l49 ε hε_pos hg_cont (by positivity) (fun z y hy => ?_) x
        have hd : dist (z - y) z < r := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hy.trans hε_lt_r
        exact (dist_eq (g (z - y)) (g z) ▸ hr_uc hd).le
      · rw [indicator_of_notMem hx, hsupp x hx]
    have hint_rhs : Integrable (K.indicator (fun _ => δ / (3 * Mvol))) volume := (integrableOn_const hK_fin.ne).integrable_indicator isClosed_closedBall.measurableSet
    calc ∫ x, ‖l37 ε hε_pos g x - g x‖
        ≤ ∫ x, K.indicator (fun _ => δ / (3 * Mvol)) x := integral_mono ((l50 ε hε_pos hg_int).sub hg_int).norm hint_rhs hpt
      _ = volume.real K * (δ / (3 * Mvol)) := by
          rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul]
      _ < Mvol * (δ / (3 * Mvol)) := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          dsimp only [Mvol]; linarith
      _ = δ / 3 := by field_simp [hMvol_pos.ne']
  have hterm3 : ∫ x, ‖g x - u x‖ ≤ δ / 3 := by
    have : (fun x => ‖g x - u x‖) = (fun x => ‖u x - g x‖) := funext fun x => norm_sub_rev _ _
    rw [this]; exact hg_L1
  have htri : ∫ x, ‖l37 ε hε_pos u x - u x‖ ≤ (∫ x, ‖l37 ε hε_pos (fun y => u y - g y) x‖) + (∫ x, ‖l37 ε hε_pos g x - g x‖) + (∫ x, ‖g x - u x‖) := by
    have hi1 : Integrable (fun x => ‖l37 ε hε_pos (fun y => u y - g y) x‖) volume := (l50 ε hε_pos (hu.sub hg_int)).norm
    have hi2 : Integrable (fun x => ‖l37 ε hε_pos g x - g x‖) volume := ((l50 ε hε_pos hg_int).sub hg_int).norm
    have hi3 : Integrable (fun x => ‖g x - u x‖) volume := (hg_int.sub hu).norm
    calc ∫ x, ‖l37 ε hε_pos u x - u x‖
        ≤ ∫ x, ((‖l37 ε hε_pos (fun y => u y - g y) x‖ + ‖l37 ε hε_pos g x - g x‖) + ‖g x - u x‖) := by
          refine integral_mono (f := fun x => ‖l37 ε hε_pos u x - u x‖) ((l50 ε hε_pos hu).sub hu).norm ((hi1.add hi2).add hi3) fun x => ?_
          have hsplit : l37 ε hε_pos u x - u x = (l37 ε hε_pos (fun y => u y - g y) x + (l37 ε hε_pos g x - g x)) + (g x - u x) := by
            rw [← hm_sub x]; ring
          dsimp only
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = (∫ x, (‖l37 ε hε_pos (fun y => u y - g y) x‖ + ‖l37 ε hε_pos g x - g x‖)) + ∫ x, ‖g x - u x‖ := integral_add (hi1.add hi2) hi3
      _ = (∫ x, ‖l37 ε hε_pos (fun y => u y - g y) x‖) + (∫ x, ‖l37 ε hε_pos g x - g x‖) + ∫ x, ‖g x - u x‖ := by
          rw [integral_add hi1 hi2]
  linarith
lemma l53 {u : Space n → ℝ} (hu : Integrable u volume) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂volume, Tendsto (fun j => l37 (1 / ((φ j : ℝ) + 1)) (by positivity) u x) atTop (𝓝 (u x)) := by
  have hL1 := l52 hu
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∫ x, ‖l37 (1 / ((k : ℝ) + 1)) (by positivity) u x - u x‖ < (1 / 2 : ℝ) ^ j := by
    intro j
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL1) ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have h := hN k hk
    rwa [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
  choose N hN using hex
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j prev => max (prev + 1) (N (j + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (le_max_left _ _)
  have hφ_ge : ∀ j, N j ≤ φ j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hε_pos : ∀ j : ℕ, (0 : ℝ) < 1 / ((Nat.cast (φ j) : ℝ) + 1) := fun j => by positivity
  have hsum_fin : ∫⁻ x, ∑' j : ℕ, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ < ⊤ := by
    have hmeas : ∀ j : ℕ, AEMeasurable (fun x => ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ) volume := fun j =>
      ((l50 _ (hε_pos j) hu).sub hu).aestronglyMeasurable.enorm
    rw [lintegral_tsum hmeas]
    have hle : ∀ j : ℕ, ∫⁻ x, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ ≤ ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j
      have hint := ((l50 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) hu).sub hu).norm
      have h1 := hN j (φ j) (hφ_ge j)
      have h2 := integral_eq_lintegral_of_nonneg_ae (f := fun x => ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖) (of_forall fun _ => norm_nonneg _) ((l50 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) hu).aestronglyMeasurable.sub hu.aestronglyMeasurable).norm
      have hne : ∫⁻ x, ofReal ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ ≠ ⊤ := by
        have hlt := ((l50 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) hu).sub hu).2
        exact (lt_of_le_of_lt (lintegral_mono fun x => le_of_eq (ofReal_norm _)) hlt).ne
      have heq : ∫⁻ x, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ = ofReal (∫ x, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖) := by
        rw [h2, ofReal_toReal hne]
        exact lintegral_congr fun x => (ofReal_norm _).symm
      rw [heq]
      exact ofReal_le_ofReal h1.le
    calc ∑' j : ℕ, ∫⁻ x, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ ≤ ∑' j : ℕ, ofReal ((1 / 2 : ℝ) ^ j) := tsum_le_tsum hle
      _ = ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j := by
          refine tsum_congr fun j => ?_
          rw [ofReal_pow (by positivity), ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          simp
      _ < ⊤ := by
          rw [tsum_geometric]
          exact inv_lt_top.mpr (by norm_num)
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j =>
    ((l50 _ (hε_pos j) hu).sub hu).aestronglyMeasurable.enorm) hsum_fin.ne] with x hx
  have hsum_real : Summable (fun j => ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖) := by
    have hx' : (∑' j : ℕ, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ) ≠ ⊤ := hx.ne
    refine summable_of_sum_le (c := (∑' j : ℕ, ‖l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u x - u x‖ₑ).toReal) (fun _ => norm_nonneg _) (fun s => ?_)
    rw [← ofReal_le_ofReal_iff toReal_nonneg, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_toReal hx']
    simp_rw [ofReal_norm]
    exact ENNReal.sum_le_tsum s
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hsum_real.tendsto_atTop_zero
lemma l54 {g : Space n → ℝ} (hg : ContDiff ℝ (1 : WithTop ℕ∞) g) (hg_comp : HasCompactSupport g) (i : Fin n) : ∫ x, fderiv ℝ g x (single i 1) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e1 : Space (m + 1) ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
    let e2 : (Fin (m + 1) → ℝ) ≃ᵐ (ℝ × (Fin m → ℝ)) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    let e : Space (m + 1) ≃ᵐ (ℝ × (Fin m → ℝ)) := e1.trans e2
    have he_mp : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
    have he_symm_mp : MeasurePreserving e.symm volume volume := he_mp.symm
    let φ : Space (m + 1) → ℝ := fun x => fderiv ℝ g x (single i 1)
    have hφ_cont : Continuous φ := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hφ_comp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact hg_comp fun x hx => ?_
      by_contra hnot
      have hev : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by dsimp only [φ]; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    have hφ_int : Integrable φ volume := hφ_cont.integrable_of_hasCompactSupport hφ_comp
    have hprod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => φ (e.symm p)) volume := he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hφ_int
    have hchange : ∫ x, φ x = ∫ p : ℝ × (Fin m → ℝ), φ (e.symm p) := (he_symm_mp.integral_comp' φ).symm
    rw [hchange, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
    obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ closedBall (0 : Space (m + 1)) R := by
      obtain ⟨R, hR⟩ := hg_comp.isBounded.subset_closedBall (0 : Space (m + 1))
      exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩
    refine integral_eq_zero_of_ae (of_forall fun y => ?_)
    let γ : ℝ → Space (m + 1) := fun t => e.symm (t, y)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • single i 1 := by
      intro t
      ext j
      change (i.insertNth (α := fun _ => ℝ) t y) j = (i.insertNth (α := fun _ => ℝ) 0 y) j + t * (single i (1 : ℝ)) j
      by_cases hji : j = i
      · subst hji
        simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
        simp [Fin.succAbove_ne]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (single i 1) t := by
      intro t
      have h : γ = fun s => γ 0 + s • single i 1 := funext hγ_eq
      rw [h]
      simpa using ((hasDerivAt_id t).smul_const (single i 1)).const_add (γ 0)
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => g (γ s)) (φ (γ t)) t := fun t => by
      have hg_diff : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) := (hg.differentiable one_ne_zero (γ t)).hasFDerivAt
      exact hg_diff.comp_hasDerivAt t (hγ_deriv t)
    have hφ_zero_out : ∀ t : ℝ, R < |t| → φ (γ t) = 0 := by
      intro t ht
      have hnot : γ t ∉ tsupport g := by
        intro hmem
        have hnorm : ‖γ t‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub hmem)
        have hcoord : |t| ≤ ‖γ t‖ := by
          have hi : (γ t) i = t := by
            change i.insertNth (α := fun _ => ℝ) t y i = t; simp
          calc |t| = ‖(γ t) i‖ := by rw [hi, norm_eq_abs]
            _ ≤ ‖γ t‖ := PiLp.norm_apply_le (γ t) i
        linarith
      have hev : g =ᶠ[𝓝 (γ t)] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      dsimp only [φ]
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
    have hg_zero_out : ∀ t : ℝ, R < |t| → g (γ t) = 0 := by
      intro t ht
      have hnot : γ t ∉ tsupport g := by
        intro hmem
        have hnorm : ‖γ t‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub hmem)
        have hcoord : |t| ≤ ‖γ t‖ := by
          have hi : (γ t) i = t := by
            change i.insertNth (α := fun _ => ℝ) t y i = t; simp
          calc |t| = ‖(γ t) i‖ := by rw [hi, norm_eq_abs]
            _ ≤ ‖γ t‖ := PiLp.norm_apply_le (γ t) i
        linarith
      exact image_eq_zero_of_notMem_tsupport hnot
    have hγ_cont : Continuous γ := by
      have h : γ = fun s => γ 0 + s • single i 1 := funext hγ_eq
      rw [h]; fun_prop
    have hset_eq : ∫ t : ℝ, φ (γ t) = ∫ t in Ioc (-R - 1) (R + 1), φ (γ t) := by
      rw [← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (of_forall fun t => ?_)
      by_cases ht : t ∈ Ioc (-R - 1) (R + 1)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        have habs : R < |t| := by
          rw [mem_Ioc, not_and_or] at ht
          rcases ht with h1 | h2
          · push Not at h1
            rw [abs_of_neg (by linarith)]; linarith
          · push Not at h2
            rw [abs_of_pos (by linarith)]; linarith
        exact hφ_zero_out t habs
    dsimp only
    rw [hset_eq, ← intervalIntegral.integral_of_le (by linarith : -R - 1 ≤ R + 1)]
    have hderiv_eq : deriv (fun s => g (γ s)) = fun t => φ (γ t) :=
      funext fun t => (hcomp_deriv t).deriv
    rw [intervalIntegral.integral_congr (fun t _ => (congrFun hderiv_eq t).symm), intervalIntegral.integral_deriv_eq_sub (fun t _ => (hcomp_deriv t).differentiableAt) (by rw [hderiv_eq]; exact (hφ_cont.comp hγ_cont).intervalIntegrable _ _)]
    rw [hg_zero_out (R + 1) (by rw [abs_of_pos (by linarith)]; linarith), hg_zero_out (-R - 1) (by rw [abs_of_neg (by linarith)]; linarith), sub_self]
    rfl
lemma l55 {ψ : Space n → Space n} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcomp : HasCompactSupport ψ) : ∫ x, l24 ψ x = 0 := by
  unfold l24
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    exact l54 ((l25 hψ i).of_le (by simp)) (l26 hcomp i) i
  · intro i _
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => ψ y i) := (l25 hψ i).of_le (by simp)
    have hcont : Continuous (fun x => fderiv ℝ (fun y => ψ y i) x (single i 1)) := (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun x => fderiv ℝ (fun y => ψ y i) x (single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact (l26 hcomp i) fun x hx => ?_
      by_contra hnot
      have hev : (fun y => ψ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y i) hy
      exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    exact hcont.integrable_of_hasCompactSupport hcs
lemma l56 {f : Space n → ℝ} (hf : ContDiff ℝ (1 : WithTop ℕ∞) f) {ψ : Space n → Space n} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcomp : HasCompactSupport ψ) : ∫ x, f x * l24 ψ x = -∫ x, inner ℝ (ψ x) (gradient f x) := by
  have hterm_int : ∀ i : Fin n, Integrable (fun x => f x * fderiv ℝ (fun y => ψ y i) x (single i 1)) volume := by
    intro i
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => ψ y i) := (l25 hψ i).of_le (by simp)
    have hcont : Continuous (fun x => f x * fderiv ℝ (fun y => ψ y i) x (single i 1)) := hf.continuous.mul ((h1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hcs : HasCompactSupport (fun x => f x * fderiv ℝ (fun y => ψ y i) x (single i 1)) := by
      refine HasCompactSupport.of_support_subset_isCompact (l26 hcomp i) fun x hx => ?_
      by_contra hnot
      have hev : (fun y => ψ y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y i) hy
      exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
    exact hcont.integrable_of_hasCompactSupport hcs
  have hgrad_int : ∀ i : Fin n, Integrable (fun x => (ψ x i) * (gradient f x i)) volume := by
    intro i
    have hcg : Continuous (gradient f) := (toDual ℝ (Space n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
    have hcont : Continuous (fun x => (ψ x i) * (gradient f x i)) := (l25 hψ i).continuous.mul ((proj (𝕜 := ℝ) (ι := Fin n) i).continuous.comp hcg)
    have hcs : HasCompactSupport (fun x => (ψ x i) * (gradient f x i)) := (l26 hcomp i).mul_right
    exact hcont.integrable_of_hasCompactSupport hcs
  have hsumL : ∫ x, f x * l24 ψ x = ∑ i : Fin n, ∫ x, f x * fderiv ℝ (fun y => ψ y i) x (single i 1) := by
    simp_rw [l24, mul_sum]
    exact integral_finsetSum _ fun i _ => hterm_int i
  have hsumR : ∫ x, inner ℝ (ψ x) (gradient f x) = ∑ i : Fin n, ∫ x, (ψ x i) * (gradient f x i) := by
    rw [← integral_finsetSum _ fun i _ => hgrad_int i]
    refine integral_congr_ae (of_forall fun x => ?_)
    dsimp only
    rw [inner_apply]
    refine sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hsumL, hsumR, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => ψ y i) := (l25 hψ i).of_le (by simp)
  have hprod_c1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => f y * ψ y i) := hf.mul h1
  have hprod_cs : HasCompactSupport (fun y => f y * ψ y i) := (l26 hcomp i).mul_left
  have hzero := l54 hprod_c1 hprod_cs i
  have hleib : ∀ x, fderiv ℝ (fun y => f y * ψ y i) x (single i 1) = f x * fderiv ℝ (fun y => ψ y i) x (single i 1) + (ψ x i) * (gradient f x i) := by
    intro x
    have hdf : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable one_ne_zero x).hasFDerivAt
    have hdψ : HasFDerivAt (fun y => ψ y i) (fderiv ℝ (fun y => ψ y i) x) x := (h1.differentiable one_ne_zero x).hasFDerivAt
    have hdmul := hdf.mul hdψ
    change (fderiv ℝ (f * fun y => ψ y i) x) (single i 1) = _
    rw [hdmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hgi : (gradient f x) i = fderiv ℝ f x (single i 1) := by
      have hin : inner ℝ (gradient f x) (single i 1) = fderiv ℝ f x (single i 1) := inner_gradient_left
      rw [← hin, EuclideanSpace.inner_single_right]
      simp
    rw [hgi]
  simp_rw [hleib] at hzero
  rw [integral_add (hterm_int i) (hgrad_int i)] at hzero
  linarith
lemma l57 {f : Space n → ℝ} (hf : ContDiff ℝ (1 : WithTop ℕ∞) f) {U : Set (Space n)} (hU : MeasurableSet U) : bvVar f U ≤ ∫⁻ x in U, ‖gradient f x‖ₑ := by
  unfold bvVar
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hcomp => iSup_le fun hsub => iSup_le fun hnorm => ?_
  rw [l56 hf hψ hcomp, neg_neg]
  calc ofReal (∫ x, inner ℝ (ψ x) (gradient f x)) ≤ ofReal (‖∫ x, inner ℝ (ψ x) (gradient f x)‖) := ofReal_le_ofReal (le_trans (le_abs_self _) (by rw [norm_eq_abs]))
    _ = ‖∫ x, inner ℝ (ψ x) (gradient f x)‖ₑ := ofReal_norm _
    _ ≤ ∫⁻ x, ‖inner ℝ (ψ x) (gradient f x)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x, U.indicator (fun y => ‖gradient f y‖ₑ) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, ← ofReal_norm, ← ofReal_norm]
          refine ofReal_le_ofReal ?_
          exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hnorm x))
        · rw [indicator_of_notMem hx]
          have hnot : x ∉ tsupport ψ := fun hmem => hx (hsub hmem)
          rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_left, enorm_zero]
    _ = ∫⁻ x in U, ‖gradient f x‖ₑ := lintegral_indicator hU _
lemma l58 {f : Space n → ℝ}
    (hf : ContDiff ℝ (1 : WithTop ℕ∞) f) :
    bvVar f univ ≤ ∫⁻ x, ‖gradient f x‖ₑ := by
  simpa using l57 hf MeasurableSet.univ
lemma l59 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    (ε : ℝ) (hε : 0 < ε) (x : Space n) :
    gradient (l37 ε hε u) x = ∫ y, l36 ε hε (x - y) • l12 Du y ∂Du.variation := by
  have : IsFiniteMeasure Du.variation := hu.1
  let ρ : Space n → ℝ := l36 ε hε
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := l40 ε hε
  have hρ_c1 : ContDiff ℝ (1 : WithTop ℕ∞) ρ := hρ_smooth.of_le (by simp)
  have hρ_cs : HasCompactSupport ρ := l41 ε hε
  have hfderiv : HasFDerivAt (l37 ε hε u) (convolution (fderiv ℝ ρ) u (precompL (Space n) (lsmul ℝ ℝ)) volume x) x := hρ_cs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ_c1 hu_loc x
  let φ : Space n → ℝ := fun z => ρ (x - z)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ := hρ_smooth.comp (contDiff_const.sub contDiff_id)
  have hφ_cs : HasCompactSupport φ := hρ_cs.comp_homeomorph (Homeomorph.subLeft x)
  have hφ_int : Integrable φ Du.variation := hφ_smooth.continuous.integrable_of_hasCompactSupport hφ_cs
  have hweak := hu.2 φ hφ_smooth hφ_cs
  rw [l23 Du hφ_int] at hweak
  have hgrad_φ : ∀ z, gradient φ z = -(gradient ρ (x - z)) := by
    intro z
    ext i
    have hdiff_ρ : HasFDerivAt ρ (fderiv ℝ ρ (x - z)) (x - z) := (hρ_c1.differentiable one_ne_zero (x - z)).hasFDerivAt
    have hdiff_sub : HasFDerivAt (fun y : Space n => x - y) (-(ContinuousLinearMap.id ℝ (Space n))) z := by
      have h : HasFDerivAt (fun y : Space n => x - y) ((0 : Space n →L[ℝ] Space n) - ContinuousLinearMap.id ℝ (Space n)) z := (hasFDerivAt_const x z).sub (hasFDerivAt_id z)
      rwa [zero_sub] at h
    have hdiff_φ : HasFDerivAt φ ((fderiv ℝ ρ (x - z)).comp (-(ContinuousLinearMap.id ℝ (Space n)))) z := hdiff_ρ.comp z hdiff_sub
    have h1 : (gradient φ z) i = fderiv ℝ φ z (single i 1) := by
      have hin : inner ℝ (gradient φ z) (single i 1) = fderiv ℝ φ z (single i 1) := inner_gradient_left
      rw [← hin, EuclideanSpace.inner_single_right]; simp
    have h2 : (gradient ρ (x - z)) i = fderiv ℝ ρ (x - z) (single i 1) := by
      have hin : inner ℝ (gradient ρ (x - z)) (single i 1) = fderiv ℝ ρ (x - z) (single i 1) := inner_gradient_left
      rw [← hin, EuclideanSpace.inner_single_right]; simp
    rw [neg_apply, h1, h2, hdiff_φ.fderiv]
    simp
  have hweak_neg : ∫ z, u z • gradient ρ (x - z) = ∫ y, ρ (x - y) • l12 Du y ∂Du.variation := by
    have h1 : ∫ z, u z • gradient φ z = -(∫ z, u z • gradient ρ (x - z)) := by
      rw [← integral_neg]
      refine integral_congr_ae (of_forall fun z => ?_)
      dsimp only
      rw [hgrad_φ z, smul_neg]
    rw [h1] at hweak
    exact neg_inj.mp hweak
  rw [← hweak_neg]
  ext i
  have hL : (gradient (l37 ε hε u) x) i = fderiv ℝ (l37 ε hε u) x (single i 1) := by
    have hin : inner ℝ (gradient (l37 ε hε u) x) (single i 1) = fderiv ℝ (l37 ε hε u) x (single i 1) := inner_gradient_left
    rw [← hin, EuclideanSpace.inner_single_right]; simp
  rw [hL, hfderiv.fderiv]
  let L_ev : (Space n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (single i 1)
  have hint_conv : Integrable (fun y => precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (u (x - y))) volume := by
    have hcont_df : Continuous (fderiv ℝ ρ) := hρ_c1.continuous_fderiv one_ne_zero
    have hcs_df : HasCompactSupport (fderiv ℝ ρ) := by
      refine HasCompactSupport.of_support_subset_isCompact hρ_cs fun y hy => ?_
      by_contra hnot
      have hev : ρ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      exact hy (by rw [hev.fderiv_eq]; ext v; rw [fderiv_const_apply])
    have hloc_sub : LocallyIntegrable (fun y => u (x - y)) volume := by
      intro y
      obtain ⟨s, hs, hint⟩ := hu_loc (x - y)
      have hmp : MeasurePreserving (fun z : Space n => x - z) volume volume := measurePreserving_sub_left volume x
      refine ⟨(fun z : Space n => x - z) ⁻¹' s, (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds hs, ?_⟩
      exact (hmp.integrableOn_comp_preimage (Homeomorph.subLeft x).measurableEmbedding).mpr hint
    have hsm := l27 hloc_sub hcont_df hcs_df
    refine hsm.congr (of_forall fun y => ?_)
    ext v
    simp [precompL, mul_comm]
  have hcomm := L_ev.integral_comp_comm hint_conv
  change L_ev (∫ y, precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (u (x - y))) = (∫ z, u z • gradient ρ (x - z)) i
  rw [← hcomm]
  have hsub_eq : ∫ y, L_ev (precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (u (x - y))) = ∫ z, u z * fderiv ℝ ρ (x - z) (single i 1) := by
    have h1 := integral_sub_left_eq_self (fun y => u (x - y) * fderiv ℝ ρ y (single i 1)) volume x
    have h2 : (fun y => L_ev (precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (u (x - y)))) = fun y => u (x - y) * fderiv ℝ ρ y (single i 1) := by
      ext y; simp [L_ev, precompL, mul_comm]
    rw [h2, ← h1]
    refine integral_congr_ae (of_forall fun z => ?_)
    simp
  rw [hsub_eq]
  have hint_grad : Integrable (fun z => u z • gradient ρ (x - z)) volume := by
    have hcg : Continuous (fun z => gradient ρ (x - z)) := ((toDual ℝ (Space n)).symm.continuous.comp (hρ_c1.continuous_fderiv one_ne_zero)).comp (continuous_const.sub continuous_id)
    have hcsg : HasCompactSupport (fun z => gradient ρ (x - z)) := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_cs fun z hz => ?_
      by_contra hnot
      have hev : φ =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      have h0 : gradient φ z = 0 := by
        show (toDual ℝ (Space n)).symm (fderiv ℝ φ z) = 0
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
      rw [hgrad_φ z, neg_eq_zero] at h0
      exact hz h0
    exact l27 hu_loc hcg hcsg
  have hcomm2 := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hint_grad
  change _ = (proj (𝕜 := ℝ) (ι := Fin n) i) (∫ z, u z • gradient ρ (x - z))
  rw [← hcomm2]
  refine integral_congr_ae (of_forall fun z => ?_)
  show u z * fderiv ℝ ρ (x - z) (single i 1) = (u z • gradient ρ (x - z)) i
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hin : inner ℝ (gradient ρ (x - z)) (single i 1) = fderiv ℝ ρ (x - z) (single i 1) := inner_gradient_left
  rw [← hin, EuclideanSpace.inner_single_right]; simp
lemma l60 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    (ε : ℝ) (hε : 0 < ε) :
    ∫⁻ x, ‖gradient (l37 ε hε u) x‖ₑ ≤ Du.variation univ := by
  have : IsFiniteMeasure Du.variation := hu.1
  calc ∫⁻ x, ‖gradient (l37 ε hε u) x‖ₑ ≤ ∫⁻ x, ∫⁻ y, ofReal (l36 ε hε (x - y)) ∂Du.variation := by
        refine lintegral_mono fun x => ?_
        rw [l59 hu_loc hu ε hε x]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        refine lintegral_mono_ae ?_
        filter_upwards [l21 Du] with y hy
        rw [← ofReal_norm, norm_smul, norm_eq_abs, abs_of_nonneg (l38 ε hε _)]
        exact ofReal_le_ofReal (mul_le_of_le_one_right (l38 ε hε _) hy)
    _ = ∫⁻ y, (∫⁻ x, ofReal (l36 ε hε (x - y)) ∂volume) ∂Du.variation := by
        refine lintegral_lintegral_swap ?_
        exact (((l40 ε hε).continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aemeasurable
    _ = ∫⁻ y, (1 : ℝ≥0∞) ∂Du.variation := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_sub_right_eq_self (fun x => ofReal (l36 (n := n) ε hε x)) y]
        have h := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall (l38 (n := n) ε hε)) (l40 (n := n) ε hε).continuous.aestronglyMeasurable
        rw [l39 (n := n) ε hε] at h
        have hne : ∫⁻ x : Space n, ofReal (l36 (n := n) ε hε x) ≠ ⊤ := by
          have hi := (l44 (n := n) ε hε).2
          refine (lt_of_le_of_lt (lintegral_mono fun x => ?_) hi).ne
          rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 (n := n) ε hε x)]
        rw [← ofReal_toReal hne, ← h]
        simp
    _ = Du.variation univ := by simp
private lemma l61 {ν ν₁ ν₂ : Measure (Space n)} [IsFiniteMeasure ν] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {g : Space n → ℝ} (hg : Integrable g ν)
    (hset : ∀ s : Set (Space n), MeasurableSet s → ∫ x in s, g x ∂ν = ν₁.real s - ν₂.real s)
    {φ : Space n → ℝ} (hφ_cont : Continuous φ) (hφ_comp : HasCompactSupport φ) :
    ∫ x, φ x * g x ∂ν = ∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂ := by
  have hnonneg : ∀ ψ : Space n → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) → ∫ x, ψ x * g x ∂ν = ∫ x, ψ x ∂ν₁ - ∫ x, ψ x ∂ν₂ := by
    intro ψ hψ_cont hψ_comp hψ_nn
    obtain ⟨B, hB_pos, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x, ψ x ≤ B := by
      obtain ⟨C, hC⟩ := hψ_comp.exists_bound_of_continuousOn hψ_cont.continuousOn
      refine ⟨max C 0 + 1, by positivity, fun x => ?_⟩
      by_cases hx : x ∈ tsupport ψ
      · have h1 := hC x hx
        rw [norm_eq_abs, abs_of_nonneg (hψ_nn x)] at h1
        linarith [le_max_left C 0]
      · rw [image_eq_zero_of_notMem_tsupport hx]; positivity
    let step : ℕ → Space n → ℝ := fun k x =>
      ∑ j ∈ Finset.Icc 1 (Nat.ceil (B * (2 : ℝ) ^ k)), ((2 : ℝ) ^ k)⁻¹ * ({y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y}.indicator (fun _ => (1 : ℝ)) x)
    have hstep_eq : ∀ k : ℕ, ∫ x, step k x * g x ∂ν = ∫ x, step k x ∂ν₁ - ∫ x, step k x ∂ν₂ := by
      intro k
      let N := Nat.ceil (B * (2 : ℝ) ^ k)
      have hterm_int : ∀ j ∈ Finset.Icc 1 N, Integrable (fun x => (((2 : ℝ) ^ k)⁻¹ * ({y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y}.indicator (fun _ => (1 : ℝ)) x)) * g x) ν := by
        intro j _
        have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
        refine Integrable.mono' (hg.norm.const_mul (((2 : ℝ) ^ k)⁻¹)) ((measurable_const.mul (measurable_const.indicator hms)).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, norm_mul, norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        by_cases hx : (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ x
        · simp [hx]
        · simp [hx]
      have hterm_int1 : ∀ j ∈ Finset.Icc 1 N, Integrable (fun x => ((2 : ℝ) ^ k)⁻¹ * ({y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y}.indicator (fun _ => (1 : ℝ)) x)) ν₁ := by
        intro j _
        have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
        exact ((integrableOn_const (measure_ne_top _ _)).integrable_indicator hms).const_mul _
      have hterm_int2 : ∀ j ∈ Finset.Icc 1 N, Integrable (fun x => ((2 : ℝ) ^ k)⁻¹ * ({y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y}.indicator (fun _ => (1 : ℝ)) x)) ν₂ := by
        intro j _
        have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
        exact ((integrableOn_const (measure_ne_top _ _)).integrable_indicator hms).const_mul _
      have hL : ∫ x, step k x * g x ∂ν = ∑ j ∈ Finset.Icc 1 N, ((2 : ℝ) ^ k)⁻¹ * ∫ x in {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y}, g x ∂ν := by
        simp_rw [step, Finset.sum_mul]
        rw [integral_finsetSum _ hterm_int]
        refine sum_congr rfl fun j _ => ?_
        have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
        rw [← integral_indicator hms, ← integral_const_mul]
        refine integral_congr_ae (of_forall fun x => ?_)
        by_cases hx : (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ x <;> simp [hx]
      have hR1 : ∫ x, step k x ∂ν₁ = ∑ j ∈ Finset.Icc 1 N, ((2 : ℝ) ^ k)⁻¹ * ν₁.real {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := by
        simp_rw [step]
        rw [integral_finsetSum _ hterm_int1]
        refine sum_congr rfl fun j _ => ?_
        have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
        rw [integral_const_mul, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]
      have hR2 : ∫ x, step k x ∂ν₂ = ∑ j ∈ Finset.Icc 1 N, ((2 : ℝ) ^ k)⁻¹ * ν₂.real {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := by
        simp_rw [step]
        rw [integral_finsetSum _ hterm_int2]
        refine sum_congr rfl fun j _ => ?_
        have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
        rw [integral_const_mul, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one]
      rw [hL, hR1, hR2, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have hms : MeasurableSet {y | (j : ℝ) * ((2 : ℝ) ^ k)⁻¹ ≤ ψ y} := measurableSet_le measurable_const hψ_cont.measurable
      rw [hset _ hms, mul_sub]
    have hstep_close : ∀ k x, |step k x - ψ x| ≤ ((2 : ℝ) ^ k)⁻¹ := by
      intro k x
      let p : ℝ := (2 : ℝ) ^ k
      have hp : 0 < p := by positivity
      let m : ℕ := Nat.floor (ψ x * p)
      have hm_le_N : m ≤ Nat.ceil (B * p) := by
        have h1 : (m : ℝ) ≤ ψ x * p := Nat.floor_le (mul_nonneg (hψ_nn x) hp.le)
        have h2 : ψ x * p ≤ B * p := mul_le_mul_of_nonneg_right (hB x) hp.le
        have h3 : B * p ≤ (Nat.ceil (B * p) : ℝ) := le_ceil _
        exact cast_le.mp (h1.trans (h2.trans h3))
      have hsum_val : step k x = (m : ℝ) * p⁻¹ := by
        dsimp only [step]
        have hiff : ∀ j : ℕ, (j : ℝ) * p⁻¹ ≤ ψ x ↔ j ≤ m := by
          intro j
          rw [← le_div_iff₀ (inv_pos.mpr hp), div_inv_eq_mul]
          exact (Nat.le_floor_iff (mul_nonneg (hψ_nn x) hp.le)).symm
        have hsum_ind : ∑ j ∈ Finset.Icc 1 (Nat.ceil (B * p)), p⁻¹ * ({y | (j : ℝ) * p⁻¹ ≤ ψ y}.indicator (fun _ => (1 : ℝ)) x) = ∑ j ∈ Finset.Icc 1 (Nat.ceil (B * p)), if j ≤ m then p⁻¹ else 0 := by
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j ≤ m
          · have hmem : (j : ℝ) * p⁻¹ ≤ ψ x := (hiff j).mpr hj
            simp [hj, hmem]
          · have hnot : ¬ ((j : ℝ) * p⁻¹ ≤ ψ x) := fun h => hj ((hiff j).mp h)
            simp [hj, hnot]
        rw [hsum_ind, Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : (Finset.Icc 1 (Nat.ceil (B * p))).filter (· ≤ m) = Finset.Icc 1 m := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
        rw [hfilt, Nat.card_Icc]
        simp
      rw [hsum_val]
      have hlo : (m : ℝ) ≤ ψ x * p := Nat.floor_le (mul_nonneg (hψ_nn x) hp.le)
      have hhi : ψ x * p < (m : ℝ) + 1 := Nat.lt_floor_add_one (ψ x * p)
      have hlo' : (m : ℝ) * p⁻¹ ≤ ψ x := by
        rwa [← le_div_iff₀ (inv_pos.mpr hp), div_inv_eq_mul]
      have hhi' : ψ x < ((m : ℝ) + 1) * p⁻¹ := by
        rwa [← div_lt_iff₀ (inv_pos.mpr hp), div_inv_eq_mul]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo')]
      linarith
    have hψ_int1 : Integrable ψ ν₁ := hψ_cont.integrable_of_hasCompactSupport hψ_comp
    have hψ_int2 : Integrable ψ ν₂ := hψ_cont.integrable_of_hasCompactSupport hψ_comp
    have hψg_int : Integrable (fun x => ψ x * g x) ν := by
      refine Integrable.mono' (hg.norm.const_mul B) (hψ_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [norm_mul, norm_eq_abs, abs_of_nonneg (hψ_nn x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    have hstep_int_g : ∀ k, Integrable (fun x => step k x * g x) ν := by
      intro k
      refine Integrable.mono' (hg.norm.const_mul (B + 1)) ?_ ?_
      · have hm : Measurable (step k) := Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (measurable_const.indicator (measurableSet_le measurable_const hψ_cont.measurable))
        exact hm.aestronglyMeasurable.mul hg.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_mul, norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hcl := hstep_close k x
        have hp1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have h1 : |step k x| ≤ |ψ x| + |step k x - ψ x| := by
          have := abs_add_le (ψ x) (step k x - ψ x)
          simpa using this
        rw [abs_of_nonneg (hψ_nn x)] at h1
        linarith [hB x]
    have hstep_int_m : ∀ (μ : Measure (Space n)) [IsFiniteMeasure μ] (k : ℕ), Integrable (step k) μ := by
      intro μ _ k
      refine Integrable.mono' (integrable_const (B + 1)) ?_ ?_
      · have hm : Measurable (step k) := Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (measurable_const.indicator (measurableSet_le measurable_const hψ_cont.measurable))
        exact hm.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_eq_abs]
        have hcl := hstep_close k x
        have hp1 : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have h1 : |step k x| ≤ |ψ x| + |step k x - ψ x| := by
          have := abs_add_le (ψ x) (step k x - ψ x)
          simpa using this
        rw [abs_of_nonneg (hψ_nn x)] at h1
        linarith [hB x]
    have hlimL : Tendsto (fun k => ∫ x, step k x * g x ∂ν) atTop (𝓝 (∫ x, ψ x * g x ∂ν)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M_g : ℝ := (∫ x, ‖g x‖ ∂ν) + 1
      have hMg_pos : 0 < M_g := by positivity
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hMg_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq, ← integral_sub (hstep_int_g k) hψg_int]
      calc |∫ x, (step k x * g x - ψ x * g x) ∂ν|
          ≤ ∫ x, ‖step k x * g x - ψ x * g x‖ ∂ν := by
            rw [← norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x, ((2 : ℝ) ^ k)⁻¹ * ‖g x‖ ∂ν := by
            refine integral_mono ((hstep_int_g k).sub hψg_int).norm (hg.norm.const_mul _) fun x => ?_
            rw [← sub_mul, norm_mul, norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hstep_close k x) (norm_nonneg _)
        _ = ((2 : ℝ) ^ k)⁻¹ * ∫ x, ‖g x‖ ∂ν := integral_const_mul _ _
        _ ≤ ((2 : ℝ) ^ N)⁻¹ * ∫ x, ‖g x‖ ∂ν := by
            refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _)
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
        _ < (ε / M_g) * M_g := by
            have hpow : ((2 : ℝ) ^ N)⁻¹ = (1 / 2 : ℝ) ^ N := by rw [one_div, inv_pow]
            rw [hpow]
            calc (1 / 2 : ℝ) ^ N * ∫ x, ‖g x‖ ∂ν ≤ (1 / 2 : ℝ) ^ N * M_g := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  dsimp only [M_g]; linarith
              _ < (ε / M_g) * M_g := mul_lt_mul_of_pos_right hN hMg_pos
        _ = ε := div_mul_cancel₀ ε hMg_pos.ne'
    have hlim_m : ∀ (μ : Measure (Space n)) [IsFiniteMeasure μ], Integrable ψ μ → Tendsto (fun k => ∫ x, step k x ∂μ) atTop (𝓝 (∫ x, ψ x ∂μ)) := by
      intro μ _ hψμ
      rw [Metric.tendsto_atTop]
      intro ε hε
      let M_μ : ℝ := μ.real univ + 1
      have hMμ_pos : 0 < M_μ := by positivity
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hMμ_pos) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun k hk => ?_⟩
      rw [dist_eq, ← integral_sub (hstep_int_m μ k) hψμ]
      calc |∫ x, (step k x - ψ x) ∂μ|
          ≤ ∫ x, ‖step k x - ψ x‖ ∂μ := by
            rw [← norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _x, ((2 : ℝ) ^ k)⁻¹ ∂μ := by
            refine integral_mono ((hstep_int_m μ k).sub hψμ).norm (integrable_const _) fun x => ?_
            rw [norm_eq_abs]; exact hstep_close k x
        _ = μ.real univ * ((2 : ℝ) ^ k)⁻¹ := by rw [integral_const, smul_eq_mul]
        _ ≤ M_μ * ((2 : ℝ) ^ N)⁻¹ := by
            refine mul_le_mul (by dsimp only [M_μ]; linarith) ?_ (by positivity) hMμ_pos.le
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
        _ < M_μ * (ε / M_μ) := by
            have hpow : ((2 : ℝ) ^ N)⁻¹ = (1 / 2 : ℝ) ^ N := by rw [one_div, inv_pow]
            rw [hpow]
            exact mul_lt_mul_of_pos_left hN hMμ_pos
        _ = ε := mul_div_cancel₀ ε hMμ_pos.ne'
    have hlimR : Tendsto (fun k => ∫ x, step k x ∂ν₁ - ∫ x, step k x ∂ν₂) atTop (𝓝 (∫ x, ψ x ∂ν₁ - ∫ x, ψ x ∂ν₂)) := (hlim_m ν₁ hψ_int1).sub (hlim_m ν₂ hψ_int2)
    have hlimL' : Tendsto (fun k => ∫ x, step k x ∂ν₁ - ∫ x, step k x ∂ν₂) atTop (𝓝 (∫ x, ψ x * g x ∂ν)) := by
      simpa only [← hstep_eq] using hlimL
    exact tendsto_nhds_unique hlimL' hlimR
  let φp : Space n → ℝ := fun x => max (φ x) 0
  let φm : Space n → ℝ := fun x => max (-φ x) 0
  have hφp_cont : Continuous φp := hφ_cont.max continuous_const
  have hφm_cont : Continuous φm := hφ_cont.neg.max continuous_const
  have hφp_cs : HasCompactSupport φp := HasCompactSupport.of_support_subset_isCompact hφ_comp fun x hx => by
    by_contra hnot
    exact hx (by dsimp only [φp]; rw [image_eq_zero_of_notMem_tsupport hnot]; simp)
  have hφm_cs : HasCompactSupport φm := HasCompactSupport.of_support_subset_isCompact hφ_comp fun x hx => by
    by_contra hnot
    exact hx (by dsimp only [φm]; rw [image_eq_zero_of_notMem_tsupport hnot]; simp)
  have hsplit : ∀ x, φ x = φp x - φm x := fun x => by
    dsimp only [φp, φm]
    rcases le_total 0 (φ x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hφp_int1 := hφp_cont.integrable_of_hasCompactSupport hφp_cs (μ := ν₁)
  have hφm_int1 := hφm_cont.integrable_of_hasCompactSupport hφm_cs (μ := ν₁)
  have hφp_int2 := hφp_cont.integrable_of_hasCompactSupport hφp_cs (μ := ν₂)
  have hφm_int2 := hφm_cont.integrable_of_hasCompactSupport hφm_cs (μ := ν₂)
  have hφpg_int : Integrable (fun x => φp x * g x) ν := by
    obtain ⟨C, hC⟩ := hφp_cs.exists_bound_of_continuousOn hφp_cont.continuousOn
    refine Integrable.mono' (hg.norm.const_mul (max C 0)) (hφp_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : x ∈ tsupport φp
    · exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hφmg_int : Integrable (fun x => φm x * g x) ν := by
    obtain ⟨C, hC⟩ := hφm_cs.exists_bound_of_continuousOn hφm_cont.continuousOn
    refine Integrable.mono' (hg.norm.const_mul (max C 0)) (hφm_cont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    by_cases hx : x ∈ tsupport φm
    · exact mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left _ _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul]
      exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hL : ∫ x, φ x * g x ∂ν = (∫ x, φp x * g x ∂ν) - ∫ x, φm x * g x ∂ν := by
    rw [← integral_sub hφpg_int hφmg_int]
    refine integral_congr_ae (of_forall fun x => ?_)
    dsimp only
    rw [hsplit x, sub_mul]
  have hR1 : ∫ x, φ x ∂ν₁ = (∫ x, φp x ∂ν₁) - ∫ x, φm x ∂ν₁ := by
    rw [← integral_sub hφp_int1 hφm_int1]
    exact integral_congr_ae (of_forall hsplit)
  have hR2 : ∫ x, φ x ∂ν₂ = (∫ x, φp x ∂ν₂) - ∫ x, φm x ∂ν₂ := by
    rw [← integral_sub hφp_int2 hφm_int2]
    exact integral_congr_ae (of_forall hsplit)
  rw [hL, hR1, hR2, hnonneg φp hφp_cont hφp_cs (fun _ => le_max_right _ _), hnonneg φm hφm_cont hφm_cs (fun _ => le_max_right _ _)]
  ring
theorem l62 {f : Space n → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hbv : bvVar f univ < ⊤) :
    ∃ Df : VectorMeasure (Space n) (Space n), HasFiniteWeakDerivative f Df := by
  let M : ℝ := (bvVar f univ).toReal
  have hM_nn : 0 ≤ M := toReal_nonneg
  have hM_eq : ofReal M = bvVar f univ := ofReal_toReal hbv.ne
  let L₀ : Fin n → (Space n → ℝ) → ℝ := fun i φ => -(∫ x, f x * fderiv ℝ φ x (single i 1))
  have hdiv_single : ∀ (i : Fin n) (φ : Space n → ℝ) (x : Space n), l24 (fun y => φ y • single i (1 : ℝ)) x = fderiv ℝ φ x (single i 1) := by
    intro i φ x
    unfold l24
    rw [sum_eq_single i]
    · have hfun : (fun y => (φ y • single i (1 : ℝ)) i) = φ := by
        ext y; simp
      rw [hfun]
    · intro j _ hji
      have hfun : (fun y => (φ y • single i (1 : ℝ)) j) = fun _ => (0 : ℝ) := by
        ext y; simp [hji]
      rw [hfun, fderiv_const_apply]; simp
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hL₀_bound : ∀ (i : Fin n) (φ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ (C : ℝ), 0 ≤ C → (∀ x, |φ x| ≤ C) → |L₀ i φ| ≤ M * C := by
    intro i φ hφ hcs C hC hφC
    by_cases hC0 : C = 0
    · subst hC0
      have hφ0 : φ = fun _ => 0 := funext fun x => abs_nonpos_iff.mp (hφC x)
      simp [L₀, hφ0, fderiv_const_apply]
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hside : ∀ s : ℝ, |s| = 1 → s * L₀ i φ ≤ M * C := by
        intro s hs
        let ψ : Space n → Space n := fun y => (s * C⁻¹ * φ y) • single i (1 : ℝ)
        have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := (contDiff_const.mul hφ).smul contDiff_const
        have hψ_cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact hcs fun y hy => by
            by_contra hnot
            exact hy (by dsimp only [ψ]; rw [image_eq_zero_of_notMem_tsupport hnot]; simp)
        have hψ_norm : ∀ y, ‖ψ y‖ ≤ 1 := fun y => by
          dsimp only [ψ]
          rw [norm_smul, norm_single, norm_one, mul_one, norm_eq_abs, abs_mul, abs_mul, hs, one_mul, abs_of_pos (inv_pos.mpr hCpos)]
          exact (inv_mul_le_iff₀ hCpos).mpr (by simpa using hφC y)
        have hbv_le : ofReal (-(∫ x, f x * l24 ψ x)) ≤ ofReal M := by
          rw [hM_eq]
          unfold bvVar
          exact le_iSup_of_le ψ (le_iSup_of_le hψ_smooth (le_iSup_of_le hψ_cs (le_iSup_of_le (subset_univ _) (le_iSup_of_le hψ_norm le_rfl))))
        have hdiv_eq : ∀ x, l24 ψ x = (s * C⁻¹) * fderiv ℝ φ x (single i 1) := by
          intro x
          rw [hdiv_single i (fun y => s * C⁻¹ * φ y) x]
          have hd : HasFDerivAt (fun y => (s * C⁻¹) • φ y) ((s * C⁻¹) • fderiv ℝ φ x) x := ((hφ.differentiable (by simp) x).hasFDerivAt).const_smul (s * C⁻¹)
          simpa [smul_eq_mul] using congrArg (fun L : Space n →L[ℝ] ℝ => L (single i 1)) hd.fderiv
        have hint_eq : -(∫ x, f x * l24 ψ x) = C⁻¹ * (s * L₀ i φ) := by
          dsimp only [L₀]
          simp_rw [hdiv_eq]
          have hpull : ∫ x, f x * (s * C⁻¹ * fderiv ℝ φ x (single i 1)) = (s * C⁻¹) * ∫ x, f x * fderiv ℝ φ x (single i 1) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (of_forall fun x => by ring)
          rw [hpull]; ring
        rw [hint_eq] at hbv_le
        have hreal := (ofReal_le_ofReal_iff hM_nn).mp hbv_le
        rwa [inv_mul_le_iff₀ hCpos, mul_comm C M] at hreal
      rw [abs_le]
      constructor
      · have h := hside (-1) (by norm_num); linarith
      · have h := hside 1 (by norm_num); linarith
  have hL₀_add : ∀ (i : Fin n) (φ₁ φ₂ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ₁ → HasCompactSupport φ₁ → ContDiff ℝ (⊤ : ℕ∞) φ₂ → HasCompactSupport φ₂ → L₀ i (fun x => φ₁ x + φ₂ x) = L₀ i φ₁ + L₀ i φ₂ := by
    intro i φ₁ φ₂ h1 hc1 h2 hc2
    dsimp only [L₀]
    have hint1 : Integrable (fun x => f x * fderiv ℝ φ₁ x (single i 1)) volume := by
      have hc1' : ContDiff ℝ (1 : WithTop ℕ∞) φ₁ := h1.of_le (by simp)
      have hcont : Continuous (fun x => fderiv ℝ φ₁ x (single i 1)) := (hc1'.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hcs : HasCompactSupport (fun x => fderiv ℝ φ₁ x (single i 1)) := HasCompactSupport.of_support_subset_isCompact hc1 fun x hx => by
          by_contra hnot
          have hev : φ₁ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
      simpa [smul_eq_mul] using l27 hf_loc hcont hcs
    have hint2 : Integrable (fun x => f x * fderiv ℝ φ₂ x (single i 1)) volume := by
      have hc2' : ContDiff ℝ (1 : WithTop ℕ∞) φ₂ := h2.of_le (by simp)
      have hcont : Continuous (fun x => fderiv ℝ φ₂ x (single i 1)) := (hc2'.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hcs : HasCompactSupport (fun x => fderiv ℝ φ₂ x (single i 1)) := HasCompactSupport.of_support_subset_isCompact hc2 fun x hx => by
          by_contra hnot
          have hev : φ₂ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp)
      simpa [smul_eq_mul] using l27 hf_loc hcont hcs
    have hpt : ∀ x, f x * fderiv ℝ (fun y => φ₁ y + φ₂ y) x (single i 1) = f x * fderiv ℝ φ₁ x (single i 1) + f x * fderiv ℝ φ₂ x (single i 1) := fun x => by
      have hd := ((h1.differentiable (by simp) x).hasFDerivAt).add ((h2.differentiable (by simp) x).hasFDerivAt)
      change f x * fderiv ℝ (φ₁ + φ₂) x (single i 1) = _
      rw [hd.fderiv]
      simp [mul_add]
    simp_rw [hpt]
    rw [integral_add hint1 hint2, neg_add]
  have hL₀_smul : ∀ (i : Fin n) (c : ℝ) (φ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → L₀ i (fun x => c * φ x) = c * L₀ i φ := by
    intro i c φ hφ
    dsimp only [L₀]
    have hpt : ∀ x, f x * fderiv ℝ (fun y => c * φ y) x (single i 1) = c * (f x * fderiv ℝ φ x (single i 1)) := fun x => by
      have hd := ((hφ.differentiable (by simp) x).hasFDerivAt).const_smul c
      have heq := congrArg (fun L : Space n →L[ℝ] ℝ => L (single i 1)) hd.fderiv
      simp only [smul_apply, smul_eq_mul] at heq
      change f x * fderiv ℝ (c • φ) x (single i 1) = _
      rw [heq]; ring
    simp_rw [hpt, integral_const_mul, mul_neg]
  let CC := CompactlySupportedContinuousMap (Space n) ℝ
  let seq : Fin n → CC → ℕ → ℝ := fun i g k => L₀ i (l37 (1 / (k + 1 : ℝ)) (by positivity) g)
  have hseq_cauchy : ∀ (i : Fin n) (g : CC), CauchySeq (seq i g) := by
    intro i g
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hg_uc : UniformContinuous g := g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
    obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (4 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun k hk m hm => ?_⟩
    rw [dist_eq]
    have hdiff_eq : seq i g k - seq i g m = L₀ i (fun x => l37 (1 / (k + 1 : ℝ)) (by positivity) g x + (-1 : ℝ) * l37 (1 / (m + 1 : ℝ)) (by positivity) g x) := by
      have hsk : ContDiff ℝ (⊤ : ℕ∞) (l37 (1 / (k + 1 : ℝ)) (by positivity) g) := l45 (1 / (k + 1 : ℝ)) (by positivity) g.continuous.locallyIntegrable
      have hck : HasCompactSupport (l37 (1 / (k + 1 : ℝ)) (by positivity) g) := l47 (1 / (k + 1 : ℝ)) (by positivity) g.hasCompactSupport
      have hsm : ContDiff ℝ (⊤ : ℕ∞) (l37 (1 / (m + 1 : ℝ)) (by positivity) g) := l45 (1 / (m + 1 : ℝ)) (by positivity) g.continuous.locallyIntegrable
      have hcm : HasCompactSupport (l37 (1 / (m + 1 : ℝ)) (by positivity) g) := l47 (1 / (m + 1 : ℝ)) (by positivity) g.hasCompactSupport
      rw [hL₀_add i _ _ hsk hck (contDiff_const.mul hsm) hcm.mul_left, hL₀_smul i (-1) _ hsm]
      dsimp only [seq]; ring
    rw [hdiff_eq]
    have hclose : ∀ j : ℕ, N ≤ j → ∀ x,
        |l37 (1 / (j + 1 : ℝ)) (by positivity) g x - g x| ≤ ε / (4 * (M + 1)) := by
      intro j hj x
      refine l49 (1 / (j + 1 : ℝ)) (by positivity) g.continuous (by positivity) (fun z y hy => ?_) x
      have hlt : 1 / (j + 1 : ℝ) < r := by
        have h1 : 1 / r < (j + 1 : ℝ) := by
          have : (N : ℝ) ≤ (j : ℝ) := cast_le.mpr hj
          linarith
        rw [div_lt_iff₀ hr_pos] at h1
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < j + 1)]
        linarith
      have hd : dist (z - y) z < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans hlt
      exact (dist_eq (g (z - y)) (g z) ▸ hr_uc hd).le
    have hbd : ∀ x, |l37 (1 / (k + 1 : ℝ)) (by positivity) g x + (-1 : ℝ) * l37 (1 / (m + 1 : ℝ)) (by positivity) g x| ≤ ε / (2 * (M + 1)) := fun x => by
      have h1 := hclose k hk x
      have h2 := hclose m hm x
      have heq : l37 (1 / (k + 1 : ℝ)) (by positivity) g x + (-1 : ℝ) * l37 (1 / (m + 1 : ℝ)) (by positivity) g x = (l37 (1 / (k + 1 : ℝ)) (by positivity) g x - g x) -
          (l37 (1 / (m + 1 : ℝ)) (by positivity) g x - g x) := by ring
      rw [heq]
      calc |(l37 (1 / (k + 1 : ℝ)) (by positivity) g x - g x) -
              (l37 (1 / (m + 1 : ℝ)) (by positivity) g x - g x)|
          ≤ |l37 (1 / (k + 1 : ℝ)) (by positivity) g x - g x| +
            |l37 (1 / (m + 1 : ℝ)) (by positivity) g x - g x| := abs_sub _ _
        _ ≤ ε / (4 * (M + 1)) + ε / (4 * (M + 1)) := add_le_add h1 h2
        _ = ε / (2 * (M + 1)) := by field_simp; ring
    have hsk := l45 (1 / (k + 1 : ℝ)) (by positivity) g.continuous.locallyIntegrable
    have hck := l47 (1 / (k + 1 : ℝ)) (by positivity) g.hasCompactSupport
    have hsm := l45 (1 / (m + 1 : ℝ)) (by positivity) g.continuous.locallyIntegrable
    have hcm := l47 (1 / (m + 1 : ℝ)) (by positivity) g.hasCompactSupport
    have hle := hL₀_bound i _ (hsk.add (contDiff_const.mul hsm)) (hck.add hcm.mul_left) (ε / (2 * (M + 1))) (by positivity) hbd
    have hM1 : 0 < M + 1 := by positivity
    calc |L₀ i _| ≤ M * (ε / (2 * (M + 1))) := hle
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hM1.ne']
      _ < ε := half_lt_self hε
  let Lval : Fin n → CC → ℝ := fun i g => limUnder atTop (seq i g)
  have hLval_tendsto : ∀ (i : Fin n) (g : CC), Tendsto (seq i g) atTop (𝓝 (Lval i g)) := fun i g =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hseq_cauchy i g))
  have hLval_add : ∀ (i : Fin n) (g₁ g₂ : CC), Lval i (g₁ + g₂) = Lval i g₁ + Lval i g₂ := by
    intro i g₁ g₂
    have hpt : ∀ k, seq i (g₁ + g₂) k = seq i g₁ k + seq i g₂ k := by
      intro k
      dsimp only [seq]
      have hmol : l37 (1 / (k + 1 : ℝ)) (by positivity) (g₁ + g₂ : CC) = fun x => l37 (1 / (k + 1 : ℝ)) (by positivity) g₁ x + l37 (1 / (k + 1 : ℝ)) (by positivity) g₂ x := by
        ext x
        show ∫ y, l36 (1 / (k + 1 : ℝ)) (by positivity) y * (g₁ (x - y) + g₂ (x - y)) = (∫ y, l36 (1 / (k + 1 : ℝ)) (by positivity) y * g₁ (x - y)) + ∫ y, l36 (1 / (k + 1 : ℝ)) (by positivity) y * g₂ (x - y)
        have hi1 : Integrable (fun y => l36 (1 / (k + 1 : ℝ)) (by positivity) y * g₁ (x - y)) volume := ((l40 _ _).continuous.mul (g₁.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (l41 _ _).mul_right
        have hi2 : Integrable (fun y => l36 (1 / (k + 1 : ℝ)) (by positivity) y * g₂ (x - y)) volume := ((l40 _ _).continuous.mul (g₂.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport (l41 _ _).mul_right
        rw [← integral_add hi1 hi2]
        refine integral_congr_ae (of_forall fun y => mul_add _ _ _)
      rw [hmol]
      exact hL₀_add i _ _ (l45 _ _ g₁.continuous.locallyIntegrable) (l47 _ _ g₁.hasCompactSupport) (l45 _ _ g₂.continuous.locallyIntegrable) (l47 _ _ g₂.hasCompactSupport)
    have h1 := (hLval_tendsto i (g₁ + g₂)).congr hpt
    exact tendsto_nhds_unique h1 ((hLval_tendsto i g₁).add (hLval_tendsto i g₂))
  have hLval_smul : ∀ (i : Fin n) (c : ℝ) (g : CC), Lval i (c • g) = c * Lval i g := by
    intro i c g
    have hpt : ∀ k, seq i (c • g) k = c * seq i g k := by
      intro k
      dsimp only [seq]
      have hmol : l37 (1 / (k + 1 : ℝ)) (by positivity) (c • g : CC) = fun x => c * l37 (1 / (k + 1 : ℝ)) (by positivity) g x := by
        ext x
        show ∫ y, l36 (1 / (k + 1 : ℝ)) (by positivity) y * (c * g (x - y)) = c * ∫ y, l36 (1 / (k + 1 : ℝ)) (by positivity) y * g (x - y)
        rw [← integral_const_mul]
        refine integral_congr_ae (of_forall fun y => by ring)
      rw [hmol]
      exact hL₀_smul i c _ (l45 _ _ g.continuous.locallyIntegrable)
    have h1 := (hLval_tendsto i (c • g)).congr hpt
    exact tendsto_nhds_unique h1 ((hLval_tendsto i g).const_mul c)
  have hLval_bound : ∀ (i : Fin n) (g : CC) (C : ℝ), 0 ≤ C → (∀ x, |g x| ≤ C) →
      |Lval i g| ≤ M * C := by
    intro i g C hC hgC
    refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hLval_tendsto i g)) (of_forall fun k => ?_)
    exact hL₀_bound i _ (l45 _ _ g.continuous.locallyIntegrable) (l47 _ _ g.hasCompactSupport) C hC (l48 _ _ hC hgC)
  have hLval_smooth : ∀ (i : Fin n) (g : CC), ContDiff ℝ (⊤ : ℕ∞) g → Lval i g = L₀ i g := by
    intro i g hg_sm
    refine tendsto_nhds_unique (hLval_tendsto i g) ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hg_uc : UniformContinuous g := g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
    obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc (ε / (2 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq]
    have hdiff : seq i g k - L₀ i g = L₀ i (fun x => l37 (1 / (k + 1 : ℝ)) (by positivity) g x + (-1 : ℝ) * g x) := by
      have hsk : ContDiff ℝ (⊤ : ℕ∞) (l37 (1 / (k + 1 : ℝ)) (by positivity) g) := l45 (1 / (k + 1 : ℝ)) (by positivity) g.continuous.locallyIntegrable
      have hck : HasCompactSupport (l37 (1 / (k + 1 : ℝ)) (by positivity) g) := l47 (1 / (k + 1 : ℝ)) (by positivity) g.hasCompactSupport
      rw [hL₀_add i _ _ hsk hck (contDiff_const.mul hg_sm) g.hasCompactSupport.mul_left, hL₀_smul i (-1) _ hg_sm]
      dsimp only [seq]; ring
    rw [hdiff]
    have hbd : ∀ x, |l37 (1 / (k + 1 : ℝ)) (by positivity) g x + (-1 : ℝ) * g x| ≤ ε / (2 * (M + 1)) := fun x => by
      have heq : l37 (1 / (k + 1 : ℝ)) (by positivity) g x + (-1 : ℝ) * g x = l37 (1 / (k + 1 : ℝ)) (by positivity) g x - g x := by ring
      rw [heq]
      refine l49 (1 / (k + 1 : ℝ)) (by positivity) g.continuous (by positivity) (fun z y hy => ?_) x
      have hlt : 1 / (k + 1 : ℝ) < r := by
        have h1 : 1 / r < (k + 1 : ℝ) := by
          have : (N : ℝ) ≤ (k : ℝ) := cast_le.mpr hk
          linarith
        rw [div_lt_iff₀ hr_pos] at h1
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
        linarith
      have hd : dist (z - y) z < r := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans hlt
      exact (dist_eq (g (z - y)) (g z) ▸ hr_uc hd).le
    have hle := hL₀_bound i _ ((l45 _ _ g.continuous.locallyIntegrable).add (contDiff_const.mul hg_sm)) ((l47 _ _ g.hasCompactSupport).add g.hasCompactSupport.mul_left) (ε / (2 * (M + 1))) (by positivity) hbd
    have hM1 : 0 < M + 1 := by positivity
    calc |L₀ i _| ≤ M * (ε / (2 * (M + 1))) := hle
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [hM1.ne']
      _ < ε := half_lt_self hε
  let posPart : Fin n → CC → ℝ := fun i g => sSup {r : ℝ | ∃ h : CC, 0 ≤ h ∧ h ≤ g ∧ Lval i h = r}
  have hpos_bdd : ∀ (i : Fin n) (g : CC), 0 ≤ g → BddAbove {r : ℝ | ∃ h : CC, 0 ≤ h ∧ h ≤ g ∧ Lval i h = r} := by
    intro i g _
    obtain ⟨C, hC⟩ := g.hasCompactSupport.exists_bound_of_continuousOn g.continuous.continuousOn
    refine ⟨M * max C 0, ?_⟩
    rintro r ⟨h, hh0, hhg, rfl⟩
    have hbd : ∀ x, |h x| ≤ max C 0 := fun x => by
      rw [abs_of_nonneg (hh0 x)]
      have h1 : h x ≤ g x := hhg x
      by_cases hx : x ∈ tsupport g
      · exact h1.trans ((le_abs_self _).trans ((norm_eq_abs _ ▸ hC x hx).trans (le_max_left _ _)))
      · rw [image_eq_zero_of_notMem_tsupport hx] at h1
        exact h1.trans (le_max_right _ _)
    exact (le_abs_self _).trans (hLval_bound i h (max C 0) (le_max_right _ _) hbd)
  have hpos_ne : ∀ (i : Fin n) (g : CC), 0 ≤ g → ({r : ℝ | ∃ h : CC, 0 ≤ h ∧ h ≤ g ∧ Lval i h = r}).Nonempty := by
    intro i g hg
    refine ⟨0, 0, le_rfl, hg, ?_⟩
    have h0 := hLval_smul i 0 0
    simpa using h0
  have hpos_nonneg : ∀ (i : Fin n) (g : CC), 0 ≤ g → 0 ≤ posPart i g := by
    intro i g hg
    refine le_csSup (hpos_bdd i g hg) ⟨0, le_rfl, hg, ?_⟩
    have h0 := hLval_smul i 0 0
    simpa using h0
  have hle_pos : ∀ (i : Fin n) (g : CC), 0 ≤ g → Lval i g ≤ posPart i g := fun i g hg =>
    le_csSup (hpos_bdd i g hg) ⟨g, hg, le_rfl, rfl⟩
  have hpos_bound : ∀ (i : Fin n) (g : CC) (C : ℝ), 0 ≤ C → 0 ≤ g → (∀ x, g x ≤ C) → posPart i g ≤ M * C := by
    intro i g C hC hg hgC
    refine csSup_le (hpos_ne i g hg) ?_
    rintro r ⟨h, hh0, hhg, rfl⟩
    refine (le_abs_self _).trans (hLval_bound i h C hC fun x => ?_)
    rw [abs_of_nonneg (hh0 x)]
    exact (hhg x).trans (hgC x)
  have hpos_add : ∀ (i : Fin n) (g₁ g₂ : CC), 0 ≤ g₁ → 0 ≤ g₂ → posPart i (g₁ + g₂) = posPart i g₁ + posPart i g₂ := by
    intro i g₁ g₂ hg₁ hg₂
    refine le_antisymm ?_ ?_
    · refine csSup_le (hpos_ne i (g₁ + g₂) (add_nonneg hg₁ hg₂)) ?_
      rintro r ⟨h, hh0, hhg, rfl⟩
      let h₁ : CC := h ⊓ g₁
      let h₂ : CC := h - h₁
      have hh₁0 : 0 ≤ h₁ := le_inf hh0 hg₁
      have hh₁_le : h₁ ≤ g₁ := inf_le_right
      have hh₂0 : 0 ≤ h₂ := fun x => sub_nonneg.mpr (inf_le_left (a := h) (b := g₁) x)
      have hh₂_le : h₂ ≤ g₂ := fun x => by
        change h x - min (h x) (g₁ x) ≤ g₂ x
        rcases le_total (h x) (g₁ x) with hle | hle
        · rw [min_eq_left hle, sub_self]; exact hg₂ x
        · rw [min_eq_right hle]; have := hhg x; change h x ≤ g₁ x + g₂ x at this; linarith
      have hsum : h₁ + h₂ = h := add_sub_cancel h₁ h
      rw [← hsum, hLval_add]
      exact add_le_add (le_csSup (hpos_bdd i g₁ hg₁) ⟨h₁, hh₁0, hh₁_le, rfl⟩) (le_csSup (hpos_bdd i g₂ hg₂) ⟨h₂, hh₂0, hh₂_le, rfl⟩)
    ·
      have h1 : ∀ r₁ ∈ {r : ℝ | ∃ h : CC, 0 ≤ h ∧ h ≤ g₁ ∧ Lval i h = r}, ∀ r₂ ∈ {r : ℝ | ∃ h : CC, 0 ≤ h ∧ h ≤ g₂ ∧ Lval i h = r}, r₁ + r₂ ≤ posPart i (g₁ + g₂) := by
        rintro _ ⟨h₁, hh₁0, hh₁_le, rfl⟩ _ ⟨h₂, hh₂0, hh₂_le, rfl⟩
        rw [← hLval_add]
        exact le_csSup (hpos_bdd i (g₁ + g₂) (add_nonneg hg₁ hg₂)) ⟨h₁ + h₂, add_nonneg hh₁0 hh₂0, add_le_add hh₁_le hh₂_le, rfl⟩
      have h2 : ∀ r₁ ∈ {r : ℝ | ∃ h : CC, 0 ≤ h ∧ h ≤ g₁ ∧ Lval i h = r}, r₁ + posPart i g₂ ≤ posPart i (g₁ + g₂) := by
        intro r₁ hr₁
        have hle : posPart i g₂ ≤ posPart i (g₁ + g₂) - r₁ := csSup_le (hpos_ne i g₂ hg₂) fun r₂ hr₂ => by linarith [h1 r₁ hr₁ r₂ hr₂]
        linarith
      have h3 : posPart i g₁ ≤ posPart i (g₁ + g₂) - posPart i g₂ := csSup_le (hpos_ne i g₁ hg₁) fun r₁ hr₁ => by linarith [h2 r₁ hr₁]
      linarith
  have hpos_smul : ∀ (i : Fin n) (c : ℝ), 0 ≤ c → ∀ g : CC, 0 ≤ g → posPart i (c • g) = c * posPart i g := by
    intro i c hc g hg
    by_cases hc0 : c = 0
    · subst hc0
      rw [zero_smul, zero_mul]
      refine le_antisymm ?_ (hpos_nonneg i 0 le_rfl)
      have h0 := hpos_bound i 0 0 le_rfl le_rfl (fun _ => le_rfl)
      simpa using h0
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      have hsmul_nn : ∀ {a : ℝ} {x : CC}, 0 ≤ a → 0 ≤ x → 0 ≤ a • x := fun ha hx p => mul_nonneg ha (hx p)
      have hsmul_le : ∀ {a : ℝ} {x y : CC}, 0 ≤ a → x ≤ y → a • x ≤ a • y := fun ha hxy p => mul_le_mul_of_nonneg_left (hxy p) ha
      refine le_antisymm ?_ ?_
      · refine csSup_le (hpos_ne i (c • g) (hsmul_nn hc hg)) ?_
        rintro r ⟨h, hh0, hhg, rfl⟩
        have h' : 0 ≤ c⁻¹ • h := hsmul_nn (inv_nonneg.mpr hc) hh0
        have h'le : c⁻¹ • h ≤ g := fun x => by
          change c⁻¹ * h x ≤ g x
          rw [inv_mul_le_iff₀ hcpos]
          exact hhg x
        have hval := le_csSup (hpos_bdd i g hg) ⟨c⁻¹ • h, h', h'le, rfl⟩
        rw [hLval_smul] at hval
        have hmul := mul_le_mul_of_nonneg_left hval hc
        rwa [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at hmul
      · have hle : posPart i g ≤ c⁻¹ * posPart i (c • g) := by
          refine csSup_le (hpos_ne i g hg) ?_
          rintro r ⟨h, hh0, hhg, rfl⟩
          have hval := le_csSup (hpos_bdd i (c • g) (hsmul_nn hc hg)) ⟨c • h, hsmul_nn hc hh0, hsmul_le hc hhg, rfl⟩
          rw [hLval_smul] at hval
          have hmul := mul_le_mul_of_nonneg_left hval (inv_nonneg.mpr hc)
          rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at hmul
        have hmul := mul_le_mul_of_nonneg_left hle hc
        rwa [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at hmul
  let Λp_fun : Fin n → CC → ℝ := fun i g => posPart i (g ⊔ 0) - posPart i ((-g) ⊔ 0)
  have hΛp_nonneg : ∀ (i : Fin n) (g : CC), 0 ≤ g → Λp_fun i g = posPart i g := by
    intro i g hg
    dsimp only [Λp_fun]
    have h1 : g ⊔ 0 = g := sup_eq_left.mpr hg
    have h2 : (-g) ⊔ 0 = 0 := sup_eq_right.mpr (neg_nonpos.mpr hg)
    rw [h1, h2]
    have h0 : posPart i 0 = 0 := by
      have := hpos_smul i 0 le_rfl 0 le_rfl
      simpa using this
    rw [h0, sub_zero]
  have hΛp_add : ∀ (i : Fin n) (g₁ g₂ : CC), Λp_fun i (g₁ + g₂) = Λp_fun i g₁ + Λp_fun i g₂ := by
    intro i g₁ g₂
    dsimp only [Λp_fun]
    have hsplit : ∀ g : CC, (g ⊔ 0) - ((-g) ⊔ 0) = g := fun g => by
      ext x
      change max (g x) 0 - max (-g x) 0 = g x
      rcases le_total 0 (g x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    have heq : ((g₁ + g₂) ⊔ 0) + ((-g₁) ⊔ 0) + ((-g₂) ⊔ 0) = ((-(g₁ + g₂)) ⊔ 0) + (g₁ ⊔ 0) + (g₂ ⊔ 0) := by
      ext x
      have h12 := congrArg (fun f : CC => f x) (hsplit (g₁ + g₂))
      have h1 := congrArg (fun f : CC => f x) (hsplit g₁)
      have h2 := congrArg (fun f : CC => f x) (hsplit g₂)
      change ((g₁ + g₂) ⊔ 0) x + ((-g₁) ⊔ 0) x + ((-g₂) ⊔ 0) x = ((-(g₁ + g₂)) ⊔ 0) x + (g₁ ⊔ 0) x + (g₂ ⊔ 0) x
      change ((g₁ + g₂) ⊔ 0) x - ((-(g₁ + g₂)) ⊔ 0) x = g₁ x + g₂ x at h12
      change (g₁ ⊔ 0) x - ((-g₁) ⊔ 0) x = g₁ x at h1
      change (g₂ ⊔ 0) x - ((-g₂) ⊔ 0) x = g₂ x at h2
      linarith
    have hp := congrArg (posPart i) heq
    rw [hpos_add i _ _ (add_nonneg le_sup_right le_sup_right) le_sup_right, hpos_add i _ _ le_sup_right le_sup_right, hpos_add i _ _ (add_nonneg le_sup_right le_sup_right) le_sup_right, hpos_add i _ _ le_sup_right le_sup_right] at hp
    linarith
  have hΛp_smul : ∀ (i : Fin n) (c : ℝ) (g : CC), Λp_fun i (c • g) = c * Λp_fun i g := by
    intro i c g
    dsimp only [Λp_fun]
    rcases le_total 0 c with hc | hc
    · have h1 : (c • g) ⊔ 0 = c • (g ⊔ 0) := by
        ext x; change max (c * g x) 0 = c * max (g x) 0
        rw [mul_max_of_nonneg _ _ hc, mul_zero]
      have h2 : (-(c • g)) ⊔ 0 = c • ((-g) ⊔ 0) := by
        ext x; change max (-(c * g x)) 0 = c * max (-g x) 0
        rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_neg]
      rw [h1, h2, hpos_smul i c hc _ le_sup_right, hpos_smul i c hc _ le_sup_right, mul_sub]
    · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
      have h1 : (c • g) ⊔ 0 = (-c) • ((-g) ⊔ 0) := by
        ext x; change max (c * g x) 0 = (-c) * max (-g x) 0
        rw [mul_max_of_nonneg _ _ hnc, mul_zero, neg_mul_neg]
      have h2 : (-(c • g)) ⊔ 0 = (-c) • (g ⊔ 0) := by
        ext x; change max (-(c * g x)) 0 = (-c) * max (g x) 0
        rw [mul_max_of_nonneg _ _ hnc, mul_zero, neg_mul]
      rw [h1, h2, hpos_smul i (-c) hnc _ le_sup_right, hpos_smul i (-c) hnc _ le_sup_right]
      ring
  let Λp : Fin n → (CC →ₚ[ℝ] ℝ) := fun i =>
    PositiveLinearMap.mk { toFun := Λp_fun i, map_add' := hΛp_add i, map_smul' := fun c g => by simpa using hΛp_smul i c g }
      (fun g₁ g₂ hle => by
        have hsub : 0 ≤ g₂ - g₁ := sub_nonneg.mpr hle
        have h0 : 0 ≤ Λp_fun i (g₂ - g₁) := by
          rw [hΛp_nonneg i _ hsub]; exact hpos_nonneg i _ hsub
        have hlin : Λp_fun i (g₂ - g₁) = Λp_fun i g₂ - Λp_fun i g₁ := by
          have hneg := hΛp_smul i (-1) g₁
          have hsub_eq : g₂ - g₁ = g₂ + (-1 : ℝ) • g₁ := by
            ext x; change g₂ x - g₁ x = g₂ x + (-1 : ℝ) * g₁ x; ring
          rw [hsub_eq, hΛp_add, hneg]; ring
        linarith)
  let Λm : Fin n → (CC →ₚ[ℝ] ℝ) := fun i =>
    PositiveLinearMap.mk { toFun := fun g => Λp_fun i g - Lval i g, map_add' := fun g₁ g₂ => (by rw [hΛp_add, hLval_add]; ring), map_smul' := fun c g => (by simp [hΛp_smul, hLval_smul, mul_sub]) }
      (fun g₁ g₂ hle => by
        have hsub : 0 ≤ g₂ - g₁ := sub_nonneg.mpr hle
        have h0 : 0 ≤ Λp_fun i (g₂ - g₁) - Lval i (g₂ - g₁) := by
          rw [hΛp_nonneg i _ hsub, sub_nonneg]; exact hle_pos i _ hsub
        have hsub_eq : g₂ - g₁ = g₂ + (-1 : ℝ) • g₁ := by
          ext x; change g₂ x - g₁ x = g₂ x + (-1 : ℝ) * g₁ x; ring
        have hlin1 : Λp_fun i (g₂ - g₁) = Λp_fun i g₂ - Λp_fun i g₁ := by
          rw [hsub_eq, hΛp_add, hΛp_smul]; ring
        have hlin2 : Lval i (g₂ - g₁) = Lval i g₂ - Lval i g₁ := by
          rw [hsub_eq, hLval_add, hLval_smul]; ring
        linarith)
  let μp : Fin n → Measure (Space n) := fun i => RealRMK.rieszMeasure (Λp i)
  let μm : Fin n → Measure (Space n) := fun i => RealRMK.rieszMeasure (Λm i)
  have hμp_fin : ∀ i : Fin n, IsFiniteMeasure (μp i) := by
    intro i
    refine ⟨?_⟩
    have huniv : (univ : Set (Space n)) = ⋃ k : ℕ, closedBall (0 : Space n) k := by
      ext x; simp only [Set.mem_univ, mem_iUnion, mem_closedBall_zero_iff, true_iff]
      exact exists_nat_ge ‖x‖
    rw [huniv]
    have hmono : Monotone (fun k : ℕ => closedBall (0 : Space n) k) := fun a b hab =>
      closedBall_subset_closedBall (cast_le.mpr hab)
    rw [hmono.measure_iUnion]
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (ofReal_lt_top (r := M))
    let b : ContDiffBump (0 : Space n) := ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
    let fk : CC := ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
    have hle := RealRMK.rieszMeasure_le_of_eq_one (Λp i) (f := fk) (fun x => b.nonneg) (isCompact_closedBall (0 : Space n) k) (fun x hx => b.one_of_mem_closedBall (closedBall_subset_closedBall (by linarith) hx))
    refine hle.trans (ofReal_le_ofReal ?_)
    have hfk_nn : 0 ≤ fk := fun x => b.nonneg
    show Λp_fun i fk ≤ M
    rw [hΛp_nonneg i fk hfk_nn]
    simpa using hpos_bound i fk 1 zero_le_one hfk_nn (fun x => b.le_one)
  have hμm_fin : ∀ i : Fin n, IsFiniteMeasure (μm i) := by
    intro i
    refine ⟨?_⟩
    have huniv : (univ : Set (Space n)) = ⋃ k : ℕ, closedBall (0 : Space n) k := by
      ext x; simp only [Set.mem_univ, mem_iUnion, mem_closedBall_zero_iff, true_iff]
      exact exists_nat_ge ‖x‖
    rw [huniv]
    have hmono : Monotone (fun k : ℕ => closedBall (0 : Space n) k) := fun a b hab =>
      closedBall_subset_closedBall (cast_le.mpr hab)
    rw [hmono.measure_iUnion]
    refine lt_of_le_of_lt (iSup_le fun k => ?_) (ofReal_lt_top (r := 2 * M))
    let b : ContDiffBump (0 : Space n) := ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
    let fk : CC := ⟨⟨b, b.continuous⟩, b.hasCompactSupport⟩
    have hle := RealRMK.rieszMeasure_le_of_eq_one (Λm i) (f := fk) (fun x => b.nonneg) (isCompact_closedBall (0 : Space n) k) (fun x hx => b.one_of_mem_closedBall (closedBall_subset_closedBall (by linarith) hx))
    refine hle.trans (ofReal_le_ofReal ?_)
    have hfk_nn : 0 ≤ fk := fun x => b.nonneg
    show Λp_fun i fk - Lval i fk ≤ 2 * M
    rw [hΛp_nonneg i fk hfk_nn]
    have h1 : posPart i fk ≤ M := by
      simpa using hpos_bound i fk 1 zero_le_one hfk_nn (fun x => b.le_one)
    have h2 : |Lval i fk| ≤ M := by
      simpa using hLval_bound i fk 1 zero_le_one (fun x => by
        show |b x| ≤ 1
        rw [abs_of_nonneg b.nonneg]; exact b.le_one)
    linarith [neg_le_of_abs_le h2]
  let e : Fin n → (ℝ →L[ℝ] Space n) := fun i => ContinuousLinearMap.toSpanSingleton ℝ (single i (1 : ℝ))
  let σ : Fin n → SignedMeasure (Space n) := fun i =>
    have := hμp_fin i
    have := hμm_fin i
    (μp i).toSignedMeasure - (μm i).toSignedMeasure
  let Df : VectorMeasure (Space n) (Space n) := ∑ i : Fin n, (σ i).mapRange (e i).toAddMonoidHom (e i).continuous
  have hDf_apply : ∀ (s : Set (Space n)) (i : Fin n), MeasurableSet s → (Df s) i = (μp i).real s - (μm i).real s := by
    intro s i hs
    have hsum_aux : ∀ S : Finset (Fin n), (∑ j ∈ S, (σ j).mapRange (e j).toAddMonoidHom (e j).continuous) s = ∑ j ∈ S, (σ j s) • single j (1 : ℝ) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, FunLike.coe_add, Pi.add_apply, ih]
        have hmap : (σ a).mapRange (e a).toAddMonoidHom (e a).continuous s = (σ a s) • single a (1 : ℝ) := VectorMeasure.mapRange_apply (σ a) (e a).continuous
        rw [hmap]
    have hsum : Df s = ∑ j : Fin n, (σ j s) • single j (1 : ℝ) := hsum_aux Finset.univ
    rw [hsum]
    have hcoord : (∑ j : Fin n, (σ j s) • single j (1 : ℝ)) i = σ i s := by
      have hproj : (proj (𝕜 := ℝ) (ι := Fin n) i) (∑ j : Fin n, (σ j s) • single j (1 : ℝ)) = σ i s := by
        rw [map_sum, sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact hproj
    rw [hcoord]
    dsimp only [σ]
    have := hμp_fin i
    have := hμm_fin i
    simp only [FunLike.coe_sub, Pi.sub_apply, Measure.toSignedMeasure_apply (μp i) s, Measure.toSignedMeasure_apply (μm i) s, hs, if_true]
  have hDf_fin : IsFiniteMeasure Df.variation := by
    have hle : Df.variation ≤ ∑ i : Fin n, (μp i + μm i) := by
      refine VectorMeasure.variation_le_of_forall_enorm_le ?_
      intro t ht
      calc ‖Df t‖ₑ = ofReal ‖Df t‖ := (ofReal_norm _).symm
        _ ≤ ofReal (∑ i : Fin n, |(Df t) i|) := ofReal_le_ofReal (l18 (Df t))
        _ = ∑ i : Fin n, ofReal |(Df t) i| := ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _
        _ ≤ ∑ i : Fin n, (μp i t + μm i t) := by
            refine sum_le_sum fun i _ => ?_
            rw [hDf_apply t i ht]
            have := hμp_fin i
            have := hμm_fin i
            calc ofReal |(μp i).real t - (μm i).real t|
                ≤ ofReal ((μp i).real t + (μm i).real t) := by
                  refine ofReal_le_ofReal ?_
                  calc |(μp i).real t - (μm i).real t|
                      ≤ |(μp i).real t| + |(μm i).real t| := abs_sub _ _
                    _ = (μp i).real t + (μm i).real t := by
                        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
              _ = μp i t + μm i t := by
                  rw [ofReal_add measureReal_nonneg measureReal_nonneg, Measure.real, Measure.real, ofReal_toReal (measure_ne_top _ _), ofReal_toReal (measure_ne_top _ _)]
        _ = (∑ i : Fin n, (μp i + μm i)) t := by simp
    have : ∀ i : Fin n, IsFiniteMeasure (μp i + μm i) := fun i => by
      have := hμp_fin i
      have := hμm_fin i
      infer_instance
    have : IsFiniteMeasure (∑ i : Fin n, (μp i + μm i)) := inferInstance
    exact ⟨lt_of_le_of_lt (hle univ) (measure_lt_top _ _)⟩
  refine ⟨Df, hDf_fin, fun φ hφ hcs => ?_⟩
  have : IsFiniteMeasure Df.variation := hDf_fin
  have hφ_int : Integrable φ Df.variation := hφ.continuous.integrable_of_hasCompactSupport hcs
  rw [l23 Df hφ_int]
  ext i
  have := hμp_fin i
  have := hμm_fin i
  have hL : (∫ x, f x • gradient φ x) i = ∫ x, f x * fderiv ℝ φ x (single i 1) := by
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) φ := hφ.of_le (by simp)
    have hcg : Continuous (gradient φ) := (toDual ℝ (Space n)).symm.continuous.comp (h1.continuous_fderiv one_ne_zero)
    have hcsg : HasCompactSupport (gradient φ) := HasCompactSupport.of_support_subset_isCompact hcs fun x hx => by
        by_contra hnot
        have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have h0 : gradient φ x = 0 := by
          show (toDual ℝ (Space n)).symm (fderiv ℝ φ x) = 0
          rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
        exact hx h0
    have hint_grad : Integrable (fun x => f x • gradient φ x) volume := l27 hf_loc hcg hcsg
    have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hint_grad
    change (proj (𝕜 := ℝ) (ι := Fin n) i) (∫ x, f x • gradient φ x) = _
    rw [← hcomm]
    refine integral_congr_ae (of_forall fun x => ?_)
    show (f x • gradient φ x) i = f x * fderiv ℝ φ x (single i 1)
    simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hin : inner ℝ (gradient φ x) (single i 1) = fderiv ℝ φ x (single i 1) := inner_gradient_left
    rw [← hin, EuclideanSpace.inner_single_right]; simp
  have hR : (-(∫ x, φ x • l12 Df x ∂Df.variation)) i = -(∫ x, φ x * (l12 Df x i) ∂Df.variation) := by
    have hsmul : Integrable (fun x => φ x • l12 Df x) Df.variation := by
      refine Integrable.mono' hφ_int.norm (hφ_int.aestronglyMeasurable.smul (l14 Df).aestronglyMeasurable) ?_
      filter_upwards [l21 Df] with x hx
      rw [norm_smul, norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hx
    have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hsmul
    rw [neg_apply]
    congr 1
    change (proj (𝕜 := ℝ) (ι := Fin n) i) (∫ x, φ x • l12 Df x ∂Df.variation) = _
    rw [← hcomm]
    rfl
  rw [hL, hR]
  have hpi_int : Integrable (fun x => l12 Df x i) Df.variation := (proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp (l19 Df)
  have hpi_set : ∀ s : Set (Space n), MeasurableSet s → ∫ x in s, (l12 Df x i) ∂Df.variation = (μp i).real s - (μm i).real s := by
    intro s hs
    have h1 := l20 Df hs
    have h2 := congrArg (fun v : Space n => v i) h1
    have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm ((l19 Df).integrableOn (s := s))
    change ∫ x in s, (proj (𝕜 := ℝ) (ι := Fin n) i) (l12 Df x) ∂Df.variation = _
    rw [hcomm]
    change (∫ x in s, l12 Df x ∂Df.variation) i = _
    rw [← h2, hDf_apply s i hs]
  have hmul_eq := l61 hpi_int hpi_set hφ.continuous hcs
  rw [hmul_eq]
  let φ_cc : CC := ⟨⟨φ, hφ.continuous⟩, hcs⟩
  have hint_p : ∫ x, φ x ∂μp i = Λp i φ_cc := RealRMK.integral_rieszMeasure (Λp i) φ_cc
  have hint_m : ∫ x, φ x ∂μm i = Λm i φ_cc := RealRMK.integral_rieszMeasure (Λm i) φ_cc
  rw [hint_p, hint_m]
  have hsub_L : Λp i φ_cc - Λm i φ_cc = Lval i φ_cc := by
    show Λp_fun i φ_cc - (Λp_fun i φ_cc - Lval i φ_cc) = Lval i φ_cc
    ring
  rw [hsub_L, hLval_smooth i φ_cc hφ]
  dsimp only [L₀, φ_cc]
  rw [neg_neg]
  rfl
noncomputable def l63 (u : Space n → ℝ) (t : ℝ) : Space n → ℝ := fun x => if t < u x then 1 else 0
lemma l64 (u : Space n → ℝ) (t : ℝ) (x : Space n) : 0 ≤ l63 u t x := by
  dsimp only [l63]; split_ifs <;> norm_num
lemma l65 (u : Space n → ℝ) (t : ℝ) (x : Space n) : l63 u t x ≤ 1 := by
  dsimp only [l63]; split_ifs <;> norm_num
lemma l66 (u : Space n → ℝ) (t : ℝ) (x : Space n) : |l63 u t x| ≤ 1 := by
  rw [abs_of_nonneg (l64 u t x)]; exact l65 u t x
lemma l67 {u : Space n → ℝ} (hu : AEMeasurable u volume) (t : ℝ) : LocallyIntegrable (l63 u t) volume := by
  have hae : AEStronglyMeasurable (l63 u t) volume := by
    have hms : MeasurableSet {x | t < hu.mk u x} := measurableSet_lt measurable_const hu.measurable_mk
    have hm : Measurable (l63 (hu.mk u) t) := by
      have heq : l63 (hu.mk u) t = {x | t < hu.mk u x}.indicator (fun _ => (1 : ℝ)) := by
        ext x; simp [l63, Set.indicator]
      rw [heq]
      exact measurable_const.indicator hms
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [hu.ae_eq_mk] with x hx
    simp [l63, hx]
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hae.restrict (of_forall fun y => by rw [norm_eq_abs]; exact l66 u t y)
lemma l68 (U : Set (Space n)) : ∃ D : Set (Space n → Space n), D.Countable ∧ (∀ ψ ∈ D, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ ∀ x, ‖ψ x‖ ≤ 1) ∧ ∀ g : Space n → ℝ, LocallyIntegrable g volume → bvVar g U = ⨆ ψ : D, ofReal (-(∫ x, g x * l24 ψ.1 x)) := by
  let S (k : ℕ) : Set (Space n → Space n) := {ψ | ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧ (∀ x, ‖ψ x‖ ≤ 1) ∧ tsupport ψ ⊆ closedBall (0 : Space n) k}
  let res (k : ℕ) (ψ : S k) : C(↑(closedBall (0 : Space n) k), ℝ) := ⟨fun x => l24 ψ.1 x.1, (l28 ψ.2.1).comp continuous_subtype_val⟩
  have hpiece : ∀ k : ℕ, ∃ Dk : Set (Space n → Space n), Dk.Countable ∧ Dk ⊆ S k ∧ ∀ ψ ∈ S k, ∀ ε > (0 : ℝ), ∃ ψ' ∈ Dk, ∀ x ∈ closedBall (0 : Space n) k, |l24 ψ x - l24 ψ' x| < ε := by
    intro k
    let K := closedBall (0 : Space n) k
    let T : Set C(↑K, ℝ) := Set.range (res k)
    have : TopologicalSpace.SeparableSpace C(↑K, ℝ) := inferInstance
    have : SecondCountableTopology C(↑K, ℝ) := UniformSpace.secondCountable_of_separable _
    have : SecondCountableTopology ↥T := inferInstance
    have : TopologicalSpace.SeparableSpace ↥T := inferInstance
    obtain ⟨E, hEc, hEdense⟩ := TopologicalSpace.exists_countable_dense ↥T
    let pick : ↥E → Space n → Space n := fun h => (Classical.choose h.1.2).1
    have hpick_mem : ∀ h : ↥E, pick h ∈ S k := fun h => (Classical.choose h.1.2).2
    have hpick_eq : ∀ h : ↥E, res k ⟨pick h, hpick_mem h⟩ = h.1.1 := fun h =>
      Classical.choose_spec h.1.2
    let Dk : Set (Space n → Space n) := Set.range pick
    have : Countable ↥E := hEc.to_subtype
    refine ⟨Dk, countable_range pick, ?_, ?_⟩
    · rintro _ ⟨h, rfl⟩; exact hpick_mem h
    · intro ψ hψ ε hε
      let y : ↥T := ⟨res k ⟨ψ, hψ⟩, ⟨⟨ψ, hψ⟩, rfl⟩⟩
      obtain ⟨z, hzE, hdist⟩ := Metric.mem_closure_iff.mp (hEdense y) ε hε
      refine ⟨pick ⟨z, hzE⟩, ⟨⟨z, hzE⟩, rfl⟩, fun x hx => ?_⟩
      have hsub_dist : dist (res k ⟨ψ, hψ⟩) (res k ⟨pick ⟨z, hzE⟩, hpick_mem ⟨z, hzE⟩⟩) < ε := by
        rw [hpick_eq ⟨z, hzE⟩]
        exact hdist
      have hpt := ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : ↑K) (f := res k ⟨ψ, hψ⟩) (g := res k ⟨pick ⟨z, hzE⟩, hpick_mem ⟨z, hzE⟩⟩)
      have hlt : dist (l24 ψ x) (l24 (pick ⟨z, hzE⟩) x) < ε := lt_of_le_of_lt hpt hsub_dist
      rwa [dist_eq] at hlt
  choose Dk hDk_count hDk_sub hDk_dense using hpiece
  let D : Set (Space n → Space n) := ⋃ k : ℕ, Dk k
  refine ⟨D, countable_iUnion hDk_count, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨k, hk⟩ := mem_iUnion.mp hψ
    have h := hDk_sub k hk
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · intro g hg
    refine le_antisymm ?_ ?_
    · unfold bvVar
      refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hcomp => iSup_le fun hsub => iSup_le fun hnorm => ?_
      obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall (0 : Space n)
      obtain ⟨k, hk⟩ := exists_nat_ge R
      have hψ_Sk : ψ ∈ S k := ⟨hψ, hcomp, hsub, hnorm, hR.trans (closedBall_subset_closedBall hk)⟩
      let K := closedBall (0 : Space n) k
      have hgK : IntegrableOn g K volume := hg.integrableOn_isCompact (isCompact_closedBall 0 k)
      let Mg : ℝ := (∫ x in K, ‖g x‖) + 1
      have hMg_pos : 0 < Mg := by
        have hnn : 0 ≤ ∫ x in K, ‖g x‖ := integral_nonneg fun _ => norm_nonneg _
        linarith
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨ψ', hψ'Dk, hclose⟩ := hDk_dense k ψ hψ_Sk ((ε : ℝ) / Mg) (by positivity)
      have hψ'D : ψ' ∈ D := mem_iUnion.mpr ⟨k, hψ'Dk⟩
      have hψ'Sk : ψ' ∈ S k := hDk_sub k hψ'Dk
      have hint1 : Integrable (fun x => g x * l24 ψ x) volume := by
        simpa [smul_eq_mul] using l27 hg (l28 hψ) (l30 hcomp)
      have hint2 : Integrable (fun x => g x * l24 ψ' x) volume := by
        simpa [smul_eq_mul] using l27 hg (l28 hψ'Sk.1) (l30 hψ'Sk.2.1)
      have hdiff_le : |(∫ x, g x * l24 ψ x) - ∫ x, g x * l24 ψ' x| ≤ (ε : ℝ) := by
        rw [← integral_sub hint1 hint2, ← norm_eq_abs]
        calc ‖∫ x, (g x * l24 ψ x - g x * l24 ψ' x)‖
            ≤ ∫ x, ‖g x * l24 ψ x - g x * l24 ψ' x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x, K.indicator (fun y => ‖g y‖ * ((ε : ℝ) / Mg)) x := by
              refine integral_mono (hint1.sub hint2).norm (IntegrableOn.integrable_indicator (hgK.norm.mul_const _) isClosed_closedBall.measurableSet) fun x => ?_
              rw [← mul_sub, norm_mul, norm_eq_abs]
              by_cases hx : x ∈ K
              · rw [indicator_of_mem hx]
                exact mul_le_mul_of_nonneg_left (hclose x hx).le (abs_nonneg _)
              · rw [indicator_of_notMem hx]
                have h1 : l24 ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hψ_Sk.2.2.2.2 (l29 hm)))
                have h2 : l24 ψ' x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (hψ'Sk.2.2.2.2 (l29 hm)))
                rw [h1, h2, sub_self, norm_zero, mul_zero]
          _ = (∫ x in K, ‖g x‖) * ((ε : ℝ) / Mg) := by
              rw [integral_indicator isClosed_closedBall.measurableSet, integral_mul_const]
          _ ≤ Mg * ((ε : ℝ) / Mg) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [Mg]; linarith
          _ = (ε : ℝ) := mul_div_cancel₀ _ hMg_pos.ne'
      have hreal : -(∫ x, g x * l24 ψ x) ≤ -(∫ x, g x * l24 ψ' x) + (ε : ℝ) := by
        linarith [(abs_le.mp hdiff_le).1]
      calc ofReal (-(∫ x, g x * l24 ψ x)) ≤ ofReal (-(∫ x, g x * l24 ψ' x) + (ε : ℝ)) := ofReal_le_ofReal hreal
        _ ≤ ofReal (-(∫ x, g x * l24 ψ' x)) + ofReal (ε : ℝ) := ENNReal.ofReal_add_le
        _ ≤ (⨆ ψ0 : D, ofReal (-(∫ x, g x * l24 ψ0.1 x))) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
            exact add_le_add (le_iSup (fun ψ0 : D => ofReal (-(∫ x, g x * l24 ψ0.1 x))) ⟨ψ', hψ'D⟩) le_rfl
    · refine iSup_le fun ψ => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.mp ψ.2
      have h := hDk_sub k hk
      unfold bvVar
      exact le_iSup_of_le ψ.1 (le_iSup_of_le h.1 (le_iSup_of_le h.2.1 (le_iSup_of_le h.2.2.1 (le_iSup_of_le h.2.2.2.1 le_rfl))))
lemma l69 {u : Space n → ℝ} (hu : AEMeasurable u volume) (U : Set (Space n)) : Measurable (fun t : ℝ => bvVar (l63 u t) U) := by
  obtain ⟨D, hD_count, hD_prop, hD_eq⟩ := l68 U
  have : Countable ↥D := hD_count.to_subtype
  let u' : Space n → ℝ := hu.mk u
  have hu'_meas : Measurable u' := hu.measurable_mk
  have hfun_eq : (fun t : ℝ => bvVar (l63 u t) U) = fun t : ℝ => ⨆ ψ : D, ofReal (-(∫ x, l63 u' t x * l24 ψ.1 x)) := by
    ext t
    rw [hD_eq (l63 u t) (l67 hu t)]
    refine iSup_congr fun ψ => ?_
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [hu.ae_eq_mk] with x hx
    simp [l63, u', hx]
  rw [hfun_eq]
  refine Measurable.iSup fun ψ => ?_
  refine ENNReal.measurable_ofReal.comp (measurable_neg.comp ?_)
  have hsm : StronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Space n) => l63 u' t x * l24 ψ.1 x) := by
    have hms : MeasurableSet {p : ℝ × Space n | p.1 < u' p.2} := measurableSet_lt measurable_fst (hu'_meas.comp measurable_snd)
    have hind : Measurable (fun p : ℝ × Space n => l63 u' p.1 p.2) := by
      have heq : (fun p : ℝ × Space n => l63 u' p.1 p.2) = {p : ℝ × Space n | p.1 < u' p.2}.indicator (fun _ => (1 : ℝ)) := by
        ext p; simp [l63, Set.indicator]
      rw [heq]
      exact measurable_const.indicator hms
    have hdiv : Measurable (fun p : ℝ × Space n => l24 ψ.1 p.2) := (l28 (hD_prop ψ.1 ψ.2).1).measurable.comp measurable_snd
    exact (hind.mul hdiv).stronglyMeasurable
  exact hsm.integral_prod_right.measurable
private noncomputable def l70 (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
private noncomputable def l71 (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ := fun r => (l70 δ hδ).normed volume (r - δ / 2)
private noncomputable def l72 (δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ := fun s => ∫ r in (-1 : ℝ)..s, l71 δ hδ r
private lemma l73 (δ : ℝ) (hδ : 0 < δ) (r : ℝ) : 0 ≤ l71 δ hδ r := (l70 δ hδ).nonneg_normed _
private lemma l74 (δ : ℝ) (hδ : 0 < δ) : Continuous (l71 δ hδ) := (l70 δ hδ).continuous_normed.comp (continuous_id.sub continuous_const)
private lemma l75 (δ : ℝ) (hδ : 0 < δ) {r : ℝ} (hr : r ≤ 0) : l71 δ hδ r = 0 := by
  dsimp only [l71]
  have hnot : r - δ / 2 ∉ Function.support ((l70 δ hδ).normed volume) := by
    rw [(l70 δ hδ).support_normed_eq, mem_ball_zero_iff, norm_eq_abs, not_lt]
    dsimp only [l70]
    rw [abs_of_neg (by linarith)]
    linarith
  exact notMem_support.mp hnot
private lemma l76 (δ : ℝ) (hδ : 0 < δ) {r : ℝ} (hr : δ ≤ r) : l71 δ hδ r = 0 := by
  dsimp only [l71]
  have hnot : r - δ / 2 ∉ Function.support ((l70 δ hδ).normed volume) := by
    rw [(l70 δ hδ).support_normed_eq, mem_ball_zero_iff, norm_eq_abs, not_lt]
    dsimp only [l70]
    rw [abs_of_pos (by linarith)]
    linarith
  exact notMem_support.mp hnot
private lemma l77 (δ : ℝ) (hδ : 0 < δ) : ∫ r : ℝ, l71 δ hδ r = 1 := by
  dsimp only [l71]
  rw [integral_sub_right_eq_self ((l70 δ hδ).normed volume) (δ / 2)]
  exact (l70 δ hδ).integral_normed
private lemma l78 (δ : ℝ) (hδ : 0 < δ) (s : ℝ) : HasDerivAt (l72 δ hδ) (l71 δ hδ s) s := intervalIntegral.integral_hasDerivAt_right ((l74 δ hδ).intervalIntegrable _ _) ((l74 δ hδ).stronglyMeasurableAtFilter volume (𝓝 s)) (l74 δ hδ).continuousAt
private lemma l79 (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ (1 : WithTop ℕ∞) (l72 δ hδ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (l78 δ hδ s).differentiableAt, ?_⟩
  have hdeq : deriv (l72 δ hδ) = l71 δ hδ := funext fun s => (l78 δ hδ s).deriv
  rw [hdeq]
  exact l74 δ hδ
private lemma l80 (δ : ℝ) (hδ : 0 < δ) {s : ℝ} (hs : s ≤ 0) : l72 δ hδ s = 0 := by
  dsimp only [l72]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r hr => ?_), intervalIntegral.integral_zero]
  have hr0 : r ≤ 0 := by
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  exact l75 δ hδ hr0
private lemma l81 (δ : ℝ) (hδ : 0 < δ) {s : ℝ} (hs : δ ≤ s) : l72 δ hδ s = 1 := by
  dsimp only [l72]
  rw [intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ s), ← integral_indicator measurableSet_Ioc]
  calc ∫ r : ℝ, (Ioc (-1 : ℝ) s).indicator (l71 δ hδ) r = ∫ r : ℝ, l71 δ hδ r := by
        refine integral_congr_ae (of_forall fun r => ?_)
        by_cases hr : r ∈ Ioc (-1 : ℝ) s
        · rw [indicator_of_mem hr]
        · rw [indicator_of_notMem hr]
          rw [mem_Ioc, not_and_or] at hr
          rcases hr with h1 | h2
          · push Not at h1
            exact (l75 δ hδ (by linarith)).symm
          · push Not at h2
            exact (l76 δ hδ (by linarith)).symm
    _ = 1 := l77 δ hδ
private lemma l82 (δ : ℝ) (hδ : 0 < δ) (s : ℝ) : l72 δ hδ s ∈ Icc (0 : ℝ) 1 := by
  have hmono : Monotone (l72 δ hδ) := by
    intro a b hab
    have hsub : l72 δ hδ b - l72 δ hδ a = ∫ r in a..b, l71 δ hδ r := by
      dsimp only [l72]
      have h := intervalIntegral.integral_add_adjacent_intervals ((l74 δ hδ).intervalIntegrable (μ := volume) (-1) a) ((l74 δ hδ).intervalIntegrable (μ := volume) a b)
      linarith
    have hnn : 0 ≤ ∫ r in a..b, l71 δ hδ r := intervalIntegral.integral_nonneg hab fun r _ => l73 δ hδ r
    linarith
  constructor
  · by_cases hs : s ≤ 0
    · rw [l80 δ hδ hs]
    · push Not at hs
      rw [← l80 δ hδ le_rfl]
      exact hmono hs.le
  · by_cases hs : δ ≤ s
    · rw [l81 δ hδ hs]
    · push Not at hs
      rw [← l81 δ hδ le_rfl]
      exact hmono hs.le
lemma l83 {f : Space n → ℝ} (hf : ContDiff ℝ (1 : WithTop ℕ∞) f) : ∫⁻ t : ℝ, bvVar (l63 f t) univ ≤ ∫⁻ x, ‖gradient f x‖ₑ := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k => by dsimp only [δ]; positivity
  let F : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    ∫⁻ x, ofReal (l71 (δ k) (hδ_pos k) (f x - t)) * ‖gradient f x‖ₑ
  have hF_meas : ∀ k : ℕ, Measurable (F k) := fun k => by
    have hm : Measurable (fun p : ℝ × Space n =>
        ofReal (l71 (δ k) (hδ_pos k) (f p.2 - p.1)) * ‖gradient f p.2‖ₑ) := by
      have h1 : Measurable (fun p : ℝ × Space n => ofReal (l71 (δ k) (hδ_pos k) (f p.2 - p.1))) := ((l74 (δ k) (hδ_pos k)).comp ((hf.continuous.comp continuous_snd).sub continuous_fst)).measurable.ennreal_ofReal
      have hcg : Continuous (gradient f) := (toDual ℝ (Space n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
      have h2 : Measurable (fun p : ℝ × Space n => ‖gradient f p.2‖ₑ) := (hcg.comp continuous_snd).measurable.enorm
      exact h1.mul h2
    exact hm.lintegral_prod_right'
  have hpoint : ∀ t : ℝ, bvVar (l63 f t) univ ≤ liminf (fun k => F k t) atTop := by
    intro t
    let g : ℕ → Space n → ℝ := fun k x => l72 (δ k) (hδ_pos k) (f x - t)
    have hg_bv : ∀ k : ℕ, bvVar (g k) univ ≤ F k t := by
      intro k
      have hg_c1 : ContDiff ℝ (1 : WithTop ℕ∞) (g k) := (l79 (δ k) (hδ_pos k)).comp (hf.sub contDiff_const)
      refine (l58 hg_c1).trans ?_
      refine lintegral_mono fun x => ?_
      have hgrad_eq : gradient (g k) x = l71 (δ k) (hδ_pos k) (f x - t) • gradient f x := by
        have h1 : HasDerivAt (l72 (δ k) (hδ_pos k)) (l71 (δ k) (hδ_pos k) (f x - t)) (f x - t) := l78 (δ k) (hδ_pos k) (f x - t)
        have h2 : HasFDerivAt (fun y => f y - t) (fderiv ℝ f x) x := by
          have h : HasFDerivAt (fun y => f y - t) (fderiv ℝ f x - 0) x := ((hf.differentiable one_ne_zero x).hasFDerivAt).sub (hasFDerivAt_const t x)
          rwa [sub_zero] at h
        have hcomp : HasFDerivAt (g k) (l71 (δ k) (hδ_pos k) (f x - t) • fderiv ℝ f x) x := by
          change HasFDerivAt (l72 (δ k) (hδ_pos k) ∘ fun y => f y - t) _ x
          exact h1.comp_hasFDerivAt x h2
        ext i
        have hi1 : (gradient (g k) x) i = fderiv ℝ (g k) x (single i 1) := by
          have hin : inner ℝ (gradient (g k) x) (single i 1) = fderiv ℝ (g k) x (single i 1) := inner_gradient_left
          rw [← hin, EuclideanSpace.inner_single_right]; simp
        have hi2 : (gradient f x) i = fderiv ℝ f x (single i 1) := by
          have hin : inner ℝ (gradient f x) (single i 1) = fderiv ℝ f x (single i 1) := inner_gradient_left
          rw [← hin, EuclideanSpace.inner_single_right]; simp
        rw [hi1, hcomp.fderiv, PiLp.smul_apply, smul_eq_mul, hi2]
        simp
      rw [hgrad_eq, ← ofReal_norm, norm_smul, norm_eq_abs, abs_of_nonneg (l73 (δ k) (hδ_pos k) _), ofReal_mul (l73 (δ k) (hδ_pos k) _), ofReal_norm]
    have hg_lim : ∀ x : Space n, Tendsto (fun k => g k x) atTop (𝓝 (l63 f t x)) := by
      intro x
      dsimp only [g, l63]
      by_cases hlt : t < f x
      · rw [if_pos hlt]
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (f x - t))
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        have hle : δ k ≤ f x - t := by
          dsimp only [δ]
          have hpos : 0 < f x - t := sub_pos.mpr hlt
          have h1 : 1 / (f x - t) < (k : ℝ) + 1 := by
            have : (N : ℝ) ≤ (k : ℝ) := cast_le.mpr hk
            linarith
          rw [div_lt_iff₀ hpos] at h1
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          linarith
        exact (l81 (δ k) (hδ_pos k) hle).symm
      · rw [if_neg hlt]
        have hle : f x - t ≤ 0 := sub_nonpos.mpr (not_lt.mp hlt)
        refine tendsto_const_nhds.congr fun k => (l80 (δ k) (hδ_pos k) hle).symm
    have hbv_lsc : bvVar (l63 f t) univ ≤ liminf (fun k => bvVar (g k) univ) atTop := by
      refine l33 fun ψ hψ hcomp _ => ?_
      have hdiv_int : Integrable (fun x => ‖l24 ψ x‖) volume := (l28 hψ).integrable_of_hasCompactSupport (l30 hcomp) |>.norm
      refine tendsto_integral_of_dominated_convergence (fun x => ‖l24 ψ x‖) (fun k => ((l79 (δ k) (hδ_pos k)).continuous.comp (hf.continuous.sub continuous_const)).aestronglyMeasurable.mul (l28 hψ).aestronglyMeasurable) hdiv_int (fun k => of_forall fun x => ?_) (of_forall fun x => (hg_lim x).mul_const (l24 ψ x))
      rw [norm_mul, norm_eq_abs, abs_of_nonneg (l82 (δ k) (hδ_pos k) _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (l82 (δ k) (hδ_pos k) _).2
    exact hbv_lsc.trans (liminf_le_liminf (of_forall hg_bv))
  have hF_int : ∀ k : ℕ, ∫⁻ t : ℝ, F k t = ∫⁻ x, ‖gradient f x‖ₑ := by
    intro k
    dsimp only [F]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun x => ?_
      rw [lintegral_mul_const' _ _ enorm_ne_top]
      have h1 : ∫⁻ t : ℝ, ofReal (l71 (δ k) (hδ_pos k) (f x - t)) = 1 := by
        rw [lintegral_sub_left_eq_self (fun t => ofReal (l71 (δ k) (hδ_pos k) t)) (f x)]
        have hint_k : Integrable (l71 (δ k) (hδ_pos k)) volume := ((l70 (δ k) (hδ_pos k)).integrable_normed).comp_sub_right (δ k / 2)
        have h := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall (l73 (δ k) (hδ_pos k))) (l74 (δ k) (hδ_pos k)).aestronglyMeasurable
        rw [l77 (δ k) (hδ_pos k)] at h
        have hne : ∫⁻ r : ℝ, ofReal (l71 (δ k) (hδ_pos k) r) ≠ ⊤ := by
          refine (lt_of_le_of_lt (lintegral_mono fun r => ?_) hint_k.2).ne
          rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (l73 (δ k) (hδ_pos k) r)]
        rw [← ofReal_toReal hne, ← h]; simp
      rw [h1, one_mul]
    · have h1 : Measurable (fun p : ℝ × Space n => ofReal (l71 (δ k) (hδ_pos k) (f p.2 - p.1))) := ((l74 (δ k) (hδ_pos k)).comp ((hf.continuous.comp continuous_snd).sub continuous_fst)).measurable.ennreal_ofReal
      have hcg : Continuous (gradient f) := (toDual ℝ (Space n)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
      have h2 : Measurable (fun p : ℝ × Space n => ‖gradient f p.2‖ₑ) := (hcg.comp continuous_snd).measurable.enorm
      exact (h1.mul h2).aemeasurable
  calc ∫⁻ t : ℝ, bvVar (l63 f t) univ ≤ ∫⁻ t : ℝ, liminf (fun k => F k t) atTop := lintegral_mono hpoint
    _ ≤ liminf (fun k => ∫⁻ t : ℝ, F k t) atTop := lintegral_liminf_le hF_meas
    _ = ∫⁻ x, ‖gradient f x‖ₑ := by simp_rw [hF_int]; exact liminf_const _
lemma l84 {u : Space n → ℝ} (hu : AEMeasurable u volume) : ∀ᵐ t : ℝ ∂volume, volume {x : Space n | u x = t} = 0 := by
  let u' : Space n → ℝ := hu.mk u
  have hms : MeasurableSet {p : ℝ × Space n | u' p.2 = p.1} := measurableSet_eq_fun (hu.measurable_mk.comp measurable_snd) measurable_fst
  have hzero : ∫⁻ t : ℝ, volume {x : Space n | u' x = t} = 0 := by
    have h1 : ∫⁻ t : ℝ, volume {x : Space n | u' x = t} = ∫⁻ t : ℝ, ∫⁻ x : Space n, {p : ℝ × Space n | u' p.2 = p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) := by
      refine lintegral_congr fun t => ?_
      have hslice : (fun x : Space n => {p : ℝ × Space n | u' p.2 = p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) = {x : Space n | u' x = t}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x; by_cases h : u' x = t <;> simp [h]
      rw [hslice, lintegral_indicator (measurableSet_eq_fun hu.measurable_mk measurable_const)]
      simp; rfl
    rw [h1, lintegral_lintegral_swap (f := fun (t : ℝ) (x : Space n) => {p : ℝ × Space n | u' p.2 = p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) ((measurable_const.indicator hms).aemeasurable)]
    refine lintegral_eq_zero_iff (Measurable.lintegral_prod_right' (f := fun p : Space n × ℝ =>
      {q : ℝ × Space n | u' q.2 = q.1}.indicator (fun _ => (1 : ℝ≥0∞)) (p.2, p.1)) (by
        have hswap : MeasurableSet {p : Space n × ℝ | u' p.1 = p.2} :=
          measurableSet_eq_fun (hu.measurable_mk.comp measurable_fst) measurable_snd
        exact measurable_const.indicator hswap)) |>.mpr (of_forall fun x => ?_)
    have hslice : (fun t : ℝ => {p : ℝ × Space n | u' p.2 = p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) = ({u' x} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext t; by_cases h : u' x = t
      · subst h; simp
      · have hne : t ≠ u' x := Ne.symm h
        simp [h, hne]
    dsimp only
    rw [hslice, lintegral_indicator (measurableSet_singleton _)]
    simp
  have hmeas_vol : Measurable (fun t : ℝ => volume {x : Space n | u' x = t}) := by
    have heq : (fun t : ℝ => volume {x : Space n | u' x = t}) = fun t : ℝ => ∫⁻ x : Space n, {p : ℝ × Space n | u' p.2 = p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) := by
      ext t
      have hslice : (fun x : Space n => {p : ℝ × Space n | u' p.2 = p.1}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) = {x : Space n | u' x = t}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x; by_cases h : u' x = t <;> simp [h]
      rw [hslice, lintegral_indicator (measurableSet_eq_fun hu.measurable_mk measurable_const)]
      simp; rfl
    rw [heq]
    exact (measurable_const.indicator hms).lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff hmeas_vol).mp hzero] with t ht
  have ht' : volume {x : Space n | u' x = t} = 0 := ht
  have hsub : {x : Space n | u x = t} ⊆ {x : Space n | u' x = t} ∪ {x : Space n | u x ≠ u' x} := by
    intro x hx
    by_cases heq : u x = u' x
    · exact Or.inl (show u' x = t by rw [← heq]; exact hx)
    · exact Or.inr heq
  have hnull : volume {x : Space n | u x ≠ u' x} = 0 := hu.ae_eq_mk
  exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [ht', hnull, add_zero]))) bot_le
lemma l85 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_int : Integrable u volume) (hu : HasFiniteWeakDerivative u Du) :
    ∫⁻ t : ℝ, bvVar (l63 u t) univ ≤ Du.variation univ := by
  obtain ⟨φ, _, hφ_ae⟩ := l53 hu_int
  have hε_pos : ∀ j : ℕ, (0 : ℝ) < 1 / ((Nat.cast (φ j) : ℝ) + 1) := fun j => by positivity
  let uk : ℕ → Space n → ℝ := fun j => l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) u
  have hmeas_uk : ∀ j : ℕ, Measurable (fun t : ℝ => bvVar (l63 (uk j) t) univ) := fun j =>
    l69 (l50 _ (hε_pos j) hu_int).aemeasurable univ
  have hae_lsc : ∀ᵐ t : ℝ ∂volume, bvVar (l63 u t) univ ≤ liminf (fun j => bvVar (l63 (uk j) t) univ) atTop := by
    filter_upwards [l84 hu_int.aemeasurable] with t ht_null
    have hnot_eq : ∀ᵐ x ∂volume, u x ≠ t := by
      rw [ae_iff]
      simpa only [not_not] using ht_null
    have hae_ind : ∀ᵐ x ∂volume, Tendsto (fun j => l63 (uk j) t x) atTop (𝓝 (l63 u t x)) := by
      filter_upwards [hφ_ae, hnot_eq] with x hx_lim hx_ne
      dsimp only [l63]
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx_lim.eventually (Iio_mem_nhds hlt)] with j hj
        exact (if_neg (not_lt.mpr hj.le)).symm
      · rw [if_pos hgt]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx_lim.eventually (Ioi_mem_nhds hgt)] with j hj
        exact (if_pos hj).symm
    refine l33 fun ψ hψ hcomp _ => ?_
    have hdiv_int : Integrable (fun x => ‖l24 ψ x‖) volume := ((l28 hψ).integrable_of_hasCompactSupport (l30 hcomp)).norm
    refine tendsto_integral_of_dominated_convergence (fun x => ‖l24 ψ x‖) (fun j => ((l67 (l50 _ (hε_pos j) hu_int).aemeasurable t).aestronglyMeasurable).mul (l28 hψ).aestronglyMeasurable) hdiv_int (fun j => of_forall fun x => ?_) (by
        filter_upwards [hae_ind] with x hx
        exact hx.mul_const (l24 ψ x))
    rw [norm_mul, norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (l66 _ _ _)
  have hstep : ∀ j : ℕ, ∫⁻ t : ℝ, bvVar (l63 (uk j) t) univ ≤ Du.variation univ := fun j => by
    have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (uk j) := (l45 _ (hε_pos j) hu_int.locallyIntegrable).of_le (by simp)
    exact (l83 hc1).trans (l60 hu_int.locallyIntegrable hu _ (hε_pos j))
  calc ∫⁻ t : ℝ, bvVar (l63 u t) univ ≤ ∫⁻ t : ℝ, liminf (fun j => bvVar (l63 (uk j) t) univ) atTop := lintegral_mono_ae hae_lsc
    _ ≤ liminf (fun j => ∫⁻ t : ℝ, bvVar (l63 (uk j) t) univ) atTop := lintegral_liminf_le hmeas_uk
    _ ≤ liminf (fun _ : ℕ => Du.variation univ) atTop := liminf_le_liminf (of_forall hstep)
    _ = Du.variation univ := liminf_const _
private lemma l86 (r : ℝ) : r = (∫ t in Ioi (0 : ℝ), if t < r then (1 : ℝ) else 0) -
        (∫ t in Iic (0 : ℝ), if r ≤ t then (1 : ℝ) else 0) := by
  have h1 : ∫ t in Ioi (0 : ℝ), (if t < r then (1 : ℝ) else 0) = max r 0 := by
    by_cases hr : 0 < r
    · have heq : Ioi (0 : ℝ) ∩ Iio r = Ioo 0 r := by
        ext t; simp [mem_Ioo, mem_Ioi, Set.mem_Iio]
      have hind : (fun t : ℝ => if t < r then (1 : ℝ) else 0) = (Iio r).indicator (fun _ => (1 : ℝ)) := by ext t; simp [Set.indicator, Set.mem_Iio]
      rw [hind, setIntegral_indicator measurableSet_Iio, heq, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le hr.le, sub_zero, max_eq_left hr.le]
    · push Not at hr
      rw [max_eq_right hr]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hnot : ¬ (t < r) := by rw [mem_Ioi] at ht; linarith
      simp [hnot]
  have h2 : ∫ t in Iic (0 : ℝ), (if r ≤ t then (1 : ℝ) else 0) = max (-r) 0 := by
    by_cases hr : r < 0
    · have heq : Iic (0 : ℝ) ∩ Ici r = Icc r 0 := by
        ext t; simp [mem_Icc, Set.mem_Iic, Set.mem_Ici, and_comm]
      have hind : (fun t : ℝ => if r ≤ t then (1 : ℝ) else 0) = (Ici r).indicator (fun _ => (1 : ℝ)) := by ext t; simp [Set.indicator, Set.mem_Ici]
      rw [hind, setIntegral_indicator measurableSet_Ici, heq, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hr.le, zero_sub, max_eq_left (by linarith)]
    · push Not at hr
      rw [max_eq_right (by linarith)]
      have hae : ∀ᵐ t ∂volume.restrict (Iic (0 : ℝ)), (if r ≤ t then (1 : ℝ) else 0) = 0 := by
        have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := measure_singleton 0
        filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht hne
        have hlt : t < 0 := lt_of_le_of_ne ht hne
        simp [not_le.mpr (lt_of_lt_of_le hlt hr)]
      exact integral_eq_zero_of_ae hae
  rw [h1, h2]
  rcases le_total 0 r with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
lemma l87 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_int : Integrable u volume) (hu : HasFiniteWeakDerivative u Du)
    {U : Set (Space n)} (hU : IsOpen U) :
    Du.variation U ≤ ∫⁻ t : ℝ, bvVar (l63 u t) U := by
  rw [← l34 hu_int.locallyIntegrable hu hU]
  unfold bvVar
  refine iSup_le fun ψ => iSup_le fun hψ => iSup_le fun hcomp => iSup_le fun hsub => iSup_le fun hnorm => ?_
  let u' : Space n → ℝ := hu_int.aemeasurable.mk u
  have hu'_meas : Measurable u' := hu_int.aemeasurable.measurable_mk
  have hdiv_cont : Continuous (l24 ψ) := l28 hψ
  have hdiv_cs : HasCompactSupport (l24 ψ) := l30 hcomp
  obtain ⟨B, hB_pos, hB⟩ : ∃ B : ℝ, 0 < B ∧ ∀ x, |l24 ψ x| ≤ B := by
    obtain ⟨C, hC⟩ := hdiv_cs.exists_bound_of_continuousOn hdiv_cont.continuousOn
    refine ⟨max C 0 + 1, by positivity, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (l24 ψ)
    · have h1 := hC x hx; rw [norm_eq_abs] at h1; linarith [le_max_left C 0]
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]; positivity
  let Fp : ℝ → Space n → ℝ := fun t x => (if t < u' x then (1 : ℝ) else 0) * l24 ψ x
  have hFp_int : Integrable (Function.uncurry Fp) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hsm : StronglyMeasurable (Function.uncurry Fp) := by
      have hms : MeasurableSet {p : ℝ × Space n | p.1 < u' p.2} := measurableSet_lt measurable_fst (hu'_meas.comp measurable_snd)
      have hind : Measurable (fun p : ℝ × Space n => if p.1 < u' p.2 then (1 : ℝ) else 0) := by
        have heq : (fun p : ℝ × Space n => if p.1 < u' p.2 then (1 : ℝ) else 0) = {p : ℝ × Space n | p.1 < u' p.2}.indicator (fun _ => (1 : ℝ)) := by
          ext p; simp [Set.indicator]
        rw [heq]; exact measurable_const.indicator hms
      exact (hind.mul (hdiv_cont.measurable.comp measurable_snd)).stronglyMeasurable
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hsm.enorm.aemeasurable]
    have hbound : ∫⁻ x : Space n, ∫⁻ t : ℝ in Ioi (0 : ℝ), ‖Fp t x‖ₑ ≤ ofReal B * ∫⁻ x : Space n, ‖u' x‖ₑ := by
      rw [← lintegral_const_mul' _ _ ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      calc ∫⁻ t : ℝ in Ioi (0 : ℝ), ‖Fp t x‖ₑ ≤ ∫⁻ t : ℝ in Ioi (0 : ℝ), (Iio (u' x)).indicator (fun _ => ofReal B) t := by
            refine lintegral_mono fun t => ?_
            dsimp only [Fp]
            by_cases ht : t < u' x
            · simp only [ht, if_true, one_mul, indicator_of_mem, Set.mem_Iio]
              rw [← ofReal_norm, norm_eq_abs]
              exact ofReal_le_ofReal (hB x)
            · simp [ht]
        _ = ofReal B * volume (Ioi (0 : ℝ) ∩ Iio (u' x)) := by
            rw [lintegral_indicator measurableSet_Iio, lintegral_const, restrict_restrict measurableSet_Iio, inter_comm, restrict_apply_univ]
        _ ≤ ofReal B * ‖u' x‖ₑ := by
            refine mul_le_mul' le_rfl ?_
            by_cases hx : 0 < u' x
            · have heq : Ioi (0 : ℝ) ∩ Iio (u' x) = Ioo 0 (u' x) := by
                ext t; simp [mem_Ioo, mem_Ioi, Set.mem_Iio]
              rw [heq, volume_Ioo, sub_zero, ← ofReal_norm, norm_eq_abs, abs_of_pos hx]
            · push Not at hx
              have hemp : Ioi (0 : ℝ) ∩ Iio (u' x) = ∅ := by
                ext t; simp only [mem_inter_iff, mem_Ioi, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_and, not_lt]; intro ht; linarith
              rw [hemp, measure_empty]; exact bot_le
    have hu'_fin : ∫⁻ x : Space n, ‖u' x‖ₑ < ⊤ := by
      have h := hu_int.2
      have hcongr : ∫⁻ x : Space n, ‖u' x‖ₑ = ∫⁻ x : Space n, ‖u x‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hu_int.aemeasurable.ae_eq_mk] with x hx
        simp [u', hx]
      rw [hcongr]; exact h
    exact lt_of_le_of_lt hbound (mul_lt_top ofReal_lt_top hu'_fin)
  let Fm : ℝ → Space n → ℝ := fun t x => (if u' x ≤ t then (1 : ℝ) else 0) * l24 ψ x
  have hFm_int : Integrable (Function.uncurry Fm) ((volume.restrict (Iic (0 : ℝ))).prod volume) := by
    have hsm : StronglyMeasurable (Function.uncurry Fm) := by
      have hms : MeasurableSet {p : ℝ × Space n | u' p.2 ≤ p.1} := measurableSet_le (hu'_meas.comp measurable_snd) measurable_fst
      have hind : Measurable (fun p : ℝ × Space n => if u' p.2 ≤ p.1 then (1 : ℝ) else 0) := by
        have heq : (fun p : ℝ × Space n => if u' p.2 ≤ p.1 then (1 : ℝ) else 0) = {p : ℝ × Space n | u' p.2 ≤ p.1}.indicator (fun _ => (1 : ℝ)) := by
          ext p; simp [Set.indicator]
        rw [heq]; exact measurable_const.indicator hms
      exact (hind.mul (hdiv_cont.measurable.comp measurable_snd)).stronglyMeasurable
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hsm.enorm.aemeasurable]
    have hbound : ∫⁻ x : Space n, ∫⁻ t : ℝ in Iic (0 : ℝ), ‖Fm t x‖ₑ ≤ ofReal B * ∫⁻ x : Space n, ‖u' x‖ₑ := by
      rw [← lintegral_const_mul' _ _ ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      calc ∫⁻ t : ℝ in Iic (0 : ℝ), ‖Fm t x‖ₑ ≤ ∫⁻ t : ℝ in Iic (0 : ℝ), (Ici (u' x)).indicator (fun _ => ofReal B) t := by
            refine lintegral_mono fun t => ?_
            dsimp only [Fm]
            by_cases ht : u' x ≤ t
            · simp only [ht, if_true, one_mul, indicator_of_mem, Set.mem_Ici]
              rw [← ofReal_norm, norm_eq_abs]
              exact ofReal_le_ofReal (hB x)
            · simp [ht]
        _ = ofReal B * volume (Iic (0 : ℝ) ∩ Ici (u' x)) := by
            rw [lintegral_indicator measurableSet_Ici, lintegral_const, restrict_restrict measurableSet_Ici, inter_comm, restrict_apply_univ]
        _ ≤ ofReal B * ‖u' x‖ₑ := by
            refine mul_le_mul' le_rfl ?_
            by_cases hx : u' x ≤ 0
            · have heq : Iic (0 : ℝ) ∩ Ici (u' x) = Icc (u' x) 0 := by
                ext t; simp [mem_Icc, Set.mem_Iic, Set.mem_Ici, and_comm]
              rw [heq, Real.volume_Icc, zero_sub, ← ofReal_norm, norm_eq_abs, abs_of_nonpos hx]
            · push Not at hx
              have hemp : Iic (0 : ℝ) ∩ Ici (u' x) = ∅ := by
                ext t; simp only [mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_and, not_le]; intro ht; linarith
              rw [hemp, measure_empty]; exact bot_le
    have hu'_fin : ∫⁻ x : Space n, ‖u' x‖ₑ < ⊤ := by
      have h := hu_int.2
      have hcongr : ∫⁻ x : Space n, ‖u' x‖ₑ = ∫⁻ x : Space n, ‖u x‖ₑ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hu_int.aemeasurable.ae_eq_mk] with x hx
        simp [u', hx]
      rw [hcongr]; exact h
    exact lt_of_le_of_lt hbound (mul_lt_top ofReal_lt_top hu'_fin)
  have hint_pos : Integrable (fun x : Space n => ∫ t in Ioi (0 : ℝ), Fp t x) volume := hFp_int.integral_prod_right
  have hint_neg : Integrable (fun x : Space n => ∫ t in Iic (0 : ℝ), Fm t x) volume := hFm_int.integral_prod_right
  have hmain_eq : -(∫ x, u x * l24 ψ x) = ∫ t : ℝ, -(∫ x, l63 u t x * l24 ψ x) := by
    have hu_eq_u' : ∫ x, u x * l24 ψ x = ∫ x, u' x * l24 ψ x := by
      refine integral_congr_ae ?_
      filter_upwards [hu_int.aemeasurable.ae_eq_mk] with x hx
      simp [u', hx]
    rw [hu_eq_u']
    have hsplit_x : ∀ x : Space n, u' x * l24 ψ x = (∫ t in Ioi (0 : ℝ), Fp t x) - (∫ t in Iic (0 : ℝ), Fm t x) := fun x => by
      dsimp only [Fp, Fm]
      rw [integral_mul_const, integral_mul_const, ← sub_mul, ← l86 (u' x)]
    simp_rw [hsplit_x]
    rw [integral_sub hint_pos hint_neg, ← integral_integral_swap hFp_int, ← integral_integral_swap hFm_int]
    have hneg_slice : ∀ t : ℝ, -(∫ x, Fm t x) = ∫ x, l63 u' t x * l24 ψ x := by
      intro t
      have hdiv_int : Integrable (l24 ψ) volume := hdiv_cont.integrable_of_hasCompactSupport hdiv_cs
      have h1_int : Integrable (fun x => l63 u' t x * l24 ψ x) volume := by
        simpa [smul_eq_mul] using l27 (l67 hu'_meas.aemeasurable t) hdiv_cont hdiv_cs
      have hsum : ∀ x, Fm t x + l63 u' t x * l24 ψ x = l24 ψ x := fun x => by
        dsimp only [Fm, l63]
        by_cases h : t < u' x
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      have hFm_slice : Integrable (fun x => Fm t x) volume := by
        refine (hdiv_int.sub h1_int).congr (of_forall fun x => ?_)
        change l24 ψ x - l63 u' t x * l24 ψ x = Fm t x
        linarith [hsum x]
      have hadd := integral_add hFm_slice h1_int
      have hzero : ∫ x, (Fm t x + l63 u' t x * l24 ψ x) = 0 := by
        simp_rw [hsum]; exact l55 hψ hcomp
      rw [hzero] at hadd
      linarith
    have hcongr_u : ∀ t : ℝ, ∫ x, l63 u' t x * l24 ψ x = ∫ x, l63 u t x * l24 ψ x := by
      intro t
      refine integral_congr_ae ?_
      filter_upwards [hu_int.aemeasurable.ae_eq_mk] with x hx
      simp [l63, u', hx]
    have hIoi : -(∫ t in Ioi (0 : ℝ), ∫ x, Fp t x) = ∫ t in Ioi (0 : ℝ), -(∫ x, l63 u t x * l24 ψ x) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only [Fp]
      rw [← hcongr_u t]
      rfl
    have hIic : (∫ t in Iic (0 : ℝ), ∫ x, Fm t x) = ∫ t in Iic (0 : ℝ), -(∫ x, l63 u t x * l24 ψ x) := by
      refine setIntegral_congr_fun measurableSet_Iic fun t _ => ?_
      rw [← hcongr_u t, ← hneg_slice t, neg_neg]
    have h_int_Ioi : IntegrableOn (fun t : ℝ => -(∫ x, l63 u t x * l24 ψ x)) (Ioi (0 : ℝ)) volume := by
      refine (hFp_int.integral_prod_left.neg).congr (of_forall fun t => ?_)
      change -(∫ x, Fp t x) = -(∫ x, l63 u t x * l24 ψ x)
      dsimp only [Fp]; rw [← hcongr_u t]; rfl
    have h_int_Iic : IntegrableOn (fun t : ℝ => -(∫ x, l63 u t x * l24 ψ x)) (Iic (0 : ℝ)) volume := by
      refine hFm_int.integral_prod_left.congr (of_forall fun t => ?_)
      change (∫ x, Fm t x) = -(∫ x, l63 u t x * l24 ψ x)
      rw [← hcongr_u t, ← hneg_slice t, neg_neg]
    have hdisj : Disjoint (Ioi (0 : ℝ)) (Iic (0 : ℝ)) := disjoint_left.mpr fun t ht1 ht2 => by
      simp only [mem_Ioi, Set.mem_Iic] at ht1 ht2; linarith
    have hcomb := setIntegral_union hdisj measurableSet_Iic h_int_Ioi h_int_Iic
    have hunion : Ioi (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
      ext t; simp only [mem_union, mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
      exact lt_or_ge 0 t
    rw [hunion, setIntegral_univ] at hcomb
    rw [neg_sub]
    linarith [hIoi, hIic, hcomb]
  rw [hmain_eq]
  have hint_all : Integrable (fun t : ℝ => -(∫ x, l63 u t x * l24 ψ x)) volume := by
    have hcongr_u : ∀ t : ℝ, ∫ x, l63 u' t x * l24 ψ x = ∫ x, l63 u t x * l24 ψ x := by
      intro t
      refine integral_congr_ae ?_
      filter_upwards [hu_int.aemeasurable.ae_eq_mk] with x hx
      simp [l63, u', hx]
    have h_int_Ioi : IntegrableOn (fun t : ℝ => -(∫ x, l63 u t x * l24 ψ x)) (Ioi (0 : ℝ)) volume := by
      refine (hFp_int.integral_prod_left.neg).congr (of_forall fun t => ?_)
      change -(∫ x, Fp t x) = -(∫ x, l63 u t x * l24 ψ x)
      dsimp only [Fp]; rw [← hcongr_u t]; rfl
    have h_int_Iic : IntegrableOn (fun t : ℝ => -(∫ x, l63 u t x * l24 ψ x)) (Iic (0 : ℝ)) volume := by
      refine hFm_int.integral_prod_left.congr (of_forall fun t => ?_)
      change (∫ x, Fm t x) = -(∫ x, l63 u t x * l24 ψ x)
      have hdiv_int : Integrable (l24 ψ) volume := hdiv_cont.integrable_of_hasCompactSupport hdiv_cs
      have h1_int : Integrable (fun x => l63 u' t x * l24 ψ x) volume := by
        simpa [smul_eq_mul] using l27 (l67 hu'_meas.aemeasurable t) hdiv_cont hdiv_cs
      have hsum : ∀ x, Fm t x + l63 u' t x * l24 ψ x = l24 ψ x := fun x => by
        dsimp only [Fm, l63]
        by_cases h : t < u' x
        · simp [h, not_le.mpr h]
        · simp [h, not_lt.mp h]
      have hFm_slice : Integrable (fun x => Fm t x) volume := by
        refine (hdiv_int.sub h1_int).congr (of_forall fun x => ?_)
        change l24 ψ x - l63 u' t x * l24 ψ x = Fm t x
        linarith [hsum x]
      have hadd := integral_add hFm_slice h1_int
      have hzero : ∫ x, (Fm t x + l63 u' t x * l24 ψ x) = 0 := by
        simp_rw [hsum]; exact l55 hψ hcomp
      rw [hzero] at hadd
      rw [← hcongr_u t]; linarith
    have hunion : Ioi (0 : ℝ) ∪ Iic (0 : ℝ) = univ := by
      ext t; simp only [mem_union, mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
      exact lt_or_ge 0 t
    rw [← integrableOn_univ, ← hunion]
    exact h_int_Ioi.union h_int_Iic
  calc ofReal (∫ t : ℝ, -(∫ x, l63 u t x * l24 ψ x)) ≤ ∫⁻ t : ℝ, ofReal (-(∫ x, l63 u t x * l24 ψ x)) := by
        have hle : (∫ t : ℝ, -(∫ x, l63 u t x * l24 ψ x)) ≤ ∫ t : ℝ, max (-(∫ x, l63 u t x * l24 ψ x)) 0 := integral_mono hint_all (hint_all.pos_part) fun t => le_max_left _ _
        refine (ofReal_le_ofReal hle).trans ?_
        have hpos_eq := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall fun t => le_max_right (-(∫ x, l63 u t x * l24 ψ x)) 0) hint_all.pos_part.aestronglyMeasurable
        rw [hpos_eq]
        refine ENNReal.ofReal_toReal_le.trans ?_
        refine lintegral_mono fun t => ?_
        by_cases h : 0 ≤ -(∫ x, l63 u t x * l24 ψ x)
        · rw [max_eq_left h]
        · rw [max_eq_right (not_le.mp h).le, ofReal_zero]; exact bot_le
    _ ≤ ∫⁻ t : ℝ, bvVar (l63 u t) U := by
        refine lintegral_mono fun t => ?_
        unfold bvVar
        exact le_iSup_of_le ψ (le_iSup_of_le hψ (le_iSup_of_le hcomp (le_iSup_of_le hsub (le_iSup_of_le hnorm le_rfl))))
noncomputable def l88 (u : Space n → ℝ) (t : ℝ) : VectorMeasure (Space n) (Space n) := by
  classical
  exact if h : LocallyIntegrable (l63 u t) volume ∧ bvVar (l63 u t) univ < ⊤ then Classical.choose (l62 h.1 h.2)
  else 0
lemma l89 (u : Space n → ℝ) (t : ℝ) : IsFiniteMeasure (l88 u t).variation := by
  classical
  unfold l88
  split_ifs with h
  · exact (Classical.choose_spec (l62 h.1 h.2)).1
  · simp only [VectorMeasure.variation_zero]; infer_instance
lemma l90 {u : Space n → ℝ} {t : ℝ}
    (hloc : LocallyIntegrable (l63 u t) volume) (hbv : bvVar (l63 u t) univ < ⊤) :
    HasFiniteWeakDerivative (l63 u t) (l88 u t) := by
  classical
  unfold l88
  rw [dif_pos ⟨hloc, hbv⟩]
  exact Classical.choose_spec (l62 hloc hbv)
lemma l91 {u : Space n → ℝ} (hu : AEMeasurable u volume) {U : Set (Space n)} (hU : IsOpen U) (t : ℝ) : (l88 u t).variation U = {s : ℝ | bvVar (l63 u s) univ < ⊤}.indicator (fun s => bvVar (l63 u s) U) t := by
  classical
  have hloc : LocallyIntegrable (l63 u t) volume := l67 hu t
  by_cases hbv : bvVar (l63 u t) univ < ⊤
  · rw [indicator_of_mem (s := {s : ℝ | bvVar (l63 u s) univ < ⊤}) hbv]
    exact (l34 hloc (l90 hloc hbv) hU).symm
  · rw [indicator_of_notMem (s := {s : ℝ | bvVar (l63 u s) univ < ⊤}) hbv]
    unfold l88
    rw [dif_neg (fun h => hbv h.2), VectorMeasure.variation_zero]
    simp
lemma l92 {u : Space n → ℝ} (hu : AEMeasurable u volume) {E : Set (Space n)} (hE : MeasurableSet E) : Measurable (fun t : ℝ => (l88 u t).variation E) := by
  have hgood_meas : MeasurableSet {s : ℝ | bvVar (l63 u s) univ < ⊤} := measurableSet_lt (l69 hu univ) measurable_const
  have hopen : ∀ U : Set (Space n), IsOpen U → Measurable (fun t : ℝ => (l88 u t).variation U) := by
    intro U hU
    have heq : (fun t : ℝ => (l88 u t).variation U) = {s : ℝ | bvVar (l63 u s) univ < ⊤}.indicator (fun s => bvVar (l63 u s) U) :=
      funext (l91 hu hU)
    rw [heq]
    exact (l69 hu U).indicator hgood_meas
  have : ∀ t : ℝ, IsFiniteMeasure (l88 u t).variation := l89 u
  refine MeasurableSpace.induction_on_inter (C := fun s _ =>
      Measurable (fun t : ℝ => (l88 u t).variation s))
    (s := {U : Set (Space n) | IsOpen U})
    (BorelSpace.measurable_eq (α := Space n))
    (fun U hU V hV _ => IsOpen.inter (s := U) (t := V) hU hV)
    (by simp [measurable_const])
    (fun U hU => hopen U hU)
    (fun s hs hm => ?_)
    (fun f hdisj hfm hm => ?_)
    E hE
  · have hcompl : (fun t : ℝ => (l88 u t).variation sᶜ) = fun t : ℝ => (l88 u t).variation univ - (l88 u t).variation s := by
      ext t
      exact measure_compl hs (measure_ne_top _ _)
    rw [hcompl]
    exact (hopen univ isOpen_univ).sub hm
  · have hunion : (fun t : ℝ => (l88 u t).variation (⋃ i, f i)) = fun t : ℝ => ∑' i, (l88 u t).variation (f i) := by
      ext t
      exact measure_iUnion hdisj hfm
    rw [hunion]
    exact Measurable.tsum hm
theorem l93 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_int : Integrable u volume) (hu : HasFiniteWeakDerivative u Du)
    {E : Set (Space n)} (hE : MeasurableSet E) :
    Du.variation E = ∫⁻ t : ℝ, (l88 u t).variation E := by
  have : IsFiniteMeasure Du.variation := hu.1
  have hae_fin : ∀ᵐ t : ℝ ∂volume, bvVar (l63 u t) univ < ⊤ := ae_lt_top (l69 hu_int.aemeasurable univ) (lt_of_le_of_lt (l85 hu_int hu) (measure_lt_top _ _)).ne
  let ν : Measure (Space n) := Measure.ofMeasurable (fun s _ => ∫⁻ t : ℝ, (l88 u t).variation s) (by simp) (fun f hfm hdisj => by
        have heq : (fun t : ℝ => (l88 u t).variation (⋃ i, f i)) =
            fun t : ℝ => ∑' i, (l88 u t).variation (f i) := by
          ext t; exact measure_iUnion hdisj hfm
        rw [heq]
        exact lintegral_tsum fun i => (l92 hu_int.aemeasurable (hfm i)).aemeasurable)
  have hν_apply : ∀ s : Set (Space n), MeasurableSet s → ν s = ∫⁻ t : ℝ, (l88 u t).variation s := fun s hs =>
    Measure.ofMeasurable_apply s hs
  have hopen_eq : ∀ U : Set (Space n), IsOpen U → ν U = ∫⁻ t : ℝ, bvVar (l63 u t) U := by
    intro U hU
    rw [hν_apply U hU.measurableSet]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_fin] with t ht
    rw [l91 hu_int.aemeasurable hU t, indicator_of_mem (s := {s : ℝ | bvVar (l63 u s) univ < ⊤}) ht]
  have huniv_eq : Du.variation univ = ν univ := by
    rw [hopen_eq univ isOpen_univ]
    exact le_antisymm (l87 hu_int hu isOpen_univ) (l85 hu_int hu)
  have : IsFiniteMeasure ν := ⟨by rw [← huniv_eq]; exact measure_lt_top _ _⟩
  have hle : Du.variation ≤ ν := by
    refine Measure.le_iff.mpr fun s hs => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hlt : ν s < ν s + (ε : ℝ≥0∞) := ENNReal.lt_add_right (measure_ne_top ν s) (ENNReal.coe_pos.mpr hε).ne'
    obtain ⟨U, hsU, hU, hνU⟩ := (inferInstance : ν.OuterRegular).outerRegular hs (ν s + ε) hlt
    calc Du.variation s ≤ Du.variation U := measure_mono hsU
      _ ≤ ∫⁻ t : ℝ, bvVar (l63 u t) U := l87 hu_int hu hU
      _ = ν U := (hopen_eq U hU).symm
      _ ≤ ν s + ε := hνU.le
  have hmeas_eq : Du.variation = ν := Measure.eq_of_le_of_measure_univ_eq hle huniv_eq
  rw [hmeas_eq, hν_apply E hE]
lemma l94 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_int : Integrable u volume) (hu : HasFiniteWeakDerivative u Du) :
    ∀ᵐ t : ℝ ∂volume, bvVar (l63 u t) univ < ⊤ := by
  have : IsFiniteMeasure Du.variation := hu.1
  exact ae_lt_top (l69 hu_int.aemeasurable univ) (lt_of_le_of_lt (l85 hu_int hu) (measure_lt_top _ _)).ne
private lemma l95 {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]
lemma l96 {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι) (hs : s.Nonempty) (h : ι → α → ℝ≥0∞) (hm : ∀ i ∈ s, AEMeasurable (h i) μ) : ∫⁻ x, (∏ i ∈ s, (h i x) ^ ((1 : ℝ) / (s.card : ℝ))) ∂μ ≤ ∏ i ∈ s, (∫⁻ x, h i x ∂μ) ^ ((1 : ℝ) / (s.card : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have ht_pos : (0 : ℝ) < (t.card : ℝ) := cast_pos.mpr ht.card_pos
      have hs_card : ((insert a t).card : ℝ) = (t.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]
      let p : ℝ := (t.card : ℝ) + 1
      let q : ℝ := ((t.card : ℝ) + 1) / (t.card : ℝ)
      have hp_pos : 0 < p := by positivity
      have hq_pos : 0 < q := by positivity
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        refine ⟨by linarith, ?_⟩
        dsimp only [p, q]
        field_simp [ht_pos.ne', hp_pos.ne']
        ring
      have hm_a : AEMeasurable (h a) μ := hm a (Finset.mem_insert_self a t)
      have hm_t : ∀ i ∈ t, AEMeasurable (h i) μ := fun i hi =>
        hm i (Finset.mem_insert_of_mem hi)
      let F : α → ℝ≥0∞ := fun x => (h a x) ^ ((1 : ℝ) / p)
      let G : α → ℝ≥0∞ := fun x => (∏ i ∈ t, (h i x) ^ ((1 : ℝ) / (t.card : ℝ))) ^ ((1 : ℝ) / q)
      have hF_meas : AEMeasurable F μ := hm_a.pow_const _
      have hG_meas : AEMeasurable G μ := by
        have hprod : AEMeasurable (fun x => ∏ i ∈ t, (h i x) ^ ((1 : ℝ) / (t.card : ℝ))) μ := Finset.aemeasurable_fun_prod t fun i hi => (hm_t i hi).pow_const _
        exact hprod.pow_const _
      have hsplit : ∀ x, ∏ i ∈ insert a t, (h i x) ^ ((1 : ℝ) / ((insert a t).card : ℝ)) = F x * G x := fun x => by
        rw [hs_card, Finset.prod_insert hat]
        dsimp only [F, G]
        congr 1
        rw [l95 _ _ (by positivity)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        dsimp only [p, q]
        field_simp [ht_pos.ne', hp_pos.ne']
      have hFp : ∀ x, (F x) ^ p = h a x := fun x => by
        dsimp only [F]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      have hGq : ∀ x, (G x) ^ q = ∏ i ∈ t, (h i x) ^ ((1 : ℝ) / (t.card : ℝ)) := fun x => by
        dsimp only [G]
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      calc ∫⁻ x, (∏ i ∈ insert a t, (h i x) ^ ((1 : ℝ) / ((insert a t).card : ℝ))) ∂μ = ∫⁻ x, (F * G) x ∂μ := lintegral_congr hsplit
        _ ≤ (∫⁻ x, (F x) ^ p ∂μ) ^ (1 / p) * (∫⁻ x, (G x) ^ q ∂μ) ^ (1 / q) := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF_meas hG_meas
        _ = (∫⁻ x, h a x ∂μ) ^ (1 / p) * (∫⁻ x, (∏ i ∈ t, (h i x) ^ ((1 : ℝ) / (t.card : ℝ))) ∂μ) ^ (1 / q) := by
            simp_rw [hFp, hGq]
        _ ≤ (∫⁻ x, h a x ∂μ) ^ (1 / p) * (∏ i ∈ t, (∫⁻ x, h i x ∂μ) ^ ((1 : ℝ) / (t.card : ℝ))) ^ (1 / q) := by
            refine mul_le_mul' le_rfl ?_
            exact ENNReal.rpow_le_rpow (ih ht hm_t) (by positivity)
        _ = ∏ i ∈ insert a t, (∫⁻ x, h i x ∂μ) ^ ((1 : ℝ) / ((insert a t).card : ℝ)) := by
            rw [hs_card, Finset.prod_insert hat]
            congr 1
            rw [l95 _ _ (by positivity)]
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← ENNReal.rpow_mul]
            congr 1
            dsimp only [p, q]
            field_simp [ht_pos.ne', hp_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp
private noncomputable def l97 {m : ℕ} (j : Fin m) (g : (Fin m → ℝ) → ℝ≥0∞) : (Fin m → ℝ) → ℝ≥0∞ := fun x => ∫⁻ t : ℝ, g (Function.update x j t)
private lemma l98 {m : ℕ} (j : Fin m) {g : (Fin m → ℝ) → ℝ≥0∞}
    (hg : Measurable g) : Measurable (l97 j g) := by
  have hupd : Measurable (fun p : (Fin m → ℝ) × ℝ => Function.update p.1 j p.2) := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hkj : k = j
    · subst hkj; simpa using measurable_snd
    · simp only [Function.update_of_ne hkj]
      exact (measurable_pi_apply k).comp measurable_fst
  exact (hg.comp hupd).lintegral_prod_right'
private lemma l99 {m : ℕ} (j : Fin m) {g₁ g₂ : (Fin m → ℝ) → ℝ≥0∞}
    (hle : ∀ x, g₁ x ≤ g₂ x) (x : Fin m → ℝ) :
    l97 j g₁ x ≤ l97 j g₂ x :=
  lintegral_mono fun _ => hle _
private lemma l100 {m : ℕ} (j : Fin m) (g : (Fin m → ℝ) → ℝ≥0∞) (x : Fin m → ℝ) (t : ℝ) : l97 j g (Function.update x j t) = l97 j g x := by
  dsimp only [l97]
  refine lintegral_congr fun s => ?_
  rw [Function.update_idem]
private lemma l101 {m : ℕ} (j k : Fin m) {g : (Fin m → ℝ) → ℝ≥0∞}
    (hind : ∀ x t, g (Function.update x k t) = g x) (x : Fin m → ℝ) (t : ℝ) :
    l97 j g (Function.update x k t) = l97 j g x := by
  by_cases hjk : j = k
  · subst hjk; exact l100 j g x t
  · dsimp only [l97]
    refine lintegral_congr fun s => ?_
    rw [Function.update_comm (Ne.symm hjk), hind]
private lemma l102 {m : ℕ} (j k : Fin m) {g : (Fin m → ℝ) → ℝ≥0∞}
    (hg : Measurable g) (x : Fin m → ℝ) :
    l97 j (l97 k g) x = l97 k (l97 j g) x := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · dsimp only [l97]
    have hupd : Measurable (fun p : ℝ × ℝ => Function.update (Function.update x j p.1) k p.2) := by
      refine measurable_pi_lambda _ fun l => ?_
      by_cases hlk : l = k
      · subst hlk; simpa using measurable_snd
      · by_cases hlj : l = j
        · subst hlj; simpa [hlk] using measurable_fst
        · simp [hlk, hlj]
    rw [lintegral_lintegral_swap (f := fun t s => g (Function.update (Function.update x j t) k s)) (hg.comp hupd).aemeasurable]
    refine lintegral_congr fun s => lintegral_congr fun t => ?_
    rw [Function.update_comm hjk]
private noncomputable def l103 {m : ℕ} : List (Fin m) → ((Fin m → ℝ) → ℝ≥0∞) → (Fin m → ℝ) → ℝ≥0∞
  | [], g => g
  | j :: L, g => l97 j (l103 L g)
private lemma l104 {m : ℕ} (L : List (Fin m)) {g : (Fin m → ℝ) → ℝ≥0∞}
    (hg : Measurable g) : Measurable (l103 L g) := by
  induction L with
  | nil => exact hg
  | cons j L ih => exact l98 j ih
private lemma l105 {m : ℕ} (L : List (Fin m)) (k : Fin m) {g : (Fin m → ℝ) → ℝ≥0∞} (hind : ∀ x t, g (Function.update x k t) = g x) : ∀ x t, l103 L g (Function.update x k t) = l103 L g x := by
  induction L with
  | nil => exact hind
  | cons j L ih => exact fun x t => l101 j k ih x t
private lemma l106 {m : ℕ} (L : List (Fin m)) (j : Fin m) {g : (Fin m → ℝ) → ℝ≥0∞} (hg : Measurable g) (x : Fin m → ℝ) : l97 j (l103 L g) x = l103 L (l97 j g) x := by
  induction L generalizing x with
  | nil => rfl
  | cons k L ih =>
    dsimp only [l103]
    rw [l102 j k (l104 L hg) x]
    dsimp only [l97]
    exact lintegral_congr fun t => ih (Function.update x k t)
private lemma l107 {p : ℕ} (hp : 1 ≤ p) (L : List (Fin (p + 1))) (hL : L.Nodup) (f : Fin (p + 1) → (Fin (p + 1) → ℝ) → ℝ≥0∞) (hf_meas : ∀ i, Measurable (f i)) (hf_indep : ∀ i x t, f i (Function.update x i t) = f i x) (x : Fin (p + 1) → ℝ) : l103 L (fun z => ∏ i : Fin (p + 1), (f i z) ^ ((1 : ℝ) / (p : ℝ))) x ≤ ∏ i : Fin (p + 1), (l103 (L.erase i) (f i) x) ^ ((1 : ℝ) / (p : ℝ)) := by
  classical
  induction L generalizing x with
  | nil => simp [l103]
  | cons j L' ih =>
    rw [List.nodup_cons] at hL
    have hj_not : j ∉ L' := hL.1
    have hL'_nd : L'.Nodup := hL.2
    dsimp only [l103]
    refine (l99 j (fun z => ih hL'_nd z) x).trans ?_
    let g : Fin (p + 1) → (Fin (p + 1) → ℝ) → ℝ≥0∞ := fun i => l103 (L'.erase i) (f i)
    have hg_meas : ∀ i, Measurable (g i) := fun i => l104 _ (hf_meas i)
    have hg_j_indep : ∀ z t, g j (Function.update z j t) = g j z := l105 (L'.erase j) j (hf_indep j)
    let S : Finset (Fin (p + 1)) := Finset.univ.erase j
    have hS_card : S.card = p := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    dsimp only [l97]
    have hfactor : ∀ t : ℝ, (∏ i : Fin (p + 1), (g i (Function.update x j t)) ^ ((1 : ℝ) / (p : ℝ))) = (g j x) ^ ((1 : ℝ) / (p : ℝ)) * ∏ i ∈ S, (g i (Function.update x j t)) ^ ((1 : ℝ) / (S.card : ℝ)) := fun t => by
      rw [hS_card, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hg_j_indep x t]
    change ∫⁻ t : ℝ, (∏ i : Fin (p + 1), (g i (Function.update x j t)) ^ ((1 : ℝ) / (p : ℝ))) ≤ _
    simp_rw [hfactor]
    have hm_prod : Measurable (fun t : ℝ =>
        ∏ i ∈ S, (g i (Function.update x j t)) ^ ((1 : ℝ) / (S.card : ℝ))) :=
      Finset.measurable_prod S fun i _ =>
        ((hg_meas i).comp (by
          refine measurable_pi_lambda _ fun k => ?_
          by_cases hkj : k = j
          · subst hkj; simp only [Function.update_self]; exact measurable_id
          · simp [hkj])).pow_const _
    rw [lintegral_const_mul _ hm_prod]
    have hholder := l96 (volume : Measure ℝ) S hS_ne (fun i t => g i (Function.update x j t)) (fun i _ => ((hg_meas i).comp (by
        refine measurable_pi_lambda _ fun k => ?_
        by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact measurable_id
        · simp [hkj])).aemeasurable)
    refine (mul_le_mul' le_rfl hholder).trans ?_
    rw [hS_card, ← Finset.mul_prod_erase Finset.univ (fun i => (l103 ((j :: L').erase i) (f i) x) ^ ((1 : ℝ) / (p : ℝ))) (Finset.mem_univ j)]
    have hj_eq : (j :: L').erase j = L'.erase j := by
      rw [List.erase_cons_head]
      have hne_er : ∀ (M : List (Fin (p + 1))), j ∉ M → M.erase j = M := fun M => by
        induction M with
        | nil => intro _; rfl
        | cons a t iht =>
          intro hnot
          have haj : a ≠ j := fun h => hnot (by subst h; exact List.mem_cons_self)
          have hbeq : (a == j) = false := beq_false_of_ne haj
          simp [hbeq, iht fun hm => hnot (List.mem_cons_of_mem a hm)]
      exact (hne_er L' hj_not).symm
    rw [hj_eq]
    refine mul_le_mul' le_rfl ?_
    refine Finset.prod_le_prod' fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hbeq : (j == i) = false := beq_false_of_ne (Ne.symm hij)
    have herase : (j :: L').erase i = j :: L'.erase i := by
      simp [hbeq]
    rw [herase]
    exact le_rfl
private lemma l108 (m : ℕ) (g : (Fin m → ℝ) → ℝ≥0∞) (hg : Measurable g) : l103 (List.finRange m) g 0 = ∫⁻ x : Fin m → ℝ, g x := by
  induction m with
  | zero =>
    have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x => funext fun i => Fin.elim0 i
    have h1 : ∫⁻ x : Fin 0 → ℝ, g x = ∫⁻ _x : Fin 0 → ℝ, g 0 := lintegral_congr fun x => by rw [huniq x]
    rw [h1, lintegral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ]
      simp
    rw [hvol, mul_one]
    rfl
  | succ k ih =>
    rw [List.finRange_succ]
    dsimp only [l103]
    have hmap : ∀ (L : List (Fin k)) (y : Fin (k + 1) → ℝ), l103 (L.map Fin.succ) g y = l103 L (fun z : Fin k → ℝ => g (Fin.cons (y 0) z)) (y ∘ Fin.succ) := by
      intro L
      induction L with
      | nil =>
        intro y
        dsimp only [l103, List.map]
        congr 1
        ext i
        cases i using Fin.cases <;> simp
      | cons j L ihL =>
        intro y
        dsimp only [List.map, l103, l97]
        refine lintegral_congr fun t => ?_
        rw [ihL (Function.update y j.succ t)]
        have h0 : Function.update y j.succ t 0 = y 0 := Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
        have hcomp : Function.update y j.succ t ∘ Fin.succ = Function.update (y ∘ Fin.succ) j t := by
          ext i
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Fin.succ_injective _ |>.ne hij]
        rw [h0, hcomp]
    dsimp only [l97]
    have hstep : ∀ t : ℝ, l103 (List.map Fin.succ (List.finRange k)) g (Function.update 0 0 t) = ∫⁻ z : Fin k → ℝ, g (Fin.cons t z) := by
      intro t
      rw [hmap (List.finRange k) (Function.update 0 0 t)]
      have h0 : Function.update (0 : Fin (k + 1) → ℝ) 0 t 0 = t := by simp
      have hcomp : Function.update (0 : Fin (k + 1) → ℝ) 0 t ∘ Fin.succ = 0 := by
        ext i; simp
      rw [h0, hcomp]
      have hg_cons : Measurable (fun z : Fin k → ℝ => g (Fin.cons t z)) := hg.comp (measurable_pi_lambda _ fun i => by
          cases i using Fin.cases with
          | zero => simp
          | succ j => simpa using measurable_pi_apply j)
      exact ih (fun z => g (Fin.cons t z)) hg_cons
    simp_rw [hstep]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hemp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hsymm := hemp.symm
    have hchange : ∫⁻ x : Fin (k + 1) → ℝ, g x = ∫⁻ p : ℝ × (Fin k → ℝ), g (e.symm p) := (hsymm.lintegral_comp_emb e.symm.measurableEmbedding g).symm
    rw [hchange, Measure.volume_eq_prod, lintegral_prod (f := fun p : ℝ × (Fin k → ℝ) => g (e.symm p)) (hg.comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun t => lintegral_congr fun z => ?_
    congr 1
    ext i
    cases i using Fin.cases <;> simp [e]
lemma l109 {p : ℕ} (hp : 1 ≤ p) (h : Fin (p + 1) → (Fin (p + 1) → ℝ) → ℝ≥0∞) (hh_meas : ∀ i, Measurable (h i)) : ∫⁻ x : Fin (p + 1) → ℝ, (∏ i : Fin (p + 1), (l97 i (h i) x) ^ ((1 : ℝ) / (p : ℝ))) ≤ ∏ i : Fin (p + 1), (∫⁻ x : Fin (p + 1) → ℝ, h i x) ^ ((1 : ℝ) / (p : ℝ)) := by
  let f : Fin (p + 1) → (Fin (p + 1) → ℝ) → ℝ≥0∞ := fun i => l97 i (h i)
  have hf_meas : ∀ i, Measurable (f i) := fun i => l98 i (hh_meas i)
  have hf_indep : ∀ i x t, f i (Function.update x i t) = f i x := fun i => l100 i (h i)
  have hprod_meas : Measurable (fun x : Fin (p + 1) → ℝ =>
      ∏ i : Fin (p + 1), (f i x) ^ ((1 : ℝ) / (p : ℝ))) :=
    Finset.measurable_prod Finset.univ fun i _ => (hf_meas i).pow_const _
  rw [← l108 (p + 1) _ hprod_meas]
  refine (l107 hp (List.finRange (p + 1)) (List.nodup_finRange _) f hf_meas hf_indep 0).trans ?_
  refine Finset.prod_le_prod' fun i _ => ?_
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [← l108 (p + 1) (h i) (hh_meas i)]
  have hperm : ∀ (L : List (Fin (p + 1))), i ∈ L → L.Nodup → ∀ y, l103 (L.erase i) (l97 i (h i)) y = l103 L (h i) y := by
    intro L
    induction L with
    | nil => intro hmem; simp at hmem
    | cons a L' ih =>
      intro hmem hnd y
      rw [List.nodup_cons] at hnd
      by_cases hai : a = i
      · subst hai
        rw [List.erase_cons_head]
        exact (l106 L' a (hh_meas a) y).symm
      · have hmem' : i ∈ L' := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hai
          · exact h
        have hbeq : (a == i) = false := beq_false_of_ne hai
        have herase : (a :: L').erase i = a :: L'.erase i := by simp [hbeq]
        rw [herase]
        dsimp only [l103, l97]
        exact lintegral_congr fun t => ih hmem' hnd.2 (Function.update y a t)
  exact le_of_eq (hperm (List.finRange (p + 1)) (List.mem_finRange i) (List.nodup_finRange _) 0)
lemma l110 {m : ℕ} (hm : 1 ≤ m) {g : Space (m + 1) → ℝ}
    (hg : ContDiff ℝ (1 : WithTop ℕ∞) g) (hg_cs : HasCompactSupport g) (_hg_nn : ∀ x, 0 ≤ g x) :
    (∫⁻ x : Space (m + 1), ofReal (g x) ^ (((m + 1 : ℝ) / (m : ℝ)))) ^
        ((m : ℝ) / (m + 1 : ℝ)) ≤
      ∫⁻ x : Space (m + 1), ‖gradient g x‖ₑ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  let e : Space (m + 1) ≃ᵐ (Fin (m + 1) → ℝ) := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm
  have he_mp : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  let h : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ≥0∞ := fun i x => ‖fderiv ℝ g (e.symm x) (single i 1)‖ₑ
  have hh_meas : ∀ i, Measurable (h i) := fun i => by
    have hcont : Continuous (fun y : Space (m + 1) => fderiv ℝ g y (single i 1)) := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hcont.measurable.comp e.symm.measurable).enorm
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ⊆ closedBall (0 : Space (m + 1)) R := by
    obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : Space (m + 1))
    exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩
  have hftc : ∀ (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ), ofReal (g (e.symm x)) ≤ l97 i (h i) x := by
    intro i x
    let γ : ℝ → Space (m + 1) := fun t => e.symm (Function.update x i t)
    have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • single i 1 := by
      intro t
      ext j
      change Function.update x i t j = Function.update x i 0 j + t * (single i (1 : ℝ)) j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (single i 1) t := fun t => by
      have hfun : γ = fun s => γ 0 + s • single i 1 := funext hγ_eq
      rw [hfun]
      simpa using ((hasDerivAt_id t).smul_const (single i 1)).const_add (γ 0)
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => g (γ s)) (fderiv ℝ g (γ t) (single i 1)) t := fun t =>
      ((hg.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    have hγ_cont : Continuous γ := by
      have hfun : γ = fun s => γ 0 + s • single i 1 := funext hγ_eq
      rw [hfun]; fun_prop
    let a : ℝ := min (x i) (-R - 1)
    have ha_le : a ≤ x i := min_le_left _ _
    have hg_a : g (γ a) = 0 := by
      have hnot : γ a ∉ tsupport g := by
        intro hmem
        have hnorm : ‖γ a‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub hmem)
        have hcoord : |a| ≤ ‖γ a‖ := by
          have hi : (γ a) i = a := by change Function.update x i a i = a; simp
          calc |a| = ‖(γ a) i‖ := by rw [hi, norm_eq_abs]
            _ ≤ ‖γ a‖ := PiLp.norm_apply_le (γ a) i
        have ha_neg : a ≤ -R - 1 := min_le_right _ _
        rw [abs_of_neg (by linarith)] at hcoord
        linarith
      exact image_eq_zero_of_notMem_tsupport hnot
    have hgx_eq : g (e.symm x) = ∫ t in a..(x i), fderiv ℝ g (γ t) (single i 1) := by
      have hderiv_eq : deriv (fun s => g (γ s)) = fun t => fderiv ℝ g (γ t) (single i 1) :=
        funext fun t => (hcomp_deriv t).deriv
      have hint := intervalIntegral.integral_deriv_eq_sub (a := a) (b := x i) (fun t _ => (hcomp_deriv t).differentiableAt) (by
          rw [hderiv_eq]
          exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hγ_cont).intervalIntegrable _ _)
      rw [hderiv_eq, hg_a, sub_zero] at hint
      have hγx : γ (x i) = e.symm x := by
        dsimp only [γ]; congr 1; exact Function.update_eq_self i x
      rw [← hγx, ← hint]
    rw [hgx_eq, intervalIntegral.integral_of_le ha_le]
    calc ofReal (∫ t in Ioc a (x i), fderiv ℝ g (γ t) (single i 1)) ≤ ofReal ‖∫ t in Ioc a (x i), fderiv ℝ g (γ t) (single i 1)‖ := ofReal_le_ofReal (le_trans (le_abs_self _) (by rw [norm_eq_abs]))
      _ = ‖∫ t in Ioc a (x i), fderiv ℝ g (γ t) (single i 1)‖ₑ := ofReal_norm _
      _ ≤ ∫⁻ t in Ioc a (x i), ‖fderiv ℝ g (γ t) (single i 1)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ t : ℝ, ‖fderiv ℝ g (γ t) (single i 1)‖ₑ := setLIntegral_le_lintegral _ _
  have hle_lw : ∫⁻ x : Space (m + 1), ofReal (g x) ^ (((m + 1 : ℝ) / (m : ℝ))) ≤ (∫⁻ x : Space (m + 1), ‖gradient g x‖ₑ) ^ (((m + 1 : ℝ) / (m : ℝ))) := by
    have hchange : ∫⁻ x : Space (m + 1), ofReal (g x) ^ (((m + 1 : ℝ) / (m : ℝ))) = ∫⁻ x : Fin (m + 1) → ℝ, ofReal (g (e.symm x)) ^ (((m + 1 : ℝ) / (m : ℝ))) := (he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding _).symm
    rw [hchange]
    have hpt : ∀ x : Fin (m + 1) → ℝ, ofReal (g (e.symm x)) ^ (((m + 1 : ℝ) / (m : ℝ))) ≤ ∏ i : Fin (m + 1), (l97 i (h i) x) ^ ((1 : ℝ) / (m : ℝ)) := fun x => by
      have hpow_prod : ofReal (g (e.symm x)) ^ (((m + 1 : ℝ) / (m : ℝ))) = ∏ _i : Fin (m + 1), ofReal (g (e.symm x)) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 1
        push_cast; ring
      rw [hpow_prod]
      exact Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (hftc i x) (by positivity)
    refine (lintegral_mono hpt).trans ((l109 hm h hh_meas).trans ?_)
    have hcoord_le : ∀ i : Fin (m + 1), ∫⁻ x : Fin (m + 1) → ℝ, h i x ≤ ∫⁻ x : Space (m + 1), ‖gradient g x‖ₑ := by
      intro i
      have hch : ∫⁻ x : Fin (m + 1) → ℝ, h i x = ∫⁻ y : Space (m + 1), ‖fderiv ℝ g y (single i 1)‖ₑ := he_mp.symm.lintegral_comp_emb e.symm.measurableEmbedding (fun y : Space (m + 1) => ‖fderiv ℝ g y (single i 1)‖ₑ)
      rw [hch]
      refine lintegral_mono fun y => ?_
      rw [← ofReal_norm, ← ofReal_norm]
      refine ofReal_le_ofReal ?_
      have hin : inner ℝ (gradient g y) (single i 1) = fderiv ℝ g y (single i 1) := inner_gradient_left
      rw [← hin]
      calc ‖inner ℝ (gradient g y) (single i 1)‖
          ≤ ‖gradient g y‖ * ‖single i (1 : ℝ)‖ := norm_inner_le_norm _ _
        _ = ‖gradient g y‖ := by rw [norm_single, norm_one, mul_one]
    calc ∏ i : Fin (m + 1), (∫⁻ x : Fin (m + 1) → ℝ, h i x) ^ ((1 : ℝ) / (m : ℝ)) ≤ ∏ _i : Fin (m + 1), (∫⁻ y : Space (m + 1), ‖gradient g y‖ₑ) ^ ((1 : ℝ) / (m : ℝ)) := Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (hcoord_le i) (by positivity)
      _ = (∫⁻ y : Space (m + 1), ‖gradient g y‖ₑ) ^ (((m + 1 : ℝ) / (m : ℝ))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 1; push_cast; ring
  have hraise := ENNReal.rpow_le_rpow hle_lw (by positivity : (0 : ℝ) ≤ (m : ℝ) / (m + 1 : ℝ))
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hm_pos.ne', div_self hm1_pos.ne', ENNReal.rpow_one] at hraise
  exact hraise
theorem l111 (hn : 0 < n) {E : Set (Space n)} (hE_meas : MeasurableSet E) (hE_bdd : Bornology.IsBounded E) (hE_pos : 0 < volume E) (hbv : bvVar (E.indicator (fun _ => (1 : ℝ))) univ < ⊤) : (volume.real E) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ (bvVar (E.indicator (fun _ => (1 : ℝ))) univ).toReal := by
  let f : Space n → ℝ := E.indicator (fun _ => (1 : ℝ))
  have hE_fin : volume E < ⊤ := hE_bdd.measure_lt_top
  have hf_int : Integrable f volume := (integrableOn_const (C := (1 : ℝ)) hE_fin.ne).integrable_indicator hE_meas
  have hf_cs : HasCompactSupport f := by
    obtain ⟨R, hR⟩ := hE_bdd.subset_closedBall (0 : Space n)
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) R) fun x hx => ?_
    apply hR
    by_contra hnot
    exact hx (indicator_of_notMem hnot _)
  obtain ⟨Df, hDf⟩ := l62 hf_int.locallyIntegrable hbv
  have hDf_eq : Df.variation univ = bvVar f univ := (l34 hf_int.locallyIntegrable hDf isOpen_univ).symm
  obtain ⟨φ, _, hφ_ae⟩ := l53 hf_int
  have hε_pos : ∀ j : ℕ, (0 : ℝ) < 1 / ((Nat.cast (φ j) : ℝ) + 1) := fun j => by positivity
  let fk : ℕ → Space n → ℝ := fun j => l37 (1 / ((Nat.cast (φ j) : ℝ) + 1)) (hε_pos j) f
  have hfk_nn : ∀ j x, 0 ≤ fk j x := fun j x => by
    dsimp only [fk]
    show 0 ≤ ∫ y, l36 _ _ y * f (x - y)
    refine integral_nonneg fun y => mul_nonneg (l38 _ _ y) ?_
    dsimp only [f]
    by_cases h : x - y ∈ E <;> simp [h]
  have hfk_grad : ∀ j, ∫⁻ x, ‖gradient (fk j) x‖ₑ ≤ bvVar f univ := fun j => by
    rw [← hDf_eq]
    exact l60 hf_int.locallyIntegrable hDf _ (hε_pos j)
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      have hexp : ((1 : ℝ) - 1) / (1 : ℝ) = 0 := by norm_num
      simp only [Nat.zero_add, Nat.cast_one, hexp, rpow_zero]
      have hne : (E ∩ {x | Tendsto (fun j => fk j x) atTop (𝓝 (f x))}).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : E ⊆ {x | ¬ Tendsto (fun j => fk j x) atTop (𝓝 (f x))} := by
          intro x hx hlim
          have : x ∈ (∅ : Set (Space 1)) := hemp ▸ ⟨hx, hlim⟩
          exact this
        have hnull : volume {x | ¬ Tendsto (fun j => fk j x) atTop (𝓝 (f x))} = 0 := hφ_ae
        have h0 : volume E = 0 := le_antisymm ((measure_mono hsub).trans hnull.le) bot_le
        exact hE_pos.ne' h0
      obtain ⟨x₀, hx₀E, hx₀_lim⟩ := hne
      have hfx₀ : f x₀ = 1 := indicator_of_mem hx₀E _
      change Tendsto (fun j => fk j x₀) atTop (𝓝 (f x₀)) at hx₀_lim
      rw [hfx₀] at hx₀_lim
      have hle_j : ∀ j, fk j x₀ ≤ (bvVar f univ).toReal := by
        intro j
        have hsm : ContDiff ℝ (1 : WithTop ℕ∞) (fk j) := (l45 _ (hε_pos j) hf_int.locallyIntegrable).of_le (by simp)
        have hcs : HasCompactSupport (fk j) := l47 _ (hε_pos j) hf_cs
        obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport (fk j) ⊆ closedBall (0 : Space 1) R := by
          obtain ⟨R, hR⟩ := hcs.isBounded.subset_closedBall (0 : Space 1)
          exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩
        let e : Space 1 ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
        have he_mp : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
        let γ : ℝ → Space 1 := fun t => t • single (0 : Fin 1) 1
        have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (single (0 : Fin 1) 1) t := fun t => by
          simpa using (hasDerivAt_id t).smul_const (single (0 : Fin 1) (1 : ℝ))
        have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => fk j (γ s)) (fderiv ℝ (fk j) (γ t) (single 0 1)) t := fun t => ((hsm.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
        have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
        let t₀ : ℝ := x₀ 0
        have hγt₀ : γ t₀ = x₀ := by ext i; fin_cases i; simp [γ, t₀]
        let a : ℝ := min t₀ (-R - 1)
        have ha_le : a ≤ t₀ := min_le_left _ _
        have hga : fk j (γ a) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
          have hnorm : ‖γ a‖ ≤ R := mem_closedBall_zero_iff.mp (hR_sub hmem)
          have hγn : ‖γ a‖ = |a| := by
            dsimp only [γ]; rw [norm_smul, norm_single, norm_one, mul_one, norm_eq_abs]
          have ha_neg : a ≤ -R - 1 := min_le_right _ _
          rw [hγn, abs_of_neg (by linarith)] at hnorm
          linarith
        have hftc_eq : fk j x₀ = ∫ t in a..t₀, fderiv ℝ (fk j) (γ t) (single 0 1) := by
          have hdeq : deriv (fun s => fk j (γ s)) = fun t => fderiv ℝ (fk j) (γ t) (single 0 1) :=
            funext fun t => (hcomp_deriv t).deriv
          have hint := intervalIntegral.integral_deriv_eq_sub (a := a) (b := t₀) (fun t _ => (hcomp_deriv t).differentiableAt) (by
              rw [hdeq]
              exact (((hsm.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hγ_cont).intervalIntegrable _ _)
          rw [hdeq, hga, sub_zero, hγt₀] at hint
          exact hint.symm
        have h1 : ofReal (fk j x₀) ≤ ∫⁻ t : ℝ, ‖gradient (fk j) (γ t)‖ₑ := by
          rw [hftc_eq, intervalIntegral.integral_of_le ha_le]
          calc ofReal (∫ t in Ioc a t₀, fderiv ℝ (fk j) (γ t) (single 0 1)) ≤ ofReal ‖∫ t in Ioc a t₀, fderiv ℝ (fk j) (γ t) (single 0 1)‖ := ofReal_le_ofReal (le_trans (le_abs_self _) (by rw [norm_eq_abs]))
            _ = ‖∫ t in Ioc a t₀, fderiv ℝ (fk j) (γ t) (single 0 1)‖ₑ := ofReal_norm _
            _ ≤ ∫⁻ t in Ioc a t₀, ‖fderiv ℝ (fk j) (γ t) (single 0 1)‖ₑ := enorm_integral_le_lintegral_enorm _
            _ ≤ ∫⁻ t : ℝ, ‖fderiv ℝ (fk j) (γ t) (single 0 1)‖ₑ := setLIntegral_le_lintegral _ _
            _ ≤ ∫⁻ t : ℝ, ‖gradient (fk j) (γ t)‖ₑ := by
                refine lintegral_mono fun t => ?_
                rw [← ofReal_norm, ← ofReal_norm]
                refine ofReal_le_ofReal ?_
                have hin : inner ℝ (gradient (fk j) (γ t)) (single 0 1) = fderiv ℝ (fk j) (γ t) (single 0 1) := inner_gradient_left
                rw [← hin]
                calc ‖inner ℝ (gradient (fk j) (γ t)) (single 0 1)‖
                    ≤ ‖gradient (fk j) (γ t)‖ * ‖single (0 : Fin 1) (1 : ℝ)‖ := norm_inner_le_norm _ _
                  _ = ‖gradient (fk j) (γ t)‖ := by rw [norm_single, norm_one, mul_one]
        have h2 : ∫⁻ t : ℝ, ‖gradient (fk j) (γ t)‖ₑ = ∫⁻ x : Space 1, ‖gradient (fk j) x‖ₑ := by
          let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
          have he1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
          have hmp : MeasurePreserving (e.trans e1) volume volume := he1.comp he_mp
          have hsymm := hmp.symm
          have hγ_eq_symm : ∀ t : ℝ, (e.trans e1).symm t = γ t := fun t => by
            ext i; fin_cases i; simp [e, e1, γ]
          simp_rw [← hγ_eq_symm]
          exact hsymm.lintegral_comp_emb (e.trans e1).symm.measurableEmbedding (fun x : Space 1 => ‖gradient (fk j) x‖ₑ)
        have h3 : ofReal (fk j x₀) ≤ bvVar f univ := h1.trans (h2 ▸ hfk_grad j)
        rw [← ofReal_toReal hbv.ne] at h3
        exact (ofReal_le_ofReal_iff toReal_nonneg).mp h3
      exact le_of_tendsto hx₀_lim (of_forall hle_j)
    | succ k =>
      let d : ℕ := k + 1
      have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le k)
      have hd_pos : (0 : ℝ) < (d : ℝ) := cast_pos.mpr hd
      have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast [d]; ring
      have hexp_eq : (((k + 1 + 1 : ℕ) : ℝ) - 1) / ((k + 1 + 1 : ℕ) : ℝ) = (d : ℝ) / ((d : ℝ) + 1) := by rw [hcast]; ring
      rw [hexp_eq]
      have hstep : ∀ j : ℕ, ∫⁻ x : Space (d + 1), ofReal (fk j x) ^ (((d : ℝ) + 1) / (d : ℝ)) ≤ (bvVar f univ) ^ (((d : ℝ) + 1) / (d : ℝ)) := fun j => by
        have hsm : ContDiff ℝ (1 : WithTop ℕ∞) (fk j) := (l45 _ (hε_pos j) hf_int.locallyIntegrable).of_le (by simp)
        have hcs : HasCompactSupport (fk j) := l47 _ (hε_pos j) hf_cs
        have hgn := (l110 hd hsm hcs (hfk_nn j)).trans (hfk_grad j)
        have hpow := ENNReal.rpow_le_rpow hgn (by positivity : (0 : ℝ) ≤ ((d : ℝ) + 1) / (d : ℝ))
        rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd1_pos.ne', div_self hd_pos.ne', ENNReal.rpow_one] at hpow
        exact hpow
      have hfatou : volume E ≤ (bvVar f univ) ^ (((d : ℝ) + 1) / (d : ℝ)) := by
        have hmeas_fk : ∀ j : ℕ, Measurable (fun x : Space (d + 1) =>
            ofReal (fk j x) ^ (((d : ℝ) + 1) / (d : ℝ))) := fun j =>
          ((l45 _ (hε_pos j) hf_int.locallyIntegrable).continuous.measurable.ennreal_ofReal).pow_const _
        have hE_eq : volume E = ∫⁻ x : Space (d + 1), ofReal (f x) ^ (((d : ℝ) + 1) / (d : ℝ)) := by
          have hind : (fun x : Space (d + 1) => ofReal (f x) ^ (((d : ℝ) + 1) / (d : ℝ))) = E.indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext x
            dsimp only [f]
            by_cases hx : x ∈ E
            · simp [hx]
            · simp [hx, ENNReal.zero_rpow_of_pos (div_pos hd1_pos hd_pos)]
          rw [hind, lintegral_indicator hE_meas]; simp
        rw [hE_eq]
        have hae_lim : ∀ᵐ x : Space (d + 1) ∂volume, ofReal (f x) ^ (((d : ℝ) + 1) / (d : ℝ)) = liminf (fun j => ofReal (fk j x) ^ (((d : ℝ) + 1) / (d : ℝ))) atTop := by
          filter_upwards [hφ_ae] with x hx
          have hcont : Continuous (fun r : ℝ => ofReal r ^ (((d : ℝ) + 1) / (d : ℝ))) := (ENNReal.continuous_rpow_const.comp continuous_ofReal)
          exact ((hcont.continuousAt.tendsto.comp hx).liminf_eq).symm
        calc ∫⁻ x : Space (d + 1), ofReal (f x) ^ (((d : ℝ) + 1) / (d : ℝ)) = ∫⁻ x : Space (d + 1), liminf (fun j => ofReal (fk j x) ^ (((d : ℝ) + 1) / (d : ℝ))) atTop := lintegral_congr_ae hae_lim
          _ ≤ liminf (fun j => ∫⁻ x : Space (d + 1), ofReal (fk j x) ^ (((d : ℝ) + 1) / (d : ℝ))) atTop := lintegral_liminf_le hmeas_fk
          _ ≤ liminf (fun _ : ℕ => (bvVar f univ) ^ (((d : ℝ) + 1) / (d : ℝ))) atTop := liminf_le_liminf (of_forall hstep)
          _ = (bvVar f univ) ^ (((d : ℝ) + 1) / (d : ℝ)) := liminf_const _
      have hraise := ENNReal.rpow_le_rpow hfatou (by positivity : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 1))
      rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hd_pos.ne', div_self hd1_pos.ne', ENNReal.rpow_one] at hraise
      rw [← ofReal_le_ofReal_iff toReal_nonneg, ofReal_toReal hbv.ne, ← ofReal_rpow_of_nonneg measureReal_nonneg (by positivity), Measure.real, ofReal_toReal hE_fin.ne]
      exact hraise
lemma l112 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    {r η : ℝ} (_hr : 0 < r) (hη : 0 < η) :
    ∫⁻ z in ball (0 : Space n) r, ‖gradient (l37 η hη u) z‖ₑ ≤ Du.variation (ball (0 : Space n) (r + η)) := by
  have : IsFiniteMeasure Du.variation := hu.1
  calc ∫⁻ z in ball (0 : Space n) r, ‖gradient (l37 η hη u) z‖ₑ ≤ ∫⁻ z in ball (0 : Space n) r, ∫⁻ y in ball (0 : Space n) (r + η), ofReal (l36 η hη (z - y)) ∂Du.variation := by
        refine setLIntegral_mono' isOpen_ball.measurableSet fun z hz => ?_
        rw [l59 hu_loc hu η hη z]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_indicator isOpen_ball.measurableSet]
        refine lintegral_mono_ae ?_
        filter_upwards [l21 Du] with y hy
        by_cases hyb : y ∈ ball (0 : Space n) (r + η)
        · rw [indicator_of_mem hyb, ← ofReal_norm, norm_smul, norm_eq_abs, abs_of_nonneg (l38 η hη _)]
          exact ofReal_le_ofReal (mul_le_of_le_one_right (l38 η hη _) hy)
        · rw [indicator_of_notMem hyb]
          have hnot : z - y ∉ Function.support (l36 (n := n) η hη) := by
            rw [l43, mem_ball_zero_iff, not_lt]
            have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
            have hy_ge : r + η ≤ ‖y‖ := not_lt.mp (by rwa [mem_ball_zero_iff] at hyb)
            have htri : ‖y‖ ≤ ‖z‖ + ‖z - y‖ := by
              calc ‖y‖ = ‖z - (z - y)‖ := congrArg norm (by abel : y = z - (z - y))
                _ ≤ ‖z‖ + ‖z - y‖ := norm_sub_le z (z - y)
            linarith
          have h0 : l36 η hη (z - y) = 0 := notMem_support.mp hnot
          simp [h0]
    _ = ∫⁻ y in ball (0 : Space n) (r + η), (∫⁻ z in ball (0 : Space n) r, ofReal (l36 η hη (z - y)) ∂volume) ∂Du.variation := by
        refine lintegral_lintegral_swap ?_
        exact (((l40 (n := n) η hη).continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ y in ball (0 : Space n) (r + η), (1 : ℝ≥0∞) ∂Du.variation := by
        refine lintegral_mono fun y => ?_
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_sub_right_eq_self (fun z => ofReal (l36 (n := n) η hη z)) y]
        have h := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall (l38 (n := n) η hη)) (l40 (n := n) η hη).continuous.aestronglyMeasurable
        rw [l39 (n := n) η hη] at h
        have hne : ∫⁻ z : Space n, ofReal (l36 (n := n) η hη z) ≠ ⊤ := by
          have hi := (l44 (n := n) η hη).2
          refine (lt_of_le_of_lt (lintegral_mono fun z => ?_) hi).ne
          rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 (n := n) η hη z)]
        rw [← ofReal_toReal hne, ← h]; simp
    _ = Du.variation (ball (0 : Space n) (r + η)) := by simp
lemma l113 {g : Space n → ℝ} (hg : ContDiff ℝ (1 : WithTop ℕ∞) g) {r ε : ℝ} (_hr : 0 < r) (hε : 0 < ε) : ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε g x - g x‖ₑ ≤ ofReal ε * ∫⁻ z in ball (0 : Space n) (r + ε), ‖gradient g z‖ₑ := by
  have hcg : Continuous (gradient g) := (toDual ℝ (Space n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hseg : ∀ (x y : Space n), ‖y‖ < ε → ‖g (x - y) - g x‖ₑ ≤ ofReal ε * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g (x - t • y)‖ₑ := by
    intro x y hy
    let γ : ℝ → Space n := fun t => x - t • y
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (-y) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s • y) y t := by
        simpa using (hasDerivAt_id t).smul_const y
      have h2 : HasDerivAt (fun s : ℝ => x - s • y) (0 - y) t := (hasDerivAt_const t x).sub h1
      rwa [zero_sub] at h2
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s => g (γ s)) (fderiv ℝ g (γ t) (-y)) t := fun t =>
      ((hg.differentiable one_ne_zero (γ t)).hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)
    have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
    have hftc : g (x - y) - g x = ∫ t in (0 : ℝ)..1, fderiv ℝ g (γ t) (-y) := by
      have hdeq : deriv (fun s => g (γ s)) = fun t => fderiv ℝ g (γ t) (-y) :=
        funext fun t => (hcomp_deriv t).deriv
      have hint := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1) (fun t _ => (hcomp_deriv t).differentiableAt) (by
          rw [hdeq]
          exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hγ_cont).intervalIntegrable _ _)
      rw [hdeq] at hint
      simpa [γ] using hint.symm
    rw [hftc, intervalIntegral.integral_of_le zero_le_one]
    have hIoc_eq : ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (γ t) (-y)‖ₑ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ g (γ t) (-y)‖ₑ := setLIntegral_congr Ioo_ae_eq_Ioc.symm
    calc ‖∫ t in Ioc (0 : ℝ) 1, fderiv ℝ g (γ t) (-y)‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (γ t) (-y)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t in Ioo (0 : ℝ) 1, ‖fderiv ℝ g (γ t) (-y)‖ₑ := hIoc_eq
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, ofReal ε * ‖gradient g (γ t)‖ₑ := by
          refine lintegral_mono fun t => ?_
          rw [← ofReal_norm, ← ofReal_norm, ← ofReal_mul hε.le]
          refine ofReal_le_ofReal ?_
          have hin : inner ℝ (gradient g (γ t)) (-y) = fderiv ℝ g (γ t) (-y) := inner_gradient_left
          rw [← hin]
          calc ‖inner ℝ (gradient g (γ t)) (-y)‖
              ≤ ‖gradient g (γ t)‖ * ‖-y‖ := norm_inner_le_norm _ _
            _ = ‖y‖ * ‖gradient g (γ t)‖ := by rw [norm_neg, mul_comm]
            _ ≤ ε * ‖gradient g (γ t)‖ := mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
      _ = ofReal ε * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g (γ t)‖ₑ := lintegral_const_mul' _ _ ofReal_ne_top
  have hsub_eq : ∀ x : Space n, l37 ε hε g x - g x = ∫ y, l36 ε hε y * (g (x - y) - g x) := fun x => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space n) ε).exists_bound_of_continuousOn (hg.continuous.comp (continuous_const.sub continuous_id)).continuousOn
    have hint1 : Integrable (fun y => l36 ε hε y * g (x - y)) volume := by
      refine Integrable.mono' ((l44 (n := n) ε hε).mul_const (max M 0)) ((l40 (n := n) ε hε).continuous.aestronglyMeasurable.mul (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
      filter_upwards with y
      rw [norm_mul, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
      by_cases hy : y ∈ closedBall (0 : Space n) ε
      · exact mul_le_mul_of_nonneg_left ((hM y hy).trans (le_max_left _ _)) (l38 ε hε y)
      · have h0 : l36 ε hε y = 0 := image_eq_zero_of_notMem_tsupport (by rw [l42]; exact hy)
        rw [h0]; simp
    have hint2 : Integrable (fun y : Space n => l36 (n := n) ε hε y * g x) volume := (l44 (n := n) ε hε).mul_const (g x)
    have h1 : g x = ∫ y : Space n, l36 (n := n) ε hε y * g x := by
      rw [integral_mul_const, l39, one_mul]
    conv_lhs => rw [h1]
    show (∫ y, l36 ε hε y * g (x - y)) - ∫ y, l36 ε hε y * g x = ∫ y, l36 ε hε y * (g (x - y) - g x)
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (of_forall fun y => (mul_sub _ _ _).symm)
  calc ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε g x - g x‖ₑ ≤ ∫⁻ x in ball (0 : Space n) r, ∫⁻ y in ball (0 : Space n) ε, ofReal (l36 ε hε y) * (ofReal ε * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g (x - t • y)‖ₑ) := by
        refine lintegral_mono fun x => ?_
        rw [hsub_eq x]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_indicator isOpen_ball.measurableSet]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ ball (0 : Space n) ε
        · rw [indicator_of_mem hy, enorm_mul, ← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
          exact mul_le_mul' le_rfl (hseg x y (mem_ball_zero_iff.mp hy))
        · rw [indicator_of_notMem hy]
          have h0 : l36 ε hε y = 0 := notMem_support.mp (by rw [l43]; exact hy)
          simp [h0]
    _ = ∫⁻ y in ball (0 : Space n) ε, ofReal (l36 ε hε y) * (ofReal ε * ∫⁻ x in ball (0 : Space n) r, ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g (x - t • y)‖ₑ) := by
        rw [lintegral_lintegral_swap]
        · refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_const_mul' _ _ ofReal_ne_top]
        · have hm_in : Measurable (fun p : Space n × Space n =>
              ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g (p.1 - t • p.2)‖ₑ) := by
            have hm3 : Measurable (fun q : (Space n × Space n) × ℝ =>
                ‖gradient g (q.1.1 - q.2 • q.1.2)‖ₑ) :=
              (hcg.comp ((continuous_fst.comp continuous_fst).sub (continuous_snd.smul (continuous_snd.comp continuous_fst)))).measurable.enorm
            exact hm3.lintegral_prod_right'
          exact (((l40 (n := n) ε hε).continuous.comp continuous_snd).measurable.ennreal_ofReal.mul (measurable_const.mul hm_in)).aemeasurable
    _ ≤ ∫⁻ y in ball (0 : Space n) ε, ofReal (l36 ε hε y) * (ofReal ε * ∫⁻ z in ball (0 : Space n) (r + ε), ‖gradient g z‖ₑ) := by
        refine setLIntegral_mono' isOpen_ball.measurableSet fun y hy => ?_
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [lintegral_lintegral_swap]
        · calc ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x in ball (0 : Space n) r, ‖gradient g (x - t • y)‖ₑ ≤ ∫⁻ _t in Ioo (0 : ℝ) 1, ∫⁻ z in ball (0 : Space n) (r + ε), ‖gradient g z‖ₑ := by
                refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
                have hshift : ∫⁻ x in ball (0 : Space n) r, ‖gradient g (x - t • y)‖ₑ = ∫⁻ z in (fun x => x - t • y) '' ball (0 : Space n) r, ‖gradient g z‖ₑ := by
                  have hmp := MeasureTheory.measurePreserving_sub_right (volume : Measure (Space n)) (t • y)
                  have hemb : MeasurableEmbedding (fun x : Space n => x - t • y) := (Homeomorph.subRight (t • y)).measurableEmbedding
                  have hpre : (fun x : Space n => x - t • y) ⁻¹'
                      ((fun x => x - t • y) '' ball (0 : Space n) r) = ball (0 : Space n) r := by
                    ext x; simp only [mem_preimage, Set.mem_image]
                    constructor
                    · rintro ⟨w, hw, heq⟩; have : w = x := sub_left_inj.mp heq; rwa [← this]
                    · intro hx; exact ⟨x, hx, rfl⟩
                  have := hmp.setLIntegral_comp_preimage_emb hemb (fun z => ‖gradient g z‖ₑ) ((fun x => x - t • y) '' ball (0 : Space n) r)
                  rwa [hpre] at this
                rw [hshift]
                refine lintegral_mono_set ?_
                rintro _ ⟨x, hx, rfl⟩
                rw [mem_ball_zero_iff] at hx hy ⊢
                calc ‖x - t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_sub_le _ _
                  _ = ‖x‖ + t * ‖y‖ := by rw [norm_smul, norm_eq_abs, abs_of_pos ht.1]
                  _ ≤ ‖x‖ + 1 * ‖y‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _))
                  _ < r + ε := by linarith
            _ = ∫⁻ z in ball (0 : Space n) (r + ε), ‖gradient g z‖ₑ := by
                rw [lintegral_const, restrict_apply_univ, volume_Ioo, sub_zero, ofReal_one, mul_one]
        · exact (hcg.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).measurable.enorm.aemeasurable
    _ = (∫⁻ y in ball (0 : Space n) ε, ofReal (l36 ε hε y)) * (ofReal ε * ∫⁻ z in ball (0 : Space n) (r + ε), ‖gradient g z‖ₑ) := lintegral_mul_const _ (l40 (n := n) ε hε).continuous.measurable.ennreal_ofReal
    _ ≤ ofReal ε * ∫⁻ z in ball (0 : Space n) (r + ε), ‖gradient g z‖ₑ := by
        have hm_le : ∫⁻ y in ball (0 : Space n) ε, ofReal (l36 (n := n) ε hε y) ≤ 1 := by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          have h := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall (l38 (n := n) ε hε)) (l40 (n := n) ε hε).continuous.aestronglyMeasurable
          rw [l39 (n := n) ε hε] at h
          have hne : ∫⁻ y : Space n, ofReal (l36 (n := n) ε hε y) ≠ ⊤ := by
            have hi := (l44 (n := n) ε hε).2
            refine (lt_of_le_of_lt (lintegral_mono fun y => ?_) hi).ne
            rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 (n := n) ε hε y)]
          rw [← ofReal_toReal hne, ← h]; simp
        exact (mul_le_mul' hm_le le_rfl).trans (by rw [one_mul])
lemma l114 {u : Space n → ℝ} {Du : VectorMeasure (Space n) (Space n)}
    (hu_meas : AEMeasurable u volume) (hu_bdd : ∀ x, |u x| ≤ 1)
    (hu : HasFiniteWeakDerivative u Du) {r ε R : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hR : r + ε < R) :
    ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε u x - u x‖ₑ ≤ ofReal ε * Du.variation (ball (0 : Space n) R) := by
  have : IsFiniteMeasure Du.variation := hu.1
  have hu_loc : LocallyIntegrable u volume := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
    exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hu_meas.aestronglyMeasurable.restrict (of_forall fun y => by rw [norm_eq_abs]; exact hu_bdd y)
  let ucut : Space n → ℝ := (ball (0 : Space n) (R + 2)).indicator u
  have hucut_int : Integrable ucut volume := IntegrableOn.integrable_indicator (Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hu_meas.aestronglyMeasurable.restrict (of_forall fun y => by rw [norm_eq_abs]; exact hu_bdd y)) isOpen_ball.measurableSet
  let δ₀ : ℝ := min (R - (r + ε)) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (sub_pos.mpr hR) zero_lt_one
  obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / δ₀)
  let η : ℕ → ℝ := fun k => 1 / ((k : ℝ) + (N0 : ℝ) + 1)
  have hη_pos : ∀ k, 0 < η k := fun k => by dsimp only [η]; positivity
  have hη_lt : ∀ k, η k < δ₀ := fun k => by
    dsimp only [η]
    have h1 : 1 / δ₀ < (k : ℝ) + (N0 : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hδ₀_pos] at h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + (N0 : ℝ) + 1)]
    linarith
  have hagree : ∀ (k : ℕ) (z : Space n), z ∈ ball (0 : Space n) (R + 1) → l37 (η k) (hη_pos k) u z = l37 (η k) (hη_pos k) ucut z := by
    intro k z hz
    show ∫ y, l36 (η k) (hη_pos k) y * u (z - y) = ∫ y, l36 (η k) (hη_pos k) y * ucut (z - y)
    refine integral_congr_ae (of_forall fun y => ?_)
    dsimp only [ucut]
    by_cases hy : y ∈ ball (0 : Space n) (η k)
    · have hzy : z - y ∈ ball (0 : Space n) (R + 2) := by
        rw [mem_ball_zero_iff] at hz hy ⊢
        calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
          _ < (R + 1) + η k := add_lt_add hz hy
          _ < (R + 1) + 1 := by linarith [hη_lt k, min_le_right (R - (r + ε)) 1]
          _ = R + 2 := by ring
      rw [indicator_of_mem hzy]
    · have h0 : l36 (η k) (hη_pos k) y = 0 := notMem_support.mp (by rw [l43]; exact hy)
      simp [h0]
  have hL1_cut := l52 hucut_int
  have hstep : ∀ k : ℕ, ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε u x - u x‖ₑ ≤ ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) + ofReal ε * Du.variation (ball (0 : Space n) R) + ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) := by
    intro k
    let uk : Space n → ℝ := l37 (η k) (hη_pos k) u
    have huk_c1 : ContDiff ℝ (1 : WithTop ℕ∞) uk := (l45 (η k) (hη_pos k) hu_loc).of_le (by simp)
    have hmid : ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε uk x - uk x‖ₑ ≤ ofReal ε * Du.variation (ball (0 : Space n) R) := by
      refine (l113 huk_c1 hr hε).trans ?_
      refine mul_le_mul' le_rfl ?_
      refine (l112 hu_loc hu (by positivity : 0 < r + ε) (hη_pos k)).trans ?_
      exact measure_mono (ball_subset_ball (by
        linarith [hη_lt k, min_le_left (R - (r + ε)) 1]))
    have htail : ∫⁻ x in ball (0 : Space n) r, ‖uk x - u x‖ₑ ≤ ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) := by
      have hagree_r : ∀ x ∈ ball (0 : Space n) r, ‖uk x - u x‖ₑ = ‖l37 (η k) (hη_pos k) ucut x - ucut x‖ₑ := fun x hx => by
        have hx1 : x ∈ ball (0 : Space n) (R + 1) := ball_subset_ball (by linarith) hx
        have hx2 : x ∈ ball (0 : Space n) (R + 2) := ball_subset_ball (by linarith) hx
        dsimp only [uk, ucut]
        rw [hagree k x hx1, indicator_of_mem hx2]
      calc ∫⁻ x in ball (0 : Space n) r, ‖uk x - u x‖ₑ = ∫⁻ x in ball (0 : Space n) r, ‖l37 (η k) (hη_pos k) ucut x - ucut x‖ₑ := setLIntegral_congr_fun isOpen_ball.measurableSet hagree_r
        _ ≤ ∫⁻ z : Space n, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖ₑ := setLIntegral_le_lintegral _ _
        _ = ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) := by
            have hint := ((l50 (η k) (hη_pos k) hucut_int).sub hucut_int).norm
            have h2 := integral_eq_lintegral_of_nonneg_ae (f := fun z => ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) (of_forall fun _ => norm_nonneg _) ((l50 (η k) (hη_pos k) hucut_int).aestronglyMeasurable.sub hucut_int.aestronglyMeasurable).norm
            have hne : ∫⁻ z, ofReal ‖l37 (η k) (hη_pos k) ucut z - ucut z‖ ≠ ⊤ := by
              have hlt := ((l50 (η k) (hη_pos k) hucut_int).sub hucut_int).2
              exact (lt_of_le_of_lt (lintegral_mono fun z => le_of_eq (ofReal_norm _)) hlt).ne
            rw [h2, ofReal_toReal hne]
            exact lintegral_congr fun z => (ofReal_norm _).symm
    have hhead : ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε u x - l37 ε hε uk x‖ₑ ≤ ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) := by
      have hagree_eps : ∀ x ∈ ball (0 : Space n) r, l37 ε hε u x - l37 ε hε uk x = l37 ε hε (fun z => ucut z - l37 (η k) (hη_pos k) ucut z) x := fun x hx => by
        have hdiff_eq : ∀ f1 f2 : Space n → ℝ, (∀ z, |f1 z| ≤ 1) → (∀ z, |f2 z| ≤ 1) → AEMeasurable f1 volume → AEMeasurable f2 volume → l37 ε hε f1 x - l37 ε hε f2 x = l37 ε hε (fun z => f1 z - f2 z) x := by
          intro f1 f2 hf1 hf2 hm1 hm2
          show (∫ y, l36 ε hε y * f1 (x - y)) - (∫ y, l36 ε hε y * f2 (x - y)) = ∫ y, l36 ε hε y * (f1 (x - y) - f2 (x - y))
          have hi1 : Integrable (fun y => l36 ε hε y * f1 (x - y)) volume := by
            refine Integrable.mono' (l44 (n := n) ε hε) ((l40 (n := n) ε hε).continuous.aestronglyMeasurable.mul (hm1.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left volume x))) ?_
            filter_upwards with y
            rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
            exact mul_le_of_le_one_right (l38 ε hε y) (hf1 _)
          have hi2 : Integrable (fun y => l36 ε hε y * f2 (x - y)) volume := by
            refine Integrable.mono' (l44 (n := n) ε hε) ((l40 (n := n) ε hε).continuous.aestronglyMeasurable.mul (hm2.aestronglyMeasurable.comp_measurePreserving (measurePreserving_sub_left volume x))) ?_
            filter_upwards with y
            rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (l38 ε hε y)]
            exact mul_le_of_le_one_right (l38 ε hε y) (hf2 _)
          rw [← integral_sub hi1 hi2]
          exact integral_congr_ae (of_forall fun y => (mul_sub _ _ _).symm)
        have huk_bdd : ∀ z, |uk z| ≤ 1 := l48 _ _ zero_le_one hu_bdd
        rw [hdiff_eq u uk hu_bdd huk_bdd hu_meas huk_c1.continuous.measurable.aemeasurable]
        show ∫ y, l36 ε hε y * (u (x - y) - uk (x - y)) = ∫ y, l36 ε hε y * (ucut (x - y) - l37 (η k) (hη_pos k) ucut (x - y))
        refine integral_congr_ae (of_forall fun y => ?_)
        dsimp only [uk, ucut]
        by_cases hy : y ∈ ball (0 : Space n) ε
        · have hxy1 : x - y ∈ ball (0 : Space n) (R + 1) := by
            rw [mem_ball_zero_iff] at hx hy ⊢
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ < r + ε := add_lt_add hx hy
              _ < R + 1 := by linarith
          have hxy2 : x - y ∈ ball (0 : Space n) (R + 2) := ball_subset_ball (by linarith) hxy1
          rw [hagree k (x - y) hxy1, indicator_of_mem hxy2]
        · have h0 : l36 ε hε y = 0 := notMem_support.mp (by rw [l43]; exact hy)
          simp [h0]
      calc ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε u x - l37 ε hε uk x‖ₑ = ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε (fun z => ucut z - l37 (η k) (hη_pos k) ucut z) x‖ₑ := setLIntegral_congr_fun isOpen_ball.measurableSet fun x hx => by rw [hagree_eps x hx]
        _ ≤ ∫⁻ x : Space n, ‖l37 ε hε (fun z => ucut z - l37 (η k) (hη_pos k) ucut z) x‖ₑ := setLIntegral_le_lintegral _ _
        _ = ofReal (∫ x, ‖l37 ε hε (fun z => ucut z - l37 (η k) (hη_pos k) ucut z) x‖) := by
            have hdiff_int : Integrable (fun z => ucut z - l37 (η k) (hη_pos k) ucut z) volume := hucut_int.sub (l50 _ _ hucut_int)
            have hint := (l50 ε hε hdiff_int).norm
            have h2 := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall fun _ => norm_nonneg _) hint.aestronglyMeasurable
            have hne : ∫⁻ x, ofReal ‖l37 ε hε (fun z => ucut z - l37 (η k) (hη_pos k) ucut z) x‖ ≠ ⊤ := by
              have hlt := (l50 ε hε hdiff_int).2
              exact (lt_of_le_of_lt (lintegral_mono fun x => le_of_eq (ofReal_norm _)) hlt).ne
            rw [h2, ofReal_toReal hne]
            exact lintegral_congr fun x => (ofReal_norm _).symm
        _ ≤ ofReal (∫ z, ‖ucut z - l37 (η k) (hη_pos k) ucut z‖) := ofReal_le_ofReal (l51 ε hε (hucut_int.sub (l50 _ _ hucut_int)))
        _ = ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) := by
            congr 1; exact integral_congr_ae (of_forall fun z => norm_sub_rev _ _)
    have htri : ∀ x, ‖l37 ε hε u x - u x‖ₑ ≤ ‖l37 ε hε u x - l37 ε hε uk x‖ₑ + ‖l37 ε hε uk x - uk x‖ₑ + ‖uk x - u x‖ₑ := by
      intro x
      have hsplit : l37 ε hε u x - u x = (l37 ε hε u x - l37 ε hε uk x) + (l37 ε hε uk x - uk x) + (uk x - u x) := by ring
      rw [hsplit]
      exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
    calc ∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε u x - u x‖ₑ ≤ ∫⁻ x in ball (0 : Space n) r, (‖l37 ε hε u x - l37 ε hε uk x‖ₑ + ‖l37 ε hε uk x - uk x‖ₑ + ‖uk x - u x‖ₑ) := lintegral_mono htri
      _ = (∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε u x - l37 ε hε uk x‖ₑ) + (∫⁻ x in ball (0 : Space n) r, ‖l37 ε hε uk x - uk x‖ₑ) + (∫⁻ x in ball (0 : Space n) r, ‖uk x - u x‖ₑ) := by
          have hm1 : AEMeasurable (fun x => ‖l37 ε hε u x - l37 ε hε uk x‖ₑ) (volume.restrict (ball 0 r)) := ((l45 ε hε hu_loc).continuous.sub (l45 ε hε huk_c1.continuous.locallyIntegrable).continuous).measurable.enorm.aemeasurable
          have hm2 : AEMeasurable (fun x => ‖l37 ε hε uk x - uk x‖ₑ) (volume.restrict (ball 0 r)) := ((l45 ε hε huk_c1.continuous.locallyIntegrable).continuous.sub huk_c1.continuous).measurable.enorm.aemeasurable
          have hm3 : AEMeasurable (fun x => ‖uk x - u x‖ₑ) (volume.restrict (ball 0 r)) := (huk_c1.continuous.aestronglyMeasurable.sub hu_meas.aestronglyMeasurable).enorm.restrict
          rw [lintegral_add_right' (fun x => ‖l37 ε hε u x - l37 ε hε uk x‖ₑ + ‖l37 ε hε uk x - uk x‖ₑ) hm3, lintegral_add_right' (fun x => ‖l37 ε hε u x - l37 ε hε uk x‖ₑ) hm2]
      _ ≤ ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) + ofReal ε * Du.variation (ball (0 : Space n) R) + ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) := add_le_add (add_le_add hhead hmid) htail
  have hlim_zero : Tendsto (fun k : ℕ =>
      ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k : ℕ => k + N0) atTop atTop := tendsto_add_atTop_nat N0
    have hreal := hL1_cut.comp hshift
    have h0 := continuous_ofReal.continuousAt.tendsto.comp hreal
    rw [ofReal_zero] at h0
    refine h0.congr fun k => ?_
    dsimp only [Function.comp_apply]
    congr 1; congr 1; ext z; congr 1; congr 1
    dsimp only [η]; push_cast; ring
  have hlim_rhs : Tendsto (fun k : ℕ =>
      ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖) + ofReal ε * Du.variation (ball (0 : Space n) R) + ofReal (∫ z, ‖l37 (η k) (hη_pos k) ucut z - ucut z‖))
      atTop (𝓝 (ofReal ε * Du.variation (ball (0 : Space n) R))) := by
    have h1 := (hlim_zero.add (tendsto_const_nhds (x := ofReal ε * Du.variation (ball (0 : Space n) R)))).add hlim_zero
    simpa only [zero_add, add_zero] using h1
  exact ge_of_tendsto hlim_rhs (of_forall hstep)
lemma l115 (ε : ℝ) (hε : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : Space n → ℝ), AEMeasurable f volume → (∀ x, |f x| ≤ 1) → ∀ x y : Space n, |l37 ε hε f x - l37 ε hε f y| ≤ L * ‖x - y‖ := by
  let ρ : Space n → ℝ := l36 (n := n) ε hε
  have hρ_c1 : ContDiff ℝ (1 : WithTop ℕ∞) ρ := (l40 (n := n) ε hε).of_le (by simp)
  have hρ_cs : HasCompactSupport ρ := l41 (n := n) ε hε
  have hcont_df : Continuous (fderiv ℝ ρ) := hρ_c1.continuous_fderiv one_ne_zero
  have hcs_df : HasCompactSupport (fderiv ℝ ρ) := HasCompactSupport.of_support_subset_isCompact hρ_cs fun y hy => by
      by_contra hnot
      have hev : ρ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      exact hy (by rw [hev.fderiv_eq]; ext v; rw [fderiv_const_apply])
  have hint_df : Integrable (fun y => ‖fderiv ℝ ρ y‖) volume := hcont_df.norm.integrable_of_hasCompactSupport hcs_df.norm
  refine ⟨∫ y, ‖fderiv ℝ ρ y‖, integral_nonneg fun _ => norm_nonneg _, fun f hf_meas hf_bdd x y => ?_⟩
  have hf_loc : LocallyIntegrable f volume := by
    intro z
    refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
    exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hf_meas.aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd w)
  have hdiff : ∀ z : Space n, DifferentiableAt ℝ (l37 ε hε f) z := fun z =>
    (hρ_cs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ_c1 hf_loc z).differentiableAt
  have hnorm_fd : ∀ z : Space n, ‖fderiv ℝ (l37 ε hε f) z‖ ≤ ∫ w, ‖fderiv ℝ ρ w‖ := by
    intro z
    have hfd := (hρ_cs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ_c1 hf_loc z).fderiv
    change ‖fderiv ℝ (convolution ρ f (lsmul ℝ ℝ) volume) z‖ ≤ _
    rw [hfd]
    show ‖∫ w, precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ w) (f (z - w))‖ ≤ ∫ w, ‖fderiv ℝ ρ w‖
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) hint_df (of_forall fun w => ?_)
    dsimp only
    have hle : ‖precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ w) (f (z - w))‖ ≤ ‖fderiv ℝ ρ w‖ := by
      refine opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      change ‖fderiv ℝ ρ w v * f (z - w)‖ ≤ ‖fderiv ℝ ρ w‖ * ‖v‖
      rw [norm_eq_abs, abs_mul]
      calc |fderiv ℝ ρ w v| * |f (z - w)|
          ≤ |fderiv ℝ ρ w v| * 1 := mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _)
        _ = ‖fderiv ℝ ρ w v‖ := by rw [mul_one, norm_eq_abs]
        _ ≤ ‖fderiv ℝ ρ w‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    exact hle
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun z _ => hdiff z) (fun z _ => hnorm_fd z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  rwa [norm_eq_abs] at hmv
theorem l116 {f : ℕ → Space n → ℝ} {Df : ℕ → VectorMeasure (Space n) (Space n)}
    {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : ∀ k, AEMeasurable (f k) volume)
    (hf_bdd : ∀ k x, |f k x| ≤ 1)
    (hDf : ∀ k, HasFiniteWeakDerivative (f k) (Df k))
    (hvar : ∀ k, (Df k).variation (ball (0 : Space n) 1) ≤ ofReal M) :
    ∃ (φ : ℕ → ℕ) (g : Space n → ℝ), StrictMono φ ∧ Measurable g ∧ Tendsto (fun k => ∫ x in ball (0 : Space n) 1, ‖f (φ k) x - g x‖) atTop (𝓝 0) ∧ ∀ᵐ x ∂volume.restrict (ball (0 : Space n) 1), Tendsto (fun k => f (φ k) x) atTop (𝓝 (g x)) := by
  let r : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  let ε : ℕ → ℝ := fun m => 1 / (2 * ((m : ℝ) + 2))
  have hr_pos : ∀ m, 0 < r m := fun m => by
    dsimp only [r]
    have h : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hε_pos : ∀ m, 0 < ε m := fun m => by dsimp only [ε]; positivity
  have hrε_lt : ∀ m, r m + ε m < 1 := fun m => by
    dsimp only [r, ε]
    have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h : 1 / (2 * ((m : ℝ) + 2)) < 1 / ((m : ℝ) + 2) := by
      rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
    linarith
  have hstep_sub : ∀ (m : ℕ) (a : ℕ → ℕ), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (fun k =>
          BoundedContinuousFunction.mkOfCompact (⟨fun x : closedBall (0 : Space n) (r m) =>
                l37 (ε m) (hε_pos m) (f (a (ψ k))) x.1, (l45 (ε m) (hε_pos m) (by
                intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
                exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)
                  (hf_meas _).aestronglyMeasurable.restrict
                  (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd _ w))).continuous.comp continuous_subtype_val⟩ : C(↑(closedBall (0 : Space n) (r m)), ℝ))) := by
    intro m a
    let K := closedBall (0 : Space n) (r m)
    have : CompactSpace ↑K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (r m))
    obtain ⟨L, hL_nn, hLip⟩ := l115 (n := n) (ε m) (hε_pos m)
    let F : ℕ → BoundedContinuousFunction ↑K ℝ := fun k =>
      BoundedContinuousFunction.mkOfCompact ⟨fun x : ↑K => l37 (ε m) (hε_pos m) (f (a k)) x.1, (l45 (ε m) (hε_pos m) (by
            intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
            exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)
              (hf_meas _).aestronglyMeasurable.restrict
              (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd _ w))).continuous.comp continuous_subtype_val⟩
    let A : Set (BoundedContinuousFunction ↑K ℝ) := Set.range F
    have hA_bdd : ∀ g ∈ A, ∀ x : ↑K, g x ∈ Icc (-1 : ℝ) 1 := by
      rintro _ ⟨k, rfl⟩ x
      have hb := l48 (ε m) (hε_pos m) zero_le_one (hf_bdd (a k)) x.1
      exact abs_le.mp hb
    have hA_eq : Equicontinuous (fun g : ↥A => (g.1 : ↑K → ℝ)) := by
      intro x
      rw [Metric.equicontinuousAt_iff]
      intro η hη
      refine ⟨η / (L + 1), by positivity, fun y hy ⟨g, hg⟩ => ?_⟩
      obtain ⟨k, rfl⟩ := hg
      change dist (l37 (ε m) (hε_pos m) (f (a k)) x.1) (l37 (ε m) (hε_pos m) (f (a k)) y.1) < η
      rw [dist_eq]
      have h1 := hLip (f (a k)) (hf_meas (a k)) (hf_bdd (a k)) x.1 y.1
      have hdist : ‖x.1 - y.1‖ < η / (L + 1) := by
        rw [norm_sub_rev]; simpa [Subtype.dist_eq, dist_eq_norm] using hy
      have hL1 : 0 < L + 1 := by positivity
      calc |l37 (ε m) (hε_pos m) (f (a k)) x.1 - l37 (ε m) (hε_pos m) (f (a k)) y.1|
          ≤ L * ‖x.1 - y.1‖ := h1
        _ ≤ L * (η / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL_nn
        _ < (L + 1) * (η / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = η := mul_div_cancel₀ η hL1.ne'
    have hcomp : IsCompact (closure A) := BoundedContinuousFunction.arzela_ascoli (Icc (-1 : ℝ) 1) isCompact_Icc A (fun g x hg => hA_bdd g hg x) hA_eq
    obtain ⟨_, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq (fun k => subset_closure ⟨k, rfl⟩)
    exact ⟨ψ, hψ_mono, hψ_lim.cauchySeq⟩
  choose nextSub hnext_mono hnext_cauchy using hstep_sub
  let sub : ℕ → ℕ → ℕ := Nat.rec id (fun m prev => prev ∘ nextSub m prev)
  have hsub_mono : ∀ m, StrictMono (sub m) := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hnext_mono m (sub m))
  have hsub_comp : ∀ m j, ∃ g : ℕ → ℕ, StrictMono g ∧ sub (m + j) = sub m ∘ g := by
    intro m j
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨g, hg_mono, hg_eq⟩ := ih
      refine ⟨g ∘ nextSub (m + j) (sub (m + j)), hg_mono.comp (hnext_mono _ _), ?_⟩
      change sub (m + j) ∘ nextSub (m + j) (sub (m + j)) = _
      rw [hg_eq]; rfl
  let φ0 : ℕ → ℕ := fun k => sub k k
  have hφ0_mono : StrictMono φ0 := strictMono_nat_of_lt_succ fun k => by
    dsimp only [φ0]
    change sub k k < sub k (nextSub k (sub k) (k + 1))
    exact hsub_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) ((hnext_mono k (sub k)).id_le (k + 1)))
  let μB : Measure (Space n) := volume.restrict (ball (0 : Space n) 1)
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  have hmem : ∀ k, MemLp (f k) 1 μB := fun k => by
    rw [memLp_one_iff_integrable]
    exact Integrable.mono' (integrable_const (1 : ℝ)) (hf_meas k).aestronglyMeasurable.restrict (of_forall fun x => by rw [norm_eq_abs]; exact hf_bdd k x)
  let seqL1 : ℕ → Lp ℝ 1 μB := fun k => (hmem (φ0 k)).toLp (f (φ0 k))
  have hcauchy : CauchySeq seqL1 := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hvol_shell : Tendsto (fun m : ℕ => volume (ball (0 : Space n) 1 \ ball (0 : Space n) (r m))) atTop (𝓝 0) := by
      have hmono : Antitone (fun m : ℕ => ball (0 : Space n) 1 \ ball (0 : Space n) (r m)) := by
        intro a b hab
        refine sdiff_subset_sdiff_right (ball_subset_ball ?_)
        dsimp only [r]
        have h : 1 / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) := one_div_le_one_div_of_le (by positivity) (by gcongr)
        linarith
      have hinter : (⋂ m : ℕ, ball (0 : Space n) 1 \ ball (0 : Space n) (r m)) = ∅ := by
        ext x
        simp only [mem_iInter, Set.mem_sdiff, mem_ball_zero_iff, not_lt, Set.mem_empty_iff_false, iff_false, not_forall]
        by_cases hx : ‖x‖ < 1
        · obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - ‖x‖))
          refine ⟨m, fun h => ?_⟩
          have h1 : 1 - 1 / ((m : ℝ) + 2) ≤ ‖x‖ := h.2
          have hpos : 0 < 1 - ‖x‖ := sub_pos.mpr hx
          have h2 : 1 / (1 - ‖x‖) < (m : ℝ) + 2 := by linarith
          rw [div_lt_iff₀ hpos] at h2
          have h3 : 1 / ((m : ℝ) + 2) < 1 - ‖x‖ := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]; linarith
          linarith
        · exact ⟨0, fun h => hx h.1⟩
      have hfin : volume (ball (0 : Space n) 1 \ ball (0 : Space n) (r 0)) ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
      have hlim := tendsto_measure_iInter_atTop (fun m => (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet).nullMeasurableSet) hmono ⟨0, hfin⟩
      rwa [hinter, measure_empty] at hlim
    obtain ⟨m1, hm1⟩ := exists_nat_gt (4 * (M + 1) / δ)
    obtain ⟨m2, hm2⟩ := (ENNReal.tendsto_atTop_zero.mp hvol_shell) (ofReal (δ / 8)) (ofReal_pos.mpr (by positivity))
    let m : ℕ := max m1 m2
    have hεM : ε m * M < δ / 8 := by
      dsimp only [ε]
      have hm_ge : (m1 : ℝ) ≤ (m : ℝ) := cast_le.mpr (le_max_left _ _)
      have h1 : 4 * (M + 1) / δ < (m : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hδ] at h1
      have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 2) := by positivity
      calc 1 / (2 * ((m : ℝ) + 2)) * M ≤ 1 / (2 * ((m : ℝ) + 2)) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < δ / 8 := by rw [one_div_mul_eq_div, div_lt_div_iff₀ hpos (by norm_num)]; linarith
    have hshell : volume (ball (0 : Space n) 1 \ ball (0 : Space n) (r m)) ≤ ofReal (δ / 8) := hm2 m (le_max_right _ _)
    have hcauchy_m := hnext_cauchy m (sub m)
    let volB : ℝ := volume.real (ball (0 : Space n) (r m)) + 1
    have hvolB_pos : 0 < volB := by positivity
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp hcauchy_m (δ / (4 * volB)) (by positivity)
    refine ⟨max (m + 1) N1, fun k hk j hj => ?_⟩
    have hkm : m + 1 ≤ k := le_trans (le_max_left _ _) hk
    have hjm : m + 1 ≤ j := le_trans (le_max_left _ _) hj
    have hsub_idx : ∀ l : ℕ, m + 1 ≤ l → ∃ p : ℕ, l ≤ p ∧ φ0 l = sub (m + 1) p := by
      intro l hl
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      obtain ⟨g, hg_mono, hg_eq⟩ := hsub_comp (m + 1) d
      refine ⟨g (m + 1 + d), hg_mono.id_le _, ?_⟩
      change sub (m + 1 + d) (m + 1 + d) = _
      rw [hg_eq]; rfl
    obtain ⟨pk, hpk_ge, hpk_eq⟩ := hsub_idx k hkm
    obtain ⟨pj, hpj_ge, hpj_eq⟩ := hsub_idx j hjm
    have hpk_N1 : N1 ≤ pk := le_trans (le_trans (le_max_right _ _) hk) hpk_ge
    have hpj_N1 : N1 ≤ pj := le_trans (le_trans (le_max_right _ _) hj) hpj_ge
    have hmol_close : ∀ x ∈ ball (0 : Space n) (r m),
        |l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x| ≤ δ / (4 * volB) := by
      intro x hx
      have hdist := hN1 pk hpk_N1 pj hpj_N1
      have hlt := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (⟨x, ball_subset_closedBall hx⟩ : closedBall (0 : Space n) (r m))) hdist
      change dist (l37 (ε m) (hε_pos m) (f (sub m (nextSub m (sub m) pk))) x) (l37 (ε m) (hε_pos m) (f (sub m (nextSub m (sub m) pj))) x) < δ / (4 * volB) at hlt
      have hpk' : φ0 k = sub m (nextSub m (sub m) pk) := hpk_eq
      have hpj' : φ0 j = sub m (nextSub m (sub m) pj) := hpj_eq
      rw [← hpk', ← hpj', dist_eq] at hlt
      exact hlt.le
    have hdist_eq : ofReal (dist (seqL1 k) (seqL1 j)) = ∫⁻ x in ball (0 : Space n) 1, ‖f (φ0 k) x - f (φ0 j) x‖ₑ := by
      rw [Lp.dist_edist, ofReal_toReal (edist_ne_top _ _), Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
      refine lintegral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hmem (φ0 k)), MemLp.coeFn_toLp (hmem (φ0 j))] with x hxk hxj
      simp [seqL1, hxk, hxj]
    rw [← ENNReal.ofReal_lt_ofReal_iff hδ, hdist_eq]
    have hsplit_set : ball (0 : Space n) 1 = ball (0 : Space n) (r m) ∪ (ball (0 : Space n) 1 \ ball (0 : Space n) (r m)) := by
      ext x; simp only [mem_union, Set.mem_sdiff, mem_ball_zero_iff]
      constructor
      · intro hx; by_cases h : ‖x‖ < r m
        · exact Or.inl h
        · exact Or.inr ⟨hx, h⟩
      · rintro (h | ⟨h, _⟩)
        · exact lt_trans h (by linarith [hrε_lt m, hε_pos m])
        · exact h
    have hpart_ball : ∫⁻ x in ball (0 : Space n) (r m), ‖f (φ0 k) x - f (φ0 j) x‖ₑ ≤ ofReal (ε m * M) + ofReal (δ / 4) + ofReal (ε m * M) := by
      have htri : ∀ x, ‖f (φ0 k) x - f (φ0 j) x‖ₑ ≤ ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ + ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ + ‖l37 (ε m) (hε_pos m) (f (φ0 j)) x - f (φ0 j) x‖ₑ := fun x => by
        have hsp : f (φ0 k) x - f (φ0 j) x = (f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x) + (l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x) + (l37 (ε m) (hε_pos m) (f (φ0 j)) x - f (φ0 j) x) := by ring
        rw [hsp]
        exact (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
      have h1 : ∫⁻ x in ball (0 : Space n) (r m), ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ ≤ ofReal (ε m * M) := by
        have hrev : (fun x => ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ) = fun x => ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - f (φ0 k) x‖ₑ :=
          funext fun x => enorm_sub_rev _ _
        rw [hrev]
        refine (l114 (hf_meas _) (hf_bdd _) (hDf _) (hr_pos m) (hε_pos m) (hrε_lt m)).trans ?_
        rw [ofReal_mul (hε_pos m).le]
        exact mul_le_mul' le_rfl (hvar (φ0 k))
      have h3 : ∫⁻ x in ball (0 : Space n) (r m), ‖l37 (ε m) (hε_pos m) (f (φ0 j)) x - f (φ0 j) x‖ₑ ≤ ofReal (ε m * M) := by
        refine (l114 (hf_meas _) (hf_bdd _) (hDf _) (hr_pos m) (hε_pos m) (hrε_lt m)).trans ?_
        rw [ofReal_mul (hε_pos m).le]
        exact mul_le_mul' le_rfl (hvar (φ0 j))
      have h2 : ∫⁻ x in ball (0 : Space n) (r m), ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ ≤ ofReal (δ / 4) := by
        calc ∫⁻ x in ball (0 : Space n) (r m), ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ ≤ ∫⁻ _x in ball (0 : Space n) (r m), ofReal (δ / (4 * volB)) := by
              refine setLIntegral_mono' isOpen_ball.measurableSet fun x hx => ?_
              rw [← ofReal_norm, norm_eq_abs]
              exact ofReal_le_ofReal (hmol_close x hx)
          _ = ofReal (δ / (4 * volB)) * volume (ball (0 : Space n) (r m)) := by
              rw [lintegral_const, restrict_apply_univ]
          _ ≤ ofReal (δ / (4 * volB)) * ofReal volB := by
              refine mul_le_mul' le_rfl ?_
              rw [← ofReal_toReal measure_ball_lt_top.ne]
              exact ofReal_le_ofReal (by dsimp only [volB, Measure.real]; linarith)
          _ = ofReal (δ / 4) := by
              rw [← ofReal_mul (by positivity)]
              congr 1; field_simp [hvolB_pos.ne']
      have hm1 : AEMeasurable (fun x => ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ) (volume.restrict (ball 0 (r m))) := by
        have hloc_k : LocallyIntegrable (f (φ0 k)) volume := by
          intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
          exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hf_meas _).aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd _ w)
        exact ((hf_meas _).aestronglyMeasurable.sub (l45 _ _ hloc_k).continuous.aestronglyMeasurable).enorm.restrict
      have hm2 : AEMeasurable (fun x => ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ) (volume.restrict (ball 0 (r m))) := by
        have hloc_k : LocallyIntegrable (f (φ0 k)) volume := by
          intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
          exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hf_meas _).aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd _ w)
        have hloc_j : LocallyIntegrable (f (φ0 j)) volume := by
          intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
          exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hf_meas _).aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd _ w)
        exact (((l45 _ _ hloc_k).continuous.sub (l45 _ _ hloc_j).continuous).measurable.enorm).aemeasurable
      have hm3 : AEMeasurable (fun x => ‖l37 (ε m) (hε_pos m) (f (φ0 j)) x - f (φ0 j) x‖ₑ) (volume.restrict (ball 0 (r m))) := by
        have hloc_j : LocallyIntegrable (f (φ0 j)) volume := by
          intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
          exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hf_meas _).aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hf_bdd _ w)
        exact ((l45 _ _ hloc_j).continuous.aestronglyMeasurable.sub (hf_meas _).aestronglyMeasurable).enorm.restrict
      calc ∫⁻ x in ball (0 : Space n) (r m), ‖f (φ0 k) x - f (φ0 j) x‖ₑ ≤ ∫⁻ x in ball (0 : Space n) (r m), (‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ + ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ + ‖l37 (ε m) (hε_pos m) (f (φ0 j)) x - f (φ0 j) x‖ₑ) := lintegral_mono htri
        _ = (∫⁻ x in ball (0 : Space n) (r m), ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ) + (∫⁻ x in ball (0 : Space n) (r m), ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ) + (∫⁻ x in ball (0 : Space n) (r m), ‖l37 (ε m) (hε_pos m) (f (φ0 j)) x - f (φ0 j) x‖ₑ) := by
            rw [lintegral_add_right' (fun x => ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ + ‖l37 (ε m) (hε_pos m) (f (φ0 k)) x - l37 (ε m) (hε_pos m) (f (φ0 j)) x‖ₑ) hm3, lintegral_add_right' (fun x => ‖f (φ0 k) x - l37 (ε m) (hε_pos m) (f (φ0 k)) x‖ₑ) hm2]
        _ ≤ ofReal (ε m * M) + ofReal (δ / 4) + ofReal (ε m * M) := add_le_add (add_le_add h1 h2) h3
    have hpart_shell : ∫⁻ x in ball (0 : Space n) 1 \ ball (0 : Space n) (r m), ‖f (φ0 k) x - f (φ0 j) x‖ₑ ≤ ofReal (δ / 4) := by
      calc ∫⁻ x in ball (0 : Space n) 1 \ ball (0 : Space n) (r m), ‖f (φ0 k) x - f (φ0 j) x‖ₑ ≤ ∫⁻ _x in ball (0 : Space n) 1 \ ball (0 : Space n) (r m), ofReal 2 := by
            refine lintegral_mono fun x => ?_
            rw [← ofReal_norm, norm_eq_abs]
            refine ofReal_le_ofReal ?_
            calc |f (φ0 k) x - f (φ0 j) x| ≤ |f (φ0 k) x| + |f (φ0 j) x| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hf_bdd _ _) (hf_bdd _ _)
              _ = 2 := by norm_num
        _ = ofReal 2 * volume (ball (0 : Space n) 1 \ ball (0 : Space n) (r m)) := by
            rw [lintegral_const, restrict_apply_univ]
        _ ≤ ofReal 2 * ofReal (δ / 8) := mul_le_mul' le_rfl hshell
        _ = ofReal (δ / 4) := by rw [← ofReal_mul (by norm_num)]; congr 1; ring
    calc ∫⁻ x in ball (0 : Space n) 1, ‖f (φ0 k) x - f (φ0 j) x‖ₑ ≤ (∫⁻ x in ball (0 : Space n) (r m), ‖f (φ0 k) x - f (φ0 j) x‖ₑ) + (∫⁻ x in ball (0 : Space n) 1 \ ball (0 : Space n) (r m), ‖f (φ0 k) x - f (φ0 j) x‖ₑ) := by
          conv_lhs => rw [hsplit_set]
          exact lintegral_union_le _ _ _
      _ ≤ (ofReal (ε m * M) + ofReal (δ / 4) + ofReal (ε m * M)) + ofReal (δ / 4) := add_le_add hpart_ball hpart_shell
      _ = ofReal (ε m * M + δ / 4 + ε m * M + δ / 4) := by
          rw [← ofReal_add (by positivity) (by positivity), ← ofReal_add (by positivity) (by positivity), ← ofReal_add (by positivity) (by positivity)]
      _ < ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith)
  obtain ⟨gL1, hgL1_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  let g : Space n → ℝ := (Lp.aestronglyMeasurable gL1).mk gL1
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable gL1).measurable_mk
  have hg_ae : (gL1 : Space n → ℝ) =ᵐ[μB] g := (Lp.aestronglyMeasurable gL1).ae_eq_mk
  have hL1_int_lim : Tendsto (fun k => ∫ x in ball (0 : Space n) 1, ‖f (φ0 k) x - g x‖) atTop (𝓝 0) := by
    have hdist_lim : Tendsto (fun k => dist (seqL1 k) gL1) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hgL1_lim
    refine hdist_lim.congr fun k => ?_
    rw [Lp.dist_edist, Lp.edist_def, eLpNorm_one_eq_lintegral_enorm]
    have hint_diff : Integrable (fun x => ‖f (φ0 k) x - g x‖) μB := by
      have hg_int : Integrable g μB := ((Lp.memLp gL1).integrable le_rfl).congr hg_ae
      exact ((hmem (φ0 k)).integrable le_rfl |>.sub hg_int).norm
    rw [integral_eq_lintegral_of_nonneg_ae (μ := μB) (f := fun x => ‖f (φ0 k) x - g x‖) (of_forall fun _ => norm_nonneg _) hint_diff.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hmem (φ0 k)), hg_ae] with x hxk hxg
    change ‖(seqL1 k : Space n → ℝ) x - (gL1 : Space n → ℝ) x‖ₑ = ofReal ‖f (φ0 k) x - g x‖
    dsimp only [seqL1]
    rw [hxk, hxg, ofReal_norm]
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∫ x in ball (0 : Space n) 1, ‖f (φ0 k) x - g x‖ < (1 / 2 : ℝ) ^ j := by
    intro j
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL1_int_lim ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨N, fun k hk => ?_⟩
    have h := hN k hk
    rwa [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h
  choose N hN using hex
  let ψ1 : ℕ → ℕ := Nat.rec (N 0) (fun j prev => max (prev + 1) (N (j + 1)))
  have hψ1_mono : StrictMono ψ1 := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (ψ1 j)) (le_max_left _ _)
  have hψ1_ge : ∀ j, N j ≤ ψ1 j := fun j => by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  refine ⟨φ0 ∘ ψ1, g, hφ0_mono.comp hψ1_mono, hg_meas, hL1_int_lim.comp hψ1_mono.tendsto_atTop, ?_⟩
  have hsum_fin : ∫⁻ x in ball (0 : Space n) 1, ∑' j : ℕ, ‖f (φ0 (ψ1 j)) x - g x‖ₑ < ⊤ := by
    rw [lintegral_tsum (f := fun j x => ‖f (φ0 (ψ1 j)) x - g x‖ₑ) fun j =>
      ((hf_meas _).aestronglyMeasurable.sub hg_meas.aestronglyMeasurable).enorm.restrict]
    have hle : ∀ j : ℕ, ∫⁻ x in ball (0 : Space n) 1, ‖f (φ0 (ψ1 j)) x - g x‖ₑ ≤ ofReal ((1 / 2 : ℝ) ^ j) := by
      intro j
      have h1 := hN j (ψ1 j) (hψ1_ge j)
      have hg_int : Integrable g μB := ((Lp.memLp gL1).integrable le_rfl).congr hg_ae
      have hdiff_int : Integrable (fun x => f (φ0 (ψ1 j)) x - g x) μB := ((hmem (φ0 (ψ1 j))).integrable le_rfl).sub hg_int
      have h2 := integral_eq_lintegral_of_nonneg_ae (μ := μB) (f := fun x => ‖f (φ0 (ψ1 j)) x - g x‖) (of_forall fun _ => norm_nonneg _) hdiff_int.norm.aestronglyMeasurable
      have hne : ∫⁻ x in ball (0 : Space n) 1, ofReal ‖f (φ0 (ψ1 j)) x - g x‖ ≠ ⊤ := (lt_of_le_of_lt (lintegral_mono fun x => le_of_eq (ofReal_norm _)) hdiff_int.2).ne
      have heq : ∫⁻ x in ball (0 : Space n) 1, ‖f (φ0 (ψ1 j)) x - g x‖ₑ = ofReal (∫ x in ball (0 : Space n) 1, ‖f (φ0 (ψ1 j)) x - g x‖) := by
        rw [h2, ofReal_toReal hne]
        exact lintegral_congr fun x => (ofReal_norm _).symm
      rw [heq]
      exact ofReal_le_ofReal h1.le
    calc ∑' j : ℕ, ∫⁻ x in ball (0 : Space n) 1, ‖f (φ0 (ψ1 j)) x - g x‖ₑ ≤ ∑' j : ℕ, ofReal ((1 / 2 : ℝ) ^ j) := tsum_le_tsum hle
      _ = ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j := by
          refine tsum_congr fun j => ?_
          rw [ofReal_pow (by positivity), ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
          simp
      _ < ⊤ := by rw [tsum_geometric]; exact inv_lt_top.mpr (by norm_num)
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j =>
    ((hf_meas _).aestronglyMeasurable.sub hg_meas.aestronglyMeasurable).enorm.restrict) hsum_fin.ne] with x hx
  have hsum_real : Summable (fun j => ‖f (φ0 (ψ1 j)) x - g x‖) := by
    have hx' : (∑' j : ℕ, ‖f (φ0 (ψ1 j)) x - g x‖ₑ) ≠ ⊤ := hx.ne
    refine summable_of_sum_le (c := (∑' j : ℕ, ‖f (φ0 (ψ1 j)) x - g x‖ₑ).toReal) (fun _ => norm_nonneg _) (fun s => ?_)
    rw [← ofReal_le_ofReal_iff toReal_nonneg, ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_toReal hx']
    simp_rw [ofReal_norm]
    exact ENNReal.sum_le_tsum s
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hsum_real.tendsto_atTop_zero
lemma l117 {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : a < b) : ∫⁻ t in Ioo a b, ofReal (deriv f t) ≤ ofReal (f b - f a) := by
  let δ : ℕ → ℝ := fun k => (b - a) / ((k : ℝ) + 2)
  have hδ_pos : ∀ k, 0 < δ k := fun k => div_pos (sub_pos.mpr hab) (by positivity)
  have hδ_lt : ∀ k, δ k < b - a := fun k => by
    dsimp only [δ]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [cast_nonneg (α := ℝ) k]
    nlinarith [sub_pos.mpr hab]
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 := h1.const_mul (b - a)
    rw [mul_zero] at h2
    exact h2.congr fun k => by dsimp only [δ]; rw [div_eq_mul_inv]
  let Q : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    (Ioo a (b - δ k)).indicator (fun s => ofReal ((f (s + δ k) - f s) / δ k)) t
  have hQ_meas : ∀ k, Measurable (Q k) := fun k => by
    have hf_m : Measurable f := hf.measurable
    have hq_m : Measurable (fun s => ofReal ((f (s + δ k) - f s) / δ k)) := (((hf_m.comp (measurable_id.add_const (δ k))).sub hf_m).div_const (δ k)).ennreal_ofReal
    exact hq_m.indicator measurableSet_Ioo
  have hQ_int_le : ∀ k, ∫⁻ t in Ioo a b, Q k t ≤ ofReal (f b - f a) := by
    intro k
    have hsub : Ioo a (b - δ k) ⊆ Ioo a b := Ioo_subset_Ioo_right (by linarith [hδ_pos k])
    have ha_le : a ≤ b - δ k := by linarith [hδ_lt k]
    have hrew : ∫⁻ t in Ioo a b, Q k t = ∫⁻ t in Ioo a (b - δ k), ofReal ((f (t + δ k) - f t) / δ k) := by
      rw [lintegral_indicator measurableSet_Ioo, restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
    rw [hrew]
    have hf_add_mono : Monotone (fun t => f (t + δ k)) := fun x y hxy => hf (add_le_add hxy le_rfl)
    have hi1 : IntervalIntegrable (fun t => f (t + δ k)) volume a (b - δ k) := hf_add_mono.intervalIntegrable
    have hi2 : IntervalIntegrable f volume a (b - δ k) := hf.intervalIntegrable
    have hdiff_ii : IntervalIntegrable (fun t => (f (t + δ k) - f t) / δ k) volume a (b - δ k) := (hi1.sub hi2).div_const (δ k)
    have hdiff_int : IntegrableOn (fun t => (f (t + δ k) - f t) / δ k) (Ioo a (b - δ k)) volume := hdiff_ii.1.mono_set Ioo_subset_Ioc_self
    have hnn : ∀ t, 0 ≤ (f (t + δ k) - f t) / δ k := fun t =>
      div_nonneg (sub_nonneg.mpr (hf (by linarith [hδ_pos k]))) (hδ_pos k).le
    have hto : ∫⁻ t in Ioo a (b - δ k), ofReal ((f (t + δ k) - f t) / δ k) = ofReal (∫ t in Ioo a (b - δ k), (f (t + δ k) - f t) / δ k) := by
      have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Ioo a (b - δ k))) (of_forall hnn) hdiff_int.aestronglyMeasurable
      have hne : ∫⁻ t in Ioo a (b - δ k), ofReal ((f (t + δ k) - f t) / δ k) ≠ ⊤ := by
        refine (lt_of_le_of_lt (lintegral_mono fun t => ?_) hdiff_int.2).ne
        rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (hnn t)]
      rw [h1, ofReal_toReal hne]
    rw [hto]
    refine ofReal_le_ofReal ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_le, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_comp_add_right]
    have hbc : b - δ k + δ k = b := sub_add_cancel b (δ k)
    rw [hbc]
    have hsplit1 : ∫ t in (a + δ k)..b, f t = (∫ t in (a + δ k)..(b - δ k), f t) + ∫ t in (b - δ k)..b, f t := (intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable).symm
    have hsplit2 : ∫ t in a..(b - δ k), f t = (∫ t in a..(a + δ k), f t) + ∫ t in (a + δ k)..(b - δ k), f t := (intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable).symm
    have htop : ∫ t in (b - δ k)..b, f t ≤ δ k * f b := by
      have hle : b - δ k ≤ b := by linarith [hδ_pos k]
      calc ∫ t in (b - δ k)..b, f t ≤ ∫ _t in (b - δ k)..b, f b := intervalIntegral.integral_mono_on hle hf.intervalIntegrable intervalIntegrable_const fun t ht => hf ht.2
        _ = δ k * f b := by simp [intervalIntegral.integral_const]
    have hbot : δ k * f a ≤ ∫ t in a..(a + δ k), f t := by
      have hle : a ≤ a + δ k := by linarith [hδ_pos k]
      calc δ k * f a = ∫ _t in a..(a + δ k), f a := by simp [intervalIntegral.integral_const]
        _ ≤ ∫ t in a..(a + δ k), f t := intervalIntegral.integral_mono_on hle intervalIntegrable_const hf.intervalIntegrable fun t ht => hf ht.1
    rw [hsplit1, hsplit2]
    rw [div_le_iff₀ (hδ_pos k)]
    linarith
  have hae : ∀ᵐ t ∂volume.restrict (Ioo a b), ofReal (deriv f t) ≤ liminf (fun k => Q k t) atTop := by
    have hdiff : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ f t := ae_restrict_of_ae hf.ae_differentiableAt
    filter_upwards [hdiff, ae_restrict_mem measurableSet_Ioo] with t ht htab
    have hslope : Tendsto (fun h : ℝ => h⁻¹ * (f (t + h) - f t)) (𝓝[≠] 0) (𝓝 (deriv f t)) := by
      simpa [slope_def_field, div_eq_inv_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp ht.hasDerivAt)
    have hδ_nhds : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_lim (of_forall fun k => (hδ_pos k).ne')
    have hq_lim : Tendsto (fun k => (f (t + δ k) - f t) / δ k) atTop (𝓝 (deriv f t)) := (hslope.comp hδ_nhds).congr fun k => by
        change (δ k)⁻¹ * (f (t + δ k) - f t) = (f (t + δ k) - f t) / δ k
        rw [div_eq_inv_mul]
    have hev_eq : ∀ᶠ k in atTop, Q k t = ofReal ((f (t + δ k) - f t) / δ k) := by
      have hlt : ∀ᶠ k in atTop, δ k < b - t := hδ_lim.eventually (Iio_mem_nhds (sub_pos.mpr htab.2))
      filter_upwards [hlt] with k hk
      dsimp only [Q]
      exact indicator_of_mem (show t ∈ Ioo a (b - δ k) from ⟨htab.1, by linarith⟩) _
    have hQ_lim : Tendsto (fun k => Q k t) atTop (𝓝 (ofReal (deriv f t))) := (continuous_ofReal.continuousAt.tendsto.comp hq_lim).congr'
        (hev_eq.mono fun _ hk => hk.symm)
    exact le_of_eq hQ_lim.liminf_eq.symm
  calc ∫⁻ t in Ioo a b, ofReal (deriv f t) ≤ ∫⁻ t in Ioo a b, liminf (fun k => Q k t) atTop := lintegral_mono_ae hae
    _ ≤ liminf (fun k => ∫⁻ t in Ioo a b, Q k t) atTop := lintegral_liminf_le hQ_meas
    _ ≤ ofReal (f b - f a) := liminf_le_of_frequently_le' (of_forall hQ_int_le).frequently
lemma l118 (x : Space n) {r : ℝ} (hr : 0 < r) : Measure.map (fun z : Space n => x + r • z) volume = ofReal ((r ^ n)⁻¹) • volume := by
  refine Measure.ext fun s hs => ?_
  have hmeas : Measurable (fun z : Space n => x + r • z) := measurable_const.add (measurable_id.const_smul r)
  rw [map_apply hmeas hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun z : Space n => x + r • z) ⁻¹' s = (fun z : Space n => r • z) ⁻¹' ((fun w : Space n => x + w) ⁻¹' s) := rfl
  rw [hpre, addHaar_preimage_smul volume hr.ne', finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hr n)), measure_preimage_add]
lemma l119 (x : Space n) {r : ℝ} (hr : 0 < r) : volume (ball x r) = ofReal (r ^ n) * volume (ball (0 : Space n) 1) := by
  rw [addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
lemma l120 (x : Space n) {r : ℝ} (hr : 0 < r) : volume.real (ball x r) = r ^ n * volume.real (ball (0 : Space n) 1) := by
  dsimp only [Measure.real]
  rw [l119 x hr, toReal_mul, toReal_ofReal (pow_nonneg hr.le n)]
lemma l121 {ν : Space n} (hν : ‖ν‖ = 1) (c : ℝ) : volume {z : Space n | inner ℝ z ν = c} = 0 := by
  let L : Space n →ₗ[ℝ] ℝ := (innerSL ℝ ν).toLinearMap
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : ν ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have h1 : inner ℝ ν ν = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hν, one_pow]
    change inner ℝ ν ν = 0 at hmem
    linarith
  have hset : {z : Space n | inner ℝ z ν = c} = (fun z : Space n => (-c • ν) + z) ⁻¹' (LinearMap.ker L : Set (Space n)) := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, L, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν, one_pow, mul_one, real_inner_comm ν z]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add]
  exact addHaar_submodule volume (LinearMap.ker L) hker_ne
lemma l122 {u : Space n → ℝ}
    {Du : VectorMeasure (Space n) (Space n)}
    (hu_loc : LocallyIntegrable u volume) (hu : HasFiniteWeakDerivative u Du)
    (x : Space n) {r η : ℝ} (hη : 0 < η) :
    ∫⁻ z in ball x r, ‖gradient (l37 η hη u) z‖ₑ ≤ Du.variation (ball x (r + η)) := by
  have : IsFiniteMeasure Du.variation := hu.1
  calc ∫⁻ z in ball x r, ‖gradient (l37 η hη u) z‖ₑ ≤ ∫⁻ z in ball x r, ∫⁻ y in ball x (r + η), ofReal (l36 η hη (z - y)) ∂Du.variation := by
        refine setLIntegral_mono' isOpen_ball.measurableSet fun z hz => ?_
        rw [l59 hu_loc hu η hη z]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        have hzero : ∀ y ∉ ball x (r + η), ‖l36 η hη (z - y) • l12 Du y‖ₑ = 0 := by
          intro y hy
          have hnot : z - y ∉ Function.support (l36 (n := n) η hη) := by
            rw [l43 η hη, mem_ball, dist_zero_right]
            intro hlt
            apply hy
            rw [mem_ball] at hz ⊢
            have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
            rw [dist_comm y z, dist_eq_norm z y] at htri
            linarith
          rw [notMem_support.mp hnot, zero_smul, enorm_zero]
        rw [← lintegral_indicator isOpen_ball.measurableSet]
        refine lintegral_mono_ae ?_
        filter_upwards [l21 Du] with y hy
        by_cases hmem : y ∈ ball x (r + η)
        · rw [indicator_of_mem hmem, ← ofReal_norm, norm_smul, norm_eq_abs, abs_of_nonneg (l38 η hη _)]
          exact ofReal_le_ofReal (mul_le_of_le_one_right (l38 η hη _) hy)
        · rw [indicator_of_notMem hmem, hzero y hmem]
    _ = ∫⁻ y in ball x (r + η), (∫⁻ z in ball x r, ofReal (l36 η hη (z - y)) ∂volume) ∂Du.variation := by
        refine lintegral_lintegral_swap ?_
        exact (((l40 η hη).continuous.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ _y in ball x (r + η), (1 : ℝ≥0∞) ∂Du.variation := by
        refine setLIntegral_mono' isOpen_ball.measurableSet fun y _ => ?_
        calc ∫⁻ z in ball x r, ofReal (l36 η hη (z - y)) ≤ ∫⁻ z : Space n, ofReal (l36 η hη (z - y)) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ z : Space n, ofReal (l36 (n := n) η hη z) := lintegral_sub_right_eq_self (fun z => ofReal (l36 (n := n) η hη z)) y
          _ = 1 := by
              have h := integral_eq_lintegral_of_nonneg_ae (μ := volume) (of_forall (l38 (n := n) η hη)) (l40 (n := n) η hη).continuous.aestronglyMeasurable
              rw [l39 (n := n) η hη] at h
              have hne : ∫⁻ z : Space n, ofReal (l36 (n := n) η hη z) ≠ ⊤ := by
                refine (lt_of_le_of_lt (lintegral_mono fun z => ?_) (l44 (n := n) η hη).2).ne
                rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (l38 (n := n) η hη z)]
              rw [← ofReal_toReal hne, ← h]; simp
    _ = Du.variation (ball x (r + η)) := by simp
lemma l123 {g : Space n → ℝ} (hg : ContDiff ℝ (1 : WithTop ℕ∞) g) (x : Space n) {R : ℝ} (hR : 0 < R) : ∫⁻ y in ball x R, ∫⁻ z in ball x R, ‖g z - g y‖ₑ ≤ ofReal (2 * R * (2 : ℝ) ^ n) * volume (ball x R) * ∫⁻ w in ball x R, ‖gradient g w‖ₑ := by
  let B := ball x R
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  have hpt : ∀ y ∈ B, ∀ z ∈ B, ‖g z - g y‖ₑ ≤ ofReal (2 * R) * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g ((1 - t) • y + t • z)‖ₑ := by
    intro y hy z hz
    let γ : ℝ → Space n := fun t => (1 - t) • y + t • z
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z - y) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (1 - s) • y) ((-1 : ℝ) • y) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y
      have h2 : HasDerivAt (fun s : ℝ => s • z) ((1 : ℝ) • z) t := (hasDerivAt_id t).smul_const z
      have h3 := h1.add h2
      have heq : (-1 : ℝ) • y + (1 : ℝ) • z = z - y := by
        simp [sub_eq_add_neg, add_comm]
      rwa [heq] at h3
    have hcomp : ∀ t : ℝ, HasDerivAt (g ∘ γ) (inner ℝ (gradient g (γ t)) (z - y)) t := fun t => by
      have hd : HasFDerivAt g (fderiv ℝ g (γ t)) (γ t) := (hg.differentiable one_ne_zero (γ t)).hasFDerivAt
      have hc := hd.comp_hasDerivAt t (hγ_deriv t)
      have heq : fderiv ℝ g (γ t) (z - y) = inner ℝ (gradient g (γ t)) (z - y) := inner_gradient_left.symm
      rwa [heq] at hc
    have hcont_d : Continuous (fun t : ℝ => inner ℝ (gradient g (γ t)) (z - y)) := by
      have hgrad_c : Continuous (gradient g) := (toDual ℝ (Space n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
      have hγ_c : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      exact (hgrad_c.comp hγ_c).inner continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1) (fun t _ => hcomp t) (hcont_d.intervalIntegrable 0 1)
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ1 : γ 1 = z := by simp [γ]
    simp only [Function.comp_apply, hγ0, hγ1] at hftc
    have hzy : ‖z - y‖ ≤ 2 * R := by
      rw [mem_ball, dist_eq_norm] at hy hz
      have h1 : ‖z - y‖ = ‖(z - x) - (y - x)‖ := by congr 1; abel
      rw [h1]
      exact (norm_sub_le _ _).trans (by linarith)
    have hnorm_le : ‖g z - g y‖ ≤ (2 * R) * ∫ t in Ioo (0 : ℝ) 1, ‖gradient g (γ t)‖ := by
      rw [← hftc, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      calc ‖∫ t in Ioo (0 : ℝ) 1, inner ℝ (gradient g (γ t)) (z - y)‖
          ≤ ∫ t in Ioo (0 : ℝ) 1, ‖inner ℝ (gradient g (γ t)) (z - y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioo (0 : ℝ) 1, (2 * R) * ‖gradient g (γ t)‖ := by
            refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) ?_ ?_
            · have hgc : Continuous (fun t => ‖gradient g (γ t)‖) := (((toDual ℝ (Space n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)).comp (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))).norm
              exact ((hgc.const_mul (2 * R)).intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self
            · refine of_forall fun t => ?_
              calc ‖inner ℝ (gradient g (γ t)) (z - y)‖
                  ≤ ‖gradient g (γ t)‖ * ‖z - y‖ := norm_inner_le_norm _ _
                _ ≤ ‖gradient g (γ t)‖ * (2 * R) := mul_le_mul_of_nonneg_left hzy (norm_nonneg _)
                _ = (2 * R) * ‖gradient g (γ t)‖ := mul_comm _ _
        _ = (2 * R) * ∫ t in Ioo (0 : ℝ) 1, ‖gradient g (γ t)‖ := integral_const_mul _ _
    rw [← ofReal_norm]
    refine (ofReal_le_ofReal hnorm_le).trans ?_
    rw [ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl ?_
    have hgc : Continuous (fun t => ‖gradient g (γ t)‖) := (((toDual ℝ (Space n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)).comp (((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const))).norm
    have hint_g : IntegrableOn (fun t => ‖gradient g (γ t)‖) (Ioo (0 : ℝ) 1) volume := (hgc.intervalIntegrable 0 1).1.mono_set Ioo_subset_Ioc_self
    rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => norm_nonneg _) hint_g.aestronglyMeasurable]
    have hne : ∫⁻ t in Ioo (0 : ℝ) 1, ofReal ‖gradient g (γ t)‖ ≠ ⊤ := by
      refine (lt_of_le_of_lt (lintegral_mono fun t => ?_) hint_g.2).ne
      rw [← ofReal_norm, norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    rw [ofReal_toReal hne]
    exact lintegral_mono fun t => le_of_eq (ofReal_norm _)
  have hgrad_c : Continuous (gradient g) := (toDual ℝ (Space n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hF_meas : Measurable (fun p : (Space n × Space n) × ℝ =>
      ‖gradient g ((1 - p.2) • p.1.1 + p.2 • p.1.2)‖ₑ) :=
    (hgrad_c.comp ((((continuous_const.sub continuous_snd).smul (continuous_fst.comp continuous_fst)).add (continuous_snd.smul (continuous_snd.comp continuous_fst))))).measurable.enorm
  have hstep1 : ∫⁻ y in B, ∫⁻ z in B, ‖g z - g y‖ₑ ≤ ofReal (2 * R) * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ := by
    calc ∫⁻ y in B, ∫⁻ z in B, ‖g z - g y‖ₑ ≤ ∫⁻ y in B, ∫⁻ z in B, ofReal (2 * R) * ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g ((1 - t) • y + t • z)‖ₑ := by
          refine setLIntegral_mono' hB_meas fun y hy => ?_
          exact setLIntegral_mono' hB_meas fun z hz => hpt y hy z hz
      _ = ofReal (2 * R) * ∫⁻ y in B, ∫⁻ z in B, ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g ((1 - t) • y + t • z)‖ₑ := by
          simp_rw [lintegral_const_mul' _ _ ofReal_ne_top]
      _ = ofReal (2 * R) * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ := by
          congr 1
          have h1 : ∀ y : Space n, ∫⁻ z in B, ∫⁻ t in Ioo (0 : ℝ) 1, ‖gradient g ((1 - t) • y + t • z)‖ₑ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ := fun y => by
            refine lintegral_lintegral_swap ?_
            exact (hgrad_c.comp (((continuous_const.sub continuous_snd).smul continuous_const).add (continuous_snd.smul continuous_fst))).measurable.enorm.aemeasurable
          simp_rw [h1]
          refine lintegral_lintegral_swap ?_
          have hm : Measurable (fun p : Space n × ℝ => ∫⁻ z in B, ‖gradient g ((1 - p.2) • p.1 + p.2 • z)‖ₑ) := by
            have hm3 : Measurable (fun q : (Space n × ℝ) × Space n =>
                ‖gradient g ((1 - q.1.2) • q.1.1 + q.1.2 • q.2)‖ₑ) :=
              (hgrad_c.comp (((continuous_const.sub (continuous_snd.comp continuous_fst)).smul (continuous_fst.comp continuous_fst)).add ((continuous_snd.comp continuous_fst).smul continuous_snd))).measurable.enorm
            exact hm3.lintegral_prod_right'
          exact hm.aemeasurable
  have hinner_bound : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ ≤ ofReal ((2 : ℝ) ^ n) * volume B * ∫⁻ w in B, ‖gradient g w‖ₑ := by
    intro t ht
    have hconv : ∀ y ∈ B, ∀ z ∈ B, (1 - t) • y + t • z ∈ B := fun y hy z hz => by
      rw [mem_ball, dist_eq_norm] at hy hz ⊢
      have hsub : (1 - t) • y + t • z - x = (1 - t) • (y - x) + t • (z - x) := by
        rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
      rw [hsub]
      calc ‖(1 - t) • (y - x) + t • (z - x)‖
          ≤ ‖(1 - t) • (y - x)‖ + ‖t • (z - x)‖ := norm_add_le _ _
        _ = (1 - t) * ‖y - x‖ + t * ‖z - x‖ := by
            rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1]
        _ < (1 - t) * R + t * R := add_lt_add (mul_lt_mul_of_pos_left hy (sub_pos.mpr ht.2)) (mul_lt_mul_of_pos_left hz ht.1)
        _ = R := by ring
    by_cases hth : t ≤ 1 / 2
    · have hs_pos : 0 < 1 - t := by linarith
      have hs_ge : (1 / 2 : ℝ) ≤ 1 - t := by linarith
      have hswap : ∫⁻ y in B, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ = ∫⁻ z in B, ∫⁻ y in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ := by
        refine lintegral_lintegral_swap ?_
        exact (hgrad_c.comp ((continuous_fst.const_smul (1 - t)).add (continuous_snd.const_smul t))).measurable.enorm.aemeasurable
      rw [hswap]
      calc ∫⁻ z in B, ∫⁻ y in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ ≤ ∫⁻ _z in B, ofReal ((2 : ℝ) ^ n) * ∫⁻ w in B, ‖gradient g w‖ₑ := by
            refine setLIntegral_mono' hB_meas fun z hz => ?_
            have hle1 : ∫⁻ y in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ ≤ ∫⁻ y : Space n, (B.indicator (fun w => ‖gradient g w‖ₑ)) (t • z + (1 - t) • y) := by
              rw [← lintegral_indicator hB_meas]
              refine lintegral_mono fun y => ?_
              by_cases hy : y ∈ B
              · rw [indicator_of_mem hy, add_comm (t • z), indicator_of_mem (hconv y hy z hz)]
              · rw [indicator_of_notMem hy]; exact bot_le
            refine hle1.trans ?_
            have hmap : ∫⁻ w : Space n, (ball x R).indicator (fun w => ‖gradient g w‖ₑ) w ∂(Measure.map (fun y : Space n => t • z + (1 - t) • y) volume) = ∫⁻ y : Space n, (ball x R).indicator (fun w => ‖gradient g w‖ₑ) (t • z + (1 - t) • y) := lintegral_map (hgrad_c.measurable.enorm.indicator isOpen_ball.measurableSet) (measurable_const.add (measurable_id.const_smul (1 - t)))
            change ∫⁻ y : Space n, (ball x R).indicator (fun w => ‖gradient g w‖ₑ) (t • z + (1 - t) • y) ≤ _
            rw [← hmap, l118 (t • z) hs_pos, lintegral_smul_measure, smul_eq_mul, lintegral_indicator isOpen_ball.measurableSet]
            refine mul_le_mul' (ofReal_le_ofReal ?_) le_rfl
            have hpow : (1 / 2 : ℝ) ^ n ≤ (1 - t) ^ n := pow_le_pow_left₀ (by norm_num) hs_ge n
            rw [inv_le_iff_one_le_mul₀ (pow_pos hs_pos n)]
            calc (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
              _ ≤ (2 : ℝ) ^ n * (1 - t) ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ofReal ((2 : ℝ) ^ n) * volume B * ∫⁻ w in B, ‖gradient g w‖ₑ := by
            rw [lintegral_const, restrict_apply_univ]; ring
    · have ht_ge : (1 / 2 : ℝ) ≤ t := le_of_not_ge hth
      calc ∫⁻ y in B, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ ≤ ∫⁻ _y in B, ofReal ((2 : ℝ) ^ n) * ∫⁻ w in B, ‖gradient g w‖ₑ := by
            refine setLIntegral_mono' hB_meas fun y hy => ?_
            have hle1 : ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ ≤ ∫⁻ z : Space n, (B.indicator (fun w => ‖gradient g w‖ₑ)) ((1 - t) • y + t • z) := by
              rw [← lintegral_indicator hB_meas]
              refine lintegral_mono fun z => ?_
              by_cases hz : z ∈ B
              · rw [indicator_of_mem hz, indicator_of_mem (hconv y hy z hz)]
              · rw [indicator_of_notMem hz]; exact bot_le
            refine hle1.trans ?_
            have hmap : ∫⁻ w : Space n, (ball x R).indicator (fun w => ‖gradient g w‖ₑ) w ∂(Measure.map (fun z : Space n => (1 - t) • y + t • z) volume) = ∫⁻ z : Space n, (ball x R).indicator (fun w => ‖gradient g w‖ₑ) ((1 - t) • y + t • z) := lintegral_map (hgrad_c.measurable.enorm.indicator isOpen_ball.measurableSet) (measurable_const.add (measurable_id.const_smul t))
            change ∫⁻ z : Space n, (ball x R).indicator (fun w => ‖gradient g w‖ₑ) ((1 - t) • y + t • z) ≤ _
            rw [← hmap, l118 ((1 - t) • y) ht.1, lintegral_smul_measure, smul_eq_mul, lintegral_indicator isOpen_ball.measurableSet]
            refine mul_le_mul' (ofReal_le_ofReal ?_) le_rfl
            have hpow : (1 / 2 : ℝ) ^ n ≤ t ^ n := pow_le_pow_left₀ (by norm_num) ht_ge n
            rw [inv_le_iff_one_le_mul₀ (pow_pos ht.1 n)]
            calc (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
              _ ≤ (2 : ℝ) ^ n * t ^ n := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ofReal ((2 : ℝ) ^ n) * volume B * ∫⁻ w in B, ‖gradient g w‖ₑ := by
            rw [lintegral_const, restrict_apply_univ]; ring
  calc ∫⁻ y in B, ∫⁻ z in B, ‖g z - g y‖ₑ ≤ ofReal (2 * R) * ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in B, ∫⁻ z in B, ‖gradient g ((1 - t) • y + t • z)‖ₑ := hstep1
    _ ≤ ofReal (2 * R) * ∫⁻ _t in Ioo (0 : ℝ) 1, ofReal ((2 : ℝ) ^ n) * volume B * ∫⁻ w in B, ‖gradient g w‖ₑ := mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo hinner_bound)
    _ = ofReal (2 * R * (2 : ℝ) ^ n) * volume B * ∫⁻ w in B, ‖gradient g w‖ₑ := by
        rw [lintegral_const, restrict_apply_univ, volume_Ioo, sub_zero, ofReal_one, mul_one, ← mul_assoc, ← mul_assoc, ← ofReal_mul (by positivity)]
theorem l124 {A : Set (Space n)} {DA : VectorMeasure (Space n) (Space n)}
    (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    (x : Space n) {r : ℝ} (hr : 0 < r) :
    volume.real (A ∩ ball x r) * volume.real (Aᶜ ∩ ball x r) ≤ (2 : ℝ) ^ n * r * volume.real (ball x r) * DA.variation.real (ball x r) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  let f : Space n → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_loc : LocallyIntegrable f volume := by
    intro z
    refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (measurable_const.indicator hA_meas).aestronglyMeasurable.restrict (of_forall fun w => ?_)
    dsimp only [f]
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]; norm_num
    · rw [indicator_of_notMem hw]; norm_num
  have hsub_ball : ∀ R' : ℝ, 0 < R' → R' < r → 2 * volume (A ∩ ball x R') * volume (Aᶜ ∩ ball x R') ≤ ofReal (2 * R' * (2 : ℝ) ^ n) * volume (ball x R') * DA.variation (ball x r) := by
    intro R' hR' hR'_lt
    let fcut : Space n → ℝ := (ball x (r + 1)).indicator f
    have hfcut_int : Integrable fcut volume := by
      have hdom : Integrable ((ball x (r + 1)).indicator (fun _ => (1 : ℝ))) volume := (integrable_indicator_iff isOpen_ball.measurableSet).mpr (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)
      refine Integrable.mono' hdom ((measurable_const.indicator hA_meas).indicator isOpen_ball.measurableSet).aestronglyMeasurable (of_forall fun w => ?_)
      dsimp only [fcut, f]
      by_cases hw : w ∈ ball x (r + 1)
      · rw [indicator_of_mem hw, indicator_of_mem hw]
        by_cases hA : w ∈ A <;> simp [hA]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw]; simp
    obtain ⟨φ, hφ_mono, hae_lim⟩ := l53 hfcut_int
    let ε : ℕ → ℝ := fun k => 1 / ((φ k : ℝ) + 1)
    have hε_pos : ∀ k, 0 < ε k := fun k => by positivity
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact h1.congr fun k => by dsimp only [ε]; rw [one_div]
    obtain ⟨K, hK⟩ := (hε_lim.eventually (Iio_mem_nhds (sub_pos.mpr hR'_lt))).exists_forall_of_atTop
    let g : ℕ → Space n → ℝ := fun k => l37 (ε (k + K)) (hε_pos (k + K)) f
    have hg_eq_cut : ∀ k, ∀ z ∈ ball x R', g k z = l37 (ε (k + K)) (hε_pos (k + K)) fcut z := by
      intro k z hz
      dsimp only [g, l37, MeasureTheory.convolution]
      refine integral_congr_ae (of_forall fun w => ?_)
      by_cases hw : w ∈ Function.support (l36 (n := n) (ε (k + K)) (hε_pos (k + K)))
      · rw [l43, mem_ball, dist_zero_right] at hw
        have hmem : z - w ∈ ball x (r + 1) := by
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have h1 : z - w - x = (z - x) - w := by abel
          rw [h1]
          have hlt := hK (k + K) (Nat.le_add_left K k)
          calc ‖(z - x) - w‖ ≤ ‖z - x‖ + ‖w‖ := norm_sub_le _ _
            _ < R' + ε (k + K) := add_lt_add hz hw
            _ < r + 1 := by linarith
        simp [fcut, indicator_of_mem hmem]
      · dsimp only
        rw [notMem_support.mp hw]; simp
    have hB'_meas : MeasurableSet (ball x R') := isOpen_ball.measurableSet
    have hfatou : ∫⁻ y in ball x R', ∫⁻ z in ball x R', ‖f z - f y‖ₑ ≤ liminf (fun k => ∫⁻ y in ball x R', ∫⁻ z in ball x R', ‖g k z - g k y‖ₑ) atTop := by
      have hae_B : ∀ᵐ y ∂volume.restrict (ball x R'), Tendsto (fun k => g k y) atTop (𝓝 (f y)) := by
        filter_upwards [ae_restrict_of_ae hae_lim, ae_restrict_mem hB'_meas] with y hy hyB
        have h1 : fcut y = f y := indicator_of_mem (ball_subset_ball (by linarith) hyB) _
        rw [← h1]
        exact (hy.comp (tendsto_add_atTop_nat K)).congr fun k => (hg_eq_cut k y hyB).symm
      have hprod_ae : ∀ᵐ p : Space n × Space n ∂((volume.restrict (ball x R')).prod (volume.restrict (ball x R'))), ‖f p.2 - f p.1‖ₑ ≤ liminf (fun k => ‖g k p.2 - g k p.1‖ₑ) atTop := by
        have h1 : ∀ᵐ p : Space n × Space n ∂((volume.restrict (ball x R')).prod (volume.restrict (ball x R'))), Tendsto (fun k => g k p.1) atTop (𝓝 (f p.1)) := Measure.quasiMeasurePreserving_fst.ae hae_B
        have h2 : ∀ᵐ p : Space n × Space n ∂((volume.restrict (ball x R')).prod (volume.restrict (ball x R'))), Tendsto (fun k => g k p.2) atTop (𝓝 (f p.2)) := Measure.quasiMeasurePreserving_snd.ae hae_B
        filter_upwards [h1, h2] with p hp1 hp2
        have hlim : Tendsto (fun k => ‖g k p.2 - g k p.1‖ₑ) atTop (𝓝 ‖f p.2 - f p.1‖ₑ) := (hp2.sub hp1).enorm
        exact le_of_eq hlim.liminf_eq.symm
      have hf_m : Measurable (fun p : Space n × Space n => ‖f p.2 - f p.1‖ₑ) := (((measurable_const.indicator hA_meas).comp measurable_snd).sub ((measurable_const.indicator hA_meas).comp measurable_fst)).enorm
      have hg_m : ∀ k, Measurable (fun p : Space n × Space n => ‖g k p.2 - g k p.1‖ₑ) := fun k =>
        (((l45 _ _ hf_loc).continuous.comp continuous_snd).sub ((l45 _ _ hf_loc).continuous.comp continuous_fst)).measurable.enorm
      calc ∫⁻ y in ball x R', ∫⁻ z in ball x R', ‖f z - f y‖ₑ = ∫⁻ p : Space n × Space n, ‖f p.2 - f p.1‖ₑ ∂((volume.restrict (ball x R')).prod (volume.restrict (ball x R'))) := (lintegral_prod _ hf_m.aemeasurable).symm
        _ ≤ ∫⁻ p : Space n × Space n, liminf (fun k => ‖g k p.2 - g k p.1‖ₑ) atTop ∂((volume.restrict (ball x R')).prod (volume.restrict (ball x R'))) := lintegral_mono_ae hprod_ae
        _ ≤ liminf (fun k => ∫⁻ p : Space n × Space n, ‖g k p.2 - g k p.1‖ₑ ∂((volume.restrict (ball x R')).prod (volume.restrict (ball x R')))) atTop := lintegral_liminf_le hg_m
        _ = liminf (fun k => ∫⁻ y in ball x R', ∫⁻ z in ball x R', ‖g k z - g k y‖ₑ) atTop := by
            congr 1; funext k; exact lintegral_prod _ (hg_m k).aemeasurable
    have hstep_k : ∀ k, ∫⁻ y in ball x R', ∫⁻ z in ball x R', ‖g k z - g k y‖ₑ ≤ ofReal (2 * R' * (2 : ℝ) ^ n) * volume (ball x R') * DA.variation (ball x r) := by
      intro k
      have hg_c1 : ContDiff ℝ (1 : WithTop ℕ∞) (g k) := (l45 _ _ hf_loc).of_le (by simp)
      refine (l123 hg_c1 x hR').trans ?_
      refine mul_le_mul' le_rfl ?_
      refine (l122 hf_loc hDA x (hε_pos (k + K))).trans ?_
      exact measure_mono (ball_subset_ball (by linarith [hK (k + K) (Nat.le_add_left K k)]))
    have hlhs : ∫⁻ y in ball x R', ∫⁻ z in ball x R', ‖f z - f y‖ₑ = 2 * volume (A ∩ ball x R') * volume (Aᶜ ∩ ball x R') := by
      have hinner : ∀ y : Space n, ∫⁻ z in ball x R', ‖f z - f y‖ₑ = A.indicator (fun _ => volume (Aᶜ ∩ ball x R')) y + Aᶜ.indicator (fun _ => volume (A ∩ ball x R')) y := by
        intro y
        by_cases hy : y ∈ A
        · rw [indicator_of_mem hy, indicator_of_notMem (notMem_compl_iff.mpr hy), add_zero]
          have heq : (fun z => ‖f z - f y‖ₑ) = Aᶜ.indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext z; dsimp only [f]
            by_cases hz : z ∈ A
            · simp [indicator_of_mem hy, indicator_of_mem hz, indicator_of_notMem (notMem_compl_iff.mpr hz)]
            · simp [indicator_of_mem hy, indicator_of_notMem hz, indicator_of_mem (mem_compl hz)]
          rw [heq, lintegral_indicator hA_meas.compl, lintegral_const, one_mul, restrict_apply_univ, Measure.restrict_apply hA_meas.compl]
        · rw [indicator_of_notMem hy, indicator_of_mem (mem_compl hy), zero_add]
          have heq : (fun z => ‖f z - f y‖ₑ) = A.indicator (fun _ => (1 : ℝ≥0∞)) := by
            funext z; dsimp only [f]
            by_cases hz : z ∈ A
            · simp [indicator_of_notMem hy, indicator_of_mem hz]
            · simp [indicator_of_notMem hy, indicator_of_notMem hz]
          rw [heq, lintegral_indicator hA_meas, lintegral_const, one_mul, restrict_apply_univ, Measure.restrict_apply hA_meas]
      simp_rw [hinner]
      rw [lintegral_add_left (measurable_const.indicator hA_meas), lintegral_indicator hA_meas, lintegral_indicator hA_meas.compl, lintegral_const, lintegral_const, restrict_apply_univ, restrict_apply_univ, Measure.restrict_apply hA_meas, Measure.restrict_apply hA_meas.compl]
      ring
    rw [← hlhs]
    exact hfatou.trans (liminf_le_of_frequently_le' (of_forall hstep_k).frequently)
  let Rm : ℕ → ℝ := fun m => r * ((m : ℝ) + 1) / ((m : ℝ) + 2)
  have hRm_pos : ∀ m, 0 < Rm m := fun m => by positivity
  have hRm_lt : ∀ m, Rm m < r := fun m => by
    dsimp only [Rm]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
    nlinarith [cast_nonneg (α := ℝ) m]
  have hRm_mono : Monotone Rm := fun i j hij => by
    dsimp only [Rm]
    have hij' : (i : ℝ) ≤ (j : ℝ) := cast_le.mpr hij
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hRm_lim : Tendsto Rm atTop (𝓝 r) := by
    have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + 2)) atTop (𝓝 1) := by
      have hrew : (fun m : ℕ => ((m : ℝ) + 1) / ((m : ℝ) + 2)) = fun m : ℕ => 1 - ((m : ℝ) + 2)⁻¹ := by
        funext m
        have hne : (m : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [hrew]
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have h2 := h1.const_mul r
    rw [mul_one] at h2
    exact h2.congr fun m => by dsimp only [Rm]; ring
  have hunion : ⋃ m : ℕ, ball x (Rm m) = ball x r := by
    ext y
    simp only [mem_iUnion, mem_ball]
    constructor
    · rintro ⟨m, hm⟩; exact hm.trans (hRm_lt m)
    · intro hy
      obtain ⟨m, hm⟩ := (hRm_lim.eventually (Ioi_mem_nhds hy)).exists
      exact ⟨m, hm⟩
  have hlim_A : Tendsto (fun m => volume (A ∩ ball x (Rm m))) atTop (𝓝 (volume (A ∩ ball x r))) := by
    have h1 : ⋃ m : ℕ, (A ∩ ball x (Rm m)) = A ∩ ball x r := by
      rw [← inter_iUnion, hunion]
    rw [← h1]
    exact tendsto_measure_iUnion_atTop fun i j hij =>
      inter_subset_inter_right A (ball_subset_ball (hRm_mono hij))
  have hlim_Ac : Tendsto (fun m => volume (Aᶜ ∩ ball x (Rm m))) atTop (𝓝 (volume (Aᶜ ∩ ball x r))) := by
    have h1 : ⋃ m : ℕ, (Aᶜ ∩ ball x (Rm m)) = Aᶜ ∩ ball x r := by
      rw [← inter_iUnion, hunion]
    rw [← h1]
    exact tendsto_measure_iUnion_atTop fun i j hij =>
      inter_subset_inter_right Aᶜ (ball_subset_ball (hRm_mono hij))
  have hlim_B : Tendsto (fun m => volume (ball x (Rm m))) atTop (𝓝 (volume (ball x r))) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun i j hij => ball_subset_ball (hRm_mono hij)
  have hA_fin : volume (A ∩ ball x r) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have hAc_fin : volume (Aᶜ ∩ ball x r) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have hB_fin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hD_fin : DA.variation (ball x r) ≠ ⊤ := measure_ne_top _ _
  have hlim_L : Tendsto (fun m => 2 * volume (A ∩ ball x (Rm m)) * volume (Aᶜ ∩ ball x (Rm m))) atTop (𝓝 (2 * volume (A ∩ ball x r) * volume (Aᶜ ∩ ball x r))) := by
    refine ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hlim_A (Or.inr ofNat_ne_top)) (Or.inr hAc_fin) hlim_Ac (Or.inr ?_)
    exact mul_ne_top ofNat_ne_top hA_fin
  have hlim_R : Tendsto (fun m => ofReal (2 * Rm m * (2 : ℝ) ^ n) * volume (ball x (Rm m)) * DA.variation (ball x r)) atTop (𝓝 (ofReal (2 * r * (2 : ℝ) ^ n) * volume (ball x r) * DA.variation (ball x r))) := by
    have hcoeff : Tendsto (fun m => ofReal (2 * Rm m * (2 : ℝ) ^ n)) atTop (𝓝 (ofReal (2 * r * (2 : ℝ) ^ n))) := continuous_ofReal.continuousAt.tendsto.comp ((hRm_lim.const_mul 2).mul_const ((2 : ℝ) ^ n))
    have h1 := ENNReal.Tendsto.mul hcoeff (Or.inr hB_fin) hlim_B (Or.inr ofReal_ne_top)
    exact ENNReal.Tendsto.mul_const h1 (Or.inr hD_fin)
  have hfin_ineq : 2 * volume (A ∩ ball x r) * volume (Aᶜ ∩ ball x r) ≤ ofReal (2 * r * (2 : ℝ) ^ n) * volume (ball x r) * DA.variation (ball x r) := le_of_tendsto_of_tendsto hlim_L hlim_R (of_forall fun m => hsub_ball (Rm m) (hRm_pos m) (hRm_lt m))
  have hreal := toReal_mono (mul_ne_top (mul_ne_top ofReal_ne_top hB_fin) hD_fin) hfin_ineq
  simp only [toReal_mul, toReal_ofNat, toReal_ofReal (by positivity : 0 ≤ 2 * r * (2 : ℝ) ^ n)] at hreal
  dsimp only [Measure.real]
  linarith
lemma l125 {χ : Space n → ℝ} {ψ : Space n → Space n}
    (hχ : ContDiff ℝ (1 : WithTop ℕ∞) χ) (hψ : ContDiff ℝ (1 : WithTop ℕ∞) ψ) (y : Space n) :
    l24 (fun z => χ z • ψ z) y = χ y * l24 ψ y + inner ℝ (gradient χ y) (ψ y) := by
  unfold l24
  have hterm : ∀ i : Fin n, fderiv ℝ (fun z => (χ z • ψ z) i) y (single i 1) = χ y * fderiv ℝ (fun z => ψ z i) y (single i 1) + (gradient χ y) i * ψ y i := by
    intro i
    have hfun : (fun z => (χ z • ψ z) i) = fun z => χ z * ψ z i := funext fun z => by simp
    rw [hfun]
    have hd1 : HasFDerivAt χ (fderiv ℝ χ y) y := (hχ.differentiable one_ne_zero y).hasFDerivAt
    have hd2 : HasFDerivAt (fun z => ψ z i) (fderiv ℝ (fun z => ψ z i) y) y := (((proj (𝕜 := ℝ) (ι := Fin n) i).contDiff.comp hψ).differentiable one_ne_zero y).hasFDerivAt
    have hmul := hd1.mul hd2
    have hmul_eq : (fun z => χ z * ψ z i) = χ * fun z => ψ z i := rfl
    rw [hmul_eq, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hg : fderiv ℝ χ y (single i 1) = (gradient χ y) i := by
      have hin : inner ℝ (gradient χ y) (single i 1) = fderiv ℝ χ y (single i 1) := inner_gradient_left
      rw [← hin, EuclideanSpace.inner_single_right]; simp
    rw [hg]; ring
  simp_rw [hterm, sum_add_distrib, ← mul_sum]
  congr 1
  rw [inner_apply]
  refine sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring
lemma l126 {μ : VectorMeasure (Space n) (Space n)}
    [IsFiniteMeasure μ.variation] {c : ℝ} (hc : c ≠ 0) {φ : Space n → ℝ}
    (hφ : Integrable φ μ.variation) :
    (c • μ).integral φ (lsmul ℝ ℝ) = c • μ.integral φ (lsmul ℝ ℝ) := by
  have hvar : (c • μ).variation = ‖c‖₊ • μ.variation := variation_smul
  have hfin : IsFiniteMeasure (c • μ).variation := by
    rw [hvar]; infer_instance
  have hφ' : Integrable φ (c • μ).variation := by
    rw [hvar]; exact hφ.smul_measure coe_ne_top
  rw [l23 (c • μ) hφ', l23 μ hφ]
  have hnn_ne : (‖c‖₊ : ℝ≥0∞) ≠ 0 := coe_ne_zero.mpr (nnnorm_ne_zero_iff.mpr hc)
  have hle1_ae : ∀ᵐ x ∂μ.variation, ‖l12 (c • μ) x‖ ≤ 1 := by
    have h1 := l21 (c • μ)
    rw [hvar] at h1
    rw [ae_iff] at h1 ⊢
    rw [Measure.smul_apply, smul_def, smul_eq_mul, mul_eq_zero] at h1
    exact h1.resolve_left hnn_ne
  have hint_p : Integrable (l12 (c • μ)) μ.variation := Integrable.of_bound (l14 _).aestronglyMeasurable 1 hle1_ae
  have hset_eq : ∀ s : Set (Space n), MeasurableSet s → ∫ x in s, ‖c‖ • l12 (c • μ) x ∂μ.variation = ∫ x in s, c • l12 μ x ∂μ.variation := by
    intro s hs
    rw [integral_smul, integral_smul]
    have h1 : ‖c‖ • ∫ x in s, l12 (c • μ) x ∂μ.variation = ∫ x in s, l12 (c • μ) x ∂(c • μ).variation := by
      rw [hvar, restrict_smul, integral_smul_nnreal_measure]
      rfl
    rw [h1, ← l20 (c • μ) hs, ← l20 μ hs]
    exact smul_apply μ c s
  have hae : (fun x => ‖c‖ • l12 (c • μ) x) =ᵐ[μ.variation] fun x => c • l12 μ x := by
    have hcoord : ∀ i : Fin n, ∀ᵐ x ∂μ.variation, (‖c‖ • l12 (c • μ) x) i = (c • l12 μ x) i := by
      intro i
      let d : Space n → ℝ := fun x => (‖c‖ • l12 (c • μ) x) i - (c • l12 μ x) i
      have hd_int : Integrable d μ.variation := ((proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp (hint_p.smul ‖c‖)).sub ((proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp ((l19 μ).smul c))
      have hd_meas : Measurable d := (((proj (𝕜 := ℝ) (ι := Fin n) i).continuous.measurable.comp ((l14 (c • μ)).const_smul ‖c‖)).sub ((proj (𝕜 := ℝ) (ι := Fin n) i).continuous.measurable.comp ((l14 μ).const_smul c)))
      have hd_zero : ∀ s : Set (Space n), MeasurableSet s → ∫ x in s, d x ∂μ.variation = 0 := by
        intro s hs
        have h1 := congrArg (proj (𝕜 := ℝ) (ι := Fin n) i) (hset_eq s hs)
        have hi1 : Integrable (fun x => ‖c‖ • l12 (c • μ) x) (μ.variation.restrict s) := (hint_p.smul ‖c‖).integrableOn
        have hi2 : Integrable (fun x => c • l12 μ x) (μ.variation.restrict s) := ((l19 μ).smul c).integrableOn
        rw [← (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hi1, ← (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hi2] at h1
        have hsub : ∫ x in s, d x ∂μ.variation = (∫ x in s, (‖c‖ • l12 (c • μ) x) i ∂μ.variation) -
              ∫ x in s, (c • l12 μ x) i ∂μ.variation :=
          integral_sub ((proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp (hint_p.smul ‖c‖)).integrableOn ((proj (𝕜 := ℝ) (ι := Fin n) i).integrable_comp ((l19 μ).smul c)).integrableOn
        change ∫ x in s, (‖c‖ • l12 (c • μ) x) i ∂μ.variation = ∫ x in s, (c • l12 μ x) i ∂μ.variation at h1
        rw [hsub, h1, sub_self]
      have hpos_null : μ.variation {x | 0 < d x} = 0 := by
        have hms : MeasurableSet {x | 0 < d x} := measurableSet_lt measurable_const hd_meas
        have h0 := hd_zero _ hms
        have hnn : 0 ≤ᵐ[μ.variation.restrict {x | 0 < d x}] d := by
          filter_upwards [ae_restrict_mem hms] with x hx; exact hx.le
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hd_int.integrableOn).mp h0
        have heq0 : ∀ᵐ x ∂μ.variation.restrict {x | 0 < d x}, False := by
          filter_upwards [hae0, ae_restrict_mem hms] with x hx0 hxpos
          change d x = 0 at hx0
          linarith
        rw [ae_iff] at heq0
        simpa [restrict_apply_univ] using heq0
      have hneg_null : μ.variation {x | d x < 0} = 0 := by
        have hms : MeasurableSet {x | d x < 0} := measurableSet_lt hd_meas measurable_const
        have h0 := hd_zero _ hms
        have hnn : 0 ≤ᵐ[μ.variation.restrict {x | d x < 0}] fun x => -d x := by
          filter_upwards [ae_restrict_mem hms] with x hx
          show 0 ≤ -d x
          linarith
        have h0' : ∫ x in {x | d x < 0}, -d x ∂μ.variation = 0 := by
          rw [integral_neg, h0, neg_zero]
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hd_int.neg.integrableOn).mp h0'
        have heq0 : ∀ᵐ x ∂μ.variation.restrict {x | d x < 0}, False := by
          filter_upwards [hae0, ae_restrict_mem hms] with x hx0 hxneg
          change -d x = 0 at hx0
          linarith
        rw [ae_iff] at heq0
        simpa [restrict_apply_univ] using heq0
      have hae_pos : ∀ᵐ x ∂μ.variation, ¬ (0 < d x) := by rw [ae_iff]; simpa [not_not] using hpos_null
      have hae_neg : ∀ᵐ x ∂μ.variation, ¬ (d x < 0) := by rw [ae_iff]; simpa [not_not] using hneg_null
      filter_upwards [hae_pos, hae_neg] with x h1 h2
      dsimp only [d] at h1 h2
      linarith
    have hall : ∀ᵐ x ∂μ.variation, ∀ i : Fin n, (‖c‖ • l12 (c • μ) x) i = (c • l12 μ x) i := ae_all_iff.mpr hcoord
    filter_upwards [hall] with x hx
    ext i; exact hx i
  rw [hvar, integral_smul_nnreal_measure]
  change ‖c‖ • ∫ x, φ x • l12 (c • μ) x ∂μ.variation = c • ∫ x, φ x • l12 μ x ∂μ.variation
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [smul_comm ‖c‖ (φ x), hx, smul_comm c (φ x)]
lemma l127 {A : Set (Space n)}
    {DA : VectorMeasure (Space n) (Space n)} (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA) :
    HasFiniteWeakDerivative (Aᶜ.indicator (fun _ => (1 : ℝ))) (-DA) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  have hfin_neg : IsFiniteMeasure (-DA).variation := by
    rw [variation_neg]; exact hDA.1
  refine ⟨hfin_neg, fun φ hφ hcs => ?_⟩
  have hgrad_c : Continuous (gradient φ) := (toDual ℝ (Space n)).symm.continuous.comp ((hφ.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hgrad_cs : HasCompactSupport (gradient φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hcs fun x hx => ?_
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have h0 : gradient φ x = 0 := by
      show (toDual ℝ (Space n)).symm (fderiv ℝ φ x) = 0
      rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
    exact hx h0
  have hint_g : Integrable (gradient φ) volume := hgrad_c.integrable_of_hasCompactSupport hgrad_cs
  have hint_Ag : Integrable (fun x => A.indicator (fun _ => (1 : ℝ)) x • gradient φ x) volume := by
    refine Integrable.mono' hint_g.norm ((((measurable_const : Measurable fun _ : Space n => (1 : ℝ)).indicator hA_meas).aestronglyMeasurable).smul hgrad_c.aestronglyMeasurable) (of_forall fun x => ?_)
    rw [norm_smul, norm_eq_abs]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, abs_one, one_mul]
    · rw [indicator_of_notMem hx, abs_zero, zero_mul]; exact norm_nonneg _
  have hgrad_zero : ∫ x : Space n, gradient φ x = 0 := by
    ext i
    have hcomm := (proj (𝕜 := ℝ) (ι := Fin n) i).integral_comp_comm hint_g
    change (proj (𝕜 := ℝ) (ι := Fin n) i) (∫ x, gradient φ x) = 0
    rw [← hcomm]
    have heq : (fun x => (proj (𝕜 := ℝ) (ι := Fin n) i) (gradient φ x)) = fun x => fderiv ℝ φ x (single i 1) := by
      funext x
      have hin : inner ℝ (gradient φ x) (single i 1) = fderiv ℝ φ x (single i 1) := inner_gradient_left
      rw [← hin, EuclideanSpace.inner_single_right]; simp
    rw [heq]
    exact l54 (hφ.of_le (by simp)) hcs i
  have hsplit : (fun x => Aᶜ.indicator (fun _ => (1 : ℝ)) x • gradient φ x) = fun x => gradient φ x - A.indicator (fun _ => (1 : ℝ)) x • gradient φ x := by
    funext x
    by_cases hx : x ∈ A
    · simp [indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx)]
    · simp [indicator_of_notMem hx, indicator_of_mem (mem_compl hx)]
  have hneg_eq : (-DA) = (-1 : ℝ) • DA := (neg_one_smul ℝ DA).symm
  have hφ_int : Integrable φ DA.variation := hφ.continuous.integrable_of_hasCompactSupport hcs
  rw [hsplit, integral_sub hint_g hint_Ag, hgrad_zero, zero_sub, hDA.2 φ hφ hcs, hneg_eq, l126 (by norm_num : (-1 : ℝ) ≠ 0) hφ_int, neg_one_smul]
lemma l128 {A : Set (Space n)} {DA : VectorMeasure (Space n) (Space n)}
    (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    (x : Space n) {R : ℝ} (hR : 0 < R)
    (hdiff : DifferentiableAt ℝ (fun r : ℝ => volume.real (A ∩ ball x r)) R) :
    ‖DA (ball x R)‖ ≤ 4 * deriv (fun r : ℝ => volume.real (A ∩ ball x r)) R ∧
    bvVar ((A ∩ ball x R).indicator (fun _ => (1 : ℝ))) univ ≤ DA.variation (ball x R) + ofReal (4 * deriv (fun r : ℝ => volume.real (A ∩ ball x r)) R) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  let V : ℝ → ℝ := fun r => volume.real (A ∩ ball x r)
  have hV_mono : Monotone V := fun r₁ r₂ hr =>
    measureReal_mono (inter_subset_inter_right A (ball_subset_ball hr)) (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have hdV_nn : 0 ≤ deriv V R := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
    have hpos : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) (of_forall fun k => inv_ne_zero (by positivity))
    have hlim := hslope.comp hpos
    refine ge_of_tendsto' hlim fun k => ?_
    change (((k : ℝ) + 1)⁻¹)⁻¹ * (V (R + ((k : ℝ) + 1)⁻¹) - V R) ≥ 0
    have h1 : 0 ≤ V (R + ((k : ℝ) + 1)⁻¹) - V R := sub_nonneg.mpr (hV_mono (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)]))
    positivity
  let f : Space n → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_loc : LocallyIntegrable f volume := by
    intro z
    refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (measurable_const.indicator hA_meas).aestronglyMeasurable.restrict (of_forall fun w => ?_)
    dsimp only [f]
    by_cases hw : w ∈ A <;> simp [hw]
  let δ : ℕ → ℝ := fun k => R / (4 * ((k : ℝ) + 2))
  have hδ_pos : ∀ k, 0 < δ k := fun k => by positivity
  have hδ_small : ∀ k, 5 * δ k / 4 < R := fun k => by
    dsimp only [δ]
    have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < 4 * ((k : ℝ) + 2) := by positivity
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have h2 : 5 * (R / (4 * ((k : ℝ) + 2))) = 5 * R / (4 * ((k : ℝ) + 2)) := by ring
    rw [h2, div_lt_iff₀ hpos]
    nlinarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (4 * ((k : ℝ) + 2))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
    have h2 := h1.const_mul R
    rw [mul_zero] at h2
    exact h2.congr fun k => by dsimp only [δ]; rw [div_eq_mul_inv]
  let L : ℕ → Space n → ℝ := fun k y =>
    max 0 (min 1 ((R - δ k / 2 - ‖y - x‖) / (δ k / 2)))
  have hL_lip : ∀ k y z, |L k y - L k z| ≤ (2 / δ k) * ‖y - z‖ := by
    intro k y z
    have hstep1 : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
      intro a b
      rw [abs_le]
      have h1 : min 1 a - min 1 b ≤ |a - b| := by
        rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
        · simp [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb]; linarith [le_abs_self (a - b)]
        · rw [min_eq_right ha, min_eq_left hb]; linarith [neg_le_abs (a - b)]
        · rw [min_eq_right ha, min_eq_right hb]; exact le_abs_self (a - b)
      have h2 : min 1 b - min 1 a ≤ |a - b| := by
        have := abs_sub_comm a b
        rcases le_total 1 b with hb | hb <;> rcases le_total 1 a with ha | ha
        · simp [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left hb, min_eq_right ha]; linarith [neg_le_abs (a - b)]
        · rw [min_eq_right hb, min_eq_left ha]; linarith [le_abs_self (a - b)]
        · rw [min_eq_right hb, min_eq_right ha]; linarith [neg_le_abs (a - b)]
      constructor
      · rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; linarith
        · rw [max_eq_right ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
        · rw [max_eq_left ha, max_eq_right hb]; linarith
        · rw [max_eq_left ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
      · rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
        · rw [max_eq_right ha, max_eq_right hb]; linarith
        · rw [max_eq_right ha, max_eq_left hb]; linarith
        · rw [max_eq_left ha, max_eq_right hb]; linarith [abs_nonneg (a - b)]
        · rw [max_eq_left ha, max_eq_left hb]; linarith [abs_nonneg (a - b)]
    refine (hstep1 _ _).trans ?_
    have hdiff_eq : (R - δ k / 2 - ‖y - x‖) / (δ k / 2) - (R - δ k / 2 - ‖z - x‖) / (δ k / 2) = (2 / δ k) * (‖z - x‖ - ‖y - x‖) := by
      field_simp [(hδ_pos k).ne']; ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < 2 / δ k)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have htri : |‖z - x‖ - ‖y - x‖| ≤ ‖(z - x) - (y - x)‖ := abs_norm_sub_norm_le _ _
    have heq : ‖(z - x) - (y - x)‖ = ‖y - z‖ := by
      have : (z - x) - (y - x) = -(y - z) := by abel
      rw [this, norm_neg]
    rwa [heq] at htri
  have hL_cont : ∀ k, Continuous (L k) := fun k =>
    continuous_const.max (continuous_const.min ((continuous_const.sub (continuous_id.sub continuous_const).norm).div_const _))
  have hL_nn : ∀ k y, 0 ≤ L k y := fun k y => le_max_left _ _
  have hL_le1 : ∀ k y, L k y ≤ 1 := fun k y => max_le zero_le_one (min_le_left _ _)
  have hL_one : ∀ k y, ‖y - x‖ ≤ R - δ k → L k y = 1 := fun k y hy => by
    dsimp only [L]
    have hge : 1 ≤ (R - δ k / 2 - ‖y - x‖) / (δ k / 2) := by
      rw [one_le_div (by positivity)]; linarith
    rw [min_eq_left hge, max_eq_right zero_le_one]
  have hL_zero : ∀ k y, R - δ k / 2 ≤ ‖y - x‖ → L k y = 0 := fun k y hy => by
    dsimp only [L]
    have hle : (R - δ k / 2 - ‖y - x‖) / (δ k / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  have hL_cs : ∀ k, HasCompactSupport (L k) := fun k => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (R - δ k / 2)) fun y hy => ?_
    rw [mem_closedBall, dist_eq_norm]
    by_contra hlt
    exact hy (hL_zero k y (le_of_not_ge hlt))
  let ε4 : ℕ → ℝ := fun k => δ k / 4
  have hε4 : ∀ k, 0 < ε4 k := fun k => by positivity
  let χ : ℕ → Space n → ℝ := fun k => l37 (ε4 k) (hε4 k) (L k)
  have hχ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (χ k) := fun k =>
    l45 _ _ (hL_cont k).locallyIntegrable
  have hχ_cs : ∀ k, HasCompactSupport (χ k) := fun k =>
    l47 _ _ (hL_cs k)
  have hχ_nn : ∀ k y, 0 ≤ χ k y := fun k y => by
    dsimp only [χ, l37, MeasureTheory.convolution]
    exact integral_nonneg fun w => by
      simp only [lsmul_apply, smul_eq_mul]
      exact mul_nonneg (l38 _ _ w) (hL_nn k (y - w))
  have hχ_le1 : ∀ k y, χ k y ≤ 1 := fun k y => by
    have h := l48 (ε4 k) (hε4 k) zero_le_one (fun w => by rw [abs_of_nonneg (hL_nn k w)]; exact hL_le1 k w) y
    exact (le_abs_self _).trans h
  have hχ_zero : ∀ k y, R - δ k / 4 ≤ ‖y - x‖ → χ k y = 0 := fun k y hy => by
    dsimp only [χ, l37, MeasureTheory.convolution]
    refine integral_eq_zero_of_ae (of_forall fun w => ?_)
    simp only [lsmul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hw : w ∈ Function.support (l36 (n := n) (ε4 k) (hε4 k))
    · rw [l43 (ε4 k) (hε4 k), mem_ball, dist_zero_right] at hw
      have hge : R - δ k / 2 ≤ ‖y - w - x‖ := by
        have h1 : y - x = (y - w - x) + w := by abel
        have htri := norm_add_le (y - w - x) w
        rw [← h1] at htri
        dsimp only [ε4] at hw
        linarith
      rw [hL_zero k (y - w) hge, mul_zero]
    · rw [notMem_support.mp hw, zero_mul]
  have hχ_one : ∀ k y, ‖y - x‖ < R - 5 * δ k / 4 → χ k y = 1 := fun k y hy => by
    dsimp only [χ, l37, MeasureTheory.convolution]
    have heq : (fun w => (lsmul ℝ ℝ) (l36 (ε4 k) (hε4 k) w) (L k (y - w))) = fun w => l36 (n := n) (ε4 k) (hε4 k) w := by
      funext w
      simp only [lsmul_apply, smul_eq_mul]
      by_cases hw : w ∈ Function.support (l36 (n := n) (ε4 k) (hε4 k))
      · rw [l43 (ε4 k) (hε4 k), mem_ball, dist_zero_right] at hw
        have hle : ‖y - w - x‖ ≤ R - δ k := by
          have h1 : y - w - x = (y - x) - w := by abel
          rw [h1]
          dsimp only [ε4] at hw
          exact (norm_sub_le _ _).trans (by linarith)
        rw [hL_one k (y - w) hle, mul_one]
      · rw [notMem_support.mp hw, zero_mul]
    rw [heq, l39]
  have hχ_grad_bound : ∀ k y, ‖gradient (χ k) y‖ ≤ 2 / δ k := fun k y => by
    have hnorm_eq : ‖gradient (χ k) y‖ = ‖fderiv ℝ (χ k) y‖ := (toDual ℝ (Space n)).symm.norm_map _
    rw [hnorm_eq]
    refine opNorm_le_bound _ (by positivity) fun v => ?_
    have hd : HasDerivAt (fun t : ℝ => χ k (y + t • v)) (fderiv ℝ (χ k) y v) 0 := by
      have h1 : HasFDerivAt (χ k) (fderiv ℝ (χ k) y) (y + (0 : ℝ) • v) := by
        simpa using ((hχ_smooth k).differentiable (by simp) y).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => y + t • v) (0 + (1 : ℝ) • v) 0 := (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      rw [zero_add, one_smul] at h2
      exact h1.comp_hasDerivAt 0 h2
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
    have hpos : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) (of_forall fun m => inv_ne_zero (by positivity))
    have hlim := (hslope.comp hpos).norm
    refine le_of_tendsto' hlim fun m => ?_
    let t : ℝ := ((m : ℝ) + 1)⁻¹
    have ht : 0 < t := by positivity
    have hrew_m : ((fun s : ℝ => s⁻¹ • (χ k (y + (0 + s) • v) - χ k (y + (0 : ℝ) • v))) ∘ fun m : ℕ => ((m : ℝ) + 1)⁻¹) m = t⁻¹ * (χ k (y + t • v) - χ k y) := by
      simp [t]
    change ‖((fun s : ℝ => s⁻¹ • (χ k (y + (0 + s) • v) - χ k (y + (0 : ℝ) • v))) ∘ fun m : ℕ => ((m : ℝ) + 1)⁻¹) m‖ ≤ (2 / δ k) * ‖v‖
    rw [hrew_m]
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    have hdiff_le : |χ k (y + t • v) - χ k y| ≤ (2 / δ k) * t * ‖v‖ := by
      dsimp only [χ, l37, MeasureTheory.convolution]
      have hint1 : Integrable (fun w => l36 (n := n) (ε4 k) (hε4 k) w * L k (y + t • v - w)) volume := by
        refine Integrable.mono' (l44 (n := n) (ε4 k) (hε4 k)).norm ((l40 _ _).continuous.aestronglyMeasurable.mul ((hL_cont k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable) (of_forall fun w => ?_)
        rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hL_nn k _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hL_le1 k _)
      have hint2 : Integrable (fun w => l36 (n := n) (ε4 k) (hε4 k) w * L k (y - w)) volume := by
        refine Integrable.mono' (l44 (n := n) (ε4 k) (hε4 k)).norm ((l40 _ _).continuous.aestronglyMeasurable.mul ((hL_cont k).comp (continuous_const.sub continuous_id)).aestronglyMeasurable) (of_forall fun w => ?_)
        rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hL_nn k _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hL_le1 k _)
      simp only [lsmul_apply, smul_eq_mul]
      rw [← integral_sub hint1 hint2]
      calc |∫ w, (l36 (ε4 k) (hε4 k) w * L k (y + t • v - w) - l36 (ε4 k) (hε4 k) w * L k (y - w))|
          ≤ ∫ w, |l36 (ε4 k) (hε4 k) w * L k (y + t • v - w) -
              l36 (ε4 k) (hε4 k) w * L k (y - w)| := abs_integral_le_integral_abs
        _ ≤ ∫ w, l36 (n := n) (ε4 k) (hε4 k) w * ((2 / δ k) * t * ‖v‖) := by
            refine integral_mono_of_nonneg (of_forall fun _ => abs_nonneg _) ((l44 (n := n) (ε4 k) (hε4 k)).mul_const _) (of_forall fun w => ?_)
            dsimp only
            rw [← mul_sub, abs_mul, abs_of_nonneg (l38 _ _ w)]
            refine mul_le_mul_of_nonneg_left ?_ (l38 _ _ w)
            have h1 := hL_lip k (y + t • v - w) (y - w)
            have h2 : (y + t • v - w) - (y - w) = t • v := by abel
            rw [h2, norm_smul, norm_eq_abs, abs_of_pos ht] at h1
            linarith
        _ = (∫ w, l36 (n := n) (ε4 k) (hε4 k) w) * ((2 / δ k) * t * ‖v‖) := integral_mul_const _ _
        _ = (2 / δ k) * t * ‖v‖ := by rw [l39, one_mul]
    calc t⁻¹ * |χ k (y + t • v) - χ k y|
        ≤ t⁻¹ * ((2 / δ k) * t * ‖v‖) := mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr ht.le)
      _ = (2 / δ k) * ‖v‖ := by field_simp [ht.ne']
  have hχ_grad_zero : ∀ k y, y ∉ ball x R \ ball x (R - 5 * δ k / 4) → gradient (χ k) y = 0 := by
    intro k y hy
    have hev : χ k =ᶠ[𝓝 y] fun _ => χ k y := by
      by_cases hyR : y ∈ ball x R
      · have hyin : y ∈ ball x (R - 5 * δ k / 4) := by
          by_contra hnot; exact hy ⟨hyR, hnot⟩
        filter_upwards [isOpen_ball.mem_nhds hyin] with w hw
        rw [hχ_one k w (by simpa [mem_ball, dist_eq_norm] using hw), hχ_one k y (by simpa [mem_ball, dist_eq_norm] using hyin)]
      · have hopen : IsOpen (closedBall x (R - δ k / 4))ᶜ := isClosed_closedBall.isOpen_compl
        have hymem : y ∈ (closedBall x (R - δ k / 4))ᶜ := by
          rw [mem_compl_iff, mem_closedBall, dist_eq_norm]
          rw [mem_ball, dist_eq_norm] at hyR
          linarith [hδ_pos k]
        filter_upwards [hopen.mem_nhds hymem] with w hw
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm] at hw
        rw [hχ_zero k w (le_of_not_ge hw), hχ_zero k y (by rw [mem_ball, dist_eq_norm] at hyR; linarith [hδ_pos k])]
    show (toDual ℝ (Space n)).symm (fderiv ℝ (χ k) y) = 0
    rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
  have hχ_ptwise : ∀ y : Space n, Tendsto (fun k => χ k y) atTop (𝓝 ((ball x R).indicator (fun _ => (1 : ℝ)) y)) := by
    intro y
    by_cases hy : y ∈ ball x R
    · rw [indicator_of_mem hy]
      rw [mem_ball, dist_eq_norm] at hy
      have hev : ∀ᶠ k in atTop, χ k y = 1 := by
        have hlt : ∀ᶠ k in atTop, 5 * δ k / 4 < R - ‖y - x‖ := by
          have h1 : Tendsto (fun k => 5 * δ k / 4) atTop (𝓝 0) := by
            simpa using (hδ_lim.const_mul 5).div_const 4
          exact h1.eventually (Iio_mem_nhds (sub_pos.mpr hy))
        filter_upwards [hlt] with k hk
        exact hχ_one k y (by linarith)
      exact tendsto_const_nhds.congr' (hev.mono fun _ hk => hk.symm)
    · rw [indicator_of_notMem hy]
      rw [mem_ball, dist_eq_norm] at hy
      exact tendsto_const_nhds.congr fun k => (hχ_zero k y (by linarith [hδ_pos k])).symm
  have hshell_bound : ∀ k, ∫ y, f y * ‖gradient (χ k) y‖ ≤ (2 / δ k) * (V R - V (R - 5 * δ k / 4)) := by
    intro k
    let S := A ∩ (ball x R \ ball x (R - 5 * δ k / 4))
    have hS_meas : MeasurableSet S := hA_meas.inter (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
    have hS_fin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono (inter_subset_right.trans sdiff_subset)) measure_ball_lt_top).ne
    have hgrad_c : Continuous (gradient (χ k)) := (toDual ℝ (Space n)).symm.continuous.comp (((hχ_smooth k).of_le (by simp)).continuous_fderiv one_ne_zero)
    have hle : ∀ y, f y * ‖gradient (χ k) y‖ ≤ S.indicator (fun _ => 2 / δ k) y := fun y => by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]
        dsimp only [f]
        rw [indicator_of_mem hy.1, one_mul]
        exact hχ_grad_bound k y
      · rw [indicator_of_notMem hy]
        by_cases hA : y ∈ A
        · have hnot : y ∉ ball x R \ ball x (R - 5 * δ k / 4) := fun h => hy ⟨hA, h⟩
          rw [hχ_grad_zero k y hnot, norm_zero, mul_zero]
        · dsimp only [f]; rw [indicator_of_notMem hA, zero_mul]
    have hvol_S : volume.real S = V R - V (R - 5 * δ k / 4) := by
      have hsub : A ∩ ball x (R - 5 * δ k / 4) ⊆ A ∩ ball x R := inter_subset_inter_right A (ball_subset_ball (by linarith [hδ_pos k]))
      have hdiff_eq : S = (A ∩ ball x R) \ (A ∩ ball x (R - 5 * δ k / 4)) := by
        ext y; simp only [S, mem_inter_iff, Set.mem_sdiff]; tauto
      rw [hdiff_eq]
      exact measureReal_sdiff hsub (hA_meas.inter isOpen_ball.measurableSet) (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
    calc ∫ y, f y * ‖gradient (χ k) y‖
        ≤ ∫ y, S.indicator (fun _ => 2 / δ k) y := by
          refine integral_mono_of_nonneg (of_forall fun y => ?_) (integrable_indicator_iff hS_meas |>.mpr (integrableOn_const hS_fin)) (of_forall hle)
          exact mul_nonneg (by dsimp only [f]; by_cases hA : y ∈ A <;> simp [hA]) (norm_nonneg _)
      _ = (2 / δ k) * volume.real S := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul, mul_comm]
      _ = (2 / δ k) * (V R - V (R - 5 * δ k / 4)) := by rw [hvol_S]
  have hshell_lim : Tendsto (fun k => (2 / δ k) * (V R - V (R - 5 * δ k / 4))) atTop (𝓝 ((5 / 2 : ℝ) * deriv V R)) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
    have hneg_δ : Tendsto (fun k => -(5 * δ k / 4)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using ((hδ_lim.const_mul 5).div_const 4).neg) (of_forall fun k => neg_ne_zero.mpr (by positivity))
    have hlim1 : Tendsto (fun k => (V R - V (R - 5 * δ k / 4)) / (5 * δ k / 4)) atTop (𝓝 (deriv V R)) := (hslope.comp hneg_δ).congr fun k => by
        change (-(5 * δ k / 4))⁻¹ * (V (R + -(5 * δ k / 4)) - V R) = (V R - V (R - 5 * δ k / 4)) / (5 * δ k / 4)
        rw [← sub_eq_add_neg]; field_simp [(hδ_pos k).ne']; ring
    exact (hlim1.const_mul (5 / 2 : ℝ)).congr fun k => by
      field_simp [(hδ_pos k).ne']; ring
  have hpart1 : ‖DA (ball x R)‖ ≤ 4 * deriv V R := by
    have hlim_DA : Tendsto (fun k => ∫ y, χ k y • l12 DA y ∂DA.variation) atTop (𝓝 (DA (ball x R))) := by
      have heq_B : DA (ball x R) = ∫ y, ((ball x R).indicator (fun _ => (1 : ℝ)) y) • l12 DA y ∂DA.variation := by
        rw [l20 DA isOpen_ball.measurableSet, ← integral_indicator isOpen_ball.measurableSet]
        refine integral_congr_ae (of_forall fun y => ?_)
        by_cases hy : y ∈ ball x R <;> simp [hy]
      rw [heq_B]
      refine tendsto_integral_of_dominated_convergence (fun y => ‖l12 DA y‖) (fun k => ((hχ_smooth k).continuous.aestronglyMeasurable).smul (l14 DA).aestronglyMeasurable) (l19 DA).norm (fun k => of_forall fun y => ?_) (of_forall fun y => (hχ_ptwise y).smul tendsto_const_nhds)
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (hχ_nn k y)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_le1 k y)
    have hnorm_le : ∀ k, ‖∫ y, χ k y • l12 DA y ∂DA.variation‖ ≤ (2 / δ k) * (V R - V (R - 5 * δ k / 4)) := by
      intro k
      have hweak := hDA.2 (χ k) (hχ_smooth k) (hχ_cs k)
      have hχ_int : Integrable (χ k) DA.variation := (hχ_smooth k).continuous.integrable_of_hasCompactSupport (hχ_cs k)
      rw [l23 DA hχ_int] at hweak
      have h1 : ∫ y, χ k y • l12 DA y ∂DA.variation = -(∫ y, f y • gradient (χ k) y) := by
        rw [hweak, neg_neg]
      rw [h1, norm_neg]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : (fun y => ‖f y • gradient (χ k) y‖) = fun y => f y * ‖gradient (χ k) y‖ := by
        funext y
        rw [norm_smul, norm_eq_abs]
        dsimp only [f]; by_cases hy : y ∈ A <;> simp [hy]
      rw [heq]
      exact hshell_bound k
    have hle52 : ‖DA (ball x R)‖ ≤ (5 / 2 : ℝ) * deriv V R := le_of_tendsto_of_tendsto hlim_DA.norm hshell_lim (of_forall hnorm_le)
    linarith
  refine ⟨hpart1, ?_⟩
  unfold bvVar
  refine iSup_le fun ψ => iSup_le fun hψ_sm => iSup_le fun hψ_cs =>
    iSup_le fun _ => iSup_le fun hψ_norm => ?_
  have hRHS_lim : ∀ k, -(∫ y, (f y * χ k y) * l24 ψ y) ≤ DA.variation.real (ball x R) + (2 / δ k) * (V R - V (R - 5 * δ k / 4)) := by
    intro k
    let φv : Space n → Space n := fun y => χ k y • ψ y
    have hφv_sm : ContDiff ℝ (⊤ : ℕ∞) φv := (hχ_smooth k).smul hψ_sm
    have hφv_cs : HasCompactSupport φv := HasCompactSupport.of_support_subset_isCompact hψ_cs fun y hy => by
        by_contra hnot
        exact hy (by dsimp only [φv]; rw [image_eq_zero_of_notMem_tsupport hnot, smul_zero])
    have hibp := l31 hf_loc hDA hφv_sm hφv_cs
    have hdiv_eq : ∀ y, f y * l24 φv y = (f y * χ k y) * l24 ψ y + f y * inner ℝ (gradient (χ k) y) (ψ y) := fun y => by
      dsimp only [φv]
      rw [l125 ((hχ_smooth k).of_le (by simp)) (hψ_sm.of_le (by simp)) y]; ring
    have hint_t1 : Integrable (fun y => (f y * χ k y) * l24 ψ y) volume := by
      have h1 := l27 hf_loc ((hχ_smooth k).continuous.mul (l28 hψ_sm)) (HasCompactSupport.of_support_subset_isCompact (l30 hψ_cs) fun y hy => by
          by_contra hnot
          exact hy (by change χ k y * l24 ψ y = 0; rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]))
      exact h1.congr (of_forall fun y => by simp [smul_eq_mul, mul_assoc])
    have hint_t2 : Integrable (fun y => f y * inner ℝ (gradient (χ k) y) (ψ y)) volume := by
      have hgc : Continuous (gradient (χ k)) := (toDual ℝ (Space n)).symm.continuous.comp (((hχ_smooth k).of_le (by simp)).continuous_fderiv one_ne_zero)
      have h1 := l27 hf_loc (Continuous.inner (𝕜 := ℝ) hgc hψ_sm.continuous) (HasCompactSupport.of_support_subset_isCompact hψ_cs fun y hy => by
          by_contra hnot
          exact hy (by change inner ℝ (gradient (χ k) y) (ψ y) = 0; rw [image_eq_zero_of_notMem_tsupport hnot, inner_zero_right]))
      exact h1.congr (of_forall fun y => by simp [smul_eq_mul])
    have hrew : ∫ y, f y * l24 φv y = (∫ y, (f y * χ k y) * l24 ψ y) + ∫ y, f y * inner ℝ (gradient (χ k) y) (ψ y) := by
      rw [← integral_add hint_t1 hint_t2]
      exact integral_congr_ae (of_forall hdiv_eq)
    have hrearr : -(∫ y, (f y * χ k y) * l24 ψ y) = (∫ y, inner ℝ (φv y) (l12 DA y) ∂DA.variation) + ∫ y, f y * inner ℝ (gradient (χ k) y) (ψ y) := by
      linarith [hibp, hrew]
    rw [hrearr]
    have hbound1 : ∫ y, inner ℝ (φv y) (l12 DA y) ∂DA.variation ≤ DA.variation.real (ball x R) := by
      calc ∫ y, inner ℝ (φv y) (l12 DA y) ∂DA.variation ≤ ∫ y, (ball x R).indicator (fun _ => (1 : ℝ)) y ∂DA.variation := by
            refine integral_mono_ae ?_ (integrable_indicator_iff isOpen_ball.measurableSet |>.mpr (integrableOn_const (measure_ne_top _ _))) ?_
            · have hφv_int : Integrable (fun y => ‖φv y‖) DA.variation := hφv_sm.continuous.norm.integrable_of_hasCompactSupport (hφv_cs.norm)
              refine Integrable.mono' hφv_int (hφv_sm.continuous.aestronglyMeasurable.inner (l14 DA).aestronglyMeasurable) ?_
              filter_upwards [l21 DA] with y hy
              exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
            · filter_upwards [l21 DA] with y hy
              by_cases hyB : y ∈ ball x R
              · rw [indicator_of_mem hyB]
                calc inner ℝ (φv y) (l12 DA y) ≤ ‖φv y‖ * ‖l12 DA y‖ := real_inner_le_norm _ _
                  _ ≤ ‖φv y‖ := mul_le_of_le_one_right (norm_nonneg _) hy
                  _ = χ k y * ‖ψ y‖ := by
                      dsimp only [φv]
                      rw [norm_smul, norm_eq_abs, abs_of_nonneg (hχ_nn k y)]
                  _ ≤ 1 * 1 := mul_le_mul (hχ_le1 k y) (hψ_norm y) (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              · rw [indicator_of_notMem hyB]
                rw [mem_ball, dist_eq_norm] at hyB
                dsimp only [φv]
                rw [hχ_zero k y (by linarith [hδ_pos k]), zero_smul, inner_zero_left]
        _ = DA.variation.real (ball x R) := by
            rw [integral_indicator_const _ isOpen_ball.measurableSet, smul_eq_mul, mul_one]
    have hbound2 : ∫ y, f y * inner ℝ (gradient (χ k) y) (ψ y) ≤ (2 / δ k) * (V R - V (R - 5 * δ k / 4)) := by
      refine (integral_mono_ae hint_t2 ?_ (of_forall fun y => ?_)).trans (hshell_bound k)
      · have hgc : Continuous (gradient (χ k)) := (toDual ℝ (Space n)).symm.continuous.comp (((hχ_smooth k).of_le (by simp)).continuous_fderiv one_ne_zero)
        have h1 := l27 hf_loc hgc.norm (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) fun y hy => by
            rw [mem_closedBall, dist_eq_norm]
            by_contra hlt
            have hnot : y ∉ ball x R \ ball x (R - 5 * δ k / 4) := fun h => by
              have h1 := h.1
              rw [mem_ball, dist_eq_norm] at h1; linarith
            exact hy (by dsimp only; rw [hχ_grad_zero k y hnot, norm_zero]))
        exact h1.congr (of_forall fun y => by simp [smul_eq_mul])
      · have hf_nn : 0 ≤ f y := by dsimp only [f]; by_cases hA : y ∈ A <;> simp [hA]
        refine mul_le_mul_of_nonneg_left ?_ hf_nn
        exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hψ_norm y))
    exact add_le_add hbound1 hbound2
  have hLHS_lim : Tendsto (fun k => -(∫ y, (f y * χ k y) * l24 ψ y)) atTop (𝓝 (-(∫ y, (A ∩ ball x R).indicator (fun _ => (1 : ℝ)) y * l24 ψ y))) := by
    refine Tendsto.neg ?_
    have heq_lim : ∀ y, (A ∩ ball x R).indicator (fun _ => (1 : ℝ)) y * l24 ψ y = (f y * (ball x R).indicator (fun _ => (1 : ℝ)) y) * l24 ψ y := fun y => by
      dsimp only [f]
      by_cases hA : y ∈ A <;> by_cases hB : y ∈ ball x R <;> simp [hA, hB]
    have hdom : Integrable (fun y => ‖l24 ψ y‖) volume := (l28 hψ_sm).norm.integrable_of_hasCompactSupport (l30 hψ_cs).norm
    have hlim : Tendsto (fun k => ∫ y, (f y * χ k y) * l24 ψ y) atTop (𝓝 (∫ y, (f y * (ball x R).indicator (fun _ => (1 : ℝ)) y) * l24 ψ y)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => ‖l24 ψ y‖) (fun k => ((((measurable_const : Measurable fun _ : Space n => (1 : ℝ)).indicator hA_meas).aestronglyMeasurable.mul (hχ_smooth k).continuous.aestronglyMeasurable).mul (l28 hψ_sm).aestronglyMeasurable)) hdom (fun k => of_forall fun y => ?_) (of_forall fun y => ((tendsto_const_nhds.mul (hχ_ptwise y)).mul tendsto_const_nhds))
      rw [norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (hχ_nn k y)]
      have hfa : |f y| ≤ 1 := by dsimp only [f]; by_cases hA : y ∈ A <;> simp [hA]
      calc |f y| * χ k y * ‖l24 ψ y‖
          ≤ (1 * 1) * ‖l24 ψ y‖ := mul_le_mul_of_nonneg_right (mul_le_mul hfa (hχ_le1 k y) (hχ_nn k y) zero_le_one) (norm_nonneg _)
        _ = ‖l24 ψ y‖ := by ring
    have heq_int : ∫ y, (f y * (ball x R).indicator (fun _ => (1 : ℝ)) y) * l24 ψ y = ∫ y, (A ∩ ball x R).indicator (fun _ => (1 : ℝ)) y * l24 ψ y := integral_congr_ae (of_forall fun y => (heq_lim y).symm)
    rwa [heq_int] at hlim
  have hle_real : -(∫ y, (A ∩ ball x R).indicator (fun _ => (1 : ℝ)) y * l24 ψ y) ≤ DA.variation.real (ball x R) + 4 * deriv V R := by
    have h52 := le_of_tendsto_of_tendsto hLHS_lim (tendsto_const_nhds.add hshell_lim) (of_forall hRHS_lim)
    linarith
  calc ofReal (-(∫ y, (A ∩ ball x R).indicator (fun _ => (1 : ℝ)) y * l24 ψ y)) ≤ ofReal (DA.variation.real (ball x R) + 4 * deriv V R) := ofReal_le_ofReal hle_real
    _ = DA.variation (ball x R) + ofReal (4 * deriv V R) := by
        dsimp only [Measure.real]
        rw [ofReal_add toReal_nonneg (by positivity), ofReal_toReal (measure_ne_top _ _)]
def l129 (_A : Set (Space n)) (DA : VectorMeasure (Space n) (Space n)) : Set (Space n) := { x | ‖l12 DA x‖ = 1 ∧ (∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < DA.variation (closedBall x r)) ∧ Tendsto (fun r => ⨍ y in closedBall x r, ‖l12 DA y - l12 DA x‖ ∂DA.variation) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) }
lemma l130 {A : Set (Space n)} {DA : VectorMeasure (Space n) (Space n)}
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA) :
    DA.variation (l129 A DA)ᶜ = 0 := by
  have : IsFiniteMeasure DA.variation := hDA.1
  let v := Besicovitch.vitaliFamily DA.variation
  have hae1 : ∀ᵐ x ∂DA.variation, ‖l12 DA x‖ = 1 := l22 DA
  have hae2 := v.ae_eventually_measure_pos
  have hae3 := v.ae_tendsto_average_norm_sub (l19 DA).locallyIntegrable
  have hae : ∀ᵐ x ∂DA.variation, x ∈ l129 A DA := by
    filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
    have ht := Besicovitch.tendsto_filterAt DA.variation x
    exact ⟨hx1, ht.eventually hx2, hx3.comp ht⟩
  exact ae_iff.mp hae
lemma l131 (μ : Measure (Space n)) [IsFiniteMeasure μ] (x : Space n) : ∀ᵐ R : ℝ ∂volume, μ (sphere x R) = 0 := by
  have hcount : Set.Countable { R : ℝ | 0 < μ (sphere x R) } := by
    have hunion : { R : ℝ | 0 < μ (sphere x R) } = ⋃ k : ℕ, { R : ℝ | (1 / ((k : ℝ≥0∞) + 1)) ≤ μ (sphere x R) } := by
      ext R
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hpos
        obtain ⟨k, hk⟩ := exists_inv_nat_lt hpos.ne'
        refine ⟨k, ?_⟩
        rw [one_div]
        exact le_trans (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)) hk.le
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ≥0∞) < 1 / ((k : ℝ≥0∞) + 1) := by
          rw [one_div]; exact ENNReal.inv_pos.mpr (add_ne_top.mpr ⟨natCast_ne_top k, one_ne_top⟩)
        exact lt_of_lt_of_le hpos hk
    rw [hunion]
    refine countable_iUnion fun k => Set.Finite.countable ?_
    by_contra hinf
    let M : ℕ := Nat.ceil ((μ univ).toReal * ((k : ℝ) + 1)) + 1
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hdisj : Set.PairwiseDisjoint (F : Set ℝ) (fun R => sphere x R) := by
      intro R₁ _ R₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro y hy1 hy2
      rw [mem_sphere] at hy1 hy2
      exact hne (hy1.symm.trans hy2)
    have hsum : (F.card : ℝ≥0∞) * (1 / ((k : ℝ≥0∞) + 1)) ≤ μ univ := by
      calc (F.card : ℝ≥0∞) * (1 / ((k : ℝ≥0∞) + 1)) = ∑ _R ∈ F, (1 / ((k : ℝ≥0∞) + 1)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ R ∈ F, μ (sphere x R) := sum_le_sum fun R hR => hFsub hR
        _ = μ (⋃ R ∈ F, sphere x R) := (measure_biUnion_finset hdisj fun R _ => isClosed_sphere.measurableSet).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
    have hreal := toReal_mono (measure_ne_top μ univ) hsum
    rw [toReal_mul, toReal_natCast, one_div, toReal_inv, toReal_add (natCast_ne_top k) one_ne_top, toReal_natCast, toReal_one, hFcard] at hreal
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hmul : (M : ℝ) ≤ (μ univ).toReal * ((k : ℝ) + 1) := by
      have := (mul_le_mul_of_nonneg_right hreal hpos.le)
      rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    have hgt : (μ univ).toReal * ((k : ℝ) + 1) < (M : ℝ) := by
      dsimp only [M]; push_cast
      linarith [le_ceil ((μ univ).toReal * ((k : ℝ) + 1))]
    linarith
  have hzero : volume { R : ℝ | 0 < μ (sphere x R) } = 0 := hcount.measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun R hR => ?_) hzero
  exact pos_iff_ne_zero.mpr hR
lemma l132 {A : Set (Space n)}
    {DA : VectorMeasure (Space n) (Space n)}
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    {x : Space n} (hx : x ∈ l129 A DA) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, 0 < r → r < R₀ → 0 < DA.variation (closedBall x r) ∧ DA.variation.real (closedBall x r) ≤ 2 * ‖DA (closedBall x r)‖ := by
  have : IsFiniteMeasure DA.variation := hDA.1
  rcases hx with ⟨hnorm1, hpos_ev, havg_lim⟩
  have hhalf_ev : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, ⨍ y in closedBall x r, ‖l12 DA y - l12 DA x‖ ∂DA.variation < 1 / 2 := havg_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hboth := hpos_ev.and hhalf_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨R₀, hR₀, hR₀_prop⟩ := hboth
  refine ⟨R₀, hR₀, fun r hr hrlt => ?_⟩
  have hdist : dist r 0 < R₀ := by
    rw [dist_eq, sub_zero, abs_of_pos hr]; exact hrlt
  obtain ⟨hpos_r, havg_r⟩ := hR₀_prop hdist hr
  refine ⟨hpos_r, ?_⟩
  let B := closedBall x r
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hB_fin : DA.variation B ≠ ⊤ := measure_ne_top _ _
  have hDA_B : DA B = ∫ y in B, l12 DA y ∂DA.variation := l20 DA hB_meas
  have hconst_int : ∫ _y in B, l12 DA x ∂DA.variation = (DA.variation.real B) • l12 DA x := setIntegral_const _
  have hsub_eq : DA B - (DA.variation.real B) • l12 DA x = ∫ y in B, (l12 DA y - l12 DA x) ∂DA.variation := by
    rw [hDA_B, ← hconst_int, integral_sub (l19 DA).integrableOn (integrableOn_const hB_fin)]
  have havg_eq : ∫ y in B, ‖l12 DA y - l12 DA x‖ ∂DA.variation = DA.variation.real B * ⨍ y in B, ‖l12 DA y - l12 DA x‖ ∂DA.variation := by
    rw [setAverage_eq, smul_eq_mul]
    have hpos_real : 0 < DA.variation.real B := toReal_pos hpos_r.ne' hB_fin
    field_simp [hpos_real.ne']
  have hnorm_sub : ‖DA B - (DA.variation.real B) • l12 DA x‖ ≤ (1 / 2) * DA.variation.real B := by
    rw [hsub_eq]
    calc ‖∫ y in B, (l12 DA y - l12 DA x) ∂DA.variation‖
        ≤ ∫ y in B, ‖l12 DA y - l12 DA x‖ ∂DA.variation := norm_integral_le_integral_norm _
      _ = DA.variation.real B * ⨍ y in B, ‖l12 DA y - l12 DA x‖ ∂DA.variation := havg_eq
      _ ≤ DA.variation.real B * (1 / 2) := mul_le_mul_of_nonneg_left havg_r.le toReal_nonneg
      _ = (1 / 2) * DA.variation.real B := mul_comm _ _
  have htri : DA.variation.real B ≤ ‖DA B‖ + ‖DA B - (DA.variation.real B) • l12 DA x‖ := by
    have h1 : (DA.variation.real B) • l12 DA x = DA B - (DA B - (DA.variation.real B) • l12 DA x) := by abel
    have h2 : ‖(DA.variation.real B) • l12 DA x‖ = DA.variation.real B := by
      rw [norm_smul, norm_eq_abs, abs_of_nonneg (show 0 ≤ DA.variation.real B from toReal_nonneg), hnorm1, mul_one]
    calc DA.variation.real B = ‖(DA.variation.real B) • l12 DA x‖ := h2.symm
      _ = ‖DA B - (DA B - (DA.variation.real B) • l12 DA x)‖ := congrArg norm h1
      _ ≤ ‖DA B‖ + ‖DA B - (DA.variation.real B) • l12 DA x‖ := norm_sub_le _ _
  linarith
lemma l133 {A : Set (Space n)}
    {DA : VectorMeasure (Space n) (Space n)} (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    {x : Space n} (hx : x ∈ l129 A DA) {r : ℝ} (hr : 0 < r) :
    0 < volume (A ∩ ball x r) ∧ 0 < volume (Aᶜ ∩ ball x r) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  have hDA_pos : 0 < DA.variation (ball x r) := by
    have hpos_ev := hx.2.1
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
    obtain ⟨δ, hδ, hδ_prop⟩ := hpos_ev
    let s := min (δ / 2) (r / 2)
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_dist : dist s 0 < δ := by
      rw [dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hpos_s := hδ_prop hs_dist hs_pos
    exact lt_of_lt_of_le hpos_s (measure_mono (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))))
  have haux : ∀ (E : Set (Space n)) (DE : VectorMeasure (Space n) (Space n)), MeasurableSet E → HasFiniteWeakDerivative (E.indicator (fun _ => (1 : ℝ))) DE → 0 < DE.variation (ball x r) → 0 < volume (E ∩ ball x r) := by
    intro E DE hE hDE hDE_pos
    by_contra hnot
    have hvol0 : volume (E ∩ ball x r) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
    have hloc : LocallyIntegrable (E.indicator (fun _ => (1 : ℝ))) volume := by
      intro z
      refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (measurable_const.indicator hE).aestronglyMeasurable.restrict (of_forall fun w => by by_cases hw : w ∈ E <;> simp [hw])
    have hbv0 : bvVar (E.indicator (fun _ => (1 : ℝ))) (ball x r) = 0 := by
      unfold bvVar
      refine le_antisymm (iSup_le fun ψ => iSup_le fun _ => iSup_le fun _ =>
        iSup_le fun hts => iSup_le fun _ => ?_) bot_le
      have hzero_ae : (fun y => E.indicator (fun _ => (1 : ℝ)) y * l24 ψ y) =ᵐ[volume]
          fun _ => (0 : ℝ) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun y hy => ?_) hvol0
        simp only [mem_ofPred_eq] at hy
        have hyE : y ∈ E := by
          by_contra hnotE; exact hy (by rw [indicator_of_notMem hnotE, zero_mul])
        have hyB : y ∈ ball x r := by
          by_contra hnotB
          have hnot_ts : y ∉ tsupport (l24 ψ) := fun h => hnotB (hts (l29 h))
          exact hy (by rw [image_eq_zero_of_notMem_tsupport hnot_ts, mul_zero])
        exact ⟨hyE, hyB⟩
      rw [integral_congr_ae hzero_ae, integral_zero, neg_zero, ofReal_zero]
    rw [← l34 hloc hDE isOpen_ball, hbv0] at hDE_pos
    exact lt_irrefl 0 hDE_pos
  refine ⟨haux A DA hA_meas hDA hDA_pos, ?_⟩
  have hcompl := l127 hA_meas hDA
  have hpos_neg : 0 < (-DA).variation (ball x r) := by
    rwa [variation_neg]
  exact haux Aᶜ (-DA) hA_meas.compl hcompl hpos_neg
theorem l134 (hn : 0 < n) {A : Set (Space n)}
    {DA : VectorMeasure (Space n) (Space n)} (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    {x : Space n} (hx : x ∈ l129 A DA) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, 0 < r → r < R₀ → DA.variation.real (closedBall x r) ≤ (8 * (2 : ℝ) ^ n * volume.real (ball (0 : Space n) 1)) * r ^ (n - 1) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  obtain ⟨R₁, hR₁, hR₁_prop⟩ := l132 hDA hx
  let V : ℝ → ℝ := fun r => volume.real (A ∩ ball x r)
  have hV_mono : Monotone V := fun r₁ r₂ hr =>
    measureReal_mono (inter_subset_inter_right A (ball_subset_ball hr)) (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  refine ⟨R₁ / 2, by positivity, fun r hr hrlt => ?_⟩
  have hae : ∀ᵐ R ∂volume.restrict (Ioo r (2 * r)), ofReal (DA.variation.real (closedBall x r)) ≤ ofReal (8 * deriv V R) := by
    have hdiff : ∀ᵐ R ∂volume.restrict (Ioo r (2 * r)), DifferentiableAt ℝ V R := ae_restrict_of_ae hV_mono.ae_differentiableAt
    have hsph : ∀ᵐ R ∂volume.restrict (Ioo r (2 * r)), DA.variation (sphere x R) = 0 := ae_restrict_of_ae (l131 DA.variation x)
    filter_upwards [hdiff, hsph, ae_restrict_mem measurableSet_Ioo] with R hRdiff hRsph hRIoo
    have hR_pos : 0 < R := lt_trans hr hRIoo.1
    have hR_lt : R < R₁ := lt_trans hRIoo.2 (by linarith)
    have hdisj : Disjoint (ball x R) (sphere x R) := disjoint_left.mpr fun y hy1 hy2 => by
        rw [mem_ball] at hy1; rw [mem_sphere] at hy2; linarith
    have hball_eq_closed : DA.variation (ball x R) = DA.variation (closedBall x R) := by
      have hunion : closedBall x R = ball x R ∪ sphere x R := (ball_union_sphere).symm
      rw [hunion, measure_union hdisj isClosed_sphere.measurableSet, hRsph, add_zero]
    have hDA_eq_closed : DA (ball x R) = DA (closedBall x R) := by
      have hunion : closedBall x R = ball x R ∪ sphere x R := (ball_union_sphere).symm
      rw [hunion, DA.of_union hdisj isOpen_ball.measurableSet isClosed_sphere.measurableSet]
      have h0 : DA (sphere x R) = 0 := by
        rw [l20 DA isClosed_sphere.measurableSet, restrict_eq_zero.mpr hRsph, integral_zero_measure]
      rw [h0, add_zero]
    have h1 := (hR₁_prop R hR_pos hR_lt).2
    have h2 := (l128 hA_meas hDA x hR_pos hRdiff).1
    have h3 : DA.variation.real (closedBall x r) ≤ DA.variation.real (closedBall x R) := measureReal_mono (closedBall_subset_closedBall hRIoo.1.le) (measure_ne_top _ _)
    rw [← hDA_eq_closed] at h1
    exact ofReal_le_ofReal (by linarith)
  have hint := calc
    ofReal (DA.variation.real (closedBall x r)) * ofReal r = ∫⁻ _R in Ioo r (2 * r), ofReal (DA.variation.real (closedBall x r)) := by
          rw [lintegral_const, restrict_apply_univ, volume_Ioo]
          have : 2 * r - r = r := by ring
          rw [this]
      _ ≤ ∫⁻ R in Ioo r (2 * r), ofReal (8 * deriv V R) := lintegral_mono_ae hae
      _ = ofReal 8 * ∫⁻ R in Ioo r (2 * r), ofReal (deriv V R) := by
          simp_rw [ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
          rw [lintegral_const_mul' _ _ ofReal_ne_top]
      _ ≤ ofReal 8 * ofReal (V (2 * r) - V r) := mul_le_mul' le_rfl (l117 hV_mono (by linarith))
      _ = ofReal (8 * (V (2 * r) - V r)) := (ofReal_mul (by norm_num)).symm
  rw [← ofReal_mul (by dsimp only [Measure.real]; exact toReal_nonneg)] at hint
  have hV_nonneg : 0 ≤ V (2 * r) - V r := sub_nonneg.mpr (hV_mono (by linarith))
  have hreal := (ofReal_le_ofReal_iff (by positivity : 0 ≤ 8 * (V (2 * r) - V r))).mp hint
  have hV2r : V (2 * r) ≤ (2 * r) ^ n * volume.real (ball (0 : Space n) 1) := by
    have h1 : V (2 * r) ≤ volume.real (ball x (2 * r)) := measureReal_mono inter_subset_right measure_ball_lt_top.ne
    rwa [l120 x (by positivity)] at h1
  have hVr_nn : 0 ≤ V r := toReal_nonneg
  have hpow : (2 * r) ^ n = (2 : ℝ) ^ n * r ^ (n - 1) * r := by
    rw [mul_pow]
    have hns : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    have hrn : r ^ n = r ^ (n - 1) * r := by conv_lhs => rw [hns, pow_succ]
    rw [hrn]; ring
  have hmul : DA.variation.real (closedBall x r) * r ≤ (8 * (2 : ℝ) ^ n * volume.real (ball (0 : Space n) 1) * r ^ (n - 1)) * r := by
    have hbound : 8 * (V (2 * r) - V r) ≤ 8 * ((2 * r) ^ n * volume.real (ball (0 : Space n) 1)) := by
      linarith
    calc DA.variation.real (closedBall x r) * r ≤ 8 * (V (2 * r) - V r) := hreal
      _ ≤ 8 * ((2 * r) ^ n * volume.real (ball (0 : Space n) 1)) := hbound
      _ = (8 * (2 : ℝ) ^ n * volume.real (ball (0 : Space n) 1) * r ^ (n - 1)) * r := by
          rw [hpow]; ring
  exact le_of_mul_le_mul_right hmul hr
theorem l135 (hn : 0 < n) {A : Set (Space n)}
    {DA : VectorMeasure (Space n) (Space n)} (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    {x : Space n} (hx : x ∈ l129 A DA) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, 0 < r → r < R₀ → ((1 / (24 * (n : ℝ))) ^ n) * r ^ n ≤ volume.real (A ∩ ball x r) ∧ ((1 / (24 * (n : ℝ))) ^ n) * r ^ n ≤ volume.real (Aᶜ ∩ ball x r) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  obtain ⟨R₀, hR₀, hR₀_prop⟩ := l132 hDA hx
  have hside : ∀ (E : Set (Space n)) (DE : VectorMeasure (Space n) (Space n)), MeasurableSet E → HasFiniteWeakDerivative (E.indicator (fun _ => (1 : ℝ))) DE → DE.variation = DA.variation → (∀ s, ‖DE s‖ = ‖DA s‖) → (∀ r : ℝ, 0 < r → 0 < volume (E ∩ ball x r)) → ∀ r : ℝ, 0 < r → r < R₀ → ((1 / (24 * (n : ℝ))) ^ n) * r ^ n ≤ volume.real (E ∩ ball x r) := by
    intro E DE hE hDE hvar_eq hnorm_eq hvol_pos r hr hrlt
    let V : ℝ → ℝ := fun t => volume.real (E ∩ ball x t)
    let W : ℝ → ℝ := fun t => (V t) ^ ((1 : ℝ) / (n : ℝ))
    have hV_mono : Monotone V := fun r₁ r₂ hle =>
      measureReal_mono (inter_subset_inter_right E (ball_subset_ball hle)) (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
    have hW_mono : Monotone W := fun r₁ r₂ hle =>
      rpow_le_rpow toReal_nonneg (hV_mono hle) (by positivity)
    have hae : ∀ᵐ R ∂volume.restrict (Ioo (r / 2) r), ofReal (1 / (12 * (n : ℝ))) ≤ ofReal (deriv W R) := by
      have hdiff : ∀ᵐ R ∂volume.restrict (Ioo (r / 2) r), DifferentiableAt ℝ V R := ae_restrict_of_ae hV_mono.ae_differentiableAt
      have hsph : ∀ᵐ R ∂volume.restrict (Ioo (r / 2) r), DA.variation (sphere x R) = 0 := ae_restrict_of_ae (l131 DA.variation x)
      filter_upwards [hdiff, hsph, ae_restrict_mem measurableSet_Ioo] with R hRdiff hRsph hRIoo
      have hR_pos : 0 < R := lt_trans (by positivity) hRIoo.1
      have hR_lt : R < R₀ := lt_trans hRIoo.2 hrlt
      have hVR_pos : 0 < V R := toReal_pos (hvol_pos R hR_pos).ne'
          (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
      have hdisj : Disjoint (ball x R) (sphere x R) := disjoint_left.mpr fun y hy1 hy2 => by
          rw [mem_ball] at hy1; rw [mem_sphere] at hy2; linarith
      have hball_eq_closed : DA.variation (ball x R) = DA.variation (closedBall x R) := by
        have hunion : closedBall x R = ball x R ∪ sphere x R := (ball_union_sphere).symm
        rw [hunion, measure_union hdisj isClosed_sphere.measurableSet, hRsph, add_zero]
      have hDA_eq_closed : DA (ball x R) = DA (closedBall x R) := by
        have hunion : closedBall x R = ball x R ∪ sphere x R := (ball_union_sphere).symm
        rw [hunion, DA.of_union hdisj isOpen_ball.measurableSet isClosed_sphere.measurableSet]
        have h0 : DA (sphere x R) = 0 := by
          rw [l20 DA isClosed_sphere.measurableSet, restrict_eq_zero.mpr hRsph, integral_zero_measure]
        rw [h0, add_zero]
      have hribp := l128 hE hDE x hR_pos hRdiff
      have h1 : DE.variation.real (ball x R) ≤ 8 * deriv V R := by
        have h2 := (hR₀_prop R hR_pos hR_lt).2
        have h3 := hribp.1
        rw [hnorm_eq (ball x R), hDA_eq_closed] at h3
        have h4 : DE.variation.real (ball x R) = DA.variation.real (closedBall x R) := by
          dsimp only [Measure.real]; rw [hvar_eq, hball_eq_closed]
        linarith
      have hbv_fin : bvVar ((E ∩ ball x R).indicator (fun _ => (1 : ℝ))) univ < ⊤ := by
        refine lt_of_le_of_lt hribp.2 ?_
        have : IsFiniteMeasure DE.variation := hDE.1
        exact add_lt_top.mpr ⟨measure_lt_top _ _, ofReal_lt_top⟩
      have hiso := l111 hn (hE.inter isOpen_ball.measurableSet) (isBounded_ball.subset inter_subset_right) (hvol_pos R hR_pos) hbv_fin
      have hbv_toReal : (bvVar ((E ∩ ball x R).indicator (fun _ => (1 : ℝ))) univ).toReal ≤ 12 * deriv V R := by
        have : IsFiniteMeasure DE.variation := hDE.1
        have h2 := toReal_mono (add_ne_top.mpr ⟨measure_ne_top _ _, ofReal_ne_top⟩) hribp.2
        have hdV_nn : 0 ≤ deriv V R := by
          have h0 : 0 ≤ DE.variation.real (ball x R) := toReal_nonneg
          linarith
        rw [toReal_add (measure_ne_top _ _) ofReal_ne_top, toReal_ofReal (by positivity)] at h2
        change _ ≤ DE.variation.real (ball x R) + 4 * deriv V R at h2
        linarith
      have hiso2 : (V R) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤ 12 * deriv V R := hiso.trans hbv_toReal
      have hW_deriv : HasDerivAt W (((1 : ℝ) / (n : ℝ)) * (V R) ^ ((1 : ℝ) / (n : ℝ) - 1) * deriv V R) R := by
        have hrpow := Real.hasDerivAt_rpow_const (x := V R) (p := (1 : ℝ) / (n : ℝ)) (Or.inl hVR_pos.ne')
        exact hrpow.comp R hRdiff.hasDerivAt
      rw [hW_deriv.deriv]
      refine ofReal_le_ofReal ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr hn
      have hfactor_pos : 0 < ((1 : ℝ) / (n : ℝ)) * (V R) ^ ((1 : ℝ) / (n : ℝ) - 1) := mul_pos (by positivity) (rpow_pos_of_pos hVR_pos _)
      have hmul := mul_le_mul_of_nonneg_left hiso2 hfactor_pos.le
      have hcancel : ((1 : ℝ) / (n : ℝ)) * (V R) ^ ((1 : ℝ) / (n : ℝ) - 1) * (V R) ^ (((n : ℝ) - 1) / (n : ℝ)) = 1 / (n : ℝ) := by
        rw [mul_assoc, ← rpow_add hVR_pos]
        have hexp : (1 : ℝ) / (n : ℝ) - 1 + ((n : ℝ) - 1) / (n : ℝ) = 0 := by
          field_simp [hn_pos.ne']; ring
        rw [hexp, rpow_zero, mul_one]
      rw [hcancel] at hmul
      have h12 : (1 : ℝ) / (12 * (n : ℝ)) = (1 / (n : ℝ)) / 12 := by ring
      rw [h12, div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
      linarith
    have hint := calc
      ofReal (1 / (12 * (n : ℝ))) * ofReal (r / 2) = ∫⁻ _R in Ioo (r / 2) r, ofReal (1 / (12 * (n : ℝ))) := by
            rw [lintegral_const, restrict_apply_univ, volume_Ioo]
            have : r - r / 2 = r / 2 := by ring
            rw [this]
        _ ≤ ∫⁻ R in Ioo (r / 2) r, ofReal (deriv W R) := lintegral_mono_ae hae
        _ ≤ ofReal (W r - W (r / 2)) := l117 hW_mono (by linarith)
    rw [← ofReal_mul (by positivity)] at hint
    have hW_diff_nn : 0 ≤ W r - W (r / 2) := sub_nonneg.mpr (hW_mono (by linarith))
    have hreal := (ofReal_le_ofReal_iff hW_diff_nn).mp hint
    have hW_half_nn : 0 ≤ W (r / 2) := rpow_nonneg toReal_nonneg _
    have hmul_eq : 1 / (12 * (n : ℝ)) * (r / 2) = 1 / (24 * (n : ℝ)) * r := by ring
    have hWr_ge : (1 / (24 * (n : ℝ))) * r ≤ W r := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hWr_ge n
    rw [mul_pow] at hpow
    have hWr_pow : (W r) ^ n = V r := by
      dsimp only [W, V, Measure.real]
      rw [← rpow_natCast, ← rpow_mul toReal_nonneg]
      have hne : (n : ℝ) ≠ 0 := cast_ne_zero.mpr hn.ne'
      rw [one_div, inv_mul_cancel₀ hne, rpow_one]
    rwa [hWr_pow] at hpow
  refine ⟨R₀, hR₀, fun r hr hrlt => ⟨?_, ?_⟩⟩
  · exact hside A DA hA_meas hDA rfl (fun _ => rfl) (fun t ht => (l133 hA_meas hDA hx ht).1) r hr hrlt
  · exact hside Aᶜ (-DA) hA_meas.compl (l127 hA_meas hDA) (variation_neg DA) (fun s => by simp) (fun t ht => (l133 hA_meas hDA hx ht).2) r hr hrlt
lemma l136 {A : Set (Space n)} {DA : VectorMeasure (Space n) (Space n)}
    (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    (x : Space n) {r : ℝ} (hr : 0 < r) :
    let Tinv : Space n → Space n := fun y => r⁻¹ • (y - x)
    let Dr : VectorMeasure (Space n) (Space n) := (r ^ (1 - (n : ℝ))) • DA.map Tinv
    HasFiniteWeakDerivative (fun z => A.indicator (fun _ => (1 : ℝ)) (x + r • z)) Dr ∧
    Dr.variation (ball (0 : Space n) 1) ≤ ofReal (r ^ (1 - (n : ℝ))) * DA.variation (ball x r) ∧
    ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∫ z, A.indicator (fun _ => (1 : ℝ)) (x + r • z) • gradient φ z = -(r ^ (1 - (n : ℝ)) • ∫ y, φ (Tinv y) • l12 DA y ∂DA.variation) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  let T : Space n → Space n := fun z => x + r • z
  let Tinv : Space n → Space n := fun y => r⁻¹ • (y - x)
  let c : ℝ := r ^ (1 - (n : ℝ))
  have hc_pos : 0 < c := rpow_pos_of_pos hr _
  let Dr : VectorMeasure (Space n) (Space n) := c • DA.map Tinv
  have hT_meas : Measurable T := measurable_const.add (measurable_id.const_smul r)
  have hTinv_meas : Measurable Tinv := (measurable_id.sub measurable_const).const_smul r⁻¹
  have hTinv_T : ∀ z, Tinv (T z) = z := fun z => by
    dsimp only [T, Tinv]; rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hT_Tinv : ∀ y, T (Tinv y) = y := fun y => by
    dsimp only [T, Tinv]; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hvar_map_le : (DA.map Tinv).variation ≤ Measure.map Tinv DA.variation := variation_map_le
  have hfin_map : IsFiniteMeasure (DA.map Tinv).variation := isFiniteMeasure_of_le (Measure.map Tinv DA.variation) hvar_map_le
  have hfin_Dr : IsFiniteMeasure Dr.variation := by
    change IsFiniteMeasure (c • DA.map Tinv).variation
    rw [variation_smul]
    infer_instance
  have hvar_ball : Dr.variation (ball (0 : Space n) 1) ≤ ofReal c * DA.variation (ball x r) := by
    change (c • DA.map Tinv).variation (ball (0 : Space n) 1) ≤ _
    rw [variation_smul, Measure.smul_apply, smul_def, smul_eq_mul]
    have hcoe : (‖c‖₊ : ℝ≥0∞) = ofReal c := by
      rw [ofReal_eq_coe_nnreal hc_pos.le]
      congr 1; ext; exact abs_of_pos hc_pos
    rw [hcoe]
    refine mul_le_mul' le_rfl ?_
    refine (hvar_map_le (ball (0 : Space n) 1)).trans ?_
    rw [map_apply hTinv_meas isOpen_ball.measurableSet]
    have hpre : Tinv ⁻¹' ball (0 : Space n) 1 = ball x r := by
      ext y
      simp only [mem_preimage, mem_ball, dist_zero_right, Tinv, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      rw [dist_eq_norm, inv_mul_lt_iff₀ hr, mul_one]
    rw [hpre]
  have hibp_core : ∀ φ : Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∫ z, A.indicator (fun _ => (1 : ℝ)) (x + r • z) • gradient φ z = -(c • ∫ y, φ (Tinv y) • l12 DA y ∂DA.variation) := by
    intro φ hφ hcs
    let ψ : Space n → ℝ := fun y => φ (Tinv y)
    have hTinv_sm : ContDiff ℝ (⊤ : ℕ∞) Tinv := (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space n => r⁻¹)).smul (contDiff_id.sub contDiff_const)
    have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp hTinv_sm
    have hψ_cs : HasCompactSupport ψ := by
      refine HasCompactSupport.of_support_subset_isCompact (hcs.image ((continuous_const (y := x)).add (continuous_id.const_smul r))) fun y hy => ?_
      refine ⟨Tinv y, ?_, show x + r • Tinv y = y from hT_Tinv y⟩
      exact subset_tsupport φ hy
    have hgrad_ψ : ∀ y, gradient ψ y = r⁻¹ • gradient φ (Tinv y) := fun y => by
      have hd_Tinv : HasFDerivAt Tinv (r⁻¹ • ContinuousLinearMap.id ℝ (Space n)) y := by
        have h1 : HasFDerivAt (fun w : Space n => w - x) (ContinuousLinearMap.id ℝ (Space n) - (0 : Space n →L[ℝ] Space n)) y := (hasFDerivAt_id y).sub (hasFDerivAt_const x y)
        rw [sub_zero] at h1
        exact h1.const_smul r⁻¹
      have hd_φ : HasFDerivAt φ (fderiv ℝ φ (Tinv y)) (Tinv y) := ((hφ.of_le (by simp)).differentiable one_ne_zero (Tinv y)).hasFDerivAt
      have hcomp := hd_φ.comp y hd_Tinv
      ext i
      have h1 : (gradient ψ y) i = fderiv ℝ ψ y (single i 1) := by
        have hin : inner ℝ (gradient ψ y) (single i 1) = fderiv ℝ ψ y (single i 1) := inner_gradient_left
        rw [← hin, EuclideanSpace.inner_single_right]; simp
      have h2 : (gradient φ (Tinv y)) i = fderiv ℝ φ (Tinv y) (single i 1) := by
        have hin : inner ℝ (gradient φ (Tinv y)) (single i 1) = fderiv ℝ φ (Tinv y) (single i 1) := inner_gradient_left
        rw [← hin, EuclideanSpace.inner_single_right]; simp
      rw [h1]
      change (fderiv ℝ (φ ∘ Tinv) y) (single i 1) = (r⁻¹ • gradient φ (Tinv y)) i
      rw [hcomp.fderiv, PiLp.smul_apply, smul_eq_mul, h2]
      simp [smul_apply, smul_eq_mul]
    have hweak := hDA.2 ψ hψ_sm hψ_cs
    have hψ_int : Integrable ψ DA.variation := hψ_sm.continuous.integrable_of_hasCompactSupport hψ_cs
    rw [l23 DA hψ_int] at hweak
    have hgrad_c : Continuous (gradient φ) := (toDual ℝ (Space n)).symm.continuous.comp ((hφ.of_le (by simp)).continuous_fderiv one_ne_zero)
    have hchange : ∫ y, A.indicator (fun _ => (1 : ℝ)) y • gradient φ (Tinv y) = (r ^ n) • ∫ z, A.indicator (fun _ => (1 : ℝ)) (x + r • z) • gradient φ z := by
      have hsmul_vol : Measure.map T volume = ofReal ((r ^ n)⁻¹) • volume := l118 x hr
      have hmap' : ∫ y, A.indicator (fun _ => (1 : ℝ)) y • gradient φ (Tinv y) ∂(Measure.map T volume) = ∫ z, A.indicator (fun _ => (1 : ℝ)) (x + r • z) • gradient φ z := by
        have haesm : AEStronglyMeasurable (fun y => A.indicator (fun _ => (1 : ℝ)) y • gradient φ (Tinv y)) (Measure.map T volume) := (((measurable_const : Measurable fun _ : Space n => (1 : ℝ)).indicator hA_meas).aestronglyMeasurable).smul (hgrad_c.comp ((continuous_id.sub continuous_const).const_smul r⁻¹)).aestronglyMeasurable
        rw [integral_map hT_meas.aemeasurable haesm]
        refine integral_congr_ae (of_forall fun z => ?_)
        simp only [T, hTinv_T]
      rw [hsmul_vol, integral_smul_measure, toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le n))] at hmap'
      rw [← hmap', smul_smul, mul_inv_cancel₀ (pow_pos hr n).ne', one_smul]
    have hstep : ∫ y, A.indicator (fun _ => (1 : ℝ)) y • gradient ψ y = r⁻¹ • ∫ y, A.indicator (fun _ => (1 : ℝ)) y • gradient φ (Tinv y) := by
      rw [← integral_smul]
      refine integral_congr_ae (of_forall fun y => ?_)
      dsimp only
      rw [hgrad_ψ y, smul_comm]
    rw [hstep, hchange, smul_smul] at hweak
    have hc_mul : c * (r⁻¹ * r ^ n) = 1 := by
      dsimp only [c]
      rw [rpow_sub hr, rpow_one, rpow_natCast]
      field_simp [hr.ne', (pow_pos hr n).ne']
    have hres := congrArg (fun v => c • v) hweak
    simp only [smul_smul, hc_mul, one_smul, smul_neg] at hres
    exact hres
  refine ⟨⟨hfin_Dr, fun φ hφ hcs => ?_⟩, hvar_ball, hibp_core⟩
  rw [hibp_core φ hφ hcs]
  congr 1
  have hφ_int_map : Integrable φ (DA.map Tinv).variation := hφ.continuous.integrable_of_hasCompactSupport hcs
  have hφ_int_DA : Integrable (φ ∘ Tinv) DA.variation := (hφ.continuous.comp ((continuous_id.sub continuous_const).const_smul r⁻¹)).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (hcs.image ((continuous_const (y := x)).add (continuous_id.const_smul r))) fun y hy =>
        ⟨Tinv y, subset_tsupport φ hy, show x + r • Tinv y = y from hT_Tinv y⟩)
  change c • ∫ y, φ (Tinv y) • l12 DA y ∂DA.variation = (c • DA.map Tinv).integral φ (lsmul ℝ ℝ)
  rw [l126 hc_pos.ne' hφ_int_map]
  congr 1
  change ∫ y, (φ ∘ Tinv) y • l12 DA y ∂DA.variation = _
  rw [← l23 DA hφ_int_DA]
  have haesm : AEStronglyMeasurable φ (Measure.map Tinv DA.variation) := hφ.continuous.aestronglyMeasurable
  exact (VectorMeasure.integral_map hTinv_meas haesm hφ_int_DA).symm
lemma l137 {g0 : Space n → ℝ} (hg0 : Integrable g0 volume) (ε : ℝ) (hε : 0 < ε) (z w : Space n) : inner ℝ (gradient (l37 ε hε g0) z) w = -(∫ y, g0 y * inner ℝ (gradient (fun u => l36 ε hε (z - u)) y) w) := by
  let ρ := l36 (n := n) ε hε
  have hρ_sm : ContDiff ℝ (⊤ : ℕ∞) ρ := l40 ε hε
  have hρ_c1 : ContDiff ℝ (1 : WithTop ℕ∞) ρ := hρ_sm.of_le (by simp)
  have hρ_cs : HasCompactSupport ρ := l41 ε hε
  have hfd := hρ_cs.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ_c1 hg0.locallyIntegrable z
  have h1 : inner ℝ (gradient (l37 ε hε g0) z) w = fderiv ℝ (l37 ε hε g0) z w := inner_gradient_left
  rw [h1]
  change fderiv ℝ (convolution ρ g0 (lsmul ℝ ℝ) volume) z w = _
  rw [hfd.fderiv]
  let Lev : (Space n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have hint_conv : Integrable (fun y => precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (g0 (z - y))) volume := by
    have hcont_df : Continuous (fderiv ℝ ρ) := hρ_c1.continuous_fderiv one_ne_zero
    have hcs_df : HasCompactSupport (fderiv ℝ ρ) := by
      refine HasCompactSupport.of_support_subset_isCompact hρ_cs fun y hy => ?_
      by_contra hnot
      have hev : ρ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with u hu
        exact image_eq_zero_of_notMem_tsupport hu
      exact hy (by rw [hev.fderiv_eq]; ext v; rw [fderiv_const_apply])
    have hloc_sub : LocallyIntegrable (fun y => g0 (z - y)) volume := by
      have hmp : MeasurePreserving (fun u : Space n => z - u) volume volume := measurePreserving_sub_left volume z
      exact ((hmp.integrable_comp_emb (Homeomorph.subLeft z).measurableEmbedding).mpr hg0).locallyIntegrable
    exact (l27 hloc_sub hcont_df hcs_df).congr (of_forall fun y => by ext v; simp [precompL, mul_comm])
  have hcomm := Lev.integral_comp_comm hint_conv
  change Lev (∫ y, precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (g0 (z - y))) = _
  rw [← hcomm]
  have hsub := integral_sub_left_eq_self (fun y => g0 (z - y) * fderiv ℝ ρ y w) volume z
  have hrew : (fun y => Lev (precompL (Space n) (lsmul ℝ ℝ) (fderiv ℝ ρ y) (g0 (z - y)))) = fun y => g0 (z - y) * fderiv ℝ ρ y w := by
    funext y; simp [Lev, precompL, mul_comm]
  rw [hrew, ← hsub, ← integral_neg]
  refine integral_congr_ae (of_forall fun y => ?_)
  dsimp only
  have hneg_grad : inner ℝ (gradient (fun u => ρ (z - u)) y) w = -(fderiv ℝ ρ (z - y) w) := by
    rw [inner_gradient_left]
    have hd1 : HasFDerivAt ρ (fderiv ℝ ρ (z - y)) (z - y) := (hρ_c1.differentiable one_ne_zero (z - y)).hasFDerivAt
    have hd2 : HasFDerivAt (fun u : Space n => z - u) ((0 : Space n →L[ℝ] Space n) - ContinuousLinearMap.id ℝ (Space n)) y := (hasFDerivAt_const z y).sub (hasFDerivAt_id y)
    rw [zero_sub] at hd2
    have hcomp := hd1.comp y hd2
    change fderiv ℝ (ρ ∘ fun u => z - u) y w = -(fderiv ℝ ρ (z - y) w)
    rw [hcomp.fderiv]
    simp
  rw [hneg_grad, mul_neg, neg_neg, sub_sub_cancel]
lemma l138 {ν : Space n} (hν : ‖ν‖ = 1) {g : Space n → ℝ} (hg_meas : Measurable g) (hg_01 : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) 1), g z = 0 ∨ g z = 1) (horth : ∀ (φ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : Space n) 1 → ∀ v : Space n, inner ℝ v ν = 0 → ∫ z, g z * inner ℝ (gradient φ z) v = 0) (hmono : ∀ (φ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ ball (0 : Space n) 1 → (∀ z, 0 ≤ φ z) → ∫ z, g z * inner ℝ (gradient φ z) ν ≤ 0) (hpos_balls : ∀ s : ℝ, 0 < s → s < 1 → 0 < ∫ z in ball (0 : Space n) s, g z ∧ 0 < ∫ z in ball (0 : Space n) s, (1 - g z)) : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) 1), g z = {w : Space n | 0 < inner ℝ w ν}.indicator (fun _ => (1 : ℝ)) z := by
  let B := ball (0 : Space n) 1
  have hB_meas : MeasurableSet B := isOpen_ball.measurableSet
  let g0 : Space n → ℝ := B.indicator g
  have hg0_int : Integrable g0 volume := by
    rw [integrable_indicator_iff hB_meas]
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hg_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [hg_01] with z hz
    rcases hz with h0 | h1
    · simp [h0]
    · simp [h1]
  have hmol_mono : ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 → ∀ z₁ ∈ ball (0 : Space n) (1 - ε), ∀ z₂ ∈ ball (0 : Space n) (1 - ε), inner ℝ z₁ ν ≤ inner ℝ z₂ ν → l37 ε hε g0 z₁ ≤ l37 ε hε g0 z₂ := by
    intro ε hε hε1 z₁ hz₁ z₂ hz₂ hin
    let h := l37 ε hε g0
    have hh_sm : ContDiff ℝ (⊤ : ℕ∞) h := l45 ε hε hg0_int.locallyIntegrable
    let γ : ℝ → Space n := fun t => z₁ + t • (z₂ - z₁)
    have hγ_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : Space n) (1 - ε) := by
      intro t ht
      rw [mem_ball, dist_zero_right] at hz₁ hz₂ ⊢
      have heq : γ t = (1 - t) • z₁ + t • z₂ := by
        dsimp only [γ]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      calc ‖(1 - t) • z₁ + t • z₂‖
          ≤ ‖(1 - t) • z₁‖ + ‖t • z₂‖ := norm_add_le _ _
        _ = (1 - t) * ‖z₁‖ + t * ‖z₂‖ := by
            rw [norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
        _ < (1 - t) * (1 - ε) + t * (1 - ε) := by
            by_cases ht0 : t = 0
            · subst ht0; simpa using hz₁
            · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              by_cases ht1 : t = 1
              · subst ht1; simpa using hz₂
              · have h1tpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
                exact add_lt_add (mul_lt_mul_of_pos_left hz₁ h1tpos) (mul_lt_mul_of_pos_left hz₂ htpos)
        _ = 1 - ε := by ring
    have hderiv_nn : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv (h ∘ γ) t := by
      intro t ht
      have hγ_d : HasDerivAt γ (z₂ - z₁) t := by
        have h : HasDerivAt γ ((0 : Space n) + (1 : ℝ) • (z₂ - z₁)) t := (hasDerivAt_const t z₁).add ((hasDerivAt_id t).smul_const (z₂ - z₁))
        rwa [zero_add, one_smul] at h
      have hh_d : HasFDerivAt h (fderiv ℝ h (γ t)) (γ t) := ((hh_sm.of_le (by simp)).differentiable one_ne_zero (γ t)).hasFDerivAt
      have hcomp := hh_d.comp_hasDerivAt t hγ_d
      rw [hcomp.deriv, ← inner_gradient_left]
      let α : ℝ := inner ℝ (z₂ - z₁) ν
      let w : Space n := (z₂ - z₁) - α • ν
      have hα_nn : 0 ≤ α := by dsimp only [α]; rw [inner_sub_left]; linarith
      have hw_orth : inner ℝ w ν = 0 := by
        dsimp only [w, α]
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one, conj_trivial, sub_self]
      have hdecomp : z₂ - z₁ = α • ν + w := by dsimp only [w]; abel
      rw [hdecomp, inner_add_right, inner_smul_right]
      let φ : Space n → ℝ := fun u => l36 ε hε (γ t - u)
      have hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ := (l40 ε hε).comp (contDiff_const.sub contDiff_id)
      have hφ_ts : tsupport φ ⊆ B := by
        have hsub : tsupport φ ⊆ closedBall (γ t) ε := by
          refine closure_minimal (fun u hu => ?_) isClosed_closedBall
          have h1 : γ t - u ∈ Function.support (l36 (n := n) ε hε) := hu
          rw [l43, mem_ball, dist_zero_right] at h1
          rw [mem_closedBall, dist_comm, dist_eq_norm]
          exact h1.le
        refine hsub.trans fun u hu => ?_
        have hγB := hγ_in t ⟨ht.1.le, ht.2.le⟩
        rw [mem_ball, dist_zero_right] at hγB ⊢
        rw [mem_closedBall, dist_eq_norm] at hu
        calc ‖u‖ = ‖(u - γ t) + γ t‖ := by congr 1; abel
          _ ≤ ‖u - γ t‖ + ‖γ t‖ := norm_add_le _ _
          _ < ε + (1 - ε) := add_lt_add_of_le_of_lt hu hγB
          _ = 1 := by ring
      have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1) fun u hu => ball_subset_closedBall (hφ_ts (subset_tsupport φ hu))
      have hgrad_zero_out : ∀ u ∉ B, gradient φ u = 0 := fun u hu => by
        have hnot : u ∉ tsupport φ := fun h => hu (hφ_ts h)
        have hev : φ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        show (toDual ℝ (Space n)).symm (fderiv ℝ φ u) = 0
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
      have hEq_g0 : ∀ v : Space n, ∫ y, g0 y * inner ℝ (gradient φ y) v = ∫ y, g y * inner ℝ (gradient φ y) v := fun v => by
        refine integral_congr_ae (of_forall fun y => ?_)
        by_cases hy : y ∈ B
        · simp [g0, indicator_of_mem hy]
        · dsimp only; rw [hgrad_zero_out y hy, inner_zero_left, mul_zero, mul_zero]
      have hdir_ν : 0 ≤ inner ℝ (gradient h (γ t)) ν := by
        rw [l137 hg0_int ε hε (γ t) ν, hEq_g0 ν, neg_nonneg]
        exact hmono φ hφ_sm hφ_cs hφ_ts fun u => l38 ε hε _
      have hdir_w : inner ℝ (gradient h (γ t)) w = 0 := by
        rw [l137 hg0_int ε hε (γ t) w, hEq_g0 w, horth φ hφ_sm hφ_cs hφ_ts w hw_orth, neg_zero]
      rw [hdir_w, add_zero]
      exact mul_nonneg hα_nn hdir_ν
    have hcont : ContinuousOn (h ∘ γ) (Icc (0 : ℝ) 1) := (hh_sm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hdiff_on : DifferentiableOn ℝ (h ∘ γ) (interior (Icc (0 : ℝ) 1)) := fun t _ =>
      (((hh_sm.of_le (by simp)).differentiable one_ne_zero (γ t)).comp t ((differentiableAt_const z₁).add ((differentiableAt_id).smul_const (z₂ - z₁)))).differentiableWithinAt
    have hmon := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hcont hdiff_on (by rw [interior_Icc]; exact hderiv_nn)
    have h01 := hmon (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simpa [γ] using h01
  obtain ⟨φ, hφ_mono, hae_mol⟩ := l53 hg0_int
  let ε : ℕ → ℝ := fun j => 1 / ((φ j : ℝ) + 1)
  have hε_pos : ∀ j, 0 < ε j := fun j => by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    exact h1.congr fun j => by dsimp only [ε]; rw [one_div]
  let S : Set (Space n) := { z ∈ B | (g z = 0 ∨ g z = 1) ∧ Tendsto (fun j => l37 (ε j) (hε_pos j) g0 z) atTop (𝓝 (g z)) }
  have hS_ae : ∀ᵐ z ∂volume.restrict B, z ∈ S := by
    filter_upwards [ae_restrict_mem hB_meas, hg_01, ae_restrict_of_ae hae_mol] with z hzB hz01 hzm
    refine ⟨hzB, hz01, ?_⟩
    simpa [g0, indicator_of_mem hzB, ε] using hzm
  have hS_mono : ∀ z₁ ∈ S, ∀ z₂ ∈ S, inner ℝ z₁ ν ≤ inner ℝ z₂ ν → g z₁ ≤ g z₂ := by
    intro z₁ hz₁ z₂ hz₂ hin
    have hnorm1 : ‖z₁‖ < 1 := by simpa [B, mem_ball, dist_zero_right] using hz₁.1
    have hnorm2 : ‖z₂‖ < 1 := by simpa [B, mem_ball, dist_zero_right] using hz₂.1
    have hev : ∀ᶠ j in atTop, l37 (ε j) (hε_pos j) g0 z₁ ≤ l37 (ε j) (hε_pos j) g0 z₂ := by
      have hlt : ∀ᶠ j in atTop, ε j < min (1 - ‖z₁‖) (1 - ‖z₂‖) := hε_lim.eventually (Iio_mem_nhds (lt_min (sub_pos.mpr hnorm1) (sub_pos.mpr hnorm2)))
      filter_upwards [hlt] with j hj
      have hj1 : ε j < 1 - ‖z₁‖ := lt_of_lt_of_le hj (min_le_left _ _)
      have hj2 : ε j < 1 - ‖z₂‖ := lt_of_lt_of_le hj (min_le_right _ _)
      exact hmol_mono (ε j) (hε_pos j) (by linarith [norm_nonneg z₁]) z₁ (by rw [mem_ball, dist_zero_right]; linarith) z₂ (by rw [mem_ball, dist_zero_right]; linarith) hin
    exact le_of_tendsto_of_tendsto hz₁.2.2 hz₂.2.2 hev
  let T₀ : Set ℝ := { t : ℝ | ∃ z ∈ S, g z = 0 ∧ inner ℝ z ν = t }
  have hT₀_ne : T₀.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h1_ae : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) (1 / 2)), 1 - g z = 0 := by
      have hsub : ball (0 : Space n) (1 / 2) ⊆ B := ball_subset_ball (by norm_num)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hS_ae] with z hzS
      rcases hzS.2.1 with h0 | h1
      · exfalso
        have : inner ℝ z ν ∈ T₀ := ⟨z, hzS, h0, rfl⟩
        rw [hemp] at this; exact this
      · linarith
    have hpos := (hpos_balls (1 / 2) (by norm_num) (by norm_num)).2
    rw [integral_congr_ae h1_ae, integral_zero] at hpos
    exact lt_irrefl 0 hpos
  have hT₀_bdd : BddAbove T₀ := by
    refine ⟨1, ?_⟩
    rintro t ⟨z, hzS, _, rfl⟩
    have hnorm : ‖z‖ < 1 := by simpa [B, mem_ball, dist_zero_right] using hzS.1
    calc inner ℝ z ν ≤ ‖z‖ * ‖ν‖ := real_inner_le_norm z ν
      _ = ‖z‖ := by rw [hν, mul_one]
      _ ≤ 1 := hnorm.le
  let c : ℝ := sSup T₀
  have hS_lt : ∀ z ∈ S, inner ℝ z ν < c → g z = 0 := fun z hzS hlt => by
    obtain ⟨t, htT₀, hlt_t⟩ := (lt_csSup_iff hT₀_bdd hT₀_ne).mp hlt
    obtain ⟨z₀, hz₀S, hz₀0, rfl⟩ := htT₀
    have hle := hS_mono z hzS z₀ hz₀S hlt_t.le
    rcases hzS.2.1 with h0 | h1
    · exact h0
    · linarith
  have hS_gt : ∀ z ∈ S, c < inner ℝ z ν → g z = 1 := fun z hzS hgt => by
    rcases hzS.2.1 with h0 | h1
    · exfalso
      have hle : inner ℝ z ν ≤ c := le_csSup hT₀_bdd ⟨z, hzS, h0, rfl⟩
      linarith
    · exact h1
  have hc_zero : c = 0 := by
    rcases lt_trichotomy c 0 with hlt | heq | hgt
    · let s := min (1 / 2 : ℝ) ((-c) / 2)
      have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
      have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hsub : ball (0 : Space n) s ⊆ B := ball_subset_ball hs_lt1.le
      have hzero_ae : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) s), 1 - g z = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hS_ae, ae_restrict_mem isOpen_ball.measurableSet] with z hzS hzBs
        rw [mem_ball, dist_zero_right] at hzBs
        have hgt_c : c < inner ℝ z ν := by
          have h1 : |inner ℝ z ν| ≤ ‖z‖ := by
            simpa [hν] using abs_real_inner_le_norm z ν
          have h2 : -(inner ℝ z ν) ≤ ‖z‖ := (neg_le_abs _).trans h1
          have h3 : s ≤ (-c) / 2 := min_le_right _ _
          linarith
        rw [hS_gt z hzS hgt_c, sub_self]
      have hpos := (hpos_balls s hs_pos hs_lt1).2
      rw [integral_congr_ae hzero_ae, integral_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact heq
    · let s := min (1 / 2 : ℝ) (c / 2)
      have hs_pos : 0 < s := lt_min (by norm_num) (by linarith)
      have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hsub : ball (0 : Space n) s ⊆ B := ball_subset_ball hs_lt1.le
      have hzero_ae : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) s), g z = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hS_ae, ae_restrict_mem isOpen_ball.measurableSet] with z hzS hzBs
        rw [mem_ball, dist_zero_right] at hzBs
        have hlt_c : inner ℝ z ν < c := by
          have h1 : inner ℝ z ν ≤ ‖z‖ := by
            simpa [hν] using real_inner_le_norm z ν
          have h2 : s ≤ c / 2 := min_le_right _ _
          linarith
        exact hS_lt z hzS hlt_c
      have hpos := (hpos_balls s hs_pos hs_lt1).1
      rw [integral_congr_ae hzero_ae, integral_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hhyp : ∀ᵐ z ∂volume.restrict B, inner ℝ z ν ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa [not_not] using l121 hν 0
  filter_upwards [hS_ae, hhyp] with z hzS hne0
  rcases lt_or_gt_of_ne hne0 with hlt | hgt
  · rw [indicator_of_notMem (by simp only [mem_ofPred_eq, not_lt]; exact hlt.le)]
    exact hS_lt z hzS (by rwa [hc_zero])
  · rw [indicator_of_mem (show z ∈ {w : Space n | 0 < inner ℝ w ν} from hgt)]
    exact hS_gt z hzS (by rwa [hc_zero])
theorem l139 (hn : 0 < n) {A : Set (Space n)}
    {DA : VectorMeasure (Space n) (Space n)} (hA_meas : MeasurableSet A)
    (hDA : HasFiniteWeakDerivative (A.indicator (fun _ => (1 : ℝ))) DA)
    {x : Space n} (hx : x ∈ l129 A DA) :
    Tendsto (fun r : ℝ =>
        volume (ball x r ∩ {y | 0 < inner ℝ (y - x) (l12 DA x)} ∩ Aᶜ) / volume (ball x r))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) ∧
    Tendsto (fun r : ℝ =>
        volume (ball x r ∩ {y | inner ℝ (y - x) (l12 DA x) < 0} ∩ A) / volume (ball x r))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  have : IsFiniteMeasure DA.variation := hDA.1
  let ν : Space n := l12 DA x
  have hν : ‖ν‖ = 1 := hx.1
  let Hpos : Set (Space n) := {z : Space n | 0 < inner ℝ z ν}
  have hHpos_meas : MeasurableSet Hpos := measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable
  let err : ℝ → ℝ := fun r =>
    ∫ z in ball (0 : Space n) 1, ‖A.indicator (fun _ => (1 : ℝ)) (x + r • z) - Hpos.indicator (fun _ => (1 : ℝ)) z‖
  obtain ⟨R₁, hR₁, hupper⟩ := l134 hn hA_meas hDA hx
  obtain ⟨R₂, hR₂, hlower⟩ := l135 hn hA_meas hDA hx
  let R₀ := min R₁ R₂
  have hR₀ : 0 < R₀ := lt_min hR₁ hR₂
  let C_n : ℝ := 8 * (2 : ℝ) ^ n * volume.real (ball (0 : Space n) 1)
  have hCn_nn : 0 ≤ C_n := by positivity
  have herr_lim : Tendsto err (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨η, hη_pos, hbad⟩ := hnot
    have hex : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r < min (R₀ / 2) (1 / ((k : ℝ) + 1)) ∧ η ≤ err r := by
      intro k
      obtain ⟨r, hr_pos, hr_lt, hdist⟩ := hbad (min (R₀ / 2) (1 / ((k : ℝ) + 1))) (lt_min (by positivity) (by positivity))
      refine ⟨r, hr_pos, ?_, ?_⟩
      · rwa [dist_eq, sub_zero, abs_of_pos hr_pos] at hr_lt
      · rwa [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hdist
    choose r hr_pos hr_lt hr_bad using hex
    have hr_lim : Tendsto r atTop (𝓝[Ioi (0 : ℝ)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (of_forall hr_pos)
      refine squeeze_zero (fun k => (hr_pos k).le) (fun k => (hr_lt k).le.trans (min_le_right _ _)) ?_
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact h1.congr fun k => by rw [one_div]
    have hr_ltR₀ : ∀ k, r k < R₀ := fun k => by
      have := (hr_lt k).trans_le (min_le_left _ _); linarith
    let fk : ℕ → Space n → ℝ := fun k z => A.indicator (fun _ => (1 : ℝ)) (x + r k • z)
    let Dfk : ℕ → VectorMeasure (Space n) (Space n) := fun k =>
      ((r k) ^ (1 - (n : ℝ))) • DA.map (fun y => (r k)⁻¹ • (y - x))
    have hfk_meas : ∀ k, AEMeasurable (fk k) volume := fun k =>
      ((measurable_const.indicator hA_meas).comp (measurable_const.add (measurable_id.const_smul (r k)))).aemeasurable
    have hfk_bdd : ∀ k z, |fk k z| ≤ 1 := fun k z => by
      dsimp only [fk]; by_cases h : x + r k • z ∈ A <;> simp [h]
    have hfk_wd : ∀ k, HasFiniteWeakDerivative (fk k) (Dfk k) := fun k =>
      (l136 hA_meas hDA x (hr_pos k)).1
    have hfk_var : ∀ k, (Dfk k).variation (ball (0 : Space n) 1) ≤ ofReal C_n := by
      intro k
      refine (l136 hA_meas hDA x (hr_pos k)).2.1.trans ?_
      have h1 := hupper (r k) (hr_pos k) ((hr_ltR₀ k).trans_le (min_le_left _ _))
      have h2 : DA.variation (ball x (r k)) ≤ ofReal (C_n * (r k) ^ (n - 1)) := by
        refine (measure_mono ball_subset_closedBall).trans ?_
        rw [← ofReal_toReal (measure_ne_top _ _)]
        exact ofReal_le_ofReal h1
      refine (mul_le_mul' le_rfl h2).trans ?_
      rw [← ofReal_mul (rpow_nonneg (hr_pos k).le _)]
      refine ofReal_le_ofReal ?_
      have hpow : (r k) ^ (1 - (n : ℝ)) * (r k) ^ (n - 1) = 1 := by
        rw [← rpow_natCast, ← rpow_add (hr_pos k)]
        have hexp : 1 - (n : ℝ) + ((n - 1 : ℕ) : ℝ) = 0 := by
          rw [Nat.cast_sub hn, Nat.cast_one]; ring
        rw [hexp, rpow_zero]
      have : (r k) ^ (1 - (n : ℝ)) * (C_n * (r k) ^ (n - 1)) = C_n := by
        calc (r k) ^ (1 - (n : ℝ)) * (C_n * (r k) ^ (n - 1)) = C_n * ((r k) ^ (1 - (n : ℝ)) * (r k) ^ (n - 1)) := by ring
          _ = C_n := by rw [hpow, mul_one]
      rw [this]
    obtain ⟨φ, g, hφ_mono, hg_meas, hg_L1, hg_ae⟩ := l116 hCn_nn hfk_meas hfk_bdd hfk_wd hfk_var
    have hg_01 : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) 1), g z = 0 ∨ g z = 1 := by
      filter_upwards [hg_ae] with z hz
      have hclosed : IsClosed ({(0 : ℝ), 1} : Set ℝ) := isClosed_singleton.union isClosed_singleton
      have hmem : ∀ k, fk (φ k) z ∈ ({(0 : ℝ), 1} : Set ℝ) := fun k => by
        dsimp only [fk]
        by_cases h : x + r (φ k) • z ∈ A
        · right; simp [h]
        · left; simp [h]
      exact hclosed.mem_of_tendsto hz (of_forall hmem)
    have htest_lim : ∀ (ψ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball (0 : Space n) 1 → ∀ v : Space n, Tendsto (fun k =>
            -((r (φ k)) ^ (1 - (n : ℝ)) * (∫ y, ψ ((r (φ k))⁻¹ • (y - x)) ∂DA.variation) * inner ℝ ν v))
          atTop (𝓝 (∫ z, g z * inner ℝ (gradient ψ z) v)) := by
      intro ψ hψ hψ_cs hψ_ts v
      have hgrad_c : Continuous (gradient ψ) := (toDual ℝ (Space n)).symm.continuous.comp ((hψ.of_le (by simp)).continuous_fderiv one_ne_zero)
      have hgrad_zero_out : ∀ z ∉ ball (0 : Space n) 1, gradient ψ z = 0 := fun z hz => by
        have hnot : z ∉ tsupport ψ := fun h => hz (hψ_ts h)
        have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with u hu
          exact image_eq_zero_of_notMem_tsupport hu
        show (toDual ℝ (Space n)).symm (fderiv ℝ ψ z) = 0
        rw [hev.fderiv_eq, fderiv_const_apply, map_zero]
      obtain ⟨Mψ, hMψ⟩ := hψ_cs.exists_bound_of_continuousOn hψ.continuous.continuousOn
      obtain ⟨Mg, hMg⟩ := (HasCompactSupport.of_support_subset_isCompact hψ_cs fun z hz => by
        by_contra hnot
        have hev : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with u hu
          exact image_eq_zero_of_notMem_tsupport hu
        exact hz (by
          show (toDual ℝ (Space n)).symm (fderiv ℝ ψ z) = 0
          rw [hev.fderiv_eq, fderiv_const_apply, map_zero])).exists_bound_of_continuousOn
        hgrad_c.continuousOn
      have hLHS_lim : Tendsto (fun k => ∫ z, fk (φ k) z * inner ℝ (gradient ψ z) v) atTop (𝓝 (∫ z, g z * inner ℝ (gradient ψ z) v)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        let K := max Mg 0 * ‖v‖ + 1
        have hK_pos : 0 < K := by positivity
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_L1 (δ / K) (div_pos hδ hK_pos)
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq]
        have hint_fk : Integrable (fun z => fk (φ k) z * inner ℝ (gradient ψ z) v) volume := by
          have hloc : LocallyIntegrable (fk (φ k)) volume := by
            intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
            exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hfk_meas _).aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hfk_bdd _ w)
          exact (l27 hloc (Continuous.inner (𝕜 := ℝ) hgrad_c continuous_const) (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1) fun z hz => by
                by_contra hnot
                have hnotB : z ∉ ball (0 : Space n) 1 := fun h =>
                  hnot (ball_subset_closedBall h)
                exact hz (by change inner ℝ (gradient ψ z) v = 0; rw [hgrad_zero_out z hnotB, inner_zero_left]))).congr
            (of_forall fun z => by simp [smul_eq_mul])
        have hint_g : Integrable (fun z => g z * inner ℝ (gradient ψ z) v) volume := by
          have hdom : Integrable ((ball (0 : Space n) 1).indicator (fun _ => K)) volume := (integrable_indicator_iff isOpen_ball.measurableSet).mpr (integrableOn_const (C := K) measure_ball_lt_top.ne)
          refine Integrable.mono' hdom (hg_meas.aestronglyMeasurable.mul (Continuous.inner (𝕜 := ℝ) hgrad_c continuous_const).aestronglyMeasurable) ?_
          have hg_bdd_ae : ∀ᵐ z ∂volume, z ∈ ball (0 : Space n) 1 → |g z| ≤ 1 := by
            rw [← ae_restrict_iff' isOpen_ball.measurableSet]
            filter_upwards [hg_01] with z hz
            rcases hz with h0 | h1
            · simp [h0]
            · simp [h1]
          filter_upwards [hg_bdd_ae] with z hz
          by_cases hzB : z ∈ ball (0 : Space n) 1
          · rw [indicator_of_mem hzB, norm_mul, norm_eq_abs]
            have hg_le : ‖gradient ψ z‖ ≤ max Mg 0 := by
              by_cases hzt : z ∈ tsupport (gradient ψ)
              · exact (hMg z hzt).trans (le_max_left _ _)
              · rw [image_eq_zero_of_notMem_tsupport hzt, norm_zero]; exact le_max_right _ _
            calc |g z| * ‖inner ℝ (gradient ψ z) v‖
                ≤ 1 * (‖gradient ψ z‖ * ‖v‖) := mul_le_mul (hz hzB) (norm_inner_le_norm _ _) (norm_nonneg _) zero_le_one
              _ ≤ max Mg 0 * ‖v‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hg_le (norm_nonneg _)
              _ ≤ K := by dsimp only [K]; linarith
          · rw [indicator_of_notMem hzB, hgrad_zero_out z hzB, inner_zero_left, mul_zero, norm_zero]
        rw [← integral_sub hint_fk hint_g]
        have hdiff_eq : ∫ z, (fk (φ k) z * inner ℝ (gradient ψ z) v - g z * inner ℝ (gradient ψ z) v) = ∫ z in ball (0 : Space n) 1, (fk (φ k) z - g z) * inner ℝ (gradient ψ z) v := by
          rw [← integral_indicator isOpen_ball.measurableSet]
          refine integral_congr_ae (of_forall fun z => ?_)
          by_cases hzB : z ∈ ball (0 : Space n) 1
          · rw [indicator_of_mem hzB]; ring
          · dsimp only; rw [indicator_of_notMem hzB, hgrad_zero_out z hzB, inner_zero_left, mul_zero, mul_zero, sub_self]
        rw [hdiff_eq]
        have hlt_k := hN k hk
        rw [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hlt_k
        calc |∫ z in ball (0 : Space n) 1, (fk (φ k) z - g z) * inner ℝ (gradient ψ z) v|
            ≤ ∫ z in ball (0 : Space n) 1, ‖(fk (φ k) z - g z) * inner ℝ (gradient ψ z) v‖ := abs_integral_le_integral_abs
          _ ≤ ∫ z in ball (0 : Space n) 1, K * ‖fk (φ k) z - g z‖ := by
              have hint_norm : IntegrableOn (fun z => ‖fk (φ k) z - g z‖) (ball (0 : Space n) 1) volume := by
                refine Integrable.mono' (integrableOn_const (C := (2 : ℝ)) measure_ball_lt_top.ne) ((hfk_meas _).aestronglyMeasurable.sub hg_meas.aestronglyMeasurable).norm.restrict ?_
                filter_upwards [hg_01] with z hz
                rw [norm_norm, norm_eq_abs]
                have hgz : |g z| ≤ 1 := by
                  rcases hz with h0 | h1
                  · simp [h0]
                  · simp [h1]
                exact (abs_sub _ _).trans (by linarith [hfk_bdd (φ k) z])
              refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) (hint_norm.const_mul K) (of_forall fun z => ?_)
              dsimp only
              rw [norm_mul]
              have hg_le : ‖gradient ψ z‖ ≤ max Mg 0 := by
                by_cases hzt : z ∈ tsupport (gradient ψ)
                · exact (hMg z hzt).trans (le_max_left _ _)
                · rw [image_eq_zero_of_notMem_tsupport hzt, norm_zero]; exact le_max_right _ _
              calc ‖fk (φ k) z - g z‖ * ‖inner ℝ (gradient ψ z) v‖
                  ≤ ‖fk (φ k) z - g z‖ * (max Mg 0 * ‖v‖) := mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg_le (norm_nonneg _))) (norm_nonneg _)
                _ ≤ ‖fk (φ k) z - g z‖ * K := mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (norm_nonneg _)
                _ = K * ‖fk (φ k) z - g z‖ := mul_comm _ _
          _ = K * ∫ z in ball (0 : Space n) 1, ‖fk (φ k) z - g z‖ := integral_const_mul _ _
          _ < K * (δ / K) := mul_lt_mul_of_pos_left hlt_k hK_pos
          _ = δ := mul_div_cancel₀ δ hK_pos.ne'
      have hrem_lim : Tendsto (fun k =>
          (r (φ k)) ^ (1 - (n : ℝ)) * ∫ y, ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation)
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k =>
            (max Mψ 0 * ‖v‖ * C_n) * ⨍ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation) (fun k => ?_) ?_
        · rw [norm_mul, norm_eq_abs, abs_of_pos (rpow_pos_of_pos (hr_pos (φ k)) _)]
          have hsupp : ∀ y ∉ closedBall x (r (φ k)), ψ ((r (φ k))⁻¹ • (y - x)) = 0 := by
            intro y hy
            apply image_eq_zero_of_notMem_tsupport
            intro hmem
            have hlt := hψ_ts hmem
            rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (hr_pos (φ k))), inv_mul_lt_iff₀ (hr_pos (φ k)), mul_one] at hlt
            exact hy (by rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
          have hrew_B : ∫ y, ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation = ∫ y in closedBall x (r (φ k)), ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation := by
            rw [← integral_indicator isClosed_closedBall.measurableSet]
            refine integral_congr_ae (of_forall fun y => ?_)
            by_cases hy : y ∈ closedBall x (r (φ k))
            · rw [indicator_of_mem hy]
            · dsimp only; rw [indicator_of_notMem hy, hsupp y hy, zero_mul]
          rw [hrew_B]
          have hint_diff : IntegrableOn (fun y => ‖l12 DA y - ν‖) (closedBall x (r (φ k))) DA.variation := ((l19 DA).sub (integrable_const ν)).norm.integrableOn
          have hnorm_int : ‖∫ y in closedBall x (r (φ k)), ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation‖ ≤ (max Mψ 0 * ‖v‖) * ∫ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation := by
            refine (norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _) (hint_diff.const_mul _) (of_forall fun y => ?_)
            dsimp only
            rw [norm_mul]
            have hψ_le : ‖ψ ((r (φ k))⁻¹ • (y - x))‖ ≤ max Mψ 0 := by
              by_cases hmem : (r (φ k))⁻¹ • (y - x) ∈ tsupport ψ
              · exact (hMψ _ hmem).trans (le_max_left _ _)
              · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
            calc ‖ψ ((r (φ k))⁻¹ • (y - x))‖ * ‖inner ℝ (l12 DA y - ν) v‖
                ≤ max Mψ 0 * (‖l12 DA y - ν‖ * ‖v‖) := mul_le_mul hψ_le (norm_inner_le_norm _ _) (norm_nonneg _) (le_max_right _ _)
              _ = max Mψ 0 * ‖v‖ * ‖l12 DA y - ν‖ := by ring
          have havg_mul : ∫ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation = DA.variation.real (closedBall x (r (φ k))) * ⨍ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation := by
            by_cases h0 : DA.variation.real (closedBall x (r (φ k))) = 0
            · have hm0 : DA.variation (closedBall x (r (φ k))) = 0 := (toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
              rw [h0, zero_mul, restrict_eq_zero.mpr hm0, integral_zero_measure]
            · rw [setAverage_eq, smul_eq_mul]; field_simp [h0]
          have hpow1 : (r (φ k)) ^ (1 - (n : ℝ)) * DA.variation.real (closedBall x (r (φ k))) ≤ C_n := by
            have hu := hupper (r (φ k)) (hr_pos (φ k)) ((hr_ltR₀ (φ k)).trans_le (min_le_left _ _))
            have hpow : (r (φ k)) ^ (1 - (n : ℝ)) * (r (φ k)) ^ (n - 1) = 1 := by
              rw [← rpow_natCast, ← rpow_add (hr_pos (φ k))]
              have hexp : 1 - (n : ℝ) + ((n - 1 : ℕ) : ℝ) = 0 := by
                rw [Nat.cast_sub hn, Nat.cast_one]; ring
              rw [hexp, rpow_zero]
            calc (r (φ k)) ^ (1 - (n : ℝ)) * DA.variation.real (closedBall x (r (φ k))) ≤ (r (φ k)) ^ (1 - (n : ℝ)) * (C_n * (r (φ k)) ^ (n - 1)) := mul_le_mul_of_nonneg_left hu (rpow_nonneg (hr_pos (φ k)).le _)
              _ = C_n * ((r (φ k)) ^ (1 - (n : ℝ)) * (r (φ k)) ^ (n - 1)) := by ring
              _ = C_n := by rw [hpow, mul_one]
          have havg_nn : 0 ≤ ⨍ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation := integral_nonneg fun _ => norm_nonneg _
          calc (r (φ k)) ^ (1 - (n : ℝ)) * ‖∫ y in closedBall x (r (φ k)), ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation‖
              ≤ (r (φ k)) ^ (1 - (n : ℝ)) * ((max Mψ 0 * ‖v‖) * (DA.variation.real (closedBall x (r (φ k))) * ⨍ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation)) := by
                rw [← havg_mul]
                exact mul_le_mul_of_nonneg_left hnorm_int (rpow_nonneg (hr_pos (φ k)).le _)
            _ = (max Mψ 0 * ‖v‖) * ((r (φ k)) ^ (1 - (n : ℝ)) * DA.variation.real (closedBall x (r (φ k)))) * ⨍ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation := by ring
            _ ≤ (max Mψ 0 * ‖v‖) * C_n * ⨍ y in closedBall x (r (φ k)), ‖l12 DA y - ν‖ ∂DA.variation := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (le_max_right _ _) (norm_nonneg _))) havg_nn
        · have h1 := (hx.2.2.comp (hr_lim.comp hφ_mono.tendsto_atTop)).const_mul (max Mψ 0 * ‖v‖ * C_n)
          rwa [mul_zero] at h1
      have hident : ∀ k, -((r (φ k)) ^ (1 - (n : ℝ)) * (∫ y, ψ ((r (φ k))⁻¹ • (y - x)) ∂DA.variation) * inner ℝ ν v) = (∫ z, fk (φ k) z * inner ℝ (gradient ψ z) v) + (r (φ k)) ^ (1 - (n : ℝ)) * ∫ y, ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation := by
        intro k
        have hibp := (l136 hA_meas hDA x (hr_pos (φ k))).2.2 ψ hψ hψ_cs
        let L : Space n →L[ℝ] ℝ := innerSL ℝ v
        have hintL : Integrable (fun z => fk (φ k) z • gradient ψ z) volume := by
          have hloc : LocallyIntegrable (fk (φ k)) volume := by
            intro z; refine ⟨ball z 1, ball_mem_nhds z zero_lt_one, ?_⟩
            exact Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hfk_meas _).aestronglyMeasurable.restrict (of_forall fun w => by rw [norm_eq_abs]; exact hfk_bdd _ w)
          exact l27 hloc hgrad_c (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) 1) fun z hz => by
                by_contra hnot
                exact hz (hgrad_zero_out z fun h => hnot (ball_subset_closedBall h)))
        have hψ_comp_int : Integrable (fun y => ψ ((r (φ k))⁻¹ • (y - x))) DA.variation := (hψ.continuous.comp ((continuous_id.sub continuous_const).const_smul (r (φ k))⁻¹)).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (r (φ k))) fun y hy => by
              rw [mem_closedBall, dist_eq_norm]
              have hy' : (r (φ k))⁻¹ • (y - x) ∈ Function.support ψ := hy
              have hlt := hψ_ts (subset_tsupport ψ hy')
              rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs,
                abs_of_pos (inv_pos.mpr (hr_pos (φ k))), inv_mul_lt_iff₀ (hr_pos (φ k)), mul_one] at hlt
              exact hlt.le)
        have hintR : Integrable (fun y => ψ ((r (φ k))⁻¹ • (y - x)) • l12 DA y) DA.variation := by
          refine Integrable.mono' ((l19 DA).norm.const_mul (max Mψ 0)) (hψ_comp_int.aestronglyMeasurable.smul (l14 DA).aestronglyMeasurable) (of_forall fun y => ?_)
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          by_cases hmem : (r (φ k))⁻¹ • (y - x) ∈ tsupport ψ
          · exact (hMψ _ hmem).trans (le_max_left _ _)
          · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
        have happly := congrArg L hibp
        rw [← L.integral_comp_comm hintL, map_neg, map_smul, ← L.integral_comp_comm hintR] at happly
        have hLHS_eq : ∫ z, L (fk (φ k) z • gradient ψ z) = ∫ z, fk (φ k) z * inner ℝ (gradient ψ z) v := by
          refine integral_congr_ae (of_forall fun z => ?_)
          simp only [L, map_smul, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
        have hRHS_eq : ∫ y, L (ψ ((r (φ k))⁻¹ • (y - x)) • l12 DA y) ∂DA.variation = (∫ y, ψ ((r (φ k))⁻¹ • (y - x)) ∂DA.variation) * inner ℝ ν v + ∫ y, ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v ∂DA.variation := by
          have hint1 : Integrable (fun y => ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ ν v) DA.variation := hψ_comp_int.mul_const _
          have hint2 : Integrable (fun y => ψ ((r (φ k))⁻¹ • (y - x)) * inner ℝ (l12 DA y - ν) v) DA.variation := by
            have hsub := ((l19 DA).sub (integrable_const ν)).norm.const_mul (max Mψ 0 * ‖v‖)
            refine Integrable.mono' hsub (hψ_comp_int.aestronglyMeasurable.mul (((l14 DA).aestronglyMeasurable.sub aestronglyMeasurable_const).inner aestronglyMeasurable_const)) (of_forall fun y => ?_)
            rw [norm_mul]
            have hψ_le : ‖ψ ((r (φ k))⁻¹ • (y - x))‖ ≤ max Mψ 0 := by
              by_cases hmem : (r (φ k))⁻¹ • (y - x) ∈ tsupport ψ
              · exact (hMψ _ hmem).trans (le_max_left _ _)
              · rw [image_eq_zero_of_notMem_tsupport hmem, norm_zero]; exact le_max_right _ _
            calc ‖ψ ((r (φ k))⁻¹ • (y - x))‖ * ‖inner ℝ (l12 DA y - ν) v‖
                ≤ max Mψ 0 * (‖l12 DA y - ν‖ * ‖v‖) := mul_le_mul hψ_le (norm_inner_le_norm _ _) (norm_nonneg _) (le_max_right _ _)
              _ = max Mψ 0 * ‖v‖ * ‖l12 DA y - ν‖ := by ring
          rw [← integral_mul_const, ← integral_add hint1 hint2]
          refine integral_congr_ae (of_forall fun y => ?_)
          simp only [L, map_smul, smul_eq_mul, innerSL_apply_apply]
          rw [real_inner_comm (l12 DA y) v, ← mul_add, ← inner_add_left, add_sub_cancel]
        rw [hLHS_eq, hRHS_eq, smul_eq_mul] at happly
        linarith
      have hsum := hLHS_lim.add hrem_lim
      rw [add_zero] at hsum
      exact hsum.congr fun k => (hident k).symm
    have horth : ∀ (ψ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball (0 : Space n) 1 → ∀ v : Space n, inner ℝ v ν = 0 → ∫ z, g z * inner ℝ (gradient ψ z) v = 0 := by
      intro ψ hψ hψ_cs hψ_ts v hv
      have hlim := htest_lim ψ hψ hψ_cs hψ_ts v
      have hv' : inner ℝ ν v = 0 := by rwa [real_inner_comm]
      simp only [hv', mul_zero, neg_zero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hmono : ∀ (ψ : Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball (0 : Space n) 1 → (∀ z, 0 ≤ ψ z) → ∫ z, g z * inner ℝ (gradient ψ z) ν ≤ 0 := by
      intro ψ hψ hψ_cs hψ_ts hψ_nn
      have hlim := htest_lim ψ hψ hψ_cs hψ_ts ν
      refine le_of_tendsto' hlim fun k => ?_
      rw [real_inner_self_eq_norm_sq, hν, one_pow, mul_one, neg_nonpos]
      exact mul_nonneg (rpow_nonneg (hr_pos (φ k)).le _) (integral_nonneg fun y => hψ_nn _)
    have hpos_balls : ∀ s : ℝ, 0 < s → s < 1 → 0 < ∫ z in ball (0 : Space n) s, g z ∧ 0 < ∫ z in ball (0 : Space n) s, (1 - g z) := by
      intro s hs_pos hs_lt1
      have hBs_sub : ball (0 : Space n) s ⊆ ball (0 : Space n) 1 := ball_subset_ball hs_lt1.le
      have hint_fk_Bs : ∀ k, IntegrableOn (fk (φ k)) (ball (0 : Space n) s) volume := fun k =>
        Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hfk_meas _).aestronglyMeasurable.restrict (of_forall fun z => by rw [norm_eq_abs]; exact hfk_bdd _ z)
      have hint_g_Bs : IntegrableOn g (ball (0 : Space n) s) volume := by
        refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hg_meas.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hBs_sub hg_01] with z hz
        rcases hz with h0 | h1
        · simp [h0]
        · simp [h1]
      have hlim_int : Tendsto (fun k => ∫ z in ball (0 : Space n) s, fk (φ k) z) atTop (𝓝 (∫ z in ball (0 : Space n) s, g z)) := by
        rw [Metric.tendsto_atTop]
        intro δ hδ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_L1 δ hδ
        refine ⟨N, fun k hk => ?_⟩
        rw [dist_eq, ← integral_sub (hint_fk_Bs k) hint_g_Bs]
        have hlt_k := hN k hk
        rw [dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hlt_k
        calc |∫ z in ball (0 : Space n) s, (fk (φ k) z - g z)|
            ≤ ∫ z in ball (0 : Space n) s, ‖fk (φ k) z - g z‖ := abs_integral_le_integral_abs
          _ ≤ ∫ z in ball (0 : Space n) 1, ‖fk (φ k) z - g z‖ := by
              refine setIntegral_mono_set ?_ (of_forall fun _ => norm_nonneg _) (of_forall hBs_sub)
              refine Integrable.mono' (integrableOn_const (C := (2 : ℝ)) measure_ball_lt_top.ne) ((hfk_meas _).aestronglyMeasurable.sub hg_meas.aestronglyMeasurable).norm.restrict ?_
              filter_upwards [hg_01] with z hz
              rw [norm_norm, norm_eq_abs]
              have hgz : |g z| ≤ 1 := by
                rcases hz with h0 | h1
                · simp [h0]
                · simp [h1]
              exact (abs_sub _ _).trans (by linarith [hfk_bdd (φ k) z])
          _ < δ := hlt_k
      have hvol_rescale : ∀ (E : Set (Space n)) (hE : MeasurableSet E) (k : ℕ), ∫ z in ball (0 : Space n) s, E.indicator (fun _ => (1 : ℝ)) (x + r (φ k) • z) = ((r (φ k)) ^ n)⁻¹ * volume.real (E ∩ ball x (s * r (φ k))) := by
        intro E hE k
        let T := fun z : Space n => x + r (φ k) • z
        have hT_meas : Measurable T := measurable_const.add (measurable_id.const_smul (r (φ k)))
        have hpre : T ⁻¹' (E ∩ ball x (s * r (φ k))) = (T ⁻¹' E) ∩ ball (0 : Space n) s := by
          ext z
          simp only [mem_inter_iff, mem_preimage, mem_ball, dist_eq_norm, sub_zero, T, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_pos (hr_pos (φ k))]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            have h2' : ‖z‖ * r (φ k) < s * r (φ k) := by rw [mul_comm]; exact h2
            exact lt_of_mul_lt_mul_right h2' (hr_pos (φ k)).le
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [mul_comm]
            exact mul_lt_mul_of_pos_right h2 (hr_pos (φ k))
        have hvol : volume (T ⁻¹' (E ∩ ball x (s * r (φ k)))) = ofReal (((r (φ k)) ^ n)⁻¹) * volume (E ∩ ball x (s * r (φ k))) := by
          have h1 : Measure.map T volume (E ∩ ball x (s * r (φ k))) = volume (T ⁻¹' (E ∩ ball x (s * r (φ k)))) := map_apply hT_meas (hE.inter isOpen_ball.measurableSet)
          rw [← h1, l118 x (hr_pos (φ k)), Measure.smul_apply, smul_eq_mul]
        have hrew : ∫ z in ball (0 : Space n) s, E.indicator (fun _ => (1 : ℝ)) (T z) = volume.real ((T ⁻¹' E) ∩ ball (0 : Space n) s) := by
          have h1 : (fun z => E.indicator (fun _ => (1 : ℝ)) (T z)) = (T ⁻¹' E).indicator (fun _ => (1 : ℝ)) := by
            funext z; by_cases hz : T z ∈ E <;> simp [hz]
          rw [h1, setIntegral_indicator (hT_meas hE), setIntegral_const, smul_eq_mul, mul_one, inter_comm]
        rw [hrew, ← hpre]
        dsimp only [Measure.real]
        rw [hvol, toReal_mul, toReal_ofReal (inv_nonneg.mpr (pow_nonneg (hr_pos (φ k)).le n))]
      have hlb_pos : (0 : ℝ) < ((1 / (24 * (n : ℝ))) ^ n) * s ^ n := by positivity
      have hge1 : ((1 / (24 * (n : ℝ))) ^ n) * s ^ n ≤ ∫ z in ball (0 : Space n) s, g z := by
        refine ge_of_tendsto' hlim_int fun k => ?_
        rw [hvol_rescale A hA_meas k]
        have hsr_pos : 0 < s * r (φ k) := mul_pos hs_pos (hr_pos (φ k))
        have hsr_lt : s * r (φ k) < R₂ := by
          have h1 : s * r (φ k) < 1 * r (φ k) := mul_lt_mul_of_pos_right hs_lt1 (hr_pos (φ k))
          have h2 : r (φ k) < R₂ := (hr_ltR₀ (φ k)).trans_le (min_le_right _ _)
          linarith
        have hlo := (hlower (s * r (φ k)) hsr_pos hsr_lt).1
        rw [mul_pow] at hlo
        have hpow_pos : 0 < (r (φ k)) ^ n := pow_pos (hr_pos (φ k)) n
        calc ((1 / (24 * (n : ℝ))) ^ n) * s ^ n = ((r (φ k)) ^ n)⁻¹ * (((1 / (24 * (n : ℝ))) ^ n) * (s ^ n * (r (φ k)) ^ n)) := by
              field_simp [hpow_pos.ne']
          _ ≤ ((r (φ k)) ^ n)⁻¹ * volume.real (A ∩ ball x (s * r (φ k))) := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hpow_pos.le)
      have hge2 : ((1 / (24 * (n : ℝ))) ^ n) * s ^ n ≤ ∫ z in ball (0 : Space n) s, (1 - g z) := by
        have hlim_c : Tendsto (fun k => ∫ z in ball (0 : Space n) s, (1 - fk (φ k) z)) atTop (𝓝 (∫ z in ball (0 : Space n) s, (1 - g z))) := by
          have h1 : ∀ k, ∫ z in ball (0 : Space n) s, (1 - fk (φ k) z) = volume.real (ball (0 : Space n) s) -
                ∫ z in ball (0 : Space n) s, fk (φ k) z := fun k => by
            rw [integral_sub (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) (hint_fk_Bs k), setIntegral_const, smul_eq_mul, mul_one]
          have h2 : ∫ z in ball (0 : Space n) s, (1 - g z) = volume.real (ball (0 : Space n) s) -
                ∫ z in ball (0 : Space n) s, g z := by
            rw [integral_sub (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne) hint_g_Bs, setIntegral_const, smul_eq_mul, mul_one]
          rw [h2]
          exact (tendsto_const_nhds.sub hlim_int).congr fun k => (h1 k).symm
        refine ge_of_tendsto' hlim_c fun k => ?_
        have hrew_c : (fun z => 1 - fk (φ k) z) = fun z => Aᶜ.indicator (fun _ => (1 : ℝ)) (x + r (φ k) • z) := by
          funext z; dsimp only [fk]
          by_cases h : x + r (φ k) • z ∈ A
          · simp [indicator_of_mem h, indicator_of_notMem (notMem_compl_iff.mpr h)]
          · simp [indicator_of_notMem h, indicator_of_mem (mem_compl h)]
        rw [hrew_c, hvol_rescale Aᶜ hA_meas.compl k]
        have hsr_pos : 0 < s * r (φ k) := mul_pos hs_pos (hr_pos (φ k))
        have hsr_lt : s * r (φ k) < R₂ := by
          have h1 : s * r (φ k) < 1 * r (φ k) := mul_lt_mul_of_pos_right hs_lt1 (hr_pos (φ k))
          have h2 : r (φ k) < R₂ := (hr_ltR₀ (φ k)).trans_le (min_le_right _ _)
          linarith
        have hlo := (hlower (s * r (φ k)) hsr_pos hsr_lt).2
        rw [mul_pow] at hlo
        have hpow_pos : 0 < (r (φ k)) ^ n := pow_pos (hr_pos (φ k)) n
        calc ((1 / (24 * (n : ℝ))) ^ n) * s ^ n = ((r (φ k)) ^ n)⁻¹ * (((1 / (24 * (n : ℝ))) ^ n) * (s ^ n * (r (φ k)) ^ n)) := by
              field_simp [hpow_pos.ne']
          _ ≤ ((r (φ k)) ^ n)⁻¹ * volume.real (Aᶜ ∩ ball x (s * r (φ k))) := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hpow_pos.le)
      exact ⟨lt_of_lt_of_le hlb_pos hge1, lt_of_lt_of_le hlb_pos hge2⟩
    have hg_eq : ∀ᵐ z ∂volume.restrict (ball (0 : Space n) 1), g z = Hpos.indicator (fun _ => (1 : ℝ)) z := l138 hν hg_meas hg_01 horth hmono hpos_balls
    have herr_sub : Tendsto (fun k => err (r (φ k))) atTop (𝓝 0) := by
      refine hg_L1.congr fun k => ?_
      refine integral_congr_ae ?_
      filter_upwards [hg_eq] with z hz
      rw [hz]
    have hge_η : η ≤ 0 := ge_of_tendsto' herr_sub fun k => hr_bad (φ k)
    linarith
  have hvol1_pos : 0 < volume (ball (0 : Space n) 1) := measure_ball_pos volume 0 zero_lt_one
  have hvol1_fin : volume (ball (0 : Space n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hvol1_real_pos : 0 < volume.real (ball (0 : Space n) 1) := toReal_pos hvol1_pos.ne' hvol1_fin
  have hratio_bound : ∀ (r : ℝ), 0 < r → volume (ball x r ∩ {y | 0 < inner ℝ (y - x) ν} ∩ Aᶜ) / volume (ball x r) ≤ ofReal (err r / volume.real (ball (0 : Space n) 1)) ∧ volume (ball x r ∩ {y | inner ℝ (y - x) ν < 0} ∩ A) / volume (ball x r) ≤ ofReal (err r / volume.real (ball (0 : Space n) 1)) := by
    intro r hr
    let T := fun z : Space n => x + r • z
    have hT_meas : Measurable T := measurable_const.add (measurable_id.const_smul r)
    have hB_eq : volume (ball x r) = ofReal (r ^ n) * volume (ball (0 : Space n) 1) := l119 x hr
    have herr_eq : ofReal (err r) = ∫⁻ z in ball (0 : Space n) 1, ‖A.indicator (fun _ => (1 : ℝ)) (T z) - Hpos.indicator (fun _ => (1 : ℝ)) z‖ₑ := by
      have hint : IntegrableOn (fun z => ‖A.indicator (fun _ => (1 : ℝ)) (T z) - Hpos.indicator (fun _ => (1 : ℝ)) z‖) (ball (0 : Space n) 1) volume := by
        refine Integrable.mono' (integrableOn_const (C := (2 : ℝ)) measure_ball_lt_top.ne) ((((measurable_const.indicator hA_meas).comp hT_meas).sub (measurable_const.indicator hHpos_meas)).norm).aestronglyMeasurable.restrict (of_forall fun z => ?_)
        rw [norm_norm, norm_eq_abs]
        have h1 : |A.indicator (fun _ => (1 : ℝ)) (T z)| ≤ 1 := by
          by_cases h : T z ∈ A <;> simp [h]
        have h2 : |Hpos.indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
          by_cases h : z ∈ Hpos <;> simp [h]
        exact (abs_sub _ _).trans (by linarith)
      have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (ball (0 : Space n) 1)) (of_forall fun _ => norm_nonneg _) hint.aestronglyMeasurable
      have hne : ∫⁻ z in ball (0 : Space n) 1, ofReal ‖A.indicator (fun _ => (1 : ℝ)) (T z) - Hpos.indicator (fun _ => (1 : ℝ)) z‖ ≠ ⊤ := by
        refine (lt_of_le_of_lt (lintegral_mono fun z => ?_) hint.2).ne
        exact le_of_eq (by rw [enorm_norm, ofReal_norm])
      dsimp only [err]
      rw [h1, ofReal_toReal hne]
      exact lintegral_congr fun z => ofReal_norm _
    have haux_set : ∀ (S : Set (Space n)), MeasurableSet S → S ⊆ ball x r → (∀ z ∈ ball (0 : Space n) 1, T z ∈ S → 1 ≤ ‖A.indicator (fun _ => (1 : ℝ)) (T z) - Hpos.indicator (fun _ => (1 : ℝ)) z‖ₑ) → volume S / volume (ball x r) ≤ ofReal (err r / volume.real (ball (0 : Space n) 1)) := by
      intro S hS hsubB hge1
      have hpre_le : volume (T ⁻¹' S ∩ ball (0 : Space n) 1) ≤ ofReal (err r) := by
        rw [herr_eq]
        calc volume (T ⁻¹' S ∩ ball (0 : Space n) 1) = ∫⁻ z in ball (0 : Space n) 1, (T ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) z := by
              rw [lintegral_indicator (hT_meas hS), lintegral_const, one_mul, restrict_apply_univ, Measure.restrict_apply (hT_meas hS)]
          _ ≤ ∫⁻ z in ball (0 : Space n) 1, ‖A.indicator (fun _ => (1 : ℝ)) (T z) - Hpos.indicator (fun _ => (1 : ℝ)) z‖ₑ := by
              refine setLIntegral_mono' isOpen_ball.measurableSet fun z hz => ?_
              by_cases hzS : z ∈ T ⁻¹' S
              · rw [indicator_of_mem hzS]; exact hge1 z hz hzS
              · rw [indicator_of_notMem hzS]; exact bot_le
      have hsubImg : S ⊆ T '' ball (0 : Space n) 1 := fun y hy => by
        refine ⟨r⁻¹ • (y - x), ?_, ?_⟩
        · rw [mem_ball, dist_zero_right, norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
          simpa [mem_ball, dist_eq_norm] using hsubB hy
        · dsimp only [T]; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
      have hS_sub : volume (T ⁻¹' S) = volume (T ⁻¹' S ∩ ball (0 : Space n) 1) := by
        congr 1
        ext z
        simp only [mem_inter_iff, mem_preimage]
        refine ⟨fun hzS => ⟨hzS, ?_⟩, fun h => h.1⟩
        obtain ⟨w, hwB, hwEq⟩ := hsubImg hzS
        have hzw : z = w := by
          have : r • z = r • w := add_left_cancel hwEq.symm
          exact smul_right_injective (Space n) hr.ne' this
        rwa [hzw]
      have hvolS : volume S ≤ ofReal (r ^ n) * volume (T ⁻¹' S) := by
        have hmap : Measure.map T volume S = volume (T ⁻¹' S) := map_apply hT_meas hS
        rw [l118 x hr, Measure.smul_apply, smul_eq_mul] at hmap
        rw [← hmap, ← mul_assoc, ← ofReal_mul (pow_nonneg hr.le n), mul_inv_cancel₀ (pow_pos hr n).ne', ofReal_one, one_mul]
      have hS_le : volume S ≤ ofReal (r ^ n) * ofReal (err r) := hvolS.trans (mul_le_mul' le_rfl (by rw [hS_sub]; exact hpre_le))
      rw [hB_eq, ofReal_div_of_pos hvol1_real_pos]
      dsimp only [Measure.real]
      rw [ofReal_toReal hvol1_fin, div_le_iff_le_mul (Or.inl (mul_ne_zero (ofReal_pos.mpr (pow_pos hr n)).ne' hvol1_pos.ne')) (Or.inl (mul_ne_top ofReal_ne_top hvol1_fin))]
      calc volume S ≤ ofReal (r ^ n) * ofReal (err r) := hS_le
        _ = ofReal (err r) / volume (ball (0 : Space n) 1) * (ofReal (r ^ n) * volume (ball (0 : Space n) 1)) := by
            rw [mul_comm (ofReal (r ^ n)) (volume (ball (0 : Space n) 1)), ← mul_assoc, div_mul_cancel hvol1_pos.ne' hvol1_fin, mul_comm]
    refine ⟨?_, ?_⟩
    · refine haux_set _ ((isOpen_ball.measurableSet.inter (measurableSet_lt measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable)).inter hA_meas.compl) (inter_subset_left.trans inter_subset_left) fun z _ hz => ?_
      have hpos_in : 0 < inner ℝ z ν := by
        have h1 : 0 < inner ℝ (T z - x) ν := hz.1.2
        dsimp only [T] at h1
        rw [add_sub_cancel_left, inner_smul_left, conj_trivial] at h1
        exact pos_of_mul_pos_right h1 hr.le
      have hnotA : T z ∉ A := hz.2
      rw [indicator_of_notMem hnotA, indicator_of_mem (show z ∈ Hpos from hpos_in), zero_sub, enorm_neg, enorm_one]
    · refine haux_set _ ((isOpen_ball.measurableSet.inter (measurableSet_lt ((continuous_id.sub continuous_const).inner continuous_const).measurable measurable_const)).inter hA_meas) (inter_subset_left.trans inter_subset_left) fun z _ hz => ?_
      have hneg_in : inner ℝ z ν < 0 := by
        have h1 : inner ℝ (T z - x) ν < 0 := hz.1.2
        dsimp only [T] at h1
        rw [add_sub_cancel_left, inner_smul_left, conj_trivial] at h1
        exact (mul_neg_iff.mp h1).resolve_right (fun h => not_lt.mpr hr.le h.1) |>.2
      have hinA : T z ∈ A := hz.2
      rw [indicator_of_mem hinA, indicator_of_notMem (by simp only [Hpos, mem_ofPred_eq, not_lt]; exact hneg_in.le), sub_zero, enorm_one]
  have hrhs_lim : Tendsto (fun r => ofReal (err r / volume.real (ball (0 : Space n) 1))) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r => err r / volume.real (ball (0 : Space n) 1)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
      simpa using herr_lim.div_const (volume.real (ball (0 : Space n) 1))
    have h2 : Tendsto (fun r => ofReal (err r / volume.real (ball (0 : Space n) 1))) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (ofReal 0)) := continuous_ofReal.continuousAt.tendsto.comp h1
    rwa [ofReal_zero] at h2
  refine ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim (of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hratio_bound r hr).1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim (of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hratio_bound r hr).2
lemma l140 {u v : Space n → ℝ} (huv : u =ᵐ[volume] v) (x : Space n) (s : Set (Space n)) (a : ℝ) : IsApproximateLimitOn u x s a ↔ IsApproximateLimitOn v x s a := by
  have hnull : volume {y : Space n | u y ≠ v y} = 0 := ae_iff.mp huv
  have hmeq : ∀ (ε r : ℝ), volume (ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) = volume (ball x r ∩ s ∩ {y | ε ≤ |v y - a|}) := by
    intro ε r
    refine le_antisymm ?_ ?_
    · calc volume (ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) ≤ volume ((ball x r ∩ s ∩ {y | ε ≤ |v y - a|}) ∪ {y | u y ≠ v y}) := by
            refine measure_mono fun y hy => ?_
            by_cases heq : u y = v y
            · left; refine ⟨hy.1, ?_⟩; simpa [heq] using hy.2
            · right; exact heq
        _ ≤ volume (ball x r ∩ s ∩ {y | ε ≤ |v y - a|}) + volume {y | u y ≠ v y} := measure_union_le _ _
        _ = volume (ball x r ∩ s ∩ {y | ε ≤ |v y - a|}) := by rw [hnull, add_zero]
    · calc volume (ball x r ∩ s ∩ {y | ε ≤ |v y - a|}) ≤ volume ((ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) ∪ {y | u y ≠ v y}) := by
            refine measure_mono fun y hy => ?_
            by_cases heq : u y = v y
            · left; refine ⟨hy.1, ?_⟩; simpa [heq] using hy.2
            · right; exact heq
        _ ≤ volume (ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) + volume {y | u y ≠ v y} := measure_union_le _ _
        _ = volume (ball x r ∩ s ∩ {y | ε ≤ |u y - a|}) := by rw [hnull, add_zero]
  constructor
  · intro hu ε hε
    exact (hu ε hε).congr fun r => by rw [hmeq ε r]
  · intro hv ε hε
    exact (hv ε hε).congr fun r => by rw [hmeq ε r]
lemma l141 {u v : Space n → ℝ} (huv : u =ᵐ[volume] v) : approximateJumpSet u = approximateJumpSet v := by
  ext x
  simp only [approximateJumpSet, mem_ofPred_eq, l140 huv]
def l142 (E : Set (Space n)) (x : Space n) : Prop := Tendsto (fun r : ℝ => volume (ball x r ∩ E) / volume (ball x r)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0)
lemma l143 (E : Set (Space n)) (x : Space n) : l142 E x ↔ ∀ m : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) /
          volume (ball x ((1 / 2 : ℝ) ^ k)) ≤ 1 / ((m : ℝ≥0∞) + 1) := by
  have hpow_lim : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝[Ioi (0 : ℝ)] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (of_forall fun k => pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
  constructor
  · intro h m
    have hpos : (0 : ℝ≥0∞) < 1 / ((m : ℝ≥0∞) + 1) := by
      rw [one_div]
      exact ENNReal.inv_pos.mpr (add_ne_top.mpr ⟨natCast_ne_top m, one_ne_top⟩)
    have hev := (h.comp hpow_lim).eventually (Iio_mem_nhds hpos)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun k hk => (hN k hk).le⟩
  · intro h
    rw [l142, tendsto_nhds_zero]
    intro ε hε
    have htwo_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞) ^ n := by positivity
    have htwo_ne : (2 : ℝ≥0∞) ^ n ≠ ⊤ := pow_ne_top ofNat_ne_top
    have hdiv_pos : (0 : ℝ≥0∞) < ε / (2 : ℝ≥0∞) ^ n := ENNReal.div_pos hε.ne' htwo_ne
    obtain ⟨m, hm⟩ := exists_inv_nat_lt hdiv_pos.ne'
    obtain ⟨N, hN⟩ := h m
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun r hr_dist hr_pos => ?_⟩
    rw [dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    have hex_k : ∃ k : ℕ, N ≤ k ∧ (1 / 2 : ℝ) ^ (k + 1) ≤ r ∧ r < (1 / 2 : ℝ) ^ k := by
      have hex_le : ∃ j : ℕ, (1 / 2 : ℝ) ^ j ≤ r := by
        have hlt := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).eventually (Iio_mem_nhds hr_pos)
        obtain ⟨j, hj⟩ := hlt.exists
        exact ⟨j, hj.le⟩
      let j := Nat.find hex_le
      have hj_le : (1 / 2 : ℝ) ^ j ≤ r := Nat.find_spec hex_le
      have hj_gt : N < j := by
        by_contra hle
        have h1 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt hle)
        linarith
      refine ⟨j - 1, Nat.le_sub_one_of_lt hj_gt, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))]
      · exact lt_of_not_ge (Nat.find_min hex_le (Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) zero_lt_one))
    obtain ⟨k, hkN, hlo, hhi⟩ := hex_k
    have hvol1_pos : 0 < volume (ball (0 : Space n) 1) := measure_ball_pos volume 0 zero_lt_one
    have hvol1_fin : volume (ball (0 : Space n) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hnum_le : volume (ball x r ∩ E) ≤ volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) := measure_mono (inter_subset_inter_left E (ball_subset_ball hhi.le))
    have hden_eq : volume (ball x ((1 / 2 : ℝ) ^ k)) = (2 : ℝ≥0∞) ^ n * volume (ball x ((1 / 2 : ℝ) ^ (k + 1))) := by
      rw [l119 x (by positivity), l119 x (by positivity), ← mul_assoc]
      congr 1
      have h2eq : (2 : ℝ≥0∞) ^ n = ofReal ((2 : ℝ) ^ n) := by
        rw [ofReal_pow (by norm_num), ofReal_ofNat]
      rw [h2eq, ← ofReal_mul (by positivity)]
      congr 1
      rw [← mul_pow, pow_succ]
      ring
    have hden_le : volume (ball x ((1 / 2 : ℝ) ^ k)) ≤ (2 : ℝ≥0∞) ^ n * volume (ball x r) := by
      rw [hden_eq]
      exact mul_le_mul' le_rfl (measure_mono (ball_subset_ball hlo))
    have hBr_pos : volume (ball x r) ≠ 0 := (measure_ball_pos volume x hr_pos).ne'
    have hBr_fin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hBk_pos : volume (ball x ((1 / 2 : ℝ) ^ k)) ≠ 0 := (measure_ball_pos volume x (by positivity)).ne'
    have hBk_fin : volume (ball x ((1 / 2 : ℝ) ^ k)) ≠ ⊤ := measure_ball_lt_top.ne
    have hstep1 : volume (ball x r ∩ E) / volume (ball x r) ≤ (2 : ℝ≥0∞) ^ n * (volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) / volume (ball x ((1 / 2 : ℝ) ^ k))) := by
      rw [div_le_iff_le_mul (Or.inl hBr_pos) (Or.inl hBr_fin)]
      calc volume (ball x r ∩ E) ≤ volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) := hnum_le
        _ = (volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) / volume (ball x ((1 / 2 : ℝ) ^ k))) * volume (ball x ((1 / 2 : ℝ) ^ k)) := (div_mul_cancel hBk_pos hBk_fin).symm
        _ ≤ (volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) / volume (ball x ((1 / 2 : ℝ) ^ k))) * ((2 : ℝ≥0∞) ^ n * volume (ball x r)) := mul_le_mul' le_rfl hden_le
        _ = (2 : ℝ≥0∞) ^ n * (volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) / volume (ball x ((1 / 2 : ℝ) ^ k))) * volume (ball x r) := by ring
    refine hstep1.trans ?_
    have hle_m : 1 / ((m : ℝ≥0∞) + 1) ≤ ε / (2 : ℝ≥0∞) ^ n := by
      rw [one_div]
      exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ m)).trans hm.le
    calc (2 : ℝ≥0∞) ^ n * (volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) / volume (ball x ((1 / 2 : ℝ) ^ k))) ≤ (2 : ℝ≥0∞) ^ n * (1 / ((m : ℝ≥0∞) + 1)) := mul_le_mul' le_rfl (hN k hkN)
      _ ≤ (2 : ℝ≥0∞) ^ n * (ε / (2 : ℝ≥0∞) ^ n) := mul_le_mul' le_rfl hle_m
      _ = ε := by rw [mul_comm, div_mul_cancel htwo_pos.ne' htwo_ne]
lemma l144 {E : Set (Space n)} (hE : MeasurableSet E) (r : ℝ) : Measurable (fun x : Space n => volume (ball x r ∩ E)) := by
  have heq : (fun x : Space n => volume (ball x r ∩ E)) = fun x => ∫⁻ y : Space n, ((ball (0 : Space n) r).indicator (fun _ => (1 : ℝ≥0∞)) (y - x)) * (E.indicator (fun _ => (1 : ℝ≥0∞)) y) := by
    funext x
    have hfun : (fun y : Space n =>
        ((ball (0 : Space n) r).indicator (fun _ => (1 : ℝ≥0∞)) (y - x)) * (E.indicator (fun _ => (1 : ℝ≥0∞)) y)) =
        (ball x r ∩ E).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext y
      have hmem : y - x ∈ ball (0 : Space n) r ↔ y ∈ ball x r := by
        simp [mem_ball, dist_eq_norm]
      by_cases hyB : y ∈ ball x r <;> by_cases hyE : y ∈ E
      · rw [indicator_of_mem (hmem.mpr hyB), indicator_of_mem hyE, indicator_of_mem (show y ∈ ball x r ∩ E from ⟨hyB, hyE⟩), mul_one]
      · rw [indicator_of_mem (hmem.mpr hyB), indicator_of_notMem hyE, indicator_of_notMem (show y ∉ ball x r ∩ E from fun h => hyE h.2), mul_zero]
      · rw [indicator_of_notMem (fun h => hyB (hmem.mp h)), indicator_of_notMem (show y ∉ ball x r ∩ E from fun h => hyB h.1), zero_mul]
      · rw [indicator_of_notMem (fun h => hyB (hmem.mp h)), indicator_of_notMem (show y ∉ ball x r ∩ E from fun h => hyB h.1), zero_mul]
    rw [hfun, lintegral_indicator (isOpen_ball.measurableSet.inter hE), lintegral_const, one_mul, restrict_apply_univ]
  rw [heq]
  have hprod : Measurable (fun p : Space n × Space n =>
      ((ball (0 : Space n) r).indicator (fun _ => (1 : ℝ≥0∞)) (p.2 - p.1)) * (E.indicator (fun _ => (1 : ℝ≥0∞)) p.2)) :=
    ((measurable_const.indicator isOpen_ball.measurableSet).comp (measurable_snd.sub measurable_fst)).mul ((measurable_const.indicator hE).comp measurable_snd)
  exact hprod.lintegral_prod_right'
lemma l145 {E : Set (Space n)} (hE : MeasurableSet E) : MeasurableSet {x : Space n | l142 E x} := by
  have heq : {x : Space n | l142 E x} = ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k), {x : Space n | volume (ball x ((1 / 2 : ℝ) ^ k) ∩ E) / volume (ball (0 : Space n) ((1 / 2 : ℝ) ^ k)) ≤ 1 / ((m : ℝ≥0∞) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, l143]
    refine forall_congr' fun m => exists_congr fun N => forall_congr' fun k =>
      forall_congr' fun _ => ?_
    have hvol_eq : volume (ball x ((1 / 2 : ℝ) ^ k)) = volume (ball (0 : Space n) ((1 / 2 : ℝ) ^ k)) := by
      conv_lhs => rw [l119 x (by positivity)]
      conv_rhs => rw [l119 (0 : Space n) (by positivity)]
    rw [hvol_eq]
  rw [heq]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((l144 hE _).div_const _) measurable_const
lemma l146 {u' : Space n → ℝ} (hu' : Measurable u') (p : ℝ) : MeasurableSet {x : Space n | IsApproximateLimitOn u' x univ p} := by
  have heq : {x : Space n | IsApproximateLimitOn u' x univ p} = ⋂ j : ℕ, {x : Space n | l142 {y : Space n | 1 / ((j : ℝ) + 1) ≤ |u' y - p|} x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, IsApproximateLimitOn, l142, inter_univ]
    constructor
    · intro h j; exact h (1 / ((j : ℝ) + 1)) (by positivity)
    · intro h ε hε
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h j) (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      exact div_le_div_right (measure_mono (inter_subset_inter_right _ fun y hy =>
        le_trans hj.le hy)) _
  rw [heq]
  refine MeasurableSet.iInter fun j => l145 ?_
  exact measurableSet_le measurable_const ((hu'.sub measurable_const).abs)
lemma l147 {u' : Space n → ℝ} (hu' : Measurable u') : MeasurableSet {x : Space n | ∃ a : ℝ, IsApproximateLimitOn u' x univ a} := by
  have heq : {x : Space n | ∃ a : ℝ, IsApproximateLimitOn u' x univ a} = ⋂ j : ℕ, ⋃ q : ℚ, {x : Space n | l142 {y : Space n | 1 / ((j : ℝ) + 1) ≤ |u' y - (q : ℝ)|} x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨a, ha⟩ j
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - 1 / (2 * ((j : ℝ) + 1)) < a + 1 / (2 * ((j : ℝ) + 1)) by
          have : (0 : ℝ) < 1 / (2 * ((j : ℝ) + 1)) := by positivity
          linarith)
      refine ⟨q, ?_⟩
      have hsub : {y : Space n | 1 / ((j : ℝ) + 1) ≤ |u' y - (q : ℝ)|} ⊆
          {y : Space n | 1 / (2 * ((j : ℝ) + 1)) ≤ |u' y - a|} := by
        intro y hy
        simp only [mem_ofPred_eq] at hy ⊢
        have hqa : |(q : ℝ) - a| < 1 / (2 * ((j : ℝ) + 1)) := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        have htri : |u' y - (q : ℝ)| ≤ |u' y - a| + |(q : ℝ) - a| := by
          have : u' y - (q : ℝ) = (u' y - a) - ((q : ℝ) - a) := by ring
          rw [this]; exact abs_sub _ _
        have hhalf : 1 / ((j : ℝ) + 1) = 1 / (2 * ((j : ℝ) + 1)) + 1 / (2 * ((j : ℝ) + 1)) := by
          field_simp; ring
        linarith
      have hlim := ha (1 / (2 * ((j : ℝ) + 1))) (by positivity)
      simp only [inter_univ] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      exact div_le_div_right (measure_mono (inter_subset_inter_right _ hsub)) _
    · intro h
      choose q hq using h
      have hcauchy : CauchySeq (fun j : ℕ => (q j : ℝ)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨J, hJ⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
        refine ⟨J, fun j₁ hj₁ j₂ hj₂ => ?_⟩
        have hev1 := (hq j₁).eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 / 3 by norm_num))
        have hev2 := (hq j₂).eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 / 3 by norm_num))
        obtain ⟨r, hr_pos, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ volume (ball x r ∩ {y | 1 / ((j₁ : ℝ) + 1) ≤ |u' y - (q j₁ : ℝ)|}) /
              volume (ball x r) < 1 / 3 ∧
            volume (ball x r ∩ {y | 1 / ((j₂ : ℝ) + 1) ≤ |u' y - (q j₂ : ℝ)|}) /
              volume (ball x r) < 1 / 3 := by
          have hboth : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < r ∧ volume (ball x r ∩ {y | 1 / ((j₁ : ℝ) + 1) ≤ |u' y - (q j₁ : ℝ)|}) /
                volume (ball x r) < 1 / 3 ∧
              volume (ball x r ∩ {y | 1 / ((j₂ : ℝ) + 1) ≤ |u' y - (q j₂ : ℝ)|}) /
                volume (ball x r) < 1 / 3 := by
            filter_upwards [self_mem_nhdsWithin, hev1, hev2] with r hr h1 h2
            exact ⟨hr, h1, h2⟩
          exact hboth.exists
        have hBr_pos : 0 < volume (ball x r) := measure_ball_pos volume x hr_pos
        have hBr_fin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
        have hlt1 : volume (ball x r ∩ {y | 1 / ((j₁ : ℝ) + 1) ≤ |u' y - (q j₁ : ℝ)|}) < (1 / 3 : ℝ≥0∞) * volume (ball x r) := by
          rwa [div_lt_iff (Or.inl hBr_pos.ne') (Or.inl hBr_fin)] at hr1
        have hlt2 : volume (ball x r ∩ {y | 1 / ((j₂ : ℝ) + 1) ≤ |u' y - (q j₂ : ℝ)|}) < (1 / 3 : ℝ≥0∞) * volume (ball x r) := by
          rwa [div_lt_iff (Or.inl hBr_pos.ne') (Or.inl hBr_fin)] at hr2
        have hex_y : ∃ y ∈ ball x r,
            |u' y - (q j₁ : ℝ)| < 1 / ((j₁ : ℝ) + 1) ∧
            |u' y - (q j₂ : ℝ)| < 1 / ((j₂ : ℝ) + 1) := by
          by_contra hnone
          push Not at hnone
          have hcov : ball x r ⊆
              (ball x r ∩ {y | 1 / ((j₁ : ℝ) + 1) ≤ |u' y - (q j₁ : ℝ)|}) ∪
              (ball x r ∩ {y | 1 / ((j₂ : ℝ) + 1) ≤ |u' y - (q j₂ : ℝ)|}) := by
            intro y hy
            by_cases h1 : 1 / ((j₁ : ℝ) + 1) ≤ |u' y - (q j₁ : ℝ)|
            · exact Or.inl ⟨hy, h1⟩
            · exact Or.inr ⟨hy, hnone y hy (lt_of_not_ge h1)⟩
          have hvol_le : volume (ball x r) < (2 / 3 : ℝ≥0∞) * volume (ball x r) := by
            calc volume (ball x r) ≤ volume (ball x r ∩ {y | 1 / ((j₁ : ℝ) + 1) ≤ |u' y - (q j₁ : ℝ)|}) + volume (ball x r ∩ {y | 1 / ((j₂ : ℝ) + 1) ≤ |u' y - (q j₂ : ℝ)|}) := (measure_mono hcov).trans (measure_union_le _ _)
              _ < (1 / 3 : ℝ≥0∞) * volume (ball x r) + (1 / 3 : ℝ≥0∞) * volume (ball x r) := ENNReal.add_lt_add hlt1 hlt2
              _ = (2 / 3 : ℝ≥0∞) * volume (ball x r) := by
                  rw [← add_mul]
                  congr 1
                  rw [ENNReal.div_add_div_same, one_add_one_eq_two]
          have hvol_ge : (2 / 3 : ℝ≥0∞) * volume (ball x r) ≤ volume (ball x r) := by
            conv_rhs => rw [← one_mul (volume (ball x r))]
            exact mul_le_mul' (by rw [div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num) le_rfl
          exact not_lt_of_ge hvol_ge hvol_le
        obtain ⟨y, _, hy1, hy2⟩ := hex_y
        rw [dist_eq]
        have htri : |(q j₁ : ℝ) - (q j₂ : ℝ)| ≤ |u' y - (q j₁ : ℝ)| + |u' y - (q j₂ : ℝ)| := by
          have : (q j₁ : ℝ) - (q j₂ : ℝ) = (u' y - (q j₂ : ℝ)) - (u' y - (q j₁ : ℝ)) := by ring
          rw [this]; linarith [abs_sub (u' y - (q j₂ : ℝ)) (u' y - (q j₁ : ℝ))]
        have hle1 : 1 / ((j₁ : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj₁ 1)
        have hle2 : 1 / ((j₂ : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj₂ 1)
        linarith
      obtain ⟨a, ha_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨a, fun ε hε => ?_⟩
      obtain ⟨j₁, hj₁⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
      obtain ⟨j₂, hj₂⟩ := Metric.tendsto_atTop.mp ha_lim (ε / 2) (by positivity)
      let j := max j₁ j₂
      have hj_div : 1 / ((j : ℝ) + 1) < ε / 2 := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left j₁ j₂) 1)) hj₁
      have hj_dist : |(q j : ℝ) - a| < ε / 2 := by
        simpa [dist_eq] using hj₂ j (le_max_right j₁ j₂)
      have hsub : {y : Space n | ε ≤ |u' y - a|} ⊆
          {y : Space n | 1 / ((j : ℝ) + 1) ≤ |u' y - (q j : ℝ)|} := by
        intro y hy
        simp only [mem_ofPred_eq] at hy ⊢
        have htri : |u' y - a| ≤ |u' y - (q j : ℝ)| + |(q j : ℝ) - a| := by
          have : u' y - a = (u' y - (q j : ℝ)) + ((q j : ℝ) - a) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      simp only [inter_univ]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hq j) (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      exact div_le_div_right (measure_mono (inter_subset_inter_right _ hsub)) _
  rw [heq]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun q => l145 ?_
  exact measurableSet_le measurable_const ((hu'.sub measurable_const).abs)
lemma l148 {ν : Space n} (hν : ‖ν‖ = 1) (x : Space n) {r : ℝ} (_hr : 0 < r) : volume.real (ball x r ∩ {y : Space n | 0 < inner ℝ (y - x) ν}) = (1 / 2 : ℝ) * volume.real (ball x r) ∧ volume.real (ball x r ∩ {y : Space n | inner ℝ (y - x) ν < 0}) = (1 / 2 : ℝ) * volume.real (ball x r) := by
  let Hp := {y : Space n | 0 < inner ℝ (y - x) ν}
  let Hn := {y : Space n | inner ℝ (y - x) ν < 0}
  let H0 := {y : Space n | inner ℝ (y - x) ν = 0}
  have hHp_m : MeasurableSet Hp := measurableSet_lt measurable_const ((continuous_id.sub continuous_const).inner continuous_const).measurable
  have hHn_m : MeasurableSet Hn := measurableSet_lt ((continuous_id.sub continuous_const).inner continuous_const).measurable measurable_const
  have hH0_zero : volume H0 = 0 := by
    have hrew : H0 = {y : Space n | inner ℝ y ν = inner ℝ x ν} := by
      ext y; simp only [H0, mem_ofPred_eq, inner_sub_left, sub_eq_zero]
    rw [hrew]
    exact l121 hν (inner ℝ x ν)
  let refl : Space n → Space n := fun y => (2 : ℝ) • x - y
  have hmp : MeasurePreserving refl volume volume := measurePreserving_sub_left volume ((2 : ℝ) • x)
  have hpre : refl ⁻¹' (ball x r ∩ Hn) = ball x r ∩ Hp := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, Hp, Hn, mem_ofPred_eq, refl]
    have hsub : (2 : ℝ) • x - y - x = -(y - x) := by
      rw [two_smul]; abel
    rw [hsub, norm_neg, inner_neg_left, neg_lt_zero]
  have heq_vol : volume (ball x r ∩ Hp) = volume (ball x r ∩ Hn) := by
    rw [← hpre, hmp.measure_preimage (isOpen_ball.measurableSet.inter hHn_m).nullMeasurableSet]
  have hdisj : Disjoint (ball x r ∩ Hp) (ball x r ∩ Hn) := disjoint_left.mpr fun y h1 h2 =>
      lt_asymm (show 0 < inner ℝ (y - x) ν from h1.2) (show inner ℝ (y - x) ν < 0 from h2.2)
  have hunion : volume (ball x r) = volume (ball x r ∩ Hp) + volume (ball x r ∩ Hn) := by
    have hcov : ball x r = (ball x r ∩ Hp) ∪ (ball x r ∩ Hn) ∪ (ball x r ∩ H0) := by
      ext y
      simp only [mem_union, mem_inter_iff, Hp, Hn, H0, mem_ofPred_eq]
      constructor
      · intro hy
        rcases lt_trichotomy (inner ℝ (y - x) ν) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hy, hlt⟩)
        · exact Or.inr ⟨hy, heq⟩
        · exact Or.inl (Or.inl ⟨hy, hgt⟩)
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    have h0 : volume (ball x r ∩ H0) = 0 := measure_mono_null inter_subset_right hH0_zero
    have h1 : volume (ball x r) = volume ((ball x r ∩ Hp) ∪ (ball x r ∩ Hn)) := by
      refine le_antisymm ?_ (measure_mono (union_subset inter_subset_left inter_subset_left))
      calc volume (ball x r) = volume (((ball x r ∩ Hp) ∪ (ball x r ∩ Hn)) ∪ (ball x r ∩ H0)) := by
            rw [← hcov]
        _ ≤ volume ((ball x r ∩ Hp) ∪ (ball x r ∩ Hn)) + volume (ball x r ∩ H0) := measure_union_le _ _
        _ = volume ((ball x r ∩ Hp) ∪ (ball x r ∩ Hn)) := by rw [h0, add_zero]
    rw [h1, measure_union hdisj (isOpen_ball.measurableSet.inter hHn_m)]
  have hfin : volume (ball x r ∩ Hp) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  have hreal : volume.real (ball x r) = volume.real (ball x r ∩ Hp) + volume.real (ball x r ∩ Hn) := by
    dsimp only [Measure.real]
    rw [hunion, toReal_add hfin (heq_vol ▸ hfin)]
  have hreal_eq : volume.real (ball x r ∩ Hp) = volume.real (ball x r ∩ Hn) := by
    dsimp only [Measure.real]; rw [heq_vol]
  constructor <;> linarith
lemma l149 (A : Set (Space n)) (x : Space n) : ContinuousOn (fun r : ℝ => volume.real (A ∩ ball x r)) (Ioi (0 : ℝ)) := by
  have hvol_cont : ContinuousOn (fun r : ℝ => r ^ n * volume.real (ball (0 : Space n) 1)) (Ioi (0 : ℝ)) := ((continuous_pow n).mul continuous_const).continuousOn
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousOn_iff.mp hvol_cont r₀ hr₀ ε hε
  refine ⟨δ, hδ, fun r hr hdist => ?_⟩
  have hbound : |volume.real (A ∩ ball x r) - volume.real (A ∩ ball x r₀)| ≤
      |r ^ n * volume.real (ball (0 : Space n) 1) -
        r₀ ^ n * volume.real (ball (0 : Space n) 1)| := by
    have hdiff_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → volume.real (A ∩ ball x b) - volume.real (A ∩ ball x a) ≤ b ^ n * volume.real (ball (0 : Space n) 1) -
            a ^ n * volume.real (ball (0 : Space n) 1) := by
      intro a b ha hab
      rw [← l120 x ha, ← l120 x (lt_of_lt_of_le ha hab)]
      have hsub : A ∩ ball x a ⊆ A ∩ ball x b := inter_subset_inter_right A (ball_subset_ball hab)
      have hfin_b : volume (A ∩ ball x b) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
      have h1 : volume (A ∩ ball x b) ≤ volume (A ∩ ball x a) + volume (ball x b \ ball x a) := by
        calc volume (A ∩ ball x b) ≤ volume ((A ∩ ball x a) ∪ (ball x b \ ball x a)) := by
              refine measure_mono fun y hy => ?_
              by_cases hya : y ∈ ball x a
              · exact Or.inl ⟨hy.1, hya⟩
              · exact Or.inr ⟨hy.2, hya⟩
          _ ≤ volume (A ∩ ball x a) + volume (ball x b \ ball x a) := measure_union_le _ _
      have hfin_a : volume (A ∩ ball x a) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
      have hfin_sdiff : volume (ball x b \ ball x a) ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
      have hreal1 := toReal_mono (add_ne_top.mpr ⟨hfin_a, hfin_sdiff⟩) h1
      rw [toReal_add hfin_a hfin_sdiff] at hreal1
      have hsdiff : volume.real (ball x b \ ball x a) = volume.real (ball x b) - volume.real (ball x a) := measureReal_sdiff (ball_subset_ball hab) isOpen_ball.measurableSet measure_ball_lt_top.ne
      dsimp only [Measure.real] at hsdiff ⊢
      linarith
    rcases le_total r r₀ with hle | hle
    · have hmono : volume.real (A ∩ ball x r) ≤ volume.real (A ∩ ball x r₀) := measureReal_mono (inter_subset_inter_right A (ball_subset_ball hle)) (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
      have hpow : r ^ n * volume.real (ball (0 : Space n) 1) ≤ r₀ ^ n * volume.real (ball (0 : Space n) 1) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mem_Ioi.mp hr).le hle n) toReal_nonneg
      rw [abs_of_nonpos (sub_nonpos.mpr hmono), abs_of_nonpos (sub_nonpos.mpr hpow), neg_sub, neg_sub]
      exact hdiff_le hr hle
    · have hmono : volume.real (A ∩ ball x r₀) ≤ volume.real (A ∩ ball x r) := measureReal_mono (inter_subset_inter_right A (ball_subset_ball hle)) (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
      have hpow : r₀ ^ n * volume.real (ball (0 : Space n) 1) ≤ r ^ n * volume.real (ball (0 : Space n) 1) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mem_Ioi.mp hr₀).le hle n) toReal_nonneg
      rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hpow)]
      exact hdiff_le hr₀ hle
  rw [dist_eq]
  exact hbound.trans_lt (by simpa [dist_eq] using hδ_prop r hr hdist)
lemma l150 {A : Set (Space n)} (hA : MeasurableSet A) {x : Space n} (h0 : ¬ l142 A x) (h1 : ¬ l142 Aᶜ x) : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, δ * volume.real (ball x r) ≤ volume.real (A ∩ ball x r) ∧ δ * volume.real (ball x r) ≤ volume.real (Aᶜ ∩ ball x r) := by
  let f : ℝ → ℝ := fun r => volume.real (A ∩ ball x r) / volume.real (ball x r)
  have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) := by
    refine (l149 A x).div ?_ fun r hr => ?_
    · have heq : Set.EqOn (fun r : ℝ => volume.real (ball x r)) (fun r : ℝ => r ^ n * volume.real (ball (0 : Space n) 1)) (Ioi (0 : ℝ)) := fun r hr => l120 x hr
      exact (((continuous_pow n).mul continuous_const).continuousOn).congr heq
    · exact (toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).ne'
  have hcomp_sum : ∀ r : ℝ, 0 < r → volume.real (A ∩ ball x r) + volume.real (Aᶜ ∩ ball x r) = volume.real (ball x r) := by
    intro r hr
    have hunion : ball x r = (A ∩ ball x r) ∪ (Aᶜ ∩ ball x r) := by
      ext y; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
    have hdisj : Disjoint (A ∩ ball x r) (Aᶜ ∩ ball x r) := disjoint_left.mpr fun y h1 h2 => h2.1 h1.1
    have hfin1 : volume (A ∩ ball x r) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
    have hfin2 : volume (Aᶜ ∩ ball x r) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
    dsimp only [Measure.real]
    conv_rhs => rw [hunion, measure_union hdisj (hA.compl.inter isOpen_ball.measurableSet), toReal_add hfin1 hfin2]
  have hf_not0 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ δ₁ ≤ f r := by
    rw [l142, tendsto_nhds_zero] at h0
    push Not at h0
    obtain ⟨η, hη_pos, hη_bad⟩ := h0
    let δ₁ := min (1 / 4 : ℝ) (if η = ⊤ then 1 / 4 else η.toReal)
    have hδ₁_pos : 0 < δ₁ := by
      dsimp only [δ₁]
      refine lt_min (by norm_num) ?_
      split_ifs with htop
      · norm_num
      · exact toReal_pos hη_pos.ne' htop
    refine ⟨δ₁, hδ₁_pos, fun ε hε => ?_⟩
    rw [Filter.frequently_iff] at hη_bad
    obtain ⟨r, ⟨hr_pos, hr_dist⟩, hr_gt⟩ := hη_bad (inter_mem_nhdsWithin (Ioi (0 : ℝ)) (ball_mem_nhds 0 hε))
    rw [mem_ball, dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    refine ⟨r, hr_pos, hr_dist, ?_⟩
    have hBr_pos : 0 < volume.real (ball x r) := toReal_pos (measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
    have hfr_eq : ofReal (f r) = volume (ball x r ∩ A) / volume (ball x r) := by
      dsimp only [f]
      rw [inter_comm A, ofReal_div_of_pos hBr_pos]
      dsimp only [Measure.real]
      rw [ofReal_toReal (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne, ofReal_toReal measure_ball_lt_top.ne]
    have hδ₁_le : ofReal δ₁ ≤ η := by
      dsimp only [δ₁]
      split_ifs with htop
      · rw [htop]; exact le_top
      · calc ofReal (min (1 / 4 : ℝ) η.toReal) ≤ ofReal η.toReal := ofReal_le_ofReal (min_le_right _ _)
          _ = η := ofReal_toReal htop
    have h1 : ofReal δ₁ ≤ ofReal (f r) := hδ₁_le.trans (hfr_eq ▸ hr_gt.le)
    exact (ofReal_le_ofReal_iff (div_nonneg toReal_nonneg toReal_nonneg)).mp h1
  have hf_not1 : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < ε ∧ f r ≤ 1 - δ₂ := by
    rw [l142, tendsto_nhds_zero] at h1
    push Not at h1
    obtain ⟨η, hη_pos, hη_bad⟩ := h1
    let δ₂ := min (1 / 4 : ℝ) (if η = ⊤ then 1 / 4 else η.toReal)
    have hδ₂_pos : 0 < δ₂ := by
      dsimp only [δ₂]
      refine lt_min (by norm_num) ?_
      split_ifs with htop
      · norm_num
      · exact toReal_pos hη_pos.ne' htop
    refine ⟨δ₂, hδ₂_pos, fun ε hε => ?_⟩
    rw [Filter.frequently_iff] at hη_bad
    obtain ⟨r, ⟨hr_pos, hr_dist⟩, hr_gt⟩ := hη_bad (inter_mem_nhdsWithin (Ioi (0 : ℝ)) (ball_mem_nhds 0 hε))
    rw [mem_ball, dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    refine ⟨r, hr_pos, hr_dist, ?_⟩
    have hBr_pos : 0 < volume.real (ball x r) := toReal_pos (measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
    have hfc_eq : 1 - f r = volume.real (Aᶜ ∩ ball x r) / volume.real (ball x r) := by
      dsimp only [f]
      rw [one_sub_div hBr_pos.ne', ← hcomp_sum r hr_pos]
      ring
    have hfc_ofReal : ofReal (1 - f r) = volume (ball x r ∩ Aᶜ) / volume (ball x r) := by
      rw [hfc_eq, inter_comm Aᶜ, ofReal_div_of_pos hBr_pos]
      dsimp only [Measure.real]
      rw [ofReal_toReal (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne, ofReal_toReal measure_ball_lt_top.ne]
    have hδ₂_le : ofReal δ₂ ≤ η := by
      dsimp only [δ₂]
      split_ifs with htop
      · rw [htop]; exact le_top
      · calc ofReal (min (1 / 4 : ℝ) η.toReal) ≤ ofReal η.toReal := ofReal_le_ofReal (min_le_right _ _)
          _ = η := ofReal_toReal htop
    have hle : δ₂ ≤ 1 - f r := by
      have h2 : ofReal δ₂ ≤ ofReal (1 - f r) := hδ₂_le.trans (hfc_ofReal ▸ hr_gt.le)
      have hnn : 0 ≤ 1 - f r := by rw [hfc_eq]; positivity
      exact (ofReal_le_ofReal_iff hnn).mp h2
    linarith
  obtain ⟨δ₁, hδ₁, hr₁_ex⟩ := hf_not0
  obtain ⟨δ₂, hδ₂, hr₂_ex⟩ := hf_not1
  let δ := min (1 / 4 : ℝ) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min hδ₁ hδ₂)
  have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ_pos, ?_⟩
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hfr₁⟩ := hr₁_ex ε hε
  have hgood_of_f : ∀ r : ℝ, 0 < r → r < ε → δ ≤ f r → f r ≤ 1 - δ → ∃ r' ∈ U, δ * volume.real (ball x r') ≤ volume.real (A ∩ ball x r') ∧ δ * volume.real (ball x r') ≤ volume.real (Aᶜ ∩ ball x r') := by
    intro r hr_pos hr_lt hlo hhi
    have hBr_pos : 0 < volume.real (ball x r) := toReal_pos (measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
    have hmemU : r ∈ U := hε_sub ⟨by rw [mem_ball, dist_eq, sub_zero, abs_of_pos hr_pos]; exact hr_lt, hr_pos⟩
    refine ⟨r, hmemU, ?_, ?_⟩
    · exact (le_div_iff₀ hBr_pos).mp hlo
    · have h1 : volume.real (A ∩ ball x r) ≤ (1 - δ) * volume.real (ball x r) := (div_le_iff₀ hBr_pos).mp hhi
      linarith [hcomp_sum r hr_pos]
  by_cases hhi1 : f r₁ ≤ 1 - δ
  · exact hgood_of_f r₁ hr₁_pos hr₁_lt (hδ_le1.trans hfr₁) hhi1
  · obtain ⟨r₂, hr₂_pos, hr₂_lt, hfr₂⟩ := hr₂_ex r₁ hr₁_pos
    by_cases hlo2 : δ ≤ f r₂
    · exact hgood_of_f r₂ hr₂_pos (hr₂_lt.trans hr₁_lt) hlo2 (hfr₂.trans (by linarith))
    · have hcont_Icc : ContinuousOn f (Icc r₂ r₁) := hf_cont.mono fun t ht => lt_of_lt_of_le hr₂_pos ht.1
      have hmem : (1 / 2 : ℝ) ∈ Icc (f r₂) (f r₁) := ⟨by linarith, by linarith⟩
      obtain ⟨r, hrIcc, hfr⟩ := intermediate_value_Icc hr₂_lt.le hcont_Icc hmem
      exact hgood_of_f r (lt_of_lt_of_le hr₂_pos hrIcc.1) (lt_of_le_of_lt hrIcc.2 hr₁_lt) (by linarith) (by linarith)
lemma l151 (hn : 0 < n) {u' : Space n → ℝ} (hu' : Measurable u') {t q : ℝ}
    (ht : bvVar (l63 u' t) univ < ⊤)
    (hq : bvVar (l63 u' q) univ < ⊤) :
    let At := {y : Space n | t < u' y}
    let Aq := {y : Space n | q < u' y}
    let Dt := l88 u' t
    let Dq := l88 u' q
    let Badq := {x : Space n | ¬ l142 Aq x ∧ ¬ l142 Aqᶜ x ∧ x ∉ l129 Aq Dq}
    Dt.variation (l129 At Dt ∩ Badq) = 0 := by
  intro At Aq Dt Dq Badq
  have hAt_m : MeasurableSet At := measurableSet_lt measurable_const hu'
  have hAq_m : MeasurableSet Aq := measurableSet_lt measurable_const hu'
  have hDt_wd : HasFiniteWeakDerivative (At.indicator (fun _ => (1 : ℝ))) Dt := l90 (l67 hu'.aemeasurable t) ht
  have hDq_wd : HasFiniteWeakDerivative (Aq.indicator (fun _ => (1 : ℝ))) Dq := l90 (l67 hu'.aemeasurable q) hq
  have : IsFiniteMeasure Dt.variation := hDt_wd.1
  have : IsFiniteMeasure Dq.variation := hDq_wd.1
  let E := l129 At Dt ∩ Badq
  let Ek : ℕ → Set (Space n) := fun k =>
    {x ∈ E | ∃ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, Dt.variation (closedBall x r) ≤ ((k : ℝ≥0∞) • Dq.variation) (closedBall x r)}
  have hcov : E ⊆ ⋃ k : ℕ, Ek k := by
    intro x hx
    obtain ⟨R₀, hR₀, hupper⟩ := l134 hn hAt_m hDt_wd hx.1
    obtain ⟨δ, hδ_pos, hfreq⟩ := l150 hAq_m hx.2.1 hx.2.2.1
    let vol1 := volume.real (ball (0 : Space n) 1)
    have hvol1_pos : 0 < vol1 := toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    let C_n := 8 * (2 : ℝ) ^ n * vol1
    let K : ℕ := Nat.ceil (C_n * (2 : ℝ) ^ n / (δ ^ 2 * vol1))
    refine mem_iUnion.mpr ⟨K, hx, ?_⟩
    have hev_small : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < r ∧ r < R₀ := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨R₀, hR₀, fun r hr_dist hr_pos => ⟨hr_pos, ?_⟩⟩
      rwa [dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    refine (hfreq.and_eventually hev_small).mono fun r hr => ?_
    rcases hr with ⟨⟨hlo1, hlo2⟩, ⟨hr_pos, hr_lt⟩⟩
    have hpoin := l124 hAq_m hDq_wd x hr_pos
    have hBr_eq : volume.real (ball x r) = r ^ n * vol1 := l120 x hr_pos
    have hBr_pos : 0 < volume.real (ball x r) := by rw [hBr_eq]; positivity
    have hmul_lo : δ ^ 2 * (volume.real (ball x r)) ^ 2 ≤ (2 : ℝ) ^ n * r * volume.real (ball x r) * Dq.variation.real (ball x r) := by
      calc δ ^ 2 * (volume.real (ball x r)) ^ 2 = (δ * volume.real (ball x r)) * (δ * volume.real (ball x r)) := by ring
        _ ≤ volume.real (Aq ∩ ball x r) * volume.real (Aqᶜ ∩ ball x r) := mul_le_mul hlo1 hlo2 (by positivity) toReal_nonneg
        _ ≤ (2 : ℝ) ^ n * r * volume.real (ball x r) * Dq.variation.real (ball x r) := hpoin
    have hcancel : δ ^ 2 * (r ^ n * vol1) ≤ (2 : ℝ) ^ n * r * Dq.variation.real (ball x r) := by
      have h1 : (δ ^ 2 * volume.real (ball x r)) * volume.real (ball x r) ≤ ((2 : ℝ) ^ n * r * Dq.variation.real (ball x r)) * volume.real (ball x r) := by
        linarith
      have h2 := le_of_mul_le_mul_right h1 hBr_pos
      rwa [hBr_eq] at h2
    have hrn_eq : r ^ n = r ^ (n - 1) * r := by
      have hns : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hns, pow_succ]
    have hDq_lb : δ ^ 2 * vol1 * r ^ (n - 1) ≤ (2 : ℝ) ^ n * Dq.variation.real (closedBall x r) := by
      have h1 : (δ ^ 2 * vol1 * r ^ (n - 1)) * r ≤ ((2 : ℝ) ^ n * Dq.variation.real (ball x r)) * r := by
        rw [hrn_eq] at hcancel; linarith
      have h2 := le_of_mul_le_mul_right h1 hr_pos
      have h3 : Dq.variation.real (ball x r) ≤ Dq.variation.real (closedBall x r) := measureReal_mono ball_subset_closedBall (measure_ne_top _ _)
      have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      linarith [mul_le_mul_of_nonneg_left h3 h2n_nn]
    have hDt_ub : Dt.variation.real (closedBall x r) ≤ C_n * r ^ (n - 1) := hupper r hr_pos hr_lt
    have hK_ge : C_n * (2 : ℝ) ^ n / (δ ^ 2 * vol1) ≤ (K : ℝ) := le_ceil _
    have hreal_le : Dt.variation.real (closedBall x r) ≤ (K : ℝ) * Dq.variation.real (closedBall x r) := by
      have hden_pos : 0 < δ ^ 2 * vol1 := by positivity
      have hK_mul : C_n * (2 : ℝ) ^ n ≤ (K : ℝ) * (δ ^ 2 * vol1) := (div_le_iff₀ hden_pos).mp hK_ge
      have hstep : (δ ^ 2 * vol1) * Dt.variation.real (closedBall x r) ≤ (δ ^ 2 * vol1) * ((K : ℝ) * Dq.variation.real (closedBall x r)) := by
        calc (δ ^ 2 * vol1) * Dt.variation.real (closedBall x r) ≤ (δ ^ 2 * vol1) * (C_n * r ^ (n - 1)) := mul_le_mul_of_nonneg_left hDt_ub hden_pos.le
          _ = C_n * (δ ^ 2 * vol1 * r ^ (n - 1)) := by ring
          _ ≤ C_n * ((2 : ℝ) ^ n * Dq.variation.real (closedBall x r)) := mul_le_mul_of_nonneg_left hDq_lb (by positivity)
          _ = (C_n * (2 : ℝ) ^ n) * Dq.variation.real (closedBall x r) := by ring
          _ ≤ ((K : ℝ) * (δ ^ 2 * vol1)) * Dq.variation.real (closedBall x r) := mul_le_mul_of_nonneg_right hK_mul toReal_nonneg
          _ = (δ ^ 2 * vol1) * ((K : ℝ) * Dq.variation.real (closedBall x r)) := by ring
      exact le_of_mul_le_mul_left hstep hden_pos
    rw [Measure.smul_apply, smul_eq_mul, ← ofReal_toReal (measure_ne_top Dt.variation _), ← ofReal_toReal (measure_ne_top Dq.variation _), ← ofReal_natCast K, ← ofReal_mul (cast_nonneg K)]
    exact ofReal_le_ofReal hreal_le
  have hEk_null : ∀ k : ℕ, Dt.variation (Ek k) = 0 := by
    intro k
    have hfin_k : IsFiniteMeasure ((k : ℝ≥0∞) • Dq.variation) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact mul_lt_top (natCast_lt_top k) (measure_lt_top _ _)⟩
    let v := Besicovitch.vitaliFamily Dt.variation
    have hle := v.measure_le_of_frequently_le ((k : ℝ≥0∞) • Dq.variation) Measure.AbsolutelyContinuous.rfl (Ek k) fun x hx =>
        (Filter.frequently_map.mpr hx.2).filter_mono (Besicovitch.tendsto_filterAt Dt.variation x)
    have hsub : Ek k ⊆ (l129 Aq Dq)ᶜ := fun x hx => hx.1.2.2.2
    have h0 : ((k : ℝ≥0∞) • Dq.variation) (Ek k) = 0 := by
      rw [Measure.smul_apply, smul_eq_mul, measure_mono_null hsub (l130 hDq_wd), mul_zero]
    exact nonpos_iff_eq_zero.mp (hle.trans h0.le)
  exact measure_mono_null hcov (measure_iUnion_null hEk_null)
lemma l152 (hn : 0 < n) {u' : Space n → ℝ}
    {Du : VectorMeasure (Space n) (Space n)}
    (hu'_meas : Measurable u') (hu'_int : Integrable u' volume)
    (hu'_wd : HasFiniteWeakDerivative u' Du)
    {Q : Set ℝ} (hQ_dense : ∀ a b : ℝ, a < b → ∃ q ∈ Q, a < q ∧ q < b)
    {t : ℝ} (ht : bvVar (l63 u' t) univ < ⊤) :
    let At := {y : Space n | t < u' y}
    let Dt := l88 u' t
    let Ehi := {x ∈ l129 At Dt | ∀ q ∈ Q, l142 ({y : Space n | 0 < inner ℝ (y - x) (l12 Dt x)} ∩ {y | q < u' y}ᶜ) x}
    let Elo := {x ∈ l129 At Dt | ∀ q ∈ Q, l142 ({y : Space n | inner ℝ (y - x) (l12 Dt x) < 0} ∩ {y | q < u' y}) x}
    Dt.variation Ehi = 0 ∧ Dt.variation Elo = 0 := by
  intro At Dt Ehi Elo
  have hAt_m : MeasurableSet At := measurableSet_lt measurable_const hu'_meas
  have hDt_wd : HasFiniteWeakDerivative (At.indicator (fun _ => (1 : ℝ))) Dt := l90 (l67 hu'_meas.aemeasurable t) ht
  have : IsFiniteMeasure Du.variation := hu'_wd.1
  have : IsFiniteMeasure Dt.variation := hDt_wd.1
  let vol1 := volume.real (ball (0 : Space n) 1)
  have hvol1_pos : 0 < vol1 := toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C_n := 8 * (2 : ℝ) ^ n * vol1
  let K : ℕ := Nat.ceil (16 * C_n * (2 : ℝ) ^ n / vol1)
  have hbound_s : ∀ (S : Set (Space n)) (s : ℝ), S ⊆ l129 At Dt → bvVar (l63 u' s) univ < ⊤ → (∀ x ∈ S, ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, (1 / 4 : ℝ) * volume.real (ball x r) ≤ volume.real ({y | s < u' y} ∩ ball x r) ∧ (1 / 4 : ℝ) * volume.real (ball x r) ≤ volume.real ({y | s < u' y}ᶜ ∩ ball x r)) → Dt.variation S ≤ (K : ℝ≥0∞) * (l88 u' s).variation univ := by
    intro S s hS_sub hs hboth_ev
    let As := {y : Space n | s < u' y}
    let Ds := l88 u' s
    have hAs_m : MeasurableSet As := measurableSet_lt measurable_const hu'_meas
    have hDs_wd : HasFiniteWeakDerivative (As.indicator (fun _ => (1 : ℝ))) Ds := l90 (l67 hu'_meas.aemeasurable s) hs
    have : IsFiniteMeasure Ds.variation := hDs_wd.1
    have hfin_K : IsFiniteMeasure ((K : ℝ≥0∞) • Ds.variation) := ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact mul_lt_top (natCast_lt_top K) (measure_lt_top _ _)⟩
    let v := Besicovitch.vitaliFamily Dt.variation
    have hle := v.measure_le_of_frequently_le ((K : ℝ≥0∞) • Ds.variation) Measure.AbsolutelyContinuous.rfl S fun x hxS => by
        obtain ⟨R₀, hR₀, hupper⟩ := l134 hn hAt_m hDt_wd (hS_sub hxS)
        have hev_small : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, 0 < r ∧ r < R₀ := by
          rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
          refine ⟨R₀, hR₀, fun r hr_dist hr_pos => ⟨hr_pos, ?_⟩⟩
          rwa [dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
        have hev_le : ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, Dt.variation (closedBall x r) ≤ ((K : ℝ≥0∞) • Ds.variation) (closedBall x r) := by
          filter_upwards [hboth_ev x hxS, hev_small] with r ⟨hlo1, hlo2⟩ ⟨hr_pos, hr_lt⟩
          have hpoin := l124 hAs_m hDs_wd x hr_pos
          have hBr_eq : volume.real (ball x r) = r ^ n * vol1 := l120 x hr_pos
          have hBr_pos : 0 < volume.real (ball x r) := by
            rw [hBr_eq]; exact mul_pos (pow_pos hr_pos n) hvol1_pos
          have hmul_lo : (1 / 16 : ℝ) * (volume.real (ball x r)) ^ 2 ≤ (2 : ℝ) ^ n * r * volume.real (ball x r) * Ds.variation.real (ball x r) := by
            calc (1 / 16 : ℝ) * (volume.real (ball x r)) ^ 2 = ((1 / 4 : ℝ) * volume.real (ball x r)) * ((1 / 4 : ℝ) * volume.real (ball x r)) := by ring
              _ ≤ volume.real (As ∩ ball x r) * volume.real (Asᶜ ∩ ball x r) := mul_le_mul hlo1 hlo2 (by positivity) toReal_nonneg
              _ ≤ (2 : ℝ) ^ n * r * volume.real (ball x r) * Ds.variation.real (ball x r) := hpoin
          have hcancel : (1 / 16 : ℝ) * (r ^ n * vol1) ≤ (2 : ℝ) ^ n * r * Ds.variation.real (ball x r) := by
            have h1 : ((1 / 16 : ℝ) * volume.real (ball x r)) * volume.real (ball x r) ≤ ((2 : ℝ) ^ n * r * Ds.variation.real (ball x r)) * volume.real (ball x r) := by
              linarith
            have h2 := le_of_mul_le_mul_right h1 hBr_pos
            rwa [hBr_eq] at h2
          have hrn_eq : r ^ n = r ^ (n - 1) * r := by
            have hns : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
            conv_lhs => rw [hns, pow_succ]
          have hDs_lb : vol1 * r ^ (n - 1) ≤ 16 * (2 : ℝ) ^ n * Ds.variation.real (closedBall x r) := by
            have h1 : (vol1 * r ^ (n - 1)) * r ≤ (16 * (2 : ℝ) ^ n * Ds.variation.real (ball x r)) * r := by
              rw [hrn_eq] at hcancel; linarith
            have h2 := le_of_mul_le_mul_right h1 hr_pos
            have h3 : Ds.variation.real (ball x r) ≤ Ds.variation.real (closedBall x r) := measureReal_mono ball_subset_closedBall (measure_ne_top _ _)
            have h16_nn : (0 : ℝ) ≤ 16 * (2 : ℝ) ^ n := by positivity
            linarith [mul_le_mul_of_nonneg_left h3 h16_nn]
          have hDt_ub : Dt.variation.real (closedBall x r) ≤ C_n * r ^ (n - 1) := hupper r hr_pos hr_lt
          have hK_mul : 16 * C_n * (2 : ℝ) ^ n ≤ (K : ℝ) * vol1 := (div_le_iff₀ hvol1_pos).mp (le_ceil _)
          have hreal_le : Dt.variation.real (closedBall x r) ≤ (K : ℝ) * Ds.variation.real (closedBall x r) := by
            have hstep : vol1 * Dt.variation.real (closedBall x r) ≤ vol1 * ((K : ℝ) * Ds.variation.real (closedBall x r)) := by
              calc vol1 * Dt.variation.real (closedBall x r) ≤ vol1 * (C_n * r ^ (n - 1)) := mul_le_mul_of_nonneg_left hDt_ub hvol1_pos.le
                _ = C_n * (vol1 * r ^ (n - 1)) := by ring
                _ ≤ C_n * (16 * (2 : ℝ) ^ n * Ds.variation.real (closedBall x r)) := mul_le_mul_of_nonneg_left hDs_lb (by positivity)
                _ = (16 * C_n * (2 : ℝ) ^ n) * Ds.variation.real (closedBall x r) := by ring
                _ ≤ ((K : ℝ) * vol1) * Ds.variation.real (closedBall x r) := mul_le_mul_of_nonneg_right hK_mul toReal_nonneg
                _ = vol1 * ((K : ℝ) * Ds.variation.real (closedBall x r)) := by ring
            exact le_of_mul_le_mul_left hstep hvol1_pos
          rw [Measure.smul_apply, smul_eq_mul, ← ofReal_toReal (measure_ne_top Dt.variation _), ← ofReal_toReal (measure_ne_top Ds.variation _), ← ofReal_natCast K, ← ofReal_mul (cast_nonneg K)]
          exact ofReal_le_ofReal hreal_le
        exact (Filter.frequently_map.mpr hev_le.frequently).filter_mono (Besicovitch.tendsto_filterAt Dt.variation x)
    refine hle.trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (measure_mono (subset_univ _))
  have hzero_of_ae_Ioo : ∀ (c : ℝ≥0∞) (hbound : ∀ L : ℕ, ofReal ((L : ℝ) + 1) * c ≤ (K : ℝ≥0∞) * Du.variation univ), c = 0 := by
    intro c hbound
    by_contra hc
    have hpos : (0 : ℝ≥0∞) < c := pos_iff_ne_zero.mpr hc
    have hfin_rhs : (K : ℝ≥0∞) * Du.variation univ ≠ ⊤ := mul_ne_top (natCast_ne_top K) (measure_ne_top _ _)
    have hc_fin : c ≠ ⊤ := by
      intro htop
      have h0 := hbound 0
      rw [htop, Nat.cast_zero, zero_add, ofReal_one, one_mul] at h0
      exact hfin_rhs (top_unique h0)
    have hcreal : 0 < c.toReal := toReal_pos hc hc_fin
    let L : ℕ := Nat.ceil (((K : ℝ≥0∞) * Du.variation univ).toReal / c.toReal) + 1
    have hL := toReal_mono hfin_rhs (hbound L)
    rw [toReal_mul, toReal_ofReal (by positivity)] at hL
    have hgt : ((K : ℝ≥0∞) * Du.variation univ).toReal < ((L : ℝ) + 1) * c.toReal := by
      have h1 : ((K : ℝ≥0∞) * Du.variation univ).toReal / c.toReal < (L : ℝ) + 1 := by
        dsimp only [L]; push_cast
        linarith [le_ceil (((K : ℝ≥0∞) * Du.variation univ).toReal / c.toReal)]
      exact (div_lt_iff₀ hcreal).mp h1
    linarith
  have hae_good := l94 hu'_int hu'_wd
  have hcoarea_univ : ∫⁻ s : ℝ, (l88 u' s).variation univ = Du.variation univ := (l93 hu'_int hu'_wd MeasurableSet.univ).symm
  have hquarter_of_halfball : ∀ {ν : Space n} (_hν : ‖ν‖ = 1) {x : Space n} {H B : Set (Space n)}, (∀ r : ℝ, 0 < r → volume.real (ball x r ∩ H) = (1 / 2 : ℝ) * volume.real (ball x r)) → l142 (H ∩ Bᶜ) x → ∀ᶠ r in 𝓝[Ioi (0 : ℝ)] 0, (1 / 4 : ℝ) * volume.real (ball x r) ≤ volume.real (B ∩ ball x r) := by
    intro ν _hν x H B hH_half hdz
    have hev := hdz.eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 / 4 by norm_num))
    filter_upwards [self_mem_nhdsWithin, hev] with r hr_pos hr_lt
    have hBr_pos : 0 < volume (ball x r) := measure_ball_pos volume x hr_pos
    have hBr_fin : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have h1 : volume (ball x r ∩ (H ∩ Bᶜ)) < (1 / 4 : ℝ≥0∞) * volume (ball x r) := by
      rwa [div_lt_iff (Or.inl hBr_pos.ne') (Or.inl hBr_fin)] at hr_lt
    have hreal1 : volume.real (ball x r ∩ (H ∩ Bᶜ)) ≤ (1 / 4 : ℝ) * volume.real (ball x r) := by
      have hle := toReal_mono (mul_ne_top (by norm_num) hBr_fin) h1.le
      dsimp only [Measure.real]
      rw [toReal_mul] at hle
      have h14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
      rwa [h14] at hle
    have hcov : ball x r ∩ H ⊆ (B ∩ ball x r) ∪ (ball x r ∩ (H ∩ Bᶜ)) := by
      intro y hy
      by_cases hyB : y ∈ B
      · exact Or.inl ⟨hyB, hy.1⟩
      · exact Or.inr ⟨hy.1, hy.2, hyB⟩
    have hfin1 : volume (B ∩ ball x r) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
    have hfin2 : volume (ball x r ∩ (H ∩ Bᶜ)) ≠ ⊤ := (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
    have hsum := toReal_mono (add_ne_top.mpr ⟨hfin1, hfin2⟩) ((measure_mono hcov).trans (measure_union_le _ _))
    rw [toReal_add hfin1 hfin2] at hsum
    have hhalf := hH_half r hr_pos
    dsimp only [Measure.real] at hhalf hreal1 ⊢
    linarith
  refine ⟨hzero_of_ae_Ioo (Dt.variation Ehi) fun L => ?_, hzero_of_ae_Ioo (Dt.variation Elo) fun L => ?_⟩
  · have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ioo t (t + ((L : ℝ) + 1))), Dt.variation Ehi ≤ (K : ℝ≥0∞) * (l88 u' s).variation univ := by
      filter_upwards [ae_restrict_of_ae hae_good, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      obtain ⟨q, hqQ, hsq, _⟩ := hQ_dense s (s + 1) (by linarith)
      refine hbound_s Ehi s (fun _ hx => hx.1) hs fun x hx => ?_
      have hblow := l139 hn hAt_m hDt_wd hx.1
      have hhalf := fun (r : ℝ) (hr : 0 < r) => l148 hx.1.1 x hr
      have hdz_pos : l142 ({y | 0 < inner ℝ (y - x) (l12 Dt x)} ∩ {y | s < u' y}ᶜ) x := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx.2 q hqQ) (of_forall fun _ => bot_le) (of_forall fun r => ?_)
        refine div_le_div_right (measure_mono ?_) _
        intro y ⟨hyB, hyH, hyns⟩
        refine ⟨hyB, hyH, fun hyq => hyns (lt_trans hsq hyq)⟩
      have hdz_neg : l142 ({y | inner ℝ (y - x) (l12 Dt x) < 0} ∩ ({y | s < u' y}ᶜ)ᶜ) x := by
        rw [compl_compl]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hblow.2 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
        refine div_le_div_right (measure_mono ?_) _
        intro y ⟨hyB, hyH, hys⟩
        exact ⟨⟨hyB, hyH⟩, lt_trans hsIoo.1 hys⟩
      exact (hquarter_of_halfball hx.1.1 (fun r hr => (hhalf r hr).1) hdz_pos).and (hquarter_of_halfball hx.1.1 (fun r hr => (hhalf r hr).2) hdz_neg)
    calc ofReal ((L : ℝ) + 1) * Dt.variation Ehi = ∫⁻ _s in Ioo t (t + ((L : ℝ) + 1)), Dt.variation Ehi := by
          rw [lintegral_const, restrict_apply_univ, volume_Ioo]
          have : t + ((L : ℝ) + 1) - t = (L : ℝ) + 1 := by ring
          rw [this, mul_comm]
      _ ≤ ∫⁻ s in Ioo t (t + ((L : ℝ) + 1)), (K : ℝ≥0∞) * (l88 u' s).variation univ := lintegral_mono_ae hae_Ioo
      _ = (K : ℝ≥0∞) * ∫⁻ s in Ioo t (t + ((L : ℝ) + 1)), (l88 u' s).variation univ := lintegral_const_mul' _ _ (natCast_ne_top K)
      _ ≤ (K : ℝ≥0∞) * ∫⁻ s : ℝ, (l88 u' s).variation univ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = (K : ℝ≥0∞) * Du.variation univ := by rw [hcoarea_univ]
  · have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ioo (t - ((L : ℝ) + 1)) t), Dt.variation Elo ≤ (K : ℝ≥0∞) * (l88 u' s).variation univ := by
      filter_upwards [ae_restrict_of_ae hae_good, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      obtain ⟨q, hqQ, _, hqs⟩ := hQ_dense (s - 1) s (by linarith)
      refine hbound_s Elo s (fun _ hx => hx.1) hs fun x hx => ?_
      have hblow := l139 hn hAt_m hDt_wd hx.1
      have hhalf := fun (r : ℝ) (hr : 0 < r) => l148 hx.1.1 x hr
      have hdz_pos : l142 ({y | 0 < inner ℝ (y - x) (l12 Dt x)} ∩ {y | s < u' y}ᶜ) x := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hblow.1 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
        refine div_le_div_right (measure_mono ?_) _
        intro y ⟨hyB, hyH, hyns⟩
        exact ⟨⟨hyB, hyH⟩, fun hyt => hyns (lt_trans hsIoo.2 hyt)⟩
      have hdz_neg : l142 ({y | inner ℝ (y - x) (l12 Dt x) < 0} ∩ ({y | s < u' y}ᶜ)ᶜ) x := by
        rw [compl_compl]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx.2 q hqQ) (of_forall fun _ => bot_le) (of_forall fun r => ?_)
        refine div_le_div_right (measure_mono ?_) _
        intro y ⟨hyB, hyH, hys⟩
        exact ⟨hyB, hyH, lt_trans hqs hys⟩
      exact (hquarter_of_halfball hx.1.1 (fun r hr => (hhalf r hr).1) hdz_pos).and (hquarter_of_halfball hx.1.1 (fun r hr => (hhalf r hr).2) hdz_neg)
    calc ofReal ((L : ℝ) + 1) * Dt.variation Elo = ∫⁻ _s in Ioo (t - ((L : ℝ) + 1)) t, Dt.variation Elo := by
          rw [lintegral_const, restrict_apply_univ, volume_Ioo]
          have : t - (t - ((L : ℝ) + 1)) = (L : ℝ) + 1 := by ring
          rw [this, mul_comm]
      _ ≤ ∫⁻ s in Ioo (t - ((L : ℝ) + 1)) t, (K : ℝ≥0∞) * (l88 u' s).variation univ := lintegral_mono_ae hae_Ioo
      _ = (K : ℝ≥0∞) * ∫⁻ s in Ioo (t - ((L : ℝ) + 1)) t, (l88 u' s).variation univ := lintegral_const_mul' _ _ (natCast_ne_top K)
      _ ≤ (K : ℝ≥0∞) * ∫⁻ s : ℝ, (l88 u' s).variation univ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = (K : ℝ≥0∞) * Du.variation univ := by rw [hcoarea_univ]
lemma l153 {E₁ E₂ : Set (Space n)} {x ν₁ ν₂ : Space n}
    (hsub : E₁ ⊆ E₂) (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1)
    (h1 : l142 ({y : Space n | 0 < inner ℝ (y - x) ν₁} ∩ E₁ᶜ) x)
    (h2 : l142 ({y : Space n | inner ℝ (y - x) ν₂ < 0} ∩ E₂) x) :
    ν₁ = ν₂ := by
  by_contra hne
  let w : Space n := ν₁ - ν₂
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hin_lt : inner ℝ ν₁ ν₂ < 1 := by
    have hsq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ ν₁ ν₂ := by
      dsimp only [w]
      rw [norm_sub_sq_real, hν₁, hν₂]; ring
    have : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    linarith
  let W : Set (Space n) := {z : Space n | 0 < inner ℝ z ν₁ ∧ inner ℝ z ν₂ < 0}
  have hW_open : IsOpen W := by
    change IsOpen ({z : Space n | 0 < inner ℝ z ν₁} ∩ {z : Space n | inner ℝ z ν₂ < 0})
    exact (isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)).inter (isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const)
  let z₀ : Space n := (1 / (2 * ‖w‖)) • w
  have hz₀_W : z₀ ∈ W := by
    have hc : 0 < 1 / (2 * ‖w‖) := by positivity
    refine ⟨?_, ?_⟩
    · dsimp only [z₀, w]
      rw [inner_smul_left, conj_trivial, inner_sub_left, real_inner_self_eq_norm_sq, hν₁, one_pow, real_inner_comm ν₁ ν₂]
      exact mul_pos hc (sub_pos.mpr hin_lt)
    · dsimp only [z₀, w]
      rw [inner_smul_left, conj_trivial, inner_sub_left, real_inner_self_eq_norm_sq, hν₂, one_pow]
      exact mul_neg_of_pos_of_neg hc (sub_neg.mpr hin_lt)
  have hz₀_B : z₀ ∈ ball (0 : Space n) 1 := by
    rw [mem_ball, dist_zero_right]
    dsimp only [z₀]
    rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * ‖w‖))]
    have : 1 / (2 * ‖w‖) * ‖w‖ = 1 / 2 := by field_simp [hw_pos.ne']
    linarith
  have hWB_open : IsOpen (ball (0 : Space n) 1 ∩ W) := isOpen_ball.inter hW_open
  have hWB_pos : 0 < volume (ball (0 : Space n) 1 ∩ W) := hWB_open.measure_pos volume ⟨z₀, hz₀_B, hz₀_W⟩
  have hvol1_fin : volume (ball (0 : Space n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  let cW : ℝ≥0∞ := volume (ball (0 : Space n) 1 ∩ W) / volume (ball (0 : Space n) 1)
  have hcW_pos : 0 < cW := ENNReal.div_pos hWB_pos.ne' hvol1_fin
  have hconst_le : ∀ r : ℝ, 0 < r → cW ≤ volume (ball x r ∩ ({y | 0 < inner ℝ (y - x) ν₁} ∩ E₁ᶜ)) / volume (ball x r) + volume (ball x r ∩ ({y | inner ℝ (y - x) ν₂ < 0} ∩ E₂)) / volume (ball x r) := by
    intro r hr
    let Wr : Set (Space n) := ball x r ∩ {y : Space n | 0 < inner ℝ (y - x) ν₁ ∧ inner ℝ (y - x) ν₂ < 0}
    have hWr_meas : MeasurableSet Wr := by
      change MeasurableSet (ball x r ∩ ({y : Space n | 0 < inner ℝ (y - x) ν₁} ∩ {y : Space n | inner ℝ (y - x) ν₂ < 0}))
      exact isOpen_ball.measurableSet.inter ((measurableSet_lt measurable_const (Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const) continuous_const).measurable).inter (measurableSet_lt (Continuous.inner (𝕜 := ℝ) (continuous_id.sub continuous_const) continuous_const).measurable measurable_const))
    let T : Space n → Space n := fun z => x + r • z
    have hT_meas : Measurable T := measurable_const.add (measurable_id.const_smul r)
    have hpre : T ⁻¹' Wr = ball (0 : Space n) 1 ∩ W := by
      ext z
      simp only [mem_preimage, mem_inter_iff, Wr, W, mem_ball, dist_eq_norm, sub_zero, mem_ofPred_eq, T, add_sub_cancel_left, norm_smul, norm_eq_abs, abs_of_pos hr, inner_smul_left, conj_trivial]
      refine and_congr ?_ (and_congr ?_ ?_)
      · constructor
        · intro h; exact lt_of_mul_lt_mul_left (by simpa [mul_one] using h) hr.le
        · intro h; simpa [mul_one] using mul_lt_mul_of_pos_left h hr
      · exact ⟨fun h => pos_of_mul_pos_right h hr.le, fun h => mul_pos hr h⟩
      · exact ⟨fun h => (mul_neg_iff.mp h).resolve_right (fun h' => not_lt.mpr hr.le h'.1) |>.2, fun h => mul_neg_of_pos_of_neg hr h⟩
    have hvol_Wr : volume Wr = ofReal (r ^ n) * volume (ball (0 : Space n) 1 ∩ W) := by
      have h1 : Measure.map T volume Wr = volume (T ⁻¹' Wr) := map_apply hT_meas hWr_meas
      rw [l118 x hr, Measure.smul_apply, smul_eq_mul, hpre] at h1
      calc volume Wr = ofReal (r ^ n) * (ofReal ((r ^ n)⁻¹) * volume Wr) := by
            rw [← mul_assoc, ← ofReal_mul (pow_nonneg hr.le n), mul_inv_cancel₀ (pow_pos hr n).ne', ofReal_one, one_mul]
        _ = ofReal (r ^ n) * volume (ball (0 : Space n) 1 ∩ W) := by rw [h1]
    have hWr_ratio : volume Wr / volume (ball x r) = cW := by
      rw [hvol_Wr, l119 x hr]
      exact mul_div_mul_left _ _ (ofReal_pos.mpr (pow_pos hr n)).ne' ofReal_ne_top
    have hcov : Wr ⊆
        (ball x r ∩ ({y | 0 < inner ℝ (y - x) ν₁} ∩ E₁ᶜ)) ∪
        (ball x r ∩ ({y | inner ℝ (y - x) ν₂ < 0} ∩ E₂)) := by
      intro y hy
      by_cases hy1 : y ∈ E₁
      · exact Or.inr ⟨hy.1, hy.2.2, hsub hy1⟩
      · exact Or.inl ⟨hy.1, hy.2.1, hy1⟩
    rw [← hWr_ratio, ← ENNReal.add_div]
    exact div_le_div_right ((measure_mono hcov).trans (measure_union_le _ _)) _
  have hsum_lim : Tendsto (fun r =>
      volume (ball x r ∩ ({y | 0 < inner ℝ (y - x) ν₁} ∩ E₁ᶜ)) / volume (ball x r) + volume (ball x r ∩ ({y | inner ℝ (y - x) ν₂ < 0} ∩ E₂)) / volume (ball x r))
      (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa using h1.add h2
  have hcW_le0 : cW ≤ 0 := by
    refine ge_of_tendsto hsum_lim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hconst_le r hr
  exact not_lt_of_ge hcW_le0 hcW_pos
lemma l154 (hn : 0 < n) {u' : Space n → ℝ}
    {Du : VectorMeasure (Space n) (Space n)}
    (hu'_meas : Measurable u') (hu'_int : Integrable u' volume)
    (hu'_wd : HasFiniteWeakDerivative u' Du)
    {t : ℝ} (ht : bvVar (l63 u' t) univ < ⊤) :
    let Cu := {x : Space n | ∃ a : ℝ, IsApproximateLimitOn u' x univ a}
    (l88 u' t).variation (Cuᶜ \ approximateJumpSet u') = 0 := by
  intro Cu
  let Good : Set ℝ := {s : ℝ | bvVar (l63 u' s) univ < ⊤}
  have hGood_ae : volume Goodᶜ = 0 := ae_iff.mp (l94 hu'_int hu'_wd)
  have hex_good : ∀ p : ℚ × ℚ, p.1 < p.2 → ∃ s ∈ Good, (p.1 : ℝ) < s ∧ s < (p.2 : ℝ) := by
    intro p hp
    have hlt : (p.1 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp
    have hvol_pos : 0 < volume (Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ Good) := by
      have heq : volume (Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ Good) = volume (Ioo (p.1 : ℝ) (p.2 : ℝ)) := by
        refine le_antisymm (measure_mono inter_subset_left) ?_
        calc volume (Ioo (p.1 : ℝ) (p.2 : ℝ)) ≤ volume ((Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ Good) ∪ Goodᶜ) := measure_mono fun s hs => by by_cases h : s ∈ Good; exact Or.inl ⟨hs, h⟩; exact Or.inr h
          _ ≤ volume (Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ Good) + volume Goodᶜ := measure_union_le _ _
          _ = volume (Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ Good) := by rw [hGood_ae, add_zero]
      rw [heq, volume_Ioo]
      exact ofReal_pos.mpr (sub_pos.mpr hlt)
    have hne : (Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ Good).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, measure_empty] at hvol_pos
      exact lt_irrefl 0 hvol_pos
    obtain ⟨s, ⟨h1, h2⟩, hsG⟩ := hne
    exact ⟨s, hsG, h1, h2⟩
  let P := {p : ℚ × ℚ | p.1 < p.2}
  choose ξ hξ_good hξ_lo hξ_hi using fun p : P => hex_good p.1 p.2
  let Q : Set ℝ := Set.range ξ
  have hQ_count : Q.Countable := countable_range ξ
  have hQ_sub : Q ⊆ Good := by rintro _ ⟨p, rfl⟩; exact hξ_good p
  have hQ_dense : ∀ a b : ℝ, a < b → ∃ q ∈ Q, a < q ∧ q < b := by
    intro a b hab
    obtain ⟨p₁, ha1, h1b⟩ := exists_rat_btwn hab
    obtain ⟨p₂, h12, h2b⟩ := exists_rat_btwn h1b
    have hp : p₁ < p₂ := by exact_mod_cast h12
    exact ⟨ξ ⟨(p₁, p₂), hp⟩, mem_range_self _, lt_trans ha1 (hξ_lo ⟨(p₁, p₂), hp⟩), lt_trans (hξ_hi ⟨(p₁, p₂), hp⟩) h2b⟩
  let At := {y : Space n | t < u' y}
  let Dt := l88 u' t
  have hAt_m : MeasurableSet At := measurableSet_lt measurable_const hu'_meas
  have hDt_wd : HasFiniteWeakDerivative (At.indicator (fun _ => (1 : ℝ))) Dt := l90 (l67 hu'_meas.aemeasurable t) ht
  let Bad : ℝ → Set (Space n) := fun q =>
    {x : Space n | ¬ l142 {y | q < u' y} x ∧ ¬ l142 {y | q < u' y}ᶜ x ∧ x ∉ l129 {y | q < u' y} (l88 u' q)}
  let Ehi := {x ∈ l129 At Dt | ∀ q ∈ Q, l142 ({y : Space n | 0 < inner ℝ (y - x) (l12 Dt x)} ∩ {y | q < u' y}ᶜ) x}
  let Elo := {x ∈ l129 At Dt | ∀ q ∈ Q, l142 ({y : Space n | inner ℝ (y - x) (l12 Dt x) < 0} ∩ {y | q < u' y}) x}
  let Nt : Set (Space n) := (l129 At Dt)ᶜ ∪ (⋃ q ∈ Q, l129 At Dt ∩ Bad q) ∪ Ehi ∪ Elo
  have hNt_null : Dt.variation Nt = 0 := by
    have h1 : Dt.variation (l129 At Dt)ᶜ = 0 := l130 hDt_wd
    have h2 : Dt.variation (⋃ q ∈ Q, l129 At Dt ∩ Bad q) = 0 := (MeasureTheory.measure_biUnion_null_iff hQ_count).mpr fun q hq =>
        l151 hn hu'_meas ht (hQ_sub hq)
    have ⟨h3, h4⟩ := l152 hn hu'_meas hu'_int hu'_wd hQ_dense ht
    refine nonpos_iff_eq_zero.mp ?_
    calc Dt.variation Nt ≤ Dt.variation ((l129 At Dt)ᶜ ∪ (⋃ q ∈ Q, l129 At Dt ∩ Bad q) ∪ Ehi) + Dt.variation Elo := measure_union_le _ _
      _ ≤ (Dt.variation ((l129 At Dt)ᶜ ∪ (⋃ q ∈ Q, l129 At Dt ∩ Bad q)) + Dt.variation Ehi) + Dt.variation Elo := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ((Dt.variation (l129 At Dt)ᶜ + Dt.variation (⋃ q ∈ Q, l129 At Dt ∩ Bad q)) + Dt.variation Ehi) + Dt.variation Elo := add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
      _ = 0 := by rw [h1, h2, h3, h4]; simp
  refine measure_mono_null (fun x hx => ?_) hNt_null
  by_contra hxNt
  have hx_rb : x ∈ l129 At Dt := by
    by_contra hnot; exact hxNt (Or.inl (Or.inl (Or.inl hnot)))
  have hx_notBad : ∀ q ∈ Q, x ∉ Bad q := fun q hq hbad =>
    hxNt (Or.inl (Or.inl (Or.inr (mem_biUnion hq ⟨hx_rb, hbad⟩))))
  have hx_notHi : x ∉ Ehi := fun h => hxNt (Or.inl (Or.inr h))
  have hx_notLo : x ∉ Elo := fun h => hxNt (Or.inr h)
  let ν : Space n := l12 Dt x
  have hν : ‖ν‖ = 1 := hx_rb.1
  let Hpos : Set (Space n) := {y : Space n | 0 < inner ℝ (y - x) ν}
  let Hneg : Set (Space n) := {y : Space n | inner ℝ (y - x) ν < 0}
  have hblow_t := l139 hn hAt_m hDt_wd hx_rb
  have hblow_t1 : l142 (Hpos ∩ Atᶜ) x := by
    refine hblow_t.1.congr fun r => ?_
    congr 2; ext y
    simp only [Hpos, At, ν, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]; tauto
  have hblow_t2 : l142 (Hneg ∩ At) x := by
    refine hblow_t.2.congr fun r => ?_
    congr 2; ext y
    simp only [Hneg, At, ν, mem_inter_iff, mem_ofPred_eq]; tauto
  have hdich : ∀ q ∈ Q, (l142 (Hpos ∩ {y | q < u' y}ᶜ) x ∨ l142 (Hpos ∩ {y | q < u' y}) x) ∧ (l142 (Hneg ∩ {y | q < u' y}) x ∨ l142 (Hneg ∩ {y | q < u' y}ᶜ) x) := by
    intro q hq
    have hnb := hx_notBad q hq
    by_cases h0 : l142 {y | q < u' y} x
    · have hsub_p : l142 (Hpos ∩ {y | q < u' y}) x := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (of_forall fun _ => bot_le) (of_forall fun r => div_le_div_right (measure_mono (inter_subset_inter_right _ inter_subset_right)) _)
      have hsub_n : l142 (Hneg ∩ {y | q < u' y}) x := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (of_forall fun _ => bot_le) (of_forall fun r => div_le_div_right (measure_mono (inter_subset_inter_right _ inter_subset_right)) _)
      exact ⟨Or.inr hsub_p, Or.inl hsub_n⟩
    · by_cases h1 : l142 {y | q < u' y}ᶜ x
      · have hsub_p : l142 (Hpos ∩ {y | q < u' y}ᶜ) x := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (of_forall fun _ => bot_le) (of_forall fun r => div_le_div_right (measure_mono (inter_subset_inter_right _ inter_subset_right)) _)
        have hsub_n : l142 (Hneg ∩ {y | q < u' y}ᶜ) x := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (of_forall fun _ => bot_le) (of_forall fun r => div_le_div_right (measure_mono (inter_subset_inter_right _ inter_subset_right)) _)
        exact ⟨Or.inl hsub_p, Or.inr hsub_n⟩
      · have hx_rbq : x ∈ l129 {y | q < u' y} (l88 u' q) := by
          by_contra hnot; exact hnb ⟨h0, h1, hnot⟩
        have hAq_m : MeasurableSet {y : Space n | q < u' y} := measurableSet_lt measurable_const hu'_meas
        have hDq_wd : HasFiniteWeakDerivative ({y : Space n | q < u' y}.indicator (fun _ => (1 : ℝ))) (l88 u' q) := l90 (l67 hu'_meas.aemeasurable q) (hQ_sub hq)
        have hblow_q := l139 hn hAq_m hDq_wd hx_rbq
        have hblow_q1 : l142 ({y | 0 < inner ℝ (y - x) (l12 (l88 u' q) x)} ∩ {y | q < u' y}ᶜ) x := by
          refine hblow_q.1.congr fun r => ?_; congr 2; ext y; simp [inter_assoc]
        have hblow_q2 : l142 ({y | inner ℝ (y - x) (l12 (l88 u' q) x) < 0} ∩ {y | q < u' y}) x := by
          refine hblow_q.2.congr fun r => ?_; congr 2; ext y; simp [inter_assoc]
        have hν_eq : l12 (l88 u' q) x = ν := by
          rcases le_total t q with hle | hle
          · exact l153 (fun y hy => lt_of_le_of_lt hle hy) hx_rbq.1 hν hblow_q1 hblow_t2
          · exact (l153 (fun y hy => lt_of_le_of_lt hle hy) hν hx_rbq.1 hblow_t1 hblow_q2).symm
        rw [hν_eq] at hblow_q1 hblow_q2
        exact ⟨Or.inl hblow_q1, Or.inl hblow_q2⟩
  let Sp : Set ℝ := {q ∈ Q | l142 (Hpos ∩ {y | q < u' y}ᶜ) x}
  have hSp_ne : Sp.Nonempty := by
    obtain ⟨q, hqQ, _, hqt⟩ := hQ_dense (t - 1) t (by linarith)
    refine ⟨q, hqQ, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hblow_t1 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    exact div_le_div_right (measure_mono (by
      intro y ⟨hyB, hyH, hynq⟩; exact ⟨hyB, hyH, fun hyt => hynq (lt_trans hqt hyt)⟩)) _
  have hSp_bdd : BddAbove Sp := by
    have hex : ∃ q₀ ∈ Q, ¬ l142 (Hpos ∩ {y | q₀ < u' y}ᶜ) x := by
      by_contra hall
      push Not at hall
      exact hx_notHi ⟨hx_rb, hall⟩
    obtain ⟨q₀, hq₀Q, hq₀_not⟩ := hex
    refine ⟨q₀, fun q hq => ?_⟩
    by_contra hgt
    have hlt : q₀ < q := lt_of_not_ge hgt
    apply hq₀_not
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq.2 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    exact div_le_div_right (measure_mono (by
      intro y ⟨hyB, hyH, hyn0⟩; exact ⟨hyB, hyH, fun hyq => hyn0 (lt_trans hlt hyq)⟩)) _
  let a : ℝ := sSup Sp
  have hlim_pos : IsApproximateLimitOn u' x Hpos a := by
    intro ε hε
    obtain ⟨q₁, hq₁Q, hq₁_lo, hq₁_hi⟩ := hQ_dense (a - ε) a (by linarith)
    obtain ⟨q₂, hq₂Q, hq₂_lo, hq₂_hi⟩ := hQ_dense a (a + ε) (by linarith)
    have hq₁_in : l142 (Hpos ∩ {y | q₁ < u' y}ᶜ) x := by
      obtain ⟨q', hq'Sp, hlt'⟩ := (lt_csSup_iff hSp_bdd hSp_ne).mp hq₁_hi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'Sp.2 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      exact div_le_div_right (measure_mono (by
        intro y ⟨hyB, hyH, hyn1⟩; exact ⟨hyB, hyH, fun hyq' => hyn1 (lt_trans hlt' hyq')⟩)) _
    have hq₂_out : l142 (Hpos ∩ {y | q₂ < u' y}) x := by
      rcases (hdich q₂ hq₂Q).1 with hin | hout
      · exfalso
        have hle := le_csSup hSp_bdd ⟨hq₂Q, hin⟩
        linarith
      · exact hout
    have hsum : Tendsto (fun r =>
        volume (ball x r ∩ (Hpos ∩ {y | q₁ < u' y}ᶜ)) / volume (ball x r) + volume (ball x r ∩ (Hpos ∩ {y | q₂ < u' y})) / volume (ball x r))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by simpa using hq₁_in.add hq₂_out
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    rw [← ENNReal.add_div]
    refine div_le_div_right ((measure_mono ?_).trans (measure_union_le _ _)) _
    intro y ⟨⟨hyB, hyH⟩, hyε⟩
    simp only [mem_ofPred_eq, le_abs] at hyε
    rcases hyε with hge | hle
    · exact Or.inr ⟨hyB, hyH, by show q₂ < u' y; linarith⟩
    · exact Or.inl ⟨hyB, hyH, by simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; linarith⟩
  let Sm : Set ℝ := {q ∈ Q | l142 (Hneg ∩ {y | q < u' y}) x}
  have hSm_ne : Sm.Nonempty := by
    obtain ⟨q, hqQ, htq, _⟩ := hQ_dense t (t + 1) (by linarith)
    refine ⟨q, hqQ, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hblow_t2 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    exact div_le_div_right (measure_mono (by
      intro y ⟨hyB, hyH, hyq⟩; exact ⟨hyB, hyH, lt_trans htq hyq⟩)) _
  have hSm_bdd : BddBelow Sm := by
    have hex : ∃ q₀ ∈ Q, ¬ l142 (Hneg ∩ {y | q₀ < u' y}) x := by
      by_contra hall
      push Not at hall
      exact hx_notLo ⟨hx_rb, hall⟩
    obtain ⟨q₀, hq₀Q, hq₀_not⟩ := hex
    refine ⟨q₀, fun q hq => ?_⟩
    by_contra hlt
    have hgt : q < q₀ := lt_of_not_ge hlt
    apply hq₀_not
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq.2 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    exact div_le_div_right (measure_mono (by
      intro y ⟨hyB, hyH, hy0⟩; exact ⟨hyB, hyH, lt_trans hgt hy0⟩)) _
  let b : ℝ := sInf Sm
  have hlim_neg : IsApproximateLimitOn u' x Hneg b := by
    intro ε hε
    obtain ⟨q₁, hq₁Q, hq₁_lo, hq₁_hi⟩ := hQ_dense (b - ε) b (by linarith)
    obtain ⟨q₂, hq₂Q, hq₂_lo, hq₂_hi⟩ := hQ_dense b (b + ε) (by linarith)
    have hq₂_in : l142 (Hneg ∩ {y | q₂ < u' y}) x := by
      obtain ⟨q', hq'Sm, hlt'⟩ := (csInf_lt_iff hSm_bdd hSm_ne).mp hq₂_lo
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq'Sm.2 (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      exact div_le_div_right (measure_mono (by
        intro y ⟨hyB, hyH, hy2⟩; exact ⟨hyB, hyH, lt_trans hlt' hy2⟩)) _
    have hq₁_out : l142 (Hneg ∩ {y | q₁ < u' y}ᶜ) x := by
      rcases (hdich q₁ hq₁Q).2 with hin | hout
      · exfalso
        have hle := csInf_le hSm_bdd ⟨hq₁Q, hin⟩
        linarith
      · exact hout
    have hsum : Tendsto (fun r =>
        volume (ball x r ∩ (Hneg ∩ {y | q₁ < u' y}ᶜ)) / volume (ball x r) + volume (ball x r ∩ (Hneg ∩ {y | q₂ < u' y})) / volume (ball x r))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by simpa using hq₁_out.add hq₂_in
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    rw [← ENNReal.add_div]
    refine div_le_div_right ((measure_mono ?_).trans (measure_union_le _ _)) _
    intro y ⟨⟨hyB, hyH⟩, hyε⟩
    simp only [mem_ofPred_eq, le_abs] at hyε
    rcases hyε with hge | hle
    · exact Or.inr ⟨hyB, hyH, by show q₂ < u' y; linarith⟩
    · exact Or.inl ⟨hyB, hyH, by simp only [mem_compl_iff, mem_ofPred_eq, not_lt]; linarith⟩
  by_cases hab : a = b
  · apply hx.1
    refine ⟨a, fun ε hε => ?_⟩
    have hH0 : volume {y : Space n | inner ℝ (y - x) ν = 0} = 0 := by
      have hrew : {y : Space n | inner ℝ (y - x) ν = 0} = {y : Space n | inner ℝ y ν = inner ℝ x ν} := by
        ext y; simp only [mem_ofPred_eq, inner_sub_left, sub_eq_zero]
      rw [hrew]
      exact l121 hν (inner ℝ x ν)
    have hsum : Tendsto (fun r =>
        volume (ball x r ∩ Hpos ∩ {y | ε ≤ |u' y - a|}) / volume (ball x r) + volume (ball x r ∩ Hneg ∩ {y | ε ≤ |u' y - a|}) / volume (ball x r))
        (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
      simpa [hab] using (hlim_pos ε hε).add (hab ▸ hlim_neg ε hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (of_forall fun _ => bot_le) (of_forall fun r => ?_)
    rw [← ENNReal.add_div]
    refine div_le_div_right ?_ _
    have hcov : ball x r ∩ univ ∩ {y | ε ≤ |u' y - a|} ⊆
        ((ball x r ∩ Hpos ∩ {y | ε ≤ |u' y - a|}) ∪ (ball x r ∩ Hneg ∩ {y | ε ≤ |u' y - a|})) ∪
        {y : Space n | inner ℝ (y - x) ν = 0} := by
      intro y ⟨⟨hyB, _⟩, hyε⟩
      rcases lt_trichotomy (inner ℝ (y - x) ν) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨⟨hyB, hlt⟩, hyε⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inl ⟨⟨hyB, hgt⟩, hyε⟩)
    calc volume (ball x r ∩ univ ∩ {y | ε ≤ |u' y - a|}) ≤ volume (((ball x r ∩ Hpos ∩ {y | ε ≤ |u' y - a|}) ∪ (ball x r ∩ Hneg ∩ {y | ε ≤ |u' y - a|})) ∪ {y : Space n | inner ℝ (y - x) ν = 0}) := measure_mono hcov
      _ ≤ volume ((ball x r ∩ Hpos ∩ {y | ε ≤ |u' y - a|}) ∪ (ball x r ∩ Hneg ∩ {y | ε ≤ |u' y - a|})) + volume {y : Space n | inner ℝ (y - x) ν = 0} := measure_union_le _ _
      _ = volume ((ball x r ∩ Hpos ∩ {y | ε ≤ |u' y - a|}) ∪ (ball x r ∩ Hneg ∩ {y | ε ≤ |u' y - a|})) := by rw [hH0, add_zero]
      _ ≤ volume (ball x r ∩ Hpos ∩ {y | ε ≤ |u' y - a|}) + volume (ball x r ∩ Hneg ∩ {y | ε ≤ |u' y - a|}) := measure_union_le _ _
  · exact hx.2 ⟨ν, a, b, hν, hab, hlim_pos, hlim_neg⟩
theorem pf : ∀ n : ℕ, (0 < n → ∀ (u : Space n → ℝ) (Du : VectorMeasure (Space n) (Space n)), (Integrable u volume → HasFiniteWeakDerivative u Du → Du.variation (approximateJumpSet u) = 0 → IsPreciseRepresentative u → ∀ p : ℝ, Du.variation (u ⁻¹' {p}) = 0)) := by
  intro n hn u Du hu_int hu_wd hJump hPrec p
  have : IsFiniteMeasure Du.variation := hu_wd.1
  let u' : Space n → ℝ := hu_int.aemeasurable.mk u
  have hu'_meas : Measurable u' := hu_int.aemeasurable.measurable_mk
  have hu_ae : u =ᵐ[volume] u' := hu_int.aemeasurable.ae_eq_mk
  have hu'_int : Integrable u' volume := hu_int.congr hu_ae
  have hu'_wd : HasFiniteWeakDerivative u' Du := by
    refine ⟨hu_wd.1, fun φ hφ hcs => ?_⟩
    rw [← hu_wd.2 φ hφ hcs]
    refine integral_congr_ae ?_
    filter_upwards [hu_ae] with x hx
    rw [hx]
  let Bp : Set (Space n) := {x : Space n | IsApproximateLimitOn u' x univ p}
  let Cu : Set (Space n) := {x : Space n | ∃ a : ℝ, IsApproximateLimitOn u' x univ a}
  have hBp_meas : MeasurableSet Bp := l146 hu'_meas p
  have hCu_meas : MeasurableSet Cu := l147 hu'_meas
  obtain ⟨Jbor, hJ_sub, hJ_meas, hJ_zero⟩ := exists_measurable_superset_of_null hJump
  have hBp_zero : Du.variation Bp = 0 := by
    rw [l93 hu'_int hu'_wd hBp_meas]
    refine lintegral_eq_zero_iff (l92 hu'_meas.aemeasurable hBp_meas) |>.mpr ?_
    have hne_p : ∀ᵐ t : ℝ ∂volume, t ≠ p := by
      rw [ae_iff]
      simp
    filter_upwards [l94 hu'_int hu'_wd, hne_p] with t ht htp
    let At := {y : Space n | t < u' y}
    let Dt := l88 u' t
    have hAt_m : MeasurableSet At := measurableSet_lt measurable_const hu'_meas
    have hDt_wd : HasFiniteWeakDerivative (At.indicator (fun _ => (1 : ℝ))) Dt := l90 (l67 hu'_meas.aemeasurable t) ht
    refine measure_mono_null (fun x hxBp => ?_) (l130 hDt_wd)
    intro hx_rb
    obtain ⟨R₀, hR₀, hlo⟩ := l135 hn hAt_m hDt_wd hx_rb
    let vol1 := volume.real (ball (0 : Space n) 1)
    have hvol1_pos : 0 < vol1 := toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    let c0 : ℝ := ((1 / (24 * (n : ℝ))) ^ n) / vol1
    have hc0_pos : 0 < c0 := div_pos (pow_pos (div_pos zero_lt_one (mul_pos (by norm_num) (cast_pos.mpr hn))) n) hvol1_pos
    have hdz_contra : ∀ (E : Set (Space n)), (∀ r : ℝ, 0 < r → r < R₀ → ((1 / (24 * (n : ℝ))) ^ n) * r ^ n ≤ volume.real (E ∩ ball x r)) → ¬ l142 E x := by
      intro E hE_lo hdz
      have hle0 : ofReal c0 ≤ 0 := by
        refine ge_of_tendsto hdz ?_
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨R₀, hR₀, fun r hr_dist hr_pos => ?_⟩
        rw [dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
        have hBr_eq : volume.real (ball x r) = r ^ n * vol1 := l120 x hr_pos
        have hBr_pos : 0 < volume.real (ball x r) := by
          rw [hBr_eq]; exact mul_pos (pow_pos hr_pos n) hvol1_pos
        have h1 : c0 ≤ volume.real (E ∩ ball x r) / volume.real (ball x r) := by
          rw [le_div_iff₀ hBr_pos, hBr_eq]
          have h2 : c0 * (r ^ n * vol1) = ((1 / (24 * (n : ℝ))) ^ n) * r ^ n := by
            dsimp only [c0]; field_simp [hvol1_pos.ne']
          rw [h2]; exact hE_lo r hr_pos hr_dist
        have h2 := ofReal_le_ofReal h1
        rw [ofReal_div_of_pos hBr_pos] at h2
        dsimp only [Measure.real] at h2
        rw [ofReal_toReal (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne, ofReal_toReal measure_ball_lt_top.ne, inter_comm] at h2
        exact h2
      exact not_lt_of_ge hle0 (ofReal_pos.mpr hc0_pos)
    rcases lt_or_gt_of_ne htp with hlt | hgt
    · apply hdz_contra Atᶜ (fun r hr hrlt => (hlo r hr hrlt).2)
      have hlim := hxBp ((p - t) / 2) (by linarith)
      simp only [inter_univ] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      refine div_le_div_right (measure_mono (inter_subset_inter_right _ fun y hy => ?_)) _
      simp only [At, mem_compl_iff, mem_ofPred_eq, not_lt] at hy
      simp only [mem_ofPred_eq]
      have : (p - t) / 2 ≤ -(u' y - p) := by linarith
      exact this.trans (neg_le_abs _)
    · apply hdz_contra At (fun r hr hrlt => (hlo r hr hrlt).1)
      have hlim := hxBp ((t - p) / 2) (by linarith)
      simp only [inter_univ] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (of_forall fun _ => bot_le) (of_forall fun r => ?_)
      refine div_le_div_right (measure_mono (inter_subset_inter_right _ fun y hy => ?_)) _
      simp only [At, mem_ofPred_eq] at hy
      simp only [mem_ofPred_eq]
      have : (t - p) / 2 ≤ u' y - p := by linarith
      exact this.trans (le_abs_self _)
  have hSing_zero : Du.variation (Cuᶜ \ Jbor) = 0 := by
    rw [l93 hu'_int hu'_wd (hCu_meas.compl.diff hJ_meas)]
    refine lintegral_eq_zero_iff (l92 hu'_meas.aemeasurable (hCu_meas.compl.diff hJ_meas)) |>.mpr ?_
    filter_upwards [l94 hu'_int hu'_wd] with t ht
    have hsub : Cuᶜ \ Jbor ⊆ Cuᶜ \ approximateJumpSet u' := by
      rw [← l141 hu_ae]
      exact sdiff_subset_sdiff_right hJ_sub
    exact measure_mono_null hsub (l154 hn hu'_meas hu'_int hu'_wd ht)
  have hcov : u ⁻¹' {p} ⊆ Bp ∪ (Cuᶜ \ Jbor) ∪ Jbor := by
    intro x hx
    have hux : u x = p := mem_singleton_iff.mp hx
    by_cases hxC : x ∈ Cu
    · left; left
      obtain ⟨a, ha⟩ := hxC
      have hau : IsApproximateLimitOn u x univ a := (l140 hu_ae x univ a).mpr ha
      have hap : p = a := hux ▸ hPrec x a hau
      show IsApproximateLimitOn u' x univ p
      rwa [hap]
    · by_cases hxJ : x ∈ Jbor
      · right; exact hxJ
      · left; right; exact ⟨hxC, hxJ⟩
  refine nonpos_iff_eq_zero.mp ?_
  calc Du.variation (u ⁻¹' {p}) ≤ Du.variation (Bp ∪ (Cuᶜ \ Jbor) ∪ Jbor) := measure_mono hcov
    _ ≤ Du.variation (Bp ∪ (Cuᶜ \ Jbor)) + Du.variation Jbor := measure_union_le _ _
    _ ≤ (Du.variation Bp + Du.variation (Cuᶜ \ Jbor)) + Du.variation Jbor := add_le_add (measure_union_le _ _) le_rfl
    _ = 0 := by rw [hBp_zero, hSing_zero, hJ_zero]; simp
end MO389436
theorem OMA.solution : type_of% @OMA.S_mo_389436.main := MO389436.pf
