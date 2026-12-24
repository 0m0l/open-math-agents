import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H2_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H2.R1.H4.R4.H2.R1.H1.R1.H2.R1.H1` (Homogeneous `(10/3, 10/3)` Strichartz + gradient Duhamel construction `(∞,2)`, `(8,12/5)`, `(10/3,10/3)`).
Credit: @ssydyc2
-/

namespace DuhamelGradForH2Proof

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology


section RealInterpolation

/-- Layer-cake formula for `r`-th powers of nonnegative functions (`r > 0`). -/
lemma lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_m : AEMeasurable f μ)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal ((f x) ^ r) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f x} * ENNReal.ofReal (r * t ^ (r - 1)) := by
  have hg_int : ∀ t > (0 : ℝ), IntervalIntegrable (fun s : ℝ => r * s ^ (r - 1)) volume 0 t := by
    intro t ht
    have h1 : IntervalIntegrable (fun s : ℝ => s ^ (r - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact h1.const_mul r
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ r * t ^ (r - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hr.le (rpow_nonneg (le_of_lt ht) _)
  have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hf_nn) hf_m hg_int hg_nn
  convert hlc using 1
  refine lintegral_congr fun x => ?_
  congr 1
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
  field_simp [hr.ne']

/-- Integral of `t ^ (r - 3)` on `(0, B]` for `r > 2` and `B ≥ 0`. -/
lemma lintegral_Ioi_indicator_rpow {r B : ℝ} (hr : 2 < r) (hB : 0 ≤ B) :
    ∫⁻ t in Ioi (0 : ℝ),
      (if t ≤ B then ENNReal.ofReal (t ^ (r - 3)) else 0) =
      ENNReal.ofReal (B ^ (r - 2) / (r - 2)) := by
  have hsub : ∀ t : ℝ, (if t ≤ B then ENNReal.ofReal (t ^ (r - 3)) else 0) =
      (Iic B).indicator (fun t => ENNReal.ofReal (t ^ (r - 3))) t := fun t => by
    simp [Set.indicator]
  simp_rw [hsub]
  rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic B ∩ Ioi (0 : ℝ) = Ioc 0 B := Set.inter_comm _ _
  rw [hinter]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (r - 3)) volume 0 B :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hnn : ∀ t ∈ Ioc (0 : ℝ) B, 0 ≤ t ^ (r - 3) := fun t ht => rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
    (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
  congr 1
  rw [← intervalIntegral.integral_of_le hB, integral_rpow (Or.inl (by linarith))]
  have hrm : r - 3 + 1 = r - 2 := by ring
  rw [hrm, Real.zero_rpow (by linarith), sub_zero]

/-- Elementary real interpolation between strong `(1, ∞)` and strong `(2, 2)`
giving strong `(r', r)` for any `2 < r` (where `r' = r / (r - 1)`), on `L² ∩ L^{r'}`. -/
lemma real_interpolation_L1_L2 {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
    {T : (α → ℂ) → (α → ℂ)} {M r : ℝ} (hM : 0 < M) (hr : 2 < r)
    (hT_m : ∀ g : α → ℂ, AEStronglyMeasurable g μ → AEStronglyMeasurable (T g) μ)
    (hsub : ∀ f₁ f₂ : α → ℂ, MemLp f₁ 2 μ → MemLp f₂ 2 μ →
      ∀ᵐ x ∂μ, ‖T (f₁ + f₂) x‖ ≤ ‖T f₁ x‖ + ‖T f₂ x‖)
    (h1 : ∀ g : α → ℂ, Integrable g μ → MemLp g 2 μ → ∀ᵐ x ∂μ, ‖T g x‖ ≤ M * ∫ y, ‖g y‖ ∂μ)
    (h2 : ∀ g : α → ℂ, MemLp g 2 μ →
      ∫⁻ x, ENNReal.ofReal (‖T g x‖ ^ 2) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ)
    {f : α → ℂ} (hf_L2 : MemLp f 2 μ)
    (hf_int : Integrable (fun x => ‖f x‖ ^ (r / (r - 1))) μ) :
    ∫⁻ x, ENNReal.ofReal (‖T f x‖ ^ r) ∂μ ≤
      ENNReal.ofReal (4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) *
        (∫ x, ‖f x‖ ^ (r / (r - 1)) ∂μ) ^ (r - 1)) := by
  have hf_m : AEStronglyMeasurable f μ := hf_L2.aestronglyMeasurable
  have hTf_m : AEStronglyMeasurable (T f) μ := hT_m f hf_m
  set r' : ℝ := r / (r - 1) with hr'_def
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr'_gt1 : 1 < r' := by
    rw [hr'_def, one_lt_div hr1]; linarith
  have hr'_lt2 : r' < 2 := by
    rw [hr'_def, div_lt_iff₀ hr1]; linarith
  have hr'_sub1 : r' - 1 = 1 / (r - 1) := by
    rw [hr'_def]; field_simp [hr1.ne']; ring
  have h1_sub_r' : 1 - r' = -1 / (r - 1) := by
    rw [hr'_def]; field_simp [hr1.ne']; ring
  set A : ℝ := ∫ x, ‖f x‖ ^ r' ∂μ with hA_def
  have hA_nn : 0 ≤ A := integral_nonneg fun x => rpow_nonneg (norm_nonneg _) _
  by_cases hA0 : A = 0
  · have hfn_ae : (fun x => ‖f x‖ ^ r') =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => rpow_nonneg (norm_nonneg _) _) hf_int).mp hA0
    have hf_ae0 : f =ᵐ[μ] 0 := by
      filter_upwards [hfn_ae] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      by_contra hne
      have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr hne
      exact (rpow_pos_of_pos hpos r').ne' hx
    have hf_int1 : Integrable f μ := (integrable_zero α ℂ μ).congr hf_ae0.symm
    have hT0 : ∀ᵐ x ∂μ, ‖T f x‖ = 0 := by
      filter_upwards [h1 f hf_int1 hf_L2] with x hx
      have hint0 : ∫ y, ‖f y‖ ∂μ = 0 := by
        rw [integral_congr_ae (hf_ae0.mono fun y hy => show ‖f y‖ = (0 : ℝ) by simp [hy])]
        exact integral_zero _ _
      rw [hint0, mul_zero] at hx
      exact le_antisymm hx (norm_nonneg _)
    have hzero : ∫⁻ x, ENNReal.ofReal (‖T f x‖ ^ r) ∂μ = 0 := by
      rw [lintegral_eq_zero_iff' (hTf_m.norm.aemeasurable.pow_const r |>.ennreal_ofReal)]
      filter_upwards [hT0] with x hx
      simp [hx, Real.zero_rpow hr_pos.ne']
    rw [hzero]; exact bot_le
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  rw [lintegral_rpow_eq_lintegral_meas_lt μ (fun x => norm_nonneg _) hTf_m.norm.aemeasurable hr_pos]
  let c : ℝ → ℝ := fun t => (2 * M * A / t) ^ (r - 1)
  have hc_pos : ∀ {t : ℝ}, 0 < t → 0 < c t := fun {t} ht =>
    rpow_pos_of_pos (by positivity) _
  have hc_pow : ∀ {t : ℝ}, 0 < t → (c t) ^ (1 - r') * A = t / (2 * M) := by
    intro t ht
    have hbase : 0 < 2 * M * A / t := by positivity
    dsimp only [c]
    rw [← rpow_mul hbase.le, h1_sub_r']
    have hexp : (r - 1) * (-1 / (r - 1)) = -1 := by field_simp [hr1.ne']
    rw [hexp, rpow_neg_one, inv_div]
    field_simp [hM.ne', hA_pos.ne', ht.ne']
  have hmeas_bound : ∀ t ∈ Ioi (0 : ℝ),
      μ {x | t < ‖T f x‖} ≤
        ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x, (if ‖f x‖ ≤ c t then ENNReal.ofReal (‖f x‖ ^ 2) else 0) ∂μ := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hct_pos : 0 < c t := hc_pos ht_pos
    let f0 := hf_m.mk f
    have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
    have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
    let S : Set α := {x | c t < ‖f0 x‖}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hf0_m.norm.measurable
    let f₁ : α → ℂ := fun x => if x ∈ S then f x else 0
    let f₂ : α → ℂ := fun x => if x ∈ S then 0 else f x
    have hf_split : f = f₁ + f₂ := by
      ext x; simp only [Pi.add_apply, f₁, f₂]; split_ifs <;> simp
    have hf₁_m : AEStronglyMeasurable f₁ μ := by
      refine (hf_m.indicator hS).congr ?_
      exact Eventually.of_forall fun x => by simp [f₁, Set.indicator]
    have hf₂_m : AEStronglyMeasurable f₂ μ := by
      refine (hf_m.indicator hS.compl).congr ?_
      exact Eventually.of_forall fun x => by simp [f₂, Set.indicator]
    have hf₁_dom : ∀ᵐ x ∂μ, ‖f₁ x‖ ≤ (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
      filter_upwards [hf0_ae] with x hx
      simp only [f₁, S, Set.mem_ofPred_eq, ← hx]
      split_ifs with hlt
      · have h1le : 1 ≤ (‖f x‖ / c t) ^ (r' - 1) :=
          one_le_rpow (by rw [one_le_div hct_pos]; exact hlt.le) (by linarith)
        have hfx_pos : 0 < ‖f x‖ := hct_pos.trans hlt
        rw [div_rpow hfx_pos.le hct_pos.le, one_le_div (rpow_pos_of_pos hct_pos _)] at h1le
        have hmul := mul_le_mul_of_nonneg_left h1le (rpow_nonneg hct_pos.le (1 - r'))
        rw [← rpow_add hct_pos, show (1 - r') + (r' - 1) = 0 by ring, rpow_zero] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul hfx_pos.le
        rw [mul_one] at hmul2
        calc ‖f x‖ ≤ ‖f x‖ * ((c t) ^ (1 - r') * ‖f x‖ ^ (r' - 1)) := hmul2
          _ = (c t) ^ (1 - r') * (‖f x‖ ^ (1 : ℝ) * ‖f x‖ ^ (r' - 1)) := by
              rw [rpow_one]; ring
          _ = (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
              rw [← rpow_add hfx_pos, show (1 : ℝ) + (r' - 1) = r' by ring]
      · rw [norm_zero]; exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
    have hf₁_int : Integrable f₁ μ :=
      (hf_int.const_mul ((c t) ^ (1 - r'))).mono' hf₁_m hf₁_dom
    have hf₁_int_le : M * ∫ y, ‖f₁ y‖ ∂μ ≤ t / 2 := by
      have hint_le : ∫ y, ‖f₁ y‖ ∂μ ≤ (c t) ^ (1 - r') * A := by
        calc ∫ y, ‖f₁ y‖ ∂μ ≤ ∫ y, (c t) ^ (1 - r') * ‖f y‖ ^ r' ∂μ :=
              integral_mono_ae hf₁_int.norm (hf_int.const_mul _) hf₁_dom
          _ = (c t) ^ (1 - r') * A := integral_const_mul _ _
      calc M * ∫ y, ‖f₁ y‖ ∂μ ≤ M * ((c t) ^ (1 - r') * A) :=
            mul_le_mul_of_nonneg_left hint_le hM.le
        _ = M * (t / (2 * M)) := by rw [hc_pow ht_pos]
        _ = t / 2 := by field_simp [hM.ne']
    have hf₂_dom : ∀ᵐ x ∂μ, ‖f₂ x‖ ^ 2 ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' := by
      filter_upwards [hf0_ae] with x hx
      simp only [f₂, S, Set.mem_ofPred_eq, ← hx]
      split_ifs with hlt
      · rw [norm_zero, zero_pow (by norm_num)]
        exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
      · push Not at hlt
        by_cases hfx0 : ‖f x‖ = 0
        · rw [hfx0, zero_pow (by norm_num), Real.zero_rpow (by linarith), mul_zero]
        · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
          have hpow : ‖f x‖ ^ (2 - r') ≤ (c t) ^ (2 - r') :=
            rpow_le_rpow hfx_pos.le hlt (by linarith)
          calc ‖f x‖ ^ 2 = ‖f x‖ ^ (2 : ℝ) := (rpow_natCast _ 2).symm
            _ = ‖f x‖ ^ (2 - r') * ‖f x‖ ^ r' := by
                rw [← rpow_add hfx_pos, show (2 - r') + r' = 2 by ring]
            _ ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' :=
                mul_le_mul_of_nonneg_right hpow (rpow_nonneg hfx_pos.le _)
    have hf₂_int : Integrable (fun x => ‖f₂ x‖ ^ 2) μ := by
      refine (hf_int.const_mul ((c t) ^ (2 - r'))).mono' ?_ ?_
      · exact (hf₂_m.norm.pow 2)
      · filter_upwards [hf₂_dom] with x hx
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx
    have hf₁_L2 : MemLp f₁ 2 μ := by
      refine (hf_L2.indicator hS).ae_eq ?_
      exact Eventually.of_forall fun x => by simp [f₁, Set.indicator]
    have hf₂_L2 : MemLp f₂ 2 μ := by
      refine (hf_L2.indicator hS.compl).ae_eq ?_
      exact Eventually.of_forall fun x => by simp [f₂, Set.indicator]
    have hae_sub : ∀ᵐ x ∂μ, t < ‖T f x‖ → (t / 2) ^ 2 ≤ ‖T f₂ x‖ ^ 2 := by
      filter_upwards [hsub f₁ f₂ hf₁_L2 hf₂_L2, h1 f₁ hf₁_int hf₁_L2] with x htr hT1 hlt
      rw [← hf_split] at htr
      have hT1' : ‖T f₁ x‖ ≤ t / 2 := hT1.trans hf₁_int_le
      have hT2 : t / 2 ≤ ‖T f₂ x‖ := by linarith
      exact pow_le_pow_left₀ (by linarith) hT2 2
    have hμ_le : μ {x | t < ‖T f x‖} ≤ μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := by
      apply measure_mono_ae
      filter_upwards [hae_sub] with x hx hlt
      exact ENNReal.ofReal_le_ofReal (hx hlt)
    have hmarkov : ENNReal.ofReal ((t / 2) ^ 2) *
        μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} ≤
        ∫⁻ x, ENNReal.ofReal (‖T f₂ x‖ ^ 2) ∂μ :=
      mul_meas_ge_le_lintegral₀ ((hT_m f₂ hf₂_m).norm.pow 2 |>.aemeasurable.ennreal_ofReal) _
    have h4t : ENNReal.ofReal (4 / t ^ 2) * ENNReal.ofReal ((t / 2) ^ 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1 : (4 / t ^ 2) * (t / 2) ^ 2 = 1 := by field_simp [ht_pos.ne']; norm_num
      rw [h1, ENNReal.ofReal_one]
    have hstep1 : μ {x | t < ‖T f x‖} ≤
        ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f₂ x‖ ^ 2) ∂μ := by
      calc μ {x | t < ‖T f x‖}
          ≤ μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := hμ_le
        _ = 1 * μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := (one_mul _).symm
        _ = ENNReal.ofReal (4 / t ^ 2) * (ENNReal.ofReal ((t / 2) ^ 2) *
              μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)}) := by
              rw [← mul_assoc, h4t]
        _ ≤ ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x, ENNReal.ofReal (‖T f₂ x‖ ^ 2) ∂μ :=
              mul_le_mul' le_rfl hmarkov
        _ ≤ ENNReal.ofReal (4 / t ^ 2) * ∫⁻ x, ENNReal.ofReal (‖f₂ x‖ ^ 2) ∂μ :=
              mul_le_mul' le_rfl (h2 f₂ hf₂_L2)
    refine hstep1.trans (mul_le_mul' le_rfl (le_of_eq (lintegral_congr_ae ?_)))
    filter_upwards [hf0_ae] with x hx
    simp only [f₂, S, Set.mem_ofPred_eq, ← hx]
    by_cases hle : ‖f x‖ ≤ c t
    · rw [if_neg (not_lt.mpr hle), if_pos hle]
    · rw [if_pos (lt_of_not_ge hle), if_neg hle, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]
  -- Now integrate over t ∈ Ioi 0 and apply Tonelli
  let f0 := hf_m.mk f
  have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
  have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
  have h1_step : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
        (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) ∂μ := by
    refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun t ht => ?_)
    have ht_pos : 0 < t := ht
    have hm := hmeas_bound t ht
    have hmul : μ {x | t < ‖T f x‖} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
        (ENNReal.ofReal (4 / t ^ 2) *
          ∫⁻ x, (if ‖f x‖ ≤ c t then ENNReal.ofReal (‖f x‖ ^ 2) else 0) ∂μ) *
        ENNReal.ofReal (r * t ^ (r - 1)) := by gcongr
    refine hmul.trans_eq ?_
    rw [mul_comm (ENNReal.ofReal (4 / t ^ 2)), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), mul_comm _ (ENNReal.ofReal _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hf0_ae] with x hx
    rw [hx]
    split_ifs
    · rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hpow : t ^ (r - 1) / t ^ 2 = t ^ (r - 3) := by
        rw [← rpow_natCast t 2, ← rpow_sub ht_pos]
        congr 1; ring
      calc (4 / t ^ 2 * (r * t ^ (r - 1))) * ‖f0 x‖ ^ 2
          = 4 * r * (t ^ (r - 1) / t ^ 2) * ‖f0 x‖ ^ 2 := by ring
        _ = 4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2 := by rw [hpow]
    · simp
  refine h1_step.trans ?_
  have hmeas_prod : Measurable (fun p : ℝ × α =>
      if ‖f0 p.2‖ ≤ c p.1 then ENNReal.ofReal (4 * r * p.1 ^ (r - 3) * ‖f0 p.2‖ ^ 2) else 0) := by
    have hc_m : Measurable c :=
      ((measurable_const.div measurable_id).pow_const (r - 1))
    have hset : MeasurableSet {p : ℝ × α | ‖f0 p.2‖ ≤ c p.1} :=
      measurableSet_le (hf0_m.norm.measurable.comp measurable_snd) (hc_m.comp measurable_fst)
    have hval : Measurable (fun p : ℝ × α =>
        ENNReal.ofReal (4 * r * p.1 ^ (r - 3) * ‖f0 p.2‖ ^ 2)) :=
      (((measurable_const.mul (measurable_fst.pow_const (r - 3))).mul
        ((hf0_m.norm.measurable.comp measurable_snd).pow_const 2))).ennreal_ofReal
    exact hval.ite hset measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hinner : ∀ x : α,
      ∫⁻ t in Ioi (0 : ℝ),
        (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) =
      ENNReal.ofReal (4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r') := by
    intro x
    by_cases hx0 : ‖f0 x‖ = 0
    · simp [hx0, Real.zero_rpow (show r' ≠ 0 by linarith)]
    have hx_pos : 0 < ‖f0 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    set B : ℝ := 2 * M * A * ‖f0 x‖ ^ (1 - r') with hB_def
    have hB_pos : 0 < B := by positivity
    have hiff : ∀ t ∈ Ioi (0 : ℝ), (‖f0 x‖ ≤ c t ↔ t ≤ B) := by
      intro t ht
      have ht_pos : 0 < t := ht
      dsimp only [c, B]
      constructor
      · intro hle
        have h1 := rpow_le_rpow hx_pos.le hle (inv_nonneg.mpr hr1.le)
        rw [← rpow_mul (by positivity), mul_inv_cancel₀ hr1.ne', rpow_one] at h1
        rw [le_div_iff₀ ht_pos] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hx_pos.le (-1 / (r - 1)))
        rw [mul_right_comm, ← rpow_add hx_pos, show (r - 1)⁻¹ + -1 / (r - 1) = 0 by field_simp [hr1.ne']; ring,
          rpow_zero, one_mul] at h2
        simpa [h1_sub_r'] using h2
      · intro hle
        have h1 : ‖f0 x‖ ^ (1 / (r - 1)) ≤ 2 * M * A / t := by
          rw [le_div_iff₀ ht_pos]
          have h2 := mul_le_mul_of_nonneg_right hle (rpow_nonneg hx_pos.le (1 / (r - 1)))
          rw [mul_assoc, ← rpow_add hx_pos, h1_sub_r',
            show -1 / (r - 1) + 1 / (r - 1) = 0 by ring, rpow_zero, mul_one] at h2
          linarith [mul_comm t (‖f0 x‖ ^ (1 / (r - 1)))]
        have h2 := rpow_le_rpow (rpow_nonneg hx_pos.le _) h1 hr1.le
        rw [← rpow_mul hx_pos.le, one_div_mul_cancel hr1.ne', rpow_one] at h2
        exact h2
    have hcongr : ∫⁻ t in Ioi (0 : ℝ),
        (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) =
        ENNReal.ofReal (4 * r * ‖f0 x‖ ^ 2) *
          ∫⁻ t in Ioi (0 : ℝ), (if t ≤ B then ENNReal.ofReal (t ^ (r - 3)) else 0) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hiff t ht]
      by_cases hle : t ≤ B
      · rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [if_neg hle, if_neg hle, mul_zero]
    rw [hcongr, lintegral_Ioi_indicator_rpow hr hB_pos.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hB_def, mul_rpow (by positivity) (rpow_nonneg hx_pos.le _), ← rpow_mul hx_pos.le]
    have hexp : 2 + (1 - r') * (r - 2) = r' := by
      rw [hr'_def]; field_simp [hr1.ne']; ring
    calc 4 * r * ‖f0 x‖ ^ 2 * ((2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ ((1 - r') * (r - 2)) / (r - 2))
        = 4 * r / (r - 2) * (2 * M * A) ^ (r - 2) *
          (‖f0 x‖ ^ 2 * ‖f0 x‖ ^ ((1 - r') * (r - 2))) := by ring
      _ = 4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r' := by
          rw [← rpow_natCast ‖f0 x‖ 2, ← rpow_add hx_pos, show ((2 : ℕ) : ℝ) + (1 - r') * (r - 2) = r' by
            norm_num; exact hexp]
  simp_rw [hinner]
  have hconst_out : ∫⁻ x, ENNReal.ofReal (4 * r / (r - 2) * (2 * M * A) ^ (r - 2) * ‖f0 x‖ ^ r') ∂μ =
      ENNReal.ofReal (4 * r / (r - 2) * (2 * M * A) ^ (r - 2)) *
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r') ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hf0_ae] with x hx
    rw [hx, ← ENNReal.ofReal_mul (by positivity)]
  rw [hconst_out, ← ofReal_integral_eq_lintegral_ofReal hf_int
    (Eventually.of_forall fun x => rpow_nonneg (norm_nonneg _) _),
    ← hA_def, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  rw [mul_rpow (by positivity) hA_pos.le, mul_rpow (by norm_num) hM.le]
  have hApow : A ^ (r - 2) * A = A ^ (r - 1) := by
    calc A ^ (r - 2) * A = A ^ (r - 2) * A ^ (1 : ℝ) := by rw [rpow_one]
      _ = A ^ ((r - 2) + 1) := (rpow_add hA_pos _ _).symm
      _ = A ^ (r - 1) := by congr 1; ring
  calc 4 * r / (r - 2) * (2 ^ (r - 2) * M ^ (r - 2) * A ^ (r - 2)) * A
      = 4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) * (A ^ (r - 2) * A) := by ring
    _ = 4 * r * 2 ^ (r - 2) / (r - 2) * M ^ (r - 2) * A ^ (r - 1) := by rw [hApow]

end RealInterpolation

section HardyLittlewoodSobolev1D

/-- 1D Riesz potential in `ℝ≥0∞` for `α ∈ (0, 1)`. -/
noncomputable def riesz1D (α : ℝ) (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (|t - s| ^ (-α)) * g s

lemma measurable_riesz1D (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (riesz1D α g) := by
  unfold riesz1D
  have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| ^ (-α)) * g p.2) :=
    ((((measurable_fst.sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
      (hg.comp measurable_snd))
  exact h1.lintegral_prod_right'

/-- Local kernel integral: `∫⁻ u in |u| ≤ R, |u|^{-α} = 2 / (1 - α) * R ^ (1 - α)`. -/
lemma lintegral_abs_rpow_le {α R : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∫⁻ u : ℝ, (if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0) =
      ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) := by
  have hsub : ∀ u : ℝ, (if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0) =
      (Icc (-R) R).indicator (fun u => ENNReal.ofReal (|u| ^ (-α))) u := fun u => by
    simp [Set.indicator, abs_le]
  simp_rw [hsub]
  rw [lintegral_indicator measurableSet_Icc]
  have hsplit : ∫⁻ u in Icc (-R) R, ENNReal.ofReal (|u| ^ (-α)) =
      (∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α))) +
      (∫⁻ u in Ioc 0 R, ENNReal.ofReal (|u| ^ (-α))) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (neg_nonpos.mpr hR.le) hR.le]
  rw [hsplit]
  have hpos_int : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
      ENNReal.ofReal (R ^ (1 - α) / (1 - α)) := by
    have hcongr : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (u ^ (-α)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [abs_of_pos hu.1]
    rw [hcongr]
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-α)) volume 0 R :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => rpow_nonneg hu.1.le _)]
    congr 1
    rw [← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith))]
    rw [show -α + 1 = 1 - α by ring, Real.zero_rpow (by linarith), sub_zero]
  have hneg_int : ∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α)) =
      ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) := by
    have h1 : ∫⁻ u in Ioc (-R) 0, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioo (-R) 0, ENNReal.ofReal (|u| ^ (-α)) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    have h2 : ∫⁻ u in Ioc (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) =
        ∫⁻ u in Ioo (0 : ℝ) R, ENNReal.ofReal (|u| ^ (-α)) := by
      rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))).symm]
    rw [h1, h2, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, Set.mem_Ioo, abs_neg]
    by_cases h : 0 < u ∧ u < R
    · rw [if_pos ⟨by linarith, by linarith⟩, if_pos h]
    · have h' : ¬(-R < -u ∧ -u < 0) := fun ⟨ha, hb⟩ => h ⟨by linarith, by linarith⟩
      rw [if_neg h', if_neg h]
  rw [hneg_int, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Outer kernel integral: `∫⁻ u in |u| > R, |u| ^ (-β) = 2 / (β - 1) * R ^ (1 - β)` for `β > 1`. -/
lemma lintegral_abs_rpow_gt {β R : ℝ} (hβ : 1 < β) (hR : 0 < R) :
    ∫⁻ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
      ENNReal.ofReal (2 / (β - 1) * R ^ (1 - β)) := by
  have hsub : ∀ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
      (Iio (-R) ∪ Ioi R).indicator (fun u => ENNReal.ofReal (|u| ^ (-β))) u := fun u => by
    simp only [Set.indicator, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    by_cases h : R < u ∨ R < -u
    · have h' : u < -R ∨ R < u := by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
      rw [if_pos h, if_pos h']
    · have h' : ¬(u < -R ∨ R < u) := by
        rintro (h1 | h2)
        · exact h (Or.inr (by linarith))
        · exact h (Or.inl h2)
      rw [if_neg h, if_neg h']
  simp_rw [hsub]
  rw [lintegral_indicator (measurableSet_Iio.union measurableSet_Ioi),
    lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun u hu1 hu2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hu1 hu2; linarith)]
  have hpos : ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) =
      ENNReal.ofReal (R ^ (1 - β) / (β - 1)) := by
    have hcongr : ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) =
        ∫⁻ u in Ioi R, ENNReal.ofReal (u ^ (-β)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [abs_of_pos (hR.trans hu)]
    rw [hcongr]
    have hint : IntegrableOn (fun u : ℝ => u ^ (-β)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hR
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => rpow_nonneg (hR.trans hu).le _)]
    congr 1
    rw [integral_Ioi_rpow_of_lt (by linarith) hR]
    rw [show -β + 1 = 1 - β by ring]
    field_simp [show β - 1 ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]
    ring
  have hneg : ∫⁻ u in Iio (-R), ENNReal.ofReal (|u| ^ (-β)) =
      ∫⁻ u in Ioi R, ENNReal.ofReal (|u| ^ (-β)) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi, abs_neg]
    by_cases h : R < u
    · rw [if_pos (by linarith), if_pos h]
    · rw [if_neg (by linarith), if_neg h]
  rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Young's convolution inequality `L¹ * L^p → L^p` in `ℝ≥0∞` for `1 ≤ p`. -/
lemma young_L1_Lp_ennreal {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p ≤ (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
  by_cases hp1 : p = 1
  · subst hp1
    simp only [ENNReal.rpow_one]
    have hm : Measurable (fun p : ℝ × ℝ => K (p.1 - p.2) * g p.2) :=
      (hK.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * g s = (∫⁻ u, K u) * g s := fun s => by
      have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
      rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
    simp_rw [hshift]
    rw [lintegral_const_mul _ hg]
  have hp_gt1 : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  set p' : ℝ := p / (p - 1)
  have hp_conj : p.HolderConjugate p' := Real.holderConjugate_iff.mpr ⟨hp_gt1, by
    dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
  have hpoint : ∀ t : ℝ,
      (∫⁻ s, K (t - s) * g s) ^ p ≤
        (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := by
    intro t
    have hsplit : ∀ s : ℝ, K (t - s) * g s =
        (K (t - s) ^ (1 / p')) * (K (t - s) ^ (1 / p) * g s) := fun s => by
      rw [← mul_assoc]
      congr 1
      have hp'_pos : 0 < p' := hp_conj.symm.pos
      have hadd : K (t - s) ^ (1 / p' + 1 / p) = K (t - s) ^ (1 / p') * K (t - s) ^ (1 / p) :=
        ENNReal.rpow_add_of_nonneg (x := K (t - s)) (1 / p') (1 / p) (by positivity) (by positivity)
      rw [← hadd, show 1 / p' + 1 / p = 1 by
          rw [add_comm, one_div, one_div]; exact hp_conj.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    simp_rw [hsplit]
    have hm1 : AEMeasurable (fun s => K (t - s) ^ (1 / p')) volume :=
      ((hK.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
    have hm2 : AEMeasurable (fun s => K (t - s) ^ (1 / p) * g s) volume :=
      (((hK.comp (measurable_const.sub measurable_id)).pow_const _).mul hg).aemeasurable
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp_conj.symm hm1 hm2
    have hH' := ENNReal.rpow_le_rpow hH (by linarith : 0 ≤ p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)] at hH'
    have h1 : ((∫⁻ s, (K (t - s) ^ (1 / p')) ^ p') ^ (1 / p')) ^ p =
        (∫⁻ u, K u) ^ (p - 1) := by
      have hp'_pos : 0 < p' := hp_conj.symm.pos
      have hp'_ne : p' ≠ 0 := hp'_pos.ne'
      have hpow : ∀ s, (K (t - s) ^ (1 / p')) ^ p' = K (t - s) := fun s => by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'_ne, ENNReal.rpow_one]
      simp_rw [hpow]
      rw [lintegral_sub_left_eq_self K t, ← ENNReal.rpow_mul]
      congr 1
      dsimp only [p']; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
    have h2 : ((∫⁻ s, (K (t - s) ^ (1 / p) * g s) ^ p) ^ (1 / p)) ^ p =
        ∫⁻ s, K (t - s) * (g s) ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
      refine lintegral_congr fun s => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by linarith), ENNReal.rpow_one]
    rw [h1, h2] at hH'
    exact hH'
  calc ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p
      ≤ ∫⁻ t, (∫⁻ u, K u) ^ (p - 1) * ∫⁻ s, K (t - s) * (g s) ^ p := lintegral_mono hpoint
    _ = (∫⁻ u, K u) ^ (p - 1) * ∫⁻ t, ∫⁻ s, K (t - s) * (g s) ^ p := by
        rw [lintegral_const_mul _]
        exact ((hK.comp (measurable_fst.sub measurable_snd)).mul
          ((hg.pow_const p).comp measurable_snd)).lintegral_prod_right'
    _ = (∫⁻ u, K u) ^ (p - 1) * ((∫⁻ u, K u) * ∫⁻ s, (g s) ^ p) := by
        congr 1
        have hm : Measurable (fun q : ℝ × ℝ => K (q.1 - q.2) * (g q.2) ^ p) :=
          (hK.comp (measurable_fst.sub measurable_snd)).mul ((hg.pow_const p).comp measurable_snd)
        rw [lintegral_lintegral_swap hm.aemeasurable]
        have hshift : ∀ s : ℝ, ∫⁻ t, K (t - s) * (g s) ^ p = (∫⁻ u, K u) * (g s) ^ p := fun s => by
          have hm_s : Measurable (fun t : ℝ => K (t - s)) := hK.comp (measurable_id.sub measurable_const)
          rw [lintegral_mul_const _ hm_s, lintegral_sub_right_eq_self K s]
        simp_rw [hshift]
        rw [lintegral_const_mul _ (hg.pow_const p)]
    _ = (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
        rw [← mul_assoc]
        congr 1
        have hadd : (∫⁻ u, K u) ^ ((p - 1) + 1) = (∫⁻ u, K u) ^ (p - 1) * (∫⁻ u, K u) ^ (1 : ℝ) :=
          ENNReal.rpow_add_of_nonneg (x := ∫⁻ u, K u) (p - 1) 1 (by linarith) zero_le_one
        rw [show (∫⁻ u, K u) ^ p = (∫⁻ u, K u) ^ ((p - 1) + 1) by rw [sub_add_cancel],
          hadd, ENNReal.rpow_one]


/-- Layer-cake formula directly in `ℝ≥0∞` for `q > 0`. -/
lemma lintegral_rpow_eq_lintegral_meas_lt_ennreal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] {F : α → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, (F x) ^ q ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ), μ {x | ENNReal.ofReal lam < F x} *
        ENNReal.ofReal (q * lam ^ (q - 1)) := by
  have hpoint : ∀ y : ℝ≥0∞,
      y ^ q = ∫⁻ lam in Ioi (0 : ℝ),
        (if ENNReal.ofReal lam < y then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) := by
    intro y
    rcases eq_or_ne y ⊤ with rfl | hy_top
    · rw [ENNReal.top_rpow_of_pos hq]
      have hall : ∀ lam ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal lam < (⊤ : ℝ≥0∞) then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
          ENNReal.ofReal (q * lam ^ (q - 1)) := fun lam _ => if_pos ENNReal.ofReal_lt_top
      rw [setLIntegral_congr_fun measurableSet_Ioi hall]
      symm; rw [eq_top_iff]
      refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c ⊤ with hc_top | _
      · set B : ℝ := (c.toReal + 1) ^ (1 / q) + 1
        have hB_pos : 0 < B := by positivity
        have hle : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (q * lam ^ (q - 1)) ≤
            ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (q * lam ^ (q - 1)) :=
          lintegral_mono_set Ioc_subset_Ioi_self
        have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 B :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
        have hval : ∫⁻ lam in Ioc (0 : ℝ) B, ENNReal.ofReal (q * lam ^ (q - 1)) =
            ENNReal.ofReal (B ^ q) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint.1
            (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
              mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
          congr 1
          rw [← intervalIntegral.integral_of_le hB_pos.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
          field_simp [hq.ne']
        have hlt : c < ENNReal.ofReal (B ^ q) := by
          rw [← ENNReal.ofReal_toReal hc_top.ne]
          apply ENNReal.ofReal_lt_ofReal_iff (rpow_pos_of_pos hB_pos q) |>.mpr
          have h1 : (c.toReal + 1) ^ (1 / q) < B := by dsimp [B]; linarith
          have h2 : c.toReal + 1 < B ^ q := by
            calc c.toReal + 1 = ((c.toReal + 1) ^ (1 / q)) ^ q := by
                  rw [← rpow_mul (by positivity), one_div_mul_cancel hq.ne', rpow_one]
              _ < B ^ q := rpow_lt_rpow (by positivity) h1 hq
          linarith
        exact hlt.trans_le (hval ▸ hle)
      · exact False.elim (not_lt.mpr (le_refl ⊤) (lt_of_le_of_lt (by assumption) hc))
    · set a : ℝ := y.toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have hy_eq : y = ENNReal.ofReal a := (ENNReal.ofReal_toReal hy_top).symm
      rw [hy_eq, ENNReal.ofReal_rpow_of_nonneg ha_nn hq.le]
      have hsub : ∀ lam ∈ Ioi (0 : ℝ),
          (if ENNReal.ofReal lam < ENNReal.ofReal a then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
          (Iio a).indicator (fun lam => ENNReal.ofReal (q * lam ^ (q - 1))) lam := fun lam hlam => by
        simp only [Set.indicator, Set.mem_Iio]
        have hiff : ENNReal.ofReal lam < ENNReal.ofReal a ↔ lam < a := by
          constructor
          · intro h
            by_contra hge
            push Not at hge
            exact not_le.mpr h (ENNReal.ofReal_le_ofReal hge)
          · intro h
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hlam h)).mpr h
        simp only [hiff]
      rw [setLIntegral_congr_fun measurableSet_Ioi hsub,
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := Set.inter_comm _ _
      rw [hinter, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
      have hint : IntervalIntegrable (fun s : ℝ => q * s ^ (q - 1)) volume 0 a :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
      rw [← ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs =>
          mul_nonneg hq.le (rpow_nonneg hs.1.le _))]
      congr 1
      rw [← intervalIntegral.integral_of_le ha_nn, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hq.ne', sub_zero]
      field_simp [hq.ne']
  have hmeas_prod : Measurable (fun p : α × ℝ =>
      if ENNReal.ofReal p.2 < F p.1 then ENNReal.ofReal (q * p.2 ^ (q - 1)) else 0) := by
    have hset : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < F p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hF.comp measurable_fst)
    have hval : Measurable (fun p : α × ℝ => ENNReal.ofReal (q * p.2 ^ (q - 1))) :=
      ((measurable_const.mul (measurable_snd.pow_const (q - 1))).ennreal_ofReal)
    exact hval.ite hset measurable_const
  calc ∫⁻ x, (F x) ^ q ∂μ
      = ∫⁻ x, (∫⁻ lam in Ioi (0 : ℝ),
          if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) ∂μ :=
          lintegral_congr fun x => hpoint (F x)
    _ = ∫⁻ lam in Ioi (0 : ℝ), (∫⁻ x,
          (if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) ∂μ) :=
          lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Ioi (0 : ℝ))) hmeas_prod.aemeasurable
    _ = ∫⁻ lam in Ioi (0 : ℝ), μ {x | ENNReal.ofReal lam < F x} *
          ENNReal.ofReal (q * lam ^ (q - 1)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun lam _ => ?_
          have hmset : MeasurableSet {x : α | ENNReal.ofReal lam < F x} :=
            measurableSet_lt measurable_const hF
          have hind : ∀ x : α,
              (if ENNReal.ofReal lam < F x then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
              {x : α | ENNReal.ofReal lam < F x}.indicator
                (fun _ => ENNReal.ofReal (q * lam ^ (q - 1))) x := fun x => by
            simp [Set.indicator]
          simp_rw [hind]
          rw [lintegral_indicator hmset, setLIntegral_const, mul_comm]



/- ### 2. General 1D HLS `riesz1D_strong_gen` (`0 < α < 1`, `1 / α < q`) -/

lemma lintegral_Ioo_rpow {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    ∫⁻ x in Ioo (0 : ℝ) B, ENNReal.ofReal (x ^ (β - 1)) = ENNReal.ofReal (B ^ β / β) := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (β - 1)) volume 0 B :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hion : IntegrableOn (fun x : ℝ => x ^ (β - 1)) (Ioc 0 B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mp hint
  have hion' : IntegrableOn (fun x : ℝ => x ^ (β - 1)) (Ioo 0 B) volume :=
    hion.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hion'
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => rpow_nonneg hx.1.le _),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hB.le,
    integral_rpow (Or.inl (by linarith))]
  simp only [sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

lemma lintegral_Ioi_rpow_neg {β B : ℝ} (hβ : 0 < β) (hB : 0 < B) :
    ∫⁻ x in Ioi B, ENNReal.ofReal (x ^ (-1 - β)) = ENNReal.ofReal (B ^ (-β) / β) := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-1 - β)) (Ioi B) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hB
  rw [← ofReal_integral_eq_lintegral_ofReal h1
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => rpow_nonneg (hB.trans hx).le _),
    integral_Ioi_rpow_of_lt (by linarith) hB]
  congr 1
  have h2 : -1 - β + 1 = -β := by ring
  rw [h2]; field_simp [hβ.ne']

lemma riesz1D_weak_one_gen {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {M : ℝ} (hM : 0 < M) (hg1 : ∫⁻ s, g s ≤ ENNReal.ofReal M) {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ≤
      ENNReal.ofReal (4 * 2 ^ (1 / α - 1) / (1 - α) * (M / lam) ^ (1 / α)) := by
  set R : ℝ := (2 * M / lam) ^ (1 / α) with hR_def
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0
  let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-α)) else 0
  have hK₁_m : Measurable K₁ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have hsplit : ∀ t : ℝ, riesz1D α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
    intro t
    have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
      (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [riesz1D, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [K₁, K₂]
    by_cases hle : |t - s| ≤ R
    · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hK₂_le : ∀ s, K₂ (t - s) ≤ ENNReal.ofReal (R ^ (-α)) := fun s => by
      simp only [K₂]; split_ifs with hgt
      · exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith))
      · exact bot_le
    calc ∫⁻ s, K₂ (t - s) * g s
        ≤ ∫⁻ s, ENNReal.ofReal (R ^ (-α)) * g s := lintegral_mono fun s => mul_le_mul' (hK₂_le s) le_rfl
      _ = ENNReal.ofReal (R ^ (-α)) * ∫⁻ s, g s := lintegral_const_mul _ hg
      _ ≤ ENNReal.ofReal (R ^ (-α)) * ENNReal.ofReal M := mul_le_mul' le_rfl hg1
      _ = ENNReal.ofReal (R ^ (-α) * M) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (lam / 2) := by
          congr 1; rw [hR_def, ← rpow_mul (by positivity)]
          have hexp : 1 / α * (-α) = -1 := by field_simp [hα0.ne']
          rw [hexp, rpow_neg_one, inv_div]; field_simp [hM.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    by_contra hlt; push Not at hlt
    have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
        ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := add_le_add hlt.le (houter t)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
    exact not_le.mpr ht hsum
  have hm_conv : Measurable (fun t => ∫⁻ s, K₁ (t - s) * g s) :=
    ((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable (ENNReal.ofReal (lam / 2))
  have hyoung := young_L1_Lp_ennreal hK₁_m hg le_rfl
  simp only [ENNReal.rpow_one] at hyoung
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal (2 / lam) * ENNReal.ofReal (lam / 2) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), show 2 / lam * (lam / 2) = 1 by field_simp [hlam.ne'],
      ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
    _ = ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (lam / 2) *
          volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (2 / lam) * ∫⁻ t, ∫⁻ s, K₁ (t - s) * g s := mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal (2 / lam) * ((∫⁻ u, K₁ u) * ∫⁻ s, g s) := mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) * ENNReal.ofReal M) := by
          rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hg1)
    _ = ENNReal.ofReal (4 * 2 ^ (1 / α - 1) / (1 - α) * (M / lam) ^ (1 / α)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [hR_def, ← rpow_mul (by positivity)]
          have hexp : 1 / α * (1 - α) = 1 / α - 1 := by field_simp [hα0.ne']
          rw [hexp, mul_div_assoc, mul_rpow (by norm_num) (by positivity)]
          have hpow : (M / lam) ^ (1 / α - 1) * (M / lam) = (M / lam) ^ (1 / α) := by
            calc (M / lam) ^ (1 / α - 1) * (M / lam)
                = (M / lam) ^ (1 / α - 1) * (M / lam) ^ (1 : ℝ) := by rw [rpow_one]
              _ = (M / lam) ^ (1 / α) := by rw [← rpow_add (by positivity), sub_add_cancel]
          calc 2 / lam * (2 / (1 - α) * (2 ^ (1 / α - 1) * (M / lam) ^ (1 / α - 1)) * M)
              = 4 * 2 ^ (1 / α - 1) / (1 - α) * ((M / lam) ^ (1 / α - 1) * (M / lam)) := by ring
            _ = 4 * 2 ^ (1 / α - 1) / (1 - α) * (M / lam) ^ (1 / α) := by rw [hpow]

lemma riesz1D_weak_p1_gen {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / α < q) :
    let p₁ : ℝ := (1 - α + 1 / (2 * q))⁻¹
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      ∀ (M : ℝ), 0 < M → ∫⁻ s, (g s) ^ p₁ ≤ ENNReal.ofReal M →
      ∀ (lam : ℝ), 0 < lam →
        volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ≤
          ENNReal.ofReal (Cw * M ^ (2 * q / p₁) / lam ^ (2 * q)) := by
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  have h1q_lt_α : 1 / q < α := by
    have h1 := (div_lt_iff₀ hα0).mp hq
    exact (div_lt_iff₀ hq_pos).mpr (by linarith)
  have hα_sub_pos : 0 < α - 1 / (2 * q) := by
    have : 1 / (2 * q) < 1 / q := by rw [div_lt_div_iff₀ (by positivity) hq_pos]; linarith
    linarith
  set p₁ : ℝ := (1 - α + 1 / (2 * q))⁻¹ with hp₁_def
  set p₁' : ℝ := (α - 1 / (2 * q))⁻¹ with hp₁'_def
  have hp₁_inv : p₁⁻¹ = 1 - α + 1 / (2 * q) := inv_inv _
  have hp₁'_inv : p₁'⁻¹ = α - 1 / (2 * q) := inv_inv _
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hp₁'_pos : 0 < p₁' := by dsimp only [p₁']; positivity
  have hp₁_gt1 : 1 < p₁ := by
    rw [hp₁_def, one_lt_inv₀ (show 0 < 1 - α + 1 / (2 * q) by linarith [show (0 : ℝ) < 1 / (2 * q) by positivity])]
    linarith
  have hp₁_conj : p₁.HolderConjugate p₁' := Real.holderConjugate_iff.mpr ⟨hp₁_gt1, by
    rw [hp₁_inv, hp₁'_inv]; ring⟩
  have hαp₁'_gt1 : 1 < α * p₁' := by
    have h1 : p₁'⁻¹ < α := by rw [hp₁'_inv]; linarith [show (0 : ℝ) < 1 / (2 * q) by positivity]
    calc (1 : ℝ) = p₁'⁻¹ * p₁' := (inv_mul_cancel₀ hp₁'_pos.ne').symm
      _ < α * p₁' := mul_lt_mul_of_pos_right h1 hp₁'_pos
  set B : ℝ := (2 / (α * p₁' - 1)) ^ (1 / p₁') with hB_def
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  set Cw : ℝ := (2 / (1 - α)) ^ p₁ * B ^ (2 * q * (1 - α) * p₁) * 2 ^ (2 * q) with hCw_def
  have hCw_pos : 0 < Cw := by dsimp only [Cw]; positivity
  refine ⟨Cw, hCw_pos, fun g hg M hM hgp lam hlam => ?_⟩
  set N : ℝ := M ^ (1 / p₁) with hN_def
  have hN_pos : 0 < N := by positivity
  set R : ℝ := (B * (2 * N / lam)) ^ (2 * q) with hR_def
  have hR_pos : 0 < R := by positivity
  let K₁ : ℝ → ℝ≥0∞ := fun u => if |u| ≤ R then ENNReal.ofReal (|u| ^ (-α)) else 0
  let K₂ : ℝ → ℝ≥0∞ := fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-α)) else 0
  have hK₁_m : Measurable K₁ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have hK₂_m : Measurable K₂ :=
    (measurable_id.abs.pow_const (-α) |>.ennreal_ofReal).ite
      (measurableSet_lt measurable_const measurable_id.abs) measurable_const
  have hsplit : ∀ t : ℝ, riesz1D α g t = (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) := by
    intro t
    have hm1 : Measurable (fun s : ℝ => K₁ (t - s) * g s) :=
      (hK₁_m.comp (measurable_const.sub measurable_id)).mul hg
    rw [riesz1D, ← lintegral_add_left hm1]
    refine lintegral_congr fun s => ?_
    simp only [K₁, K₂]
    by_cases hle : |t - s| ≤ R
    · rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hK₂_sub_m : Measurable (fun s : ℝ => K₂ (t - s)) :=
      hK₂_m.comp (measurable_const.sub measurable_id)
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp₁_conj.symm
      hK₂_sub_m.aemeasurable hg.aemeasurable
    have hK₂_pow : ∫⁻ s, (K₂ (t - s)) ^ p₁' =
        ENNReal.ofReal (2 / (α * p₁' - 1) * R ^ (1 - α * p₁')) := by
      have htr : ∫⁻ s, (K₂ (t - s)) ^ p₁' = ∫⁻ u, (K₂ u) ^ p₁' := by
        have h1 := lintegral_sub_left_eq_self (fun u => (K₂ u) ^ p₁') (μ := volume) t
        exact h1
      rw [htr]
      have hpt : (fun u : ℝ => (K₂ u) ^ p₁') =
          fun u => if R < |u| then ENNReal.ofReal (|u| ^ (-(α * p₁'))) else 0 := by
        ext u; simp only [K₂]
        split_ifs with hgt
        · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁'_pos.le,
            ← rpow_mul (abs_nonneg u)]; ring_nf
        · exact ENNReal.zero_rpow_of_pos hp₁'_pos
      rw [hpt]; exact lintegral_abs_rpow_gt hαp₁'_gt1 hR_pos
    have hK₂_norm : (∫⁻ s, (K₂ (t - s)) ^ p₁') ^ (1 / p₁') =
        ENNReal.ofReal (B * R ^ (-(1 / (2 * q)))) := by
      rw [hK₂_pow, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 1
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hR_pos.le]
      congr 1; congr 1
      have h1 : (1 - α * p₁') * (1 / p₁') = p₁'⁻¹ - α := by field_simp [hp₁'_pos.ne']
      rw [h1, hp₁'_inv]; ring
    have hg_norm : (∫⁻ s, (g s) ^ p₁) ^ (1 / p₁) ≤ ENNReal.ofReal N := by
      refine (ENNReal.rpow_le_rpow hgp (by positivity)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg hM.le (by positivity)]
    refine hh.trans ?_
    rw [hK₂_norm]
    refine (mul_le_mul' le_rfl hg_norm).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hR_def, ← rpow_mul (by positivity),
      show 2 * q * -(1 / (2 * q)) = -1 by field_simp [hq_pos.ne'],
      rpow_neg_one, mul_inv, inv_div]
    field_simp [hB_pos.ne', hN_pos.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    by_contra hlt; push Not at hlt
    have hsum := add_le_add hlt.le (houter t)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
    exact not_le.mpr ht hsum
  have hm_conv : Measurable (fun t => ∫⁻ s, K₁ (t - s) * g s) :=
    ((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)).lintegral_prod_right'
  have hmarkov : ENNReal.ofReal ((lam / 2) ^ p₁) *
      volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} ≤
      ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ := by
    have hset : {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} ⊆
        {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} := fun t ht => by
      simp only [Set.mem_ofPred_eq] at ht ⊢
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le]
      exact ENNReal.rpow_le_rpow ht hp₁_pos.le
    exact (mul_le_mul' le_rfl (measure_mono hset)).trans
      (mul_meas_ge_le_lintegral₀ (μ := volume) (hm_conv.pow_const p₁).aemeasurable _)
  have hyoung := young_L1_Lp_ennreal hK₁_m hg hp₁_gt1.le
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal ((2 / lam) ^ p₁) * ENNReal.ofReal ((lam / 2) ^ p₁) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_rpow (by positivity) (by positivity),
      show 2 / lam * (lam / 2) = 1 by field_simp [hlam.ne'], one_rpow, ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
    _ = ENNReal.ofReal ((2 / lam) ^ p₁) * (ENNReal.ofReal ((lam / 2) ^ p₁) *
          volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ :=
          mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ((∫⁻ u, K₁ u) ^ p₁ * ∫⁻ s, (g s) ^ p₁) :=
          mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) *
          (ENNReal.ofReal ((2 / (1 - α) * R ^ (1 - α)) ^ p₁) * ENNReal.ofReal M) := by
          rw [hK₁_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₁_pos.le]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hgp)
    _ = ENNReal.ofReal (Cw * M ^ (2 * q / p₁) / lam ^ (2 * q)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hexp_sum : 2 * q * (1 - α) + 1 = 2 * q / p₁ := by
            have h1 : 2 * q / p₁ = 2 * q * p₁⁻¹ := div_eq_mul_inv _ _
            rw [h1, hp₁_inv]; field_simp [hq_pos.ne']
          have hexp_lam : 2 * q * (1 - α) * p₁ + p₁ = 2 * q := by
            calc 2 * q * (1 - α) * p₁ + p₁ = (2 * q * (1 - α) + 1) * p₁ := by ring
              _ = (2 * q / p₁) * p₁ := by rw [hexp_sum]
              _ = 2 * q := div_mul_cancel₀ _ hp₁_pos.ne'
          rw [div_rpow (by norm_num : (0 : ℝ) ≤ 2) hlam.le,
            mul_rpow (by positivity) (by positivity), ← rpow_mul hR_pos.le,
            hR_def, ← rpow_mul (by positivity),
            show 2 * q * ((1 - α) * p₁) = 2 * q * (1 - α) * p₁ by ring,
            mul_rpow hB_pos.le (by positivity),
            div_rpow (by positivity : (0 : ℝ) ≤ 2 * N) hlam.le,
            mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN_pos.le,
            hN_def, ← rpow_mul hM.le]
          have hM_exp : 1 / p₁ * (2 * q * (1 - α) * p₁) = 2 * q * (1 - α) := by
            field_simp [hp₁_pos.ne']
          rw [hM_exp]
          have hM_comb : M ^ (2 * q * (1 - α)) * M = M ^ (2 * q / p₁) := by
            calc M ^ (2 * q * (1 - α)) * M = M ^ (2 * q * (1 - α)) * M ^ (1 : ℝ) := by rw [rpow_one]
              _ = M ^ (2 * q * (1 - α) + 1) := (rpow_add hM _ _).symm
              _ = M ^ (2 * q / p₁) := by rw [hexp_sum]
          have h2_comb : (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (2 * q * (1 - α) * p₁) = (2 : ℝ) ^ (2 * q) := by
            rw [← rpow_add (by norm_num : (0 : ℝ) < 2), add_comm, hexp_lam]
          have hlam_comb : lam ^ p₁ * lam ^ (2 * q * (1 - α) * p₁) = lam ^ (2 * q) := by
            rw [← rpow_add hlam, add_comm, hexp_lam]
          dsimp only [Cw]
          calc 2 ^ p₁ / lam ^ p₁ *
                ((2 / (1 - α)) ^ p₁ * (B ^ (2 * q * (1 - α) * p₁) *
                  (2 ^ (2 * q * (1 - α) * p₁) * M ^ (2 * q * (1 - α)) / lam ^ (2 * q * (1 - α) * p₁))) * M)
              = (2 / (1 - α)) ^ p₁ * B ^ (2 * q * (1 - α) * p₁) *
                (2 ^ p₁ * 2 ^ (2 * q * (1 - α) * p₁)) *
                (M ^ (2 * q * (1 - α)) * M) /
                (lam ^ p₁ * lam ^ (2 * q * (1 - α) * p₁)) := by ring
            _ = (2 / (1 - α)) ^ p₁ * B ^ (2 * q * (1 - α) * p₁) * 2 ^ (2 * q) *
                M ^ (2 * q / p₁) / lam ^ (2 * q) := by rw [h2_comb, hM_comb, hlam_comb]

lemma riesz1D_strong_gen {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / α < q) :
    let p : ℝ := (1 - α + 1 / q)⁻¹
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      (∫⁻ t, (riesz1D α g t) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ s, (g s) ^ p) ^ (1 / p) := by
  have hq_pos : 0 < q := lt_trans (by positivity) hq
  have hαq_gt1 : 1 < α * q := by
    have h1 := (div_lt_iff₀ hα0).mp hq
    linarith
  set p : ℝ := (1 - α + 1 / q)⁻¹ with hp_def
  set p₁ : ℝ := (1 - α + 1 / (2 * q))⁻¹ with hp₁_def
  have hp_inv : p⁻¹ = 1 - α + 1 / q := inv_inv _
  have hp₁_inv : p₁⁻¹ = 1 - α + 1 / (2 * q) := inv_inv _
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp₁_pos : 0 < p₁ := by dsimp only [p₁]; positivity
  have hp_gt1 : 1 < p := by
    rw [hp_def, one_lt_inv₀ (by positivity)]
    have : 1 / q < α := (div_lt_iff₀ hq_pos).mpr (by linarith)
    linarith
  have hp₁_gt_p : p < p₁ := by
    rw [hp_def, hp₁_def, inv_lt_inv₀ (by positivity) (by positivity)]
    have : 1 / (2 * q) < 1 / q := by rw [div_lt_div_iff₀ (by positivity) hq_pos]; linarith
    linarith
  have h2q_p1_gt1 : 1 < 2 * q / p₁ := by
    rw [one_lt_div hp₁_pos]
    have h1 : 1 < 2 * q * (1 - α) + 1 := by linarith [show (0 : ℝ) < 2 * q * (1 - α) by positivity]
    have h2 : p₁ < 2 * q := by
      have : p₁⁻¹ > (2 * q)⁻¹ := by rw [hp₁_inv, one_div]; linarith [show (0 : ℝ) < 1 - α by linarith]
      exact (inv_lt_inv₀ (by positivity) hp₁_pos).mp this
    exact h2
  obtain ⟨Cw, hCw_pos, hwk_p1⟩ := riesz1D_weak_p1_gen hα0 hα1 hq
  set K1 : ℝ := 4 * 2 ^ (1 / α - 1) / (1 - α) * 2 ^ (1 / α) with hK1_def
  set K2 : ℝ := Cw * 2 ^ (2 * q) with hK2_def
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  have hp1p_sub : 0 < p₁ / p - 1 := by rw [sub_pos, one_lt_div hp_pos]; exact hp₁_gt_p
  set C0 : ℝ := q * K1 / (α * q - 1) + K2 / (p₁ / p - 1) with hC0_def
  have hC0_pos : 0 < C0 := by
    dsimp only [C0]
    have h1 : 0 < α * q - 1 := by linarith
    positivity
  -- First prove for real nonnegative g with ∫ g^p = 1
  have hnorm : ∀ (g : ℝ → ℝ), Measurable g → (∀ s, 0 ≤ g s) →
      ∫⁻ s, ENNReal.ofReal ((g s) ^ p) = 1 →
      ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q ≤ ENNReal.ofReal C0 := by
    intro g hg hg_nn hg1
    have hG_m : Measurable (fun s => ENNReal.ofReal (g s)) := ENNReal.measurable_ofReal.comp hg
    rw [lintegral_rpow_eq_lintegral_meas_lt_ennreal volume (measurable_riesz1D α hG_m) hq_pos]
    set a1 : ℝ := α * q - 1 with ha1_def
    set a2 : ℝ := q * (p₁ / p - 1) with ha2_def
    have ha1_pos : 0 < a1 := by linarith
    have ha2_pos : 0 < a2 := by
      dsimp only [a2]; have : 1 < p₁ / p := (one_lt_div hp_pos).mpr hp₁_gt_p; positivity
    have htail : ∀ lam ∈ Ioi (0 : ℝ),
        volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          (ENNReal.ofReal (K1 * lam ^ (a1 - q)) *
            ∫⁻ s, (if lam ^ (q / p) < g s then ENNReal.ofReal (g s) else 0)) +
          (ENNReal.ofReal (K2 * lam ^ (-a2 - q)) *
            ∫⁻ s, (if g s ≤ lam ^ (q / p) then ENNReal.ofReal ((g s) ^ p₁) else 0)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam
      set c : ℝ := lam ^ (q / p) with hc_def
      have hc_pos : 0 < c := rpow_pos_of_pos hlam_pos _
      let g₁ : ℝ → ℝ≥0∞ := fun s => if c < g s then ENNReal.ofReal (g s) else 0
      let g₂ : ℝ → ℝ≥0∞ := fun s => if c < g s then 0 else ENNReal.ofReal (g s)
      have hg₁_m : Measurable g₁ :=
        hG_m.ite (measurableSet_lt measurable_const hg) measurable_const
      have hg₂_m : Measurable g₂ :=
        measurable_const.ite (measurableSet_lt measurable_const hg) hG_m
      have hsplit_r : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t =
          riesz1D α g₁ t + riesz1D α g₂ t := fun t => by
        have hm1 : Measurable (fun s => ENNReal.ofReal (|t - s| ^ (-α)) * g₁ s) :=
          (((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m
        rw [riesz1D, riesz1D, riesz1D, ← lintegral_add_left hm1]
        refine lintegral_congr fun s => ?_
        simp only [g₁, g₂]; split_ifs <;> simp
      have hmeas_add : volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} +
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} := by
        refine (measure_mono fun t ht => ?_).trans (measure_union_le _ _)
        simp only [Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        rw [hsplit_r t] at ht
        by_contra hnot; push Not at hnot
        have hsum := add_le_add hnot.1 hnot.2
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
        exact not_le.mpr ht hsum
      -- Term 1
      have hc_1p : c ^ (1 - p) = lam ^ (-a1) := by
        rw [hc_def, ← rpow_mul hlam_pos.le]; congr 1
        have h1 : q / p * (1 - p) = q * (p⁻¹ - 1) := by field_simp [hp_pos.ne']
        rw [h1, hp_inv, ha1_def]; field_simp [hq_pos.ne']; ring
      have hI1_le : ∫⁻ s, g₁ s ≤ ENNReal.ofReal (lam ^ (-a1)) := by
        have hdom : ∀ s, g₁ s ≤ ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := fun s => by
          simp only [g₁]; split_ifs with hgt
          · apply ENNReal.ofReal_le_ofReal
            have hgs_pos : 0 < g s := hc_pos.trans hgt
            have h1 : 1 ≤ (g s / c) ^ (p - 1) :=
              one_le_rpow (by rw [one_le_div hc_pos]; exact hgt.le) (by linarith)
            rw [div_rpow hgs_pos.le hc_pos.le, one_le_div (rpow_pos_of_pos hc_pos _)] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hc_pos.le (1 - p))
            rw [← rpow_add hc_pos, show (1 - p) + (p - 1) = 0 by ring, rpow_zero] at h2
            have h3 := mul_le_mul_of_nonneg_left h2 hgs_pos.le
            rw [mul_one] at h3
            calc g s ≤ g s * (c ^ (1 - p) * (g s) ^ (p - 1)) := h3
              _ = c ^ (1 - p) * ((g s) ^ (1 : ℝ) * (g s) ^ (p - 1)) := by rw [rpow_one]; ring
              _ = c ^ (1 - p) * (g s) ^ p := by rw [← rpow_add hgs_pos, show (1 : ℝ) + (p - 1) = p by ring]
          · exact bot_le
        calc ∫⁻ s, g₁ s ≤ ∫⁻ s, ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := lintegral_mono hdom
          _ = ENNReal.ofReal (c ^ (1 - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam ^ (-a1)) := by rw [hc_1p, hg1, mul_one]
      have hterm1 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ≤
          ENNReal.ofReal (K1 * lam ^ (a1 - q)) *
            ∫⁻ s, (if c < g s then ENNReal.ofReal (g s) else 0) := by
        set M1 : ℝ := (∫⁻ s, g₁ s).toReal with hM1_def
        have hI1_ne : ∫⁻ s, g₁ s ≠ ⊤ := (hI1_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM1_le : M1 ≤ lam ^ (-a1) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI1_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        by_cases hM1_0 : M1 = 0
        · have hg1_zero : ∫⁻ s, g₁ s = 0 := by
            rw [← ENNReal.ofReal_toReal hI1_ne, ← hM1_def, hM1_0, ENNReal.ofReal_zero]
          have hg1_ae0 : g₁ =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg₁_m).mp hg1_zero
          have hr_zero : ∀ t, riesz1D α g₁ t = 0 := fun t => by
            rw [riesz1D]
            refine (lintegral_eq_zero_iff' ?_).mpr ?_
            · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m).aemeasurable
            · filter_upwards [hg1_ae0] with s hs; simp [hs]
          have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} = ∅ := by
            ext t; simp [hr_zero t]
          rw [hempty, measure_empty]; exact bot_le
        have hM1_pos : 0 < M1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM1_0)
        have hwk1 := riesz1D_weak_one_gen hα0 hα1 hg₁_m hM1_pos
          (le_of_eq (ENNReal.ofReal_toReal hI1_ne).symm) (by positivity : 0 < lam / 2)
        refine hwk1.trans ?_
        rw [show (∫⁻ s, if c < g s then ENNReal.ofReal (g s) else 0) = ENNReal.ofReal M1 from
          (ENNReal.ofReal_toReal hI1_ne).symm, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : M1 / (lam / 2) = 2 * (M1 / lam) := by ring
        rw [hdiv, mul_rpow (by norm_num) (by positivity), div_rpow hM1_pos.le hlam_pos.le]
        have h1α_gt1 : 1 < 1 / α := (one_lt_div hα0).mpr hα1
        have hM1_pow : M1 ^ (1 / α) ≤ (lam ^ (-a1)) ^ (1 / α - 1) * M1 := by
          calc M1 ^ (1 / α) = M1 ^ (1 / α - 1) * M1 := by
                conv_lhs => rw [show 1 / α = (1 / α - 1) + 1 by ring]
                rw [rpow_add hM1_pos, rpow_one]
            _ ≤ (lam ^ (-a1)) ^ (1 / α - 1) * M1 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM1_pos.le hM1_le (by linarith)) hM1_pos.le
        have hlam_comb : (lam ^ (-a1)) ^ (1 / α - 1) / lam ^ (1 / α) = lam ^ (a1 - q) := by
          rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
          congr 1; rw [ha1_def]; field_simp [hα0.ne']; ring
        calc 4 * 2 ^ (1 / α - 1) / (1 - α) * (2 ^ (1 / α) * (M1 ^ (1 / α) / lam ^ (1 / α)))
            = K1 * (M1 ^ (1 / α) / lam ^ (1 / α)) := by dsimp only [K1]; ring
          _ ≤ K1 * ((lam ^ (-a1)) ^ (1 / α - 1) * M1 / lam ^ (1 / α)) := by gcongr
          _ = K1 * (((lam ^ (-a1)) ^ (1 / α - 1) / lam ^ (1 / α)) * M1) := by ring
          _ = K1 * lam ^ (a1 - q) * M1 := by rw [hlam_comb]; ring
      -- Term 2
      have hc_p1p : c ^ (p₁ - p) = lam ^ a2 := by
        rw [hc_def, ← rpow_mul hlam_pos.le]; congr 1
        dsimp only [a2]; field_simp [hp_pos.ne']
      have hI2_le : ∫⁻ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (lam ^ a2) := by
        have hdom : ∀ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := fun s => by
          simp only [g₂]; split_ifs with hgt
          · rw [ENNReal.zero_rpow_of_pos hp₁_pos]; exact bot_le
          · push Not at hgt
            rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hp₁_pos.le]
            apply ENNReal.ofReal_le_ofReal
            by_cases hgs0 : g s = 0
            · rw [hgs0, Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp_pos.ne', mul_zero]
            · have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
              calc (g s) ^ p₁ = (g s) ^ (p₁ - p) * (g s) ^ p := by rw [← rpow_add hgs_pos, sub_add_cancel]
                _ ≤ c ^ (p₁ - p) * (g s) ^ p :=
                    mul_le_mul_of_nonneg_right (rpow_le_rpow hgs_pos.le hgt (by linarith)) (by positivity)
        calc ∫⁻ s, (g₂ s) ^ p₁ ≤ ∫⁻ s, ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := lintegral_mono hdom
          _ = ENNReal.ofReal (c ^ (p₁ - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam ^ a2) := by rw [hc_p1p, hg1, mul_one]
      have hterm2 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} ≤
          ENNReal.ofReal (K2 * lam ^ (-a2 - q)) *
            ∫⁻ s, (if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) := by
        set M2 : ℝ := (∫⁻ s, (g₂ s) ^ p₁).toReal with hM2_def
        have hI2_ne : ∫⁻ s, (g₂ s) ^ p₁ ≠ ⊤ := (hI2_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM2_le : M2 ≤ lam ^ a2 := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI2_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have hI2_eq : (∫⁻ s, if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) = ENNReal.ofReal M2 := by
          rw [hM2_def, ENNReal.ofReal_toReal hI2_ne]
          refine lintegral_congr fun s => ?_
          simp only [g₂]
          by_cases hle : g s ≤ c
          · rw [if_pos hle, if_neg (not_lt.mpr hle), ENNReal.ofReal_rpow_of_nonneg (hg_nn s) hp₁_pos.le]
          · rw [if_neg hle, if_pos (lt_of_not_ge hle), ENNReal.zero_rpow_of_pos hp₁_pos]
        by_cases hM2_0 : M2 = 0
        · have hg2_zero : ∫⁻ s, (g₂ s) ^ p₁ = 0 := by
            rw [← ENNReal.ofReal_toReal hI2_ne, ← hM2_def, hM2_0, ENNReal.ofReal_zero]
          have hg2_ae0 : (fun s => (g₂ s) ^ p₁) =ᵐ[volume] 0 :=
            (lintegral_eq_zero_iff (hg₂_m.pow_const p₁)).mp hg2_zero
          have hg2_ae0' : g₂ =ᵐ[volume] 0 := by
            filter_upwards [hg2_ae0] with s hs
            simp only [Pi.zero_apply] at hs ⊢
            exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
          have hr_zero : ∀ t, riesz1D α g₂ t = 0 := fun t => by
            rw [riesz1D]
            refine (lintegral_eq_zero_iff' ?_).mpr ?_
            · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₂_m).aemeasurable
            · filter_upwards [hg2_ae0'] with s hs; simp [hs]
          have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} = ∅ := by
            ext t; simp [hr_zero t]
          rw [hempty, measure_empty]; exact bot_le
        have hM2_pos : 0 < M2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hM2_0)
        have hwk2 := hwk_p1 g₂ hg₂_m M2 hM2_pos
          (le_of_eq (ENNReal.ofReal_toReal hI2_ne).symm) (lam / 2) (by positivity)
        refine hwk2.trans ?_
        rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : (lam / 2) ^ (2 * q) = lam ^ (2 * q) / 2 ^ (2 * q) :=
          div_rpow hlam_pos.le (by norm_num) (2 * q)
        rw [hdiv, div_div_eq_mul_div]
        have hM2_pow : M2 ^ (2 * q / p₁) ≤ (lam ^ a2) ^ (2 * q / p₁ - 1) * M2 := by
          calc M2 ^ (2 * q / p₁) = M2 ^ (2 * q / p₁ - 1) * M2 := by
                conv_lhs => rw [show 2 * q / p₁ = (2 * q / p₁ - 1) + 1 by ring]
                rw [rpow_add hM2_pos, rpow_one]
            _ ≤ (lam ^ a2) ^ (2 * q / p₁ - 1) * M2 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM2_pos.le hM2_le (by linarith)) hM2_pos.le
        have hlam_comb : (lam ^ a2) ^ (2 * q / p₁ - 1) / lam ^ (2 * q) = lam ^ (-a2 - q) := by
          rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
          congr 1
          have hdiff : p⁻¹ - p₁⁻¹ = 1 / (2 * q) := by rw [hp_inv, hp₁_inv]; field_simp [hq_pos.ne']; ring
          have hkey : a2 * (2 * q / p₁) = q := by
            have h1 : a2 * (2 * q / p₁) = 2 * q * q * (p⁻¹ - p₁⁻¹) := by
              dsimp only [a2]; field_simp [hp_pos.ne', hp₁_pos.ne']
            rw [h1, hdiff]; field_simp [hq_pos.ne']
          linarith
        calc Cw * M2 ^ (2 * q / p₁) * 2 ^ (2 * q) / lam ^ (2 * q)
            = K2 * (M2 ^ (2 * q / p₁) / lam ^ (2 * q)) := by dsimp only [K2]; ring
          _ ≤ K2 * ((lam ^ a2) ^ (2 * q / p₁ - 1) * M2 / lam ^ (2 * q)) := by gcongr
          _ = K2 * (((lam ^ a2) ^ (2 * q / p₁ - 1) / lam ^ (2 * q)) * M2) := by ring
          _ = K2 * lam ^ (-a2 - q) * M2 := by rw [hlam_comb]; ring
      exact hmeas_add.trans (add_le_add hterm1 hterm2)
    -- Integrate over lam ∈ Ioi 0
    have hstep : ∫⁻ lam in Ioi (0 : ℝ),
          volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} *
          ENNReal.ofReal (q * lam ^ (q - 1)) ≤
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0)) +
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if g s ≤ lam ^ (q / p) then
            ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0)) := by
      have hm_part1 : Measurable (fun lam : ℝ => ∫⁻ s,
          if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) := by
        have hprod : Measurable (fun u : ℝ × ℝ =>
            if u.1 ^ (q / p) < g u.2 then ENNReal.ofReal (q * K1 * u.1 ^ (a1 - 1) * g u.2) else 0) :=
          (((measurable_const.mul (measurable_fst.pow_const (a1 - 1))).mul (hg.comp measurable_snd)).ennreal_ofReal).ite
            (measurableSet_lt (measurable_fst.pow_const (q / p)) (hg.comp measurable_snd))
            measurable_const
        exact hprod.lintegral_prod_right'
      rw [← lintegral_add_left hm_part1]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun lam hlam => ?_)
      have hlam_pos : 0 < lam := hlam
      have ht := mul_le_mul' (htail lam hlam) (le_refl (ENNReal.ofReal (q * lam ^ (q - 1))))
      refine ht.trans_eq ?_
      rw [add_mul]; congr 1
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hpow : lam ^ (a1 - q) * lam ^ (q - 1) = lam ^ (a1 - 1) := by
            rw [← rpow_add hlam_pos]; congr 1; ring
          calc K1 * lam ^ (a1 - q) * (q * lam ^ (q - 1)) * g s
              = q * K1 * (lam ^ (a1 - q) * lam ^ (q - 1)) * g s := by ring
            _ = q * K1 * lam ^ (a1 - 1) * g s := by rw [hpow]
        · simp
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hpow : lam ^ (-a2 - q) * lam ^ (q - 1) = lam ^ (-1 - a2) := by
            rw [← rpow_add hlam_pos]; congr 1; ring
          calc K2 * lam ^ (-a2 - q) * (q * lam ^ (q - 1)) * (g s) ^ p₁
              = q * K2 * (lam ^ (-a2 - q) * lam ^ (q - 1)) * (g s) ^ p₁ := by ring
            _ = q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁ := by rw [hpow]
        · simp
    refine hstep.trans ?_
    have hP1 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) =
        ENNReal.ofReal (q * K1 / a1) := by
      have hm1 : Measurable (fun u : ℝ × ℝ =>
          if u.1 ^ (q / p) < g u.2 then ENNReal.ofReal (q * K1 * u.1 ^ (a1 - 1) * g u.2) else 0) :=
        (((measurable_const.mul (measurable_fst.pow_const (a1 - 1))).mul (hg.comp measurable_snd)).ennreal_ofReal).ite
          (measurableSet_lt (measurable_fst.pow_const (q / p)) (hg.comp measurable_snd))
          measurable_const
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) =
          ENNReal.ofReal (q * K1 / a1) * ENNReal.ofReal ((g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · have hzero : ∀ lam ∈ Ioi (0 : ℝ), ¬(lam ^ (q / p) < g s) := fun lam hlam => by
            rw [hgs0]; exact not_lt.mpr (rpow_nonneg (le_of_lt hlam) _)
          rw [setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => if_neg (hzero lam hlam)),
            lintegral_zero, hgs0, Real.zero_rpow hp_pos.ne', ENNReal.ofReal_zero, mul_zero]
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (p / q)
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (lam ^ (q / p) < g s ↔ lam < B) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hlt
            have h1 := rpow_lt_rpow (rpow_nonneg hlam_pos.le _) hlt (by positivity : 0 < p / q)
            rwa [← rpow_mul hlam_pos.le, show q / p * (p / q) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
          · intro hlt
            have h1 := rpow_lt_rpow hlam_pos.le hlt (by positivity : 0 < q / p)
            rwa [← rpow_mul hgs_pos.le, show p / q * (q / p) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
        have hind : ∀ lam ∈ Ioi (0 : ℝ),
            (if lam ^ (q / p) < g s then ENNReal.ofReal (q * K1 * lam ^ (a1 - 1) * g s) else 0) =
            (Iio B).indicator (fun lam => ENNReal.ofReal (q * K1 * g s) * ENNReal.ofReal (lam ^ (a1 - 1))) lam :=
          fun lam hlam => by
            simp only [hiff lam hlam, Set.indicator, Set.mem_Iio]
            split_ifs
            · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            · rfl
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio B ∩ Ioi (0 : ℝ) = Ioo 0 B from Set.inter_comm _ _,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioo_rpow ha1_pos hB_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [B]; rw [← rpow_mul hgs_pos.le]
        have hexp : 1 + p / q * a1 = p := by
          have h1 : p / q * a1 = p * (α - 1 / q) := by rw [ha1_def]; field_simp [hq_pos.ne']
          have h2 : α - 1 / q = 1 - p⁻¹ := by rw [hp_inv]; ring
          rw [h1, h2, mul_sub, mul_one, mul_inv_cancel₀ hp_pos.ne']; ring
        calc q * K1 * g s * ((g s) ^ (p / q * a1) / a1)
            = q * K1 / a1 * ((g s) ^ (1 : ℝ) * (g s) ^ (p / q * a1)) := by rw [rpow_one]; ring
          _ = q * K1 / a1 * (g s) ^ p := by rw [← rpow_add hgs_pos, hexp]
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg1, mul_one]
    have hP2 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if g s ≤ lam ^ (q / p) then ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0) =
        ENNReal.ofReal (K2 / (p₁ / p - 1)) := by
      have hm2 : Measurable (fun u : ℝ × ℝ =>
          if g u.2 ≤ u.1 ^ (q / p) then ENNReal.ofReal (q * K2 * u.1 ^ (-1 - a2) * (g u.2) ^ p₁) else 0) :=
        (((measurable_const.mul (measurable_fst.pow_const (-1 - a2))).mul
          ((hg.comp measurable_snd).pow_const p₁)).ennreal_ofReal).ite
          (measurableSet_le (hg.comp measurable_snd) (measurable_fst.pow_const (q / p)))
          measurable_const
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if g s ≤ lam ^ (q / p) then ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0) =
          ENNReal.ofReal (K2 / (p₁ / p - 1)) * ENNReal.ofReal ((g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · simp [hgs0, Real.zero_rpow hp₁_pos.ne', Real.zero_rpow hp_pos.ne']
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (p / q)
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (g s ≤ lam ^ (q / p) ↔ B ≤ lam) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hle
            have h1 := rpow_le_rpow hgs_pos.le hle (by positivity : 0 ≤ p / q)
            rwa [← rpow_mul hlam_pos.le, show q / p * (p / q) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
          · intro hle
            have h1 := rpow_le_rpow hB_pos.le hle (by positivity : 0 ≤ q / p)
            rwa [← rpow_mul hgs_pos.le, show p / q * (q / p) = 1 by field_simp [hp_pos.ne', hq_pos.ne'], rpow_one] at h1
        have hind : ∀ lam ∈ Ioi (0 : ℝ),
            (if g s ≤ lam ^ (q / p) then ENNReal.ofReal (q * K2 * lam ^ (-1 - a2) * (g s) ^ p₁) else 0) =
            (Ici B).indicator (fun lam => ENNReal.ofReal (q * K2 * (g s) ^ p₁) * ENNReal.ofReal (lam ^ (-1 - a2))) lam :=
          fun lam hlam => by
            simp only [hiff lam hlam, Set.indicator, Set.mem_Ici]
            split_ifs
            · rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            · rfl
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          show Ici B ∩ Ioi (0 : ℝ) = Ici B from Set.inter_eq_left.mpr fun x hx => lt_of_lt_of_le hB_pos hx,
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_Ioi_rpow_neg ha2_pos hB_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [B]; rw [← rpow_mul hgs_pos.le]
        have hexp : p₁ + p / q * (-a2) = p := by
          dsimp only [a2]; field_simp [hp_pos.ne', hq_pos.ne']; ring
        have hcoef : q * K2 / a2 = K2 / (p₁ / p - 1) := by
          dsimp only [a2]; field_simp [hq_pos.ne', hp1p_sub.ne']
        calc q * K2 * (g s) ^ p₁ * ((g s) ^ (p / q * -a2) / a2)
            = (q * K2 / a2) * ((g s) ^ p₁ * (g s) ^ (p / q * -a2)) := by ring
          _ = K2 / (p₁ / p - 1) * (g s) ^ p := by rw [hcoef, ← rpow_add hgs_pos, hexp]
      simp_rw [hinner]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg1, mul_one]
    rw [hP1, hP2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- General ENNReal g by scaling
  refine ⟨C0 ^ (1 / q), by positivity, fun g hg => ?_⟩
  set Np : ℝ≥0∞ := ∫⁻ s, (g s) ^ p
  rcases eq_or_ne Np ⊤ with htop | hne_top
  · rw [htop, ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / p),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  rcases eq_or_ne Np 0 with h0 | hne0
  · have hgp0 : (fun s => (g s) ^ p) =ᵐ[volume] 0 := (lintegral_eq_zero_iff (hg.pow_const p)).mp h0
    have hg0 : g =ᵐ[volume] 0 := by
      filter_upwards [hgp0] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
    have hr0 : ∀ t, riesz1D α g t = 0 := fun t => by
      rw [riesz1D]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg).aemeasurable
      · filter_upwards [hg0] with s hs; simp [hs]
    simp_rw [hr0]
    rw [lintegral_congr (fun _ => ENNReal.zero_rpow_of_pos hq_pos), lintegral_zero,
      ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q)]
    exact zero_le
  set M : ℝ := Np.toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hne0 hne_top
  set lam0 : ℝ := M ^ (1 / p)
  have hlam0_pos : 0 < lam0 := by positivity
  let gn : ℝ → ℝ := fun s => (g s).toReal / lam0
  have hgn_m : Measurable gn := hg.ennreal_toReal.div_const lam0
  have hgn_nn : ∀ s, 0 ≤ gn s := fun s => div_nonneg ENNReal.toReal_nonneg hlam0_pos.le
  have hae_fin : ∀ᵐ s ∂volume, g s ≠ ⊤ := by
    have hlt := ae_lt_top (hg.pow_const p) hne_top
    filter_upwards [hlt] with s hs htop
    rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hs
    exact lt_irrefl ⊤ hs
  have hgn_ae : ∀ᵐ s ∂volume, g s = ENNReal.ofReal lam0 * ENNReal.ofReal (gn s) := by
    filter_upwards [hae_fin] with s hs
    rw [← ENNReal.ofReal_mul hlam0_pos.le, mul_div_cancel₀ _ hlam0_pos.ne', ENNReal.ofReal_toReal hs]
  have hgn1 : ∫⁻ s, ENNReal.ofReal ((gn s) ^ p) = 1 := by
    have hpt : ∀ᵐ s ∂volume, ENNReal.ofReal ((gn s) ^ p) = ENNReal.ofReal (M⁻¹) * (g s) ^ p := by
      filter_upwards [hae_fin] with s hs
      dsimp only [gn]
      rw [div_rpow ENNReal.toReal_nonneg hlam0_pos.le, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
        ENNReal.ofReal_toReal hs]
      congr 2; dsimp only [lam0]; rw [← rpow_mul hM_pos.le, one_div_mul_cancel hp_pos.ne', rpow_one]
    rw [lintegral_congr_ae hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    change ENNReal.ofReal M⁻¹ * Np = 1
    rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
  have hbound := hnorm gn hgn_m hgn_nn hgn1
  have hr_scale : ∀ t, riesz1D α g t = ENNReal.ofReal lam0 * riesz1D α (fun s => ENNReal.ofReal (gn s)) t := fun t => by
    rw [riesz1D, riesz1D, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hgn_ae] with s hs
    rw [hs]; ring
  have htot : ∫⁻ t, (riesz1D α g t) ^ q ≤ ENNReal.ofReal (lam0 ^ q * C0) := by
    have hpt : (fun t => (riesz1D α g t) ^ q) =
        fun t => ENNReal.ofReal (lam0 ^ q) * (riesz1D α (fun s => ENNReal.ofReal (gn s)) t) ^ q := by
      ext t; rw [hr_scale t, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
        ENNReal.ofReal_rpow_of_nonneg hlam0_pos.le hq_pos.le]
    rw [hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' le_rfl hbound
  refine (ENNReal.rpow_le_rpow htot (by positivity : 0 ≤ 1 / q)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    mul_rpow (by positivity) hC0_pos.le, ← rpow_mul hlam0_pos.le,
    mul_one_div_cancel hq_pos.ne', rpow_one, mul_comm,
    ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (le_of_eq ?_)
  change ENNReal.ofReal (Np.toReal ^ (1 / p)) = Np ^ (1 / p)
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_toReal hne_top]




lemma riesz1D_strong {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
      Integrable (fun s => (g s) ^ (q / (q - 1))) volume →
      ∫⁻ t, (riesz1D (2 / q) (fun s => ENNReal.ofReal (g s)) t) ^ q ≤
        ENNReal.ofReal (C * (∫ s, (g s) ^ (q / (q - 1))) ^ (q - 1)) := by
  have hq_pos : 0 < q := by linarith
  have hq0 : q ≠ 0 := hq_pos.ne'
  have hq1 : 0 < q - 1 := by linarith
  have hα0 : 0 < 2 / q := by positivity
  have hα1 : 2 / q < 1 := (div_lt_one hq_pos).mpr hq
  have hqα : 1 / (2 / q) < q := by rw [one_div_div]; linarith
  obtain ⟨C0, hC0, hgen⟩ := riesz1D_strong_gen hα0 hα1 hqα
  refine ⟨C0 ^ q, by positivity, fun g hg hgnn hgint => ?_⟩
  have hp1 : (1 - 2 / q + 1 / q)⁻¹ = q / (q - 1) := by
    have : 1 - 2 / q + 1 / q = (q - 1) / q := by field_simp [hq0]; ring
    rw [this, inv_div]
  have hp2 : 1 / (q / (q - 1)) = (q - 1) / q := by rw [one_div_div]
  have h1 := ENNReal.rpow_le_rpow (hgen (fun s => ENNReal.ofReal (g s)) hg.ennreal_ofReal) hq_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hC0.le hq_pos.le, hp1, hp2, ← ENNReal.rpow_mul,
    show (q - 1) / q * q = q - 1 by field_simp [hq0]] at h1
  refine h1.trans (le_of_eq ?_)
  have heq : ∫⁻ s : ℝ, (ENNReal.ofReal (g s)) ^ (q / (q - 1)) =
      ENNReal.ofReal (∫ s : ℝ, (g s) ^ (q / (q - 1))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgint (Eventually.of_forall fun s => rpow_nonneg (hgnn s) _)]
    exact lintegral_congr fun s => ENNReal.ofReal_rpow_of_nonneg (hgnn s) (by positivity)
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun s => rpow_nonneg (hgnn s) _) hq1.le,
    ← ENNReal.ofReal_mul (by positivity)]

end HardyLittlewoodSobolev1D


section ChristKiselev

/-- Left half of the `(k, j)`-th dyadic interval in `[0, 1]`. -/
def dyadicLeft (k j : ℕ) : Set ℝ :=
  {u : ℝ | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ u ∧ u < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)}

/-- Right half of the `(k, j)`-th dyadic interval in `[0, 1]` (closed at `1` on the last cell). -/
def dyadicRight (k j : ℕ) : Set ℝ :=
  {v : ℝ | (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v ∧
    if j + 1 = 2 ^ k then v ≤ 1 else v < (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1)}

lemma measurableSet_dyadicLeft (k j : ℕ) : MeasurableSet (dyadicLeft k j) :=
  (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)

lemma measurableSet_dyadicRight (k j : ℕ) : MeasurableSet (dyadicRight k j) := by
  unfold dyadicRight
  split_ifs
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)

lemma dyadicRight_pairwiseDisjoint (k : ℕ) :
    Set.PairwiseDisjoint (Finset.range (2 ^ k) : Set ℕ) (dyadicRight k) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv₁ hv₂
  simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hj₁_ne : j₁ + 1 ≠ 2 ^ k := by omega
    have hupper : v < (2 * j₁ + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      have := hv₁.2; rwa [if_neg hj₁_ne] at this
    have hlower : (2 * j₂ + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := hv₂.1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hnum : (2 * j₂ + 1 : ℝ) < (2 * j₁ + 2 : ℝ) := by
      have := (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hlower hupper)
      exact this
    have hnat : (2 * j₁ + 2 : ℝ) ≤ (2 * j₂ : ℝ) := by exact_mod_cast (show 2 * j₁ + 2 ≤ 2 * j₂ by omega)
    linarith
  · have hj₂_ne : j₂ + 1 ≠ 2 ^ k := by omega
    have hupper : v < (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      have := hv₂.2; rwa [if_neg hj₂_ne] at this
    have hlower : (2 * j₁ + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := hv₁.1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hnum : (2 * j₁ + 1 : ℝ) < (2 * j₂ + 2 : ℝ) :=
      (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hlower hupper)
    have hnat : (2 * j₂ + 2 : ℝ) ≤ (2 * j₁ : ℝ) := by exact_mod_cast (show 2 * j₂ + 2 ≤ 2 * j₁ by omega)
    linarith

/-- Dyadic Whitney partition of `{(u, v) ∈ [0, 1]² | u < v}`. -/
lemma dyadic_whitney_exists_unique {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃! p : Σ k : ℕ, Fin (2 ^ k), u ∈ dyadicLeft p.1 p.2.val ∧ v ∈ dyadicRight p.1 p.2.val := by
  -- Existence via minimal k admitting m ∈ (0, 2^(k+1)) with u < m / 2^(k+1) ≤ v
  have hex_k : ∃ k : ℕ, ∃ m : ℕ, m < 2 ^ (k + 1) ∧
      u < (m : ℝ) / (2 : ℝ) ^ (k + 1) ∧ (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := by
    have hgap : 0 < min (v - u) (1 - u) := lt_min (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hinv : 1 / (2 : ℝ) ^ (k + 1) < min (v - u) (1 - u) := by
      have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      have h2 : 1 / (2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div_pow]
      linarith
    have hinv1 : 1 / (2 : ℝ) ^ (k + 1) < v - u := lt_of_lt_of_le hinv (min_le_left _ _)
    have hinv2 : 1 / (2 : ℝ) ^ (k + 1) < 1 - u := lt_of_lt_of_le hinv (min_le_right _ _)
    by_cases hv1 : v = 1
    · refine ⟨k, 2 ^ (k + 1) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos, ?_, ?_⟩
      · have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
          rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; simp
        rw [hcast, sub_div, div_self hpow_pos.ne']; linarith
      · rw [hv1, div_le_one hpow_pos]
        exact_mod_cast Nat.sub_le (2 ^ (k + 1)) 1
    · have hv_lt1 : v < 1 := lt_of_le_of_ne hv hv1
      have hv_pos : 0 < v := lt_of_le_of_lt hu huv
      set m : ℕ := ⌊v * (2 : ℝ) ^ (k + 1)⌋₊
      have hm_le : (m : ℝ) ≤ v * (2 : ℝ) ^ (k + 1) := Nat.floor_le (mul_nonneg hv_pos.le hpow_pos.le)
      have hm_gt : v * (2 : ℝ) ^ (k + 1) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one (v * (2 : ℝ) ^ (k + 1))
        linarith
      refine ⟨k, m, ?_, ?_, (div_le_iff₀ hpow_pos).mpr hm_le⟩
      · have hlt_r : (m : ℝ) < (2 : ℝ) ^ (k + 1) := by
          calc (m : ℝ) ≤ v * (2 : ℝ) ^ (k + 1) := hm_le
            _ < 1 * (2 : ℝ) ^ (k + 1) := mul_lt_mul_of_pos_right hv_lt1 hpow_pos
            _ = (2 : ℝ) ^ (k + 1) := one_mul _
        exact_mod_cast hlt_r
      · rw [lt_div_iff₀ hpow_pos]
        have hmul := mul_lt_mul_of_pos_right hinv1 hpow_pos
        rw [one_div_mul_cancel hpow_pos.ne'] at hmul
        linarith
  classical
  set k : ℕ := Nat.find hex_k with hk_def
  have hk_spec : ∃ m : ℕ, m < 2 ^ (k + 1) ∧
      u < (m : ℝ) / (2 : ℝ) ^ (k + 1) ∧ (m : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v :=
    hk_def ▸ Nat.find_spec hex_k
  have hk_min : ∀ k' < k, ¬∃ m : ℕ, m < 2 ^ (k' + 1) ∧
      u < (m : ℝ) / (2 : ℝ) ^ (k' + 1) ∧ (m : ℝ) / (2 : ℝ) ^ (k' + 1) ≤ v :=
    fun k' hk' => Nat.find_min hex_k (hk_def ▸ hk')
  rcases hk_spec with ⟨m, hm_lt, hu_lt, hv_ge⟩
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, Nat.cast_zero, zero_div] at hu_lt
    linarith
  have hm_odd : m % 2 = 1 := by
    by_contra hnot
    have heven : m = 2 * (m / 2) := by omega
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0] at hm_lt; norm_num at hm_lt; omega
    · set k' := k - 1
      have hk_eq : k' + 1 = k := by omega
      apply hk_min k' (by omega)
      refine ⟨m / 2, ?_, ?_, ?_⟩
      · have hlt' : 2 * (m / 2) < 2 * 2 ^ (k' + 1) := by
          rw [← pow_succ', hk_eq, ← heven]; exact hm_lt
        omega
      · have hrew : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
          have : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast heven
          rw [this, ← hk_eq, pow_succ]; ring
        rwa [hrew]
      · have hrew : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
          have : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast heven
          rw [this, ← hk_eq, pow_succ]; ring
        rwa [hrew]
  set j : ℕ := m / 2
  have hm_eq : m = 2 * j + 1 := by omega
  have hj_lt : j < 2 ^ k := by
    have : 2 * j + 1 < 2 * 2 ^ k := by rw [← pow_succ', ← hm_eq]; exact hm_lt
    omega
  have hu_ge : (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ u := by
    by_contra hlt
    push Not at hlt
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0] at hj_lt; norm_num at hj_lt
      have hj0 : j = 0 := by omega
      rw [hj0] at hlt; simp at hlt; linarith
    · set k' := k - 1
      have hk_eq : k' + 1 = k := by omega
      apply hk_min k' (by omega)
      refine ⟨j, hk_eq ▸ hj_lt, ?_, ?_⟩
      · have hrew : (j : ℝ) / (2 : ℝ) ^ (k' + 1) = (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [← hk_eq, pow_succ]; ring
        rwa [hrew]
      · have hrew : (j : ℝ) / (2 : ℝ) ^ (k' + 1) = (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by
          rw [← hk_eq, pow_succ]; ring
        rw [hrew]
        have hstep : (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (show 2 * j ≤ m by omega)
        exact hstep.trans hv_ge
  have hu_lt' : u < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
    have : (m : ℝ) = (2 * j + 1 : ℝ) := by exact_mod_cast hm_eq
    rwa [← this]
  have hv_ge' : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := by
    have : (m : ℝ) = (2 * j + 1 : ℝ) := by exact_mod_cast hm_eq
    rwa [← this]
  have hv_right : v ∈ dyadicRight k j := by
    refine ⟨hv_ge', ?_⟩
    split_ifs with hlast
    · exact hv
    · by_contra hge
      push Not at hge
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0] at hj_lt hlast; norm_num at hj_lt hlast; omega
      · set k' := k - 1
        have hk_eq : k' + 1 = k := by omega
        apply hk_min k' (by omega)
        refine ⟨j + 1, by rw [hk_eq]; omega, ?_, ?_⟩
        · have hrew : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) =
              (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
            rw [Nat.cast_add, Nat.cast_one, ← hk_eq, pow_succ]; ring
          rw [hrew]
          have hstep : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤
              (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
            apply div_le_div_of_nonneg_right _ (by positivity); linarith
          exact lt_of_lt_of_le hu_lt' hstep
        · have hrew : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) =
              (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
            rw [Nat.cast_add, Nat.cast_one, ← hk_eq, pow_succ]; ring
          rwa [hrew]
  refine ⟨⟨k, ⟨j, hj_lt⟩⟩, ⟨⟨hu_ge, hu_lt'⟩, hv_right⟩, ?_⟩
  -- Uniqueness
  rintro ⟨k', ⟨j', hj'⟩⟩ ⟨hu', hv'⟩
  have hk_eq : k' = k := by
    by_contra hne
    have hcontra : ∀ (k₁ k₂ j₁ j₂ : ℕ), k₁ < k₂ → j₁ < 2 ^ k₁ → j₂ < 2 ^ k₂ →
        u ∈ dyadicLeft k₁ j₁ → v ∈ dyadicRight k₁ j₁ →
        u ∈ dyadicLeft k₂ j₂ → v ∈ dyadicRight k₂ j₂ → False := by
      intro k₁ k₂ j₁ j₂ hlt hj₁ hj₂ hu₁ hv₁ hu₂ hv₂
      -- Midpoint m₁ = (2*j₁ + 1) / 2^(k₁+1) = (2 * M) / 2^(k₂+1) with M = (2*j₁+1) * 2^(k₂ - k₁ - 1)
      set d : ℕ := k₂ - k₁ - 1
      have hd : k₁ + 1 + (d + 1) = k₂ + 1 := by omega
      set M : ℕ := (2 * j₁ + 1) * 2 ^ d
      have hmid_eq : (2 * j₁ + 1 : ℝ) / (2 : ℝ) ^ (k₁ + 1) =
          (2 * M : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
        rw [← hd, pow_add, pow_succ]
        have hM : (M : ℝ) = (2 * j₁ + 1 : ℝ) * (2 : ℝ) ^ d := by
          dsimp only [M]; push_cast; ring
        rw [hM]; field_simp; rw [pow_add, pow_add, pow_succ]; ring
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k₂ + 1) := by positivity
      have hM_gt : j₂ < M := by
        have hlt_r : (2 * j₂ : ℝ) / (2 : ℝ) ^ (k₂ + 1) < (2 * M : ℝ) / (2 : ℝ) ^ (k₂ + 1) :=
          lt_of_le_of_lt hu₂.1 (hmid_eq ▸ hu₁.2)
        have hnum : (2 * j₂ : ℝ) < (2 * M : ℝ) := (div_lt_div_iff_of_pos_right hpos2).mp hlt_r
        have : 2 * j₂ < 2 * M := by exact_mod_cast hnum
        omega
      have hM_lt : M < 2 ^ k₂ := by
        have h1 : 2 * j₁ + 1 < 2 ^ (k₁ + 1) := by rw [pow_succ']; omega
        have h2 : (2 * j₁ + 1) * 2 ^ d < 2 ^ (k₁ + 1) * 2 ^ d := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        rw [← pow_add, show k₁ + 1 + d = k₂ by omega] at h2
        exact h2
      have hle_v : (2 * M : ℝ) / (2 : ℝ) ^ (k₂ + 1) ≤ v := hmid_eq ▸ hv₁.1
      have hv_ub : v ≤ (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
        have h2 := hv₂.2
        split_ifs at h2 with hlast
        · have h1 : (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) = 1 := by
            have : (2 * j₂ + 2 : ℝ) = 2 * ((j₂ + 1 : ℕ) : ℝ) := by push_cast; ring
            rw [this, hlast, pow_succ']; push_cast; field_simp
          rw [h1]; exact h2
        · exact h2.le
      have hnum_le : (2 * M : ℝ) ≤ (2 * j₂ + 2 : ℝ) :=
        (div_le_div_iff_of_pos_right hpos2).mp (hle_v.trans hv_ub)
      have hM_le : 2 * M ≤ 2 * j₂ + 2 := by exact_mod_cast hnum_le
      have hM_eq : M = j₂ + 1 := by omega
      -- Then j₂ + 1 = M < 2^k₂ so j₂ + 1 ≠ 2^k₂, hence strict inequality v < (2*M)/2^(k₂+1)
      have hne_last : j₂ + 1 ≠ 2 ^ k₂ := by omega
      have hv_strict : v < (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
        have h2 := hv₂.2; rwa [if_neg hne_last] at h2
      have h2M : (2 * M : ℝ) = (2 * j₂ + 2 : ℝ) := by exact_mod_cast (show 2 * M = 2 * j₂ + 2 by omega)
      rw [h2M] at hle_v
      exact not_lt.mpr hle_v hv_strict
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hcontra k' k j' j hlt hj' hj_lt hu' hv' ⟨hu_ge, hu_lt'⟩ hv_right
    · exact hcontra k k' j j' hlt hj_lt hj' ⟨hu_ge, hu_lt'⟩ hv_right hu' hv'
  subst hk_eq
  have hj_eq : j' = j := by
    by_contra hne
    have hdisj := dyadicRight_pairwiseDisjoint k
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj'))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt)) hne
    exact Set.disjoint_left.mp hdisj hv' hv_right
  congr 1; exact Fin.ext hj_eq

/-- Countable Minkowski inequality in `L^q` (`1 ≤ q`) for `ℝ≥0∞`-valued measurable functions. -/
lemma lintegral_tsum_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, (∑' n, f n x) ^ q ∂μ) ^ (1 / q) ≤ ∑' n, (∫⁻ x, (f n x) ^ q ∂μ) ^ (1 / q) := by
  have hq_pos : 0 < q := by linarith
  have hfin : ∀ N : ℕ,
      (∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ q ∂μ) ^ (1 / q) ≤
        ∑ n ∈ Finset.range N, (∫⁻ x, (f n x) ^ q ∂μ) ^ (1 / q) := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, ENNReal.zero_rpow_of_pos hq_pos,
        lintegral_zero, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / q), le_refl]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hadd_eq : ∀ x, ∑ n ∈ Finset.range (N + 1), f n x =
          (∑ n ∈ Finset.range N, f n x) + f N x := fun x => Finset.sum_range_succ _ N
      simp_rw [hadd_eq]
      have hm1 : AEMeasurable (fun x => ∑ n ∈ Finset.range N, f n x) μ :=
        (Finset.measurable_sum _ fun n _ => hf n).aemeasurable
      have hmink := ENNReal.lintegral_Lp_add_le hm1 (hf N).aemeasurable hq
      exact hmink.trans (add_le_add ih le_rfl)
  have hmono : Monotone (fun N x => (∑ n ∈ Finset.range N, f n x) ^ q) := by
    intro m n hmn x
    exact ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hq_pos.le
  have hsup : ∀ x, (∑' n, f n x) ^ q = ⨆ N : ℕ, (∑ n ∈ Finset.range N, f n x) ^ q := fun x => by
    rw [ENNReal.tsum_eq_iSup_nat]
    have hcont : Continuous (fun y : ℝ≥0∞ => y ^ q) := ENNReal.continuous_rpow_const
    exact (OrderIso.map_iSup (ENNReal.orderIsoRpow q hq_pos) _).symm ▸ rfl
  simp_rw [hsup]
  rw [lintegral_iSup (fun N => (Finset.measurable_sum _ fun n _ => hf n).pow_const q) hmono]
  have hcont : Continuous (fun y : ℝ≥0∞ => y ^ (1 / q)) := ENNReal.continuous_rpow_const
  rw [show (⨆ N, ∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ q ∂μ) ^ (1 / q) =
      ⨆ N, (∫⁻ x, (∑ n ∈ Finset.range N, f n x) ^ q ∂μ) ^ (1 / q) from
        OrderIso.map_iSup (ENNReal.orderIsoRpow (1 / q) (by positivity)) _]
  refine iSup_le fun N => (hfin N).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun M => ∑ n ∈ Finset.range M, (∫⁻ x, (f n x) ^ q ∂μ) ^ (1 / q)) N

/-- Mass bound for the preimage of a dyadic interval under a cumulative integral `Φ`. -/
lemma cumulative_preimage_mass_le {T M a b : ℝ} (hT : 0 < T) (hM : 0 < M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {g : ℝ → ℝ} (hg_nn : ∀ s, 0 ≤ g s) (hg_int : IntegrableOn g (Icc 0 T) volume)
    (hM_eq : ∫ s in Icc 0 T, g s = M) :
    ∫⁻ s in {s ∈ Icc 0 T | a ≤ (∫ r in Icc 0 s, g r) / M ∧ (∫ r in Icc 0 s, g r) / M < b},
      ENNReal.ofReal (g s) ≤ ENNReal.ofReal (M * (b - a)) := by
  let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, g r) / M
  have hΦ_eq_iI : ∀ s ∈ Icc 0 T, Φ s = (∫ r in (0 : ℝ)..s, g r) / M := fun s hs => by
    dsimp only [Φ]
    rw [intervalIntegral.integral_of_le hs.1, Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
    have hcont_iI : ContinuousOn (fun s => (∫ r in (0 : ℝ)..s, g r) / M) (Icc 0 T) := by
      refine ContinuousOn.div_const ?_ M
      have hint_uIcc : ∀ s ∈ Icc 0 T, IntervalIntegrable g volume 0 s := fun s hs => by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
        exact hg_int.mono_set (Icc_subset_Icc le_rfl hs.2)
      have hcont_fn : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, g r) (Icc 0 T) := by
        have hI : IntervalIntegrable g volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hg_int
        have := intervalIntegral.continuousOn_primitive_interval' (a := 0) hI left_mem_uIcc
        exact this.mono (by rw [uIcc_of_le hT.le])
      exact hcont_fn
    exact hcont_iI.congr hΦ_eq_iI
  have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
    intro s₁ hs₁ s₂ hs₂ hle
    dsimp only [Φ]
    apply div_le_div_of_nonneg_right _ hM.le
    exact setIntegral_mono_set (hg_int.mono_set (Icc_subset_Icc le_rfl hs₂.2))
      (Eventually.of_forall hg_nn) (Eventually.of_forall (Icc_subset_Icc le_rfl hle))
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ_eq_iI 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, zero_div]
  have hΦT : Φ T = 1 := by dsimp only [Φ]; rw [hM_eq, div_self hM.ne']
  -- By IVT, there exist s_a, s_b ∈ Icc 0 T with Φ s_a = a, Φ s_b = b
  have hIVT := intermediate_value_Icc hT.le hΦ_cont
  rw [hΦ0, hΦT] at hIVT
  let Sa : Set ℝ := {s ∈ Icc 0 T | a ≤ Φ s}
  let Sb : Set ℝ := {s ∈ Icc 0 T | b ≤ Φ s}
  have hSa_ne : Sa.Nonempty := ⟨T, ⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hab.trans hb⟩
  have hSb_ne : Sb.Nonempty := ⟨T, ⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hb⟩
  have hSa_bdd : BddBelow Sa := ⟨0, fun s hs => hs.1.1⟩
  have hSb_bdd : BddBelow Sb := ⟨0, fun s hs => hs.1.1⟩
  set sa : ℝ := sInf Sa
  set sb : ℝ := sInf Sb
  have hsa_mem : sa ∈ Icc 0 T := by
    constructor
    · exact le_csInf hSa_ne fun s hs => hs.1.1
    · exact csInf_le hSa_bdd ⟨⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hab.trans hb⟩
  have hsb_mem : sb ∈ Icc 0 T := by
    constructor
    · exact le_csInf hSb_ne fun s hs => hs.1.1
    · exact csInf_le hSb_bdd ⟨⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hb⟩
  have hSa_closed : IsClosed Sa := by
    have hclosed_Icc : IsClosed (Icc (0 : ℝ) T) := isClosed_Icc
    exact hΦ_cont.preimage_isClosed_of_isClosed hclosed_Icc isClosed_Ici
  have hSb_closed : IsClosed Sb :=
    hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hsa_in : sa ∈ Sa := hSa_closed.csInf_mem hSa_ne hSa_bdd
  have hsb_in : sb ∈ Sb := hSb_closed.csInf_mem hSb_ne hSb_bdd
  have hΦ_sa : Φ sa = a := by
    apply le_antisymm _ hsa_in.2
    obtain ⟨s', hs', hΦs'⟩ := hIVT ⟨ha, hab.trans hb⟩
    have hle : sa ≤ s' := csInf_le hSa_bdd ⟨hs', hΦs'.ge⟩
    exact (hΦ_mono hsa_mem hs' hle).trans hΦs'.le
  have hΦ_sb : Φ sb = b := by
    apply le_antisymm _ hsb_in.2
    obtain ⟨s', hs', hΦs'⟩ := hIVT ⟨ha.trans hab, hb⟩
    have hle : sb ≤ s' := csInf_le hSb_bdd ⟨hs', hΦs'.ge⟩
    exact (hΦ_mono hsb_mem hs' hle).trans hΦs'.le
  have hsab : sa ≤ sb := csInf_le_csInf hSa_bdd hSb_ne fun s hs => ⟨hs.1, hab.trans hs.2⟩
  have hsub : {s ∈ Icc 0 T | a ≤ Φ s ∧ Φ s < b} ⊆ Icc sa sb := by
    intro s ⟨hs, ha_le, hb_lt⟩
    refine ⟨csInf_le hSa_bdd ⟨hs, ha_le⟩, ?_⟩
    by_contra hgt
    push Not at hgt
    have hge : b ≤ Φ s := hΦ_sb ▸ hΦ_mono hsb_mem hs hgt.le
    linarith
  have hdiff : ∫ s in Icc sa sb, g s = M * (b - a) := by
    have h1 := integral_Icc_eq_integral_Ioc (f := g) (μ := volume) (x := sa) (y := sb)
    have h2 : ∫ s in Ioc sa sb, g s = (∫ s in (0 : ℝ)..sb, g s) - (∫ s in (0 : ℝ)..sa, g s) := by
      rw [← intervalIntegral.integral_of_le hsab]
      have hI1 : IntervalIntegrable g volume 0 sa :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hsa_mem.1).mpr
          (hg_int.mono_set (Icc_subset_Icc le_rfl hsa_mem.2))
      have hI2 : IntervalIntegrable g volume sa sb :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hsab).mpr
          (hg_int.mono_set (Icc_subset_Icc hsa_mem.1 hsb_mem.2))
      linarith [intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    rw [h1, h2]
    have ha' : ∫ r in (0 : ℝ)..sa, g r = M * a := by
      have := hΦ_eq_iI sa hsa_mem; rw [hΦ_sa] at this
      have hmul := (eq_div_iff hM.ne').mp this
      linarith
    have hb' : ∫ r in (0 : ℝ)..sb, g r = M * b := by
      have := hΦ_eq_iI sb hsb_mem; rw [hΦ_sb] at this
      have hmul := (eq_div_iff hM.ne').mp this
      linarith
    rw [ha', hb']; ring
  calc ∫⁻ s in {s ∈ Icc 0 T | a ≤ Φ s ∧ Φ s < b}, ENNReal.ofReal (g s)
      ≤ ∫⁻ s in Icc sa sb, ENNReal.ofReal (g s) := lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ s in Icc sa sb, g s) :=
        (ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set (Icc_subset_Icc hsa_mem.1 hsb_mem.2))
          (Eventually.of_forall hg_nn)).symm
    _ = ENNReal.ofReal (M * (b - a)) := by rw [hdiff]

open Classical in
/-- Abstract Christ-Kiselev lemma for `1 ≤ p < q < ∞` on `[0, T]`. -/
lemma christ_kiselev {p q T A : ℝ} (hp : 1 ≤ p) (hpq : p < q) (hT : 0 < T) (hA : 0 < A)
    {w : ℝ → ℝ} (hw_m : Measurable w) (hw_nn : ∀ s, 0 ≤ w s)
    (hw_int : IntegrableOn (fun s => (w s) ^ p) (Icc 0 T) volume)
    (hM_pos : 0 < ∫ s in Icc 0 T, (w s) ^ p)
    {Op : Set ℝ → ℝ → ℝ≥0∞} {Op_ret : ℝ → ℝ≥0∞}
    (hOp_m : ∀ E, MeasurableSet E → Measurable (Op E))
    (hOp_bdd : ∀ E, MeasurableSet E → E ⊆ Icc 0 T →
      (∫⁻ t in Icc 0 T, (Op E t) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal A * (∫⁻ s in E, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p))
    (hsplit : ∀ t ∈ Icc 0 T,
      let M := ∫ s in Icc 0 T, (w s) ^ p
      let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M
      Op_ret t ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
        if Φ t ∈ dyadicRight k j then
          Op {s ∈ Icc 0 T | Φ s ∈ dyadicLeft k j} t else 0) :
    (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (A * (2 : ℝ) ^ (-(1 / p)) / (1 - (2 : ℝ) ^ (-(1 / p - 1 / q)))) *
        (∫⁻ s in Icc 0 T, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p) := by
  set M : ℝ := ∫ s in Icc 0 T, (w s) ^ p with hM_def
  let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by linarith
  have hq_ge1 : 1 ≤ q := by linarith
  let Φ0 : ℝ → ℝ := fun s => (∫ r in Icc 0 (min s T), (w r) ^ p) / M
  have hΦ_eq_on : ∀ s ∈ Icc 0 T, Φ s = Φ0 s := fun s hs => by
    dsimp only [Φ, Φ0]; rw [min_eq_left hs.2]
  have hΦ0_m : Measurable Φ0 := by
    have h1 : Measurable (fun s : ℝ => ∫ r in Icc 0 (min s T), (w r) ^ p) := by
      have hprod : Measurable (fun u : ℝ × ℝ =>
          if 0 ≤ u.2 ∧ u.2 ≤ min u.1 T then ENNReal.ofReal ((w u.2) ^ p) else 0) :=
        (((hw_m.comp measurable_snd).pow_const p).ennreal_ofReal).ite
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_fst.min measurable_const)))
          measurable_const
      have htoReal : Measurable (fun s : ℝ =>
          (∫⁻ r, if 0 ≤ r ∧ r ≤ min s T then ENNReal.ofReal ((w r) ^ p) else 0).toReal) :=
        hprod.lintegral_prod_right'.ennreal_toReal
      have hfn_eq : (fun s : ℝ =>
          (∫⁻ r, if 0 ≤ r ∧ r ≤ min s T then ENNReal.ofReal ((w r) ^ p) else 0).toReal) =
          (fun s : ℝ => ∫ r in Icc 0 (min s T), (w r) ^ p) := by
        ext s
        have hint_s : IntegrableOn (fun r => (w r) ^ p) (Icc 0 (min s T)) volume :=
          hw_int.mono_set (Icc_subset_Icc le_rfl (min_le_right s T))
        have hind : ∀ r, (if 0 ≤ r ∧ r ≤ min s T then ENNReal.ofReal ((w r) ^ p) else 0) =
            (Icc 0 (min s T)).indicator (fun r => ENNReal.ofReal ((w r) ^ p)) r := fun r => by
          simp [Set.indicator]
        simp_rw [hind]
        rw [lintegral_indicator measurableSet_Icc,
          ← ofReal_integral_eq_lintegral_ofReal hint_s
            (Eventually.of_forall fun r => rpow_nonneg (hw_nn r) _),
          ENNReal.toReal_ofReal (integral_nonneg fun r => rpow_nonneg (hw_nn r) _)]
      exact hfn_eq ▸ htoReal
    exact h1.div_const M
  let Eset : ℕ → ℕ → Set ℝ := fun k j => {s ∈ Icc 0 T | Φ s ∈ dyadicLeft k j}
  have hEset_eq : ∀ k j, Eset k j = Icc 0 T ∩ Φ0 ⁻¹' dyadicLeft k j := fun k j => by
    ext s; simp only [Eset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hs, hΦ⟩; exact ⟨hs, hΦ_eq_on s hs ▸ hΦ⟩
    · rintro ⟨hs, hΦ⟩; exact ⟨hs, (hΦ_eq_on s hs).symm ▸ hΦ⟩
  have hEset_m : ∀ k j, MeasurableSet (Eset k j) := fun k j => by
    rw [hEset_eq]
    exact measurableSet_Icc.inter (hΦ0_m (measurableSet_dyadicLeft k j))
  have hEset_sub : ∀ k j, Eset k j ⊆ Icc 0 T := fun _ _ _ hs => hs.1
  let Fk : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    ∑ j ∈ Finset.range (2 ^ k), if Φ0 t ∈ dyadicRight k j then Op (Eset k j) t else 0
  have hFk_m : ∀ k, Measurable (Fk k) := fun k => by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (hOp_m (Eset k j) (hEset_m k j)).ite (hΦ0_m (measurableSet_dyadicRight k j)) measurable_const
  have hpt_le : ∀ t ∈ Icc 0 T, Op_ret t ≤ ∑' k : ℕ, Fk k t := fun t ht => by
    refine (hsplit t ht).trans_eq ?_
    refine tsum_congr fun k => Finset.sum_congr rfl fun j _ => ?_
    have hΦt : (∫ r in Icc 0 t, (w r) ^ p) / M = Φ0 t := hΦ_eq_on t ht
    simp only [hΦt, Eset, Φ]
  have hstep1 : (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q) ≤
      ∑' k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) := by
    have hmono : (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q) ≤
        (∫⁻ t in Icc 0 T, (∑' k : ℕ, Fk k t) ^ q) ^ (1 / q) :=
      ENNReal.rpow_le_rpow
        (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht =>
          ENNReal.rpow_le_rpow (hpt_le t ht) hq_pos.le))
        (by positivity)
    exact hmono.trans (lintegral_tsum_rpow_le (volume.restrict (Icc 0 T)) hFk_m hq_ge1)
  -- Bound each level k using disjointness of dyadicRight k j
  have hlevel : ∀ k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / p - 1 / q)))) ^ k := by
    intro k
    have hFk_pow : ∀ t, (Fk k t) ^ q =
        ∑ j ∈ Finset.range (2 ^ k),
          if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0 := by
      intro t
      by_cases hex : ∃ j ∈ Finset.range (2 ^ k), Φ0 t ∈ dyadicRight k j
      · rcases hex with ⟨j0, hj0, hmem0⟩
        have hsum1 : Fk k t = Op (Eset k j0) t := by
          dsimp only [Fk]
          rw [Finset.sum_eq_single j0]
          · exact if_pos hmem0
          · intro j hj hne
            have hdisj := dyadicRight_pairwiseDisjoint k
              (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj0) hne
            exact if_neg (fun h => Set.disjoint_left.mp hdisj h hmem0)
          · intro h; exact False.elim (h hj0)
        have hsum2 : (∑ j ∈ Finset.range (2 ^ k),
            if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0) =
            (Op (Eset k j0) t) ^ q := by
          rw [Finset.sum_eq_single j0]
          · exact if_pos hmem0
          · intro j hj hne
            have hdisj := dyadicRight_pairwiseDisjoint k
              (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj0) hne
            exact if_neg (fun h => Set.disjoint_left.mp hdisj h hmem0)
          · intro h; exact False.elim (h hj0)
        rw [hsum1, hsum2]
      · push Not at hex
        have h0 : Fk k t = 0 := Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
        have h0' : (∑ j ∈ Finset.range (2 ^ k),
            if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
        rw [h0, h0', ENNReal.zero_rpow_of_pos hq_pos]
    simp_rw [hFk_pow]
    rw [lintegral_finsetSum _ fun j _ =>
      ((hOp_m (Eset k j) (hEset_m k j)).pow_const q).ite
        (hΦ0_m (measurableSet_dyadicRight k j)) measurable_const]
    have hterm : ∀ j ∈ Finset.range (2 ^ k),
        ∫⁻ t in Icc 0 T, (if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0) ≤
        ENNReal.ofReal (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) := by
      intro j hj
      have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
      have hdrop : ∫⁻ t in Icc 0 T, (if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0) ≤
          ∫⁻ t in Icc 0 T, (Op (Eset k j) t) ^ q :=
        lintegral_mono fun t => by split_ifs <;> [exact le_rfl; exact bot_le]
      have hbdd_q : ∫⁻ t in Icc 0 T, (Op (Eset k j) t) ^ q ≤
          (ENNReal.ofReal A * (∫⁻ s in Eset k j, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p)) ^ q := by
        have h1 := ENNReal.rpow_le_rpow (hOp_bdd (Eset k j) (hEset_m k j) (hEset_sub k j)) hq_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
      have ha : (0 : ℝ) ≤ (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by positivity
      have hab : (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) := by
        apply div_le_div_of_nonneg_right _ (by positivity); linarith
      have hb : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : 2 * j + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
        exact_mod_cast this
      have hmass := cumulative_preimage_mass_le hT hM_pos ha hab hb
        (fun s => rpow_nonneg (hw_nn s) p) hw_int hM_def.symm
      have hdiff_eq : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) - (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) =
          1 / (2 : ℝ) ^ (k + 1) := by ring
      rw [hdiff_eq, mul_one_div] at hmass
      have hmass' : ∫⁻ s in Eset k j, ENNReal.ofReal ((w s) ^ p) ≤
          ENNReal.ofReal (M / (2 : ℝ) ^ (k + 1)) := hmass
      calc ∫⁻ t in Icc 0 T, (if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0)
          ≤ ∫⁻ t in Icc 0 T, (Op (Eset k j) t) ^ q := hdrop
        _ ≤ (ENNReal.ofReal A * (∫⁻ s in Eset k j, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p)) ^ q := hbdd_q
        _ ≤ (ENNReal.ofReal A * (ENNReal.ofReal (M / (2 : ℝ) ^ (k + 1))) ^ (1 / p)) ^ q :=
            ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmass' (by positivity))) hq_pos.le
        _ = ENNReal.ofReal (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_eq_div, ENNReal.ofReal_rpow_of_nonneg hA.le hq_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    have hsum_le : (∑ j ∈ Finset.range (2 ^ k),
        ∫⁻ t in Icc 0 T, (if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ k * (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p))) := by
      calc (∑ j ∈ Finset.range (2 ^ k),
              ∫⁻ t in Icc 0 T, (if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0))
          ≤ ∑ _j ∈ Finset.range (2 ^ k), ENNReal.ofReal (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) :=
            Finset.sum_le_sum hterm
        _ = (2 ^ k : ℕ) * ENNReal.ofReal (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((2 : ℝ) ^ k * (A ^ q * (M / (2 : ℝ) ^ (k + 1)) ^ (q / p))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; push_cast; rfl
    refine (ENNReal.rpow_le_rpow hsum_le (by positivity)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      ← rpow_mul hA.le, mul_one_div_cancel hq_pos.ne', rpow_one,
      ← rpow_mul (by positivity),
      show q / p * (1 / q) = 1 / p by field_simp [hp_pos.ne', hq_pos.ne'],
      div_rpow hM_pos.le (by positivity),
      ← rpow_natCast (2 : ℝ) k, ← rpow_mul (by norm_num),
      ← rpow_natCast (2 : ℝ) (k + 1), ← rpow_mul (by norm_num),
      ← rpow_natCast ((2 : ℝ) ^ (-(1 / p - 1 / q))) k, ← rpow_mul (by norm_num)]
    have h2pow : (2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p))) =
        M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by
      have hdiv_pow : (2 : ℝ) ^ ((k : ℝ) * (1 / q)) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p)) =
          (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by
        rw [← rpow_sub (by norm_num), ← rpow_add (by norm_num)]
        congr 1; push_cast; ring
      calc (2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p)))
          = M ^ (1 / p) * ((2 : ℝ) ^ ((k : ℝ) * (1 / q)) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p))) := by ring
        _ = M ^ (1 / p) * ((2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ))) := by rw [hdiv_pow]
        _ = M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by ring
    calc (2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (A * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p))))
        = A * ((2 : ℝ) ^ ((k : ℝ) * (1 / q)) * (M ^ (1 / p) / (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (1 / p)))) := by ring
      _ = A * (M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ))) := by rw [h2pow]
      _ = A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p)) * (2 : ℝ) ^ (-(1 / p - 1 / q) * (k : ℝ)) := by ring
  -- Sum the geometric series
  set r : ℝ := (2 : ℝ) ^ (-(1 / p - 1 / q)) with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by
    rw [hr_def]
    have hexp : -(1 / p - 1 / q) < 0 := by
      have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp_pos hpq
      linarith
    exact rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
  have hgeom : ∑' k : ℕ, (ENNReal.ofReal r) ^ k = ENNReal.ofReal (1 / (1 - r)) := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le,
      one_div, ENNReal.ofReal_inv_of_pos (by linarith)]
  have hM_lint : (∫⁻ s in Icc 0 T, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p) =
      ENNReal.ofReal (M ^ (1 / p)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hw_int
      (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _),
      ← hM_def, ENNReal.ofReal_rpow_of_nonneg hM_pos.le (by positivity)]
  calc (∫⁻ t in Icc 0 T, (Op_ret t) ^ q) ^ (1 / q)
      ≤ ∑' k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) := hstep1
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) * (ENNReal.ofReal r) ^ k :=
        ENNReal.tsum_le_tsum hlevel
    _ = ENNReal.ofReal (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) * ∑' k : ℕ, (ENNReal.ofReal r) ^ k :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) * ENNReal.ofReal (1 / (1 - r)) := by
        rw [hgeom]
    _ = ENNReal.ofReal (A * (2 : ℝ) ^ (-(1 / p)) / (1 - r)) *
          (∫⁻ s in Icc 0 T, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p) := by
        rw [hM_lint, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end ChristKiselev

section SchrodingerPropagator

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace


abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev L2R3 := Lp (α := R3) ℂ 2 (volume : Measure R3)

/-- The Fourier multiplier `ξ ↦ exp(-4 π² i t ‖ξ‖²)` of the free Schrödinger group `e^{i t Δ}`. -/
noncomputable def schrodMult (t : ℝ) (ξ : R3) : ℂ :=
  Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma norm_schrodMult (t : ℝ) (ξ : R3) : ‖schrodMult t ξ‖ = 1 := by
  unfold schrodMult
  exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_schrodMult (t : ℝ) : Measurable (schrodMult t) := by
  unfold schrodMult
  exact Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp
      ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)

lemma continuous_schrodMult (t : ℝ) : Continuous (schrodMult t) := by
  unfold schrodMult
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const)

lemma schrodMult_zero (ξ : R3) : schrodMult 0 ξ = 1 := by
  simp [schrodMult]

lemma schrodMult_add (t s : ℝ) (ξ : R3) :
    schrodMult (t + s) ξ = schrodMult t ξ * schrodMult s ξ := by
  simp only [schrodMult, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma conj_schrodMult (t : ℝ) (ξ : R3) :
    starRingEnd ℂ (schrodMult t ξ) = schrodMult (-t) ξ := by
  simp only [schrodMult, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma memLp_schrodMult_mul (t : ℝ) (g : L2R3) :
    MemLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ) 2 volume := by
  refine (Lp.memLp g).mono ?_ ?_
  · exact (measurable_schrodMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  · exact Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul]

/-- Pointwise multiplication by `schrodMult t` as a linear isometry on `L²(ℝ³)`. -/
noncomputable def schrodMultL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 where
  toFun g := (memLp_schrodMult_mul t g).toLp (fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ)
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards [(memLp_schrodMult_mul t (g₁ + g₂)).coeFn_toLp,
      (memLp_schrodMult_mul t g₁).coeFn_toLp, (memLp_schrodMult_mul t g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂,
      Lp.coeFn_add ((memLp_schrodMult_mul t g₁).toLp _) ((memLp_schrodMult_mul t g₂).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_schrodMult_mul t (c • g)).coeFn_toLp,
      (memLp_schrodMult_mul t g).coeFn_toLp,
      Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_schrodMult_mul t g).toLp _)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    simp only [Lp.norm_def, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine (eLpNorm_congr_ae (memLp_schrodMult_mul t g).coeFn_toLp).trans ?_
    refine eLpNorm_congr_norm_ae (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_schrodMult, one_mul]

lemma schrodMultL2_coeFn (t : ℝ) (g : L2R3) :
    (schrodMultL2 t g : R3 → ℂ) =ᵐ[volume] fun ξ => schrodMult t ξ * (g : R3 → ℂ) ξ :=
  (memLp_schrodMult_mul t g).coeFn_toLp

lemma schrodMultL2_zero (g : L2R3) : schrodMultL2 0 g = g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn 0 g] with ξ hξ
  rw [hξ, schrodMult_zero, one_mul]

lemma schrodMultL2_comp (t s : ℝ) (g : L2R3) :
    schrodMultL2 t (schrodMultL2 s g) = schrodMultL2 (t + s) g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn t (schrodMultL2 s g), schrodMultL2_coeFn s g,
    schrodMultL2_coeFn (t + s) g] with ξ h1 h2 h3
  rw [h1, h2, h3, schrodMult_add, mul_assoc]

lemma inner_schrodMultL2 (t : ℝ) (g₁ g₂ : L2R3) :
    inner ℂ (schrodMultL2 t g₁) g₂ = inner ℂ g₁ (schrodMultL2 (-t) g₂) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [schrodMultL2_coeFn t g₁, schrodMultL2_coeFn (-t) g₂] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, conj_schrodMult]
  ring

/-- The free Schrödinger propagator `e^{i t Δ}` as a linear isometry on `L²(ℝ³)`. -/
noncomputable def schrodL2 (t : ℝ) : L2R3 →ₗᵢ[ℂ] L2R3 :=
  ((Lp.fourierTransformₗᵢ R3 ℂ).symm.toLinearIsometry.comp (schrodMultL2 t)).comp
    (Lp.fourierTransformₗᵢ R3 ℂ).toLinearIsometry

lemma schrodL2_zero (f : L2R3) : schrodL2 0 f = f := by
  simp [schrodL2, schrodMultL2_zero]

lemma schrodL2_comp (t s : ℝ) (f : L2R3) :
    schrodL2 t (schrodL2 s f) = schrodL2 (t + s) f := by
  simp [schrodL2, schrodMultL2_comp]

lemma inner_schrodL2 (t : ℝ) (f g : L2R3) :
    inner ℂ (schrodL2 t f) g = inner ℂ f (schrodL2 (-t) g) := by
  have h1 : schrodL2 t f = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) := rfl
  have h2 : schrodL2 (-t) g = (Lp.fourierTransformₗᵢ R3 ℂ).symm
      (schrodMultL2 (-t) (Lp.fourierTransformₗᵢ R3 ℂ g)) := rfl
  rw [h1, h2, ← (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, inner_schrodMultL2,
    ← (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply]

open Classical in
/-- Function-level Schrödinger propagator on `R3 → ℂ` (zero outside `L²`). -/
noncomputable def schrodFun (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
  if h : MemLp f 2 volume then (schrodL2 t (h.toLp f) : R3 → ℂ) else 0

lemma schrodFun_of_memLp (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    schrodFun t f = (schrodL2 t (hf.toLp f) : R3 → ℂ) := by
  simp [schrodFun, hf]

lemma aestronglyMeasurable_schrodFun (t : ℝ) (f : R3 → ℂ) :
    AEStronglyMeasurable (schrodFun t f) volume := by
  by_cases h : MemLp f 2 volume
  · rw [schrodFun_of_memLp t h]; exact Lp.aestronglyMeasurable _
  · simp [schrodFun, h]; exact aestronglyMeasurable_zero

lemma schrodFun_L2_isometry (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal (‖schrodFun t f x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [schrodFun_of_memLp t hf]
  have hnorm : ‖schrodL2 t (hf.toLp f)‖ = ‖hf.toLp f‖ := (schrodL2 t).norm_map _
  have hsq : ∀ g : L2R3, ∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2) =
      ENNReal.ofReal (‖g‖ ^ 2) := fun g => by
    have he := Lp.norm_def g
    have h2 : eLpNorm (g : R3 → ℂ) 2 volume =
        (∫⁻ x, ENNReal.ofReal (‖(g : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        rpow_two]
    have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
    rw [he, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
      h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq, hnorm, ← hsq]
  refine lintegral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

lemma schrodFun_add_ae (t : ℝ) {f₁ f₂ : R3 → ℂ} (h₁ : MemLp f₁ 2 volume) (h₂ : MemLp f₂ 2 volume) :
    ∀ᵐ x, ‖schrodFun t (f₁ + f₂) x‖ ≤ ‖schrodFun t f₁ x‖ + ‖schrodFun t f₂ x‖ := by
  have h12 : MemLp (f₁ + f₂) 2 volume := h₁.add h₂
  rw [schrodFun_of_memLp t h12, schrodFun_of_memLp t h₁, schrodFun_of_memLp t h₂]
  have hto : h12.toLp (f₁ + f₂) = h₁.toLp f₁ + h₂.toLp f₂ := by
    apply Lp.ext
    filter_upwards [h12.coeFn_toLp, Lp.coeFn_add (h₁.toLp f₁) (h₂.toLp f₂),
      h₁.coeFn_toLp, h₂.coeFn_toLp] with x ha hb hc hd
    rw [ha, hb, Pi.add_apply, Pi.add_apply, hc, hd]
  rw [hto, map_add]
  filter_upwards [Lp.coeFn_add (schrodL2 t (h₁.toLp f₁)) (schrodL2 t (h₂.toLp f₂))] with x hx
  rw [hx, Pi.add_apply]
  exact norm_add_le _ _

lemma norm_fourierChar_coe (r : ℝ) : ‖(Real.fourierChar r : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (Real.fourierChar r).2

/-- On `L¹ ∩ L²`, the `L²` Fourier transform agrees a.e. with the integral Fourier transform `𝓕 f`. -/
lemma fourierL2_eq_ae_fourier {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
    rw [Real.fourier_eq]
    calc ‖∫ x, Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
        ≤ ∫ x, ‖Real.fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp [Circle.smul_def, norm_fourierChar_coe]
  have hdiff_loc : LocallyIntegrable
      (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFf_cont.locallyIntegrable
  suffices hzero : (fun ξ => ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =ᵐ[volume] 0 by
    filter_upwards [hzero] with ξ hξ; exact sub_eq_zero.mp hξ
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun g hg_smth hg_supp => ?_
  let ψ : SchwartzMap R3 ℂ :=
    (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
  have hψ_apply : ∀ ξ, (ψ : R3 → ℂ) ξ = (g ξ : ℂ) := fun _ => rfl
  have hψ_real : ∀ ξ, starRingEnd ℂ ((ψ : R3 → ℂ) ξ) = (g ξ : ℂ) := fun ξ => by
    rw [hψ_apply, Complex.conj_ofReal]
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
      ∫ ξ, g ξ • 𝓕 f ξ := by
    have hadj : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
        inner ℂ ((𝓕⁻ ψ).toLp 2 volume) (hf2.toLp f) := by
      have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).symm.inner_map_map
        (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))
      rw [LinearIsometryEquiv.symm_apply_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourierInv_eq ψ
    rw [hadj, L2.inner_def]
    have hL2_int : ∫ x, inner ℂ (((𝓕⁻ ψ).toLp 2 volume : R3 → ℂ) x) ((hf2.toLp f : R3 → ℂ) x) =
        ∫ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) * f x := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕⁻ ψ) 2 volume, hf2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hL2_int]
    have hconj_finv : ∀ x, starRingEnd ℂ (((𝓕⁻ ψ : SchwartzMap R3 ℂ) : R3 → ℂ) x) =
        ∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
    simp_rw [hconj_finv]
    have hprod_int : Integrable (Function.uncurry fun x ξ : R3 =>
        (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun x ξ : R3 =>
          (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 => Real.fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
          (Real.continuous_fourierChar.comp (continuous_inner.neg)).smul
            (Complex.continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
        exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
      have hdom : Integrable (Function.uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
        hf1.norm.mul_prod (ψ.integrable.norm)
      refine hdom.mono' hm (Eventually.of_forall fun ⟨x, ξ⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
    have hfub : ∫ x, (∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
        ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
      have hpull : ∀ x, (∫ ξ, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
          ∫ ξ, (Real.fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
        fun x => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; ring
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Complex.real_smul]
  have hinner_lhs : inner ℂ (ψ.toLp 2 volume) (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) =
      ∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hξ
    rw [hξ, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
  have hint1 : Integrable (fun ξ => g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume := by
    have h1 : Integrable (fun ξ => (ψ : R3 → ℂ) ξ * ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [hψ_apply, Complex.real_smul]
  have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
    refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
    · exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        rw [norm_smul, Real.norm_eq_abs, hψ_apply, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
  have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =
      (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) -
      ∫ ξ, g ξ • 𝓕 f ξ := by
    simp_rw [smul_sub]
    exact integral_sub hint1 hint2
  rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

/-- On `L¹ ∩ L²`, the `L²` inverse Fourier transform agrees a.e. with `𝓕⁻ g`. -/
lemma fourierInvL2_eq_ae_fourierInv {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
  have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
  have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
    rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [Circle.smul_def, norm_fourierChar_coe]
  have hdiff_loc : LocallyIntegrable
      (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub hFg_cont.locallyIntegrable
  suffices hzero : (fun x => (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =ᵐ[volume] 0 by
    filter_upwards [hzero] with x hx; exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun h hh_smth hh_supp => ?_
  let ψ : SchwartzMap R3 ℂ :=
    (hh_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hh_smth)
  have hψ_apply : ∀ x, (ψ : R3 → ℂ) x = (h x : ℂ) := fun _ => rfl
  have hψ_real : ∀ x, starRingEnd ℂ ((ψ : R3 → ℂ) x) = (h x : ℂ) := fun x => Complex.conj_ofReal _
  have hinner_eq : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
      ∫ x, h x • 𝓕⁻ g x := by
    have hadj : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
        inner ℂ ((𝓕 ψ).toLp 2 volume) (hg2.toLp g) := by
      have h1 := (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map
        (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g))
      rw [LinearIsometryEquiv.apply_symm_apply] at h1
      rw [← h1]
      congr 1
      exact SchwartzMap.toLp_fourier_eq ψ
    rw [hadj, L2.inner_def]
    have hL2_int : ∫ ξ, inner ℂ (((𝓕 ψ).toLp 2 volume : R3 → ℂ) ξ) ((hg2.toLp g : R3 → ℂ) ξ) =
        ∫ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) * g ξ := by
      refine integral_congr_ae ?_
      filter_upwards [SchwartzMap.coeFn_toLp (𝓕 ψ) 2 volume, hg2.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, mul_comm]
    rw [hL2_int]
    have hconj_f : ∀ ξ, starRingEnd ℂ (((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) =
        ∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
      congr 1
      rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
      congr 1; simp [mul_comm, map_ofNat]
    simp_rw [hconj_f]
    have hprod_int : Integrable (Function.uncurry fun ξ x : R3 =>
        (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun ξ x : R3 =>
          (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 => Real.fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
          (Real.continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
            (Complex.continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
        exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
      have hdom : Integrable (Function.uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
        hg1.norm.mul_prod (ψ.integrable.norm)
      refine hdom.mono' hm (Eventually.of_forall fun ⟨ξ, x⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
    have hfub : ∫ ξ, (∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
        ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
      have hpull : ∀ ξ, (∫ x, Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
          ∫ x, (Real.fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
        fun ξ => (integral_mul_const _ _).symm
      simp_rw [hpull]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
    rw [hfub]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [Complex.real_smul]
  have hinner_lhs : inner ℂ (ψ.toLp 2 volume) ((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g)) =
      ∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume] with x hx
    rw [hx, RCLike.inner_apply, hψ_real, Complex.real_smul, mul_comm]
  have hint1 : Integrable (fun x => h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume := by
    have h1 : Integrable (fun x => (ψ : R3 → ℂ) x * (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) volume :=
      (ψ.memLp 2 volume).integrable_mul (Lp.memLp _)
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [hψ_apply, Complex.real_smul]
  have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
    refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
    · exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [norm_smul, Real.norm_eq_abs, hψ_apply, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
  have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =
      (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) -
      ∫ x, h x • 𝓕⁻ g x := by
    simp_rw [smul_sub]
    exact integral_sub hint1 hint2
  rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

/-- 3D Schrödinger dispersive estimate `L¹ → L^∞`:
for `t ≠ 0` and `f ∈ L¹ ∩ L²`, `‖e^{i t Δ} f‖_{L^∞} ≤ (4 π |t|)^{-3/2} ‖f‖_{L¹}`. -/
lemma schrodFun_dispersive_L1_Linf {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ∀ᵐ x, ‖schrodFun t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  -- Regularize by Gaussian factor exp(-4 π² ε ‖ξ‖²) with ε = 1/(n+1) → 0
  have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
    fourierL2_eq_ae_fourier hf1 hf2
  have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
    rw [Real.fourier_eq]
    calc ‖∫ y, Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
        ≤ ∫ y, ‖Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, ‖f y‖ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp [Circle.smul_def, norm_fourierChar_coe]
  let b : ℕ → ℂ := fun n => ((4 * π ^ 2 : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hb_re : ∀ n : ℕ, 0 < (b n).re := fun n => by
    have hre : (b n).re = 4 * π ^ 2 * (1 / ((n : ℝ) + 1)) := by
      dsimp only [b]
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hre]; positivity
  have hb_norm_ge : ∀ n : ℕ, 4 * π ^ 2 * |t| ≤ ‖b n‖ := fun n => by
    dsimp only [b]
    have h1 : ‖((4 * π ^ 2 : ℝ) : ℂ)‖ = 4 * π ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : |t| ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
      have him : (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
      calc |t| = |(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I).im| := by rw [him]
        _ ≤ ‖(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := Complex.abs_im_le_norm _
    rw [norm_mul, h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  let m : ℕ → R3 → ℂ := fun n ξ => Complex.exp (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
  have hm_norm_le : ∀ n ξ, ‖m n ξ‖ ≤ 1 := fun n ξ => by
    dsimp only [m]
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre : (-(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)).re = -((b n).re * ‖ξ‖ ^ 2) := by
      rw [mul_comm, Complex.re_ofReal_mul, Complex.neg_re]; ring
    rw [hre]; nlinarith [hb_re n, sq_nonneg ‖ξ‖]
  have hm_int : ∀ n, Integrable (m n) volume := fun n => by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (hb_re n) 0 0
    simpa [m] using h
  have hm_cont : ∀ n, Continuous (m n) := fun n =>
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))
  let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
  have hg1 : ∀ n, Integrable (g n) volume := fun n => by
    refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
    · exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => by
        dsimp only [g]
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
  have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
    refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)
  -- Pointwise bound on 𝓕⁻ (g n) x via Fubini + fourier_gaussian_innerProductSpace
  have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
    intro n x
    have hprod_int : Integrable (Function.uncurry fun ξ y : R3 =>
        Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
      have hm_meas : AEStronglyMeasurable (Function.uncurry fun ξ y : R3 =>
          Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
        have hc1 : Continuous (fun p : R3 × R3 =>
            Real.fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
          have hc_f1 : Continuous (fun p : R3 × R3 => Real.fourierChar ⟪x, p.1⟫_ℝ) :=
            Real.continuous_fourierChar.comp (continuous_const.inner continuous_fst)
          have hc_f2 : Continuous (fun p : R3 × R3 => (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
            continuous_subtype_val.comp
              (Real.continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
          exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
        have heq : (Function.uncurry fun ξ y : R3 =>
            Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
            fun p : R3 × R3 => (Real.fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (Real.fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
          ext ⟨ξ, y⟩; simp [Function.uncurry, Circle.smul_def, mul_assoc]
        rw [heq]
        exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
      have hdom : Integrable (Function.uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
        (hm_int n).norm.mul_prod hf1.norm
      refine hdom.mono' hm_meas (Eventually.of_forall fun ⟨ξ, y⟩ => ?_)
      simp [Function.uncurry, Circle.smul_def, norm_fourierChar_coe]
    have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
      rw [Real.fourierInv_eq]
      have hinner : ∀ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
          ∫ y, Real.fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
        dsimp only [g]
        rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
          ← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
      simp_rw [hinner]
      rw [integral_integral_swap hprod_int]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [Real.fourier_eq, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      have hchar : (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
          (Real.fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
        rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
        congr 1
        rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
        push_cast; ring
      calc (Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
          = ((Real.fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
        _ = (Real.fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
    rw [hfinv_eq]
    have hker_bdd : ∀ w : R3, ‖𝓕 (m n) w‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
      intro w
      have hgf := fourier_gaussian_innerProductSpace (V := R3) (hb_re n) w
      have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
      rw [hdim] at hgf
      have hm_eq : 𝓕 (m n) w = ((π : ℂ) / b n) ^ ((3 : ℂ) / 2) *
          Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n) := by
        simpa [m] using hgf
      rw [hm_eq, norm_mul]
      have hexp_le : ‖Complex.exp (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n)‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        have hre : (-(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) / b n).re =
            -(π ^ 2 * ‖w‖ ^ 2 * (b n).re / Complex.normSq (b n)) := by
          have hnum_eq : -(π : ℂ) ^ 2 * ((‖w‖ ^ 2 : ℝ) : ℂ) = ((-(π ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
            push_cast; ring
          rw [div_eq_mul_inv, hnum_eq, Complex.re_ofReal_mul, Complex.inv_re]
          ring
        rw [hre]
        have hnsq : 0 ≤ Complex.normSq (b n) := Complex.normSq_nonneg _
        have hnum : 0 ≤ π ^ 2 * ‖w‖ ^ 2 * (b n).re := mul_nonneg (by positivity) (hb_re n).le
        linarith [div_nonneg hnum hnsq]
      have hpow_le : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) := by
        have hdiv_ne : (π : ℂ) / b n ≠ 0 := by
          apply div_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
          intro h0; have := hb_re n; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
        have hnorm_cpow : ‖((π : ℂ) / b n) ^ ((3 : ℂ) / 2)‖ = ‖(π : ℂ) / b n‖ ^ (3 / 2 : ℝ) := by
          rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.norm_exp,
            Real.rpow_def_of_pos (norm_pos_iff.mpr hdiv_ne)]
          congr 1
          have h32 : ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [h32, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
            Complex.log_re]
        rw [hnorm_cpow, norm_div, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]
        have hle_base : π / ‖b n‖ ≤ (4 * π * |t|)⁻¹ := by
          have h4t : 0 < 4 * π * |t| := by positivity
          have hbn_pos : 0 < ‖b n‖ := lt_of_lt_of_le (by positivity) (hb_norm_ge n)
          rw [div_le_iff₀ hbn_pos, inv_mul_eq_div, le_div_iff₀ h4t]
          have := hb_norm_ge n
          nlinarith [pi_pos, abs_pos.mpr ht]
        rw [rpow_neg (by positivity), ← inv_rpow (by positivity)]
        exact rpow_le_rpow (by positivity) hle_base (by norm_num)
      exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le).trans hpow_le
    calc ‖∫ y, 𝓕 (m n) (y - x) * f y‖
        ≤ ∫ y, ‖𝓕 (m n) (y - x) * f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ‖f y‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hf1.norm.const_mul _) (Eventually.of_forall fun y => ?_)
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hker_bdd (y - x)) (norm_nonneg _)
      _ = (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := integral_const_mul _ _
  -- Show g n → schrodMult t * 𝓕 f in L² as n → ∞, hence 𝓕⁻ (g n) → schrodFun t f in L²
  have hL2_tendsto : Tendsto (fun n : ℕ =>
      (Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n))) atTop
      (𝓝 (schrodL2 t (hf2.toLp f))) := by
    have hmult_eq : schrodL2 t (hf2.toLp f) =
        (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))) := rfl
    rw [hmult_eq]
    refine ((Lp.fourierTransformₗᵢ R3 ℂ).symm.continuous.tendsto _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sq : ∀ n : ℕ,
        ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
        ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2 := fun n => by
      have hsub_ae : (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun ξ => (m n ξ - schrodMult t ξ) * 𝓕 f ξ := by
        filter_upwards [Lp.coeFn_sub ((hg2 n).toLp (g n)) _, (hg2 n).coeFn_toLp,
          schrodMultL2_coeFn t _, hFf_eq] with ξ h1 h2 h3 h4
        rw [h1, Pi.sub_apply, h2, h3, h4]; dsimp only [g]; ring
      have hmem_sub := (Lp.memLp ((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)))).ae_eq hsub_ae
      have hsq_eq : ‖(hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f))‖ ^ 2 =
          (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)).toReal := by
        have h2 : eLpNorm (((hg2 n).toLp (g n) - schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) : L2R3) : R3 → ℂ) 2 volume =
            (∫⁻ ξ, ENNReal.ofReal (‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat]
          congr 1
          refine lintegral_congr fun ξ => ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
            rpow_two]
        rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [hsq_eq]
      have hint_sq : Integrable (fun ξ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
        hmem_sub.norm.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
      have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
      have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
      · intro n
        exact (((hm_cont n).sub (continuous_schrodMult t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
      · intro n
        exact Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
          have hle : ‖m n ξ - schrodMult t ξ‖ ≤ 2 := by
            calc ‖m n ξ - schrodMult t ξ‖ ≤ ‖m n ξ‖ + ‖schrodMult t ξ‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (norm_schrodMult t ξ).le
              _ = 2 := by norm_num
          have hsq : ‖m n ξ - schrodMult t ξ‖ ^ 2 ≤ 4 := by
            nlinarith [norm_nonneg (m n ξ - schrodMult t ξ)]
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · refine Eventually.of_forall fun ξ => ?_
        have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (schrodMult t ξ)) := by
          have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
              (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
            have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
              (Complex.continuous_ofReal.tendsto 0).comp h1n
            have hb_lim : Tendsto b atTop (𝓝 (((4 * π ^ 2 : ℝ) : ℂ) * ((0 : ℂ) + (t : ℂ) * Complex.I))) :=
              tendsto_const_nhds.mul (h1n_c.add tendsto_const_nhds)
            have hmul := (hb_lim.neg).mul_const ((‖ξ‖ ^ 2 : ℝ) : ℂ)
            convert hmul using 2
            push_cast; ring
          exact (Complex.continuous_exp.tendsto _).comp hexp_lim
        have hsub_lim : Tendsto (fun n : ℕ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
          have h1 := ((hm_lim.sub (tendsto_const_nhds (x := schrodMult t ξ))).mul_const (𝓕 f ξ)).norm.pow 2
          simpa using h1
        exact hsub_lim
    -- From ‖a_n‖² → 0 deduce ‖a_n‖ → 0
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
  -- Extract a.e. convergent subsequence in L²
  have hsubseq : TendstoInMeasure volume
      (fun n : ℕ => (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 n).toLp (g n)) : L2R3) : R3 → ℂ))
      atTop ((schrodL2 t (hf2.toLp f) : L2R3) : R3 → ℂ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hL2_tendsto)
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨φ, _hφ_mono, hφ_ae⟩ := hsubseq.exists_seq_tendsto_ae
  rw [schrodFun_of_memLp t hf2]
  have hfinv_all : ∀ᵐ x, ∀ n : ℕ,
      (((Lp.fourierTransformₗᵢ R3 ℂ).symm ((hg2 (φ n)).toLp (g (φ n))) : L2R3) : R3 → ℂ) x =
      𝓕⁻ (g (φ n)) x :=
    ae_all_iff.mpr fun n => fourierInvL2_eq_ae_fourierInv (hg1 (φ n)) (hg2 (φ n))
  filter_upwards [hφ_ae, hfinv_all] with x hx_lim hx_eq
  have hnorm_lim : Tendsto (fun n => ‖𝓕⁻ (g (φ n)) x‖) atTop (𝓝 ‖(schrodL2 t (hf2.toLp f) : R3 → ℂ) x‖) := by
    refine hx_lim.norm.congr fun n => ?_
    rw [hx_eq n]
  exact le_of_tendsto' hnorm_lim fun n => hpoint_bdd (φ n) x

/-- Interpolated 3D Schrödinger dispersive estimate `L^{r'} → L^r` for any `2 < r`. -/
lemma schrodFun_dispersive_Lr {t r : ℝ} (ht : t ≠ 0) (hr : 2 < r)
    {f : R3 → ℂ} (hf_L2 : MemLp f 2 volume)
    (hf_int : Integrable (fun x => ‖f x‖ ^ (r / (r - 1))) volume) :
    ∫⁻ x, ENNReal.ofReal (‖schrodFun t f x‖ ^ r) ≤
      ENNReal.ofReal (4 * r * 2 ^ (r - 2) / (r - 2) *
        ((4 * π * |t|) ^ (-(3 / 2 : ℝ))) ^ (r - 2) *
        (∫ x, ‖f x‖ ^ (r / (r - 1))) ^ (r - 1)) := by
  exact real_interpolation_L1_L2 volume
    (M := (4 * π * |t|) ^ (-(3 / 2 : ℝ))) (r := r) (by positivity) hr
    (fun g _ => aestronglyMeasurable_schrodFun t g)
    (fun f₁ f₂ h₁ h₂ => schrodFun_add_ae t h₁ h₂)
    (fun g hg1 hg2 => schrodFun_dispersive_L1_Linf ht hg1 hg2)
    (fun g hg2 => (schrodFun_L2_isometry t hg2).le)
    hf_L2 hf_int

end SchrodingerPropagator

section StrichartzEstimates

open EuclideanGeometry FourierTransform
open scoped RealInnerProductSpace InnerProductSpace

/- Strong continuity of `schrodL2` and properties of the `L^r` norm on `L2R3` -/

lemma continuous_schrodL2_apply (f : L2R3) : Continuous (fun t : ℝ => schrodL2 t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set g : L2R3 := Lp.fourierTransformₗᵢ R3 ℂ f
  have hnorm_sq : ∀ t : ℝ, ‖schrodL2 t f - schrodL2 t₀ f‖ ^ 2 =
      ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2 := fun t => by
    have h1 : ‖schrodL2 t f - schrodL2 t₀ f‖ = ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ := by
      have hsub : schrodL2 t f - schrodL2 t₀ f =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t g - schrodMultL2 t₀ g) := by
        rw [map_sub]; rfl
      rw [hsub, (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
    rw [h1]
    have hsub_ae : ((schrodMultL2 t g - schrodMultL2 t₀ g : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun ξ => (schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ := by
      filter_upwards [Lp.coeFn_sub (schrodMultL2 t g) (schrodMultL2 t₀ g),
        schrodMultL2_coeFn t g, schrodMultL2_coeFn t₀ g] with ξ h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; ring
    have hmem := (Lp.memLp (schrodMultL2 t g - schrodMultL2 t₀ g)).ae_eq hsub_ae
    have h2 : eLpNorm ((schrodMultL2 t g - schrodMultL2 t₀ g : L2R3) : R3 → ℂ) 2 volume =
        (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      congr 1
      refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
    have hsq : ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ ^ 2 =
        (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)).toReal := by
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_lim : Tendsto (fun t : ℝ => ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hdom : Integrable (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2) volume :=
      (Lp.memLp g).norm.integrable_sq.const_mul 4
    have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2)
      ?_ ?_ hdom ?_
    · exact Eventually.of_forall fun t =>
        (((continuous_schrodMult t).sub (continuous_schrodMult t₀)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable g)).norm.pow 2
    · exact Eventually.of_forall fun t => Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        have hle : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ 2 := by
          calc ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ ‖schrodMult t ξ‖ + ‖schrodMult t₀ ξ‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_schrodMult, norm_schrodMult]; norm_num
        have hsq : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ^ 2 ≤ 4 := by
          nlinarith [norm_nonneg (schrodMult t ξ - schrodMult t₀ ξ)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · refine Eventually.of_forall fun ξ => ?_
      have hc : Continuous (fun t : ℝ => schrodMult t ξ) := by
        unfold schrodMult
        exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
      have h1 := (((hc.tendsto t₀).sub (tendsto_const_nhds (x := schrodMult t₀ ξ))).mul_const
        ((g : R3 → ℂ) ξ)).norm.pow 2
      simpa using h1
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun t => ?_
  dsimp only [Function.comp_apply]
  rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]

lemma continuous_schrodL2_uncurry : Continuous (fun p : ℝ × L2R3 => schrodL2 p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, f₀⟩ ε hε
  have hc := Metric.continuous_iff.mp (continuous_schrodL2_apply f₀) t₀ (ε / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_spec⟩ := hc
  refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun ⟨t, f⟩ hdist => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 : dist (schrodL2 t f) (schrodL2 t f₀) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub, (schrodL2 t).norm_map, ← dist_eq_norm]
    exact hdist.2.trans_le (min_le_right _ _)
  have h2 : dist (schrodL2 t f₀) (schrodL2 t₀ f₀) < ε / 2 :=
    hδ_spec t (hdist.1.trans_le (min_le_left _ _))
  exact (dist_triangle _ (schrodL2 t f₀) _).trans_lt (by linarith)

lemma aestronglyMeasurable_schrodL2_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {t : X → ℝ} {F : X → L2R3}
    (ht : AEStronglyMeasurable t μ) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun x => schrodL2 (t x) (F x)) μ := by
  let t₀ := ht.mk t
  let F₀ := hF.mk F
  have ht₀ := ht.stronglyMeasurable_mk
  have hF₀ := hF.stronglyMeasurable_mk
  refine ⟨fun x => schrodL2 (t₀ x) (F₀ x), ?_, ?_⟩
  · refine stronglyMeasurable_of_tendsto atTop
      (f := fun n x => schrodL2 (ht₀.approx n x) (hF₀.approx n x))
      (fun n => ((ht₀.approx n).pair (hF₀.approx n) |>.map
        (fun p : ℝ × L2R3 => schrodL2 p.1 p.2)).stronglyMeasurable) ?_
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendsto_atTop.mp (hF₀.tendsto_approx x) (ε / 2) (by linarith)
    have h2 := Metric.tendsto_atTop.mp
      (((continuous_schrodL2_apply (F₀ x)).tendsto (t₀ x)).comp (ht₀.tendsto_approx x))
      (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := h2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have ha : dist (schrodL2 (ht₀.approx n x) (hF₀.approx n x)) (schrodL2 (ht₀.approx n x) (F₀ x)) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub, (schrodL2 _).norm_map, ← dist_eq_norm]
      exact hN₁ n (le_trans (le_max_left _ _) hn)
    have hb : dist (schrodL2 (ht₀.approx n x) (F₀ x)) (schrodL2 (t₀ x) (F₀ x)) < ε / 2 :=
      hN₂ n (le_trans (le_max_right _ _) hn)
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  · filter_upwards [ht.ae_eq_mk, hF.ae_eq_mk] with x h1 h2
    rw [h1, h2]

lemma aestronglyMeasurable_schrodL2_neg {F : ℝ → L2R3} {μ : Measure ℝ}
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun s => schrodL2 (-s) (F s)) μ :=
  aestronglyMeasurable_schrodL2_comp continuous_neg.aestronglyMeasurable hF

lemma integrableOn_schrodL2_neg {F : ℝ → L2R3} {E : Set ℝ}
    (hF : IntegrableOn F E volume) :
    IntegrableOn (fun s => schrodL2 (-s) (F s)) E volume :=
  hF.norm.mono' (aestronglyMeasurable_schrodL2_neg hF.aestronglyMeasurable)
    (Eventually.of_forall fun s => by rw [(schrodL2 (-s)).norm_map])

/-- The `r`-th power of the `L^r(ℝ³)` norm of an element of `L²(ℝ³)`. -/
noncomputable def L2LrPow (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)

/-- The `L^r(ℝ³)` norm (in `ℝ≥0∞`) of an element of `L²(ℝ³)`. -/
noncomputable def L2LrNorm (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
  (L2LrPow r v) ^ (1 / r)

lemma L2LrPow_eq_of_ae_eq {r : ℝ} {v : L2R3} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
    L2LrPow r v = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r) := by
  unfold L2LrPow
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx; rw [hx]

lemma L2LrNorm_eq_of_ae_eq {r : ℝ} {v : L2R3} {f : R3 → ℂ} (h : (v : R3 → ℂ) =ᵐ[volume] f) :
    L2LrNorm r v = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r)) ^ (1 / r) := by
  unfold L2LrNorm; rw [L2LrPow_eq_of_ae_eq h]

lemma L2LrPow_zero {r : ℝ} (hr : 0 < r) : L2LrPow r 0 = 0 := by
  rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_zero ℂ 2 volume)]
  simp [Real.zero_rpow hr.ne']

lemma L2LrNorm_zero {r : ℝ} (hr : 0 < r) : L2LrNorm r 0 = 0 := by
  unfold L2LrNorm; rw [L2LrPow_zero hr, ENNReal.zero_rpow_of_pos (by positivity)]

lemma L2LrPow_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrPow r v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hm : AEMeasurable (fun x => ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)) volume :=
      (((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r).ennreal_ofReal
    have hae := (lintegral_eq_zero_iff' hm).mp h0
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 volume] with x hx hz
    rw [hz, Pi.zero_apply]
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
    by_contra hne
    have hpos : 0 < ‖(v : R3 → ℂ) x‖ := norm_pos_iff.mpr hne
    exact not_lt.mpr hx (rpow_pos_of_pos hpos r)
  · intro h0; rw [h0, L2LrPow_zero hr]

lemma L2LrNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrNorm r v = 0 ↔ v = 0 := by
  unfold L2LrNorm
  rw [ENNReal.rpow_eq_zero_iff]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
    · exact (L2LrPow_eq_zero_iff hr v).mp h0
    · linarith [show (0 : ℝ) < 1 / r by positivity]
  · intro h0; left; exact ⟨(L2LrPow_eq_zero_iff hr v).mpr h0, by positivity⟩

lemma L2LrNorm_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (v : L2R3) :
    L2LrNorm r (c • v) = ENNReal.ofReal ‖c‖ * L2LrNorm r v := by
  unfold L2LrNorm
  rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_smul c v)]
  have h1 : ∀ x, ENNReal.ofReal (‖(c • (v : R3 → ℂ)) x‖ ^ r) =
      ENNReal.ofReal (‖c‖ ^ r) * ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) := fun x => by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (norm_nonneg _) _) (by positivity),
    ← rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', rpow_one]
  rfl

lemma L2LrNorm_add_le {r : ℝ} (hr : 1 ≤ r) (v₁ v₂ : L2R3) :
    L2LrNorm r (v₁ + v₂) ≤ L2LrNorm r v₁ + L2LrNorm r v₂ := by
  have hr_pos : 0 < r := by linarith
  have h1 : L2LrNorm r (v₁ + v₂) ≤
      (∫⁻ x, (ENNReal.ofReal ‖(v₁ : R3 → ℂ) x‖ + ENNReal.ofReal ‖(v₂ : R3 → ℂ) x‖) ^ r) ^ (1 / r) := by
    unfold L2LrNorm
    rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_add v₁ v₂)]
    refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
    rw [Pi.add_apply, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le)
  have h2 := ENNReal.lintegral_Lp_add_le
    ((Lp.aestronglyMeasurable v₁).norm.aemeasurable.ennreal_ofReal)
    ((Lp.aestronglyMeasurable v₂).norm.aemeasurable.ennreal_ofReal) hr
  have hrewrite : ∀ v : L2R3,
      (∫⁻ x, (ENNReal.ofReal ‖(v : R3 → ℂ) x‖) ^ r) ^ (1 / r) = L2LrNorm r v := fun v => by
    unfold L2LrNorm L2LrPow
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [hrewrite v₁, hrewrite v₂] at h2
  exact h1.trans h2

lemma L2LrNorm_finset_sum_le {r : ℝ} (hr : 1 ≤ r) {ι : Type*} (s : Finset ι) (v : ι → L2R3) :
    L2LrNorm r (∑ i ∈ s, v i) ≤ ∑ i ∈ s, L2LrNorm r (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [L2LrNorm_zero (by linarith : 0 < r)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (L2LrNorm_add_le hr _ _).trans (add_le_add le_rfl ih)

/-- Lower semicontinuity of `L2LrPow r` on `L2R3` via Fatou on an a.e.-convergent subsequence. -/
lemma L2LrPow_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v n)) := by
  by_cases htop : atTop.liminf (fun n => L2LrPow r (v n)) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨φ, hφ_lim, hφ_atTop⟩ := exists_seq_tendsto_liminf (f := atTop) (u := fun n => L2LrPow r (v n))
  have hvφ : Tendsto (v ∘ φ) atTop (𝓝 w) := hlim.comp hφ_atTop
  have hmeas : TendstoInMeasure volume (fun n => ((v (φ n) : L2R3) : R3 → ℂ)) atTop ((w : R3 → ℂ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
      (fun n => Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp hvφ
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rw [ENNReal.ofReal_zero] at h2
    refine h2.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hmeas.exists_seq_tendsto_ae
  have hfatou : L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v (φ (ψ n)))) := by
    unfold L2LrPow
    have hpt : (fun x => ENNReal.ofReal (‖(w : R3 → ℂ) x‖ ^ r)) =ᵐ[volume]
        fun x => atTop.liminf (fun n => ENNReal.ofReal (‖(v (φ (ψ n)) : R3 → ℂ) x‖ ^ r)) := by
      filter_upwards [hψ_ae] with x hx
      have hc : Continuous (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ r)) :=
        ENNReal.continuous_ofReal.comp (continuous_norm.rpow_const fun _ => Or.inr hr.le)
      exact ((hc.tendsto _).comp hx).liminf_eq.symm
    rw [lintegral_congr_ae hpt]
    exact lintegral_liminf_le' fun n =>
      (((Lp.aestronglyMeasurable _).norm.aemeasurable).pow_const r).ennreal_ofReal
  have hsub_lim : atTop.liminf (fun n => L2LrPow r (v (φ (ψ n)))) =
      atTop.liminf (fun n => L2LrPow r (v n)) :=
    (hφ_lim.comp hψ_mono.tendsto_atTop).liminf_eq
  rw [hsub_lim] at hfatou
  exact hfatou

lemma L2LrNorm_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
    (hlim : Tendsto v atTop (𝓝 w)) :
    L2LrNorm r w ≤ atTop.liminf (fun n => L2LrNorm r (v n)) := by
  have hpow := L2LrPow_le_liminf hr hlim
  have hmono := ENNReal.rpow_le_rpow hpow (by positivity : 0 ≤ 1 / r)
  refine hmono.trans_eq ?_
  have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / r)) := ENNReal.continuous_rpow_const
  exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ (1 / r))
    (fun a b hab => ENNReal.rpow_le_rpow hab (by positivity))
    (fun n => L2LrPow r (v n)) hc.continuousAt)

lemma isClosed_L2LrPow_le {r : ℝ} (hr : 0 < r) (c : ℝ≥0∞) :
    IsClosed {v : L2R3 | L2LrPow r v ≤ c} := by
  rw [← isSeqClosed_iff_isClosed]
  intro v w hv hlim
  exact (L2LrPow_le_liminf hr hlim).trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hv).frequently)

lemma measurable_L2LrNorm_comp {r : ℝ} (hr : 0 < r) {X : Type*} [MeasurableSpace X]
    {f : X → L2R3} (hf : StronglyMeasurable f) :
    Measurable (fun x => L2LrNorm r (f x)) := by
  let _ : MeasurableSpace L2R3 := borel L2R3
  have _ : BorelSpace L2R3 := ⟨rfl⟩
  have hm_pow : Measurable (L2LrPow r) := by
    refine measurable_of_Ioi fun c => ?_
    have hopen : IsOpen (L2LrPow r ⁻¹' Ioi c) := by
      have heq : L2LrPow r ⁻¹' Ioi c = {v : L2R3 | L2LrPow r v ≤ c}ᶜ := by
        ext v; simp [Set.mem_Ioi, not_le]
      rw [heq]
      exact (isClosed_L2LrPow_le hr c).isOpen_compl
    exact hopen.measurableSet
  exact (hm_pow.pow_const (1 / r)).comp hf.measurable

/-- Dispersive estimate `L^{r'} → L^r` expressed directly on `L2R3` via `L2LrNorm`. -/
lemma L2LrNorm_schrodL2_dispersive {t r : ℝ} (ht : t ≠ 0) (hr : 2 < r) (v : L2R3) :
    L2LrNorm r (schrodL2 t v) ≤
      ENNReal.ofReal ((4 * r * 2 ^ (r - 2) / (r - 2) *
        (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2))) ^ (1 / r) *
        |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r))) *
      L2LrNorm (r / (r - 1)) v := by
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  set r' : ℝ := r / (r - 1) with hr'_def
  have hr'_pos : 0 < r' := by positivity
  by_cases htop : L2LrNorm r' v = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · apply ne_of_gt; rw [ENNReal.ofReal_pos]
      have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
      have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
      have h3 : 0 < |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r)) := rpow_pos_of_pos (abs_pos.mpr ht) _
      positivity
  have hpow_ne_top : L2LrPow r' v ≠ ⊤ := by
    intro h
    apply htop
    unfold L2LrNorm; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  have hf_int : Integrable (fun x => ‖(v : R3 → ℂ) x‖ ^ r') volume := by
    refine ⟨(((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r').aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
    exact hpow_ne_top.lt_top
  have hdisp := schrodFun_dispersive_Lr ht hr (Lp.memLp v) hf_int
  have hv_eq : (Lp.memLp v).toLp (v : R3 → ℂ) = v := Lp.toLp_coeFn v (Lp.memLp v)
  rw [schrodFun_of_memLp t (Lp.memLp v), hv_eq] at hdisp
  have hpow : L2LrPow r (schrodL2 t v) ≤
      ENNReal.ofReal (4 * r * 2 ^ (r - 2) / (r - 2) *
        ((4 * π * |t|) ^ (-(3 / 2 : ℝ))) ^ (r - 2) *
        (∫ x, ‖(v : R3 → ℂ) x‖ ^ r') ^ (r - 1)) := hdisp
  have hint_nn : 0 ≤ ∫ x, ‖(v : R3 → ℂ) x‖ ^ r' :=
    integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
  have hL2LrNorm_v : L2LrNorm r' v = ENNReal.ofReal ((∫ x, ‖(v : R3 → ℂ) x‖ ^ r') ^ (1 / r')) := by
    unfold L2LrNorm L2LrPow
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  rw [hL2LrNorm_v]
  unfold L2LrNorm
  refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), ← rpow_mul hint_nn,
    mul_rpow (by positivity) (abs_nonneg t),
    mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity), ← rpow_mul (abs_nonneg t)]
  conv_rhs =>
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity)]
  have hexp1 : (r - 1) * (1 / r) = 1 / r' := by
    rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']
  have hexp2 : -(3 / 2 : ℝ) * ((r - 2) * (1 / r)) = -(3 / 2 : ℝ) * (1 - 2 / r) := by
    field_simp [hr_pos.ne']
  have hexp3 : -(3 / 2 : ℝ) * (r - 2) * (1 / r) = -(3 / 2 : ℝ) * ((r - 2) * (1 / r)) := by ring
  rw [hexp1, hexp3, hexp2]
  ring

/- Dual Strichartz estimate (`S^*`) -/

/-- Dual Strichartz estimate: for any 3D Schrödinger-admissible pair `(q, r)` with `2 < q, 2 < r`,
`‖∫ s in E, schrodL2 (-s) (F s)‖_{L²} ≤ C * ‖F‖_{L^{q'}(E; L^{r'})}`. -/
lemma dual_strichartz {q r : ℝ} (hq : 2 < q) (hr : 2 < r) (hadm : 2 / q + 3 / r = 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Set ℝ), MeasurableSet E →
      ∀ (F : ℝ → L2R3), IntegrableOn F E volume →
        ENNReal.ofReal ‖∫ s in E, schrodL2 (-s) (F s)‖ ≤
          ENNReal.ofReal C *
            (∫⁻ s in E, (L2LrNorm (r / (r - 1)) (F s)) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) := by
  classical
  have hq_pos : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  set q' : ℝ := q / (q - 1) with hq'_def
  set r' : ℝ := r / (r - 1) with hr'_def
  have hq'_pos : 0 < q' := by positivity
  have hr'_pos : 0 < r' := by positivity
  have hq'_gt1 : 1 < q' := by rw [hq'_def, one_lt_div hq1]; linarith
  have hr'_gt1 : 1 < r' := by rw [hr'_def, one_lt_div hr1]; linarith
  have hconj_q : q'.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hq'_gt1, ?_⟩
    rw [hq'_def]; field_simp [hq_pos.ne', hq1.ne']; ring
  have hconj_r : r.HolderConjugate r' := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']; ring
  have hadm_exp : -(3 / 2 : ℝ) * (1 - 2 / r) = -(2 / q) := by
    have : -(3 / 2 : ℝ) * (1 - 2 / r) = -(3 / 2) + 3 / r := by ring
    linarith
  obtain ⟨C_hls, hC_hls_pos, hC_hls⟩ := riesz1D_strong hq
  set C_disp : ℝ := (4 * r * 2 ^ (r - 2) / (r - 2) * (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2))) ^ (1 / r)
  have hC_disp_pos : 0 < C_disp := by
    dsimp only [C_disp]
    have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
    have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
    positivity
  set C : ℝ := Real.sqrt (C_disp * C_hls ^ (1 / q)) with hC_def
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_pos, fun E hE F hF_int => ?_⟩
  -- Handle infinite RHS trivially
  by_cases htop : (∫⁻ s in E, (L2LrNorm r' (F s)) ^ q') ^ (1 / q') = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  have hpow_ne_top : ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' ≠ ⊤ := by
    intro h; apply htop; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  -- Replace F by its measurable version F₀ on E
  let F₀ : ℝ → L2R3 := hF_int.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_ae : F =ᵐ[volume.restrict E] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
  let w : ℝ → ℝ := fun s => if s ∈ E then (L2LrNorm r' (F₀ s)).toReal else 0
  have hw_m : Measurable w :=
    ((measurable_L2LrNorm_comp hr'_pos hF₀_sm).ennreal_toReal).ite hE measurable_const
  have hw_nn : ∀ s, 0 ≤ w s := fun s => by dsimp only [w]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict E, L2LrNorm r' (F₀ s) ≠ ⊤ := by
    have hfin : ∫⁻ s in E, (L2LrNorm r' (F₀ s)) ^ q' < ⊤ := by
      have heq : ∫⁻ s in E, (L2LrNorm r' (F₀ s)) ^ q' = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF₀_ae] with s hs; rw [hs]
      rw [heq]; exact hpow_ne_top.lt_top
    have hae := ae_lt_top ((measurable_L2LrNorm_comp hr'_pos hF₀_sm).pow_const q') hfin.ne
    filter_upwards [hae] with s hs htop_s
    rw [htop_s, ENNReal.top_rpow_of_pos hq'_pos] at hs
    exact lt_irrefl ⊤ hs
  have hw_eq_ae : ∀ᵐ s ∂volume.restrict E, ENNReal.ofReal (w s) = L2LrNorm r' (F s) := by
    filter_upwards [ae_restrict_mem hE, hF₀_ae, hL2_ae_ne_top] with s hs hFs hne
    dsimp only [w]; rw [if_pos hs, hFs, ENNReal.ofReal_toReal hne]
  have hw_int : Integrable (fun s => (w s) ^ q') volume := by
    have hm : AEStronglyMeasurable (fun s => (w s) ^ q') volume := (hw_m.pow_const q').aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    have hind : ∀ s, ENNReal.ofReal ((w s) ^ q') = E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := fun s => by
      by_cases hs : s ∈ E
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
    have hcongr_ind : (∫⁻ s, ENNReal.ofReal ((w s) ^ q')) =
        ∫⁻ s, E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := lintegral_congr hind
    rw [hcongr_ind, lintegral_indicator hE]
    have hcongr : ∫⁻ s in E, ENNReal.ofReal ((w s) ^ q') = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw_eq_ae] with s hs
      rw [← ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le, hs]
    rw [hcongr]
    exact hpow_ne_top.lt_top
  have hw_int_eq : ENNReal.ofReal (∫ s, (w s) ^ q') = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
    rw [ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    have hind : ∀ s, ENNReal.ofReal ((w s) ^ q') = E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := fun s => by
      by_cases hs : s ∈ E
      · rw [Set.indicator_of_mem hs]
      · rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
    have hcongr_ind : (∫⁻ s, ENNReal.ofReal ((w s) ^ q')) =
        ∫⁻ s, E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := lintegral_congr hind
    rw [hcongr_ind, lintegral_indicator hE]
    refine lintegral_congr_ae ?_
    filter_upwards [hw_eq_ae] with s hs
    rw [← ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le, hs]
  -- Expand ‖I‖^2 = ‖inner I I‖ by pulling the Bochner integrals out one at a time
  set I : L2R3 := ∫ s in E, schrodL2 (-s) (F s) with hI_def
  have hG_int : IntegrableOn (fun s => schrodL2 (-s) (F s)) E volume := integrableOn_schrodL2_neg hF_int
  have hinner_I : inner ℂ I I = ∫ t in E, inner ℂ I (schrodL2 (-t) (F t)) := by
    have h1 := ((innerSL ℂ I).integral_comp_comm hG_int).symm
    simpa [hI_def] using h1
  have hinner_t : ∀ t : ℝ, inner ℂ I (schrodL2 (-t) (F t)) =
      ∫ s in E, inner ℂ (schrodL2 (-s) (F s)) (schrodL2 (-t) (F t)) := fun t => by
    have h1 : inner ℂ (schrodL2 (-t) (F t)) I =
        ∫ s in E, inner ℂ (schrodL2 (-t) (F t)) (schrodL2 (-s) (F s)) := by
      have h0 := ((innerSL ℂ (schrodL2 (-t) (F t))).integral_comp_comm hG_int).symm
      simpa [hI_def] using h0
    have h2 : inner ℂ I (schrodL2 (-t) (F t)) =
        starRingEnd ℂ (inner ℂ (schrodL2 (-t) (F t)) I) := (inner_conj_symm _ _).symm
    rw [h2, h1, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    exact inner_conj_symm _ _
  have hint_t_inner : IntegrableOn (fun t => ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) E volume := by
    have hdom : IntegrableOn (fun t => (∫ s in E, ‖F s‖) * ‖F t‖) E volume :=
      hF_int.norm.const_mul _
    have hm_inner : AEStronglyMeasurable
        (fun t => ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
      have harg1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ => schrodL2 (p.1 - p.2) (F p.2))
          ((volume.restrict E).prod (volume.restrict E)) :=
        aestronglyMeasurable_schrodL2_comp
          (continuous_fst.sub continuous_snd).aestronglyMeasurable
          hF_int.aestronglyMeasurable.comp_snd
      have harg2 : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.1)
          ((volume.restrict E).prod (volume.restrict E)) :=
        hF_int.aestronglyMeasurable.comp_fst
      have hjoint : AEStronglyMeasurable
          (Function.uncurry fun t s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖)
          ((volume.restrict E).prod (volume.restrict E)) :=
        (harg1.inner harg2).norm
      exact hjoint.integral_prod_right'
    refine hdom.mono' hm_inner (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hF_int.norm.mul_const _) (Eventually.of_forall fun s => ?_)
    calc ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
        ≤ ‖schrodL2 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
      _ = ‖F s‖ * ‖F t‖ := by rw [(schrodL2 (t - s)).norm_map]
  have hnorm_sq_le : ‖I‖ ^ 2 ≤
      ∫ t in E, ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := by
    have h1 : ‖I‖ ^ 2 = ‖inner ℂ I I‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
    have h2 : ‖inner ℂ I I‖ ≤ ∫ t in E, ‖inner ℂ I (schrodL2 (-t) (F t))‖ := by
      rw [hinner_I]; exact norm_integral_le_integral_norm _
    have h3 : ∀ t, ‖inner ℂ I (schrodL2 (-t) (F t))‖ ≤
        ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := fun t => by
      rw [hinner_t t]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← inner_schrodL2 t, schrodL2_comp, show t + -s = t - s by ring]
    rw [h1]
    exact h2.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hint_t_inner (Eventually.of_forall h3))
  -- Convert to lintegral and apply spatial Hölder + dispersive estimate
  have hofReal_sq : ENNReal.ofReal (‖I‖ ^ 2) ≤
      ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := by
    have hstep1 : ENNReal.ofReal (‖I‖ ^ 2) ≤
        ENNReal.ofReal (∫ t in E, ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) :=
      ENNReal.ofReal_le_ofReal hnorm_sq_le
    refine hstep1.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_t_inner (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)]
    refine lintegral_mono fun t => ?_
    have hint_s : IntegrableOn (fun s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) E volume := by
      have hdom : IntegrableOn (fun s => ‖F s‖ * ‖F t‖) E volume := hF_int.norm.mul_const _
      have hm_s : AEStronglyMeasurable (fun s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
        have h1 : AEStronglyMeasurable (fun s => schrodL2 (t - s) (F s)) (volume.restrict E) :=
          aestronglyMeasurable_schrodL2_comp
            (continuous_const.sub continuous_id).aestronglyMeasurable hF_int.aestronglyMeasurable
        exact (h1.inner aestronglyMeasurable_const).norm
      refine hdom.mono' hm_s (Eventually.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
          ≤ ‖schrodL2 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
        _ = ‖F s‖ * ‖F t‖ := by rw [(schrodL2 (t - s)).norm_map]
    rw [ofReal_integral_eq_lintegral_ofReal hint_s (Eventually.of_forall fun _ => norm_nonneg _)]
  -- Bound each inner product via spatial Hölder + L2LrNorm_schrodL2_dispersive
  have hinner_pt : ∀ t s : ℝ, t - s ≠ 0 →
      ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
        ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) *
          L2LrNorm r' (F s) * L2LrNorm r' (F t) := fun t s hts => by
    have hL2 : ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
        ∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖ := by
      rw [L2.inner_def]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
    have hint_prod : Integrable (fun x => ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) volume :=
      (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
    have hhol : ENNReal.ofReal (∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) ≤
        L2LrNorm r (schrodL2 (t - s) (F s)) * L2LrNorm r' (F t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_prod
        (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have heq : (fun x => ENNReal.ofReal (‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖)) =
          fun x => ENNReal.ofReal ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ENNReal.ofReal ‖(F t : R3 → ℂ) x‖ := by
        ext x; exact ENNReal.ofReal_mul (norm_nonneg _)
      rw [heq]
      have hhl := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_r
        ((Lp.aestronglyMeasurable (schrodL2 (t - s) (F s))).norm.aemeasurable.ennreal_ofReal)
        ((Lp.aestronglyMeasurable (F t)).norm.aemeasurable.ennreal_ofReal)
      refine hhl.trans_eq ?_
      congr 1
      · unfold L2LrNorm L2LrPow; congr 1
        refine lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le
      · unfold L2LrNorm L2LrPow; congr 1
        refine lintegral_congr fun x => ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le
    have hdisp := L2LrNorm_schrodL2_dispersive hts hr (F s)
    rw [hadm_exp] at hdisp
    have hdisp' : L2LrNorm r (schrodL2 (t - s) (F s)) ≤
        ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) * L2LrNorm r' (F s) := by
      refine hdisp.trans_eq ?_
      rw [ENNReal.ofReal_mul hC_disp_pos.le]
    calc ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
        ≤ ENNReal.ofReal (∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) :=
          ENNReal.ofReal_le_ofReal hL2
      _ ≤ L2LrNorm r (schrodL2 (t - s) (F s)) * L2LrNorm r' (F t) := hhol
      _ ≤ (ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) * L2LrNorm r' (F s)) *
            L2LrNorm r' (F t) := mul_le_mul' hdisp' le_rfl
  -- Combine into Riesz potential integral and apply 1D Hölder + riesz1D_strong
  have hriesz_step : ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
      ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
        riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t := by
    have hinner_t_le : ∀ᵐ t ∂volume.restrict E,
        (∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) ≤
        ENNReal.ofReal C_disp * (ENNReal.ofReal (w t) *
          riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) := by
      filter_upwards [hw_eq_ae] with t ht_eq
      have hne_ae : ∀ᵐ s ∂volume.restrict E, t - s ≠ 0 := by
        have h0 : volume ({t} : Set ℝ) = 0 := Real.volume_singleton
        have h1 : ∀ᵐ s ∂volume, s ≠ t := by
          rw [ae_iff]; simp [h0]
        filter_upwards [ae_restrict_of_ae h1] with s hs
        exact sub_ne_zero.mpr hs.symm
      calc ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
          ≤ ∫⁻ s in E, ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) *
              ENNReal.ofReal (w s) * ENNReal.ofReal (w t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hne_ae, hw_eq_ae] with s hts hs_eq
            rw [hs_eq, ht_eq]
            exact hinner_pt t s hts
        _ = ENNReal.ofReal C_disp * ENNReal.ofReal (w t) *
              ∫⁻ s in E, ENNReal.ofReal (|t - s| ^ (-(2 / q))) * ENNReal.ofReal (w s) := by
            rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            refine lintegral_congr fun s => ?_; ring
        _ ≤ ENNReal.ofReal C_disp * (ENNReal.ofReal (w t) *
              riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) := by
            rw [mul_assoc, riesz1D]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _))
    calc ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
        ≤ ∫⁻ t in E, ENNReal.ofReal C_disp * (ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) := lintegral_mono_ae hinner_t_le
      _ = ENNReal.ofReal C_disp * ∫⁻ t in E, ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  have hholder_t : ∫⁻ t, ENNReal.ofReal (w t) * riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t ≤
      (∫⁻ t, (ENNReal.ofReal (w t)) ^ q') ^ (1 / q') *
      (∫⁻ t, (riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) ^ q) ^ (1 / q) :=
    ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj_q
      (ENNReal.measurable_ofReal.comp hw_m).aemeasurable
      (measurable_riesz1D (2 / q) (ENNReal.measurable_ofReal.comp hw_m)).aemeasurable
  have hhls := hC_hls w hw_m hw_nn hw_int
  have hW_int : ∫⁻ t, (ENNReal.ofReal (w t)) ^ q' = ENNReal.ofReal (∫ s, (w s) ^ q') := by
    rw [ofReal_integral_eq_lintegral_ofReal hw_int (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    refine lintegral_congr fun s => ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le
  have hI_sq_bound : ENNReal.ofReal (‖I‖ ^ 2) ≤
      ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
        (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q') := by
    have hA_nn : 0 ≤ ∫ s, (w s) ^ q' := integral_nonneg fun s => rpow_nonneg (hw_nn s) _
    calc ENNReal.ofReal (‖I‖ ^ 2)
        ≤ ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
            riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t := hofReal_sq.trans hriesz_step
      _ ≤ ENNReal.ofReal C_disp * ((ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (1 / q') *
            (ENNReal.ofReal (C_hls * (∫ s, (w s) ^ q') ^ (q - 1))) ^ (1 / q)) := by
          refine mul_le_mul' le_rfl (hholder_t.trans ?_)
          rw [hW_int]
          exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hhls (by positivity))
      _ = ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
            (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q') := by
          rw [ENNReal.ofReal_rpow_of_nonneg hA_nn (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ENNReal.ofReal_rpow_of_nonneg hA_nn (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC_disp_pos.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_rpow hC_hls_pos.le (rpow_nonneg hA_nn _), ← rpow_mul hA_nn]
          have hexp : (q - 1) * (1 / q) = 1 / q' := by
            rw [hq'_def]; field_simp [hq_pos.ne', hq1.ne']
          rw [hexp]
          have hadd : (∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q') =
              (∫ s, (w s) ^ q') ^ (2 / q') := by
            by_cases hA0 : ∫ s, (w s) ^ q' = 0
            · rw [hA0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
            · have hA_pos : 0 < ∫ s, (w s) ^ q' := lt_of_le_of_ne hA_nn (Ne.symm hA0)
              rw [← rpow_add hA_pos]; congr 1; ring
          calc C_disp * ((∫ s, (w s) ^ q') ^ (1 / q') * (C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (1 / q')))
              = C_disp * C_hls ^ (1 / q) * ((∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q')) := by ring
            _ = C_disp * C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (2 / q') := by rw [hadd]
  -- Take square roots (power 1/2) on both sides
  have hsqrt_le := ENNReal.rpow_le_rpow hI_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (ENNReal.ofReal (‖I‖ ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖I‖ := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
      ← rpow_natCast ‖I‖ 2, ← rpow_mul (norm_nonneg _)]
    norm_num
  have hrhs : (ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
        (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q')) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal C * (∫⁻ s in E, (L2LrNorm r' (F s)) ^ q') ^ (1 / q') := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.sqrt_eq_rpow, ← hC_def,
      ← ENNReal.rpow_mul, show 2 / q' * (1 / 2) = 1 / q' by ring, hw_int_eq]
  rw [hlhs, hrhs] at hsqrt_le
  exact hsqrt_le

/- Homogeneous Strichartz estimate (`S`) -/

/-- Homogeneous Strichartz estimate: for any 3D Schrödinger-admissible pair `(q, r)` with
`2 < q, 2 < r`, `‖schrodL2 · f‖_{L^q([-T, T]; L^r)} ≤ C * ‖f‖_{L²}`. -/
lemma homogeneous_strichartz {q r : ℝ} (hq : 2 < q) (hr : 2 < r) (hadm : 2 / q + 3 / r = 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (f : L2R3),
      (∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hr_pos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr2 : 0 < r - 2 := by linarith
  set q' : ℝ := q / (q - 1) with hq'_def
  set r' : ℝ := r / (r - 1) with hr'_def
  have hq'_pos : 0 < q' := by positivity
  have hr'_pos : 0 < r' := by positivity
  obtain ⟨C, hC_pos, hdual⟩ := dual_strichartz hq hr hadm
  refine ⟨C, hC_pos, fun T hT => ?_⟩
  -- Step 1: prove for Schwartz functions ψ via explicit truncated duality test function
  have hschwartz : ∀ ψ : SchwartzMap R3 ℂ,
      (∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t (ψ.toLp 2 volume))) ^ q) ^ (1 / q) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖ψ.toLp 2 volume‖ := by
    intro ψ
    let f : L2R3 := ψ.toLp 2 volume
    let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
    let U : ℝ → R3 → ℂ := fun t x =>
      ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult t ξ * (Fψ : R3 → ℂ) ξ)
    have hU_ae : ∀ t : ℝ, (schrodL2 t f : R3 → ℂ) =ᵐ[volume] U t := fun t => by
      have h1 : schrodL2 t f =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Fψ.toLp 2 volume)) := by
        show (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) = _
        congr 2
        exact SchwartzMap.toLp_fourier_eq ψ
      have hg1 : Integrable (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) volume := by
        refine Fψ.integrable.norm.mono'
          ((measurable_schrodMult t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, norm_schrodMult, one_mul]
      have hg2 : MemLp (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
        refine (Fψ.memLp 2 volume).mono
          ((measurable_schrodMult t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => ?_)
        rw [norm_mul, norm_schrodMult, one_mul]
      have heq_lp : schrodMultL2 t (Fψ.toLp 2 volume) = hg2.toLp (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) := by
        apply Lp.ext
        filter_upwards [schrodMultL2_coeFn t (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
          hg2.coeFn_toLp] with ξ ha hb hc
        rw [ha, hb, hc]
      rw [h1, heq_lp]
      refine (fourierInvL2_eq_ae_fourierInv hg1 hg2).trans (Eventually.of_forall fun x => ?_)
      exact Real.fourierInv_eq _ _
    have hU_bdd : ∀ t x, ‖U t x‖ ≤ ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖ := fun t x => by
      dsimp only [U]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
    have hU_cont : Continuous (Function.uncurry U) := by
      have hdom : Integrable (fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) volume := Fψ.integrable.norm
      refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ hdom ?_
      · intro ⟨t, x⟩
        have hc : Continuous (fun ξ => Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult t ξ * (Fψ : R3 → ℂ) ξ)) :=
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
            ((continuous_schrodMult t).mul Fψ.continuous)
        exact hc.aestronglyMeasurable
      · intro ⟨t, x⟩
        exact Eventually.of_forall fun ξ => by
          simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
      · refine Eventually.of_forall fun ξ => ?_
        have hc_mult : Continuous (fun t : ℝ => schrodMult t ξ) := by
          unfold schrodMult
          exact Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
        exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
          ((hc_mult.comp continuous_fst).mul continuous_const)
    have hU_cont_x : ∀ t : ℝ, Continuous (U t) := fun t => by
      have hc : Continuous (fun x : R3 => Function.uncurry U (t, x)) :=
        hU_cont.comp (continuous_const.prodMk continuous_id)
      exact hc
    have hU_cont_t : ∀ x : R3, Continuous (fun t => U t x) := fun x => by
      have hc : Continuous (fun t : ℝ => Function.uncurry U (t, x)) :=
        hU_cont.comp (continuous_id.prodMk continuous_const)
      exact hc
    -- For each N : ℕ, truncate spatially to B(0, N+1) and in time to M_N(t) ≥ 1/(N+1)
    set B0 : ℝ := ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖
    have hB0_nn : 0 ≤ B0 := integral_nonneg fun _ => norm_nonneg _
    let uN : ℕ → ℝ → R3 → ℂ := fun N t x => if ‖x‖ ≤ (N : ℝ) + 1 then U t x else 0
    let MN : ℕ → ℝ → ℝ := fun N t => ∫ x, ‖uN N t x‖ ^ r
    have hball_meas : ∀ N : ℕ, volume (Metric.closedBall (0 : R3) ((N : ℝ) + 1)) < ⊤ := fun N =>
      measure_closedBall_lt_top
    have hball_int : ∀ N : ℕ, Integrable (fun x : R3 => if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0) volume := fun N => by
      have hind : (fun x : R3 => if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0) =
          (Metric.closedBall (0 : R3) ((N : ℝ) + 1)).indicator (fun _ => (1 : ℝ)) := by
        ext x; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
      rw [hind]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (hs := (hball_meas N).ne))
    have huN_int_r : ∀ N t, Integrable (fun x => ‖uN N t x‖ ^ r) volume := fun N t => by
      refine ((hball_int N).const_mul (B0 ^ r)).mono' ?_ ?_
      · have hm : Measurable (fun x : R3 => ‖uN N t x‖ ^ r) :=
          (((hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
            measurable_const).norm).pow_const r
        exact hm.aestronglyMeasurable
      · exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
          dsimp only [uN]
          split_ifs with hx
          · rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
          · simp [Real.zero_rpow hr_pos.ne']
    have hMN_cont : ∀ N : ℕ, Continuous (MN N) := fun N => by
      refine continuous_of_dominated (bound := fun x => B0 ^ r * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
        ?_ ?_ ((hball_int N).const_mul (B0 ^ r)) ?_
      · intro t
        exact (huN_int_r N t).aestronglyMeasurable
      · intro t
        exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
          dsimp only [uN]
          split_ifs with hx
          · rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
          · simp [Real.zero_rpow hr_pos.ne']
      · refine Eventually.of_forall fun x => ?_
        dsimp only [uN]
        by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
        · simp only [if_pos hx]
          exact ((hU_cont_t x).norm).rpow_const fun _ => Or.inr hr_pos.le
        · simp only [if_neg hx]; exact continuous_const
    have hMN_nn : ∀ N t, 0 ≤ MN N t := fun N t => integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
    have hN_bound : ∀ N : ℕ,
        let EN : Set ℝ := {t ∈ Icc (-T) T | 1 / ((N : ℝ) + 1) ≤ MN N t}
        (∫⁻ t in EN, ENNReal.ofReal ((MN N t) ^ (q / r))) ^ (1 / q) ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖f‖ := by
      intro N EN
      have hEN_m : MeasurableSet EN :=
        measurableSet_Icc.inter (measurableSet_le measurable_const (hMN_cont N).measurable)
      set εN : ℝ := 1 / ((N : ℝ) + 1)
      have hεN_pos : 0 < εN := by positivity
      -- Define bounded test function G_N(t, x) on EN
      let coefN : ℝ → ℝ := fun t => (max (MN N t) εN) ^ ((q - r) / r)
      have hcoefN_cont : Continuous coefN :=
        ((hMN_cont N).max continuous_const).rpow_const fun t =>
          Or.inl (lt_of_lt_of_le hεN_pos (le_max_right _ _)).ne'
      have hcoefN_pos : ∀ t, 0 < coefN t := fun t =>
        rpow_pos_of_pos (lt_of_lt_of_le hεN_pos (le_max_right _ _)) _
      have hcoefN_eq : ∀ t ∈ EN, coefN t = (MN N t) ^ ((q - r) / r) := fun t ht => by
        dsimp only [coefN]; rw [max_eq_left ht.2]
      let gN : ℝ → R3 → ℂ := fun t x =>
        ((coefN t : ℝ) : ℂ) * (((‖uN N t x‖ ^ (r - 2) : ℝ) : ℂ) * uN N t x)
      have hgN_norm : ∀ t x, ‖gN t x‖ = coefN t * ‖uN N t x‖ ^ (r - 1) := fun t x => by
        dsimp only [gN]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hcoefN_pos t).le,
          Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
        congr 1
        by_cases h0 : ‖uN N t x‖ = 0
        · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr1.ne', zero_mul]
        · have hpos : 0 < ‖uN N t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring]
          rw [rpow_add hpos, rpow_one]
      have hgN_L2 : ∀ t, MemLp (gN t) 2 volume := fun t => by
        have hm : AEStronglyMeasurable (gN t) volume := by
          have hu_m : Measurable (uN N t) :=
            (hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
          exact (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp
            (hu_m.norm.pow_const (r - 2))).mul hu_m)).aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm hm]
        refine ((hball_int N).const_mul ((coefN t * B0 ^ (r - 1)) ^ 2)).mono'
          (hm.norm.pow 2) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), hgN_norm]
        dsimp only [uN]
        split_ifs with hx
        · rw [mul_one]
          have hle : coefN t * ‖U t x‖ ^ (r - 1) ≤ coefN t * B0 ^ (r - 1) :=
            mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le) (hcoefN_pos t).le
          exact pow_le_pow_left₀ (by positivity) hle 2
        · simp [Real.zero_rpow hr1.ne']
      let GN : ℝ → L2R3 := fun t => (hgN_L2 t).toLp (gN t)
      -- Continuity of t ↦ GN t on ℝ
      have hGN_cont : Continuous GN := by
        rw [continuous_iff_continuousAt]
        intro t₀
        rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
        have hnorm_sq : ∀ t, ‖GN t - GN t₀‖ ^ 2 = ∫ x, ‖gN t x - gN t₀ x‖ ^ 2 := fun t => by
          have hsub_ae : ((GN t - GN t₀ : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => gN t x - gN t₀ x := by
            filter_upwards [Lp.coeFn_sub (GN t) (GN t₀), (hgN_L2 t).coeFn_toLp,
              (hgN_L2 t₀).coeFn_toLp] with x h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
          have hmem := (Lp.memLp (GN t - GN t₀)).ae_eq hsub_ae
          have h2 : eLpNorm ((GN t - GN t₀ : L2R3) : R3 → ℂ) 2 volume =
              (∫⁻ x, ENNReal.ofReal (‖gN t x - gN t₀ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
            rw [eLpNorm_congr_ae hsub_ae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_ofNat]
            congr 1
            refine lintegral_congr fun x => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
          rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
            ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
              (Eventually.of_forall fun _ => sq_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
        -- Locally around t₀, coefN t ≤ coefN t₀ + 1
        have hcoef_ev : ∀ᶠ t in 𝓝 t₀, coefN t ≤ coefN t₀ + 1 :=
          (hcoefN_cont.tendsto t₀).eventually (Iio_mem_nhds (by linarith)) |>.mono fun _ h => h.le
        have hsq_lim : Tendsto (fun t => ∫ x, ‖gN t x - gN t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
          set K := (2 * (coefN t₀ + 1) * B0 ^ (r - 1)) ^ 2
          have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_integral_filter_of_dominated_convergence
            (fun x => K * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
            ?_ ?_ ((hball_int N).const_mul K) ?_
          · exact Eventually.of_forall fun t =>
              (((hgN_L2 t).aestronglyMeasurable.sub (hgN_L2 t₀).aestronglyMeasurable).norm.pow 2)
          · refine hcoef_ev.mono fun t ht => Eventually.of_forall fun x => ?_
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
            · rw [if_pos hx, mul_one]
              have hle : ‖gN t x - gN t₀ x‖ ≤ 2 * (coefN t₀ + 1) * B0 ^ (r - 1) := by
                calc ‖gN t x - gN t₀ x‖ ≤ ‖gN t x‖ + ‖gN t₀ x‖ := norm_sub_le _ _
                  _ = coefN t * ‖uN N t x‖ ^ (r - 1) + coefN t₀ * ‖uN N t₀ x‖ ^ (r - 1) := by
                      rw [hgN_norm, hgN_norm]
                  _ ≤ (coefN t₀ + 1) * B0 ^ (r - 1) + (coefN t₀ + 1) * B0 ^ (r - 1) := by
                      dsimp only [uN]; rw [if_pos hx, if_pos hx]
                      exact add_le_add
                        (mul_le_mul ht (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le)
                          (rpow_nonneg (norm_nonneg _) _) (by linarith [hcoefN_pos t₀]))
                        (mul_le_mul (by linarith) (rpow_le_rpow (norm_nonneg _) (hU_bdd t₀ x) hr1.le)
                          (rpow_nonneg (norm_nonneg _) _) (by linarith [hcoefN_pos t₀]))
                  _ = 2 * (coefN t₀ + 1) * B0 ^ (r - 1) := by ring
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
            · rw [if_neg hx, mul_zero]
              have h0t : gN t x = 0 := by simp [gN, uN, if_neg hx]
              have h0t0 : gN t₀ x = 0 := by simp [gN, uN, if_neg hx]
              simp [h0t, h0t0]
          · refine Eventually.of_forall fun x => ?_
            have hc_g : Continuous (fun t => gN t x) := by
              dsimp only [gN, uN]
              by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
              · simp only [if_pos hx]
                have hcU : Continuous (fun t => U t x) := hU_cont_t x
                exact (Complex.continuous_ofReal.comp hcoefN_cont).mul
                  ((Complex.continuous_ofReal.comp
                    (hcU.norm.rpow_const fun _ => Or.inr hr2.le)).mul hcU)
              · simp only [if_neg hx, mul_zero]; exact continuous_const
            have h1 := ((hc_g.tendsto t₀).sub (tendsto_const_nhds (x := gN t₀ x))).norm.pow 2
            simpa using h1
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        rw [Real.sqrt_zero] at hsqrt
        refine hsqrt.congr fun t => ?_
        dsimp only [Function.comp_apply]
        rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
      have hGN_int : IntegrableOn GN EN volume :=
        (hGN_cont.integrableOn_Icc (a := -T) (b := T)).mono_set fun _ ht => ht.1
      -- Compute L^{r'} norm of GN t for t ∈ EN
      have hGN_Lr' : ∀ t ∈ EN, (L2LrNorm r' (GN t)) ^ q' = ENNReal.ofReal ((MN N t) ^ (q / r)) := fun t ht => by
        have hMN_pos : 0 < MN N t := lt_of_lt_of_le hεN_pos ht.2
        rw [L2LrNorm_eq_of_ae_eq (hgN_L2 t).coeFn_toLp]
        have hpt : ∀ x, ENNReal.ofReal (‖gN t x‖ ^ r') =
            ENNReal.ofReal ((coefN t) ^ r') * ENNReal.ofReal (‖uN N t x‖ ^ r) := fun x => by
          rw [hgN_norm, mul_rpow (hcoefN_pos t).le (rpow_nonneg (norm_nonneg _) _),
            ← rpow_mul (norm_nonneg _), show (r - 1) * r' = r by
              rw [hr'_def]; field_simp [hr1.ne'],
            ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _)]
        simp_rw [hpt]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (huN_int_r N t)
            (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
          ← ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _),
          ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
        congr 1
        rw [hcoefN_eq t ht, ← rpow_mul hMN_pos.le,
          show (q - r) / r * r' = (q - r) / (r - 1) by rw [hr'_def]; field_simp [hr_pos.ne', hr1.ne']]
        conv_lhs =>
          rw [show (MN N t) ^ ((q - r) / (r - 1)) * MN N t = (MN N t) ^ ((q - 1) / (r - 1)) by
            rw [show (MN N t) ^ ((q - r) / (r - 1)) * MN N t =
              (MN N t) ^ ((q - r) / (r - 1)) * (MN N t) ^ (1 : ℝ) by rw [rpow_one],
              ← rpow_add hMN_pos]
            congr 1; field_simp [hr1.ne']; ring]
        rw [← rpow_mul hMN_pos.le]
        congr 1
        rw [hq'_def, hr'_def]
        field_simp [hq_pos.ne', hq1.ne', hr_pos.ne', hr1.ne']
      -- Compute inner ℂ (GN t) (schrodL2 t f) = (MN N t)^(q/r) for t ∈ EN
      have hGN_inner : ∀ t ∈ EN, inner ℂ (GN t) (schrodL2 t f) = ((MN N t ^ (q / r) : ℝ) : ℂ) := fun t ht => by
        have hMN_pos : 0 < MN N t := lt_of_lt_of_le hεN_pos ht.2
        rw [L2.inner_def]
        have hcongr : ∫ x, inner ℂ ((GN t : R3 → ℂ) x) ((schrodL2 t f : R3 → ℂ) x) =
            ∫ x, (((coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ)) := by
          refine integral_congr_ae ?_
          filter_upwards [(hgN_L2 t).coeFn_toLp, hU_ae t] with x h1 h2
          rw [h1, h2, RCLike.inner_apply]
          dsimp only [gN, uN]
          by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
          · simp only [if_pos hx, map_mul, Complex.conj_ofReal]
            have hsq : U t x * starRingEnd ℂ (U t x) = ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
            calc U t x * ((coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) * starRingEnd ℂ (U t x)))
                = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * (U t x * starRingEnd ℂ (U t x)) := by ring
              _ = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
              _ = ((coefN t * (‖U t x‖ ^ (r - 2) * ‖U t x‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
              _ = ((coefN t * ‖U t x‖ ^ r : ℝ) : ℂ) := by
                  congr 2
                  by_cases h0 : ‖U t x‖ = 0
                  · rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr_pos.ne', zero_mul]
                  · have hpos : 0 < ‖U t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
                    rw [← rpow_natCast ‖U t x‖ 2, ← rpow_add hpos]
                    congr 1; norm_num
          · simp [if_neg hx, Real.zero_rpow hr_pos.ne']
        rw [hcongr]
        have hofR : (∫ x, ((coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ)) =
            ((∫ x, coefN t * ‖uN N t x‖ ^ r : ℝ) : ℂ) := by
          exact Complex.ofRealCLM.integral_comp_comm ((huN_int_r N t).const_mul (coefN t))
        rw [hofR, integral_const_mul, hcoefN_eq t ht]
        congr 1
        rw [show (MN N t) ^ ((q - r) / r) * MN N t = (MN N t) ^ ((q - r) / r) * (MN N t) ^ (1 : ℝ) by
          rw [rpow_one], ← rpow_add hMN_pos]
        congr 1; field_simp [hr_pos.ne']; ring
      -- Apply dual_strichartz to GN on EN
      have hMN_qr_int : IntegrableOn (fun t => (MN N t) ^ (q / r)) EN volume := by
        have hc : Continuous (fun t => (max (MN N t) εN) ^ (q / r)) :=
          ((hMN_cont N).max continuous_const).rpow_const fun t =>
            Or.inl (lt_of_lt_of_le hεN_pos (le_max_right _ _)).ne'
        refine ((hc.integrableOn_Icc (a := -T) (b := T)).mono_set fun _ ht => ht.1).congr_fun ?_ hEN_m
        intro t ht; dsimp only; rw [max_eq_left ht.2]
      set J : ℝ := ∫ t in EN, (MN N t) ^ (q / r) with hJ_def
      have hJ_nn : 0 ≤ J := integral_nonneg fun t => rpow_nonneg (hMN_nn N t) _
      have hJ_lint : ∫⁻ t in EN, ENNReal.ofReal ((MN N t) ^ (q / r)) = ENNReal.ofReal J :=
        (ofReal_integral_eq_lintegral_ofReal hMN_qr_int
          (Eventually.of_forall fun t => rpow_nonneg (hMN_nn N t) _)).symm
      rw [hJ_lint, ENNReal.ofReal_rpow_of_nonneg hJ_nn (by positivity),
        ← ENNReal.ofReal_mul hC_pos.le]
      apply ENNReal.ofReal_le_ofReal
      by_cases hJ0 : J = 0
      · rw [hJ0, Real.zero_rpow (by positivity)]; positivity
      have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
      have hdual_N := hdual EN hEN_m GN hGN_int
      have hGN_norm_eq : ∫⁻ s in EN, (L2LrNorm r' (GN s)) ^ q' = ENNReal.ofReal J := by
        rw [← hJ_lint]
        exact setLIntegral_congr_fun hEN_m hGN_Lr'
      rw [hGN_norm_eq, ENNReal.ofReal_rpow_of_nonneg hJ_nn (by positivity),
        ← ENNReal.ofReal_mul hC_pos.le] at hdual_N
      have hnorm_dual : ‖∫ s in EN, schrodL2 (-s) (GN s)‖ ≤ C * J ^ (1 / q') :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hdual_N
      have hJ_le : J ≤ ‖∫ s in EN, schrodL2 (-s) (GN s)‖ * ‖f‖ := by
        have hI_eq : ((J : ℝ) : ℂ) = inner ℂ (∫ s in EN, schrodL2 (-s) (GN s)) f := by
          have h1 : inner ℂ f (∫ s in EN, schrodL2 (-s) (GN s)) =
              ∫ s in EN, inner ℂ f (schrodL2 (-s) (GN s)) := by
            have h0 := ((innerSL ℂ f).integral_comp_comm (integrableOn_schrodL2_neg hGN_int)).symm
            simpa using h0
          have h2 : inner ℂ (∫ s in EN, schrodL2 (-s) (GN s)) f =
              starRingEnd ℂ (inner ℂ f (∫ s in EN, schrodL2 (-s) (GN s))) := (inner_conj_symm _ _).symm
          rw [h2, h1, ← integral_conj]
          have h3 : (∫ s in EN, starRingEnd ℂ (inner ℂ f (schrodL2 (-s) (GN s)))) =
              ∫ s in EN, inner ℂ (GN s) (schrodL2 s f) := by
            refine integral_congr_ae (Eventually.of_forall fun s => ?_)
            dsimp only
            rw [inner_conj_symm, inner_schrodL2 (-s), neg_neg]
          have hofR : ((J : ℝ) : ℂ) = ∫ t in EN, (((MN N t) ^ (q / r) : ℝ) : ℂ) :=
            (Complex.ofRealCLM.integral_comp_comm hMN_qr_int).symm
          rw [h3, hofR]
          exact setIntegral_congr_fun hEN_m fun t ht => (hGN_inner t ht).symm
        calc J = ‖((J : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hJ_nn]
          _ = ‖inner ℂ (∫ s in EN, schrodL2 (-s) (GN s)) f‖ := by rw [hI_eq]
          _ ≤ ‖∫ s in EN, schrodL2 (-s) (GN s)‖ * ‖f‖ := norm_inner_le_norm _ _
      have hJ_ineq : J ≤ C * J ^ (1 / q') * ‖f‖ :=
        hJ_le.trans (mul_le_mul_of_nonneg_right hnorm_dual (norm_nonneg _))
      have hJ_div : J ^ (1 / q) = J / J ^ (1 / q') := by
        rw [eq_div_iff (rpow_pos_of_pos hJ_pos _).ne', ← rpow_add hJ_pos, hq'_def]
        have : 1 / q + 1 / (q / (q - 1)) = 1 := by field_simp [hq_pos.ne', hq1.ne']; ring
        rw [this, rpow_one]
      rw [hJ_div, div_le_iff₀ (rpow_pos_of_pos hJ_pos _)]
      linarith
    -- Pass N → ∞ via Fatou's lemma in t
    have hpow_lim : ∀ t ∈ Icc (-T) T,
        (L2LrNorm r (schrodL2 t f)) ^ q ≤
          atTop.liminf (fun N : ℕ =>
            if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) := by
      intro t _
      have hL2_eq : L2LrPow r (schrodL2 t f) = ∫⁻ x, ENNReal.ofReal (‖U t x‖ ^ r) :=
        L2LrPow_eq_of_ae_eq (hU_ae t)
      have hMN_tendsto : Tendsto (fun N : ℕ => ENNReal.ofReal (MN N t)) atTop
          (𝓝 (L2LrPow r (schrodL2 t f))) := by
        rw [hL2_eq]
        have hstep : ∀ N : ℕ, ENNReal.ofReal (MN N t) =
            ∫⁻ x, (if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := fun N => by
          rw [ofReal_integral_eq_lintegral_ofReal (huN_int_r N t)
            (Eventually.of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
          refine lintegral_congr fun x => ?_
          dsimp only [uN]
          split_ifs with hx
          · rfl
          · simp [Real.zero_rpow hr_pos.ne']
        simp_rw [hstep]
        have hmono : Monotone (fun N : ℕ => fun x : R3 =>
            if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := by
          intro n m hnm x
          dsimp only
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2; linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm]
          · exact bot_le
          · exact le_rfl
        have hmeas : ∀ N : ℕ, Measurable (fun x : R3 =>
            if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := fun N =>
          (((hU_cont_x t).norm.measurable.pow_const r).ennreal_ofReal).ite
            (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
        have hsup : (fun x => ⨆ N : ℕ, if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) =
            fun x => ENNReal.ofReal (‖U t x‖ ^ r) := by
          ext x
          apply le_antisymm
          · exact iSup_le fun N => by split_ifs <;> [exact le_rfl; exact bot_le]
          · obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
            exact le_iSup_of_le N (by rw [if_pos (by linarith)])
        rw [← hsup, lintegral_iSup hmeas hmono]
        exact tendsto_atTop_iSup fun n m hnm => lintegral_mono (hmono hnm)
      by_cases h0 : L2LrPow r (schrodL2 t f) = 0
      · unfold L2LrNorm; rw [h0, ENNReal.zero_rpow_of_pos (by positivity),
          ENNReal.zero_rpow_of_pos hq_pos]
        exact bot_le
      have hpos_pow : 0 < L2LrPow r (schrodL2 t f) := pos_iff_ne_zero.mpr h0
      -- For sufficiently large N, 1/(N+1) ≤ MN N t
      have hev : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ MN N t := by
        obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < L2LrPow r (schrodL2 t f) := by
          by_cases htop : L2LrPow r (schrodL2 t f) = ⊤
          · exact ⟨1, one_pos, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
          · have htr : 0 < (L2LrPow r (schrodL2 t f)).toReal := ENNReal.toReal_pos h0 htop
            refine ⟨(L2LrPow r (schrodL2 t f)).toReal / 2, by linarith, ?_⟩
            conv_rhs => rw [← ENNReal.ofReal_toReal htop]
            exact (ENNReal.ofReal_lt_ofReal_iff htr).mpr (by linarith)
        have h1 : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c < ENNReal.ofReal (MN N t) :=
          hMN_tendsto.eventually (Ioi_mem_nhds hc_lt)
        have h2 : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < c :=
          tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hc_pos)
        filter_upwards [h1, h2] with N h1N h2N
        have hcm : c < MN N t := (ENNReal.ofReal_lt_ofReal_iff (by
          by_contra hle; push Not at hle
          rw [ENNReal.ofReal_eq_zero.mpr hle] at h1N
          exact not_lt.mpr bot_le h1N)).mp h1N
        linarith
      have hlim_pow : Tendsto (fun N : ℕ =>
            if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0)
          atTop (𝓝 ((L2LrNorm r (schrodL2 t f)) ^ q)) := by
        have h1 : Tendsto (fun N : ℕ => (ENNReal.ofReal (MN N t)) ^ (q / r)) atTop
            (𝓝 ((L2LrPow r (schrodL2 t f)) ^ (q / r))) :=
          (ENNReal.continuous_rpow_const.tendsto _).comp hMN_tendsto
        have htarget : (L2LrPow r (schrodL2 t f)) ^ (q / r) = (L2LrNorm r (schrodL2 t f)) ^ q := by
          unfold L2LrNorm; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
        rw [htarget] at h1
        refine h1.congr' (hev.mono fun N hN => ?_)
        dsimp only
        rw [if_pos hN, ENNReal.ofReal_rpow_of_nonneg (hMN_nn N t) (by positivity)]
      exact hlim_pow.liminf_eq.ge
    have hfatou : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
        atTop.liminf (fun N : ℕ => ∫⁻ t in Icc (-T) T,
          if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) := by
      refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpow_lim)).trans ?_
      refine lintegral_liminf_le fun N => ?_
      exact (((hMN_cont N).measurable.pow_const (q / r)).ennreal_ofReal).ite
        (measurableSet_le measurable_const (hMN_cont N).measurable) measurable_const
    have hterm_le : ∀ N : ℕ,
        (∫⁻ t in Icc (-T) T,
          if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) ≤
        (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := fun N => by
      let EN : Set ℝ := {t ∈ Icc (-T) T | 1 / ((N : ℝ) + 1) ≤ MN N t}
      have hEN_m : MeasurableSet EN :=
        measurableSet_Icc.inter (measurableSet_le measurable_const (hMN_cont N).measurable)
      have heq : (∫⁻ t in Icc (-T) T,
            if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) =
          ∫⁻ t in EN, ENNReal.ofReal ((MN N t) ^ (q / r)) := by
        have hind : ∀ t ∈ Icc (-T) T,
            (if 1 / ((N : ℝ) + 1) ≤ MN N t then ENNReal.ofReal ((MN N t) ^ (q / r)) else 0) =
            EN.indicator (fun t => ENNReal.ofReal ((MN N t) ^ (q / r))) t := fun t ht => by
          by_cases h : 1 / ((N : ℝ) + 1) ≤ MN N t
          · rw [if_pos h, Set.indicator_of_mem (show t ∈ EN from ⟨ht, h⟩)]
          · rw [if_neg h, Set.indicator_of_notMem (fun hmem => h hmem.2)]
        rw [setLIntegral_congr_fun measurableSet_Icc hind, lintegral_indicator hEN_m,
          Measure.restrict_restrict hEN_m, Set.inter_eq_left.mpr (fun _ h => h.1)]
      rw [heq]
      have h1 := ENNReal.rpow_le_rpow (hN_bound N) hq_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
    have hlim_le : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
        (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q :=
      hfatou.trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hterm_le).frequently)
    have hroot := ENNReal.rpow_le_rpow hlim_le (by positivity : 0 ≤ 1 / q)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot
  -- Step 2: upgrade to arbitrary f ∈ L2R3 via density of Schwartz functions + lower semicontinuity + Fatou
  intro f
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hex_seq : ∀ n : ℕ, ∃ ψ : SchwartzMap R3 ℂ,
      dist (ψ.toLp 2 volume) f < 1 / ((n : ℝ) + 1) := fun n => by
    have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3))) := hdense f
    obtain ⟨_, ⟨ψ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨ψ, by rwa [dist_comm] at hdist⟩
  choose ψ hψ using hex_seq
  have hψ_lim : Tendsto (fun n : ℕ => (ψ n).toLp 2 volume) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hψ n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  have hpt_lsc : ∀ t, (L2LrNorm r (schrodL2 t f)) ^ q ≤
      atTop.liminf (fun n => (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := fun t => by
    have ht_lim : Tendsto (fun n => schrodL2 t ((ψ n).toLp 2 volume)) atTop (𝓝 (schrodL2 t f)) :=
      ((schrodL2 t).continuous.tendsto f).comp hψ_lim
    have h1 := ENNReal.rpow_le_rpow (L2LrNorm_le_liminf hr_pos ht_lim) hq_pos.le
    refine h1.trans_eq ?_
    exact (Monotone.map_liminf_of_continuousAt (f := fun x : ℝ≥0∞ => x ^ q)
      (fun a b hab => ENNReal.rpow_le_rpow hab hq_pos.le)
      (fun n => L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume)))
      ENNReal.continuous_rpow_const.continuousAt)
  have hfatou : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
      atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := by
    refine (lintegral_mono hpt_lsc).trans ?_
    refine lintegral_liminf_le fun n => ?_
    exact (measurable_L2LrNorm_comp hr_pos (continuous_schrodL2_apply _).stronglyMeasurable).pow_const q
  have hseq_bdd : ∀ n : ℕ,
      ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q ≤
        (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q := fun n => by
    have h1 := ENNReal.rpow_le_rpow (hschwartz (ψ n)) hq_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
  have hrhs_lim : Tendsto (fun n : ℕ => (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q)
      atTop (𝓝 ((ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q)) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hψ_lim.norm
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖)
        atTop (𝓝 (ENNReal.ofReal C * ENNReal.ofReal ‖f‖)) :=
      ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    exact (ENNReal.continuous_rpow_const.tendsto _).comp h2
  have hle_q : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
      (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := by
    calc ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q
        ≤ atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := hfatou
      _ ≤ atTop.liminf (fun n => (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q) :=
          Filter.liminf_le_liminf (Eventually.of_forall hseq_bdd)
      _ = (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := hrhs_lim.liminf_eq
  have hroot := ENNReal.rpow_le_rpow hle_q (by positivity : 0 ≤ 1 / q)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot

/- Unrestricted `TT^*` and Retarded Strichartz estimates -/

/-- Unrestricted non-symmetric `TT^*` Strichartz estimate on `[-T, T]`. -/
lemma unrestricted_strichartz {q₁ r₁ q₂ r₂ : ℝ}
    (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
    (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (E : Set ℝ), MeasurableSet E →
      ∀ (F : ℝ → L2R3), IntegrableOn F E volume →
        (∫⁻ t in Icc (-T) T,
          (L2LrNorm r₁ (schrodL2 t (∫ s in E, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
          ENNReal.ofReal C *
            (∫⁻ s in E, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
  obtain ⟨C₁, hC₁_pos, hhom⟩ := homogeneous_strichartz hq₁ hr₁ hadm₁
  obtain ⟨C₂, hC₂_pos, hdual⟩ := dual_strichartz hq₂ hr₂ hadm₂
  refine ⟨C₁ * C₂, by positivity, fun T hT E hE F hF => ?_⟩
  calc (∫⁻ t in Icc (-T) T,
          (L2LrNorm r₁ (schrodL2 t (∫ s in E, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁)
      ≤ ENNReal.ofReal C₁ * ENNReal.ofReal ‖∫ s in E, schrodL2 (-s) (F s)‖ :=
        hhom T hT (∫ s in E, schrodL2 (-s) (F s))
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ *
          (∫⁻ s in E, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1)))) :=
        mul_le_mul' le_rfl (hdual E hE F hF)
    _ = ENNReal.ofReal (C₁ * C₂) *
          (∫⁻ s in E, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
        rw [← mul_assoc, ENNReal.ofReal_mul hC₁_pos.le]

/-- Retarded Strichartz estimate on `[0, T]` via the Christ-Kiselev lemma (`q₂' < q₁`). -/
lemma retarded_strichartz_Icc_zero {q₁ r₁ q₂ r₂ : ℝ}
    (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
    (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
    (hck : q₂ / (q₂ - 1) < q₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc 0 T) volume →
      (∫⁻ t in Icc 0 T,
        (L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal C *
          (∫⁻ s in Icc 0 T, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
  have hq₁_pos : 0 < q₁ := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hq₂_pos : 0 < q₂ := by linarith
  have hq₂1 : 0 < q₂ - 1 := by linarith
  have hr₂1 : 0 < r₂ - 1 := by linarith
  set p : ℝ := q₂ / (q₂ - 1) with hp_def
  set r₂' : ℝ := r₂ / (r₂ - 1) with hr₂'_def
  have hp_ge1 : 1 ≤ p := by rw [hp_def, one_le_div hq₂1]; linarith
  have hp_pos : 0 < p := by positivity
  have hr₂'_pos : 0 < r₂' := by positivity
  obtain ⟨A, hA_pos, hunres⟩ := unrestricted_strichartz hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂
  set K : ℝ := A * (2 : ℝ) ^ (-(1 / p)) / (1 - (2 : ℝ) ^ (-(1 / p - 1 / q₁)))
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hsub : 0 < 1 - (2 : ℝ) ^ (-(1 / p - 1 / q₁)) := by
      have hexp : -(1 / p - 1 / q₁) < 0 := by
        have := one_div_lt_one_div_of_lt hp_pos hck; linarith
      linarith [rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hexp]
    positivity
  refine ⟨K, hK_pos, fun T hT F hF_int => ?_⟩
  classical
  by_cases htop : (∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p) ^ (1 / p) = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
  have hpow_ne_top : ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p ≠ ⊤ := by
    intro h; apply htop; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
  let F₀ : ℝ → L2R3 := hF_int.aestronglyMeasurable.mk F
  have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hF₀_ae : F =ᵐ[volume.restrict (Icc 0 T)] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
  let w : ℝ → ℝ := fun s => (L2LrNorm r₂' (F₀ s)).toReal
  have hw_m : Measurable w := (measurable_L2LrNorm_comp hr₂'_pos hF₀_sm).ennreal_toReal
  have hw_nn : ∀ s, 0 ≤ w s := fun _ => ENNReal.toReal_nonneg
  have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict (Icc 0 T), L2LrNorm r₂' (F₀ s) ≠ ⊤ := by
    have hfin : ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F₀ s)) ^ p < ⊤ := by
      have heq : ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F₀ s)) ^ p =
          ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF₀_ae] with s hs; rw [hs]
      rw [heq]; exact hpow_ne_top.lt_top
    have hae := ae_lt_top ((measurable_L2LrNorm_comp hr₂'_pos hF₀_sm).pow_const p) hfin.ne
    filter_upwards [hae] with s hs htop_s
    rw [htop_s, ENNReal.top_rpow_of_pos hp_pos] at hs
    exact lt_irrefl ⊤ hs
  have hw_eq_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ENNReal.ofReal (w s) = L2LrNorm r₂' (F s) := by
    filter_upwards [hF₀_ae, hL2_ae_ne_top] with s hFs hne
    dsimp only [w]; rw [hFs, ENNReal.ofReal_toReal hne]
  have hw_int : IntegrableOn (fun s => (w s) ^ p) (Icc 0 T) volume := by
    refine ⟨(hw_m.pow_const p).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s => rpow_nonneg (hw_nn s) _)]
    have hcongr : ∫⁻ s in Icc 0 T, ENNReal.ofReal ((w s) ^ p) =
        ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p := by
      refine lintegral_congr_ae ?_
      filter_upwards [hw_eq_ae] with s hs
      rw [← ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hp_pos.le, hs]
    rw [hcongr]
    exact hpow_ne_top.lt_top
  set M : ℝ := ∫ s in Icc 0 T, (w s) ^ p with hM_def
  have hM_nn : 0 ≤ M := integral_nonneg fun s => rpow_nonneg (hw_nn s) _
  -- Handle M = 0 separately: then F = 0 a.e. on [0, T]
  by_cases hM0 : M = 0
  · have hwp_ae0 : (fun s => (w s) ^ p) =ᵐ[volume.restrict (Icc 0 T)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hw_nn s) _) hw_int).mp hM0
    have hF_ae0 : ∀ᵐ s ∂volume.restrict (Icc 0 T), F s = 0 := by
      filter_upwards [hwp_ae0, hw_eq_ae] with s hs hws
      simp only [Pi.zero_apply] at hs
      have hw0 : w s = 0 := by
        by_contra hne
        have hpos : 0 < w s := lt_of_le_of_ne (hw_nn s) (Ne.symm hne)
        exact (rpow_pos_of_pos hpos p).ne' hs
      rw [hw0, ENNReal.ofReal_zero] at hws
      exact (L2LrNorm_eq_zero_iff hr₂'_pos (F s)).mp hws.symm
    have hzero_int : ∀ t ∈ Icc 0 T, (∫ s in Icc 0 t, schrodL2 (-s) (F s)) = 0 := fun t ht => by
      have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
      have h0 : ∀ᵐ s ∂volume.restrict (Icc 0 t), schrodL2 (-s) (F s) = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF_ae0] with s hs
        rw [hs, map_zero]
      rw [integral_congr_ae h0, integral_zero]
    have hzero_lhs : (∫⁻ t in Icc 0 T,
        (L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) = 0 := by
      have heq : ∀ t ∈ Icc 0 T,
          (L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) ^ q₁ = 0 := fun t ht => by
        rw [hzero_int t ht, map_zero, L2LrNorm_zero hr₁_pos, ENNReal.zero_rpow_of_pos hq₁_pos]
      rw [setLIntegral_congr_fun measurableSet_Icc heq, lintegral_zero,
        ENNReal.zero_rpow_of_pos (by positivity)]
    rw [hzero_lhs]; exact bot_le
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  -- Apply christ_kiselev with Op E t = L2LrNorm r₁ (schrodL2 t (∫ s in E, schrodL2 (-s) (F s)))
  let Op : Set ℝ → ℝ → ℝ≥0∞ := fun E t =>
    L2LrNorm r₁ (schrodL2 t (∫ s in E, schrodL2 (-s) (F s)))
  let Op_ret : ℝ → ℝ≥0∞ := fun t =>
    L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))
  have hOp_m : ∀ E, MeasurableSet E → Measurable (Op E) := fun E _ =>
    measurable_L2LrNorm_comp hr₁_pos (continuous_schrodL2_apply _).stronglyMeasurable
  have hOp_bdd : ∀ E, MeasurableSet E → E ⊆ Icc 0 T →
      (∫⁻ t in Icc 0 T, (Op E t) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal A * (∫⁻ s in E, ENNReal.ofReal ((w s) ^ p)) ^ (1 / p) := by
    intro E hE hE_sub
    have hF_E : IntegrableOn F E volume := hF_int.mono_set hE_sub
    have h1 := hunres T hT E hE F hF_E
    have hsub_t : Icc 0 T ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) le_rfl
    have h2 : (∫⁻ t in Icc 0 T, (Op E t) ^ q₁) ^ (1 / q₁) ≤
        (∫⁻ t in Icc (-T) T, (Op E t) ^ q₁) ^ (1 / q₁) :=
      ENNReal.rpow_le_rpow (lintegral_mono_set hsub_t) (by positivity)
    have hcongr : ∫⁻ s in E, (L2LrNorm r₂' (F s)) ^ p =
        ∫⁻ s in E, ENNReal.ofReal ((w s) ^ p) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hE_sub hw_eq_ae] with s hs
      rw [← hs, ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hp_pos.le]
    rw [hcongr] at h1
    exact h2.trans h1
  -- Verify hsplit via dyadic_whitney_exists_unique + Bochner DCT + lower semicontinuity of L2LrNorm
  have hsplit : ∀ t ∈ Icc 0 T,
      let M0 := ∫ s in Icc 0 T, (w s) ^ p
      let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M0
      Op_ret t ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
        if Φ t ∈ dyadicRight k j then
          Op {s ∈ Icc 0 T | Φ s ∈ dyadicLeft k j} t else 0 := by
    intro t ht
    dsimp only
    let Φ : ℝ → ℝ := fun s => (∫ r in Icc 0 s, (w r) ^ p) / M
    have hΦ_cont : ContinuousOn Φ (Icc 0 T) := by
      have hI : IntervalIntegrable (fun r => (w r) ^ p) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int
      have hc := (intervalIntegral.continuousOn_primitive_interval' (a := 0) hI left_mem_uIcc).div_const M
      rw [Set.uIcc_of_le hT.le] at hc
      refine hc.congr fun s hs => ?_
      dsimp only [Φ]
      rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc (x := 0) (y := s)]
    have hΦ_mono : MonotoneOn Φ (Icc 0 T) := by
      intro s₁ hs₁ s₂ hs₂ hle
      dsimp only [Φ]
      apply div_le_div_of_nonneg_right _ hM_pos.le
      exact setIntegral_mono_set (hw_int.mono_set (Icc_subset_Icc le_rfl hs₂.2))
        (Eventually.of_forall fun r => rpow_nonneg (hw_nn r) _)
        (Eventually.of_forall (Icc_subset_Icc le_rfl hle))
    have hΦ_bounds : ∀ s ∈ Icc 0 T, 0 ≤ Φ s ∧ Φ s ≤ 1 := fun s hs => by
      constructor
      · exact div_nonneg (integral_nonneg fun r => rpow_nonneg (hw_nn r) _) hM_pos.le
      · rw [div_le_one hM_pos]
        exact setIntegral_mono_set hw_int (Eventually.of_forall fun r => rpow_nonneg (hw_nn r) _)
          (Eventually.of_forall (Icc_subset_Icc le_rfl hs.2))
    -- Show ∫ s in Icc 0 t, schrodL2 (-s) (F s) = ∫ s in {s ∈ Icc 0 T | Φ s < Φ t}, schrodL2 (-s) (F s)
    let S_lt : Set ℝ := {s ∈ Icc 0 T | Φ s < Φ t}
    let S_eq : Set ℝ := {s ∈ Icc 0 t | Φ s = Φ t}
    have hS_lt_sub : S_lt ⊆ Icc 0 t := by
      intro s ⟨hs, hlt⟩
      refine ⟨hs.1, ?_⟩
      by_contra hgt; push Not at hgt
      exact not_le.mpr hlt (hΦ_mono ht hs hgt.le)
    have hIcc_eq : Icc 0 t = S_lt ∪ S_eq := by
      ext s
      constructor
      · intro hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rcases lt_or_eq_of_le (hΦ_mono hsT ht hs.2) with hlt | heq
        · exact Or.inl ⟨hsT, hlt⟩
        · exact Or.inr ⟨hs, heq⟩
      · rintro (h | h)
        · exact hS_lt_sub h
        · exact h.1
    have hS_eq_F0 : ∀ᵐ s ∂volume.restrict S_eq, F s = 0 := by
      -- Since S_eq is closed and nonempty (contains t), t₀ = sInf S_eq ∈ S_eq and S_eq ⊆ Icc t₀ t
      have hS_eq_ne : S_eq.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
      have hS_eq_bdd : BddBelow S_eq := ⟨0, fun s hs => hs.1.1⟩
      have hS_eq_closed : IsClosed S_eq := by
        have hc' : ContinuousOn Φ (Icc 0 t) := hΦ_cont.mono (Icc_subset_Icc le_rfl ht.2)
        exact hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      set t₀ : ℝ := sInf S_eq
      have ht₀_in : t₀ ∈ S_eq := hS_eq_closed.csInf_mem hS_eq_ne hS_eq_bdd
      have hS_eq_sub : S_eq ⊆ Icc t₀ t := fun s hs => ⟨csInf_le hS_eq_bdd hs, hs.1.2⟩
      have hint_t₀t : ∫ s in Icc t₀ t, (w s) ^ p = 0 := by
        have hI : IntervalIntegrable (fun r => (w r) ^ p) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hI.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
            (Set.mem_uIcc_of_le ht₀_in.1.1 (ht₀_in.1.2.trans ht.2))))
          (hI.mono_set (Set.uIcc_subset_uIcc
            (Set.mem_uIcc_of_le ht₀_in.1.1 (ht₀_in.1.2.trans ht.2))
            (Set.mem_uIcc_of_le ht.1 ht.2)))
        rw [intervalIntegral.integral_of_le ht₀_in.1.1, intervalIntegral.integral_of_le ht₀_in.1.2,
          intervalIntegral.integral_of_le ht.1,
          ← integral_Icc_eq_integral_Ioc (x := 0) (y := t₀),
          ← integral_Icc_eq_integral_Ioc (x := t₀) (y := t),
          ← integral_Icc_eq_integral_Ioc (x := 0) (y := t)] at hadd
        have heq_int : ∫ r in Icc 0 t₀, (w r) ^ p = ∫ r in Icc 0 t, (w r) ^ p := by
          have := ht₀_in.2
          dsimp only [Φ] at this
          exact (div_left_inj' hM_pos.ne').mp this
        linarith
      have hwp_0 : (fun s => (w s) ^ p) =ᵐ[volume.restrict (Icc t₀ t)] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hw_nn s) _)
          (hw_int.mono_set (Icc_subset_Icc ht₀_in.1.1 ht.2))).mp hint_t₀t
      have hsub_T : S_eq ⊆ Icc 0 T := fun s hs => ⟨hs.1.1, hs.1.2.trans ht.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_eq_sub hwp_0,
        ae_restrict_of_ae_restrict_of_subset hsub_T hw_eq_ae] with s hs hws
      simp only [Pi.zero_apply] at hs
      have hw0 : w s = 0 := by
        by_contra hne
        have hpos : 0 < w s := lt_of_le_of_ne (hw_nn s) (Ne.symm hne)
        exact (rpow_pos_of_pos hpos p).ne' hs
      rw [hw0, ENNReal.ofReal_zero] at hws
      exact (L2LrNorm_eq_zero_iff hr₂'_pos (F s)).mp hws.symm
    have hS_lt_m : MeasurableSet S_lt := by
      obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hΦ_cont (Iio (Φ t)) isOpen_Iio
      have heq : S_lt = Icc 0 T ∩ U := by
        ext s; simp only [S_lt, Set.mem_ofPred_eq, Set.mem_inter_iff]
        have hmem := Set.ext_iff.mp hU_eq s
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio] at hmem
        tauto
      rw [heq]
      exact measurableSet_Icc.inter hU_open.measurableSet
    have hS_eq_m : MeasurableSet S_eq := by
      have hc' : ContinuousOn Φ (Icc 0 t) := hΦ_cont.mono (Icc_subset_Icc le_rfl ht.2)
      exact (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).measurableSet
    have hint_eq_Slt : ∫ s in Icc 0 t, schrodL2 (-s) (F s) = ∫ s in S_lt, schrodL2 (-s) (F s) := by
      have hdisj : Disjoint S_lt S_eq := Set.disjoint_left.mpr fun s h1 h2 => (ne_of_lt h1.2) h2.2
      rw [hIcc_eq, setIntegral_union hdisj hS_eq_m
        (integrableOn_schrodL2_neg (hF_int.mono_set (fun s hs => hs.1)))
        (integrableOn_schrodL2_neg (hF_int.mono_set (fun s hs => ⟨hs.1.1, hs.1.2.trans ht.2⟩)))]
      have h0 : ∫ s in S_eq, schrodL2 (-s) (F s) = 0 := by
        have hae : ∀ᵐ s ∂volume.restrict S_eq, schrodL2 (-s) (F s) = 0 := by
          filter_upwards [hS_eq_F0] with s hs; rw [hs, map_zero]
        rw [integral_congr_ae hae, integral_zero]
      rw [h0, add_zero]
    -- Partition S_lt into pairwise disjoint dyadic pieces E_{k,j} for Φ t ∈ dyadicRight k j
    let Eset : ℕ → ℕ → Set ℝ := fun k j => {s ∈ Icc 0 T | Φ s ∈ dyadicLeft k j}
    have hEset_m : ∀ k j, MeasurableSet (Eset k j) := fun k j => by
      have hIco : dyadicLeft k j = Ico ((2 * j : ℝ) / (2 : ℝ) ^ (k + 1)) ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)) := rfl
      have h1 : IsClosed (Ici ((2 * j : ℝ) / (2 : ℝ) ^ (k + 1))) := isClosed_Ici
      have h2 : IsOpen (Iio ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1))) := isOpen_Iio
      have hc1 : MeasurableSet {s ∈ Icc 0 T | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ Φ s} :=
        (hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc h1).measurableSet
      obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hΦ_cont (Iio ((2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1))) h2
      have hc2 : MeasurableSet {s ∈ Icc 0 T | Φ s < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)} := by
        have heq : {s ∈ Icc 0 T | Φ s < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)} = Icc 0 T ∩ U := by
          ext s; have hmem := Set.ext_iff.mp hU_eq s
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio] at hmem ⊢
          tauto
        rw [heq]; exact measurableSet_Icc.inter hU_open.measurableSet
      have heq : Eset k j = {s ∈ Icc 0 T | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ Φ s} ∩
          {s ∈ Icc 0 T | Φ s < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)} := by
        ext s; simp only [Eset, dyadicLeft, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
      rw [heq]; exact hc1.inter hc2
    let termL2 : ℕ → L2R3 := fun k =>
      ∑ j ∈ Finset.range (2 ^ k),
        if Φ t ∈ dyadicRight k j then ∫ s in Eset k j, schrodL2 (-s) (F s) else 0
    let partialL2 : ℕ → L2R3 := fun N => ∑ k ∈ Finset.range N, termL2 k
    -- Partial sums partialL2 N converge in L2R3 to ∫ s in S_lt, schrodL2 (-s) (F s)
    have hpartial_tendsto : Tendsto partialL2 atTop (𝓝 (∫ s in S_lt, schrodL2 (-s) (F s))) := by
      let BN : ℕ → Set ℝ := fun N =>
        ⋃ k ∈ Finset.range N, ⋃ j ∈ Finset.range (2 ^ k),
          if Φ t ∈ dyadicRight k j then Eset k j else ∅
      have hBN_sub : ∀ N, BN N ⊆ S_lt := fun N s hs => by
        simp only [BN, Set.mem_iUnion, Finset.mem_range] at hs
        obtain ⟨k, _, j, hj, hmem⟩ := hs
        split_ifs at hmem with hR
        · refine ⟨hmem.1, lt_of_lt_of_le hmem.2.2 hR.1⟩
        · exact False.elim hmem
      -- Disjointness across all (k, j) with Φ t ∈ dyadicRight k j via dyadic_whitney_exists_unique
      have hdisj_all : ∀ k₁ j₁ k₂ j₂, j₁ < 2 ^ k₁ → j₂ < 2 ^ k₂ →
          Φ t ∈ dyadicRight k₁ j₁ → Φ t ∈ dyadicRight k₂ j₂ →
          (k₁ ≠ k₂ ∨ j₁ ≠ j₂) → Disjoint (Eset k₁ j₁) (Eset k₂ j₂) := by
        intro k₁ j₁ k₂ j₂ hj₁ hj₂ hR₁ hR₂ hne
        rw [Set.disjoint_left]
        intro s hs₁ hs₂
        have hlt : Φ s < Φ t := lt_of_lt_of_le hs₁.2.2 hR₁.1
        obtain ⟨p, _, hp_uniq⟩ := dyadic_whitney_exists_unique (hΦ_bounds s hs₁.1).1 hlt (hΦ_bounds t ht).2
        have h1 : (⟨k₁, ⟨j₁, hj₁⟩⟩ : Σ k : ℕ, Fin (2 ^ k)) = p := hp_uniq _ ⟨hs₁.2, hR₁⟩
        have h2 : (⟨k₂, ⟨j₂, hj₂⟩⟩ : Σ k : ℕ, Fin (2 ^ k)) = p := hp_uniq _ ⟨hs₂.2, hR₂⟩
        have heq := h1.trans h2.symm
        rcases hne with hk | hj
        · exact hk (congrArg Sigma.fst heq)
        · cases heq; exact hj rfl
      have hpartial_eq : ∀ N, partialL2 N = ∫ s in BN N, schrodL2 (-s) (F s) := fun N => by
        have hint_E : ∀ k j, IntegrableOn (fun s => schrodL2 (-s) (F s)) (Eset k j) volume := fun k j =>
          integrableOn_schrodL2_neg (hF_int.mono_set fun _ h => h.1)
        -- Express ∫ in BN N as sum of indicators
        have hsum_ind : ∀ s, (BN N).indicator (fun s => schrodL2 (-s) (F s)) s =
            ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
              if Φ t ∈ dyadicRight k j then (Eset k j).indicator (fun s => schrodL2 (-s) (F s)) s else 0 := by
          intro s
          by_cases hs : s ∈ BN N
          · rw [Set.indicator_of_mem hs]
            simp only [BN, Set.mem_iUnion, Finset.mem_range] at hs
            obtain ⟨k₀, hk₀, j₀, hj₀, hmem₀⟩ := hs
            have hR₀ : Φ t ∈ dyadicRight k₀ j₀ := by
              by_contra h; rw [if_neg h] at hmem₀; exact hmem₀
            rw [if_pos hR₀] at hmem₀
            rw [Finset.sum_eq_single k₀]
            · rw [Finset.sum_eq_single j₀]
              · rw [if_pos hR₀, Set.indicator_of_mem hmem₀]
              · intro j hj hne
                split_ifs with hR
                · exact Set.indicator_of_notMem
                    (Set.disjoint_left.mp (hdisj_all k₀ j₀ k₀ j hj₀ (Finset.mem_range.mp hj) hR₀ hR (Or.inr hne.symm)) hmem₀) _
                · rfl
              · intro h; exact False.elim (h (Finset.mem_range.mpr hj₀))
            · intro k hk hne
              refine Finset.sum_eq_zero fun j hj => ?_
              split_ifs with hR
              · exact Set.indicator_of_notMem
                  (Set.disjoint_left.mp (hdisj_all k₀ j₀ k j hj₀ (Finset.mem_range.mp hj) hR₀ hR (Or.inl hne.symm)) hmem₀) _
              · rfl
            · intro h; exact False.elim (h (Finset.mem_range.mpr hk₀))
          · rw [Set.indicator_of_notMem hs]
            symm
            refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
            split_ifs with hR
            · refine Set.indicator_of_notMem (fun hmem => hs ?_) _
              simp only [BN, Set.mem_iUnion, Finset.mem_range]
              exact ⟨k, Finset.mem_range.mp hk, j, Finset.mem_range.mp hj, by rw [if_pos hR]; exact hmem⟩
            · rfl
        have hBN_m : MeasurableSet (BN N) :=
          MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
            MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => by
              split_ifs <;> [exact hEset_m k j; exact MeasurableSet.empty]
        rw [← integral_indicator hBN_m]
        simp_rw [hsum_ind]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [termL2]
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs
            · exact (integral_indicator (hEset_m k j)).symm
            · exact (integral_zero ℝ L2R3).symm
          · intro j _
            split_ifs
            · exact (integrable_indicator_iff (hEset_m k j)).mpr (hint_E k j)
            · exact integrable_zero _ _ _
        · intro k _
          refine integrable_finsetSum _ fun j _ => ?_
          split_ifs
          · exact (integrable_indicator_iff (hEset_m k j)).mpr (hint_E k j)
          · exact integrable_zero _ _ _
      have hBN_m : ∀ N, MeasurableSet (BN N) := fun N =>
        MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
          MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => by
            split_ifs <;> [exact hEset_m k j; exact MeasurableSet.empty]
      have hpartial_fun : partialL2 = fun N => ∫ s, (BN N).indicator (fun s => schrodL2 (-s) (F s)) s := by
        ext N; rw [hpartial_eq N, integral_indicator (hBN_m N)]
      rw [hpartial_fun, ← integral_indicator hS_lt_m]
      refine tendsto_integral_of_dominated_convergence
        (fun s => (Icc 0 T).indicator (fun s => ‖F s‖) s)
        (fun N => ((integrable_indicator_iff (hBN_m N)).mpr
          (integrableOn_schrodL2_neg (hF_int.mono_set fun s hs => (hBN_sub N hs).1))).aestronglyMeasurable)
        ((integrable_indicator_iff measurableSet_Icc).mpr hF_int.norm)
        (fun N => Eventually.of_forall fun s => ?_)
        (Eventually.of_forall fun s => ?_)
      · by_cases hs : s ∈ BN N
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hBN_sub N hs).1, (schrodL2 (-s)).norm_map]
        · rw [Set.indicator_of_notMem hs, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
      · by_cases hs : s ∈ S_lt
        · obtain ⟨⟨k₀, ⟨j₀, hj₀⟩⟩, ⟨hL₀, hR₀⟩, _⟩ :=
            dyadic_whitney_exists_unique (hΦ_bounds s hs.1).1 hs.2 (hΦ_bounds t ht).2
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀ + 1, fun N hN => ?_⟩)
          have hmem : s ∈ BN N := by
            simp only [BN, Set.mem_iUnion, Finset.mem_range]
            exact ⟨k₀, by omega, j₀, hj₀, by rw [if_pos hR₀]; exact ⟨hs.1, hL₀⟩⟩
          dsimp only
          rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
        · refine tendsto_const_nhds.congr fun N => ?_
          rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (hBN_sub N h))]
    -- Apply continuous schrodL2 t, then L2LrNorm_le_liminf + finite triangle inequality
    have ht_lim : Tendsto (fun N => schrodL2 t (partialL2 N)) atTop
        (𝓝 (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) := by
      rw [hint_eq_Slt]
      exact ((schrodL2 t).continuous.tendsto _).comp hpartial_tendsto
    have hlsc := L2LrNorm_le_liminf hr₁_pos ht_lim
    have hbound_N : ∀ N : ℕ, L2LrNorm r₁ (schrodL2 t (partialL2 N)) ≤
        ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
          if Φ t ∈ dyadicRight k j then Op (Eset k j) t else 0 := fun N => by
      dsimp only [partialL2, termL2]
      rw [map_sum]
      calc L2LrNorm r₁ (∑ k ∈ Finset.range N, schrodL2 t (∑ j ∈ Finset.range (2 ^ k),
              if Φ t ∈ dyadicRight k j then ∫ s in Eset k j, schrodL2 (-s) (F s) else 0))
          ≤ ∑ k ∈ Finset.range N, L2LrNorm r₁ (schrodL2 t (∑ j ∈ Finset.range (2 ^ k),
              if Φ t ∈ dyadicRight k j then ∫ s in Eset k j, schrodL2 (-s) (F s) else 0)) :=
            L2LrNorm_finset_sum_le (by linarith) _ _
        _ ≤ ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
              if Φ t ∈ dyadicRight k j then Op (Eset k j) t else 0 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [map_sum]
            refine (L2LrNorm_finset_sum_le (by linarith) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            split_ifs
            · exact le_rfl
            · rw [map_zero, L2LrNorm_zero hr₁_pos]
        _ ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
              if Φ t ∈ dyadicRight k j then Op (Eset k j) t else 0 :=
            ENNReal.sum_le_tsum _
    exact hlsc.trans (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hbound_N).frequently)
  have hck_res := christ_kiselev hp_ge1 hck hT hA_pos hw_m hw_nn hw_int hM_pos hOp_m hOp_bdd hsplit
  refine hck_res.trans_eq ?_
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [hw_eq_ae] with s hs
  rw [← hs, ENNReal.ofReal_rpow_of_nonneg (hw_nn s) hp_pos.le]
end StrichartzEstimates

section SchrodSchwartzMin
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology
noncomputable def schrodSchwartz (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • (schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzD1 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ •
    (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzD2 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ •
    (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzDt (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
  ∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ •
    (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

lemma contDiff_schrodSchwartz (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    ContDiff ℝ 2 (schrodSchwartz ψ τ) := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have h1 := VectorFourier.contDiff_fourierIntegral (V := R3) (W := R3) (E := ℂ) (N := 2)
    (μ := volume) (-innerSL ℝ) (f := fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) (fun n _ => by
      have hdom : Integrable (fun ξ : R3 => ‖ξ‖ ^ n * ‖(Fψ : R3 → ℂ) ξ‖) volume :=
        Fψ.integrable_pow_mul volume n
      refine hdom.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [norm_mul, norm_schrodMult, one_mul])
  have heq : VectorFourier.fourierIntegral Real.fourierChar volume (-innerSL ℝ).toLinearMap₁₂
      (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) = schrodSchwartz ψ τ := by
    ext x
    unfold VectorFourier.fourierIntegral schrodSchwartz
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [Fψ]
  rwa [heq] at h1

lemma schrodSchwartz_ae_eq (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    (schrodL2 τ (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] schrodSchwartz ψ τ := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  have h1 : schrodL2 τ (ψ.toLp 2 volume) =
      (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 τ (Fψ.toLp 2 volume)) := by
    show (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 τ (Lp.fourierTransformₗᵢ R3 ℂ (ψ.toLp 2 volume))) = _
    congr 2
    exact SchwartzMap.toLp_fourier_eq ψ
  have hg1 : Integrable (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) volume := by
    refine Fψ.integrable.norm.mono'
      ((measurable_schrodMult τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul])
  have hg2 : MemLp (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
    refine (Fψ.memLp 2 volume).mono
      ((measurable_schrodMult τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul])
  have heq_lp : schrodMultL2 τ (Fψ.toLp 2 volume) =
      hg2.toLp (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
    apply Lp.ext
    filter_upwards [schrodMultL2_coeFn τ (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
      hg2.coeFn_toLp] with ξ ha hb hc
    rw [ha, hb, hc]
  rw [h1, heq_lp]
  refine (fourierInvL2_eq_ae_fourierInv hg1 hg2).trans (Eventually.of_forall fun x => ?_)
  exact Real.fourierInv_eq _ _

lemma continuous_schrodSchwartz (ψ : SchwartzMap R3 ℂ) :
    Continuous (Function.uncurry (schrodSchwartz ψ)) := by
  let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
  refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
  · intro ⟨τ, x⟩
    exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
  · intro ⟨τ, x⟩
    exact Eventually.of_forall fun ξ => by
      simp [Fψ, Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
  · refine Eventually.of_forall fun ξ => ?_
    have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
    exact (Real.continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
      ((hc_mult.comp continuous_fst).mul continuous_const)

lemma continuous_schrodSchwartz_x (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
    Continuous (schrodSchwartz ψ τ) := by
  have h : schrodSchwartz ψ τ = Function.uncurry (schrodSchwartz ψ) ∘ Prod.mk τ := rfl
  rw [h]
  exact (continuous_schrodSchwartz ψ).comp (Continuous.prodMk_right τ)
noncomputable def cutoffBump : ContDiffBump (0 : R3) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := by norm_num

noncomputable def cutoffFun (R : ℝ) (x : R3) : ℝ :=
  cutoffBump (R⁻¹ • x)

lemma contDiff_cutoffFun (R : ℝ) : ContDiff ℝ 2 (cutoffFun R) :=
  (cutoffBump.contDiff (n := 2)).comp (contDiff_id.const_smul R⁻¹)

lemma cutoffFun_nonneg (R : ℝ) (x : R3) : 0 ≤ cutoffFun R x := cutoffBump.nonneg
lemma cutoffFun_le_one (R : ℝ) (x : R3) : cutoffFun R x ≤ 1 := cutoffBump.le_one

lemma cutoffFun_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {x : R3} (hx : ‖x‖ ≤ R) :
    cutoffFun R x = 1 := by
  apply cutoffBump.one_of_mem_closedBall
  simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
  exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
    cutoffFun R x = 0 := by
  apply cutoffBump.zero_of_le_dist
  simp only [cutoffBump, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    le_inv_mul_iff₀ hR]
  linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma continuousOn_integral_compactSupp {a b R : ℝ} (_hR : 0 < R) {H : ℝ → R3 → ℂ}
    (hH_cont : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ univ))
    (hH_supp : ∀ τ ∈ Icc a b, ∀ x : R3, 2 * R < ‖x‖ → H τ x = 0) :
    ContinuousOn (fun τ => ∫ x : R3, H τ x) (Icc a b) := by
  have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (hH_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
  set B0 := max B 0
  have hball_int : Integrable ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => B0)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  intro τ₀ hτ₀
  refine tendsto_integral_filter_of_dominated_convergence
    ((Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => B0))
    (eventually_nhdsWithin_of_forall fun τ hτ => by
      have hc : Continuous (H τ) := continuousOn_univ.mp
        (hH_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x _ => ⟨hτ, Set.mem_univ x⟩))
      exact hc.aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun τ hτ => Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
      · rw [Set.indicator_of_mem hx]
        exact (hB (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem hx]
        have hgt : 2 * R < ‖x‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
        rw [hH_supp τ hτ x hgt, norm_zero])
    hball_int
    (Eventually.of_forall fun x => by
      have hc : ContinuousOn (fun τ => H τ x) (Icc a b) :=
        hH_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun τ hτ => ⟨hτ, Set.mem_univ x⟩)
      exact (hc τ₀ hτ₀).tendsto)

end SchrodSchwartzMin

section TranslateSec
open scoped FourierTransform InnerProductSpace Topology
lemma continuousOn_schrodL2_comp {s : Set ℝ} {P : ℝ → L2R3} (hP : ContinuousOn P s) :
    ContinuousOn (fun τ => schrodL2 τ (P τ)) s := by
  change ContinuousOn ((fun p : ℝ × L2R3 => schrodL2 p.1 p.2) ∘ fun τ => (τ, P τ)) s
  exact continuous_schrodL2_uncurry.comp_continuousOn (continuousOn_id.prodMk hP)

/- Translation and difference quotient operators on `L²(ℝ³)` -/

noncomputable def translateL2 (v : R3) : L2R3 →ₗᵢ[ℂ] L2R3 where
  toFun := Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)
  map_add' f g := (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v)).map_add f g
  map_smul' c f := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving (c • f) (measurePreserving_add_right volume v)
    have h2 := Lp.coeFn_smul c (Lp.compMeasurePreserving (· + v) (measurePreserving_add_right volume v) f)
    have h3 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
    have h4 := Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)
    filter_upwards [h1, h2, h3, h4] with x ha hb hc hd
    rw [RingHom.id_apply, ha, hb, Function.comp_apply, Pi.smul_apply, hd]
    exact hc
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_add_right volume v)

lemma translateL2_coeFn (v : R3) (f : L2R3) :
    ((translateL2 v f : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => (f : R3 → ℂ) (x + v) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume v)

lemma translateL2_ae_eq_of_ae_eq (v : R3) {f : L2R3} {g : R3 → ℂ}
    (hfg : (f : R3 → ℂ) =ᵐ[volume] g) :
    ((translateL2 v f : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => g (x + v) := by
  have h1 := translateL2_coeFn v f
  have h2 := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [h1, h2] with x ha hb
  rw [ha]; exact hb

lemma translateL2_comm_schrodL2 (v : R3) (t : ℝ) (f : L2R3) :
    translateL2 v (schrodL2 t f) = schrodL2 t (translateL2 v f) := by
  have hon_schwartz : ∀ ψ : SchwartzMap R3 ℂ,
      translateL2 v (schrodL2 t (ψ.toLp 2 volume)) = schrodL2 t (translateL2 v (ψ.toLp 2 volume)) := by
    intro ψ
    let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
    let g : R3 → ℂ := fun x => (ψ : R3 → ℂ) (x + v)
    have hg1 : Integrable g volume :=
      (measurePreserving_add_right volume v).integrable_comp_of_integrable ψ.integrable
    have hg2 : MemLp g 2 volume :=
      (ψ.memLp 2 volume).comp_measurePreserving (measurePreserving_add_right volume v)
    have htr_eq : translateL2 v (ψ.toLp 2 volume) = hg2.toLp g := by
      apply Lp.ext
      filter_upwards [translateL2_ae_eq_of_ae_eq v (SchwartzMap.coeFn_toLp ψ 2 volume), hg2.coeFn_toLp] with x h1 h2
      rw [h1, h2]
    have hFg_eq : ∀ ξ : R3, 𝓕 g ξ = Real.fourierChar ⟪v, ξ⟫_ℝ • (Fψ : R3 → ℂ) ξ := fun ξ => by
      rw [Real.fourier_eq]
      have hshift : ∫ x : R3, Real.fourierChar (-⟪x, ξ⟫_ℝ) • (ψ : R3 → ℂ) (x + v) =
          ∫ y : R3, Real.fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y := by
        have h := integral_add_right_eq_self (μ := (volume : Measure R3))
          (fun y : R3 => Real.fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y) v
        rw [← h]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [add_sub_cancel_right]
      rw [hshift]
      have hfactor : ∀ y : R3, Real.fourierChar (-⟪y - v, ξ⟫_ℝ) • (ψ : R3 → ℂ) y =
          (Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) * (Real.fourierChar (-⟪y, ξ⟫_ℝ) • (ψ : R3 → ℂ) y) := fun y => by
        rw [inner_sub_left, neg_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
      simp_rw [hfactor]
      rw [integral_const_mul, Circle.smul_def, smul_eq_mul]
      exact congrArg ((Real.fourierChar ⟪v, ξ⟫_ℝ : ℂ) * ·) (Real.fourier_eq (ψ : R3 → ℂ) ξ).symm
    let hξ : R3 → ℂ := fun ξ => schrodMult t ξ * (Real.fourierChar ⟪v, ξ⟫_ℝ • (Fψ : R3 → ℂ) ξ)
    have hhξ1 : Integrable hξ volume := by
      refine Fψ.integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((continuous_schrodMult t).mul
          ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul Fψ.continuous)).aestronglyMeasurable
      · dsimp only [hξ]; simp [Circle.smul_def, norm_schrodMult, norm_fourierChar_coe]
    have hhξ2 : MemLp hξ 2 volume := by
      refine (Fψ.memLp 2 volume).mono ?_ (Eventually.of_forall fun ξ => ?_)
      · exact ((continuous_schrodMult t).mul
          ((Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)).smul Fψ.continuous)).aestronglyMeasurable
      · dsimp only [hξ]; simp [Circle.smul_def, norm_schrodMult, norm_fourierChar_coe]
    have hmult_eq : schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (translateL2 v (ψ.toLp 2 volume))) =
        hhξ2.toLp hξ := by
      apply Lp.ext
      rw [htr_eq]
      filter_upwards [schrodMultL2_coeFn t (Lp.fourierTransformₗᵢ R3 ℂ (hg2.toLp g)),
        fourierL2_eq_ae_fourier hg1 hg2, hhξ2.coeFn_toLp] with ξ h1 h2 h3
      rw [h1, h2, hFg_eq ξ, h3]
    apply Lp.ext
    have hleft : ((translateL2 v (schrodL2 t (ψ.toLp 2 volume)) : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun x => schrodSchwartz ψ t (x + v) :=
      translateL2_ae_eq_of_ae_eq v (schrodSchwartz_ae_eq ψ t)
    have hright : ((schrodL2 t (translateL2 v (ψ.toLp 2 volume)) : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun x => schrodSchwartz ψ t (x + v) := by
      have h1 : schrodL2 t (translateL2 v (ψ.toLp 2 volume)) =
          (Lp.fourierTransformₗᵢ R3 ℂ).symm (hhξ2.toLp hξ) := by
        show (Lp.fourierTransformₗᵢ R3 ℂ).symm
          (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (translateL2 v (ψ.toLp 2 volume)))) = _
        rw [hmult_eq]
      rw [h1]
      refine (fourierInvL2_eq_ae_fourierInv hhξ1 hhξ2).trans (Eventually.of_forall fun x => ?_)
      rw [Real.fourierInv_eq]
      unfold schrodSchwartz
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [hξ]
      have hchar : Real.fourierChar ⟪ξ, x + v⟫_ℝ = Real.fourierChar ⟪x, ξ⟫_ℝ * Real.fourierChar ⟪v, ξ⟫_ℝ := by
        rw [inner_add_right, real_inner_comm ξ x, real_inner_comm ξ v, AddChar.map_add_eq_mul]
      rw [hchar, real_inner_comm ξ x]
      simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul, Fψ]
      ring
    filter_upwards [hleft, hright] with x h1 h2
    rw [h1, h2]
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  exact congrFun (hdense.equalizer
    ((translateL2 v).continuous.comp (schrodL2 t).continuous)
    ((schrodL2 t).continuous.comp (translateL2 v).continuous)
    (funext hon_schwartz)) f

end TranslateSec

/- Short-time perturbation core lemmas:
   1. `retarded_strichartz_Icc_neg` (via complex conjugation) & `retarded_strichartz_Icc_any`
   2. `L2LrNorm_integral_le` (Minkowski integral inequality for Bochner integrals in `L2R3`)
   3. `dispersive_L8_L4_retarded` & `dispersive_L8_L4_free` (using `riesz1D_strong_gen` at `α = 3/4, q = 8, p = 8/3`)
   4. `L10_le_L6_B8` & spatial/time Hölder helpers (`L16_L8_le`, `L24_L36_5_le`)
-/

section ShortTimeCore

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace Topology

/- ### 1. Time-reversal via `conjL2'` and `retarded_strichartz_Icc_neg` -/

noncomputable def conjL2' (v : L2R3) : L2R3 :=
  (show MemLp (fun x : R3 => starRingEnd ℂ ((v : R3 → ℂ) x)) 2 volume from by
    have hv := Lp.memLp v
    refine hv.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)).toLp _

lemma conjL2'_coeFn (v : L2R3) :
    ((conjL2' v : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => starRingEnd ℂ ((v : R3 → ℂ) x) :=
  MemLp.coeFn_toLp _

lemma conjL2'_add (v w : L2R3) : conjL2' (v + w) = conjL2' v + conjL2' w := by
  ext1
  filter_upwards [conjL2'_coeFn (v + w), Lp.coeFn_add v w, Lp.coeFn_add (conjL2' v) (conjL2' w),
    conjL2'_coeFn v, conjL2'_coeFn w] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, map_add, h3, Pi.add_apply, h4, h5]

lemma conjL2'_smul_real (c : ℝ) (v : L2R3) : conjL2' (c • v) = c • conjL2' v := by
  ext1
  filter_upwards [conjL2'_coeFn (c • v), Lp.coeFn_smul c v, Lp.coeFn_smul c (conjL2' v),
    conjL2'_coeFn v] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, h3, Pi.smul_apply,
    Complex.real_smul, h4]

lemma norm_conjL2' (v : L2R3) : ‖conjL2' v‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (conjL2'_coeFn v)]
  refine eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp)

noncomputable def conjL2CLM : L2R3 →L[ℝ] L2R3 :=
  LinearMap.mkContinuous
    { toFun := conjL2', map_add' := conjL2'_add, map_smul' := conjL2'_smul_real }
    1 (fun v => by simp [norm_conjL2'])

lemma L2LrNorm_conjL2' {r : ℝ} (v : L2R3) : L2LrNorm r (conjL2' v) = L2LrNorm r v := by
  dsimp only [L2LrNorm, L2LrPow]
  congr 1
  refine lintegral_congr_ae ((conjL2'_coeFn v).mono fun x hx => ?_)
  dsimp only; rw [hx, Complex.norm_conj]

lemma conjL2'_schrodL2 (t : ℝ) (v : L2R3) :
    conjL2' (schrodL2 t v) = schrodL2 (-t) (conjL2' v) := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hcont1 : Continuous (fun w : L2R3 => conjL2' (schrodL2 t w)) :=
    conjL2CLM.continuous.comp (schrodL2 t).continuous
  have hcont2 : Continuous (fun w : L2R3 => schrodL2 (-t) (conjL2' w)) :=
    (schrodL2 (-t)).continuous.comp conjL2CLM.continuous
  refine congrFun (hdense.equalizer hcont1 hcont2 (funext fun ψ => ?_)) v
  -- Verify on Schwartz functions via Fourier inversion:
  -- conj (∫ e^{2π i ⟨x, ξ⟩} e^{-i 4π^2 t ‖ξ‖^2} (ℱ ψ)(ξ) dξ)
  --   = ∫ e^{-2π i ⟨x, ξ⟩} e^{+i 4π^2 t ‖ξ‖^2} conj((ℱ ψ)(ξ)) dξ
  --   = ∫ e^{2π i ⟨x, η⟩} e^{+i 4π^2 t ‖η‖^2} (ℱ (conj ψ))(η) dη   (η = -ξ)!
  let ψc : SchwartzMap R3 ℂ :=
    (SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE.toContinuousLinearMap)) ψ
  have hψc_eq : conjL2' (ψ.toLp 2 volume) = ψc.toLp 2 volume := by
    ext1
    filter_upwards [conjL2'_coeFn (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume, ψc.coeFn_toLp 2 volume]
      with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  dsimp only [Function.comp_apply]; rw [show SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3) ψ = ψ.toLp 2 volume from rfl, hψc_eq]
  have hF_conj : ∀ η : R3, fourier (ψc : R3 → ℂ) η = starRingEnd ℂ (fourier (ψ : R3 → ℂ) (-η)) := fun η => by
    simp only [Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hchar : starRingEnd ℂ ((Real.fourierChar (-(inner ℝ x (-η)) : ℝ) : ℂ)) =
        (Real.fourierChar (-(inner ℝ x η) : ℝ) : ℂ) := by
      simp only [Real.fourierChar_apply, inner_neg_right, neg_neg,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
      congr 1; ring
    dsimp only; rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, map_mul, hchar]; rfl
  have h1 := schrodSchwartz_ae_eq ψ t
  have h2 := schrodSchwartz_ae_eq ψc (-t)
  ext1
  filter_upwards [conjL2'_coeFn (schrodL2 t (ψ.toLp 2 volume)), h1, h2] with x hc hx1 hx2
  rw [hc, hx1, hx2]
  dsimp only [schrodSchwartz]
  rw [← integral_conj, ← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  have hchar : starRingEnd ℂ ((Real.fourierChar (inner ℝ (-η) x : ℝ) : ℂ)) =
      (Real.fourierChar (inner ℝ η x : ℝ) : ℂ) := by
    simp only [Real.fourierChar_apply, inner_neg_left,
      ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    congr 1; ring
  have hmul : starRingEnd ℂ (schrodMult t (-η)) = schrodMult (-t) η := by
    rw [conj_schrodMult]; dsimp only [schrodMult]; simp
  have hFc : starRingEnd ℂ (fourier (ψ : R3 → ℂ) (-η)) = fourier (ψc : R3 → ℂ) η := (hF_conj η).symm
  dsimp only
  simp only [Circle.smul_def, smul_eq_mul, map_mul]
  rw [hchar, hmul]
  exact congrArg (fun z => _ * (_ * z)) hFc

lemma retarded_strichartz_Icc_neg {q₁ r₁ q₂ r₂ : ℝ}
    (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
    (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
    (hck : q₂ / (q₂ - 1) < q₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-T) 0) volume →
      (∫⁻ t in Icc (-T) 0,
        (L2LrNorm r₁ (schrodL2 t (∫ s in Icc t 0, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal C *
          (∫⁻ s in Icc (-T) 0, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
  obtain ⟨C, hC_pos, hpos⟩ := retarded_strichartz_Icc_zero hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
  refine ⟨C, hC_pos, fun T hT F hF_int => ?_⟩
  let G : ℝ → L2R3 := fun s => conjL2' (F (-s))
  have hG_int : IntegrableOn G (Icc 0 T) volume := by
    have h1 : IntegrableOn (fun s => F (-s)) (Icc 0 T) volume := by
      have hneg := hF_int.comp_neg
      have hset : -(Icc (-T) 0) = Icc 0 T := by
        ext s; simp only [Set.mem_neg, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      rwa [hset] at hneg
    exact conjL2CLM.integrable_comp h1
  have hbound := hpos T hT G hG_int
  have h_eq_lhs : ∫⁻ t in Icc (-T) 0, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc t 0, schrodL2 (-s) (F s)))) ^ q₁ =
      ∫⁻ u in Icc 0 T, (L2LrNorm r₁ (schrodL2 u (∫ r in Icc 0 u, schrodL2 (-r) (G r)))) ^ q₁ := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← lintegral_neg_eq_self]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Icc 0 T
    · have hmu : -u ∈ Icc (-T) 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [Set.indicator_of_mem hmu, Set.indicator_of_mem hu]
      congr 1
      rw [← L2LrNorm_conjL2' (schrodL2 (-u) _), conjL2'_schrodL2, neg_neg]
      congr 2
      have hcomm : conjL2' (∫ s in Icc (-u) 0, schrodL2 (-s) (F s)) =
          ∫ s in Icc (-u) 0, conjL2' (schrodL2 (-s) (F s)) := by
        change conjL2CLM (∫ s in Icc (-u) 0, schrodL2 (-s) (F s)) = _
        exact (conjL2CLM.integral_comp_comm
          (integrableOn_schrodL2_neg (hF_int.mono_set (Icc_subset_Icc_left (by linarith [hu.2]))))).symm
      rw [hcomm]
      have hset : Neg.neg ⁻¹' Icc (-u) 0 = Icc 0 u := by
        ext r; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      dsimp only
      by_cases hr : r ∈ Icc 0 u
      · have hmr : -r ∈ Icc (-u) 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
        rw [Set.indicator_of_mem hmr, Set.indicator_of_mem hr, conjL2'_schrodL2, neg_neg]
      · have hmr : -r ∉ Icc (-u) 0 := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
        rw [Set.indicator_of_notMem hmr, Set.indicator_of_notMem hr]
    · have hmu : -u ∉ Icc (-T) 0 := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hmu, Set.indicator_of_notMem hu]
  have h_eq_rhs : ∫⁻ s in Icc (-T) 0, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1)) =
      ∫⁻ r in Icc 0 T, (L2LrNorm (r₂ / (r₂ - 1)) (G r)) ^ (q₂ / (q₂ - 1)) := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc, ← lintegral_neg_eq_self]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Icc 0 T
    · have hmr : -r ∈ Icc (-T) 0 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [Set.indicator_of_mem hmr, Set.indicator_of_mem hr]; dsimp only [G]; rw [L2LrNorm_conjL2']
    · have hmr : -r ∉ Icc (-T) 0 := fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [Set.indicator_of_notMem hmr, Set.indicator_of_notMem hr]
  rw [h_eq_lhs, h_eq_rhs]; exact hbound

end ShortTimeCore

section RetardedSymmSec
open scoped FourierTransform InnerProductSpace Topology
lemma retarded_strichartz_Icc_symm {q₁ r₁ q₂ r₂ : ℝ}
    (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
    (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
    (hck : q₂ / (q₂ - 1) < q₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-T) T) volume →
      (∫⁻ t in Icc (-T) T,
        (L2LrNorm r₁ (schrodL2 t (∫ s in (0 : ℝ)..t, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal C *
          (∫⁻ s in Icc (-T) T, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
  have hq₁_pos : 0 < q₁ := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hq₂1 : 0 < q₂ - 1 := by linarith
  set p : ℝ := q₂ / (q₂ - 1)
  set r₂' : ℝ := r₂ / (r₂ - 1)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  obtain ⟨C₀, hC₀_pos, hret_pos⟩ := retarded_strichartz_Icc_zero hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
  obtain ⟨K, hK_pos, hret_neg⟩ := retarded_strichartz_Icc_neg hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
  refine ⟨(C₀ ^ q₁ + K ^ q₁) ^ (1 / q₁), by positivity, fun T hT F hF_int => ?_⟩
  have hunion : Icc (-T) T = Icc (-T) 0 ∪ Icc 0 T :=
    (Set.Icc_union_Icc_eq_Icc (by linarith) hT.le).symm
  have hinter_zero : volume (Icc (-T) 0 ∩ Icc 0 T) = 0 := by
    have heq : Icc (-T) 0 ∩ Icc 0 T = ({0} : Set ℝ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
      · rintro rfl; exact ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
    rw [heq, Real.volume_singleton]
  have hsplit_int : ∫⁻ t in Icc (-T) T,
      (L2LrNorm r₁ (schrodL2 t (∫ s in (0 : ℝ)..t, schrodL2 (-s) (F s)))) ^ q₁ ≤
      (∫⁻ t in Icc (-T) 0, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc t 0, schrodL2 (-s) (F s)))) ^ q₁) +
      (∫⁻ t in Icc 0 T, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) ^ q₁) := by
    rw [hunion]
    refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
    · refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_) |>.le
      rw [intervalIntegral.integral_of_ge ht.2, map_neg,
        show -(schrodL2 t (∫ s in Ioc t 0, schrodL2 (-s) (F s))) =
          (-1 : ℂ) • (schrodL2 t (∫ s in Ioc t 0, schrodL2 (-s) (F s))) by simp,
        L2LrNorm_smul hr₁_pos, norm_neg, norm_one, ENNReal.ofReal_one, one_mul,
        ← integral_Icc_eq_integral_Ioc (x := t) (y := 0)]
    · refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_) |>.le
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc (x := 0) (y := t)]
  have h1 := ENNReal.rpow_le_rpow (hret_neg T hT F (hF_int.mono_set (Icc_subset_Icc le_rfl hT.le))) hq₁_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁_pos.ne', ENNReal.rpow_one] at h1
  have h2 := ENNReal.rpow_le_rpow (hret_pos T hT F (hF_int.mono_set (Icc_subset_Icc (by linarith) le_rfl))) hq₁_pos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq₁_pos.ne', ENNReal.rpow_one] at h2
  set W : ℝ≥0∞ := (∫⁻ s in Icc (-T) T, (L2LrNorm r₂' (F s)) ^ p) ^ (1 / p)
  have h1' : ∫⁻ t in Icc (-T) 0, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc t 0, schrodL2 (-s) (F s)))) ^ q₁ ≤
      (ENNReal.ofReal K * W) ^ q₁ :=
    h1.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (lintegral_mono_set (Icc_subset_Icc le_rfl hT.le)) (by positivity))) hq₁_pos.le)
  have h2' : ∫⁻ t in Icc 0 T, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) ^ q₁ ≤
      (ENNReal.ofReal C₀ * W) ^ q₁ :=
    h2.trans (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow (lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)) (by positivity))) hq₁_pos.le)
  have hsum : ∫⁻ t in Icc (-T) T,
      (L2LrNorm r₁ (schrodL2 t (∫ s in (0 : ℝ)..t, schrodL2 (-s) (F s)))) ^ q₁ ≤
      ENNReal.ofReal (C₀ ^ q₁ + K ^ q₁) * W ^ q₁ := by
    calc ∫⁻ t in Icc (-T) T,
            (L2LrNorm r₁ (schrodL2 t (∫ s in (0 : ℝ)..t, schrodL2 (-s) (F s)))) ^ q₁
        ≤ (ENNReal.ofReal K * W) ^ q₁ + (ENNReal.ofReal C₀ * W) ^ q₁ :=
          hsplit_int.trans (add_le_add h1' h2')
      _ = ENNReal.ofReal (C₀ ^ q₁ + K ^ q₁) * W ^ q₁ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq₁_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hq₁_pos.le,
            ← add_mul, ENNReal.ofReal_rpow_of_nonneg hK_pos.le hq₁_pos.le,
            ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le hq₁_pos.le, add_comm,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hq₁_pos.ne', ENNReal.rpow_one]

end RetardedSymmSec

section ShortTimeCore2
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace Topology
lemma retarded_strichartz_Icc_any {q₁ r₁ q₂ r₂ : ℝ}
    (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
    (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
    (hck : q₂ / (q₂ - 1) < q₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b t₁ : ℝ), a ≤ b → t₁ ∈ Icc a b →
      ∀ (F : ℝ → L2R3), IntegrableOn F (Icc a b) volume →
      (∫⁻ t in Icc a b,
        (L2LrNorm r₁ (schrodL2 t (∫ s in t₁..t, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
        ENNReal.ofReal C *
          (∫⁻ s in Icc a b, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
  obtain ⟨C, hC_pos, hsymm⟩ := retarded_strichartz_Icc_symm hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
  refine ⟨C, hC_pos, fun a b t₁ hab ht₁ F hF_int => ?_⟩
  set T : ℝ := max (b - t₁) (t₁ - a) + 1
  have hT_pos : 0 < T := by
    have : 0 ≤ b - t₁ := by linarith [ht₁.2]
    dsimp only [T]; linarith [le_max_left (b - t₁) (t₁ - a)]
  -- Shift time by t₁: G u = (Icc (a - t₁) (b - t₁)).indicator (fun u => F (u + t₁)) u
  let G : ℝ → L2R3 := (Icc (a - t₁) (b - t₁)).indicator (fun u => F (u + t₁))
  have hsub_T : Icc (a - t₁) (b - t₁) ⊆ Icc (-T) T := fun u hu => by
    dsimp only [T]
    exact ⟨by linarith [hu.1, le_max_right (b - t₁) (t₁ - a)], by linarith [hu.2, le_max_left (b - t₁) (t₁ - a)]⟩
  have hG_int : IntegrableOn G (Icc (-T) T) volume := by
    have hshift : IntegrableOn (fun u => F (u + t₁)) (Icc (a - t₁) (b - t₁)) volume := by
      have h1 : Integrable ((Icc a b).indicator F) volume := (integrable_indicator_iff measurableSet_Icc).mpr hF_int
      have h2 : Integrable (fun u => (Icc a b).indicator F (u + t₁)) volume := h1.comp_add_right t₁
      have heq : (fun u => (Icc a b).indicator F (u + t₁)) = (Icc (a - t₁) (b - t₁)).indicator (fun u => F (u + t₁)) := by
        ext u; by_cases hu : u ∈ Icc (a - t₁) (b - t₁)
        · rw [Set.indicator_of_mem (show u + t₁ ∈ Icc a b from ⟨by linarith [hu.1], by linarith [hu.2]⟩), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩), Set.indicator_of_notMem hu]
      rw [heq] at h2
      exact (integrable_indicator_iff measurableSet_Icc).mp h2
    exact (integrableOn_indicator_iff measurableSet_Icc).mpr (hshift.mono_set Set.inter_subset_left)
  have hbd := hsymm T hT_pos G hG_int
  -- Match LHS via u = t - t₁ and RHS via v = s - t₁
  have hLHS : ∫⁻ t in Icc a b, (L2LrNorm r₁ (schrodL2 t (∫ s in t₁..t, schrodL2 (-s) (F s)))) ^ q₁ ≤
      ∫⁻ u in Icc (-T) T, (L2LrNorm r₁ (schrodL2 u (∫ v in (0 : ℝ)..u, schrodL2 (-v) (G v)))) ^ q₁ := by
    have hshift_l : ∫⁻ t in Icc a b, (L2LrNorm r₁ (schrodL2 t (∫ s in t₁..t, schrodL2 (-s) (F s)))) ^ q₁ =
        ∫⁻ u in Icc (a - t₁) (b - t₁), (L2LrNorm r₁ (schrodL2 (u + t₁) (∫ s in t₁..(u + t₁), schrodL2 (-s) (F s)))) ^ q₁ := by
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
        ← lintegral_add_right_eq_self _ t₁]
      refine lintegral_congr fun u => ?_
      by_cases hu : u ∈ Icc (a - t₁) (b - t₁)
      · have hut : u + t₁ ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [Set.indicator_of_mem hut, Set.indicator_of_mem hu]
      · have hut : u + t₁ ∉ Icc a b := fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hut, Set.indicator_of_notMem hu]
    rw [hshift_l]
    refine (setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_).le.trans (lintegral_mono_set hsub_T)
    congr 2
    have hint_eq : ∫ s in t₁..(u + t₁), schrodL2 (-s) (F s) =
        schrodL2 (-t₁) (∫ v in (0 : ℝ)..u, schrodL2 (-v) (G v)) := by
      have hcomp := intervalIntegral.integral_comp_add_right (f := fun s => schrodL2 (-s) (F s)) (a := 0) (b := u) t₁
      rw [zero_add] at hcomp; rw [← hcomp]
      have hcomm : schrodL2 (-t₁) (∫ v in (0 : ℝ)..u, schrodL2 (-v) (G v)) =
          ∫ v in (0 : ℝ)..u, schrodL2 (-t₁) (schrodL2 (-v) (G v)) := by
        change (schrodL2 (-t₁)).toContinuousLinearMap _ = _
        have hgi : IntervalIntegrable (fun v => schrodL2 (-v) (G v)) volume 0 u := by
          have hsub : uIcc 0 u ⊆ Icc (-T) T := Set.uIcc_subset_Icc
            ⟨by linarith [hT_pos], by linarith [hT_pos]⟩ (hsub_T hu)
          exact (integrableOn_schrodL2_neg (hG_int.mono_set hsub)).intervalIntegrable
        exact ((schrodL2 (-t₁)).toContinuousLinearMap.intervalIntegral_comp_comm hgi).symm
      rw [hcomm]
      refine intervalIntegral.integral_congr fun v hv => ?_
      have hv_mem : v ∈ Icc (a - t₁) (b - t₁) := Set.uIcc_subset_Icc ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ hu hv
      dsimp only [G]; rw [Set.indicator_of_mem hv_mem]
      change schrodL2 (-(v + t₁)) (F (v + t₁)) = schrodL2 (-t₁) (schrodL2 (-v) (F (v + t₁)))
      rw [schrodL2_comp, show -(v + t₁) = -t₁ + -v by ring]
    rw [hint_eq, schrodL2_comp, show u + t₁ + -t₁ = u by ring]
  have hRHS : ∫⁻ v in Icc (-T) T, (L2LrNorm (r₂ / (r₂ - 1)) (G v)) ^ (q₂ / (q₂ - 1)) =
      ∫⁻ s in Icc a b, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1)) := by
    have hq2p : 0 < q₂ / (q₂ - 1) := div_pos (by linarith) (by linarith)
    have hr2p : 0 < r₂ / (r₂ - 1) := div_pos (by linarith) (by linarith)
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_right_eq_self _ (-t₁)]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Icc a b
    · have hst : s + -t₁ ∈ Icc (a - t₁) (b - t₁) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [Set.indicator_of_mem (hsub_T hst), Set.indicator_of_mem hs]
      dsimp only [G]; rw [Set.indicator_of_mem hst, show s + -t₁ + t₁ = s by ring]
    · have hst : s + -t₁ ∉ Icc (a - t₁) (b - t₁) := fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hs]
      by_cases hT' : s + -t₁ ∈ Icc (-T) T
      · rw [Set.indicator_of_mem hT']; dsimp only [G]; rw [Set.indicator_of_notMem hst,
          L2LrNorm_zero hr2p, ENNReal.zero_rpow_of_pos hq2p]
      · rw [Set.indicator_of_notMem hT']
  refine (ENNReal.rpow_le_rpow hLHS (by positivity)).trans (hbd.trans (le_of_eq ?_))
  rw [hRHS]

/- ### 4. Spatial/time Hölder helpers (`L10_le_L6_B8`, `L16_L8_le`, `L24_L36_5_le`) -/

end ShortTimeCore2

section ToL2Min
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace Topology
open Classical in
noncomputable def toL2 (f : R3 → ℂ) : L2R3 :=
  if h : MemLp f 2 volume then h.toLp f else 0

lemma toL2_coeFn {f : R3 → ℂ} (hf : MemLp f 2 volume) : (toL2 f : R3 → ℂ) =ᵐ[volume] f := by
  simp only [toL2, dif_pos hf]; exact hf.coeFn_toLp

/-- Strong measurability in `L2R3` on `[a, b]` of any `ContinuousOn` family `F` with `F τ ∈ L^2`. -/
lemma aestronglyMeasurable_toL2_of_continuousOn {a b : ℝ} {F : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ))
    (hmem : ∀ τ ∈ Icc a b, MemLp (F τ) 2 volume) :
    AEStronglyMeasurable (fun τ => toL2 (F τ)) (volume.restrict (Icc a b)) := by
  let fn : ℕ → ℝ → R3 → ℂ := fun n τ x => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * F τ x
  have hfn_L2 : ∀ n : ℕ, ∀ τ ∈ Icc a b, MemLp (fn n τ) 2 volume := fun n τ hτ => by
    refine (hmem τ hτ).mono ?_ (Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_ofReal.comp (contDiff_cutoffFun ((n : ℝ) + 1)).continuous).aestronglyMeasurable.mul
        (hmem τ hτ).aestronglyMeasurable
    · dsimp only [fn]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)
  let Fn : ℕ → ℝ → L2R3 := fun n τ => toL2 (fn n τ)
  have hFn_cont : ∀ n : ℕ, ContinuousOn (Fn n) (Icc a b) := by
    intro n
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hcont.mono (Set.prod_mono_right (Set.subset_univ _)))
    set B0 := max B 0
    have hB0 : ∀ τ ∈ Icc a b, ∀ x ∈ Metric.closedBall (0 : R3) (2 * R), ‖F τ x‖ ≤ B0 := fun τ hτ x hx =>
      (hB (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _)
    have hball_int : Integrable (fun x : R3 => if ‖x‖ ≤ 2 * R then (1 : ℝ) else 0) volume := by
      have hind : (fun x : R3 => if ‖x‖ ≤ 2 * R then (1 : ℝ) else 0) =
          (Metric.closedBall (0 : R3) (2 * R)).indicator (fun _ => (1 : ℝ)) := by
        ext x; simp [Set.indicator, Metric.mem_closedBall, dist_zero_right]
      rw [hind]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    intro τ₀ hτ₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ τ ∈ Icc a b, ‖Fn n τ - Fn n τ₀‖ ^ 2 = ∫ x : R3, ‖fn n τ x - fn n τ₀ x‖ ^ 2 := fun τ hτ => by
      have h1 := hfn_L2 n τ hτ
      have h0 := hfn_L2 n τ₀ hτ₀
      have hae : ((Fn n τ - Fn n τ₀ : L2R3) : R3 → ℂ) =ᵐ[volume] fun x => fn n τ x - fn n τ₀ x := by
        filter_upwards [Lp.coeFn_sub (Fn n τ) (Fn n τ₀), toL2_coeFn h1, toL2_coeFn h0] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]
      have hmem_s := (Lp.memLp (Fn n τ - Fn n τ₀)).ae_eq hae
      have h2 : eLpNorm ((Fn n τ - Fn n τ₀ : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖fn n τ x - fn n τ₀ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hmem_s.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    have hsq_lim : Tendsto (fun τ => ∫ x : R3, ‖fn n τ x - fn n τ₀ x‖ ^ 2) (𝓝[Icc a b] τ₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (2 * B0) ^ 2 * if ‖x‖ ≤ 2 * R then (1 : ℝ) else 0)
        (eventually_nhdsWithin_of_forall fun τ hτ =>
          (((hfn_L2 n τ hτ).aestronglyMeasurable.sub (hfn_L2 n τ₀ hτ₀).aestronglyMeasurable).norm.pow 2))
        (eventually_nhdsWithin_of_forall fun τ hτ => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hx : ‖x‖ ≤ 2 * R
          · rw [if_pos hx, mul_one]
            have hx_b : x ∈ Metric.closedBall (0 : R3) (2 * R) := by rwa [Metric.mem_closedBall, dist_zero_right]
            have hle1 : ‖fn n τ x‖ ≤ B0 := by
              dsimp only [fn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)).trans (hB0 τ hτ x hx_b)
            have hle2 : ‖fn n τ₀ x‖ ≤ B0 := by
              dsimp only [fn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)).trans (hB0 τ₀ hτ₀ x hx_b)
            have hsub : ‖fn n τ x - fn n τ₀ x‖ ≤ 2 * B0 := (norm_sub_le _ _).trans (by linarith)
            exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
          · rw [if_neg hx, mul_zero]
            have h0c : cutoffFun ((n : ℝ) + 1) x = 0 := cutoffFun_eq_zero_of_le_norm hR (le_of_not_ge hx)
            simp [fn, h0c])
        (hball_int.const_mul ((2 * B0) ^ 2))
        (Eventually.of_forall fun x => by
          have hc_t : ContinuousWithinAt (fun τ => F τ x) (Icc a b) τ₀ :=
            (hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun τ hτ => ⟨hτ, Set.mem_univ x⟩)) τ₀ hτ₀
          have hfn_t : Tendsto (fun τ => fn n τ x - fn n τ₀ x) (𝓝[Icc a b] τ₀) (𝓝 0) := by
            have := ((hc_t.const_mul ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ)).sub_const (fn n τ₀ x))
            simpa [fn] using this
          simpa using (hfn_t.norm).pow 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
    dsimp only [Function.comp_apply]
    rw [← hsq τ hτ, Real.sqrt_sq (norm_nonneg _)]
  have hFn_tendsto : ∀ τ ∈ Icc a b, Tendsto (fun n => Fn n τ) atTop (𝓝 (toL2 (F τ))) := by
    intro τ hτ
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ n : ℕ, ‖Fn n τ - toL2 (F τ)‖ ^ 2 = ∫ x : R3, (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2 := fun n => by
      have h1 := hfn_L2 n τ hτ
      have h2 := hmem τ hτ
      have hae : ((Fn n τ - toL2 (F τ) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun x => ((cutoffFun ((n : ℝ) + 1) x - 1 : ℝ) : ℂ) * F τ x := by
        filter_upwards [Lp.coeFn_sub (Fn n τ) (toL2 (F τ)), toL2_coeFn h1, toL2_coeFn h2] with x ha hb hc
        rw [ha, Pi.sub_apply, hb, hc]; dsimp only [fn]; push_cast; ring
      have hmem_s := (Lp.memLp (Fn n τ - toL2 (F τ))).ae_eq hae
      have hpt : ∀ x : R3, ‖((cutoffFun ((n : ℝ) + 1) x - 1 : ℝ) : ℂ) * F τ x‖ ^ 2 =
          (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2 := fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hint : Integrable (fun x : R3 => (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2) volume :=
        hmem_s.norm.integrable_sq.congr (Eventually.of_forall fun x => by dsimp only; exact hpt x)
      have he : eLpNorm ((Fn n τ - toL2 (F τ) : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal ((1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two, hpt]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, he, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
    have hsq_lim : Tendsto (fun n : ℕ => ∫ x : R3, (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 * ‖F τ x‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖F τ x‖ ^ 2)
        (fun n => (((continuous_const.sub (contDiff_cutoffFun _).continuous).pow 2).aestronglyMeasurable.mul
          ((hmem τ hτ).aestronglyMeasurable.norm.pow 2)))
        (hmem τ hτ).norm.integrable_sq
        (fun n => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          have hle1 : (1 - cutoffFun ((n : ℝ) + 1) x) ^ 2 ≤ 1 := by
            have h0 := cutoffFun_nonneg ((n : ℝ) + 1) x
            have h1 := cutoffFun_le_one ((n : ℝ) + 1) x
            nlinarith
          exact mul_le_of_le_one_left (by positivity) hle1)
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hle : ‖x‖ ≤ (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          dsimp only
          rw [cutoffFun_eq_one_of_norm_le (by positivity) hle]; ring)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hFn_cont n).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc hFn_tendsto)

end ToL2Min

section ShortTimePart2Min
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

set_option maxHeartbeats 800000 in
/-- Given continuous `G` in `L^{10/7}(Icc a b × ℝ^3)`, construct the `L^2` Duhamel limit
`D t = lim_{R → ∞} schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (χ_R G τ))` with its Strichartz
`(8, 12/5)`, homogeneous `(8, 12/5)`, and weak pairing identities. -/
lemma grad_duhamel_construct :
    ∃ C_ds C_ret C_ret10 C_hom : ℝ, 0 < C_ds ∧ 0 < C_ret ∧ 0 < C_ret10 ∧ 0 < C_hom ∧
      ∀ (a b t₁ : ℝ), a ≤ b → t₁ ∈ Icc a b →
        ∀ (G : ℝ → R3 → ℂ), ContinuousOn (Function.uncurry G) (Icc a b ×ˢ univ) →
          let MG : ℝ≥0∞ := (∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
          MG ≠ ⊤ →
          ∃ D : ℝ → L2R3,
            AEStronglyMeasurable D (volume.restrict (Icc a b)) ∧
            (∀ t ∈ Icc a b, ENNReal.ofReal ‖D t‖ ≤ ENNReal.ofReal C_ds * MG) ∧
            (∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (D t)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤ ENNReal.ofReal C_ret * MG ∧
            (∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (D t)) ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) ≤ ENNReal.ofReal C_ret10 * MG ∧
            (∀ l > (0 : ℝ), ∀ t₂ ∈ Icc a b,
              (∫⁻ t in Icc (-l) l, (L2LrNorm (12 / 5) (schrodL2 (t - t₂) (D t₂))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
                ENNReal.ofReal C_hom * MG) ∧
            (∀ (ψ : SchwartzMap R3 ℂ) (v : R3) (t : ℝ), t ∈ Icc a b →
              inner ℂ (ψ.toLp 2 volume) (translateL2 v (D t)) =
                ∫ τ in t₁..t, ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G τ (x + v)) := by
  obtain ⟨C_ds, hCds_pos, h_ds⟩ := dual_strichartz (q := 10 / 3) (r := 10 / 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_ret, hCret_pos, h_ret⟩ := retarded_strichartz_Icc_any (q₁ := 8) (r₁ := 12 / 5) (q₂ := 10 / 3) (r₂ := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_ret10, hCret10_pos, h_ret10⟩ := retarded_strichartz_Icc_any (q₁ := 10 / 3) (r₁ := 10 / 3) (q₂ := 10 / 3) (r₂ := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_hom0, hChom0_pos, h_hom⟩ := homogeneous_strichartz (q := 8) (r := 12 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_h10, hCh10_pos, h_h10⟩ := homogeneous_strichartz (q := 10 / 3) (r := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨C_ds, C_ret, C_ret10, C_hom0 * C_ds, hCds_pos, hCret_pos, hCret10_pos, mul_pos hChom0_pos hCds_pos,
    fun a b t₁ hab ht₁ G hG_cont => ?_⟩
  dsimp only
  set MG : ℝ≥0∞ := (∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ))) ^ (7 / 10 : ℝ)
  intro hMG_fin
  have hG_int_fin : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ)) ≠ ⊤ := by
    intro htop; apply hMG_fin
    dsimp only [MG]; rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]
  -- Truncated L^2 sources Gn n τ := toL2 (χ_{n+1} * G τ)
  let gn : ℕ → ℝ → R3 → ℂ := fun n τ x => ((cutoffFun ((n : ℝ) + 1) x : ℝ) : ℂ) * G τ x
  have hgn_mem : ∀ n : ℕ, ∀ τ ∈ Icc a b, MemLp (gn n τ) 2 volume := fun n τ hτ => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hGc : Continuous (G τ) := by
      have h1 : ContinuousOn (fun x : R3 => Function.uncurry G (τ, x)) Set.univ :=
        hG_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hτ, Set.mem_univ x⟩)
      simpa [continuousOn_univ] using h1
    have hc : Continuous (gn n τ) :=
      (Complex.continuous_ofReal.comp (contDiff_cutoffFun R).continuous).mul hGc
    have hsupp : HasCompactSupport (gn n τ) :=
      ((hasCompactSupport_cutoffFun hR).comp_left Complex.ofReal_zero).mul_right
    exact hc.memLp_of_hasCompactSupport hsupp
  let Gn : ℕ → ℝ → L2R3 := fun n τ => toL2 (gn n τ)
  have hGn_int : ∀ n : ℕ, IntegrableOn (Gn n) (Icc a b) volume := fun n => by
    set R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    have hgn_cont : ContinuousOn (Function.uncurry (gn n)) (Icc a b ×ˢ univ) :=
      (Complex.continuous_ofReal.comp ((contDiff_cutoffFun R).continuous.comp continuous_snd)).continuousOn.mul hG_cont
    have hm := aestronglyMeasurable_toL2_of_continuousOn hgn_cont (hgn_mem n)
    have hcomp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : R3) (2 * R)) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn (hG_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
    set B0 := max B 0
    have hbd : ∀ τ ∈ Icc a b, ‖Gn n τ‖ ≤ B0 * ((volume (Metric.closedBall (0 : R3) (2 * R))).toReal) ^ (1 / 2 : ℝ) := fun τ hτ => by
      have hle : eLpNorm (Gn n τ : R3 → ℂ) 2 volume ≤
          ENNReal.ofReal B0 * (volume (Metric.closedBall (0 : R3) (2 * R))) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae (toL2_coeFn (hgn_mem n τ hτ)),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        have h1 : ∫⁻ x : R3, ‖gn n τ x‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (B0 ^ 2) * volume (Metric.closedBall (0 : R3) (2 * R)) := by
          rw [← setLIntegral_const, ← lintegral_indicator measurableSet_closedBall]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : R3) (2 * R)
          · rw [Set.indicator_of_mem hx, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
              Real.rpow_two]
            refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
            dsimp only [gn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
            exact (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)).trans
              ((hB (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _))
          · rw [Set.indicator_of_notMem hx]
            have hgt : 2 * R ≤ ‖x‖ := by
              have : ¬ ‖x‖ ≤ 2 * R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
              linarith
            simp [gn, R, cutoffFun_eq_zero_of_le_norm hR hgt, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine (ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (le_of_eq ?_)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← rpow_natCast B0 2, ← rpow_mul (le_max_right B 0), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, rpow_one]
      rw [Lp.norm_def]
      have hne : ENNReal.ofReal B0 * (volume (Metric.closedBall (0 : R3) (2 * R))) ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
      refine (ENNReal.toReal_mono hne hle).trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right B 0), ENNReal.toReal_rpow]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).mono' hm (ae_restrict_of_forall_mem measurableSet_Icc hbd)
  -- Sequence V n t := ∫ τ in t₁..t, schrodL2 (-τ) (Gn n τ)
  let V : ℕ → ℝ → L2R3 := fun n t => ∫ τ in t₁..t, schrodL2 (-τ) (Gn n τ)
  -- Uniform dual Strichartz bound on V n t and Cauchy bound on V n t - V m t
  have hds_diff : ∀ (m n : ℕ) (t : ℝ), m ≤ n → t ∈ Icc a b →
      ENNReal.ofReal ‖V n t - V m t‖ ≤
        ENNReal.ofReal C_ds *
          (∫⁻ τ in Icc a b, ∫⁻ x : R3, if (m : ℝ) + 1 ≤ ‖x‖ then ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ)) else 0) ^ (7 / 10 : ℝ) := by
    intro m n t hmn ht
    have hsub_u : uIoc t₁ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht)
    have hint_n : IntervalIntegrable (fun τ => schrodL2 (-τ) (Gn n τ)) volume t₁ t :=
      (integrableOn_schrodL2_neg ((hGn_int n).mono_set (Set.uIcc_subset_Icc ht₁ ht))).intervalIntegrable
    have hint_m : IntervalIntegrable (fun τ => schrodL2 (-τ) (Gn m τ)) volume t₁ t :=
      (integrableOn_schrodL2_neg ((hGn_int m).mono_set (Set.uIcc_subset_Icc ht₁ ht))).intervalIntegrable
    have hV_sub : ‖V n t - V m t‖ = ‖∫ τ in uIoc t₁ t, schrodL2 (-τ) (Gn n τ - Gn m τ)‖ := by
      dsimp only [V]
      rw [← intervalIntegral.integral_sub hint_n hint_m]
      have hlin : (fun τ => schrodL2 (-τ) (Gn n τ) - schrodL2 (-τ) (Gn m τ)) =
          fun τ => schrodL2 (-τ) (Gn n τ - Gn m τ) := by funext τ; exact (map_sub (schrodL2 (-τ)) (Gn n τ) (Gn m τ)).symm
      rw [hlin]
      rcases le_total t₁ t with hle | hge
      · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
      · rw [intervalIntegral.integral_of_ge hge, Set.uIoc_of_ge hge, norm_neg]
    rw [hV_sub]
    have hds1 := h_ds (uIoc t₁ t) measurableSet_uIoc (fun τ => Gn n τ - Gn m τ)
      (((hGn_int n).sub (hGn_int m)).mono_set hsub_u)
    rw [show (10 / 3 : ℝ) / (10 / 3 - 1) = 10 / 7 by norm_num,
      show (1 : ℝ) / (10 / 7) = 7 / 10 by norm_num] at hds1
    refine hds1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_ (by norm_num)))
    refine (lintegral_mono_set hsub_u).trans (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => ?_))
    have hae_sub : ((Gn n τ - Gn m τ : L2R3) : R3 → ℂ) =ᵐ[volume]
        fun x => ((cutoffFun ((n : ℝ) + 1) x - cutoffFun ((m : ℝ) + 1) x : ℝ) : ℂ) * G τ x := by
      filter_upwards [Lp.coeFn_sub (Gn n τ) (Gn m τ), toL2_coeFn (hgn_mem n τ hτ), toL2_coeFn (hgn_mem m τ hτ)]
        with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; dsimp only [gn]; push_cast; ring
    have hpow : (L2LrNorm (10 / 7) (Gn n τ - Gn m τ)) ^ (10 / 7 : ℝ) =
        ∫⁻ x : R3, ENNReal.ofReal (‖((cutoffFun ((n : ℝ) + 1) x - cutoffFun ((m : ℝ) + 1) x : ℝ) : ℂ) * G τ x‖ ^ (10 / 7 : ℝ)) := by
      rw [L2LrNorm_eq_of_ae_eq hae_sub]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    rw [hpow]
    refine lintegral_mono fun x => ?_
    by_cases hx : (m : ℝ) + 1 ≤ ‖x‖
    · rw [if_pos hx]
      refine ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hdiff1 : |cutoffFun ((n : ℝ) + 1) x - cutoffFun ((m : ℝ) + 1) x| ≤ 1 := by
        rw [abs_le]
        have h0n := cutoffFun_nonneg ((n : ℝ) + 1) x; have h1n := cutoffFun_le_one ((n : ℝ) + 1) x
        have h0m := cutoffFun_nonneg ((m : ℝ) + 1) x; have h1m := cutoffFun_le_one ((m : ℝ) + 1) x
        exact ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (norm_nonneg _) hdiff1
    · rw [if_neg hx]
      have hlt : ‖x‖ ≤ (m : ℝ) + 1 := le_of_not_ge hx
      have hle_n : ‖x‖ ≤ (n : ℝ) + 1 := hlt.trans (by have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn; linarith)
      rw [cutoffFun_eq_one_of_norm_le (by positivity) hle_n, cutoffFun_eq_one_of_norm_le (by positivity) hlt,
        sub_self, Complex.ofReal_zero, zero_mul, norm_zero, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero]
  have htail_zero : Tendsto (fun m : ℕ =>
      ∫⁻ τ in Icc a b, ∫⁻ x : R3, if (m : ℝ) + 1 ≤ ‖x‖ then ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ)) else 0)
      atTop (𝓝 0) := by
    let μp : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
    have hGm_prod : AEStronglyMeasurable (fun p : ℝ × R3 => ‖G p.1 p.2‖ ^ (10 / 7 : ℝ)) μp := by
      have hc : ContinuousOn (fun p : ℝ × R3 => ‖Function.uncurry G p‖ ^ (10 / 7 : ℝ)) (Icc a b ×ˢ univ) :=
        hG_cont.norm.rpow_const fun _ _ => Or.inr (by norm_num)
      have hm1 : AEStronglyMeasurable (fun p : ℝ × R3 => ‖G p.1 p.2‖ ^ (10 / 7 : ℝ)) (volume.restrict (Icc a b ×ˢ (Set.univ : Set R3))) :=
        hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
      rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at hm1; exact hm1
    have hG_int_prod : Integrable (fun p : ℝ × R3 => ‖G p.1 p.2‖ ^ (10 / 7 : ℝ)) μp := by
      refine ⟨hGm_prod, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity),
        lintegral_prod _ hGm_prod.aemeasurable.ennreal_ofReal]
      exact lt_top_iff_ne_top.mpr hG_int_fin
    have hlim_r : Tendsto (fun m : ℕ => ∫ p : ℝ × R3,
        (if (m : ℝ) + 1 ≤ ‖p.2‖ then ‖G p.1 p.2‖ ^ (10 / 7 : ℝ) else 0) ∂μp) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _p : ℝ × R3, (0 : ℝ) ∂μp := by simp
      conv_rhs => rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun p => ‖G p.1 p.2‖ ^ (10 / 7 : ℝ))
        (fun m => by
          have heq : (fun p : ℝ × R3 => if (m : ℝ) + 1 ≤ ‖p.2‖ then ‖G p.1 p.2‖ ^ (10 / 7 : ℝ) else 0) =
              {p : ℝ × R3 | (m : ℝ) + 1 ≤ ‖p.2‖}.indicator (fun p => ‖G p.1 p.2‖ ^ (10 / 7 : ℝ)) := by
            ext p; simp [Set.indicator]
          rw [heq]
          exact hGm_prod.indicator (measurableSet_le measurable_const continuous_snd.norm.measurable))
        hG_int_prod
        (fun m => Eventually.of_forall fun p => by
          split_ifs
          · rw [Real.norm_of_nonneg (by positivity)]
          · rw [norm_zero]; positivity)
        (Eventually.of_forall fun p => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖p.2‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
          have hlt : ‖p.2‖ < (m : ℝ) + 1 := by
            have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          dsimp only; rw [if_neg (not_le.mpr hlt)])
    have hlim_e := (ENNReal.continuous_ofReal.tendsto 0).comp hlim_r
    rw [ENNReal.ofReal_zero] at hlim_e
    refine hlim_e.congr fun m => ?_
    dsimp only [Function.comp_apply]
    have hm_int : Integrable (fun p : ℝ × R3 => if (m : ℝ) + 1 ≤ ‖p.2‖ then ‖G p.1 p.2‖ ^ (10 / 7 : ℝ) else 0) μp := by
      refine hG_int_prod.mono' ?_ (Eventually.of_forall fun p => by
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity)
      have heq : (fun p : ℝ × R3 => if (m : ℝ) + 1 ≤ ‖p.2‖ then ‖G p.1 p.2‖ ^ (10 / 7 : ℝ) else 0) =
          {p : ℝ × R3 | (m : ℝ) + 1 ≤ ‖p.2‖}.indicator (fun p => ‖G p.1 p.2‖ ^ (10 / 7 : ℝ)) := by
        ext p; simp [Set.indicator]
      rw [heq]
      exact hGm_prod.indicator (measurableSet_le measurable_const continuous_snd.norm.measurable)
    rw [ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall fun p => by dsimp only; split_ifs <;> positivity),
      lintegral_prod _ hm_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    refine lintegral_congr fun τ => lintegral_congr fun x => ?_
    split_ifs <;> simp
  -- Each t ∈ Icc a b has a Cauchy sequence V · t → D0 t in L2R3
  have hV_cauchy : ∀ t ∈ Icc a b, CauchySeq (fun n => V n t) := by
    intro t ht
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim_rpow : Tendsto (fun m : ℕ => ENNReal.ofReal C_ds *
        (∫⁻ τ in Icc a b, ∫⁻ x : R3, if (m : ℝ) + 1 ≤ ‖x‖ then ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ)) else 0) ^ (7 / 10 : ℝ))
        atTop (𝓝 0) := by
      have h1 := ((ENNReal.continuous_rpow_const (y := (7 / 10 : ℝ))).tendsto 0).comp htail_zero
      rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 7 / 10)] at h1
      simpa using (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top))
    have hev := (ENNReal.tendsto_nhds_zero.mp hlim_rpow) (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := (hds_diff N n t hn ht).trans (hN N le_rfl)
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε / 2)).mp h1
    linarith
  -- Choose limit D0 t for each t ∈ Icc a b, and define D t := schrodL2 t (D0 t)
  choose D0 hD0 using fun t : {t : ℝ // t ∈ Icc a b} => cauchySeq_tendsto_of_complete (hV_cauchy t.1 t.2)
  let D : ℝ → L2R3 := fun t => if ht : t ∈ Icc a b then schrodL2 t (D0 ⟨t, ht⟩) else 0
  have hD_lim : ∀ t (ht : t ∈ Icc a b), Tendsto (fun n => schrodL2 t (V n t)) atTop (𝓝 (D t)) := fun t ht => by
    simp only [D, dif_pos ht]
    exact ((schrodL2 t).continuous.tendsto _).comp (hD0 ⟨t, ht⟩)
  -- (1) Uniform L^2 norm bound ‖D t‖ ≤ C_ds * MG
  have hD_L2 : ∀ t ∈ Icc a b, ENNReal.ofReal ‖D t‖ ≤ ENNReal.ofReal C_ds * MG := by
    intro t ht
    have hVn_bd : ∀ n : ℕ, ENNReal.ofReal ‖schrodL2 t (V n t)‖ ≤ ENNReal.ofReal C_ds * MG := fun n => by
      rw [(schrodL2 t).norm_map]
      have hsub_u : uIoc t₁ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht)
      have hV_eq : ‖V n t‖ = ‖∫ τ in uIoc t₁ t, schrodL2 (-τ) (Gn n τ)‖ := by
        dsimp only [V]
        rcases le_total t₁ t with hle | hge
        · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
        · rw [intervalIntegral.integral_of_ge hge, Set.uIoc_of_ge hge, norm_neg]
      rw [hV_eq]
      have hds1 := h_ds (uIoc t₁ t) measurableSet_uIoc (Gn n) ((hGn_int n).mono_set hsub_u)
      rw [show (10 / 3 : ℝ) / (10 / 3 - 1) = 10 / 7 by norm_num,
        show (1 : ℝ) / (10 / 7) = 7 / 10 by norm_num] at hds1
      refine hds1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ((lintegral_mono_set hsub_u).trans
        (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => ?_))) (by norm_num)))
      rw [L2LrNorm_eq_of_ae_eq (toL2_coeFn (hgn_mem n τ hτ))]
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
      dsimp only [gn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)
    have hlim_n : Tendsto (fun n => ENNReal.ofReal ‖schrodL2 t (V n t)‖) atTop (𝓝 (ENNReal.ofReal ‖D t‖)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hD_lim t ht).norm)
    exact le_of_tendsto hlim_n (Eventually.of_forall hVn_bd)
  -- (2) Retarded Strichartz (8, 12/5) bound on D via Fatou!
  have hD_ret : (∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (D t)) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤ ENNReal.ofReal C_ret * MG := by
    have hpt_fatou : ∀ t ∈ Icc a b, (L2LrNorm (12 / 5) (D t)) ^ (8 : ℝ) ≤
        liminf (fun n : ℕ => (L2LrNorm (12 / 5) (schrodL2 t (V n t))) ^ (8 : ℝ)) atTop := fun t ht => by
      have h1 := L2LrNorm_le_liminf (by norm_num : (0 : ℝ) < 12 / 5) (hD_lim t ht)
      refine (ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      have hc1 : c ^ (1 / 8 : ℝ) < liminf (fun n : ℕ => L2LrNorm (12 / 5) (schrodL2 t (V n t))) atTop := by
        have := ENNReal.rpow_lt_rpow hc (by norm_num : (0 : ℝ) < 1 / 8)
        rwa [← ENNReal.rpow_mul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, ENNReal.rpow_one] at this
      have hev : ∀ᶠ n : ℕ in atTop, c ^ (1 / 8 : ℝ) < L2LrNorm (12 / 5) (schrodL2 t (V n t)) :=
        eventually_lt_of_lt_liminf hc1 ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
      refine le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ (hev.mono fun n hn => ?_)
      have h8 := ENNReal.rpow_le_rpow hn.le (by norm_num : (0 : ℝ) ≤ 8)
      rwa [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one] at h8
    have hVn_ret : ∀ n : ℕ, ∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (schrodL2 t (V n t))) ^ (8 : ℝ) ≤
        (ENNReal.ofReal C_ret * MG) ^ (8 : ℝ) := fun n => by
      have hr1 := h_ret a b t₁ hab ht₁ (Gn n) (hGn_int n)
      rw [show (10 / 3 : ℝ) / (10 / 3 - 1) = 10 / 7 by norm_num,
        show (1 : ℝ) / (10 / 7) = 7 / 10 by norm_num] at hr1
      have hr2 : (∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (schrodL2 t (V n t))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
          ENNReal.ofReal C_ret * MG := hr1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => by
          rw [L2LrNorm_eq_of_ae_eq (toL2_coeFn (hgn_mem n τ hτ))]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
          dsimp only [gn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _))) (by norm_num)))
      have hp := ENNReal.rpow_le_rpow hr2 (by norm_num : (0 : ℝ) ≤ 8)
      rwa [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one] at hp
    have hVn_m : ∀ n : ℕ, AEMeasurable (fun t : ℝ => (L2LrNorm (12 / 5) (schrodL2 t (V n t))) ^ (8 : ℝ))
        (volume.restrict (Icc a b)) := fun n => by
      have hi : IntegrableOn (fun τ => schrodL2 (-τ) (Gn n τ)) (Icc a b) volume := integrableOn_schrodL2_neg (hGn_int n)
      have hVc : ContinuousOn (fun t : ℝ => V n t) (Icc a b) := by
        dsimp only [V]
        let f0 : ℝ → L2R3 := (Icc a b).indicator (fun τ => schrodL2 (-τ) (Gn n τ))
        have hf0 : Integrable f0 volume := (integrable_indicator_iff measurableSet_Icc).mpr hi
        have hcont0 : Continuous (fun t : ℝ => ∫ τ in t₁..t, f0 τ) :=
          intervalIntegral.continuous_primitive (fun x y => hf0.intervalIntegrable) t₁
        refine hcont0.continuousOn.congr fun t ht => ?_
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        dsimp only [f0]
        exact (Set.indicator_of_mem (Set.uIcc_subset_Icc ht₁ ht hτ) (fun τ => schrodL2 (-τ) (Gn n τ))).symm
      have hsc : ContinuousOn (fun t : ℝ => schrodL2 t (V n t)) (Icc a b) :=
        continuousOn_schrodL2_comp hVc
      have hsm : AEStronglyMeasurable (fun t : ℝ => schrodL2 t (V n t)) (volume.restrict (Icc a b)) :=
        hsc.aestronglyMeasurable measurableSet_Icc
      refine ((measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 12 / 5) hsm.stronglyMeasurable_mk).pow_const (8 : ℝ)).aemeasurable.congr ?_
      exact hsm.ae_eq_mk.symm.mono fun s hs => by dsimp only at hs ⊢; rw [hs]
    have h8 : ∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (D t)) ^ (8 : ℝ) ≤ (ENNReal.ofReal C_ret * MG) ^ (8 : ℝ) := by
      calc ∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (D t)) ^ (8 : ℝ)
          ≤ ∫⁻ t in Icc a b, liminf (fun n : ℕ => (L2LrNorm (12 / 5) (schrodL2 t (V n t))) ^ (8 : ℝ)) atTop :=
            setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt_fatou)
        _ ≤ liminf (fun n : ℕ => ∫⁻ t in Icc a b, (L2LrNorm (12 / 5) (schrodL2 t (V n t))) ^ (8 : ℝ)) atTop :=
            lintegral_liminf_le' hVn_m
        _ ≤ (ENNReal.ofReal C_ret * MG) ^ (8 : ℝ) :=
            liminf_le_of_le ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
              (fun b hb => by obtain ⟨n, hn⟩ := hb.exists; exact le_trans hn (hVn_ret n))
    have hp := ENNReal.rpow_le_rpow h8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← ENNReal.rpow_mul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, ENNReal.rpow_one] at hp
  -- (2b) Retarded Strichartz (10/3, 10/3) bound on D via Fatou!
  have hD_ret10 : (∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (D t)) ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) ≤ ENNReal.ofReal C_ret10 * MG := by
    have hpt_fatou : ∀ t ∈ Icc a b, (L2LrNorm (10 / 3) (D t)) ^ (10 / 3 : ℝ) ≤
        liminf (fun n : ℕ => (L2LrNorm (10 / 3) (schrodL2 t (V n t))) ^ (10 / 3 : ℝ)) atTop := fun t ht => by
      have h1 := L2LrNorm_le_liminf (by norm_num : (0 : ℝ) < 10 / 3) (hD_lim t ht)
      refine (ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 10 / 3)).trans ?_
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      have hc1 : c ^ (3 / 10 : ℝ) < liminf (fun n : ℕ => L2LrNorm (10 / 3) (schrodL2 t (V n t))) atTop := by
        have := ENNReal.rpow_lt_rpow hc (by norm_num : (0 : ℝ) < 3 / 10)
        rwa [← ENNReal.rpow_mul, show (10 / 3 : ℝ) * (3 / 10) = 1 by norm_num, ENNReal.rpow_one] at this
      have hev : ∀ᶠ n : ℕ in atTop, c ^ (3 / 10 : ℝ) < L2LrNorm (10 / 3) (schrodL2 t (V n t)) :=
        eventually_lt_of_lt_liminf hc1 ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
      refine le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ (hev.mono fun n hn => ?_)
      have h10 := ENNReal.rpow_le_rpow hn.le (by norm_num : (0 : ℝ) ≤ 10 / 3)
      rwa [← ENNReal.rpow_mul, show (3 / 10 : ℝ) * (10 / 3) = 1 by norm_num, ENNReal.rpow_one] at h10
    have hVn_ret : ∀ n : ℕ, ∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (schrodL2 t (V n t))) ^ (10 / 3 : ℝ) ≤
        (ENNReal.ofReal C_ret10 * MG) ^ (10 / 3 : ℝ) := fun n => by
      have hr1 := h_ret10 a b t₁ hab ht₁ (Gn n) (hGn_int n)
      rw [show (1 : ℝ) / (10 / 3) = 3 / 10 by norm_num,
        show (10 / 3 : ℝ) / (10 / 3 - 1) = 10 / 7 by norm_num,
        show (1 : ℝ) / (10 / 7) = 7 / 10 by norm_num] at hr1
      have hr2 : (∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (schrodL2 t (V n t))) ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) ≤
          ENNReal.ofReal C_ret10 * MG := hr1.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => by
          rw [L2LrNorm_eq_of_ae_eq (toL2_coeFn (hgn_mem n τ hτ))]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
          refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) ?_ (by norm_num))
          dsimp only [gn]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _))) (by norm_num)))
      have hp := ENNReal.rpow_le_rpow hr2 (by norm_num : (0 : ℝ) ≤ 10 / 3)
      rwa [← ENNReal.rpow_mul, show (3 / 10 : ℝ) * (10 / 3) = 1 by norm_num, ENNReal.rpow_one] at hp
    have hVn_m : ∀ n : ℕ, AEMeasurable (fun t : ℝ => (L2LrNorm (10 / 3) (schrodL2 t (V n t))) ^ (10 / 3 : ℝ))
        (volume.restrict (Icc a b)) := fun n => by
      have hi : IntegrableOn (fun τ => schrodL2 (-τ) (Gn n τ)) (Icc a b) volume := integrableOn_schrodL2_neg (hGn_int n)
      have hVc : ContinuousOn (fun t : ℝ => V n t) (Icc a b) := by
        dsimp only [V]
        let f0 : ℝ → L2R3 := (Icc a b).indicator (fun τ => schrodL2 (-τ) (Gn n τ))
        have hf0 : Integrable f0 volume := (integrable_indicator_iff measurableSet_Icc).mpr hi
        have hcont0 : Continuous (fun t : ℝ => ∫ τ in t₁..t, f0 τ) :=
          intervalIntegral.continuous_primitive (fun x y => hf0.intervalIntegrable) t₁
        refine hcont0.continuousOn.congr fun t ht => ?_
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        dsimp only [f0]
        exact (Set.indicator_of_mem (Set.uIcc_subset_Icc ht₁ ht hτ) (fun τ => schrodL2 (-τ) (Gn n τ))).symm
      have hsc : ContinuousOn (fun t : ℝ => schrodL2 t (V n t)) (Icc a b) :=
        continuousOn_schrodL2_comp hVc
      have hsm : AEStronglyMeasurable (fun t : ℝ => schrodL2 t (V n t)) (volume.restrict (Icc a b)) :=
        hsc.aestronglyMeasurable measurableSet_Icc
      refine ((measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 10 / 3) hsm.stronglyMeasurable_mk).pow_const (10 / 3 : ℝ)).aemeasurable.congr ?_
      exact hsm.ae_eq_mk.symm.mono fun s hs => by dsimp only at hs ⊢; rw [hs]
    have h10 : ∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (D t)) ^ (10 / 3 : ℝ) ≤ (ENNReal.ofReal C_ret10 * MG) ^ (10 / 3 : ℝ) := by
      calc ∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (D t)) ^ (10 / 3 : ℝ)
          ≤ ∫⁻ t in Icc a b, liminf (fun n : ℕ => (L2LrNorm (10 / 3) (schrodL2 t (V n t))) ^ (10 / 3 : ℝ)) atTop :=
            setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt_fatou)
        _ ≤ liminf (fun n : ℕ => ∫⁻ t in Icc a b, (L2LrNorm (10 / 3) (schrodL2 t (V n t))) ^ (10 / 3 : ℝ)) atTop :=
            lintegral_liminf_le' hVn_m
        _ ≤ (ENNReal.ofReal C_ret10 * MG) ^ (10 / 3 : ℝ) :=
            liminf_le_of_le ⟨0, eventually_map.mpr (Eventually.of_forall fun _ => zero_le)⟩
              (fun b hb => by obtain ⟨n, hn⟩ := hb.exists; exact le_trans hn (hVn_ret n))
    have hp := ENNReal.rpow_le_rpow h10 (by norm_num : (0 : ℝ) ≤ 3 / 10)
    rwa [← ENNReal.rpow_mul, show (10 / 3 : ℝ) * (3 / 10) = 1 by norm_num, ENNReal.rpow_one] at hp
  -- (3) Homogeneous Strichartz (8, 12/5) bound on schrodL2 (t - t₂) (D t₂)
  have hD_hom : ∀ l > (0 : ℝ), ∀ t₂ ∈ Icc a b,
      (∫⁻ t in Icc (-l) l, (L2LrNorm (12 / 5) (schrodL2 (t - t₂) (D t₂))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal (C_hom0 * C_ds) * MG := fun l hl t₂ ht₂ => by
    have heq : (fun t : ℝ => schrodL2 (t - t₂) (D t₂)) = fun t => schrodL2 t (schrodL2 (-t₂) (D t₂)) := by
      ext t; rw [schrodL2_comp, sub_eq_add_neg]
    have heq' : (∫⁻ t in Icc (-l) l, (L2LrNorm (12 / 5) (schrodL2 (t - t₂) (D t₂))) ^ (8 : ℝ)) = ∫⁻ t in Icc (-l) l, (L2LrNorm (12 / 5) (schrodL2 t (schrodL2 (-t₂) (D t₂)))) ^ (8 : ℝ) := lintegral_congr fun t => by rw [schrodL2_comp, sub_eq_add_neg]
    rw [heq']
    refine (h_hom l hl (schrodL2 (-t₂) (D t₂))).trans ?_
    rw [(schrodL2 (-t₂)).norm_map, ENNReal.ofReal_mul hChom0_pos.le, mul_assoc]
    exact mul_le_mul' le_rfl (hD_L2 t₂ ht₂)
  -- (4) Weak pairing identity for every ψ : S, v : R3, t ∈ Icc a b
  have hD_weak : ∀ (ψ : SchwartzMap R3 ℂ) (v : R3) (t : ℝ), t ∈ Icc a b →
      inner ℂ (ψ.toLp 2 volume) (translateL2 v (D t)) =
        ∫ τ in t₁..t, ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G τ (x + v) := by
    intro ψ v t ht
    -- Limit 1: inner ℂ ψ (translateL2 v (schrodL2 t (V n t))) → inner ℂ ψ (translateL2 v (D t))
    have hlim1 : Tendsto (fun n : ℕ => inner ℂ (ψ.toLp 2 volume) (translateL2 v (schrodL2 t (V n t))))
        atTop (𝓝 (inner ℂ (ψ.toLp 2 volume) (translateL2 v (D t)))) :=
      ((innerSL ℂ (ψ.toLp 2 volume)).continuous.comp (translateL2 v).continuous).continuousAt.tendsto.comp (hD_lim t ht)
    -- Rewrite each term n as ∫ τ in t₁..t, ∫ x, conj(schrodSchwartz ψ (τ - t) x) * (cutoffFun (n+1) (x + v)) * G τ (x + v)
    have hterm_eq : ∀ n : ℕ, inner ℂ (ψ.toLp 2 volume) (translateL2 v (schrodL2 t (V n t))) =
        ∫ τ in t₁..t, ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
          (((cutoffFun ((n : ℝ) + 1) (x + v) : ℝ) : ℂ) * G τ (x + v)) := fun n => by
      rw [translateL2_comm_schrodL2 v t (V n t)]
      have hsub_u : uIoc t₁ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht)
      have hint_V : IntervalIntegrable (fun τ => schrodL2 (-τ) (Gn n τ)) volume t₁ t :=
        (integrableOn_schrodL2_neg ((hGn_int n).mono_set (Set.uIcc_subset_Icc ht₁ ht))).intervalIntegrable
      have hcomm_tr : translateL2 v (V n t) = ∫ τ in t₁..t, translateL2 v (schrodL2 (-τ) (Gn n τ)) := by
        dsimp only [V]
        exact ((translateL2 v).toContinuousLinearMap.intervalIntegral_comp_comm hint_V).symm
      rw [show inner ℂ (ψ.toLp 2 volume) (schrodL2 t (translateL2 v (V n t))) = inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (translateL2 v (V n t)) by rw [inner_schrodL2, neg_neg], hcomm_tr]
      have hint_tr : IntervalIntegrable (fun τ => translateL2 v (schrodL2 (-τ) (Gn n τ))) volume t₁ t :=
        IntegrableOn.intervalIntegrable ((translateL2 v).toContinuousLinearMap.integrable_comp
          (integrableOn_schrodL2_neg ((hGn_int n).mono_set (Set.uIcc_subset_Icc ht₁ ht))))
      rw [show inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (∫ τ in t₁..t, translateL2 v (schrodL2 (-τ) (Gn n τ))) =
          (innerSL ℂ (schrodL2 (-t) (ψ.toLp 2 volume))) _ from rfl,
        ← (innerSL ℂ (schrodL2 (-t) (ψ.toLp 2 volume))).intervalIntegral_comp_comm hint_tr]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτ_icc : τ ∈ Icc a b := Set.uIcc_subset_Icc ht₁ ht hτ
      change inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (translateL2 v (schrodL2 (-τ) (Gn n τ))) = _
      rw [translateL2_comm_schrodL2 v (-τ), show inner ℂ (schrodL2 (-t) (ψ.toLp 2 volume)) (schrodL2 (-τ) (translateL2 v (Gn n τ))) = inner ℂ (schrodL2 τ (schrodL2 (-t) (ψ.toLp 2 volume))) (translateL2 v (Gn n τ)) by rw [← inner_schrodL2], schrodL2_comp, ← sub_eq_add_neg, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [schrodSchwartz_ae_eq ψ (τ - t),
        translateL2_ae_eq_of_ae_eq v (toL2_coeFn (hgn_mem n τ hτ_icc))] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, mul_comm]
    -- Limit 2: DCT on uIoc t₁ t × ℝ^3 using Φ ∈ L^{10/3} (by h_h10!) and G ∈ L^{10/7}!
    have hlim2 : Tendsto (fun n : ℕ => ∫ τ in t₁..t, ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
          (((cutoffFun ((n : ℝ) + 1) (x + v) : ℝ) : ℂ) * G τ (x + v)))
        atTop (𝓝 (∫ τ in t₁..t, ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * G τ (x + v))) := by
      -- Prove (τ, x) ↦ ‖schrodSchwartz ψ (τ - t) x‖ * ‖G τ (x + v)‖ is integrable on Icc a b × ℝ^3 via Hölder (10/3, 10/7)!
      set T0 : ℝ := max |a - t| |b - t| + 1
      have hT0 : 0 < T0 := by dsimp only [T0]; positivity
      have hΦ_L103 : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ)) ≠ ⊤ := by
        have h1 := h_h10 T0 hT0 (ψ.toLp 2 volume)
        have h2 : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ)) ≤
            ∫⁻ σ in Icc (-T0) T0, (L2LrNorm (10 / 3) (schrodL2 σ (ψ.toLp 2 volume))) ^ (10 / 3 : ℝ) := by
          have hsub : Icc (a - t) (b - t) ⊆ Icc (-T0) T0 := fun σ hσ => by
            dsimp only [T0]
            have h1' : -(max |a - t| |b - t|) ≤ a - t := by
              have := le_max_left |a - t| |b - t|; linarith [neg_abs_le (a - t)]
            have h2' : b - t ≤ max |a - t| |b - t| := (le_abs_self _).trans (le_max_right _ _)
            exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
          have hsh : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ)) =
              ∫⁻ σ in Icc (a - t) (b - t), ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ σ x‖ ^ (10 / 3 : ℝ)) := by
            rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
              ← lintegral_add_right_eq_self _ t]
            refine lintegral_congr fun σ => ?_
            by_cases hσ : σ ∈ Icc (a - t) (b - t)
            · have hσt : σ + t ∈ Icc a b := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
              rw [Set.indicator_of_mem hσt, Set.indicator_of_mem hσ, add_sub_cancel_right]
            · have hσt : σ + t ∉ Icc a b := fun h => hσ ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [Set.indicator_of_notMem hσt, Set.indicator_of_notMem hσ]
          rw [hsh]
          refine (setLIntegral_congr_fun measurableSet_Icc fun σ _ => ?_).le.trans (lintegral_mono_set hsub)
          rw [L2LrNorm_eq_of_ae_eq (schrodSchwartz_ae_eq ψ σ)]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
        have hp := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 10 / 3)
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one] at hp
        exact (lt_of_le_of_lt (h2.trans hp) (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))).ne
      let μp : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
      have hdom_m : AEStronglyMeasurable (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G p.1 (p.2 + v)‖) μp := by
        have hφc : Continuous (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖) :=
          ((continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm
        have hGc : ContinuousOn (fun p : ℝ × R3 => ‖G p.1 (p.2 + v)‖) (Icc a b ×ˢ univ) :=
          (hG_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
            (fun p hp => ⟨hp.1, Set.mem_univ _⟩)).norm
        have h1 : AEStronglyMeasurable (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G p.1 (p.2 + v)‖)
            (volume.restrict (Icc a b ×ˢ (Set.univ : Set R3))) :=
          (hφc.continuousOn.mul hGc).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
        rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at h1; exact h1
      have hdom_int : Integrable (fun p : ℝ × R3 => ‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G p.1 (p.2 + v)‖) μp := by
        refine ⟨hdom_m, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => by positivity)]
        have hconj : ((10 / 3 : ℝ)).HolderConjugate (10 / 7 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
        have hφ_am : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖schrodSchwartz ψ (p.1 - t) p.2‖) μp :=
          ((continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).norm.measurable.ennreal_ofReal.aemeasurable
        have hG_am : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖G p.1 (p.2 + v)‖) μp := by
          have hc : ContinuousOn (fun p : ℝ × R3 => ‖G p.1 (p.2 + v)‖) (Icc a b ×ˢ univ) :=
            (hG_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
              (fun p hp => ⟨hp.1, Set.mem_univ _⟩)).norm
          have h1 : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal ‖G p.1 (p.2 + v)‖) (volume.restrict (Icc a b ×ˢ (Set.univ : Set R3))) :=
            (hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)).aemeasurable.ennreal_ofReal
          rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at h1; exact h1
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μp hconj hφ_am hG_am
        have hle : ∫⁻ p : ℝ × R3, ENNReal.ofReal (‖schrodSchwartz ψ (p.1 - t) p.2‖ * ‖G p.1 (p.2 + v)‖) ∂μp ≤
            (∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖schrodSchwartz ψ (p.1 - t) p.2‖) ^ (10 / 3 : ℝ) ∂μp) ^ (1 / (10 / 3 : ℝ)) *
            (∫⁻ p : ℝ × R3, (ENNReal.ofReal ‖G p.1 (p.2 + v)‖) ^ (10 / 7 : ℝ) ∂μp) ^ (1 / (10 / 7 : ℝ)) := by
          refine (lintegral_mono fun p => ?_).trans hh
          simp only [Pi.mul_apply, ENNReal.ofReal_mul (norm_nonneg _), le_rfl]
        refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ ?_)
        · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
          rw [lintegral_prod _ (hφ_am.pow_const _)]
          have heq : ∫⁻ τ in Icc a b, ∫⁻ x : R3, (ENNReal.ofReal ‖schrodSchwartz ψ (τ - t) x‖) ^ (10 / 3 : ℝ) =
              ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz ψ (τ - t) x‖ ^ (10 / 3 : ℝ)) :=
            lintegral_congr fun τ => lintegral_congr fun x =>
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
          rwa [heq]
        · refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
          rw [lintegral_prod _ (hG_am.pow_const _)]
          have heq : ∫⁻ τ in Icc a b, ∫⁻ x : R3, (ENNReal.ofReal ‖G τ (x + v)‖) ^ (10 / 7 : ℝ) =
              ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ)) := by
            refine lintegral_congr fun τ => ?_
            have h1 : (fun x : R3 => (ENNReal.ofReal ‖G τ (x + v)‖) ^ (10 / 7 : ℝ)) =
                fun x => ENNReal.ofReal (‖G τ (x + v)‖ ^ (10 / 7 : ℝ)) := by
              ext x; exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
            rw [h1]; exact lintegral_add_right_eq_self (fun x => ENNReal.ofReal (‖G τ x‖ ^ (10 / 7 : ℝ))) v
          rwa [heq]
      -- Now apply DCT in τ (using τ ↦ ∫ x, ‖Φ τ x‖ * ‖G τ (x + v)‖ ∈ L^1(Icc a b)!)
      have hdom_τ : IntegrableOn (fun τ : ℝ => ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖G τ (x + v)‖) (Icc a b) volume :=
        hdom_int.integral_prod_left
      have hdom_x : ∀ᵐ τ ∂(volume.restrict (Icc a b)),
          Integrable (fun x : R3 => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G τ (x + v)‖) volume :=
        hdom_int.prod_right_ae
      have hsub_u : uIoc t₁ t ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht)
      have hdom_x' : ∀ᵐ τ ∂volume, τ ∈ uIoc t₁ t →
          Integrable (fun x : R3 => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G τ (x + v)‖) volume :=
        (ae_restrict_iff' measurableSet_uIoc).mp (ae_restrict_of_ae_restrict_of_subset hsub_u hdom_x)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun τ => ∫ x : R3, ‖schrodSchwartz ψ (τ - t) x‖ * ‖G τ (x + v)‖)
        (Eventually.of_forall fun n => by
          have hc : ContinuousOn (fun τ : ℝ => ∫ x : R3, starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
              (((cutoffFun ((n : ℝ) + 1) (x + v) : ℝ) : ℂ) * G τ (x + v))) (Icc a b) := by
            have hR : (0 : ℝ) < (n : ℝ) + 1 + ‖v‖ := by positivity
            have hφ : Continuous (fun p : ℝ × R3 => schrodSchwartz ψ (p.1 - t) p.2) :=
              (continuous_schrodSchwartz ψ).comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)
            have hGc : ContinuousOn (fun p : ℝ × R3 => G p.1 (p.2 + v)) (Icc a b ×ˢ univ) :=
              hG_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
                (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
            refine continuousOn_integral_compactSupp hR
              (H := fun τ x => starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
                (((cutoffFun ((n : ℝ) + 1) (x + v) : ℝ) : ℂ) * G τ (x + v))) ?_ ?_
            · exact (Complex.continuous_conj.comp hφ).continuousOn.mul
                ((Complex.continuous_ofReal.comp ((contDiff_cutoffFun ((n : ℝ) + 1)).continuous.comp
                  (continuous_snd.add continuous_const))).continuousOn.mul hGc)
            · intro τ _ x hx
              have hle : 2 * ((n : ℝ) + 1) ≤ ‖x + v‖ := by
                have := norm_add_le (x + v) (-v); rw [add_neg_cancel_right, norm_neg] at this; linarith [norm_nonneg v]
              rw [cutoffFun_eq_zero_of_le_norm (by positivity) hle, Complex.ofReal_zero, zero_mul, mul_zero]
          exact (hc.mono hsub_u).aestronglyMeasurable measurableSet_uIoc)
        (Eventually.of_forall fun n => hdom_x'.mono fun τ hτ hmem => by
          have hτ_x := hτ hmem
          refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hτ_x
            (Eventually.of_forall fun x => ?_))
          change ‖starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) * (((cutoffFun ((n : ℝ) + 1) (x + v) : ℝ) : ℂ) * G τ (x + v))‖ ≤ _
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
        (hdom_τ.mono_set (Set.uIcc_subset_Icc ht₁ ht)).intervalIntegrable
        (hdom_x'.mono fun τ hτ hmem => by
          have hτ_icc : τ ∈ Icc a b := hsub_u hmem
          have hτ_x := hτ hmem
          have hGc_τ : Continuous (fun x : R3 => G τ (x + v)) := by
            have h1 : ContinuousOn (fun x : R3 => Function.uncurry G (τ, x + v)) Set.univ :=
              hG_cont.comp (continuous_const.prodMk (continuous_id.add continuous_const)).continuousOn
                (fun x _ => ⟨hτ_icc, Set.mem_univ _⟩)
            simpa [continuousOn_univ] using h1
          refine tendsto_integral_of_dominated_convergence (fun x => ‖schrodSchwartz ψ (τ - t) x‖ * ‖G τ (x + v)‖)
            (fun n => show AEStronglyMeasurable (fun x : R3 => starRingEnd ℂ (schrodSchwartz ψ (τ - t) x) *
                (((cutoffFun ((n : ℝ) + 1) (x + v) : ℝ) : ℂ) * G τ (x + v))) volume from
              ((Complex.continuous_conj.comp (continuous_schrodSchwartz_x ψ (τ - t))).mul
                ((Complex.continuous_ofReal.comp ((contDiff_cutoffFun ((n : ℝ) + 1)).continuous.comp
                  (continuous_id.add continuous_const))).mul hGc_τ)).aestronglyMeasurable)
            hτ_x
            (fun n => Eventually.of_forall fun x => by
              rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (cutoffFun_nonneg _ _)]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)) (norm_nonneg _))
            (Eventually.of_forall fun x => by
              obtain ⟨N, hN⟩ := exists_nat_ge ‖x + v‖
              refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
              have hle : ‖x + v‖ ≤ (n : ℝ) + 1 := by
                have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
                linarith
              dsimp only; rw [cutoffFun_eq_one_of_norm_le (by positivity) hle, Complex.ofReal_one, one_mul]))
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hterm_eq n).symm)
  have hD_sm : AEStronglyMeasurable D (volume.restrict (Icc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (ae_restrict_of_forall_mem measurableSet_Icc hD_lim)
    have hi : IntegrableOn (fun τ => schrodL2 (-τ) (Gn n τ)) (Icc a b) volume := integrableOn_schrodL2_neg (hGn_int n)
    let f0 : ℝ → L2R3 := (Icc a b).indicator (fun τ => schrodL2 (-τ) (Gn n τ))
    have hf0 : Integrable f0 volume := (integrable_indicator_iff measurableSet_Icc).mpr hi
    have hVc : ContinuousOn (fun t : ℝ => V n t) (Icc a b) := by
      refine (intervalIntegral.continuous_primitive (fun x y => hf0.intervalIntegrable) t₁).continuousOn.congr fun t ht => ?_
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      dsimp only [f0]; exact (Set.indicator_of_mem (Set.uIcc_subset_Icc ht₁ ht hτ) (fun τ => schrodL2 (-τ) (Gn n τ))).symm
    exact (continuousOn_schrodL2_comp hVc).aestronglyMeasurable measurableSet_Icc
  exact ⟨D, hD_sm, hD_L2, hD_ret, hD_ret10, hD_hom, hD_weak⟩

end ShortTimePart2Min


end DuhamelGradForH2Proof

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H4_R4_H2_R1_H2_R1.H1 := by
  open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
    DuhamelGradForH2Proof in
  open scoped ENNReal ContDiff InnerProductSpace Laplacian Topology in
  obtain ⟨C_h10, hCh10_pos, h_h10⟩ := homogeneous_strichartz (q := 10 / 3) (r := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C_ds, C_ret, C_ret10, _C_hom, hCds_pos, hCret_pos, hCret10_pos, _hChom_pos, hgrad⟩ :=
    grad_duhamel_construct
  set C_out : ℝ := max (max C_h10 C_ds) (max C_ret C_ret10)
  have hCout : 0 < C_out := lt_of_lt_of_le hCh10_pos ((le_max_left _ _).trans (le_max_left _ _))
  have hU_eq : ∀ (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3),
      fourierInv (fun ξ => exp ((-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (ψ : R3 → ℂ) ξ) x =
        schrodSchwartz ψ τ x := fun ψ τ x => by
    rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [schrodMult]; rw [SchwartzMap.fourier_coe]
  refine ⟨C_out, hCout, ?_, ?_⟩
  · intro T hT ψ
    have h1 := h_h10 T hT (ψ.toLp 2 volume)
    have hlhs : (∫⁻ t in Icc (-T) T, ∫⁻ x : R3, ENNReal.ofReal (‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (ψ : R3 → ℂ) ξ) x‖ ^ (10 / 3 : ℝ))) ^ (3 / 10 : ℝ) =
        (∫⁻ t in Icc (-T) T, (L2LrNorm (10 / 3) (schrodL2 t (ψ.toLp 2 volume))) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) := by
      rw [show (1 : ℝ) / (10 / 3) = 3 / 10 by norm_num]
      congr 1; refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [L2LrNorm_eq_of_ae_eq (schrodSchwartz_ae_eq ψ t), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
      exact lintegral_congr fun x => by rw [hU_eq ψ t x]
    have hrhs : ENNReal.ofReal ‖ψ.toLp 2 volume‖ = (∫⁻ x : R3, ENNReal.ofReal (‖ψ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
      have h2 : eLpNorm (ψ.toLp 2 volume : R3 → ℂ) 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖ψ x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp ψ 2 volume),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), h2]
    rw [hlhs, ← hrhs]
    exact h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _))) le_rfl)
  · intro a b t₁ hab ht₁ G hG_cont
    dsimp only
    intro hMG_fin
    obtain ⟨D₀, hD0_sm, hD0_L2, hD0_ret, hD0_ret10, _hD0_hom, hD0_weak⟩ :=
      hgrad a b t₁ hab ht₁ G hG_cont hMG_fin
    let D : ℝ → R3 → ℂ := fun t => (Lp.memLp (D₀ t)).aestronglyMeasurable.mk (D₀ t)
    have hD_ae : ∀ t, (D₀ t : R3 → ℂ) =ᵐ[volume] D t := fun t => (Lp.memLp (D₀ t)).aestronglyMeasurable.ae_eq_mk
    have hD_L2_eq : ∀ t, (∫⁻ x : R3, ENNReal.ofReal (‖D t x‖ ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖D₀ t‖ := fun t => by
      have h2 : eLpNorm (D₀ t : R3 → ℂ) 2 volume = (∫⁻ x : R3, ENNReal.ofReal (‖D t x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae (hD_ae t), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), h2]
    have hD_12_eq : ∀ t, ∫⁻ x : R3, ENNReal.ofReal (‖D t x‖ ^ (12 / 5 : ℝ)) = (L2LrNorm (12 / 5) (D₀ t)) ^ (12 / 5 : ℝ) := fun t => by
      rw [L2LrNorm_eq_of_ae_eq (hD_ae t), ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    have hD_10_eq : ∀ t, ∫⁻ x : R3, ENNReal.ofReal (‖D t x‖ ^ (10 / 3 : ℝ)) = (L2LrNorm (10 / 3) (D₀ t)) ^ (10 / 3 : ℝ) := fun t => by
      rw [L2LrNorm_eq_of_ae_eq (hD_ae t), ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]
    have hD_8_eq : ∀ t, (∫⁻ x : R3, ENNReal.ofReal (‖D t x‖ ^ (12 / 5 : ℝ))) ^ (10 / 3 : ℝ) = (L2LrNorm (12 / 5) (D₀ t)) ^ (8 : ℝ) := fun t => by
      rw [hD_12_eq t, ← ENNReal.rpow_mul, show (12 / 5 : ℝ) * (10 / 3) = 8 by norm_num]
    refine ⟨D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _; exact ⟨(Lp.memLp (D₀ t)).aestronglyMeasurable.stronglyMeasurable_mk.measurable, (Lp.memLp (D₀ t)).ae_eq (hD_ae t)⟩
    · simp_rw [hD_12_eq]
      refine ((measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 12 / 5) hD0_sm.stronglyMeasurable_mk).pow_const (12 / 5 : ℝ)).aemeasurable.congr ?_
      exact hD0_sm.ae_eq_mk.symm.mono fun t ht => by dsimp only at ht ⊢; rw [ht]
    · simp_rw [hD_10_eq]
      refine ((measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 10 / 3) hD0_sm.stronglyMeasurable_mk).pow_const (10 / 3 : ℝ)).aemeasurable.congr ?_
      exact hD0_sm.ae_eq_mk.symm.mono fun t ht => by dsimp only at ht ⊢; rw [ht]
    · intro t ht
      rw [hD_L2_eq t]
      exact (hD0_L2 t ht).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _))) le_rfl)
    · simp_rw [hD_8_eq]
      exact hD0_ret.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) le_rfl)
    · simp_rw [hD_10_eq]
      exact hD0_ret10.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))) le_rfl)
    · intro ψ v t ht
      have hw := hD0_weak ψ v t ht
      rw [L2.inner_def] at hw
      have hlhs : ∫ x : R3, star (ψ x) * D t (x + v) =
          ∫ x : R3, inner ℂ ((ψ.toLp 2 volume : R3 → ℂ) x) ((translateL2 v (D₀ t) : R3 → ℂ) x) := by
        refine integral_congr_ae ?_
        filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume, translateL2_ae_eq_of_ae_eq v (hD_ae t)] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, Complex.star_def, mul_comm]
      rw [hlhs, hw]
      refine intervalIntegral.integral_congr fun τ _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Complex.star_def, ← hU_eq ψ (τ - t) x]
