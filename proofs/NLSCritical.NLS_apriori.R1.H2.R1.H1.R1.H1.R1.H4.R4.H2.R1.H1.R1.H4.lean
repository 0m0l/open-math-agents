import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1_H1_R1

/-!
Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H2.R1.H1.R1.H1.R1.H2` (Quintic nonlinear Duhamel `B8` estimate on `[c, d]` and `[-l, l]`).
Credit: @ssydyc2
-/

namespace NonlinearDuhamelB8Proof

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


end HardyLittlewoodSobolev1D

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

end StrichartzEstimates

section SchrodSchwartzMin
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal ContDiff InnerProductSpace Topology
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

section ShortTimeCoreMin
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace Topology
/- ### 2. `L2LrNorm_integral_le` (Minkowski integral inequality for Bochner integrals in `L2R3`) -/

lemma L2LrNorm_integral_le {r : ℝ} (hr : 1 < r) {E : Set ℝ} {G : ℝ → L2R3}
    (hG : IntegrableOn G E volume) :
    L2LrNorm r (∫ s in E, G s) ≤ ∫⁻ s in E, L2LrNorm r (G s) := by
  set v : L2R3 := ∫ s in E, G s
  let vm : R3 → ℂ := (Lp.memLp v).aestronglyMeasurable.mk v
  have hvm_m : Measurable vm := (Lp.memLp v).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hvm_ae : (v : R3 → ℂ) =ᵐ[volume] vm := (Lp.memLp v).aestronglyMeasurable.ae_eq_mk
  set r' : ℝ := r / (r - 1)
  have hconj : r.HolderConjugate r' := by
    rw [Real.holderConjugate_iff]; refine ⟨hr, ?_⟩; dsimp only [r']; field_simp [show r - 1 ≠ 0 by linarith]; ring
  have hr_pos : 0 < r := by linarith
  have hr'_pos : 0 < r' := by dsimp only [r']; positivity
  let An : ℕ → Set R3 := fun n => {x : R3 | ‖x‖ ≤ (n : ℝ)} ∩ ({x : R3 | ‖vm x‖ ≤ (n : ℝ)} ∩ {x : R3 | 0 < ‖vm x‖})
  have hAn_m : ∀ n : ℕ, MeasurableSet (An n) := fun n =>
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      ((measurableSet_le hvm_m.norm measurable_const).inter (measurableSet_lt measurable_const hvm_m.norm))
  let gn : ℕ → R3 → ℂ := fun n => (An n).indicator (fun x => (((‖vm x‖ ^ (r - 2 : ℝ) : ℝ) : ℂ) * vm x))
  have hgn_mem : ∀ n : ℕ, MemLp (gn n) 2 volume := fun n => by
    have hgn_m : AEStronglyMeasurable (gn n) volume :=
      (((Complex.continuous_ofReal.measurable.comp (hvm_m.norm.pow_const (r - 2))).mul hvm_m).indicator (hAn_m n)).aestronglyMeasurable
    have hdom : MemLp ((Metric.closedBall (0 : R3) (n : ℝ)).indicator (fun _ : R3 => ((n : ℝ) ^ (r - 1 : ℝ) : ℝ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_closedBall _ (Or.inr measure_closedBall_lt_top.ne)
    refine hdom.mono hgn_m (Eventually.of_forall fun x => ?_)
    dsimp only [gn]
    by_cases hx : x ∈ An n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Metric.closedBall (0 : R3) (n : ℝ) by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1),
        Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
      have hprod : ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ = ‖vm x‖ ^ (r - 1 : ℝ) := by
        calc ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ = ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ ^ (1 : ℝ) := by rw [rpow_one]
          _ = ‖vm x‖ ^ ((r - 2 : ℝ) + 1) := (rpow_add hx.2.2 _ _).symm
          _ = ‖vm x‖ ^ (r - 1 : ℝ) := by ring_nf
      rw [hprod]
      exact rpow_le_rpow (norm_nonneg _) hx.2.1 (by linarith)
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
  have hstep : ∀ n : ℕ,
      (∫⁻ x : R3, (An n).indicator (fun x => ENNReal.ofReal (‖vm x‖ ^ r)) x) ^ (1 / r) ≤
        ∫⁻ s in E, L2LrNorm r (G s) := by
    intro n
    set φ : L2R3 := (hgn_mem n).toLp (gn n)
    have hφ_ae : (φ : R3 → ℂ) =ᵐ[volume] gn n := (hgn_mem n).coeFn_toLp
    set In : ℝ≥0∞ := ∫⁻ x : R3, (An n).indicator (fun x => ENNReal.ofReal (‖vm x‖ ^ r)) x
    have hIn_fin : In ≠ ⊤ := by
      have hle : In ≤ ∫⁻ x in Metric.closedBall (0 : R3) (n : ℝ), ENNReal.ofReal ((n : ℝ) ^ r) := by
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ An n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx.1)]
          exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) hx.2.1 hr_pos.le)
        · rw [Set.indicator_of_notMem hx]; exact zero_le
      rw [setLIntegral_const] at hle
      exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_closedBall_lt_top)).ne
    by_cases hIn0 : In = 0
    · rw [hIn0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    have hinner_v : inner ℂ φ v = (In.toReal : ℂ) := by
      rw [L2.inner_def]
      have hpt : (fun x : R3 => inner ℂ ((φ : R3 → ℂ) x) ((v : R3 → ℂ) x)) =ᵐ[volume]
          fun x => (((An n).indicator (fun x => ‖vm x‖ ^ r) x : ℝ) : ℂ) := by
        filter_upwards [hφ_ae, hvm_ae] with x hx hvx
        rw [hx, hvx, RCLike.inner_apply]; dsimp only [gn]
        by_cases hmem : x ∈ An n
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, map_mul, Complex.conj_ofReal,
            mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; norm_cast
          have h1 : ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ ^ 2 = ‖vm x‖ ^ r := by
            rw [← rpow_natCast _ 2, ← rpow_add hmem.2.2]; congr 1; norm_num
          rw [h1]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp
      have hint : Integrable ((An n).indicator (fun x : R3 => ‖vm x‖ ^ r)) volume := by
        have h1 := (L2.integrable_inner φ v).congr hpt
        exact (Complex.reCLM.integrable_comp h1).congr (Eventually.of_forall fun x => by simp)
      rw [integral_congr_ae hpt, show (fun x => (((An n).indicator (fun x => ‖vm x‖ ^ r) x : ℝ) : ℂ)) =
          fun x => Complex.ofRealCLM ((An n).indicator (fun x => ‖vm x‖ ^ r) x) from rfl,
        Complex.ofRealCLM.integral_comp_comm hint]
      change ((∫ x, (An n).indicator (fun x => ‖vm x‖ ^ r) x : ℝ) : ℂ) = _
      congr 1
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => by positivity) x)
        hint.aestronglyMeasurable]
      congr 1; refine lintegral_congr fun x => ?_
      by_cases hmem : x ∈ An n
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero]
    have hcomm : inner ℂ φ v = ∫ s in E, inner ℂ φ (G s) := by
      change (innerSL ℂ φ) (∫ s in E, G s) = _
      exact ((innerSL ℂ φ).integral_comp_comm hG).symm
    have hφ_r' : (∫⁻ x : R3, (ENNReal.ofReal ‖(φ : R3 → ℂ) x‖) ^ r') ^ (1 / r') = In ^ (1 / r') := by
      congr 1
      refine lintegral_congr_ae (hφ_ae.mono fun x hx => ?_)
      dsimp only; rw [hx]; dsimp only [gn]
      by_cases hmem : x ∈ An n
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (rpow_nonneg (norm_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hr'_pos.le]
        congr 1
        have h1 : ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ = ‖vm x‖ ^ (r - 1 : ℝ) := by
          calc ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ = ‖vm x‖ ^ (r - 2 : ℝ) * ‖vm x‖ ^ (1 : ℝ) := by rw [rpow_one]
            _ = ‖vm x‖ ^ ((r - 2 : ℝ) + 1) := (rpow_add hmem.2.2 _ _).symm
            _ = ‖vm x‖ ^ (r - 1 : ℝ) := by ring_nf
        rw [h1, ← rpow_mul (norm_nonneg _)]
        congr 1; dsimp only [r']; field_simp [show r - 1 ≠ 0 by linarith]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp [ENNReal.zero_rpow_of_pos hr'_pos]
    have hpt_s : ∀ s : ℝ, ENNReal.ofReal ‖inner ℂ φ (G s)‖ ≤ In ^ (1 / r') * L2LrNorm r (G s) := fun s => by
      rw [L2.inner_def]
      have hint_s : Integrable (fun x : R3 => ‖inner ℂ ((φ : R3 → ℂ) x) ((G s : R3 → ℂ) x)‖) volume :=
        (L2.integrable_inner φ (G s)).norm
      refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_s (Eventually.of_forall fun _ => norm_nonneg _)]
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj.symm
        (Lp.memLp φ).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
        (Lp.memLp (G s)).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal
      rw [hφ_r'] at hh
      refine (lintegral_mono fun x => ?_).trans (hh.trans (mul_le_mul' le_rfl (le_of_eq ?_)))
      · simp only [Pi.mul_apply, RCLike.inner_apply, norm_mul, Complex.norm_conj,
          ENNReal.ofReal_mul (norm_nonneg _), mul_comm, le_rfl]
      · dsimp only [L2LrNorm, L2LrPow]; congr 1
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
    have hIn_le : In ≤ In ^ (1 / r') * ∫⁻ s in E, L2LrNorm r (G s) := by
      have h1 : In = ENNReal.ofReal ‖inner ℂ φ v‖ := by
        rw [hinner_v, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hIn_fin]
      conv_lhs => rw [h1, hcomm]
      have hint_E : IntegrableOn (fun s => ‖inner ℂ φ (G s)‖) E volume :=
        ((innerSL ℂ φ).integrable_comp hG).norm
      refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_E (Eventually.of_forall fun _ => norm_nonneg _)]
      exact (lintegral_mono hpt_s).trans (le_of_eq (lintegral_const_mul' (In ^ (1 / r')) _ (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_fin).ne))
    have hsplit : In = In ^ (1 / r') * In ^ (1 / r) := by
      rw [← ENNReal.rpow_add_of_nonneg (x := In) (1 / r') (1 / r) (by positivity) (by positivity),
        one_div, one_div, hconj.symm.inv_add_inv_eq_one, ENNReal.rpow_one]
    conv_lhs at hIn_le => rw [hsplit]
    have hIn_r'_ne0 : In ^ (1 / r') ≠ 0 := by
      intro h
      rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact hIn0 h0
      · have hpos : (0 : ℝ) < 1 / r' := by positivity
        linarith
    exact (ENNReal.mul_le_mul_iff_right hIn_r'_ne0
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_fin).ne).mp hIn_le
  have hmono : Monotone (fun n : ℕ => fun x : R3 => (An n).indicator (fun x => ENNReal.ofReal (‖vm x‖ ^ r)) x) := by
    intro m n hmn x
    dsimp only
    by_cases hm : x ∈ An m
    · have hm1 : ‖x‖ ≤ (m : ℝ) := hm.1
      have hm2 : ‖vm x‖ ≤ (m : ℝ) := hm.2.1
      have hm3 : 0 < ‖vm x‖ := hm.2.2
      have hle_mn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      have hn : x ∈ An n := ⟨hm1.trans hle_mn, hm2.trans hle_mn, hm3⟩
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]; exact zero_le
  have hsup : (fun x : R3 => ENNReal.ofReal (‖vm x‖ ^ r)) =
      fun x => ⨆ n : ℕ, (An n).indicator (fun x => ENNReal.ofReal (‖vm x‖ ^ r)) x := by
    ext x
    by_cases h0 : ‖vm x‖ = 0
    · simp only [h0, Real.zero_rpow hr_pos.ne', ENNReal.ofReal_zero]
      symm; refine ENNReal.iSup_eq_zero.mpr fun n => ?_
      rw [Set.indicator_of_notMem (fun h => by have hpos : 0 < ‖vm x‖ := h.2.2; linarith)]
    · have hpos : 0 < ‖vm x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      obtain ⟨N, hN⟩ := exists_nat_ge (max ‖x‖ ‖vm x‖)
      refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self' (fun _ _ => zero_le) x)
      refine le_iSup_of_le N ?_
      rw [Set.indicator_of_mem (show x ∈ An N from ⟨le_trans (le_max_left _ _) hN, le_trans (le_max_right _ _) hN, hpos⟩)]
  rw [L2LrNorm_eq_of_ae_eq hvm_ae]; dsimp only [L2LrNorm, L2LrPow]
  conv_lhs => rw [hsup]
  rw [lintegral_iSup (fun n => ((hvm_m.norm.pow_const r).ennreal_ofReal).indicator (hAn_m n)) hmono]
  change (ENNReal.orderIsoRpow (1 / r) (by positivity)) (⨆ n : ℕ, ∫⁻ x : R3, (An n).indicator (fun x => ENNReal.ofReal (‖vm x‖ ^ r)) x) ≤ _
  rw [(ENNReal.orderIsoRpow (1 / r) (by positivity)).map_iSup]
  exact iSup_le hstep

/- ### 3. Unified dispersive `(8/3, 4/3) → (8, 4)` estimate (retarded AND unrestricted!) -/

lemma dispersive_L8_L4_unified :
    ∃ C : ℝ, 0 < C ∧ ∀ (c d : ℝ) (F : ℝ → L2R3), IntegrableOn F (Icc c d) volume →
      ∀ (I : Set ℝ), MeasurableSet I → ∀ (J : ℝ → Set ℝ), (∀ t ∈ I, J t ⊆ Icc c d) →
        (∫⁻ t in I, (L2LrNorm 4 (schrodL2 t (∫ s in J t, schrodL2 (-s) (F s)))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
          ENNReal.ofReal C * (∫⁻ s in Icc c d, (L2LrNorm (4 / 3) (F s)) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) := by
  obtain ⟨C_hls, hChls_pos, h_hls⟩ := riesz1D_strong_gen (α := 3 / 4) (q := 8)
    (by norm_num) (by norm_num) (by norm_num)
  set C_disp : ℝ := (4 * 4 * (2 : ℝ) ^ (4 - 2 : ℝ) / (4 - 2) * (4 * π) ^ (-(3 / 2 : ℝ) * (4 - 2))) ^ (1 / 4 : ℝ)
  have hCdisp_pos : 0 < C_disp := by positivity
  refine ⟨C_hls * C_disp, mul_pos hChls_pos hCdisp_pos, fun c d F hF_int I hI J hJ_sub => ?_⟩
  have hF_m := hF_int.aestronglyMeasurable
  let Fm : ℝ → L2R3 := hF_m.mk F
  have hFm_ae : ∀ᵐ s ∂(volume.restrict (Icc c d)), F s = Fm s := hF_m.ae_eq_mk
  let g : ℝ → ℝ≥0∞ := (Icc c d).indicator (fun s => L2LrNorm (4 / 3) (Fm s))
  have hg_m : Measurable g :=
    (measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 4 / 3) hF_m.stronglyMeasurable_mk).indicator measurableSet_Icc
  have hpt : ∀ t ∈ I, L2LrNorm 4 (schrodL2 t (∫ s in J t, schrodL2 (-s) (F s))) ≤
      ENNReal.ofReal C_disp * riesz1D (3 / 4) g t := fun t ht => by
    have hsub : J t ⊆ Icc c d := hJ_sub t ht
    have hF_sub : IntegrableOn (fun s => schrodL2 (-s) (F s)) (J t) volume :=
      integrableOn_schrodL2_neg (hF_int.mono_set hsub)
    have hcomm : schrodL2 t (∫ s in J t, schrodL2 (-s) (F s)) =
        ∫ s in J t, schrodL2 (t - s) (F s) := by
      rw [show schrodL2 t (∫ s in J t, schrodL2 (-s) (F s)) =
          (schrodL2 t).toContinuousLinearMap (∫ s in J t, schrodL2 (-s) (F s)) from rfl,
        ← (schrodL2 t).toContinuousLinearMap.integral_comp_comm hF_sub]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      change schrodL2 t (schrodL2 (-s) (F s)) = schrodL2 (t - s) (F s)
      rw [schrodL2_comp, sub_eq_add_neg]
    have hG_int : IntegrableOn (fun s => schrodL2 (t - s) (F s)) (J t) volume :=
      ((schrodL2 t).toContinuousLinearMap.integrable_comp hF_sub).congr (Eventually.of_forall fun s => by
        change schrodL2 t (schrodL2 (-s) (F s)) = schrodL2 (t - s) (F s); rw [schrodL2_comp, sub_eq_add_neg])
    rw [hcomm]
    refine (L2LrNorm_integral_le (by norm_num : (1 : ℝ) < 4) hG_int).trans ?_
    refine (lintegral_mono_set hsub).trans ?_
    dsimp only [riesz1D]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc]
    have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ t := by rw [ae_iff]; simp
    have hae_F : ∀ᵐ s : ℝ ∂volume, s ∈ Icc c d → F s = Fm s :=
      (ae_restrict_iff' measurableSet_Icc).mp hFm_ae
    refine lintegral_mono_ae ((hae_ne.and hae_F).mono fun s ⟨hs_ne, hs_eq⟩ => ?_)
    by_cases hs : s ∈ Icc c d
    · rw [Set.indicator_of_mem hs]
      dsimp only [g]; rw [Set.indicator_of_mem hs, hs_eq hs]
      have hts : t - s ≠ 0 := sub_ne_zero.mpr hs_ne.symm
      have hdisp := L2LrNorm_schrodL2_dispersive (t := t - s) (r := 4) hts (by norm_num) (Fm s)
      rw [show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num,
        show -(3 / 2 : ℝ) * (1 - 2 / 4) = -(3 / 4 : ℝ) by norm_num] at hdisp
      refine hdisp.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  have hle_R : (∫⁻ t in I, (L2LrNorm 4 (schrodL2 t (∫ s in J t, schrodL2 (-s) (F s)))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal C_disp * (∫⁻ t : ℝ, (riesz1D (3 / 4) g t) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) := by
    have h1 : ∫⁻ t in I, (L2LrNorm 4 (schrodL2 t (∫ s in J t, schrodL2 (-s) (F s)))) ^ (8 : ℝ) ≤
        ENNReal.ofReal (C_disp ^ 8) * ∫⁻ t : ℝ, (riesz1D (3 / 4) g t) ^ (8 : ℝ) := by
      calc ∫⁻ t in I, (L2LrNorm 4 (schrodL2 t (∫ s in J t, schrodL2 (-s) (F s)))) ^ (8 : ℝ)
          ≤ ∫⁻ t in I, (ENNReal.ofReal C_disp * riesz1D (3 / 4) g t) ^ (8 : ℝ) :=
            setLIntegral_mono_ae' hI (Eventually.of_forall fun t ht => ENNReal.rpow_le_rpow (hpt t ht) (by norm_num))
        _ ≤ ∫⁻ t : ℝ, (ENNReal.ofReal C_disp * riesz1D (3 / 4) g t) ^ (8 : ℝ) := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (C_disp ^ 8) * ∫⁻ t : ℝ, (riesz1D (3 / 4) g t) ^ (8 : ℝ) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun t => ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
              ENNReal.ofReal_rpow_of_nonneg hCdisp_pos.le (by norm_num), Real.rpow_ofNat]
    refine (ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_natCast C_disp 8, ← rpow_mul hCdisp_pos.le, show ((8 : ℕ) : ℝ) * (1 / 8) = 1 by norm_num, rpow_one]
  refine hle_R.trans ?_
  have hhls := h_hls g hg_m
  rw [show (1 - (3 / 4 : ℝ) + 1 / 8)⁻¹ = 8 / 3 by norm_num,
    show (1 : ℝ) / (8 / 3) = 3 / 8 by norm_num] at hhls
  refine (mul_le_mul' le_rfl hhls).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hCdisp_pos.le, mul_comm C_disp C_hls]
  refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_of_eq ?_) (by norm_num))
  have hrew : ∫⁻ s : ℝ, g s ^ (8 / 3 : ℝ) = ∫⁻ s in Icc c d, (L2LrNorm (4 / 3) (Fm s)) ^ (8 / 3 : ℝ) := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    dsimp only [g]
    by_cases hs : s ∈ Icc c d
    · simp [hs]
    · simp [hs, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 8 / 3)]
  rw [hrew]
  exact lintegral_congr_ae (hFm_ae.mono fun s hs => by dsimp only; rw [hs])

lemma dispersive_L8_L4_retarded :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b t₁ : ℝ), a ≤ b → t₁ ∈ Icc a b →
      ∀ (F : ℝ → L2R3), IntegrableOn F (Icc a b) volume →
      (∫⁻ t in Icc a b, (L2LrNorm 4 (schrodL2 t (∫ s in t₁..t, schrodL2 (-s) (F s)))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal C * (∫⁻ s in Icc a b, (L2LrNorm (4 / 3) (F s)) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) := by
  obtain ⟨C, hC_pos, hunif⟩ := dispersive_L8_L4_unified
  refine ⟨C, hC_pos, fun a b t₁ hab ht₁ F hF_int => ?_⟩
  have h1 := hunif a b F hF_int (Icc a b) measurableSet_Icc (fun t => uIoc t₁ t)
    (fun t ht => Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht))
  refine (ENNReal.rpow_le_rpow (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_).le (by norm_num)).trans h1
  congr 1
  rcases le_total t₁ t with hle | hge
  · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
  · rw [intervalIntegral.integral_of_ge hge, Set.uIoc_of_ge hge, map_neg,
      show -(schrodL2 t (∫ s in Ioc t t₁, schrodL2 (-s) (F s))) = (-1 : ℂ) • (schrodL2 t (∫ s in Ioc t t₁, schrodL2 (-s) (F s))) by simp,
      L2LrNorm_smul (by norm_num : (0 : ℝ) < 4), norm_neg, norm_one, ENNReal.ofReal_one, one_mul]

lemma dispersive_L8_L4_free :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b t₁ t₂ c d : ℝ), a ≤ b → t₁ ∈ Icc a b → t₂ ∈ Icc a b →
      ∀ (F : ℝ → L2R3), IntegrableOn F (Icc a b) volume →
      (∫⁻ t in Icc c d, (L2LrNorm 4 (schrodL2 t (∫ s in t₁..t₂, schrodL2 (-s) (F s)))) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) ≤
        ENNReal.ofReal C * (∫⁻ s in Icc a b, (L2LrNorm (4 / 3) (F s)) ^ (8 / 3 : ℝ)) ^ (3 / 8 : ℝ) := by
  obtain ⟨C, hC_pos, hunif⟩ := dispersive_L8_L4_unified
  refine ⟨C, hC_pos, fun a b t₁ t₂ c d hab ht₁ ht₂ F hF_int => ?_⟩
  have h1 := hunif a b F hF_int (Icc c d) measurableSet_Icc (fun _ => uIoc t₁ t₂)
    (fun _ _ => Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₂))
  refine (ENNReal.rpow_le_rpow (setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_).le (by norm_num)).trans h1
  congr 1
  rcases le_total t₁ t₂ with hle | hge
  · rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
  · rw [intervalIntegral.integral_of_ge hge, Set.uIoc_of_ge hge, map_neg,
      show -(schrodL2 t (∫ s in Ioc t₂ t₁, schrodL2 (-s) (F s))) = (-1 : ℂ) • (schrodL2 t (∫ s in Ioc t₂ t₁, schrodL2 (-s) (F s))) by simp,
      L2LrNorm_smul (by norm_num : (0 : ℝ) < 4), norm_neg, norm_one, ENNReal.ofReal_one, one_mul]
lemma L10_spatial_le_L6_L12 (f : R3 → ℂ) (hf : Measurable f) :
    ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 10) ≤
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6)) ^ (1 / 3 : ℝ) *
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 12)) ^ (2 / 3 : ℝ) := by
  have hconj : ((3 : ℝ)).HolderConjugate (3 / 2 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 2)) (g := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 8))
    (hf.norm.pow_const 2).ennreal_ofReal.aemeasurable
    (hf.norm.pow_const 8).ennreal_ofReal.aemeasurable
  have hrew_l : (fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 10)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 2) * ENNReal.ofReal (‖f y‖ ^ 8) := by
    ext y; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hrew1 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 2)) ^ (3 : ℝ)) = fun y => ENNReal.ofReal (‖f y‖ ^ 6) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]; congr 1; ring
  have hrew2 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 8)) ^ (3 / 2 : ℝ)) = fun y => ENNReal.ofReal (‖f y‖ ^ 12) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_natCast ‖f y‖ 8,
      ← rpow_mul (norm_nonneg _)]; norm_num
  rw [hrew_l]
  refine hh.trans (le_of_eq ?_)
  rw [hrew1, hrew2, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]

lemma L8_spatial_sq_le_L6_L10 (f : R3 → ℂ) (hf : Measurable f) :
    (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 8)) ^ (2 : ℝ) ≤
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6)) *
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 10)) := by
  have hconj : ((2 : ℝ)).HolderConjugate (2 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 3)) (g := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 5))
    (hf.norm.pow_const 3).ennreal_ofReal.aemeasurable
    (hf.norm.pow_const 5).ennreal_ofReal.aemeasurable
  have hrew_l : (fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 8)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 3) * ENNReal.ofReal (‖f y‖ ^ 5) := by
    ext y; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hrew1 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 3)) ^ (2 : ℝ)) = fun y => ENNReal.ofReal (‖f y‖ ^ 6) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]; congr 1; ring
  have hrew2 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 5)) ^ (2 : ℝ)) = fun y => ENNReal.ofReal (‖f y‖ ^ 10) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]; congr 1; ring
  rw [hrew_l]
  have hsq := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 2)
  refine hsq.trans (le_of_eq ?_)
  rw [hrew1, hrew2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

lemma L36_5_spatial_le_L6_L10 (f : R3 → ℂ) (hf : Measurable f) :
    (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6)) ^ (7 / 3 : ℝ) *
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 10)) := by
  have hconj : ((10 / 7 : ℝ)).HolderConjugate (10 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ (21 / 5 : ℝ)))
    (g := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 3))
    (hf.norm.pow_const (21 / 5 : ℝ)).ennreal_ofReal.aemeasurable
    (hf.norm.pow_const 3).ennreal_ofReal.aemeasurable
  have hrew_l : (fun y : R3 => ENNReal.ofReal (‖f y‖ ^ (36 / 5 : ℝ))) =
      fun y => ENNReal.ofReal (‖f y‖ ^ (21 / 5 : ℝ)) * ENNReal.ofReal (‖f y‖ ^ 3) := by
    ext y; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    by_cases h0 : ‖f y‖ = 0
    · simp [h0, Real.zero_rpow (by norm_num : (36 / 5 : ℝ) ≠ 0), Real.zero_rpow (by norm_num : (21 / 5 : ℝ) ≠ 0)]
    · have hp : 0 < ‖f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      rw [← rpow_natCast ‖f y‖ 3, ← rpow_add hp]; norm_num
  have hrew1 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ (21 / 5 : ℝ))) ^ (10 / 7 : ℝ)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 6) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_mul (norm_nonneg _)]; norm_num
  have hrew2 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 3)) ^ (10 / 3 : ℝ)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 10) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_natCast ‖f y‖ 3, ← rpow_mul (norm_nonneg _)]; norm_num
  rw [hrew_l]
  have hp := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 10 / 3)
  refine hp.trans (le_of_eq ?_)
  rw [hrew1, hrew2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
end ShortTimeCoreMin

/- ### Short-Time Perturbation Helpers: `quintic_diff_delta_h` + `L2LrNorm_integral_le` + `dispersive_B8_gen` -/

lemma norm_pow_mul_conj_pow_sub_le (a₁ a₀ : ℂ) (p q : ℕ) (hpq : 1 ≤ p + q) :
    ‖a₁ ^ p * (star a₁) ^ q - a₀ ^ p * (star a₀) ^ q‖ ≤
      ((p + q : ℕ) : ℝ) * (‖a₁‖ ^ (p + q - 1) + ‖a₀‖ ^ (p + q - 1)) * ‖a₁ - a₀‖ := by
  have hpow : ∀ (z w : ℂ) (n : ℕ), ‖z ^ n - w ^ n‖ ≤
      (n : ℝ) * (max ‖z‖ ‖w‖) ^ (n - 1) * ‖z - w‖ := by
    intro z w n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : z ^ (m + 1) - w ^ (m + 1) = (z - w) * z ^ m + w * (z ^ m - w ^ m) := by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      set M := max ‖z‖ ‖w‖
      have hM : 0 ≤ M := le_trans (norm_nonneg z) (le_max_left _ _)
      have hzM : ‖z‖ ≤ M := le_max_left _ _
      have hwM : ‖w‖ ≤ M := le_max_right _ _
      have h1 : ‖z - w‖ * ‖z‖ ^ m ≤ M ^ m * ‖z - w‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzM m) (norm_nonneg _)
      have h2 : ‖w‖ * ‖z ^ m - w ^ m‖ ≤ (m : ℝ) * M ^ m * ‖z - w‖ := by
        cases m with
        | zero => simp
        | succ k =>
          have := mul_le_mul_of_nonneg_left ih (norm_nonneg w)
          refine this.trans ?_
          have h3 : ‖w‖ * ((↑(k + 1) : ℝ) * M ^ k * ‖z - w‖) ≤ M * ((↑(k + 1) : ℝ) * M ^ k * ‖z - w‖) :=
            mul_le_mul_of_nonneg_right hwM (by positivity)
          refine h3.trans (le_of_eq ?_)
          ring
      push_cast; linarith
  have hsplit : a₁ ^ p * (star a₁) ^ q - a₀ ^ p * (star a₀) ^ q =
      (a₁ ^ p - a₀ ^ p) * (star a₁) ^ q + a₀ ^ p * ((star a₁) ^ q - (star a₀) ^ q) := by ring
  rw [hsplit]
  set M := max ‖a₁‖ ‖a₀‖
  have hM : 0 ≤ M := le_trans (norm_nonneg a₁) (le_max_left _ _)
  have ha1M : ‖a₁‖ ≤ M := le_max_left _ _
  have ha0M : ‖a₀‖ ≤ M := le_max_right _ _
  have hM_le : M ^ (p + q - 1) ≤ ‖a₁‖ ^ (p + q - 1) + ‖a₀‖ ^ (p + q - 1) := by
    rcases le_total ‖a₁‖ ‖a₀‖ with h | h
    · rw [show M = ‖a₀‖ from max_eq_right h]; linarith [pow_nonneg (norm_nonneg a₁) (p + q - 1)]
    · rw [show M = ‖a₁‖ from max_eq_left h]; linarith [pow_nonneg (norm_nonneg a₀) (p + q - 1)]
  have hterm1 : ‖(a₁ ^ p - a₀ ^ p) * (star a₁) ^ q‖ ≤ (p : ℝ) * M ^ (p + q - 1) * ‖a₁ - a₀‖ := by
    rw [norm_mul, norm_pow, Complex.star_def, Complex.norm_conj]
    cases p with
    | zero => simp
    | succ p' =>
      have hp1 := hpow a₁ a₀ (p' + 1)
      simp only [Nat.add_sub_cancel] at hp1
      have h1 := mul_le_mul hp1 (pow_le_pow_left₀ (norm_nonneg _) ha1M q) (by positivity) (by positivity)
      refine h1.trans (le_of_eq ?_)
      have hexp : p' + q = p' + 1 + q - 1 := by omega
      rw [← hexp, pow_add]; ring
  have hterm2 : ‖a₀ ^ p * ((star a₁) ^ q - (star a₀) ^ q)‖ ≤ (q : ℝ) * M ^ (p + q - 1) * ‖a₁ - a₀‖ := by
    rw [norm_mul, norm_pow]
    cases q with
    | zero => simp
    | succ q' =>
      have hq1 := hpow (star a₁) (star a₀) (q' + 1)
      simp only [Nat.add_sub_cancel, Complex.star_def, Complex.norm_conj, ← map_sub] at hq1
      have h1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha0M p) hq1 (by positivity) (by positivity)
      refine h1.trans (le_of_eq ?_)
      have hexp : p + q' = p + (q' + 1) - 1 := by omega
      rw [← hexp, pow_add]; ring
  refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
  have hsum : (p : ℝ) * M ^ (p + q - 1) * ‖a₁ - a₀‖ + (q : ℝ) * M ^ (p + q - 1) * ‖a₁ - a₀‖ =
      ((p + q : ℕ) : ℝ) * M ^ (p + q - 1) * ‖a₁ - a₀‖ := by push_cast; ring
  rw [hsum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)) (norm_nonneg _)

lemma quintic_diff_delta_h (a₁ a₀ b₁ b₀ : ℂ) :
    ‖(((‖a₁ + b₁‖ ^ 4 : ℝ) : ℂ) * (a₁ + b₁) - ((‖a₁‖ ^ 4 : ℝ) : ℂ) * a₁) -
      (((‖a₀ + b₀‖ ^ 4 : ℝ) : ℂ) * (a₀ + b₀) - ((‖a₀‖ ^ 4 : ℝ) : ℂ) * a₀)‖ ≤
      400 * ((‖a₁‖ ^ 4 + ‖b₁‖ ^ 4 + ‖b₀‖ ^ 4) * ‖b₁ - b₀‖ +
        (‖a₁‖ ^ 3 + ‖a₀‖ ^ 3 + ‖b₀‖ ^ 3) * ‖b₀‖ * ‖a₁ - a₀‖) := by
  let G : ℂ → ℂ := fun z => ((‖z‖ ^ 4 : ℝ) : ℂ) * z
  have hG_eq : ∀ z : ℂ, G z = z ^ 3 * (star z) ^ 2 := fun z => by
    dsimp only [G]
    have h1 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    calc ((‖z‖ ^ 4 : ℝ) : ℂ) * z = (((‖z‖ ^ 2 : ℝ) : ℂ) ^ 2) * z := by push_cast; ring
      _ = (z * star z) ^ 2 * z := by rw [h1]
      _ = z ^ 3 * (star z) ^ 2 := by ring
  -- Part 1: ‖G (a₁ + b₁) - G (a₁ + b₀)‖ ≤ 160 * (‖a₁‖^4 + ‖b₁‖^4 + ‖b₀‖^4) * ‖b₁ - b₀‖
  have hpart1 : ‖G (a₁ + b₁) - G (a₁ + b₀)‖ ≤
      160 * (‖a₁‖ ^ 4 + ‖b₁‖ ^ 4 + ‖b₀‖ ^ 4) * ‖b₁ - b₀‖ := by
    rw [hG_eq, hG_eq]
    have h1 := norm_pow_mul_conj_pow_sub_le (a₁ + b₁) (a₁ + b₀) 3 2 (by norm_num)
    simp only [show (3 : ℕ) + 2 = 5 by norm_num, show (5 : ℕ) - 1 = 4 by norm_num,
      show (a₁ + b₁) - (a₁ + b₀) = b₁ - b₀ by ring] at h1
    refine h1.trans ?_
    have h4 : ∀ x y : ℂ, ‖x + y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := fun x y => by
      have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 4
      nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2),
        pow_nonneg (norm_nonneg x) 4, pow_nonneg (norm_nonneg y) 4,
        mul_nonneg (sq_nonneg (‖x‖ - ‖y‖)) (sq_nonneg (‖x‖ + ‖y‖))]
    have hsum : ‖a₁ + b₁‖ ^ 4 + ‖a₁ + b₀‖ ^ 4 ≤ 16 * (‖a₁‖ ^ 4 + ‖b₁‖ ^ 4 + ‖b₀‖ ^ 4) := by
      linarith [h4 a₁ b₁, h4 a₁ b₀, pow_nonneg (norm_nonneg a₁) 4,
        pow_nonneg (norm_nonneg b₁) 4, pow_nonneg (norm_nonneg b₀) 4]
    have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
    have h80 : ((5 : ℕ) : ℝ) * (‖a₁ + b₁‖ ^ 4 + ‖a₁ + b₀‖ ^ 4) ≤ 160 * (‖a₁‖ ^ 4 + ‖b₁‖ ^ 4 + ‖b₀‖ ^ 4) := by
      rw [h5]; linarith [hsum, pow_nonneg (norm_nonneg a₁) 4, pow_nonneg (norm_nonneg b₁) 4, pow_nonneg (norm_nonneg b₀) 4]
    exact mul_le_mul_of_nonneg_right h80 (norm_nonneg _)
  -- Part 2: ‖(G (a₁ + b₀) - G a₁) - (G (a₀ + b₀) - G a₀)‖ ≤ 400 * (‖a₁‖^3 + ‖a₀‖^3 + ‖b₀‖^3) * ‖b₀‖ * ‖a₁ - a₀‖
  have hpart2 : ‖(G (a₁ + b₀) - G a₁) - (G (a₀ + b₀) - G a₀)‖ ≤
      400 * (‖a₁‖ ^ 3 + ‖a₀‖ ^ 3 + ‖b₀‖ ^ 3) * ‖b₀‖ * ‖a₁ - a₀‖ := by
    set b := b₀
    set R := (‖a₁‖ ^ 3 + ‖a₀‖ ^ 3 + ‖b‖ ^ 3) * ‖b‖ * ‖a₁ - a₀‖
    have hR : 0 ≤ R := by positivity
    have hexp : (G (a₁ + b) - G a₁) - (G (a₀ + b) - G a₀) =
        2 * (a₁ ^ 3 * (star a₁) ^ 1 - a₀ ^ 3 * (star a₀) ^ 1) * (star b) +
        (a₁ ^ 3 * (star a₁) ^ 0 - a₀ ^ 3 * (star a₀) ^ 0) * (star b) ^ 2 +
        3 * (a₁ ^ 2 * (star a₁) ^ 2 - a₀ ^ 2 * (star a₀) ^ 2) * b +
        6 * (a₁ ^ 2 * (star a₁) ^ 1 - a₀ ^ 2 * (star a₀) ^ 1) * (b * star b) +
        3 * (a₁ ^ 2 * (star a₁) ^ 0 - a₀ ^ 2 * (star a₀) ^ 0) * (b * (star b) ^ 2) +
        3 * (a₁ ^ 1 * (star a₁) ^ 2 - a₀ ^ 1 * (star a₀) ^ 2) * b ^ 2 +
        6 * (a₁ ^ 1 * (star a₁) ^ 1 - a₀ ^ 1 * (star a₀) ^ 1) * (b ^ 2 * star b) +
        3 * (a₁ ^ 1 * (star a₁) ^ 0 - a₀ ^ 1 * (star a₀) ^ 0) * (b ^ 2 * (star b) ^ 2) +
        (a₁ ^ 0 * (star a₁) ^ 2 - a₀ ^ 0 * (star a₀) ^ 2) * b ^ 3 +
        2 * (a₁ ^ 0 * (star a₁) ^ 1 - a₀ ^ 0 * (star a₀) ^ 1) * (b ^ 3 * star b) := by
      rw [hG_eq, hG_eq, hG_eq, hG_eq]; simp only [Complex.star_def, map_add]; ring
    have hmon : ∀ (p q r : ℕ), 1 ≤ p + q → p + q + r = 4 →
        ‖a₁ ^ p * (star a₁) ^ q - a₀ ^ p * (star a₀) ^ q‖ * ‖b‖ ^ (r + 1) ≤ 8 * R := fun p q r hpq htot => by
      have h1 := norm_pow_mul_conj_pow_sub_le a₁ a₀ p q hpq
      have hxy : ∀ x : ℝ, 0 ≤ x → x ^ (p + q - 1) * ‖b‖ ^ r ≤ x ^ 3 + ‖b‖ ^ 3 := fun x hx => by
        rcases le_total x ‖b‖ with h | h
        · calc x ^ (p + q - 1) * ‖b‖ ^ r ≤ ‖b‖ ^ (p + q - 1) * ‖b‖ ^ r :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx h _) (pow_nonneg (norm_nonneg _) _)
            _ = ‖b‖ ^ 3 := by rw [← pow_add, show p + q - 1 + r = 3 by omega]
            _ ≤ x ^ 3 + ‖b‖ ^ 3 := by linarith [pow_nonneg hx 3]
        · calc x ^ (p + q - 1) * ‖b‖ ^ r ≤ x ^ (p + q - 1) * x ^ r :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h _) (pow_nonneg hx _)
            _ = x ^ 3 := by rw [← pow_add, show p + q - 1 + r = 3 by omega]
            _ ≤ x ^ 3 + ‖b‖ ^ 3 := by linarith [pow_nonneg (norm_nonneg b) 3]
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg b) (r + 1))
      have hpq_le : ((p + q : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show p + q ≤ 4 by omega)
      have hcomb : (‖a₁‖ ^ (p + q - 1) + ‖a₀‖ ^ (p + q - 1)) * ‖b‖ ^ r ≤
          2 * (‖a₁‖ ^ 3 + ‖a₀‖ ^ 3 + ‖b‖ ^ 3) := by
        linarith [hxy ‖a₁‖ (norm_nonneg a₁), hxy ‖a₀‖ (norm_nonneg a₀),
          pow_nonneg (norm_nonneg a₁) 3, pow_nonneg (norm_nonneg a₀) 3, pow_nonneg (norm_nonneg b) 3]
      calc ‖a₁ ^ p * (star a₁) ^ q - a₀ ^ p * (star a₀) ^ q‖ * ‖b‖ ^ (r + 1)
          ≤ ((p + q : ℕ) : ℝ) * (‖a₁‖ ^ (p + q - 1) + ‖a₀‖ ^ (p + q - 1)) * ‖a₁ - a₀‖ * ‖b‖ ^ (r + 1) := hmul
        _ = ((p + q : ℕ) : ℝ) * ((‖a₁‖ ^ (p + q - 1) + ‖a₀‖ ^ (p + q - 1)) * ‖b‖ ^ r) * ‖b‖ * ‖a₁ - a₀‖ := by
            rw [pow_succ]; ring
        _ ≤ 4 * (2 * (‖a₁‖ ^ 3 + ‖a₀‖ ^ 3 + ‖b‖ ^ 3)) * ‖b‖ * ‖a₁ - a₀‖ := by
            gcongr
        _ = 8 * R := by dsimp only [R]; ring
    have hterm : ∀ (c : ℂ) (C : ℝ) (p q r : ℕ) (z : ℂ), ‖c‖ ≤ C → 0 ≤ C →
        1 ≤ p + q → p + q + r = 4 → ‖z‖ = ‖b‖ ^ (r + 1) →
        ‖c * (a₁ ^ p * (star a₁) ^ q - a₀ ^ p * (star a₀) ^ q) * z‖ ≤ C * (8 * R) := fun c C p q r z hc hC hpq htot hz => by
      rw [norm_mul, norm_mul, hz, mul_assoc]
      exact mul_le_mul hc (hmon p q r hpq htot) (by positivity) hC
    have hterm1 : ∀ (p q r : ℕ) (z : ℂ), 1 ≤ p + q → p + q + r = 4 → ‖z‖ = ‖b‖ ^ (r + 1) →
        ‖(a₁ ^ p * (star a₁) ^ q - a₀ ^ p * (star a₀) ^ q) * z‖ ≤ 8 * R := fun p q r z hpq htot hz => by
      rw [norm_mul, hz]; exact hmon p q r hpq htot
    have ht1 : ‖(2 : ℂ) * (a₁ ^ 3 * (star a₁) ^ 1 - a₀ ^ 3 * (star a₀) ^ 1) * (star b)‖ ≤ 2 * (8 * R) :=
      hterm 2 2 3 1 0 (star b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
    have ht2 : ‖(a₁ ^ 3 * (star a₁) ^ 0 - a₀ ^ 3 * (star a₀) ^ 0) * (star b) ^ 2‖ ≤ 8 * R :=
      hterm1 3 0 1 ((star b) ^ 2) (by norm_num) (by norm_num) (by simp)
    have ht3 : ‖(3 : ℂ) * (a₁ ^ 2 * (star a₁) ^ 2 - a₀ ^ 2 * (star a₀) ^ 2) * b‖ ≤ 3 * (8 * R) :=
      hterm 3 3 2 2 0 b (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
    have ht4 : ‖(6 : ℂ) * (a₁ ^ 2 * (star a₁) ^ 1 - a₀ ^ 2 * (star a₀) ^ 1) * (b * star b)‖ ≤ 6 * (8 * R) :=
      hterm 6 6 2 1 1 (b * star b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [pow_two])
    have ht5 : ‖(3 : ℂ) * (a₁ ^ 2 * (star a₁) ^ 0 - a₀ ^ 2 * (star a₀) ^ 0) * (b * (star b) ^ 2)‖ ≤ 3 * (8 * R) :=
      hterm 3 3 2 0 2 (b * (star b) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [pow_succ, Complex.star_def]; try ring)
    have ht6 : ‖(3 : ℂ) * (a₁ ^ 1 * (star a₁) ^ 2 - a₀ ^ 1 * (star a₀) ^ 2) * b ^ 2‖ ≤ 3 * (8 * R) :=
      hterm 3 3 1 2 1 (b ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp)
    have ht7 : ‖(6 : ℂ) * (a₁ ^ 1 * (star a₁) ^ 1 - a₀ ^ 1 * (star a₀) ^ 1) * (b ^ 2 * star b)‖ ≤ 6 * (8 * R) :=
      hterm 6 6 1 1 2 (b ^ 2 * star b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [pow_succ, Complex.star_def]; try ring)
    have ht8 : ‖(3 : ℂ) * (a₁ ^ 1 * (star a₁) ^ 0 - a₀ ^ 1 * (star a₀) ^ 0) * (b ^ 2 * (star b) ^ 2)‖ ≤ 3 * (8 * R) :=
      hterm 3 3 1 0 3 (b ^ 2 * (star b) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [pow_succ, Complex.star_def]; try ring)
    have ht9 : ‖(a₁ ^ 0 * (star a₁) ^ 2 - a₀ ^ 0 * (star a₀) ^ 2) * b ^ 3‖ ≤ 8 * R :=
      hterm1 0 2 2 (b ^ 3) (by norm_num) (by norm_num) (by simp)
    have ht10 : ‖(2 : ℂ) * (a₁ ^ 0 * (star a₁) ^ 1 - a₀ ^ 0 * (star a₀) ^ 1) * (b ^ 3 * star b)‖ ≤ 2 * (8 * R) :=
      hterm 2 2 0 1 3 (b ^ 3 * star b) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [pow_succ, Complex.star_def]; try ring)
    rw [hexp]
    -- Sum of coefficients: (2+1+3+6+3+3+6+3+1+2) * 8 = 30 * 8 = 240 ≤ 400!
    have hall : ‖2 * (a₁ ^ 3 * star a₁ ^ 1 - a₀ ^ 3 * star a₀ ^ 1) * star b +
        (a₁ ^ 3 * star a₁ ^ 0 - a₀ ^ 3 * star a₀ ^ 0) * star b ^ 2 +
        3 * (a₁ ^ 2 * star a₁ ^ 2 - a₀ ^ 2 * star a₀ ^ 2) * b +
        6 * (a₁ ^ 2 * star a₁ ^ 1 - a₀ ^ 2 * star a₀ ^ 1) * (b * star b) +
        3 * (a₁ ^ 2 * star a₁ ^ 0 - a₀ ^ 2 * star a₀ ^ 0) * (b * star b ^ 2) +
        3 * (a₁ ^ 1 * star a₁ ^ 2 - a₀ ^ 1 * star a₀ ^ 2) * b ^ 2 +
        6 * (a₁ ^ 1 * star a₁ ^ 1 - a₀ ^ 1 * star a₀ ^ 1) * (b ^ 2 * star b) +
        3 * (a₁ ^ 1 * star a₁ ^ 0 - a₀ ^ 1 * star a₀ ^ 0) * (b ^ 2 * star b ^ 2) +
        (a₁ ^ 0 * star a₁ ^ 2 - a₀ ^ 0 * star a₀ ^ 2) * b ^ 3 +
        2 * (a₁ ^ 0 * star a₁ ^ 1 - a₀ ^ 0 * star a₀ ^ 1) * (b ^ 3 * star b)‖ ≤
        2 * (8 * R) + 8 * R + 3 * (8 * R) + 6 * (8 * R) + 3 * (8 * R) +
        3 * (8 * R) + 6 * (8 * R) + 3 * (8 * R) + 8 * R + 2 * (8 * R) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ht10)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht9)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht8)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht7)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht6)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht5)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht4)
      refine (norm_add_le _ _).trans (add_le_add ?_ ht3)
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    exact hall.trans (by dsimp only [R]; linarith)
  have hsplit : (G (a₁ + b₁) - G a₁) - (G (a₀ + b₀) - G a₀) =
      (G (a₁ + b₁) - G (a₁ + b₀)) + ((G (a₁ + b₀) - G a₁) - (G (a₀ + b₀) - G a₀)) := by ring
  change ‖(G (a₁ + b₁) - G a₁) - (G (a₀ + b₀) - G a₀)‖ ≤ _
  rw [hsplit]
  exact (norm_add_le _ _).trans (by
    linarith [hpart1, hpart2,
      mul_nonneg (add_nonneg (add_nonneg (pow_nonneg (norm_nonneg a₁) 4) (pow_nonneg (norm_nonneg b₁) 4)) (pow_nonneg (norm_nonneg b₀) 4)) (norm_nonneg (b₁ - b₀))])


section ToL2Min
open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace
open scoped ENNReal InnerProductSpace Topology
open Classical in
noncomputable def toL2 (f : R3 → ℂ) : L2R3 :=
  if h : MemLp f 2 volume then h.toLp f else 0

lemma toL2_coeFn {f : R3 → ℂ} (hf : MemLp f 2 volume) : (toL2 f : R3 → ℂ) =ᵐ[volume] f := by
  simp only [toL2, dif_pos hf]; exact hf.coeFn_toLp

end ToL2Min

/- ### Short-Time Part 1: Generalized `integrableOn_NL_L2_gen`, `duhamel_L2_tendsto_g`, and `B8_s_finite` -/

section ShortTimePart1

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

lemma memLp_schwartz_NL (f : SchwartzMap R3 ℂ) :
    MemLp (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x) 2 volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  set M := max C 0
  have hM : ∀ x, ‖(f : R3 → ℂ) x‖ ≤ M := fun x => by
    have hx := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
    exact hx.trans (le_max_left _ _)
  have hmem : MemLp (fun x : R3 => (M ^ 4 : ℝ) • (f : R3 → ℂ) x) 2 volume :=
    (f.memLp 2 volume).const_smul (M ^ 4)
  refine hmem.mono ?_ (Eventually.of_forall fun x => ?_)
  · exact ((Complex.continuous_ofReal.comp (f.continuous.norm.pow 4)).mul f.continuous).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) 4) (norm_nonneg _)

lemma norm_toL2_NL_sq {f : SchwartzMap R3 ℂ} :
    ‖toL2 (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x)‖ ^ 2 = ∫ x : R3, ‖f x‖ ^ 10 := by
  have h := memLp_schwartz_NL f
  have hae := toL2_coeFn h
  have hsq_eq : ∀ x : R3, ‖((‖f x‖ ^ 4 : ℝ) : ℂ) * f x‖ ^ 2 = ‖f x‖ ^ 10 := fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
  have hint : Integrable (fun x : R3 => ‖f x‖ ^ 10) volume :=
    h.norm.integrable_sq.congr (Eventually.of_forall fun x => by dsimp only; exact hsq_eq x)
  have h2 : eLpNorm (toL2 (fun x : R3 => ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x) : R3 → ℂ) 2 volume =
      (∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ 10)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    congr 1; refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two, hsq_eq]
  rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]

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

lemma integrableOn_NL_L2_gen {a b : ℝ} {u : ℝ → R3 → ℂ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hsch : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u τ = f)
    (hL10 : ∫⁻ τ in Icc a b, ∫⁻ x : R3, ENNReal.ofReal (‖u τ x‖ ^ 10) ≠ ⊤) :
    IntegrableOn (fun τ => toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)) (Icc a b) volume := by
  have hcont_NL : ContinuousOn (Function.uncurry fun τ x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x) (Icc a b ×ˢ univ) :=
    (Complex.continuous_ofReal.comp_continuousOn (hcont.norm.pow 4)).mul hcont
  have hmem : ∀ τ ∈ Icc a b, MemLp (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x) 2 volume := fun τ hτ => by
    obtain ⟨f, hf⟩ := hsch τ hτ; rw [hf]; exact memLp_schwartz_NL f
  have hm := aestronglyMeasurable_toL2_of_continuousOn hcont_NL hmem
  refine ⟨hm, ?_⟩
  rw [← hasFiniteIntegral_norm_iff, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)]
  have hle : ∫⁻ τ in Icc a b, ENNReal.ofReal ‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ ≤
      ∫⁻ τ in Icc a b, (ENNReal.ofReal 1 + ∫⁻ x : R3, ENNReal.ofReal (‖u τ x‖ ^ 10)) := by
    refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ => ?_)
    obtain ⟨f, hf⟩ := hsch τ hτ
    have hsq : ‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ ^ 2 = ∫ x : R3, ‖u τ x‖ ^ 10 := by
      rw [hf]; exact norm_toL2_NL_sq
    have h1 : ‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ ≤ 1 + ∫ x : R3, ‖u τ x‖ ^ 10 := by
      nlinarith [sq_nonneg (‖toL2 (fun x => ((‖u τ x‖ ^ 4 : ℝ) : ℂ) * u τ x)‖ - 1)]
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_add zero_le_one (integral_nonneg fun _ => by positivity)]
    refine add_le_add le_rfl ?_
    have hint10 : Integrable (fun x : R3 => ‖u τ x‖ ^ 10) volume := by
      rw [hf]
      have h := (memLp_schwartz_NL f).norm.integrable_sq
      refine h.congr (Eventually.of_forall fun x => ?_)
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    rw [ofReal_integral_eq_lintegral_ofReal hint10 (Eventually.of_forall fun _ => by positivity)]
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top, lt_top_iff_ne_top.mpr hL10⟩

end ShortTimePart1

/- ### Short-Time Part 2: `grad_duhamel_construct` (for `∂_k Res u0 ∈ L^{10/7}`) + `res_delta_h_tendsto` -/

section ShortTimePart2

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

/-- Continuity of `v ↦ translateL2 v f` in `L2R3` (proved via density of Schwartz functions). -/
lemma continuous_translateL2_apply (f : L2R3) : Continuous (fun v : R3 => translateL2 v f) := by
  have hsch : ∀ ψ : SchwartzMap R3 ℂ, Continuous (fun v : R3 => translateL2 v (ψ.toLp 2 volume)) := by
    intro ψ
    rw [continuous_iff_continuousAt]
    intro v₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq : ∀ v : R3, ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ ^ 2 =
        ∫ x : R3, ‖ψ (x + v) - ψ (x + v₀)‖ ^ 2 := fun v => by
      have hae : ((translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) =ᵐ[volume]
          fun x => ψ (x + v) - ψ (x + v₀) := by
        filter_upwards [Lp.coeFn_sub (translateL2 v (ψ.toLp 2 volume)) (translateL2 v₀ (ψ.toLp 2 volume)),
          translateL2_ae_eq_of_ae_eq v (ψ.coeFn_toLp 2 volume),
          translateL2_ae_eq_of_ae_eq v₀ (ψ.coeFn_toLp 2 volume)] with x h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hmem := (Lp.memLp (translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume))).ae_eq hae
      have h2 : eLpNorm ((translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume) : L2R3) : R3 → ℂ) 2 volume =
          (∫⁻ x : R3, ENNReal.ofReal (‖ψ (x + v) - ψ (x + v₀)‖ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; refine lintegral_congr fun x => by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
      rw [Lp.norm_def, ← ENNReal.toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
        ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
    -- Dominate on `Metric.closedBall v₀ 1` using Schwartz decay `(1 + ‖x‖)^(-4)`
    obtain ⟨C0, hC0⟩ := ψ.decay' 0 0
    obtain ⟨C4, hC4⟩ := ψ.decay' 4 0
    set M0 := max C0 0
    set M4 := max C4 0
    set R0 : ℝ := ‖v₀‖ + 1
    set Bdom : ℝ := (2 * (M0 + M4) * (1 + R0) ^ 4 * 16) ^ 2
    have hdom_int : Integrable (fun x : R3 => Bdom * (1 + ‖x‖) ^ (-(8 : ℝ))) volume :=
      (integrable_one_add_norm (E := R3) (r := 8) (by simp [finrank_euclideanSpace]; norm_num)).const_mul Bdom
    have hpt_bd : ∀ v ∈ Metric.closedBall v₀ 1, ∀ x : R3, ‖ψ (x + v)‖ ≤ (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := fun v hv x => by
      have hv_le : ‖v‖ ≤ R0 := by
        have h1 : ‖v - v₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv
        have := norm_add_le (v - v₀) v₀; rw [sub_add_cancel] at this; dsimp only [R0]; linarith
      have h0 : ‖ψ (x + v)‖ ≤ M0 := by
        have := hC0 (x + v); simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      have h4 : ‖x + v‖ ^ 4 * ‖ψ (x + v)‖ ≤ M4 := by
        have := hC4 (x + v); simp only [norm_iteratedFDeriv_zero] at this
        exact this.trans (le_max_left _ _)
      by_cases hx : ‖x‖ ≤ 2 * R0 + 1
      · have h1x : 1 + ‖x‖ ≤ 2 * (1 + R0) := by linarith
        have hinv : (2 * (1 + R0)) ^ (-(4 : ℝ)) ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) :=
          rpow_le_rpow_of_nonpos (by positivity) h1x (by norm_num)
        have h16 : (1 + R0) ^ 4 * 16 * (2 * (1 + R0)) ^ (-(4 : ℝ)) = 1 := by
          rw [rpow_neg (by positivity), rpow_ofNat, mul_pow]
          have : (2 : ℝ) ^ 4 = 16 := by norm_num
          rw [this]; field_simp [show 1 + R0 ≠ 0 by positivity]
        calc ‖ψ (x + v)‖ ≤ M0 := h0
          _ ≤ M0 + M4 := by linarith [le_max_right C4 (0 : ℝ)]
          _ = (M0 + M4) * ((1 + R0) ^ 4 * 16 * (2 * (1 + R0)) ^ (-(4 : ℝ))) := by rw [h16, mul_one]
          _ ≤ (M0 + M4) * ((1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by gcongr
          _ = (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring
      · push_neg at hx
        have hxv : (1 + ‖x‖) / 2 ≤ ‖x + v‖ := by
          have := norm_add_le (x + v) (-v); rw [add_neg_cancel_right, norm_neg] at this; linarith
        have hxv_pos : 0 < ‖x + v‖ := lt_of_lt_of_le (by positivity) hxv
        have hp4 : ((1 + ‖x‖) / 2) ^ 4 ≤ ‖x + v‖ ^ 4 := pow_le_pow_left₀ (by positivity) hxv 4
        have hψ_le : ‖ψ (x + v)‖ ≤ M4 * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
          have h1 : ((1 + ‖x‖) / 2) ^ 4 * ‖ψ (x + v)‖ ≤ M4 :=
            (mul_le_mul_of_nonneg_right hp4 (norm_nonneg _)).trans h4
          rw [div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] at h1
          have h2 : (1 + ‖x‖) ^ 4 * ‖ψ (x + v)‖ ≤ 16 * M4 := by linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) (-(4 : ℝ)))
          rw [← mul_assoc, ← rpow_natCast (1 + ‖x‖) 4, ← rpow_add (by positivity : 0 < 1 + ‖x‖),
            show -(4 : ℝ) + ((4 : ℕ) : ℝ) = 0 by norm_num, rpow_zero, one_mul] at h3
          linarith
        have hR1 : (1 : ℝ) ≤ (1 + R0) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg v₀])
        calc ‖ψ (x + v)‖ ≤ M4 * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := hψ_le
          _ ≤ (M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := by gcongr; linarith [le_max_right C0 (0 : ℝ)]
          _ ≤ (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
            have hnn1 : 0 ≤ M0 + M4 := add_nonneg (le_max_right _ _) (le_max_right _ _)
            have hnn2 : 0 ≤ 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by positivity
            have h12 : 0 ≤ (M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ))) := mul_nonneg hnn1 hnn2
            calc (M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ)))
                ≤ ((M0 + M4) * (16 * (1 + ‖x‖) ^ (-(4 : ℝ)))) * (1 + R0) ^ 4 := le_mul_of_one_le_right h12 hR1
              _ = (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring
    have hlim_sq : Tendsto (fun v : R3 => ∫ x : R3, ‖ψ (x + v) - ψ (x + v₀)‖ ^ 2) (𝓝 v₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence (fun x => Bdom * (1 + ‖x‖) ^ (-(8 : ℝ)))
        (Eventually.of_forall fun v => (((ψ.continuous.comp (continuous_id.add continuous_const)).sub
          (ψ.continuous.comp (continuous_id.add continuous_const))).norm.pow 2).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.closedBall_mem_nhds v₀ zero_lt_one) fun v hv => Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := hpt_bd v hv x
          have h2 := hpt_bd v₀ (Metric.mem_closedBall_self zero_le_one) x
          have hsub : ‖ψ (x + v) - ψ (x + v₀)‖ ≤ 2 * (M0 + M4) * (1 + R0) ^ 4 * 16 * (1 + ‖x‖) ^ (-(4 : ℝ)) :=
            (norm_sub_le _ _).trans (by linarith)
          have hsq' := pow_le_pow_left₀ (norm_nonneg _) hsub 2
          refine hsq'.trans (le_of_eq ?_)
          dsimp only [Bdom]
          rw [mul_pow, ← rpow_natCast ((1 + ‖x‖) ^ (-(4 : ℝ))) 2, ← rpow_mul (by positivity)]
          norm_num)
        hdom_int
        (Eventually.of_forall fun x => by
          have hc : Tendsto (fun v : R3 => ψ (x + v) - ψ (x + v₀)) (𝓝 v₀) (𝓝 0) := by
            have h1 : Continuous (fun v : R3 => ψ (x + v)) := ψ.continuous.comp (continuous_const.add continuous_id)
            simpa using (h1.tendsto v₀).sub_const (ψ (x + v₀))
          simpa using (hc.norm).pow 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun v => ?_
    dsimp only [Function.comp_apply]; rw [← hsq v, Real.sqrt_sq (norm_nonneg _)]
  -- Extend from Schwartz functions to arbitrary `f : L2R3` by density + uniform isometry!
  rw [Metric.continuous_iff]
  intro v₀ ε hε
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.mp (hdense f) (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp (hsch ψ) v₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have h1 := hcont v hv
  rw [dist_eq_norm] at h1 hψ ⊢
  have hiso : ∀ w : R3, ‖translateL2 w f - translateL2 w (ψ.toLp 2 volume)‖ = ‖f - ψ.toLp 2 volume‖ := fun w => by
    rw [← map_sub, (translateL2 w).norm_map]
  have htri : ‖translateL2 v f - translateL2 v₀ f‖ ≤
      ‖translateL2 v f - translateL2 v (ψ.toLp 2 volume)‖ +
      ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ +
      ‖translateL2 v₀ (ψ.toLp 2 volume) - translateL2 v₀ f‖ := by
    have t1 := norm_sub_le_norm_sub_add_norm_sub (translateL2 v f) (translateL2 v (ψ.toLp 2 volume)) (translateL2 v₀ (ψ.toLp 2 volume))
    have t2 := norm_sub_le_norm_sub_add_norm_sub (translateL2 v f) (translateL2 v₀ (ψ.toLp 2 volume)) (translateL2 v₀ f)
    linarith
  calc ‖translateL2 v f - translateL2 v₀ f‖
      ≤ ‖translateL2 v f - translateL2 v (ψ.toLp 2 volume)‖ +
        ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ +
        ‖translateL2 v₀ (ψ.toLp 2 volume) - translateL2 v₀ f‖ := htri
    _ = ‖f - ψ.toLp 2 volume‖ + ‖translateL2 v (ψ.toLp 2 volume) - translateL2 v₀ (ψ.toLp 2 volume)‖ +
        ‖f - ψ.toLp 2 volume‖ := by rw [hiso v, norm_sub_rev (translateL2 v₀ (ψ.toLp 2 volume)), hiso v₀]
    _ < ε := by
        have hψ' : ‖f - ψ.toLp 2 volume‖ < ε / 3 := by simpa [SchwartzMap.toLpCLM_apply] using hψ
        linarith

end ShortTimePart2

/- ### Short-Time Part 4: Nonlinear `B8` Dispersive Bound + IVT Bootstrap -/

section ShortTimePart4

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

lemma L8_spatial_sq_le_L6_L12 (f : R3 → ℂ) (hf : Measurable f) :
    (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 8)) ^ (2 : ℝ) ≤
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 6)) ^ (4 / 3 : ℝ) *
      (∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 12)) ^ (2 / 3 : ℝ) := by
  have hconj : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
    (f := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 4)) (g := fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 4))
    (hf.norm.pow_const 4).ennreal_ofReal.aemeasurable
    (hf.norm.pow_const 4).ennreal_ofReal.aemeasurable
  have hrew_l : (fun y : R3 => ENNReal.ofReal (‖f y‖ ^ 8)) =
      fun y => ENNReal.ofReal (‖f y‖ ^ 4) * ENNReal.ofReal (‖f y‖ ^ 4) := by
    ext y; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hrew1 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 4)) ^ (3 / 2 : ℝ)) = fun y => ENNReal.ofReal (‖f y‖ ^ 6) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← rpow_natCast ‖f y‖ 4, ← rpow_mul (norm_nonneg _)]; norm_num
  have hrew2 : (fun y : R3 => (ENNReal.ofReal (‖f y‖ ^ 4)) ^ (3 : ℝ)) = fun y => ENNReal.ofReal (‖f y‖ ^ 12) := by
    ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]; congr 1; ring
  rw [hrew_l]
  have hsq := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 2)
  refine hsq.trans (le_of_eq ?_)
  rw [hrew1, hrew2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- `L^{8/3}_τ L^{4/3}_y` bound for a product `‖f‖^4 * ‖g‖`:
`(∫⁻ τ, (∫⁻ y, (‖f τ y‖^4 * ‖g τ y‖)^(4/3))^2)^3 ≤ (∫⁻ τ, (∫⁻ y, ‖f τ y‖^8)^2)^2 * (∫⁻ τ, (∫⁻ y, ‖g τ y‖^4)^2)`. -/
lemma holder_L83_L43_pow4 {E : Set ℝ} {f g : ℝ → R3 → ℂ}
    (hf : ∀ τ, Measurable (f τ)) (hg : ∀ τ, Measurable (g τ))
    (hf_τ : AEMeasurable (fun τ => (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ 8)) ^ (4 / 3 : ℝ)) (volume.restrict E))
    (hg_τ : AEMeasurable (fun τ => (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 / 3 : ℝ)) (volume.restrict E)) :
    (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 4 * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ 8)) ^ (2 : ℝ)) ^ (2 : ℝ) *
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 : ℝ)) := by
  have hpt_τ : ∀ τ : ℝ,
      (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 4 * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) ≤
        (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ 8)) ^ (4 / 3 : ℝ) *
        (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 / 3 : ℝ) := fun τ => by
    have hconj : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (f := fun y : R3 => ENNReal.ofReal (‖f τ y‖ ^ (16 / 3 : ℝ)))
      (g := fun y : R3 => ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ)))
      ((hf τ).norm.pow_const (16 / 3 : ℝ)).ennreal_ofReal.aemeasurable
      ((hg τ).norm.pow_const (4 / 3 : ℝ)).ennreal_ofReal.aemeasurable
    have hl : (fun y : R3 => ENNReal.ofReal ((‖f τ y‖ ^ 4 * ‖g τ y‖) ^ (4 / 3 : ℝ))) =
        fun y => ENNReal.ofReal (‖f τ y‖ ^ (16 / 3 : ℝ)) * ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ)) := by
      ext y; rw [← ENNReal.ofReal_mul (by positivity), mul_rpow (by positivity) (norm_nonneg _),
        ← rpow_natCast ‖f τ y‖ 4, ← rpow_mul (norm_nonneg _)]; norm_num
    have hr1 : (fun y : R3 => (ENNReal.ofReal (‖f τ y‖ ^ (16 / 3 : ℝ))) ^ (3 / 2 : ℝ)) =
        fun y => ENNReal.ofReal (‖f τ y‖ ^ 8) := by
      ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (norm_nonneg _)]; norm_num
    have hr2 : (fun y : R3 => (ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ))) ^ (3 : ℝ)) =
        fun y => ENNReal.ofReal (‖g τ y‖ ^ 4) := by
      ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (norm_nonneg _)]; norm_num
    rw [hl]
    have hsq := ENNReal.rpow_le_rpow hh (by norm_num : (0 : ℝ) ≤ 2)
    refine hsq.trans (le_of_eq ?_)
    rw [hr1, hr2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  have hconj_t : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hht := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hconj_t hf_τ hg_τ
  have hle := (lintegral_mono hpt_τ).trans hht
  have hp3 := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ 3)
  refine hp3.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 : ℝ) / (3 / 2) * 3 = 2 by norm_num, show (1 : ℝ) / 3 * 3 = 1 by norm_num, ENNReal.rpow_one]
  congr 1
  · congr 1; refine lintegral_congr fun τ => ?_
    rw [← ENNReal.rpow_mul, show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num]
  · refine lintegral_congr fun τ => ?_
    rw [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * 3 = 2 by norm_num]

/-- `L^{8/3}_τ L^{4/3}_y` bound for a triple product `‖f‖^3 * ‖w‖ * ‖g‖`:
`(∫⁻ τ, (∫⁻ y, (‖f τ y‖^3 * ‖w τ y‖ * ‖g τ y‖)^(4/3))^2)^3 ≤
  (∫⁻ τ, (∫⁻ y, ‖f τ y‖^(36/5))^(10/3)) * (∫⁻ τ, (∫⁻ y, ‖w τ y‖^12)^(2/3)) * (∫⁻ τ, (∫⁻ y, ‖g τ y‖^4)^2)`. -/
lemma holder_L83_L43_pow31 {E : Set ℝ} {f w g : ℝ → R3 → ℂ}
    (hf : ∀ τ, Measurable (f τ)) (hw : ∀ τ, Measurable (w τ)) (hg : ∀ τ, Measurable (g τ))
    (hf_τ : AEMeasurable (fun τ => (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 9 : ℝ)) (volume.restrict E))
    (hw_τ : AEMeasurable (fun τ => (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 9 : ℝ)) (volume.restrict E))
    (hg_τ : AEMeasurable (fun τ => (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 / 3 : ℝ)) (volume.restrict E)) :
    (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖ * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ)) *
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ)) *
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 : ℝ)) := by
  have hpt_τ : ∀ τ : ℝ,
      (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖ * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) ≤
        ((∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 9 : ℝ) *
         (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 9 : ℝ)) *
        (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 / 3 : ℝ) := fun τ => by
    -- First Hölder (3/2, 3) splitting (‖f‖^3 * ‖w‖)^(4/3) and ‖g‖^(4/3), then (6/5, 6) splitting ‖f‖^6 and ‖w‖^2!
    have hc1 : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hh1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc1
      (f := fun y : R3 => ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖) ^ (4 / 3 : ℝ)))
      (g := fun y : R3 => ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ)))
      (by have _ := hf τ; have _ := hw τ; fun_prop)
      (by have _ := hg τ; fun_prop)
    have hl1 : (fun y : R3 => ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖ * ‖g τ y‖) ^ (4 / 3 : ℝ))) =
        fun y => ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖) ^ (4 / 3 : ℝ)) * ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ)) := by
      ext y; rw [← ENNReal.ofReal_mul (by positivity), mul_rpow (by positivity) (norm_nonneg _)]
    have hc2 : ((6 / 5 : ℝ)).HolderConjugate (6 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    have hh2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc2
      (f := fun y : R3 => ENNReal.ofReal (‖f τ y‖ ^ 6))
      (g := fun y : R3 => ENNReal.ofReal (‖w τ y‖ ^ 2))
      (by have _ := hf τ; fun_prop)
      (by have _ := hw τ; fun_prop)
    have hmid : (fun y : R3 => (ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖) ^ (4 / 3 : ℝ))) ^ (3 / 2 : ℝ)) =
        fun y => ENNReal.ofReal (‖f τ y‖ ^ 6) * ENNReal.ofReal (‖w τ y‖ ^ 2) := by
      ext y
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (by positivity),
        show (4 / 3 : ℝ) * (3 / 2) = 2 by norm_num, rpow_ofNat, mul_pow, ← pow_mul,
        ENNReal.ofReal_mul (by positivity)]
    have hr1 : (fun y : R3 => (ENNReal.ofReal (‖f τ y‖ ^ 6)) ^ (6 / 5 : ℝ)) =
        fun y => ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ)) := by
      ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← rpow_natCast ‖f τ y‖ 6, ← rpow_mul (norm_nonneg _)]; norm_num
    have hr2 : (fun y : R3 => (ENNReal.ofReal (‖w τ y‖ ^ 2)) ^ (6 : ℝ)) =
        fun y => ENNReal.ofReal (‖w τ y‖ ^ 12) := by
      ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]; congr 1; ring
    have hr3 : (fun y : R3 => (ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ))) ^ (3 : ℝ)) =
        fun y => ENNReal.ofReal (‖g τ y‖ ^ 4) := by
      ext y; rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← rpow_mul (norm_nonneg _)]; norm_num
    rw [hl1]
    have hstep1 : ∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖) ^ (4 / 3 : ℝ)) * ENNReal.ofReal (‖g τ y‖ ^ (4 / 3 : ℝ)) ≤
        ((∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (5 / 6 : ℝ) *
         (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (1 / 6 : ℝ)) ^ (2 / 3 : ℝ) *
        (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (1 / 3 : ℝ) := by
      refine hh1.trans ?_
      rw [hmid, hr3, show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]
      refine mul_le_mul' (ENNReal.rpow_le_rpow (hh2.trans (le_of_eq ?_)) (by norm_num)) le_rfl
      rw [hr1, hr2, show (1 : ℝ) / (6 / 5) = 5 / 6 by norm_num]
    have hsq := ENNReal.rpow_le_rpow hstep1 (by norm_num : (0 : ℝ) ≤ 2)
    refine hsq.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (5 / 6 : ℝ) * ((2 / 3) * 2) = 10 / 9 by norm_num,
      show (1 / 6 : ℝ) * ((2 / 3) * 2) = 2 / 9 by norm_num,
      show (1 / 3 : ℝ) * 2 = 2 / 3 by norm_num]
  -- Time Hölder: first (3/2, 3), then (2, 2)!
  have hc1 : ((3 / 2 : ℝ)).HolderConjugate (3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hht1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hc1 (hf_τ.mul hw_τ) hg_τ
  have hc2 : ((2 : ℝ)).HolderConjugate (2 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have hht2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict E) hc2
    (hf_τ.pow_const (3 / 2 : ℝ)) (hw_τ.pow_const (3 / 2 : ℝ))
  have hle1 : ∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖ * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) ≤
      ((∫⁻ τ in E, ((∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 9 : ℝ) *
          (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 9 : ℝ)) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) *
      (∫⁻ τ in E, ((∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 / 3 : ℝ)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
    refine (lintegral_mono hpt_τ).trans (hht1.trans (le_of_eq ?_))
    rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num]; rfl
  have hmid_t : ∫⁻ τ in E, ((∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 9 : ℝ) *
        (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 9 : ℝ)) ^ (3 / 2 : ℝ) ≤
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ)) ^ (1 / 2 : ℝ) *
      (∫⁻ τ in E, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
    have heq : (fun τ => ((∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 9 : ℝ) *
        (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 9 : ℝ)) ^ (3 / 2 : ℝ)) =
        fun τ => ((∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 9 : ℝ)) ^ (3 / 2 : ℝ) *
          ((∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 9 : ℝ)) ^ (3 / 2 : ℝ) := by
      ext τ; exact ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [heq]
    refine hht2.trans (le_of_eq ?_)
    congr 1
    · congr 1; refine lintegral_congr fun τ => by rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (10 / 9 : ℝ) * ((3 / 2) * 2) = 10 / 3 by norm_num]
    · congr 1; refine lintegral_congr fun τ => by rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 / 9 : ℝ) * ((3 / 2) * 2) = 2 / 3 by norm_num]
  have hp3 := ENNReal.rpow_le_rpow (hle1.trans (mul_le_mul' (ENNReal.rpow_le_rpow hmid_t (by norm_num)) le_rfl)) (by norm_num : (0 : ℝ) ≤ 3)
  refine hp3.trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * ((2 / 3) * 3) = 1 by norm_num,
    show (1 / 3 : ℝ) * 3 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.rpow_one]
  congr 1; refine lintegral_congr fun τ => by rw [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * 3 = 2 by norm_num]

/-- Elementary IVT bootstrap lemma: if `f : ℝ → ℝ` is continuous on `Icc c d`, `f c = 0`,
`0 ≤ f t`, and `f t ≤ A + (1/4) * f t + B * f t ^ 2 + C * f t ^ 3` on `Icc c d`,
with `0 ≤ A`, `0 ≤ B`, `0 ≤ C`, and `3 * A ≤ min 1 (1 / (4 * (B + C + 1)))`, then `f d ≤ 3 * A`. -/
lemma ivt_cubic_bootstrap {c d A B C : ℝ} (hcd : c ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA_small : 3 * A ≤ min 1 (1 / (4 * (B + C + 1))))
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc c d)) (hfc : f c = 0)
    (hf_nn : ∀ t ∈ Icc c d, 0 ≤ f t)
    (hf_ineq : ∀ t ∈ Icc c d, f t ≤ A + (1 / 4) * f t + B * f t ^ 2 + C * f t ^ 3) :
    f d ≤ 3 * A := by
  by_contra hgt; push_neg at hgt
  have hBC_pos : 0 < B + C + 1 := by linarith
  by_cases hA0 : A = 0
  · subst hA0
    have hfd_pos : 0 < f d := by linarith
    set y : ℝ := min (f d) (min 1 (1 / (4 * (B + C + 1))))
    have hy_pos : 0 < y := lt_min hfd_pos (lt_min zero_lt_one (by positivity))
    have hy_le1 : y ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hy_le_inv : y ≤ 1 / (4 * (B + C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hy_mem : y ∈ Icc (f c) (f d) := ⟨by rw [hfc]; exact hy_pos.le, min_le_left _ _⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hcd hf_cont hy_mem
    have hineq := hf_ineq t ht; rw [hft] at hineq
    have hy2 : y ^ 2 ≤ y := by nlinarith
    have hy3 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have hquad : B * y ^ 2 + C * y ^ 3 ≤ (1 / 4) * y := by
      have h1 : B * y ^ 2 + C * y ^ 3 ≤ (B + C) * y ^ 2 := by nlinarith
      have h2 : (B + C) * y ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left hy_le_inv (by linarith : 0 ≤ B + C)
        have hlt : (B + C) * (1 / (4 * (B + C + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hmul.trans hlt
      nlinarith
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmem : 3 * A ∈ Icc (f c) (f d) := ⟨by rw [hfc]; linarith, hgt.le⟩
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hcd hf_cont hmem
    have hineq := hf_ineq t ht; rw [hft] at hineq
    have h3A_le1 : 3 * A ≤ 1 := hA_small.trans (min_le_left _ _)
    have h3A_inv : 3 * A ≤ 1 / (4 * (B + C + 1)) := hA_small.trans (min_le_right _ _)
    have h3A_sq : (3 * A) ^ 3 ≤ (3 * A) ^ 2 := by nlinarith [sq_nonneg (3 * A)]
    have hquad : B * (3 * A) ^ 2 + C * (3 * A) ^ 3 ≤ (1 / 4) * (3 * A) := by
      have h1 : B * (3 * A) ^ 2 + C * (3 * A) ^ 3 ≤ (B + C) * (3 * A) ^ 2 := by nlinarith
      have h2 : (B + C) * (3 * A) ≤ 1 / 4 := by
        have hmul := mul_le_mul_of_nonneg_left h3A_inv (by linarith : 0 ≤ B + C)
        have hlt : (B + C) * (1 / (4 * (B + C + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact hmul.trans hlt
      nlinarith
    linarith

end ShortTimePart4


/- ### Short-Time Part 5: `B8_nonlinear_duhamel_bound` -/

section ShortTimePart5

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

/-- `Fin 6` sum `rpow` bound: `(∑ i : Fin 6, a i) ^ p ≤ ofR (6 ^ p) * ∑ i, (a i) ^ p` for `0 ≤ p`. -/
lemma fin6_sum_rpow_le (a : Fin 6 → ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    (∑ i : Fin 6, a i) ^ p ≤ ENNReal.ofReal ((6 : ℝ) ^ p) * ∑ i : Fin 6, (a i) ^ p := by
  set M : ℝ≥0∞ := Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ a
  have hle : ∀ i : Fin 6, a i ≤ M := fun i => Finset.le_sup' a (Finset.mem_univ i)
  have hsum_le : ∑ i : Fin 6, a i ≤ ENNReal.ofReal 6 * M := by
    calc ∑ i : Fin 6, a i ≤ ∑ _i : Fin 6, M := Finset.sum_le_sum fun i _ => hle i
      _ = 6 * M := by simp
      _ = ENNReal.ofReal 6 * M := by rw [ENNReal.ofReal_ofNat]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ 0⟩ a
  have hM_le : M ^ p ≤ ∑ i : Fin 6, (a i) ^ p := by
    dsimp only [M]; rw [hi₀]
    exact Finset.single_le_sum (f := fun i : Fin 6 => (a i) ^ p) (fun _ _ => zero_le) (Finset.mem_univ i₀)
  calc (∑ i : Fin 6, a i) ^ p
      ≤ (ENNReal.ofReal 6 * M) ^ p := ENNReal.rpow_le_rpow hsum_le hp
    _ = ENNReal.ofReal ((6 : ℝ) ^ p) * M ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp]
    _ ≤ ENNReal.ofReal ((6 : ℝ) ^ p) * ∑ i : Fin 6, (a i) ^ p := mul_le_mul' le_rfl hM_le

/-- Joint continuity of `(t, h) ↦ translateL2 h (F t)` on `E ×ˢ univ` when `F` is continuous on `E`. -/
lemma continuousOn_translateL2_prod {E : Set ℝ} {F : ℝ → L2R3} (hF : ContinuousOn F E) :
    ContinuousOn (fun p : ℝ × R3 => translateL2 p.2 (F p.1)) (E ×ˢ univ) := by
  intro ⟨t₀, h₀⟩ hp₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hF_c⟩ := Metric.continuousWithinAt_iff.mp (hF t₀ hp₀.1) (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hT_c⟩ := Metric.continuousAt_iff.mp ((continuous_translateL2_apply (F t₀)).continuousAt) (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, h⟩ hp hdist => ?_⟩
  have hdt : dist t t₀ < δ₁ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdh : dist h h₀ < δ₂ := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have h1 := hF_c hp.1 hdt
  have h2 := hT_c hdh
  rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖translateL2 h (F t) - translateL2 h₀ (F t₀)‖
      ≤ ‖translateL2 h (F t) - translateL2 h (F t₀)‖ + ‖translateL2 h (F t₀) - translateL2 h₀ (F t₀)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖F t - F t₀‖ + ‖translateL2 h (F t₀) - translateL2 h₀ (F t₀)‖ := by
        rw [← map_sub, (translateL2 h).norm_map]
    _ < ε := by linarith

/-- Tonelli swap for `∫⁻ t in E, ∫⁻ h : R3, ofR (‖h‖^(-7)) * (L2LrNorm 4 (translateL2 h (F t) - F t)) ^ 8`. -/
lemma lintegral_swap_B8_L2 {E : Set ℝ} (hE : MeasurableSet E) {F : ℝ → L2R3} (hF : ContinuousOn F E) :
    ∫⁻ t in E, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * (L2LrNorm 4 (translateL2 h (F t) - F t)) ^ (8 : ℝ) =
      ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * ∫⁻ t in E, (L2LrNorm 4 (translateL2 h (F t) - F t)) ^ (8 : ℝ) := by
  have hc : ContinuousOn (fun p : ℝ × R3 => translateL2 p.2 (F p.1) - F p.1) (E ×ˢ univ) :=
    (continuousOn_translateL2_prod hF).sub (hF.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  have hsm : AEStronglyMeasurable (fun p : ℝ × R3 => translateL2 p.2 (F p.1) - F p.1) ((volume.restrict E).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × R3 => translateL2 p.2 (F p.1) - F p.1) (volume.restrict (E ×ˢ (Set.univ : Set R3))) :=
      hc.aestronglyMeasurable (hE.prod MeasurableSet.univ)
    rwa [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at h1
  have ham_norm : AEMeasurable (fun p : ℝ × R3 => (L2LrNorm 4 (translateL2 p.2 (F p.1) - F p.1)) ^ (8 : ℝ))
      ((volume.restrict E).prod volume) := by
    refine ((measurable_L2LrNorm_comp (by norm_num : (0 : ℝ) < 4) hsm.stronglyMeasurable_mk).pow_const (8 : ℝ)).aemeasurable.congr ?_
    exact hsm.ae_eq_mk.symm.mono fun p hp => by dsimp only at hp ⊢; rw [hp]
  have ham : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal (‖p.2‖ ^ (-(7 : ℝ))) *
      (L2LrNorm 4 (translateL2 p.2 (F p.1) - F p.1)) ^ (8 : ℝ)) ((volume.restrict E).prod volume) :=
    ((continuous_snd.norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal.aemeasurable).mul ham_norm
  rw [lintegral_lintegral_swap ham]
  refine lintegral_congr fun h => ?_
  exact lintegral_const_mul' (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) _ ENNReal.ofReal_ne_top

set_option maxHeartbeats 800000 in
/-- Nonlinear Duhamel `B8` bound on `[c, d]` and its free propagation on `[-l, l]`,
using `dispersive_L8_L4_retarded` / `dispersive_L8_L4_free` and `quintic_diff_delta_h`. -/
lemma B8_nonlinear_duhamel_bound :
    ∃ C_nl : ℝ, 0 < C_nl ∧
      ∀ (C_emb : ℝ), 0 < C_emb →
        (∀ f : SchwartzMap R3 ℂ, ∫⁻ y : R3, ENNReal.ofReal (‖f y‖ ^ 12) ≤
          ENNReal.ofReal C_emb *
            (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
              (∫⁻ y : R3, ENNReal.ofReal (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)) ^ (3 / 2 : ℝ)) →
      ∀ (l c d t₁ : ℝ), 0 < l → c ≤ d → t₁ ∈ Icc c d →
      ∀ (u1 u0 : ℝ → R3 → ℂ),
        ContinuousOn (Function.uncurry u1) (Icc c d ×ˢ univ) →
        ContinuousOn (Function.uncurry u0) (Icc c d ×ˢ univ) →
        (∀ τ ∈ Icc c d, ∃ f : SchwartzMap R3 ℂ, u1 τ = f) →
        (∀ τ ∈ Icc c d, ∃ f : SchwartzMap R3 ℂ, u0 τ = f) →
      ∀ (NdiffL2 : ℝ → L2R3),
        IntegrableOn NdiffL2 (Icc c d) volume →
        (∀ τ ∈ Icc c d, (NdiffL2 τ : R3 → ℂ) =ᵐ[volume] fun x =>
          ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x - ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x) →
      ∀ (K6 : ℝ), 0 ≤ K6 →
        (∀ τ ∈ Icc c d,
          ∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ 6) ≤ ENNReal.ofReal K6 ∧
          ∫⁻ y : R3, ENNReal.ofReal (‖u1 τ y - u0 τ y‖ ^ 6) ≤ ENNReal.ofReal K6) →
        let w : ℝ → R3 → ℂ := fun τ y => u1 τ y - u0 τ y
        let L10_u0 : ℝ≥0∞ := ∫⁻ τ in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ 10)
        let B8_u0 : ℝ≥0∞ := ∫⁻ τ in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ (y + h) - u0 τ y‖ ^ 4)) ^ (2 : ℝ)
        let B8_w : ℝ≥0∞ := ∫⁻ τ in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖w τ (y + h) - w τ y‖ ^ 4)) ^ (2 : ℝ)
        let RHS : ℝ≥0∞ := ENNReal.ofReal C_nl * (
          ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
          ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_u0 * B8_w +
          ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ) +
          ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ))
        let Nduh : ℝ → L2R3 := fun t => -Complex.I • schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ))
        (∫⁻ t in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (L2LrNorm 4 (translateL2 h (Nduh t) - Nduh t)) ^ (8 : ℝ) ≤ RHS) ∧
        (∀ t₂ ∈ Icc c d, ∫⁻ t in Icc (-l) l, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (L2LrNorm 4 (translateL2 h (schrodL2 (t - t₂) (Nduh t₂)) - schrodL2 (t - t₂) (Nduh t₂))) ^ (8 : ℝ) ≤ RHS) := by
  obtain ⟨C_d1, hCd1_pos, hdisp_ret⟩ := dispersive_L8_L4_retarded
  obtain ⟨C_d2, hCd2_pos, hdisp_free⟩ := dispersive_L8_L4_free
  set Cd : ℝ := max C_d1 C_d2
  have hCd_pos : 0 < Cd := lt_of_lt_of_le hCd1_pos (le_max_left _ _)
  set C_nl : ℝ := 2 * Cd ^ 8 * 400 ^ 8 * 6 ^ 17
  refine ⟨C_nl, by positivity, fun C_emb hCemb hB12 l c d t₁ hl hcd ht₁ u1 u0 hu1_c hu0_c hu1_s hu0_s NdiffL2 hN_int hN_ae K6 hK6 hL6 => ?_⟩
  dsimp only
  let w : ℝ → R3 → ℂ := fun τ y => u1 τ y - u0 τ y
  set L10_u0 : ℝ≥0∞ := ∫⁻ τ in Icc c d, ∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ 10)
  set B8_u0 : ℝ≥0∞ := ∫⁻ τ in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ (y + h) - u0 τ y‖ ^ 4)) ^ (2 : ℝ)
  set B8_w : ℝ≥0∞ := ∫⁻ τ in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
    (∫⁻ y : R3, ENNReal.ofReal (‖w τ (y + h) - w τ y‖ ^ 4)) ^ (2 : ℝ)
  let Nduh : ℝ → L2R3 := fun t => -Complex.I • schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ))
  let Fh : R3 → ℝ → L2R3 := fun h τ => translateL2 h (NdiffL2 τ) - NdiffL2 τ
  have hFh_int : ∀ h : R3, IntegrableOn (Fh h) (Icc c d) volume := fun h =>
    ((translateL2 h).toContinuousLinearMap.integrable_comp hN_int).sub hN_int
  have hFh_ae : ∀ (h : R3) (τ : ℝ), τ ∈ Icc c d → ((Fh h τ : L2R3) : R3 → ℂ) =ᵐ[volume] fun y =>
      (((‖u1 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u1 τ (y + h) - ((‖u0 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u0 τ (y + h)) -
      (((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y) := fun h τ hτ => by
    filter_upwards [Lp.coeFn_sub (translateL2 h (NdiffL2 τ)) (NdiffL2 τ),
      translateL2_ae_eq_of_ae_eq h (hN_ae τ hτ), hN_ae τ hτ] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hw_c : ContinuousOn (Function.uncurry w) (Icc c d ×ˢ univ) := hu1_c.sub hu0_c
  -- Helper: spatial lintegral of a continuous function on Icc c d × R3 is AEMeasurable on Icc c d
  have hm_sp : ∀ {g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) →
      ∀ (p : ℝ), 0 ≤ p → AEMeasurable (fun τ : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ p)) (volume.restrict (Icc c d)) := fun {g} hg p hp => by
    have h1 : AEStronglyMeasurable (fun q : ℝ × R3 => ‖Function.uncurry g q‖ ^ p)
        (volume.restrict (Icc c d ×ˢ (Set.univ : Set R3))) :=
      (hg.norm.rpow_const fun _ _ => Or.inr hp).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at h1
    exact h1.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  have hm_sp_nat : ∀ {g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) →
      ∀ (n : ℕ), AEMeasurable (fun τ : ℝ => ∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ n)) (volume.restrict (Icc c d)) := fun {g} hg n => by
    have h1 : AEStronglyMeasurable (fun q : ℝ × R3 => ‖Function.uncurry g q‖ ^ n)
        (volume.restrict (Icc c d ×ˢ (Set.univ : Set R3))) :=
      (hg.norm.pow n).aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at h1
    exact h1.aemeasurable.ennreal_ofReal.lintegral_prod_right'
  -- Helper: spatial measurability on Icc c d
  have hm_x : ∀ {g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) →
      ∀ τ ∈ Icc c d, Measurable (g τ) := fun {g} hg τ hτ => by
    have h1 : ContinuousOn (fun y : R3 => Function.uncurry g (τ, y)) Set.univ :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hτ, Set.mem_univ y⟩)
    exact (continuousOn_univ.mp h1).measurable
  -- Helper: B8 Tonelli swap for continuous g on Icc c d × R3
  have hB8_swap : ∀ {g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) →
      ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖g τ (y + h) - g τ y‖ ^ 4)) ^ (2 : ℝ) =
        ∫⁻ τ in Icc c d, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖g τ (y + h) - g τ y‖ ^ 4)) ^ (2 : ℝ) := fun {g} hg => by
    have hc3 : ContinuousOn (fun q : (ℝ × R3) × R3 => ‖g q.1.1 (q.2 + q.1.2) - g q.1.1 q.2‖ ^ 4)
        ((Icc c d ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) := by
      have hg1 : ContinuousOn (fun q : (ℝ × R3) × R3 => g q.1.1 (q.2 + q.1.2))
          ((Icc c d ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
        hg.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.add (continuous_snd.comp continuous_fst))).continuousOn
          (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
      have hg2 : ContinuousOn (fun q : (ℝ × R3) × R3 => g q.1.1 q.2)
          ((Icc c d ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
        hg.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
          (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
      exact (hg1.sub hg2).norm.pow 4
    have hsm3 : AEStronglyMeasurable (fun q : (ℝ × R3) × R3 => ‖g q.1.1 (q.2 + q.1.2) - g q.1.1 q.2‖ ^ 4)
        (((volume.restrict (Icc c d)).prod volume).prod volume) := by
      have h1 : AEStronglyMeasurable (fun q : (ℝ × R3) × R3 => ‖g q.1.1 (q.2 + q.1.2) - g q.1.1 q.2‖ ^ 4)
          (volume.restrict ((Icc c d ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3))) :=
        hc3.aestronglyMeasurable ((measurableSet_Icc.prod MeasurableSet.univ).prod MeasurableSet.univ)
      rwa [show (volume : Measure ((ℝ × R3) × R3)) = (volume.prod volume).prod volume from rfl,
        ← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ] at h1
    have ham_in : AEMeasurable (fun p : ℝ × R3 => ENNReal.ofReal (‖p.2‖ ^ (-(7 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖g p.1 (y + p.2) - g p.1 y‖ ^ 4)) ^ (2 : ℝ))
        ((volume.restrict (Icc c d)).prod volume) :=
      ((continuous_snd.norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal.aemeasurable).mul
        (hsm3.aemeasurable.ennreal_ofReal.lintegral_prod_right'.pow_const (2 : ℝ))
    symm
    rw [lintegral_lintegral_swap ham_in]
    refine lintegral_congr fun h => lintegral_const_mul' (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ)))) _ ENNReal.ofReal_ne_top
  -- 1. Key time-integrated norms of u0 and w (independent of h!)
  have hI_u0_8 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ 8)) ^ (2 : ℝ) ≤ ENNReal.ofReal K6 * L10_u0 := by
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ =>
      (L8_spatial_sq_le_L6_L10 (u0 τ) (hm_x hu0_c τ hτ)).trans (mul_le_mul' (hL6 τ hτ).1 le_rfl))).trans (le_of_eq ?_)
    exact lintegral_const_mul' (ENNReal.ofReal K6) _ ENNReal.ofReal_ne_top
  have hI_u0_365 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ) ≤
      ENNReal.ofReal (K6 ^ (7 / 3 : ℝ)) * L10_u0 := by
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ =>
      (L36_5_spatial_le_L6_L10 (u0 τ) (hm_x hu0_c τ hτ)).trans (mul_le_mul'
        ((ENNReal.rpow_le_rpow (hL6 τ hτ).1 (by norm_num)).trans (le_of_eq (ENNReal.ofReal_rpow_of_nonneg hK6 (by norm_num))))
        le_rfl))).trans (le_of_eq ?_)
    exact lintegral_const_mul' (ENNReal.ofReal (K6 ^ (7 / 3 : ℝ))) _ ENNReal.ofReal_ne_top
  have hI_w_12 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ) ≤
      ENNReal.ofReal (C_emb ^ (2 / 3 : ℝ)) * B8_w := by
    have hpt : ∀ τ ∈ Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ) ≤
        ENNReal.ofReal (C_emb ^ (2 / 3 : ℝ)) * (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ y : R3, ENNReal.ofReal (‖w τ (y + h) - w τ y‖ ^ 4)) ^ (2 : ℝ)) := fun τ hτ => by
      obtain ⟨f1, hf1⟩ := hu1_s τ hτ; obtain ⟨f0, hf0⟩ := hu0_s τ hτ
      have hw_eq : w τ = (f1 - f0 : SchwartzMap R3 ℂ) := by ext y; simp [w, hf1, hf0]
      have h12' : ∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12) ≤
          ENNReal.ofReal C_emb * (∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ y : R3, ENNReal.ofReal (‖w τ (y + h) - w τ y‖ ^ 4)) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [hw_eq]; exact hB12 (f1 - f0)
      have hp := ENNReal.rpow_le_rpow h12' (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hCemb.le (by norm_num),
        ← ENNReal.rpow_mul, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num, ENNReal.rpow_one] at hp
      exact hp
    refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    exact lintegral_const_mul' (ENNReal.ofReal (C_emb ^ (2 / 3 : ℝ))) _ ENNReal.ofReal_ne_top
  have hI_w_8 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 8)) ^ (2 : ℝ) ≤
      ENNReal.ofReal (K6 ^ (4 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * B8_w := by
    have h1 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 8)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (K6 ^ (4 / 3 : ℝ)) * ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ) := by
      refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun τ hτ =>
        (L8_spatial_sq_le_L6_L12 (w τ) (hm_x hw_c τ hτ)).trans (mul_le_mul'
          ((ENNReal.rpow_le_rpow (hL6 τ hτ).2 (by norm_num)).trans (le_of_eq (ENNReal.ofReal_rpow_of_nonneg hK6 (by norm_num))))
          le_rfl))).trans (le_of_eq ?_)
      exact lintegral_const_mul' (ENNReal.ofReal (K6 ^ (4 / 3 : ℝ))) _ ENNReal.ofReal_ne_top
    refine h1.trans ((mul_le_mul' le_rfl hI_w_12).trans (le_of_eq ?_))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  -- 2. Pointwise-in-h source bound: (∫⁻ τ in Icc c d, L2LrNorm (4/3) (Fh h τ) ^ (8/3)) ^ 3 ≤ ...
  have hsrc_h : ∀ h : R3,
      (∫⁻ τ in Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (400 ^ 8 * 6 ^ 17) * (
          (ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) +
            ENNReal.ofReal (2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ)) *
            (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ (y + h) - w τ y‖ ^ 4)) ^ (2 : ℝ)) +
          (ENNReal.ofReal (2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w +
            ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ)) *
            (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ (y + h) - u0 τ y‖ ^ 4)) ^ (2 : ℝ))) := by
    intro h
    -- Define the 6 nonnegative terms A : Fin 6 → ℝ → R3 → ℝ
    let dw : ℝ → R3 → ℂ := fun τ y => w τ (y + h) - w τ y
    let du : ℝ → R3 → ℂ := fun τ y => u0 τ (y + h) - u0 τ y
    let u0s : ℝ → R3 → ℂ := fun τ y => u0 τ (y + h)
    let ws : ℝ → R3 → ℂ := fun τ y => w τ (y + h)
    let A : Fin 6 → ℝ → R3 → ℝ := fun i τ y => match i with
      | 0 => ‖u0s τ y‖ ^ 4 * ‖dw τ y‖
      | 1 => ‖ws τ y‖ ^ 4 * ‖dw τ y‖
      | 2 => ‖w τ y‖ ^ 4 * ‖dw τ y‖
      | 3 => ‖u0s τ y‖ ^ 3 * ‖w τ y‖ * ‖du τ y‖
      | 4 => ‖u0 τ y‖ ^ 3 * ‖w τ y‖ * ‖du τ y‖
      | 5 => ‖w τ y‖ ^ 4 * ‖du τ y‖
    have hA_nn : ∀ i τ y, 0 ≤ A i τ y := fun i τ y => by fin_cases i <;> dsimp only [A] <;> positivity
    -- Bound (L2LrNorm (4/3) (Fh h τ))^(8/3) ≤ ofR (400^(8/3) * 6^(14/3)) * ∑ i, (∫⁻ y, ofR ((A i τ y)^(4/3)))^2
    have hpt_τ : ∀ τ ∈ Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ) ≤
        ENNReal.ofReal (400 ^ (8 / 3 : ℝ) * 6 ^ (14 / 3 : ℝ)) *
          ∑ i : Fin 6, (∫⁻ y : R3, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) := fun τ hτ => by
      rw [L2LrNorm_eq_of_ae_eq (hFh_ae h τ hτ), ← ENNReal.rpow_mul, show (1 / (4 / 3) : ℝ) * (8 / 3) = 2 by norm_num]
      have hpt_y : ∀ y : R3, ENNReal.ofReal (‖(((‖u1 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u1 τ (y + h) - ((‖u0 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u0 τ (y + h)) -
            (((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y)‖ ^ (4 / 3 : ℝ)) ≤
          ENNReal.ofReal (400 ^ (4 / 3 : ℝ) * 6 ^ (4 / 3 : ℝ)) * ∑ i : Fin 6, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ)) := fun y => by
        have hq := quintic_diff_delta_h (u0 τ (y + h)) (u0 τ y) (w τ (y + h)) (w τ y)
        have h1 : u0 τ (y + h) + w τ (y + h) = u1 τ (y + h) := by dsimp only [w]; ring
        have h2 : u0 τ y + w τ y = u1 τ y := by dsimp only [w]; ring
        rw [h1, h2] at hq
        have hsum_eq : (‖u0 τ (y + h)‖ ^ 4 + ‖w τ (y + h)‖ ^ 4 + ‖w τ y‖ ^ 4) * ‖w τ (y + h) - w τ y‖ +
            (‖u0 τ (y + h)‖ ^ 3 + ‖u0 τ y‖ ^ 3 + ‖w τ y‖ ^ 3) * ‖w τ y‖ * ‖u0 τ (y + h) - u0 τ y‖ =
            ∑ i : Fin 6, A i τ y := by
          rw [Fin.sum_univ_six]; dsimp only [A, u0s, ws, dw, du]; ring
        rw [hsum_eq] at hq
        have hr1 : ENNReal.ofReal (‖(((‖u1 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u1 τ (y + h) - ((‖u0 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u0 τ (y + h)) -
              (((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y)‖ ^ (4 / 3 : ℝ)) ≤
            ENNReal.ofReal (400 ^ (4 / 3 : ℝ)) * (∑ i : Fin 6, ENNReal.ofReal (A i τ y)) ^ (4 / 3 : ℝ) := by
          refine (ENNReal.ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) hq (by norm_num))).trans (le_of_eq ?_)
          rw [mul_rpow (by norm_num) (Finset.sum_nonneg fun i _ => hA_nn i τ y),
            ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ => hA_nn i τ y) (by norm_num),
            ENNReal.ofReal_sum_of_nonneg fun i _ => hA_nn i τ y]
        refine hr1.trans ((mul_le_mul' le_rfl (fin6_sum_rpow_le (fun i => ENNReal.ofReal (A i τ y)) (by norm_num))).trans (le_of_eq ?_))
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; refine Finset.sum_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg (hA_nn i τ y) (by norm_num)
      have hlint : ∫⁻ y : R3, ENNReal.ofReal (‖(((‖u1 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u1 τ (y + h) - ((‖u0 τ (y + h)‖ ^ 4 : ℝ) : ℂ) * u0 τ (y + h)) -
            (((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y)‖ ^ (4 / 3 : ℝ)) ≤
          ENNReal.ofReal (400 ^ (4 / 3 : ℝ) * 6 ^ (4 / 3 : ℝ)) * ∑ i : Fin 6, ∫⁻ y : R3, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ)) := by
        refine (lintegral_mono hpt_y).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        have hAm : ∀ i : Fin 6, Measurable (fun y : R3 => ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ))) := fun i => by
          have hu0m := hm_x hu0_c τ hτ; have hwm := hm_x hw_c τ hτ
          have hu0sm : Measurable (u0s τ) := hu0m.comp (measurable_id.add measurable_const)
          have hwsm : Measurable (ws τ) := hwm.comp (measurable_id.add measurable_const)
          fin_cases i <;> dsimp only [A, dw, du]
          · exact (((hu0sm.norm.pow_const 4).mul (hwsm.sub hwm).norm).pow_const (4 / 3 : ℝ)).ennreal_ofReal
          · exact (((hwsm.norm.pow_const 4).mul (hwsm.sub hwm).norm).pow_const (4 / 3 : ℝ)).ennreal_ofReal
          · exact (((hwm.norm.pow_const 4).mul (hwsm.sub hwm).norm).pow_const (4 / 3 : ℝ)).ennreal_ofReal
          · exact ((((hu0sm.norm.pow_const 3).mul hwm.norm).mul (hu0sm.sub hu0m).norm).pow_const (4 / 3 : ℝ)).ennreal_ofReal
          · exact ((((hu0m.norm.pow_const 3).mul hwm.norm).mul (hu0sm.sub hu0m).norm).pow_const (4 / 3 : ℝ)).ennreal_ofReal
          · exact (((hwm.norm.pow_const 4).mul (hu0sm.sub hu0m).norm).pow_const (4 / 3 : ℝ)).ennreal_ofReal
        exact (lintegral_finset_sum Finset.univ fun i _ => hAm i).le
      have hsq := ENNReal.rpow_le_rpow hlint (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hsq
      refine hsq.trans ((mul_le_mul' le_rfl (fin6_sum_rpow_le (fun i => ∫⁻ y : R3, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ))) (by norm_num))).trans (le_of_eq ?_))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num), ← rpow_mul (by norm_num),
        mul_assoc, ← rpow_add (by norm_num : (0 : ℝ) < 6)]; norm_num
    have hu0s_c : ContinuousOn (Function.uncurry u0s) (Icc c d ×ˢ univ) :=
      hu0_c.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    have hws_c : ContinuousOn (Function.uncurry ws) (Icc c d ×ˢ univ) :=
      hw_c.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    have hdw_c : ContinuousOn (Function.uncurry dw) (Icc c d ×ˢ univ) := hws_c.sub hw_c
    have hdu_c : ContinuousOn (Function.uncurry du) (Icc c d ×ˢ univ) := hu0s_c.sub hu0_c
    -- Integrate in τ over Icc c d and raise to ^ 3!
    have hτ_int : (∫⁻ τ in Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (400 ^ 8 * 6 ^ 17) *
          ∑ i : Fin 6, (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) := by
      have h1 : ∫⁻ τ in Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ) ≤
          ENNReal.ofReal (400 ^ (8 / 3 : ℝ) * 6 ^ (14 / 3 : ℝ)) *
            ∑ i : Fin 6, ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) := by
        refine (setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall hpt_τ)).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl ?_
        have hAi_am : ∀ i : Fin 6, AEMeasurable (fun τ : ℝ => (∫⁻ y : R3, ENNReal.ofReal ((A i τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ))
            (volume.restrict (Icc c d)) := fun i => by
          have hc : ContinuousOn (fun q : ℝ × R3 => (A i q.1 q.2) ^ (4 / 3 : ℝ)) (Icc c d ×ˢ univ) := by
            have hA_c : ContinuousOn (fun q : ℝ × R3 => A i q.1 q.2) (Icc c d ×ˢ univ) := by
              fin_cases i <;> dsimp only [A]
              · exact (hu0s_c.norm.pow 4).mul hdw_c.norm
              · exact (hws_c.norm.pow 4).mul hdw_c.norm
              · exact (hw_c.norm.pow 4).mul hdw_c.norm
              · exact ((hu0s_c.norm.pow 3).mul hw_c.norm).mul hdu_c.norm
              · exact ((hu0_c.norm.pow 3).mul hw_c.norm).mul hdu_c.norm
              · exact (hw_c.norm.pow 4).mul hdu_c.norm
            exact hA_c.rpow_const fun _ _ => Or.inr (by norm_num)
          have hsm : AEStronglyMeasurable (fun q : ℝ × R3 => (A i q.1 q.2) ^ (4 / 3 : ℝ))
              (volume.restrict (Icc c d ×ˢ (Set.univ : Set R3))) :=
            hc.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
          rw [show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl, ← Measure.restrict_prod_eq_prod_univ] at hsm
          exact hsm.aemeasurable.ennreal_ofReal.lintegral_prod_right'.pow_const (2 : ℝ)
        exact (lintegral_finset_sum' Finset.univ fun i _ => hAi_am i).le
      have hp3 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 3)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at hp3
      refine hp3.trans ((mul_le_mul' le_rfl (fin6_sum_rpow_le _ (by norm_num))).trans (le_of_eq ?_))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num), ← rpow_mul (by norm_num),
        mul_assoc, ← rpow_add (by norm_num : (0 : ℝ) < 6)]; norm_num
    -- Restrict f, w, g to Icc c d (0 outside) so ∀ τ, Measurable holds globally!
    let ind : (ℝ → R3 → ℂ) → ℝ → R3 → ℂ := fun g τ y => if τ ∈ Icc c d then g τ y else 0
    have hind_m : ∀ {g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) → ∀ τ, Measurable (ind g τ) := fun {g} hg τ => by
      dsimp only [ind]; by_cases hτ : τ ∈ Icc c d
      · simp [hτ, hm_x hg τ hτ]
      · simp [hτ]
    have hind_eq : ∀ {g : ℝ → R3 → ℂ} {p : ℝ}, ∀ τ ∈ Icc c d,
        ∫⁻ y : R3, ENNReal.ofReal (‖ind g τ y‖ ^ p) = ∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ p) := fun {g} {p} τ hτ => by
      simp only [ind, if_pos hτ]
    have hind_eq_nat : ∀ {g : ℝ → R3 → ℂ} {n : ℕ}, ∀ τ ∈ Icc c d,
        ∫⁻ y : R3, ENNReal.ofReal (‖ind g τ y‖ ^ n) = ∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ n) := fun {g} {n} τ hτ => by
      simp only [ind, if_pos hτ]
    have hsh_eq : ∀ (g : ℝ → R3 → ℂ) (p : ℝ) (τ : ℝ),
        ∫⁻ y : R3, ENNReal.ofReal (‖g τ (y + h)‖ ^ p) = ∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ p) := fun g p τ =>
      lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖g τ y‖ ^ p)) h
    have hsh_eq_nat : ∀ (g : ℝ → R3 → ℂ) (n : ℕ) (τ : ℝ),
        ∫⁻ y : R3, ENNReal.ofReal (‖g τ (y + h)‖ ^ n) = ∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ n) := fun g n τ =>
      lintegral_add_right_eq_self (fun y => ENNReal.ofReal (‖g τ y‖ ^ n)) h
    -- Helper for pow4 terms: (∫⁻ τ in Icc c d, (∫⁻ y, ofR ((‖f τ y‖^4 * ‖g τ y‖)^(4/3)))^2)^3 ≤ ...
    have hpow4 : ∀ {f g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry f) (Icc c d ×ˢ univ) →
        ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) →
        (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 4 * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
          (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ 8)) ^ (2 : ℝ)) ^ (2 : ℝ) *
          (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 : ℝ)) := fun {f g} hf hg => by
      have h1 := holder_L83_L43_pow4 (E := Icc c d) (f := ind f) (g := ind g) (hind_m hf) (hind_m hg)
        ((hm_sp_nat hf 8).pow_const (4 / 3 : ℝ) |>.congr (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => by dsimp only; rw [hind_eq_nat τ hτ]))
        ((hm_sp_nat hg 4).pow_const (2 / 3 : ℝ) |>.congr (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => by dsimp only; rw [hind_eq_nat τ hτ]))
      have hL : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 4 * ‖g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((‖ind f τ y‖ ^ 4 * ‖ind g τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      have hR1 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖ind f τ y‖ ^ 8)) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ 8)) ^ (2 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      have hR2 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖ind g τ y‖ ^ 4)) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖g τ y‖ ^ 4)) ^ (2 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      rw [hL]; exact h1.trans (by rw [hR1, hR2])
    have hpow31 : ∀ {f : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry f) (Icc c d ×ˢ univ) →
        (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖ * ‖du τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
          (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ)) *
          (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ)) *
          (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖du τ y‖ ^ 4)) ^ (2 : ℝ)) := fun {f} hf => by
      have h1 := holder_L83_L43_pow31 (E := Icc c d) (f := ind f) (w := ind w) (g := ind du) (hind_m hf) (hind_m hw_c) (hind_m hdu_c)
        ((hm_sp hf (36 / 5) (by norm_num)).pow_const (10 / 9 : ℝ) |>.congr (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => by dsimp only; rw [hind_eq τ hτ]))
        ((hm_sp_nat hw_c 12).pow_const (2 / 9 : ℝ) |>.congr (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => by dsimp only; rw [hind_eq_nat τ hτ]))
        ((hm_sp_nat hdu_c 4).pow_const (2 / 3 : ℝ) |>.congr (ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => by dsimp only; rw [hind_eq_nat τ hτ]))
      have hL : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((‖f τ y‖ ^ 3 * ‖w τ y‖ * ‖du τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((‖ind f τ y‖ ^ 3 * ‖ind w τ y‖ * ‖ind du τ y‖) ^ (4 / 3 : ℝ))) ^ (2 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      have hR1 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖ind f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖f τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      have hR2 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖ind w τ y‖ ^ 12)) ^ (2 / 3 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 12)) ^ (2 / 3 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      have hR3 : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖ind du τ y‖ ^ 4)) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖du τ y‖ ^ 4)) ^ (2 : ℝ) :=
        setLIntegral_congr_fun measurableSet_Icc fun τ hτ => by simp only [ind, if_pos hτ]
      rw [hL]; exact h1.trans (by rw [hR1, hR2, hR3])
    set Jw : ℝ≥0∞ := ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖dw τ y‖ ^ 4)) ^ (2 : ℝ)
    set Ju : ℝ≥0∞ := ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖du τ y‖ ^ 4)) ^ (2 : ℝ)
    have ht0 : (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A 0 τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * Jw := by
      have h1 := hpow4 hu0s_c hdw_c
      have hsh : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0s τ y‖ ^ 8)) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ 8)) ^ (2 : ℝ) :=
        lintegral_congr fun τ => by dsimp only [u0s]; rw [hsh_eq_nat u0 8 τ]
      rw [hsh] at h1
      refine h1.trans (mul_le_mul' ((ENNReal.rpow_le_rpow hI_u0_8 (by norm_num)).trans (le_of_eq ?_)) le_rfl)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hK6 (by norm_num), Real.rpow_ofNat]
    have hKw2 : (ENNReal.ofReal (K6 ^ (4 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * B8_w) ^ (2 : ℝ) =
        ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        mul_rpow (by positivity) (by positivity), ← rpow_mul hK6, ← rpow_mul hCemb.le]; norm_num
    have ht1 : (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A 1 τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * Jw := by
      have h1 := hpow4 hws_c hdw_c
      have hsh : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖ws τ y‖ ^ 8)) ^ (2 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ y‖ ^ 8)) ^ (2 : ℝ) :=
        lintegral_congr fun τ => by dsimp only [ws]; rw [hsh_eq_nat w 8 τ]
      rw [hsh] at h1
      exact h1.trans (mul_le_mul' ((ENNReal.rpow_le_rpow hI_w_8 (by norm_num)).trans (le_of_eq hKw2)) le_rfl)
    have ht2 : (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A 2 τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * Jw :=
      (hpow4 hw_c hdw_c).trans (mul_le_mul' ((ENNReal.rpow_le_rpow hI_w_8 (by norm_num)).trans (le_of_eq hKw2)) le_rfl)
    have ht3 : (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A 3 τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w * Ju := by
      have h1 := hpow31 hu0s_c
      have hsh : ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0s τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ) =
          ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ y‖ ^ (36 / 5 : ℝ))) ^ (10 / 3 : ℝ) :=
        lintegral_congr fun τ => by dsimp only [u0s]; rw [hsh_eq u0 (36 / 5) τ]
      rw [hsh] at h1
      refine h1.trans (mul_le_mul' ((mul_le_mul' hI_u0_365 hI_w_12).trans (le_of_eq ?_)) le_rfl)
      rw [ENNReal.ofReal_mul (by positivity)]; ring
    have ht4 : (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A 4 τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w * Ju := by
      refine (hpow31 hu0_c).trans (mul_le_mul' ((mul_le_mul' hI_u0_365 hI_w_12).trans (le_of_eq ?_)) le_rfl)
      rw [ENNReal.ofReal_mul (by positivity)]; ring
    have ht5 : (∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal ((A 5 τ y) ^ (4 / 3 : ℝ))) ^ (2 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * Ju :=
      (hpow4 hw_c hdu_c).trans (mul_le_mul' ((ENNReal.rpow_le_rpow hI_w_8 (by norm_num)).trans (le_of_eq hKw2)) le_rfl)
    refine hτ_int.trans (mul_le_mul' le_rfl ?_)
    rw [Fin.sum_univ_six]
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht0 ht1) ht2) ht3) ht4) ht5
    refine hsum.trans (le_of_eq ?_)
    have h2e : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (2 * x) = ENNReal.ofReal x + ENNReal.ofReal x := fun x hx => by
      rw [two_mul, ENNReal.ofReal_add hx hx]
    rw [show 2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) = 2 * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) by ring,
      show 2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) = 2 * (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) by ring,
      h2e _ (by positivity), h2e _ (by positivity)]
    ring
  -- 3. Integrate hsrc_h against ofR (‖h‖^(-7)) dh!
  have hsrc_int : ENNReal.ofReal (Cd ^ 8) *
      ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
        (∫⁻ τ in Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) ≤
      ENNReal.ofReal C_nl * (
        ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
        ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_u0 * B8_w +
        ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ) +
        ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ)) := by
    set Cw : ℝ≥0∞ := ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) +
      ENNReal.ofReal (2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ)
    set Cu : ℝ≥0∞ := ENNReal.ofReal (2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w +
      ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ)
    have h1 : ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
          (∫⁻ τ in Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) ≤
        ENNReal.ofReal (400 ^ 8 * 6 ^ 17) * (Cw * B8_w + Cu * B8_u0) := by
      have hmono : ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            (∫⁻ τ in Icc c d, (L2LrNorm (4 / 3) (Fh h τ)) ^ (8 / 3 : ℝ)) ^ (3 : ℝ) ≤
          ∫⁻ h : R3, ENNReal.ofReal (400 ^ 8 * 6 ^ 17) *
            (Cw * (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖w τ (y + h) - w τ y‖ ^ 4)) ^ (2 : ℝ)) +
             Cu * (ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) * ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖u0 τ (y + h) - u0 τ y‖ ^ 4)) ^ (2 : ℝ))) := by
        refine lintegral_mono fun h => ?_
        refine (mul_le_mul' le_rfl (hsrc_h h)).trans (le_of_eq ?_)
        ring
      refine hmono.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hB8_am : ∀ {g : ℝ → R3 → ℂ}, ContinuousOn (Function.uncurry g) (Icc c d ×ˢ univ) →
          AEMeasurable (fun h : R3 => ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
            ∫⁻ τ in Icc c d, (∫⁻ y : R3, ENNReal.ofReal (‖g τ (y + h) - g τ y‖ ^ 4)) ^ (2 : ℝ)) volume := fun {g} hg => by
        have hc3 : ContinuousOn (fun q : (R3 × ℝ) × R3 => ‖g q.1.2 (q.2 + q.1.1) - g q.1.2 q.2‖ ^ 4)
            (((Set.univ : Set R3) ×ˢ Icc c d) ×ˢ (Set.univ : Set R3)) := by
          have hg1 : ContinuousOn (fun q : (R3 × ℝ) × R3 => g q.1.2 (q.2 + q.1.1))
              (((Set.univ : Set R3) ×ˢ Icc c d) ×ˢ (Set.univ : Set R3)) :=
            hg.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.add (continuous_fst.comp continuous_fst))).continuousOn
              (fun q hq => ⟨hq.1.2, Set.mem_univ _⟩)
          have hg2 : ContinuousOn (fun q : (R3 × ℝ) × R3 => g q.1.2 q.2)
              (((Set.univ : Set R3) ×ˢ Icc c d) ×ˢ (Set.univ : Set R3)) :=
            hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
              (fun q hq => ⟨hq.1.2, Set.mem_univ _⟩)
          exact (hg1.sub hg2).norm.pow 4
        have hsm3 : AEStronglyMeasurable (fun q : (R3 × ℝ) × R3 => ‖g q.1.2 (q.2 + q.1.1) - g q.1.2 q.2‖ ^ 4)
            ((volume.prod (volume.restrict (Icc c d))).prod volume) := by
          have h1 : AEStronglyMeasurable (fun q : (R3 × ℝ) × R3 => ‖g q.1.2 (q.2 + q.1.1) - g q.1.2 q.2‖ ^ 4)
              (volume.restrict (((Set.univ : Set R3) ×ˢ Icc c d) ×ˢ (Set.univ : Set R3))) :=
            hc3.aestronglyMeasurable ((MeasurableSet.univ.prod measurableSet_Icc).prod MeasurableSet.univ)
          rw [show (volume : Measure ((R3 × ℝ) × R3)) = (volume.prod volume).prod volume from rfl,
            ← Measure.restrict_prod_eq_prod_univ, ← Measure.prod_restrict, Measure.restrict_univ] at h1; exact h1
        exact ((continuous_norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal.aemeasurable).mul
          (hsm3.aemeasurable.ennreal_ofReal.lintegral_prod_right'.pow_const (2 : ℝ) |>.lintegral_prod_right')
      rw [lintegral_add_left' ((hB8_am hw_c).const_mul Cw)]
      refine mul_le_mul' le_rfl ?_
      rw [lintegral_const_mul'' Cw (hB8_am hw_c), lintegral_const_mul'' Cu (hB8_am hu0_c),
        hB8_swap hw_c, hB8_swap hu0_c]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h2 : ENNReal.ofReal (Cd ^ 8 * (400 ^ 8 * 6 ^ 17)) * (Cw * B8_w + Cu * B8_u0) ≤
        ENNReal.ofReal C_nl * (
          ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
          ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_u0 * B8_w +
          ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ) +
          ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ)) := by
      have hC2 : ENNReal.ofReal C_nl = ENNReal.ofReal (Cd ^ 8 * (400 ^ 8 * 6 ^ 17)) * ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [C_nl]; ring
      rw [hC2, mul_assoc]
      refine mul_le_mul' le_rfl ?_
      dsimp only [Cw, Cu]
      have hbw3 : B8_w ^ (2 : ℝ) * B8_w = B8_w ^ (3 : ℝ) := by
        conv_lhs => arg 2; rw [← ENNReal.rpow_one B8_w]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
      have hle2 : ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
          ENNReal.ofReal (2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ) +
          (ENNReal.ofReal (2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w * B8_u0 +
           ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * B8_u0) ≤
          ENNReal.ofReal 2 * (ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
            ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_u0 * B8_w +
            ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ) +
            ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ)) := by
        have h12 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        rw [show 2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ) = 2 * (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) by ring,
          show 2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ) = 2 * (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hle_a : ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w) := by
          simpa using mul_le_mul' h12 (le_refl (ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w))
        have hle_c : ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * B8_u0 ≤
            ENNReal.ofReal 2 * (ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ)) := by
          calc ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * B8_u0
              = 1 * (ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ)) := by ring
            _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_u0 * B8_w ^ (2 : ℝ)) :=
                mul_le_mul' h12 le_rfl
        have hEq1 : ENNReal.ofReal 2 * ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ) =
            ENNReal.ofReal 2 * (ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ)) := by ring
        have hEq2 : ENNReal.ofReal 2 * ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w * B8_u0 =
            ENNReal.ofReal 2 * (ENNReal.ofReal (K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_u0 * B8_w) := by ring
        rw [mul_add, mul_add, mul_add]
        have hsum1 := add_le_add (add_le_add hle_a (le_of_eq hEq1)) (add_le_add (le_of_eq hEq2) hle_c)
        exact hsum1.trans (le_of_eq (by ring))
      calc (ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) + ENNReal.ofReal (2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ)) * B8_w +
            (ENNReal.ofReal (2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w +
             ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ)) * B8_u0
          = ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
            ENNReal.ofReal (2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * (B8_w ^ (2 : ℝ) * B8_w) +
            (ENNReal.ofReal (2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w * B8_u0 +
             ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * B8_u0) := by ring
        _ = ENNReal.ofReal (K6 ^ 2) * L10_u0 ^ (2 : ℝ) * B8_w +
            ENNReal.ofReal (2 * K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (3 : ℝ) +
            (ENNReal.ofReal (2 * K6 ^ (7 / 3 : ℝ) * C_emb ^ (2 / 3 : ℝ)) * L10_u0 * B8_w * B8_u0 +
             ENNReal.ofReal (K6 ^ (8 / 3 : ℝ) * C_emb ^ (4 / 3 : ℝ)) * B8_w ^ (2 : ℝ) * B8_u0) := by rw [hbw3]
        _ ≤ _ := hle2
    exact h2
  -- 4. Combine with dispersive_L8_L4_retarded and dispersive_L8_L4_free!
  have hNduh_cont : ContinuousOn Nduh (Icc c d) := by
    let f0 : ℝ → L2R3 := (Icc c d).indicator (fun τ => schrodL2 (-τ) (NdiffL2 τ))
    have hf0 : Integrable f0 volume := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_schrodL2_neg hN_int)
    have hV_c : ContinuousOn (fun t : ℝ => ∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ)) (Icc c d) := by
      refine (intervalIntegral.continuous_primitive (fun x y => hf0.intervalIntegrable) t₁).continuousOn.congr fun t ht => ?_
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      dsimp only [f0]; exact (Set.indicator_of_mem (Set.uIcc_subset_Icc ht₁ ht hτ) (fun τ => schrodL2 (-τ) (NdiffL2 τ))).symm
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => -Complex.I) (Icc c d)).smul (continuousOn_schrodL2_comp hV_c)
  have hdiff_eq : ∀ (h : R3) (t : ℝ), t ∈ Icc c d →
      translateL2 h (Nduh t) - Nduh t = -Complex.I • schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (Fh h τ)) := fun h t ht => by
    dsimp only [Nduh]
    have hint1 : IntervalIntegrable (fun τ => schrodL2 (-τ) (NdiffL2 τ)) volume t₁ t :=
      (integrableOn_schrodL2_neg (hN_int.mono_set (Set.uIcc_subset_Icc ht₁ ht))).intervalIntegrable
    have hint2 : IntervalIntegrable (fun τ => translateL2 h (schrodL2 (-τ) (NdiffL2 τ))) volume t₁ t :=
      IntegrableOn.intervalIntegrable ((translateL2 h).toContinuousLinearMap.integrable_comp
        (integrableOn_schrodL2_neg (hN_int.mono_set (Set.uIcc_subset_Icc ht₁ ht))))
    have hcomm : translateL2 h (∫ τ in t₁..t, schrodL2 (-τ) (NdiffL2 τ)) =
        ∫ τ in t₁..t, translateL2 h (schrodL2 (-τ) (NdiffL2 τ)) :=
      ((translateL2 h).toContinuousLinearMap.intervalIntegral_comp_comm hint1).symm
    have hfn : (fun τ => schrodL2 (-τ) (Fh h τ)) = fun τ => translateL2 h (schrodL2 (-τ) (NdiffL2 τ)) - schrodL2 (-τ) (NdiffL2 τ) := by
      ext τ; dsimp only [Fh]; rw [map_sub, translateL2_comm_schrodL2]
    rw [map_smul, translateL2_comm_schrodL2, ← smul_sub, ← map_sub, hcomm, hfn, intervalIntegral.integral_sub hint2 hint1]
  have hnorm_smul_I : ∀ v : L2R3, L2LrNorm 4 (-Complex.I • v) = L2LrNorm 4 v := fun v => by
    rw [L2LrNorm_eq_of_ae_eq (Lp.coeFn_smul (-Complex.I) v)]
    dsimp only [L2LrNorm, L2LrPow]; congr 1
    refine lintegral_congr fun x => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine ⟨?_, ?_⟩
  · -- Retarded bound on Icc c d
    rw [lintegral_swap_B8_L2 measurableSet_Icc hNduh_cont]
    refine (lintegral_mono fun h => ?_).trans ((lintegral_const_mul' (ENNReal.ofReal (Cd ^ 8)) _ ENNReal.ofReal_ne_top).le.trans hsrc_int)
    have hret := hdisp_ret c d t₁ hcd ht₁ (Fh h) (hFh_int h)
    have h8 := ENNReal.rpow_le_rpow hret (by norm_num : (0 : ℝ) ≤ 8)
    rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hCd1_pos.le (by norm_num),
      ← ENNReal.rpow_mul, show (3 / 8 : ℝ) * 8 = 3 by norm_num, Real.rpow_ofNat] at h8
    have hEq : ∫⁻ t in Icc c d, (L2LrNorm 4 (translateL2 h (Nduh t) - Nduh t)) ^ (8 : ℝ) =
        ∫⁻ t in Icc c d, (L2LrNorm 4 (schrodL2 t (∫ τ in t₁..t, schrodL2 (-τ) (Fh h τ)))) ^ (8 : ℝ) :=
      setLIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hdiff_eq h t ht, hnorm_smul_I]
    rw [hEq, ← mul_left_comm]
    exact mul_le_mul' le_rfl (h8.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hCd1_pos.le (le_max_left _ _) 8)) le_rfl))
  · -- Free propagation bound on Icc (-l) l
    intro t₂ ht₂
    have hfree_c : ContinuousOn (fun t : ℝ => schrodL2 (t - t₂) (Nduh t₂)) (Icc (-l) l) := by
      have heq : (fun t : ℝ => schrodL2 (t - t₂) (Nduh t₂)) = fun t => schrodL2 t (schrodL2 (-t₂) (Nduh t₂)) := by
        ext t; rw [schrodL2_comp, sub_eq_add_neg]
      rw [heq]; exact continuousOn_schrodL2_comp continuousOn_const
    rw [lintegral_swap_B8_L2 measurableSet_Icc hfree_c]
    refine (lintegral_mono fun h => ?_).trans ((lintegral_const_mul' (ENNReal.ofReal (Cd ^ 8)) _ ENNReal.ofReal_ne_top).le.trans hsrc_int)
    have hfr := hdisp_free c d t₁ t₂ (-l) l hcd ht₁ ht₂ (Fh h) (hFh_int h)
    have h8 := ENNReal.rpow_le_rpow hfr (by norm_num : (0 : ℝ) ≤ 8)
    rw [← ENNReal.rpow_mul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hCd2_pos.le (by norm_num),
      ← ENNReal.rpow_mul, show (3 / 8 : ℝ) * 8 = 3 by norm_num, Real.rpow_ofNat] at h8
    have hEq : ∫⁻ t in Icc (-l) l, (L2LrNorm 4 (translateL2 h (schrodL2 (t - t₂) (Nduh t₂)) - schrodL2 (t - t₂) (Nduh t₂))) ^ (8 : ℝ) =
        ∫⁻ t in Icc (-l) l, (L2LrNorm 4 (schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (Fh h τ)))) ^ (8 : ℝ) :=
      setLIntegral_congr_fun measurableSet_Icc fun t _ => by
        rw [translateL2_comm_schrodL2, ← map_sub, hdiff_eq h t₂ ht₂, map_smul, hnorm_smul_I, schrodL2_comp, sub_add_cancel]
    rw [hEq, ← mul_left_comm]
    exact mul_le_mul' le_rfl (h8.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hCd2_pos.le (le_max_right _ _) 8)) le_rfl))

end ShortTimePart5


/- ### Short-Time Part 6: `schwartzNL`, `nd_pointwise_ae_eq_Nduh`, and `grad_L8_L12_5_and_kin_bound` -/

section ShortTimePart6

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal InnerProductSpace Laplacian ContDiff Topology

/-- Product of two Schwartz functions `R3 → ℂ` via `bilinLeftCLM`. -/
noncomputable def schwartzMul (f g : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) g.hasTemperateGrowth f

lemma schwartzMul_apply (f g : SchwartzMap R3 ℂ) (x : R3) : schwartzMul f g x = f x * g x := rfl

/-- Quintic nonlinearity `x ↦ (‖f x‖ ^ 4 : ℝ) * f x` of a Schwartz function is Schwartz. -/
noncomputable def schwartzNL (f : SchwartzMap R3 ℂ) : SchwartzMap R3 ℂ :=
  let fc : SchwartzMap R3 ℂ := (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap) f
  schwartzMul (schwartzMul (schwartzMul f f) f) (schwartzMul fc fc)

lemma schwartzNL_apply (f : SchwartzMap R3 ℂ) (x : R3) :
    schwartzNL f x = ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x := by
  dsimp only [schwartzNL, schwartzMul_apply]
  change ((f x * f x) * f x) * (starRingEnd ℂ (f x) * starRingEnd ℂ (f x)) = _
  have h1 : f x * starRingEnd ℂ (f x) = ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ((f x * f x) * f x) * (starRingEnd ℂ (f x) * starRingEnd ℂ (f x))
      = (f x * starRingEnd ℂ (f x)) ^ 2 * f x := by ring
    _ = (((‖f x‖ ^ 2 : ℝ) : ℂ) ^ 2) * f x := by rw [h1]
    _ = ((‖f x‖ ^ 4 : ℝ) : ℂ) * f x := by push_cast; ring

set_option maxHeartbeats 800000 in
/-- The pointwise nonlinear Duhamel integral `z ↦ -I * ∫ τ in t₁..t₂, U (t - τ) (NL(u1 τ) - NL(u0 τ)) z`
agrees a.e. with the `L^2` Bochner integral `-I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))`. -/
lemma nd_pointwise_ae_eq_Nduh {a b t₁ t₂ : ℝ} (hab : a ≤ b) (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (t : ℝ)
    {u1 u0 : ℝ → R3 → ℂ}
    (hu1_c : ContinuousOn (Function.uncurry u1) (Icc a b ×ˢ univ))
    (hu0_c : ContinuousOn (Function.uncurry u0) (Icc a b ×ˢ univ))
    (hu1_s : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u1 τ = f)
    (hu0_s : ∀ τ ∈ Icc a b, ∃ f : SchwartzMap R3 ℂ, u0 τ = f)
    {NdiffL2 : ℝ → L2R3} (hN_int : IntegrableOn NdiffL2 (Icc a b) volume)
    (hN_ae : ∀ τ ∈ Icc a b, (NdiffL2 τ : R3 → ℂ) =ᵐ[volume] fun x =>
      ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x - ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x) :
    (fun z : R3 => -Complex.I * ∫ τ in t₁..t₂,
        fourierInv (fun ξ => Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
          fourier (fun y => ((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y) ξ) z) =ᵐ[volume]
      ((-Complex.I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) : L2R3) : R3 → ℂ) := by
  let Ndiff : ℝ → R3 → ℂ := fun τ y => ((‖u1 τ y‖ ^ 4 : ℝ) : ℂ) * u1 τ y - ((‖u0 τ y‖ ^ 4 : ℝ) : ℂ) * u0 τ y
  let Ut : ℝ → R3 → ℂ := fun τ z =>
    fourierInv (fun ξ => Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) *
      fourier (Ndiff τ) ξ) z
  let V : L2R3 := schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))
  suffices hmain : (fun z : R3 => ∫ τ in t₁..t₂, Ut τ z) =ᵐ[volume] (V : R3 → ℂ) by
    filter_upwards [hmain, Lp.coeFn_smul (-Complex.I) V] with z h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul, h1]
  have hNdiff_c : ContinuousOn (Function.uncurry Ndiff) (Icc a b ×ˢ univ) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hu1_c.norm.pow 4)).mul hu1_c).sub
      ((Complex.continuous_ofReal.comp_continuousOn (hu0_c.norm.pow 4)).mul hu0_c)
  have hNdiff_s : ∀ τ ∈ Icc a b, ∃ g : SchwartzMap R3 ℂ, Ndiff τ = g := fun τ hτ => by
    obtain ⟨f1, hf1⟩ := hu1_s τ hτ; obtain ⟨f0, hf0⟩ := hu0_s τ hτ
    refine ⟨schwartzNL f1 - schwartzNL f0, ?_⟩
    ext y; simp only [Ndiff, hf1, hf0, SchwartzMap.sub_apply, schwartzNL_apply]
  have hUt_ae : ∀ τ ∈ Icc a b, Ut τ =ᵐ[volume] (schrodL2 (t - τ) (NdiffL2 τ) : R3 → ℂ) := fun τ hτ => by
    obtain ⟨g, hg⟩ := hNdiff_s τ hτ
    have hL2_eq : NdiffL2 τ = g.toLp 2 volume := by
      ext1; filter_upwards [hN_ae τ hτ, g.coeFn_toLp 2 volume] with y h1 h2; rw [h1, h2, ← hg]
    rw [hL2_eq]
    have hUt_eq : Ut τ = schrodSchwartz g (t - τ) := by
      ext z; dsimp only [Ut, schrodSchwartz, schrodMult]; rw [hg, Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [Circle.smul_def, smul_eq_mul]; congr 2
    rw [hUt_eq]; exact (schrodSchwartz_ae_eq g (t - τ)).symm
  -- Step 1: Joint Measurable of (Icc a b ×ˢ univ).indicator (fun p => fourier (Ndiff p.1) p.2)
  let μp : Measure (ℝ × R3) := (volume.restrict (Icc a b)).prod volume
  let F_ind : ℝ × R3 → ℂ := (Icc a b ×ˢ (Set.univ : Set R3)).indicator (fun p => fourier (Ndiff p.1) p.2)
  have hF_meas : Measurable F_ind := by
    let Fn : ℕ → ℝ × R3 → ℂ := fun n p =>
      ∫ x in Metric.closedBall (0 : R3) (n : ℝ), (Real.fourierChar (-(inner ℝ x p.2) : ℝ) : ℂ) * Ndiff p.1 x
    have hFn_c : ∀ n : ℕ, ContinuousOn (Fn n) (Icc a b ×ˢ univ) := fun n => by
      intro ⟨τ₀, ξ₀⟩ hp₀
      let B : Set R3 := Metric.closedBall (0 : R3) (n : ℝ)
      let K : Set ((ℝ × R3) × R3) := (Icc a b ×ˢ Metric.closedBall ξ₀ 1) ×ˢ B
      have hK_c : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
      have hker_c : ContinuousOn (fun q : (ℝ × R3) × R3 => (Real.fourierChar (-(inner ℝ q.2 q.1.2) : ℝ) : ℂ) * Ndiff q.1.1 q.2)
          ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) := by
        have hq1 : Continuous (fun q : (ℝ × R3) × R3 => q.1) := continuous_fst
        have hq11 : Continuous (fun q : (ℝ × R3) × R3 => q.1.1) := continuous_fst.comp hq1
        have hq12 : Continuous (fun q : (ℝ × R3) × R3 => q.1.2) := continuous_snd.comp hq1
        have hq2 : Continuous (fun q : (ℝ × R3) × R3 => q.2) := continuous_snd
        have hc1 : Continuous (fun q : (ℝ × R3) × R3 => (Real.fourierChar (-(inner ℝ q.2 q.1.2) : ℝ) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp (hq2.inner hq12).neg)
        have hq_pair : Continuous (fun q : (ℝ × R3) × R3 => (q.1.1, q.2)) := by fun_prop
        have hu1' : ContinuousOn (fun q : (ℝ × R3) × R3 => u1 q.1.1 q.2)
            ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
          hu1_c.comp hq_pair.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
        have hu0' : ContinuousOn (fun q : (ℝ × R3) × R3 => u0 q.1.1 q.2)
            ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
          hu0_c.comp hq_pair.continuousOn (fun q hq => ⟨hq.1.1, Set.mem_univ _⟩)
        have hc2 : ContinuousOn (fun q : (ℝ × R3) × R3 => Ndiff q.1.1 q.2)
            ((Icc a b ×ˢ (Set.univ : Set R3)) ×ˢ (Set.univ : Set R3)) :=
          ((Complex.continuous_ofReal.comp_continuousOn (hu1'.norm.pow 4)).mul hu1').sub
            ((Complex.continuous_ofReal.comp_continuousOn (hu0'.norm.pow 4)).mul hu0')
        exact hc1.continuousOn.mul hc2
      obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn
        (hker_c.mono fun q hq => ⟨⟨hq.1.1, Set.mem_univ _⟩, Set.mem_univ _⟩)
      have hU_mem : (Icc a b ×ˢ Metric.closedBall ξ₀ 1) ∈ 𝓝[Icc a b ×ˢ univ] (τ₀, ξ₀) := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact Filter.prod_mem_prod self_mem_nhdsWithin (Metric.closedBall_mem_nhds ξ₀ zero_lt_one)
      refine continuousWithinAt_of_dominated (bound := fun _ => max M 0)
        (Filter.eventually_of_mem hU_mem fun p hp =>
          ((hker_c.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun x _ => ⟨⟨hp.1, Set.mem_univ _⟩, Set.mem_univ _⟩)).mono (Set.subset_univ _)).aestronglyMeasurable measurableSet_closedBall)
        (Filter.eventually_of_mem hU_mem fun p hp => ae_restrict_of_forall_mem measurableSet_closedBall fun x hx =>
          (hM (p, x) ⟨hp, hx⟩).trans (le_max_left _ _))
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x _ =>
          (hker_c.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun p hp => ⟨hp, Set.mem_univ _⟩)).continuousWithinAt ⟨hp₀.1, Set.mem_univ _⟩)
    have hFn_m : ∀ n : ℕ, Measurable ((Icc a b ×ˢ (Set.univ : Set R3)).indicator (Fn n)) := fun n => by
      have hs_m : MeasurableSet (Icc a b ×ˢ (Set.univ : Set R3)) := measurableSet_Icc.prod MeasurableSet.univ
      intro s hs
      rw [Set.indicator_preimage]
      have h1 : MeasurableSet ((Icc a b ×ˢ (Set.univ : Set R3)) ∩ Fn n ⁻¹' s) := by
        have hcont : Continuous ((Icc a b ×ˢ (Set.univ : Set R3)).domRestrict (Fn n)) :=
          continuousOn_iff_continuous_domRestrict.mp (hFn_c n)
        have h2 : MeasurableSet (Subtype.val '' (((Icc a b ×ˢ (Set.univ : Set R3)).domRestrict (Fn n)) ⁻¹' s)) :=
          (MeasurableEmbedding.subtype_coe hs_m).measurableSet_image.mpr (hcont.measurable hs)
        have heq : (Icc a b ×ˢ (Set.univ : Set R3)) ∩ Fn n ⁻¹' s =
            Subtype.val '' (((Icc a b ×ˢ (Set.univ : Set R3)).domRestrict (Fn n)) ⁻¹' s) := by
          ext p; constructor
          · rintro ⟨hp, hps⟩; exact ⟨⟨p, hp⟩, hps, rfl⟩
          · rintro ⟨⟨p, hp⟩, hps, rfl⟩; exact ⟨hp, hps⟩
        rw [heq]; exact h2
      dsimp only [Set.ite]
      rw [Set.inter_comm] at h1
      exact h1.union ((show MeasurableSet ((0 : ℝ × R3 → ℂ) ⁻¹' s) from (measurable_const (a := (0 : ℂ))) hs).diff hs_m)
    refine measurable_of_tendsto_metrizable hFn_m (tendsto_pi_nhds.mpr fun ⟨τ, ξ⟩ => ?_)
    by_cases hτ : τ ∈ Icc a b
    · have hmem : (τ, ξ) ∈ Icc a b ×ˢ (Set.univ : Set R3) := ⟨hτ, Set.mem_univ _⟩
      simp_rw [Set.indicator_of_mem hmem]
      dsimp only [F_ind]; rw [Set.indicator_of_mem hmem]
      obtain ⟨g, hg⟩ := hNdiff_s τ hτ
      have hint : Integrable (fun x : R3 => ‖Ndiff τ x‖) volume := by rw [hg]; exact g.integrable.norm
      rw [Real.fourier_eq]
      have hFn_eq : ∀ n : ℕ, Fn n (τ, ξ) = ∫ x : R3, (Metric.closedBall (0 : R3) (n : ℝ)).indicator
          (fun x => (Real.fourierChar (-(inner ℝ x ξ) : ℝ) : ℂ) * Ndiff τ x) x := fun n =>
        (integral_indicator measurableSet_closedBall).symm
      simp_rw [hFn_eq]
      have hNdiff_c_τ : Continuous (Ndiff τ) := by rw [hg]; exact g.continuous
      have hlim := tendsto_integral_of_dominated_convergence
        (F := fun n x => (Metric.closedBall (0 : R3) (n : ℝ)).indicator
          (fun x => (Real.fourierChar (-(inner ℝ x ξ) : ℝ) : ℂ) * Ndiff τ x) x)
        (fun x => ‖Ndiff τ x‖)
        (fun n => (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg)).mul hNdiff_c_τ).aestronglyMeasurable).indicator measurableSet_closedBall)
        hint
        (fun n => Eventually.of_forall fun x => by
          by_cases hx : x ∈ Metric.closedBall (0 : R3) (n : ℝ)
          · rw [Set.indicator_of_mem hx, norm_mul, Circle.norm_coe, one_mul]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
        (Eventually.of_forall fun x => by
          obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
          have hx : x ∈ Metric.closedBall (0 : R3) (n : ℝ) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hN.trans (by exact_mod_cast hn)
          exact (Set.indicator_of_mem hx _).symm)
      have heq : (∫ x : R3, (Real.fourierChar (-(inner ℝ x ξ) : ℝ) : ℂ) * Ndiff τ x) =
          ∫ x : R3, Real.fourierChar (-(inner ℝ x ξ) : ℝ) • Ndiff τ x :=
        integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [Circle.smul_def, smul_eq_mul])
      rwa [heq] at hlim
    · have hnm : (τ, ξ) ∉ Icc a b ×ˢ (Set.univ : Set R3) := fun h => hτ h.1
      simp_rw [Set.indicator_of_notMem hnm]
      dsimp only [F_ind]; rw [Set.indicator_of_notMem hnm]
      exact tendsto_const_nhds
  -- Step 2: Joint AEStronglyMeasurable of (τ, z) ↦ Ut τ z on μp
  have hUt_asm : AEStronglyMeasurable (Function.uncurry Ut) μp := by
    let Um : ℕ → ℝ × R3 → ℂ := fun m p =>
      ∫ ξ in Metric.closedBall (0 : R3) (m : ℝ),
        (Real.fourierChar (inner ℝ ξ p.2 : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - p.1) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * F_ind (p.1, ξ)
    have hUm_sm : ∀ m : ℕ, StronglyMeasurable (Um m) := fun m => by
      let νm : Measure R3 := volume.restrict (Metric.closedBall (0 : R3) (m : ℝ))
      have hq1 : Continuous (fun q : (ℝ × R3) × R3 => q.1) := continuous_fst
      have hq11 : Continuous (fun q : (ℝ × R3) × R3 => q.1.1) := continuous_fst.comp hq1
      have hq12 : Continuous (fun q : (ℝ × R3) × R3 => q.1.2) := continuous_snd.comp hq1
      have hq2 : Continuous (fun q : (ℝ × R3) × R3 => q.2) := continuous_snd
      have hc1 : Continuous (fun q : (ℝ × R3) × R3 => (Real.fourierChar (inner ℝ q.2 q.1.2 : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - q.1.1) * ‖q.2‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp (hq2.inner hq12))).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (((continuous_const.mul (continuous_const.sub hq11)).mul (hq2.norm.pow 2)).neg)).mul continuous_const))
      have hm_all : Measurable (fun q : (ℝ × R3) × R3 =>
          (Real.fourierChar (inner ℝ q.2 q.1.2 : ℝ) : ℂ) *
            Complex.exp (((-(4 * π ^ 2 * (t - q.1.1) * ‖q.2‖ ^ 2) : ℝ) : ℂ) * Complex.I) * F_ind (q.1.1, q.2)) :=
        hc1.measurable.mul (hF_meas.comp (hq11.measurable.prodMk hq2.measurable))
      exact hm_all.stronglyMeasurable.integral_prod_right' (ν := νm)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m => (hUm_sm m).aestronglyMeasurable) ?_
    have hae : ∀ᵐ p : ℝ × R3 ∂μp, p.1 ∈ Icc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    refine hae.mono fun ⟨τ, z⟩ hτ => ?_
    obtain ⟨g, hg⟩ := hNdiff_s τ hτ
    have hFg_int : Integrable (fun ξ : R3 => ‖fourier (Ndiff τ) ξ‖) volume := by
      rw [hg]; exact ((SchwartzMap.fourierTransformCLM ℂ g).integrable).norm
    dsimp only [Function.uncurry, Ut]
    rw [Real.fourierInv_eq]
    have hUm_eq : ∀ m : ℕ, Um m (τ, z) = ∫ ξ : R3, (Metric.closedBall (0 : R3) (m : ℝ)).indicator
        (fun ξ => (Real.fourierChar (inner ℝ ξ z : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) ξ := fun m => by
      dsimp only [Um]; rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ Metric.closedBall (0 : R3) (m : ℝ)
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
        dsimp only [F_ind]
        rw [Set.indicator_of_mem (show (τ, ξ) ∈ Icc a b ×ˢ (Set.univ : Set R3) from ⟨hτ, Set.mem_univ ξ⟩)]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ]
    simp_rw [hUm_eq]
    have hFg_c : Continuous (fourier (Ndiff τ)) := by rw [hg]; exact (SchwartzMap.fourierTransformCLM ℂ g).continuous
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun m ξ => (Metric.closedBall (0 : R3) (m : ℝ)).indicator
        (fun ξ => (Real.fourierChar (inner ℝ ξ z : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) ξ)
      (fun ξ => ‖fourier (Ndiff τ) ξ‖)
      (fun m => (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const))).mul
        hFg_c).aestronglyMeasurable.indicator measurableSet_closedBall)
      hFg_int
      (fun m => Eventually.of_forall fun ξ => by
        by_cases hξ : ξ ∈ Metric.closedBall (0 : R3) (m : ℝ)
        · rw [Set.indicator_of_mem hξ, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
        · rw [Set.indicator_of_notMem hξ, norm_zero]; exact norm_nonneg _)
      (Eventually.of_forall fun ξ => by
        obtain ⟨N, hN⟩ := exists_nat_ge ‖ξ‖
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
        have hξ : ξ ∈ Metric.closedBall (0 : R3) (m : ℝ) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hN.trans (by exact_mod_cast hm)
        exact (Set.indicator_of_mem hξ _).symm)
    have heq : (∫ ξ : R3, (Real.fourierChar (inner ℝ ξ z : ℝ) : ℂ) *
          Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) =
        ∫ ξ : R3, Real.fourierChar (inner ℝ ξ z : ℝ) •
          (Complex.exp (((-(4 * π ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * fourier (Ndiff τ) ξ) :=
      integral_congr_ae (Eventually.of_forall fun ξ => by dsimp only; rw [Circle.smul_def, smul_eq_mul, mul_assoc])
    rwa [heq] at hlim
  -- Step 3: For every ball B = closedBall 0 R, Ut is jointly integrable on (uIoc t₁ t₂) × B,
  -- and testing against L^2 functions supported on B identifies ∫ τ in t₁..t₂, Ut τ z = V z a.e. on B!
  have hsub_u : uIoc t₁ t₂ ⊆ Icc a b := Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₂)
  have hball_ae : ∀ R : ℕ, ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : R3) (R : ℝ))),
      (∫ τ in t₁..t₂, Ut τ z) = (V : R3 → ℂ) z := by
    intro R
    set B : Set R3 := Metric.closedBall (0 : R3) (R : ℝ)
    let μB : Measure (ℝ × R3) := (volume.restrict (uIoc t₁ t₂)).prod (volume.restrict B)
    have hUt_intB : Integrable (Function.uncurry Ut) μB := by
      have hle_m : μB ≤ μp := Measure.prod_mono (Measure.restrict_mono hsub_u le_rfl) Measure.restrict_le_self
      refine ⟨hUt_asm.mono_measure hle_m, ?_⟩
      rw [← hasFiniteIntegral_norm_iff, hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _),
        lintegral_prod _ (hUt_asm.mono_measure hle_m).norm.aemeasurable.ennreal_ofReal]
      have hnorm2_L2 : ∀ w : L2R3, (∫⁻ z : R3, (ENNReal.ofReal ‖(w : R3 → ℂ) z‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖w‖ := fun w => by
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w),
          eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat]
        congr 1; exact lintegral_congr fun z => by rw [ofReal_norm]
      have hcs_τ : ∀ τ ∈ uIoc t₁ t₂, ∫⁻ z in B, ENNReal.ofReal ‖Ut τ z‖ ≤
          (volume B) ^ (1 / 2 : ℝ) * ENNReal.ofReal ‖NdiffL2 τ‖ := fun τ hτ => by
        have hτ_icc : τ ∈ Icc a b := hsub_u hτ
        set w : L2R3 := schrodL2 (t - τ) (NdiffL2 τ)
        have h1 : ∫⁻ z in B, ENNReal.ofReal ‖Ut τ z‖ =
            ∫⁻ z in B, ENNReal.ofReal ‖(w : R3 → ℂ) z‖ :=
          lintegral_congr_ae (ae_restrict_of_ae ((hUt_ae τ hτ_icc).mono fun z hz => by dsimp only; rw [hz]))
        rw [h1]
        have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) Real.HolderConjugate.two_two
          (f := fun _ => (1 : ℝ≥0∞)) (g := fun z => ENNReal.ofReal ‖(w : R3 → ℂ) z‖)
          aemeasurable_const ((Lp.memLp w).aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal.mono_measure Measure.restrict_le_self)
        have h1B : (∫⁻ _ in B, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = (volume B) ^ (1 / 2 : ℝ) := by
          simp only [ENNReal.one_rpow, setLIntegral_const, one_mul]
        have h1m : (∫⁻ z in B, ((fun _ : R3 => (1 : ℝ≥0∞)) * fun z => ENNReal.ofReal ‖(w : R3 → ℂ) z‖) z) =
            ∫⁻ z in B, ENNReal.ofReal ‖(w : R3 → ℂ) z‖ := lintegral_congr fun _ => by simp only [Pi.mul_apply, one_mul]
        rw [h1m, h1B] at hh
        refine hh.trans (mul_le_mul' le_rfl ?_)
        have h2 : (∫⁻ z in B, (ENNReal.ofReal ‖(w : R3 → ℂ) z‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
            (∫⁻ z : R3, (ENNReal.ofReal ‖(w : R3 → ℂ) z‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
        refine h2.trans (le_of_eq ?_)
        rw [hnorm2_L2 w, (schrodL2 (t - τ)).norm_map (NdiffL2 τ)]
      have htot : ∫⁻ τ in uIoc t₁ t₂, ∫⁻ z in B, ENNReal.ofReal ‖Ut τ z‖ ≤
          (volume B) ^ (1 / 2 : ℝ) * ∫⁻ τ in uIoc t₁ t₂, ENNReal.ofReal ‖NdiffL2 τ‖ := by
        refine (setLIntegral_mono_ae' measurableSet_uIoc (Eventually.of_forall hcs_τ)).trans (le_of_eq ?_)
        exact lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne).ne
      refine lt_of_le_of_lt htot (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne) ?_)
      rw [← ofReal_integral_eq_lintegral_ofReal (hN_int.mono_set hsub_u).norm (Eventually.of_forall fun _ => norm_nonneg _)]
      exact ENNReal.ofReal_lt_top
    -- Hence z ↦ ∫ τ in t₁..t₂, Ut τ z is IntegrableOn B, and agrees with V on all bounded L^2 test functions φ on B!
    have hI_intB : IntegrableOn (fun z : R3 => ∫ τ in t₁..t₂, Ut τ z) B volume := by
      have h1 : Integrable (fun z : R3 => ∫ τ in uIoc t₁ t₂, Ut τ z) (volume.restrict B) :=
        hUt_intB.integral_prod_right
      rcases le_total t₁ t₂ with hle | hge
      · rw [Set.uIoc_of_le hle] at h1
        exact h1.congr (Eventually.of_forall fun z => (intervalIntegral.integral_of_le hle).symm)
      · rw [Set.uIoc_of_ge hge] at h1
        exact h1.neg.congr (Eventually.of_forall fun z => (intervalIntegral.integral_of_ge hge).symm)
    have hV_intB : IntegrableOn (V : R3 → ℂ) B volume := by
      haveI : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      exact ((Lp.memLp V).restrict B).integrable (by norm_num)
    let diff : R3 → ℂ := fun z => (∫ τ in t₁..t₂, Ut τ z) - (V : R3 → ℂ) z
    have hdiff_int : IntegrableOn diff B volume := hI_intB.sub hV_intB
    let diffm : R3 → ℂ := hdiff_int.aestronglyMeasurable.mk diff
    have hdiffm_m : Measurable diffm := hdiff_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hdiffm_ae : diff =ᵐ[volume.restrict B] diffm := hdiff_int.aestronglyMeasurable.ae_eq_mk
    let sgn : R3 → ℂ := fun z => if diffm z = 0 then 0 else diffm z / (‖diffm z‖ : ℂ)
    let φf : R3 → ℂ := B.indicator sgn
    have hφ_mem : MemLp φf 2 volume := by
      have hsgn_m : Measurable sgn :=
        measurable_const.ite (measurableSet_eq_fun hdiffm_m measurable_const)
          (hdiffm_m.div (Complex.continuous_ofReal.measurable.comp hdiffm_m.norm))
      refine (memLp_indicator_const (μ := volume) 2 (measurableSet_closedBall (x := (0 : R3)) (ε := (R : ℝ))) (1 : ℝ)
          (Or.inr measure_closedBall_lt_top.ne)).mono
        (hsgn_m.indicator measurableSet_closedBall).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      dsimp only [φf]; by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, norm_one]; dsimp only [sgn]; split_ifs with h0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, norm_zero, norm_zero]
    let φ : L2R3 := hφ_mem.toLp φf
    have hφ_ae : (φ : R3 → ℂ) =ᵐ[volume] φf := hφ_mem.coeFn_toLp
    have hpair_eq : ∫ z in B, starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) =
        ∫ z in B, starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z := by
      -- RHS = inner ℂ φ V = ∫ τ in t₁..t₂, inner ℂ φ (schrodL2 (t - τ) (NdiffL2 τ))
      have hrhs : ∫ z in B, starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z = inner ℂ φ V := by
        rw [L2.inner_def, ← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (hφ_ae.mono fun z hz => ?_)
        dsimp only; rw [hz, RCLike.inner_apply, mul_comm]; dsimp only [φf]
        by_cases hzB : z ∈ B
        · rw [Set.indicator_of_mem hzB, Set.indicator_of_mem hzB]
        · rw [Set.indicator_of_notMem hzB, Set.indicator_of_notMem hzB, map_zero, zero_mul]
      have hinner_V : inner ℂ φ V = ∫ τ in t₁..t₂, inner ℂ φ (schrodL2 (t - τ) (NdiffL2 τ)) := by
        have hint_t : IntervalIntegrable (fun τ => schrodL2 (-τ) (NdiffL2 τ)) volume t₁ t₂ :=
          (integrableOn_schrodL2_neg (hN_int.mono_set (Set.uIcc_subset_Icc ht₁ ht₂))).intervalIntegrable
        dsimp only [V]
        rw [show inner ℂ φ (schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))) =
            inner ℂ (schrodL2 (-t) φ) (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) by rw [inner_schrodL2, neg_neg],
          show inner ℂ (schrodL2 (-t) φ) (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) =
            (innerSL ℂ (schrodL2 (-t) φ)) _ from rfl,
          ← (innerSL ℂ (schrodL2 (-t) φ)).intervalIntegral_comp_comm hint_t]
        refine intervalIntegral.integral_congr fun τ _ => ?_
        change inner ℂ (schrodL2 (-t) φ) (schrodL2 (-τ) (NdiffL2 τ)) = _
        rw [inner_schrodL2, neg_neg, schrodL2_comp, ← sub_eq_add_neg]
      -- LHS: swap ∫ z in B and ∫ τ in t₁..t₂ using hUt_intB and ‖sgn z‖ ≤ 1!
      have hsgn_m : Measurable sgn :=
        measurable_const.ite (measurableSet_eq_fun hdiffm_m measurable_const)
          (hdiffm_m.div (Complex.continuous_ofReal.measurable.comp hdiffm_m.norm))
      have hprod_int : Integrable (fun p : ℝ × R3 => starRingEnd ℂ (sgn p.2) * Ut p.1 p.2) μB := by
        refine hUt_intB.norm.mono' ((Complex.continuous_conj.measurable.comp (hsgn_m.comp measurable_snd)).aestronglyMeasurable.mul
          hUt_intB.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
        rw [norm_mul, Complex.norm_conj]
        have hs1 : ‖sgn p.2‖ ≤ 1 := by
          dsimp only [sgn]; split_ifs with h0
          · simp
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
        exact mul_le_of_le_one_left (norm_nonneg _) hs1
      have hswap : ∫ z in B, starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) =
          ∫ τ in t₁..t₂, ∫ z in B, starRingEnd ℂ (sgn z) * Ut τ z := by
        have hpull : ∀ z : R3, starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) =
            ∫ τ in t₁..t₂, starRingEnd ℂ (sgn z) * Ut τ z := fun z => (intervalIntegral.integral_const_mul _ _).symm
        simp_rw [hpull]
        rcases le_total t₁ t₂ with hle | hge
        · simp_rw [intervalIntegral.integral_of_le hle]
          dsimp only [μB] at hprod_int; rw [Set.uIoc_of_le hle] at hprod_int
          exact (integral_integral_swap hprod_int).symm
        · simp_rw [intervalIntegral.integral_of_ge hge]
          dsimp only [μB] at hprod_int; rw [Set.uIoc_of_ge hge] at hprod_int
          rw [integral_neg, ← integral_integral_swap hprod_int]
      rw [hrhs, hinner_V, hswap]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
      have hτ_icc : τ ∈ Icc a b := hsub_u hτ
      rw [L2.inner_def, ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae ?_
      filter_upwards [hφ_ae, hUt_ae τ hτ_icc] with z h1 h2
      by_cases hzB : z ∈ B
      · rw [Set.indicator_of_mem hzB, h1, h2, RCLike.inner_apply, mul_comm]; dsimp only [φf]; rw [Set.indicator_of_mem hzB]
      · rw [Set.indicator_of_notMem hzB, h1, RCLike.inner_apply, mul_comm]; dsimp only [φf]; rw [Set.indicator_of_notMem hzB, map_zero, zero_mul]
    have hint_diff0 : ∫ z in B, ‖diffm z‖ = 0 := by
      have h0 : ∫ z in B, starRingEnd ℂ (sgn z) * diff z = 0 := by
        have hsub : (fun z => starRingEnd ℂ (sgn z) * diff z) =
            fun z => starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z) - starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z := by
          ext z; dsimp only [diff]; ring
        have hs1 : ∀ z, ‖sgn z‖ ≤ 1 := fun z => by
          dsimp only [sgn]; split_ifs with h0
          · simp
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
        have hsgn_m : Measurable sgn :=
          measurable_const.ite (measurableSet_eq_fun hdiffm_m measurable_const)
            (hdiffm_m.div (Complex.continuous_ofReal.measurable.comp hdiffm_m.norm))
        have hi1 : IntegrableOn (fun z => starRingEnd ℂ (sgn z) * (∫ τ in t₁..t₂, Ut τ z)) B volume :=
          hI_intB.norm.mono' ((Complex.continuous_conj.measurable.comp hsgn_m).aestronglyMeasurable.mul hI_intB.aestronglyMeasurable)
            (Eventually.of_forall fun z => by rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hs1 z))
        have hi2 : IntegrableOn (fun z => starRingEnd ℂ (sgn z) * (V : R3 → ℂ) z) B volume :=
          hV_intB.norm.mono' ((Complex.continuous_conj.measurable.comp hsgn_m).aestronglyMeasurable.mul hV_intB.aestronglyMeasurable)
            (Eventually.of_forall fun z => by rw [norm_mul, Complex.norm_conj]; exact mul_le_of_le_one_left (norm_nonneg _) (hs1 z))
        rw [hsub, integral_sub hi1 hi2, hpair_eq, sub_self]
      have hpt : (fun z => starRingEnd ℂ (sgn z) * diff z) =ᵐ[volume.restrict B] fun z => ((‖diffm z‖ : ℝ) : ℂ) := by
        refine hdiffm_ae.mono fun z hz => ?_
        dsimp only; rw [hz]; dsimp only [sgn]; split_ifs with h0
        · simp [h0]
        · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
          push_cast; field_simp [show (‖diffm z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h0]
      rw [integral_congr_ae hpt,
        show (fun z => ((‖diffm z‖ : ℝ) : ℂ)) = fun z => Complex.ofRealCLM ‖diffm z‖ from rfl,
        Complex.ofRealCLM.integral_comp_comm (hdiff_int.congr hdiffm_ae).norm] at h0
      exact Complex.ofReal_eq_zero.mp h0
    have hae0 : (fun z => ‖diffm z‖) =ᵐ[volume.restrict B] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hdiff_int.congr hdiffm_ae).norm).mp hint_diff0
    filter_upwards [hdiffm_ae, hae0] with z h1 h2
    have h3 : diff z = 0 := by rw [h1]; exact norm_eq_zero.mp h2
    exact sub_eq_zero.mp h3
  -- Patch countably many balls closedBall 0 R → a.e. on all of ℝ^3!
  have hunion : (Set.univ : Set R3) = ⋃ R : ℕ, Metric.closedBall (0 : R3) (R : ℝ) := by
    ext z; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, true_iff]
    exact exists_nat_ge ‖z‖
  have hnull : volume {z : R3 | (∫ τ in t₁..t₂, Ut τ z) ≠ (V : R3 → ℂ) z} = 0 := by
    have hsub : {z : R3 | (∫ τ in t₁..t₂, Ut τ z) ≠ (V : R3 → ℂ) z} ⊆
        ⋃ R : ℕ, (Metric.closedBall (0 : R3) (R : ℝ) ∩ {z : R3 | (∫ τ in t₁..t₂, Ut τ z) ≠ (V : R3 → ℂ) z}) := by
      intro z hz
      obtain ⟨R, hR⟩ := exists_nat_ge ‖z‖
      exact Set.mem_iUnion.mpr ⟨R, by rw [Metric.mem_closedBall, dist_zero_right]; exact hR, hz⟩
    refine measure_mono_null hsub (measure_iUnion_null fun R => ?_)
    have h1 := hball_ae R
    rw [ae_restrict_iff' measurableSet_closedBall, ae_iff] at h1
    convert h1 using 2
    ext z; simp [and_comm]
  exact ae_iff.mpr hnull

end ShortTimePart6


end NonlinearDuhamelB8Proof

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1_H1_R1.H4 := by
  open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
    NonlinearDuhamelB8Proof in
  obtain ⟨C_nl, hCnl_pos, hbnl⟩ := B8_nonlinear_duhamel_bound
  refine ⟨C_nl, hCnl_pos, ?_⟩
  intro C_emb hCemb hB12 l hl c d t₁ t₂ hc hcd hd ht₁ ht₂ u1 u0 hu1_c hu0_c hu1_s hu0_s K6 hK6 hL6 hL10_1 hL10_0
  let NdiffL2 : ℝ → L2R3 := fun τ =>
    toL2 (fun x => ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x) - toL2 (fun x => ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x)
  have hNdiff_int : IntegrableOn NdiffL2 (Icc c d) volume :=
    (integrableOn_NL_L2_gen hu1_c hu1_s hL10_1).sub (integrableOn_NL_L2_gen hu0_c hu0_s hL10_0)
  have hNdiff_ae : ∀ τ ∈ Icc c d, (NdiffL2 τ : R3 → ℂ) =ᵐ[volume]
      fun x => ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x - ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x := fun τ hτ => by
    obtain ⟨f1, hf1⟩ := hu1_s τ hτ; obtain ⟨f0, hf0⟩ := hu0_s τ hτ
    have hm1 : MemLp (fun x => ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x) 2 volume := by simpa [hf1] using memLp_schwartz_NL f1
    have hm0 : MemLp (fun x => ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x) 2 volume := by simpa [hf0] using memLp_schwartz_NL f0
    filter_upwards [Lp.coeFn_sub (toL2 (fun x => ((‖u1 τ x‖ ^ 4 : ℝ) : ℂ) * u1 τ x))
      (toL2 (fun x => ((‖u0 τ x‖ ^ 4 : ℝ) : ℂ) * u0 τ x)), toL2_coeFn hm1, toL2_coeFn hm0] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  obtain ⟨hret_bd, hfree_bd⟩ := hbnl C_emb hCemb hB12 l c d t₁ hl hcd ht₁ u1 u0 hu1_c hu0_c hu1_s hu0_s
    NdiffL2 hNdiff_int hNdiff_ae K6 hK6.le (fun τ hτ => (hL6 τ hτ).symm)
  have hL2_B8 : ∀ (g : R3 → ℂ) (v : L2R3), g =ᵐ[volume] (v : R3 → ℂ) →
      ∀ h : R3, (∫⁻ y : R3, ENNReal.ofReal (‖g (y + h) - g y‖ ^ 4)) ^ (2 : ℝ) =
        (L2LrNorm 4 (translateL2 h v - v)) ^ (8 : ℝ) := fun g v hgv h => by
    have htr : (translateL2 h v - v : L2R3) =ᵐ[volume] fun y => g (y + h) - g y := by
      filter_upwards [Lp.coeFn_sub (translateL2 h v) v,
        translateL2_ae_eq_of_ae_eq h hgv.symm, hgv.symm] with y h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [L2LrNorm_eq_of_ae_eq htr, ← ENNReal.rpow_mul, show (1 / 4 : ℝ) * 8 = 2 by norm_num]
    congr 1; exact lintegral_congr fun y => by rw [Real.rpow_ofNat]
  constructor
  · refine (setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_).le.trans hret_bd
    have hnd := nd_pointwise_ae_eq_Nduh hcd ht₁ ht t hu1_c hu0_c hu1_s hu0_s hNdiff_int hNdiff_ae
    exact lintegral_congr fun h => by rw [hL2_B8 _ _ hnd h]
  · refine (setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_).le.trans (hfree_bd t₂ ht₂)
    have hnd := nd_pointwise_ae_eq_Nduh hcd ht₁ ht₂ t hu1_c hu0_c hu1_s hu0_s hNdiff_int hNdiff_ae
    have hfree_eq : schrodL2 (t - t₂) (-Complex.I • schrodL2 t₂ (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ))) =
        -Complex.I • schrodL2 t (∫ τ in t₁..t₂, schrodL2 (-τ) (NdiffL2 τ)) := by
      rw [map_smul, schrodL2_comp, sub_add_cancel]
    rw [← hfree_eq] at hnd
    exact lintegral_congr fun h => by rw [hL2_B8 _ _ hnd h]
