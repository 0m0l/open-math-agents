import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
# Proof of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1`

3D improved Strichartz / Besov refinement (`Keraani.R1.H1.R1.H1`) for the 3D energy-critical
defocusing nonlinear Schrodinger equation.
Credit: @ssydyc2
-/

namespace NLSCriticalKeraaniH1R1H1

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

/-- Weak-type `(1, q / 2)` bound for `riesz1D (2 / q)` (`q > 2`). -/
lemma riesz1D_weak_one {q : ℝ} (hq : 2 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {M : ℝ} (hM : 0 < M) (hg1 : ∫⁻ s, g s ≤ ENNReal.ofReal M) {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | ENNReal.ofReal lam < riesz1D (2 / q) g t} ≤
      ENNReal.ofReal (4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (M / lam) ^ (q / 2)) := by
  set α : ℝ := 2 / q with hα_def
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα_def, div_lt_one (by linarith)]; linarith
  set R : ℝ := (2 * M / lam) ^ (q / 2) with hR_def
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
      simp only [K₂]
      split_ifs with hgt
      · exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith))
      · exact bot_le
    calc ∫⁻ s, K₂ (t - s) * g s
        ≤ ∫⁻ s, ENNReal.ofReal (R ^ (-α)) * g s := lintegral_mono fun s => mul_le_mul' (hK₂_le s) le_rfl
      _ = ENNReal.ofReal (R ^ (-α)) * ∫⁻ s, g s := lintegral_const_mul _ hg
      _ ≤ ENNReal.ofReal (R ^ (-α)) * ENNReal.ofReal M := mul_le_mul' le_rfl hg1
      _ = ENNReal.ofReal (R ^ (-α) * M) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (lam / 2) := by
          congr 1
          rw [hR_def, ← rpow_mul (by positivity), hα_def]
          have hexp : q / 2 * -(2 / q) = -1 := by field_simp [show q ≠ 0 by linarith]
          rw [hexp, rpow_neg_one, inv_div]
          field_simp [hM.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    by_contra hlt
    push Not at hlt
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
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h1 : 2 / lam * (lam / 2) = 1 := by field_simp [hlam.ne']
    rw [h1, ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s} := measure_mono hsub_set
    _ = ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (lam / 2) *
          volume {t : ℝ | ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (2 / lam) * ∫⁻ t, ∫⁻ s, K₁ (t - s) * g s := mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal (2 / lam) * ((∫⁻ u, K₁ u) * ∫⁻ s, g s) := mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal (2 / lam) * (ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) * ENNReal.ofReal M) := by
          rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hg1)
    _ = ENNReal.ofReal (4 * 2 ^ (q / 2 - 1) / (1 - α) * (M / lam) ^ (q / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hR_def, ← rpow_mul (by positivity), hα_def]
          have hexp : q / 2 * (1 - 2 / q) = q / 2 - 1 := by field_simp [show q ≠ 0 by linarith]
          rw [hexp, mul_div_assoc, mul_rpow (by norm_num) (by positivity)]
          have hpow : (M / lam) ^ (q / 2 - 1) * (M / lam) = (M / lam) ^ (q / 2) := by
            calc (M / lam) ^ (q / 2 - 1) * (M / lam)
                = (M / lam) ^ (q / 2 - 1) * (M / lam) ^ (1 : ℝ) := by rw [rpow_one]
              _ = (M / lam) ^ (q / 2) := by rw [← rpow_add (by positivity), sub_add_cancel]
          calc 2 / lam * (2 / (1 - 2 / q) * (2 ^ (q / 2 - 1) * (M / lam) ^ (q / 2 - 1)) * M)
              = 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * ((M / lam) ^ (q / 2 - 1) * (M / lam)) := by ring
            _ = 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (M / lam) ^ (q / 2) := by rw [hpow]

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

/-- Weak-type `(p₁, 2q)` bound for `riesz1D (2 / q)` (`q > 2`), where `p₁ = 2q / (2q - 3)`. -/
lemma riesz1D_weak_p1 {q : ℝ} (hq : 2 < q) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {M : ℝ} (hM : 0 < M)
    (hgp : ∫⁻ s, (g s) ^ (2 * q / (2 * q - 3)) ≤ ENNReal.ofReal M)
    {lam : ℝ} (hlam : 0 < lam) :
    volume {t : ℝ | ENNReal.ofReal lam < riesz1D (2 / q) g t} ≤
      ENNReal.ofReal ((2 / (1 - 2 / q)) ^ (2 * q / (2 * q - 3)) *
        6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) *
        M ^ (2 * q - 3) / lam ^ (2 * q)) := by
  set α : ℝ := 2 / q with hα_def
  set p₁ : ℝ := 2 * q / (2 * q - 3) with hp₁_def
  set p₁' : ℝ := 2 * q / 3 with hp₁'_def
  have h2q3 : 0 < 2 * q - 3 := by linarith
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα_def, div_lt_one (by linarith)]; linarith
  have hp₁_gt1 : 1 < p₁ := by rw [hp₁_def, one_lt_div h2q3]; linarith
  have hp₁_conj : p₁.HolderConjugate p₁' := Real.holderConjugate_iff.mpr ⟨hp₁_gt1, by
    rw [hp₁_def, hp₁'_def]; field_simp [h2q3.ne', show q ≠ 0 by linarith]; ring⟩
  set N : ℝ := M ^ (1 / p₁) with hN_def
  have hN_pos : 0 < N := by positivity
  set R : ℝ := 6 ^ 3 * (2 * N / lam) ^ (2 * q) with hR_def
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
  have hK₂_norm : ∫⁻ u, (K₂ u) ^ p₁' = ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ)) := by
    have hrew : ∀ u : ℝ, (K₂ u) ^ p₁' =
        if R < |u| then ENNReal.ofReal (|u| ^ (-(4 / 3 : ℝ))) else 0 := fun u => by
      simp only [K₂]
      split_ifs with hgt
      · rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (abs_nonneg _) _) (by positivity),
          ← rpow_mul (abs_nonneg _), hα_def, hp₁'_def]
        congr 2
        field_simp [show q ≠ 0 by linarith]; ring
      · rw [ENNReal.zero_rpow_of_pos (by positivity)]
    simp_rw [hrew]
    rw [lintegral_abs_rpow_gt (by norm_num : (1 : ℝ) < 4 / 3) hR_pos]
    congr 1; norm_num
  have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
    intro t
    have hmK₂ : Measurable (fun s : ℝ => K₂ (t - s)) :=
      hK₂_m.comp (measurable_const.sub measurable_id)
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hp₁_conj.symm hmK₂.aemeasurable hg.aemeasurable
    have hshift : ∫⁻ s, (K₂ (t - s)) ^ p₁' = ∫⁻ u, (K₂ u) ^ p₁' :=
      lintegral_sub_left_eq_self (fun u => (K₂ u) ^ p₁') t
    rw [hshift, hK₂_norm] at hH
    calc ∫⁻ s, K₂ (t - s) * g s
        ≤ (ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (∫⁻ s, (g s) ^ p₁) ^ (1 / p₁) := hH
      _ ≤ (ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (ENNReal.ofReal M) ^ (1 / p₁) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hgp (by positivity))
      _ = ENNReal.ofReal ((6 * R ^ (-1 / 3 : ℝ)) ^ (1 / p₁') * N) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hM.le (by positivity),
              ← ENNReal.ofReal_mul (by positivity), hN_def]
      _ = ENNReal.ofReal (lam / 2) := by
            congr 1
            have hinner : 6 * R ^ (-1 / 3 : ℝ) = (2 * N / lam) ^ (-(2 * q / 3)) := by
              rw [hR_def, mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity)]
              have h6 : (6 : ℝ) * ((6 : ℝ) ^ 3) ^ (-1 / 3 : ℝ) = 1 := by
                rw [← rpow_natCast (6 : ℝ) 3, ← rpow_mul (by norm_num)]
                norm_num
              rw [← mul_assoc, h6, one_mul]
              congr 1; ring
            rw [hinner, ← rpow_mul (by positivity)]
            have hexp2 : -(2 * q / 3) * (1 / p₁') = -1 := by
              rw [hp₁'_def]; field_simp [show q ≠ 0 by linarith]
            rw [hexp2, rpow_neg_one, inv_div]
            field_simp [hN_pos.ne', hlam.ne']
  have hsub_set : {t : ℝ | ENNReal.ofReal lam < riesz1D α g t} ⊆
      {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    rw [hsplit t] at ht
    have hge : ENNReal.ofReal (lam / 2) ≤ ∫⁻ s, K₁ (t - s) * g s := by
      by_contra hlt
      push Not at hlt
      have hsum : (∫⁻ s, K₁ (t - s) * g s) + (∫⁻ s, K₂ (t - s) * g s) ≤
          ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) := add_le_add hlt.le (houter t)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
      exact not_le.mpr ht hsum
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    exact ENNReal.rpow_le_rpow hge (by positivity)
  have hm_conv : Measurable (fun t => (∫⁻ s, K₁ (t - s) * g s) ^ p₁) :=
    (((hK₁_m.comp (measurable_fst.sub measurable_snd)).mul
      (hg.comp measurable_snd)).lintegral_prod_right').pow_const p₁
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := volume) hm_conv.aemeasurable
    (ENNReal.ofReal ((lam / 2) ^ p₁))
  have hyoung := young_L1_Lp_ennreal hK₁_m hg hp₁_gt1.le
  have hK₁_int : ∫⁻ u, K₁ u = ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α)) :=
    lintegral_abs_rpow_le hα0 hα1 hR_pos
  have hinv : ENNReal.ofReal ((2 / lam) ^ p₁) * ENNReal.ofReal ((lam / 2) ^ p₁) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_rpow (by positivity) (by positivity)]
    have h1 : 2 / lam * (lam / 2) = 1 := by field_simp [hlam.ne']
    rw [h1, one_rpow, ENNReal.ofReal_one]
  calc volume {t : ℝ | ENNReal.ofReal lam < riesz1D α g t}
      ≤ volume {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁} :=
          measure_mono hsub_set
    _ = ENNReal.ofReal ((2 / lam) ^ p₁) * (ENNReal.ofReal ((lam / 2) ^ p₁) *
          volume {t : ℝ | ENNReal.ofReal ((lam / 2) ^ p₁) ≤ (∫⁻ s, K₁ (t - s) * g s) ^ p₁}) := by
          rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ∫⁻ t, (∫⁻ s, K₁ (t - s) * g s) ^ p₁ :=
          mul_le_mul' le_rfl hmarkov
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) * ((∫⁻ u, K₁ u) ^ p₁ * ∫⁻ s, (g s) ^ p₁) :=
          mul_le_mul' le_rfl hyoung
    _ ≤ ENNReal.ofReal ((2 / lam) ^ p₁) *
          ((ENNReal.ofReal (2 / (1 - α) * R ^ (1 - α))) ^ p₁ * ENNReal.ofReal M) := by
          rw [hK₁_int]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hgp)
    _ = ENNReal.ofReal ((2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
          2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h1a : 1 - α = (q - 2) / q := by rw [hα_def]; field_simp [show q ≠ 0 by linarith]
          have h2a_p1 : (1 - α) * p₁ = (2 * q - 4) / (2 * q - 3) := by
            rw [h1a, hp₁_def]; field_simp [show q ≠ 0 by linarith, h2q3.ne']; ring
          have hsum_exp : p₁ + 2 * q * ((1 - α) * p₁) = 2 * q := by
            rw [h2a_p1, hp₁_def]; field_simp [h2q3.ne']; ring
          have hR_pow : (R ^ (1 - α)) ^ p₁ =
              6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
              (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by
            rw [← rpow_mul hR_pos.le, hR_def, mul_rpow (by positivity) (by positivity),
              ← rpow_natCast (6 : ℝ) 3, ← rpow_mul (by norm_num), ← rpow_mul (by positivity),
              h2a_p1]
            congr 2; ring
          rw [mul_rpow (by positivity) (by positivity), hR_pow, hα_def]
          have hM_eq : M = N ^ p₁ := by
            rw [hN_def, ← rpow_mul hM.le, one_div_mul_cancel (by positivity), rpow_one]
          have hN_pow : N ^ (2 * q) = M ^ (2 * q - 3) := by
            rw [hN_def, ← rpow_mul hM.le, hp₁_def]
            congr 1; field_simp [show q ≠ 0 by linarith, h2q3.ne']
          have hcomb : (2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M =
              2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by
            have h1 : (2 / lam) ^ p₁ * M = (2 * N / lam) ^ p₁ := by
              rw [hM_eq, mul_div_right_comm, mul_rpow (by positivity) hN_pos.le]
            calc (2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M
                = ((2 / lam) ^ p₁ * M) * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by ring
              _ = (2 * N / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) := by rw [h1]
              _ = (2 * N / lam) ^ (p₁ + 2 * q * ((1 - α) * p₁)) := (rpow_add (by positivity) _ _).symm
              _ = (2 * N / lam) ^ (2 * q) := by rw [hsum_exp]
              _ = 2 ^ (2 * q) * N ^ (2 * q) / lam ^ (2 * q) := by
                  rw [div_rpow (by positivity) hlam.le, mul_rpow (by norm_num) hN_pos.le]
              _ = 2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by rw [hN_pow]
          have hα_back : 1 - 2 / q = 1 - α := rfl
          calc (2 / lam) ^ p₁ * ((2 / (1 - 2 / q)) ^ p₁ *
                (6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                  (2 * N / lam) ^ (2 * q * ((1 - α) * p₁))) * M)
              = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                ((2 / lam) ^ p₁ * (2 * N / lam) ^ (2 * q * ((1 - α) * p₁)) * M) := by ring
            _ = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                (2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q)) := by rw [hcomb]
            _ = (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) *
                2 ^ (2 * q) * M ^ (2 * q - 3) / lam ^ (2 * q) := by ring

/-- Strong-type `(q', q)` 1D Hardy-Littlewood-Sobolev inequality for `riesz1D (2 / q)` (`q > 2`). -/
lemma riesz1D_strong {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
      Integrable (fun s => (g s) ^ (q / (q - 1))) volume →
      ∫⁻ t, (riesz1D (2 / q) (fun s => ENNReal.ofReal (g s)) t) ^ q ≤
        ENNReal.ofReal (C * (∫ s, (g s) ^ (q / (q - 1))) ^ (q - 1)) := by
  set α : ℝ := 2 / q with hα_def
  set p : ℝ := q / (q - 1) with hp_def
  set p₁ : ℝ := 2 * q / (2 * q - 3) with hp₁_def
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have h2q3 : 0 < 2 * q - 3 := by linarith
  have hq_pos : 0 < q := by linarith
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by rw [hα_def, div_lt_one hq_pos]; linarith
  have hp_gt1 : 1 < p := by rw [hp_def, one_lt_div hq1]; linarith
  have hp1_gt_p : p < p₁ := by
    rw [hp_def, hp₁_def, div_lt_div_iff₀ hq1 h2q3]; nlinarith
  set K1 : ℝ := 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * 2 ^ (q / 2)
  set K2 : ℝ := (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) * 2 ^ (2 * q)
  set C : ℝ := q * K1 + (2 * q - 3) * K2
  have hK1_pos : 0 < K1 := by dsimp only [K1]; positivity
  have hK2_pos : 0 < K2 := by dsimp only [K2]; positivity
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  have hnorm : ∀ g : ℝ → ℝ, Measurable g → (∀ s, 0 ≤ g s) →
      Integrable (fun s => (g s) ^ p) volume →
      ∫ s, (g s) ^ p = 1 →
      ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q ≤ ENNReal.ofReal C := by
    intro g hg hg_nn hg_int hg1
    have hG_m : Measurable (fun s => ENNReal.ofReal (g s)) := ENNReal.measurable_ofReal.comp hg
    rw [lintegral_rpow_eq_lintegral_meas_lt_ennreal volume (measurable_riesz1D α hG_m) hq_pos]
    have htail : ∀ lam ∈ Ioi (0 : ℝ),
        volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          (ENNReal.ofReal (K1 * lam ^ (1 - q)) *
            ∫⁻ s, (if lam ^ (q - 1) < g s then ENNReal.ofReal (g s) else 0)) +
          (ENNReal.ofReal (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
            ∫⁻ s, (if g s ≤ lam ^ (q - 1) then ENNReal.ofReal ((g s) ^ p₁) else 0)) := by
      intro lam hlam
      have hlam_pos : 0 < lam := hlam
      set c : ℝ := lam ^ (q - 1) with hc_def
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
      have hsub_u : {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ⊆
          {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ∪
          {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} := by
        intro t ht
        simp only [Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        rw [hsplit_r t] at ht
        by_contra hnot
        push Not at hnot
        have hsum := add_le_add hnot.1 hnot.2
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at hsum
        exact not_le.mpr ht hsum
      have hmeas_add : volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} ≤
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} +
          volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} :=
        (measure_mono hsub_u).trans (measure_union_le _ _)
      have hg1_dom : ∀ s, g₁ s ≤ ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := fun s => by
        simp only [g₁]
        split_ifs with hgt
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
      have hc_1p : c ^ (1 - p) = lam⁻¹ := by
        rw [hc_def, ← rpow_mul hlam_pos.le, hp_def]
        have hexp : (q - 1) * (1 - q / (q - 1)) = -1 := by field_simp [hq1.ne']; ring
        rw [hexp, rpow_neg_one]
      have hI1_le : ∫⁻ s, g₁ s ≤ ENNReal.ofReal (lam⁻¹) := by
        calc ∫⁻ s, g₁ s ≤ ∫⁻ s, ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := lintegral_mono hg1_dom
          _ = ENNReal.ofReal (c ^ (1 - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam⁻¹) := by
              rw [hc_1p, ← ofReal_integral_eq_lintegral_ofReal hg_int
                (Eventually.of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
      have hterm1 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ≤
          ENNReal.ofReal (K1 * lam ^ (1 - q)) *
            ∫⁻ s, (if c < g s then ENNReal.ofReal (g s) else 0) := by
        set M1 : ℝ := (∫⁻ s, g₁ s).toReal with hM1_def
        have hI1_ne : ∫⁻ s, g₁ s ≠ ⊤ := (hI1_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM1_le : M1 ≤ lam⁻¹ := by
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
        have hwk1 := riesz1D_weak_one hq hg₁_m hM1_pos (le_of_eq (ENNReal.ofReal_toReal hI1_ne).symm) (by positivity : 0 < lam / 2)
        refine hwk1.trans ?_
        rw [show (∫⁻ s, if c < g s then ENNReal.ofReal (g s) else 0) = ENNReal.ofReal M1 from
          (ENNReal.ofReal_toReal hI1_ne).symm, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : M1 / (lam / 2) = 2 * (M1 / lam) := by ring
        rw [hdiv, mul_rpow (by norm_num) (by positivity), div_rpow hM1_pos.le hlam_pos.le]
        have hM1_pow : M1 ^ (q / 2) ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 := by
          calc M1 ^ (q / 2) = M1 ^ (q / 2 - 1) * M1 := by
                conv_lhs => rw [show q / 2 = (q / 2 - 1) + 1 by ring]
                rw [rpow_add hM1_pos, rpow_one]
            _ ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM1_pos.le hM1_le (by linarith)) hM1_pos.le
        have hlam_comb : (lam⁻¹) ^ (q / 2 - 1) / lam ^ (q / 2) = lam ^ (1 - q) := by
          rw [inv_rpow hlam_pos.le, div_eq_mul_inv, ← rpow_neg hlam_pos.le, ← rpow_neg hlam_pos.le,
            ← rpow_add hlam_pos]
          congr 1; ring
        calc 4 * 2 ^ (q / 2 - 1) / (1 - 2 / q) * (2 ^ (q / 2) * (M1 ^ (q / 2) / lam ^ (q / 2)))
            = K1 * (M1 ^ (q / 2) / lam ^ (q / 2)) := by dsimp only [K1]; ring
          _ ≤ K1 * ((lam⁻¹) ^ (q / 2 - 1) * M1 / lam ^ (q / 2)) := by
              gcongr
          _ = K1 * (((lam⁻¹) ^ (q / 2 - 1) / lam ^ (q / 2)) * M1) := by ring
          _ = K1 * lam ^ (1 - q) * M1 := by rw [hlam_comb]; ring
      have hg2_dom : ∀ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := fun s => by
        simp only [g₂]
        split_ifs with hgt
        · rw [ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
        · push Not at hgt
          rw [ENNReal.ofReal_rpow_of_nonneg (hg_nn s) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          by_cases hgs0 : g s = 0
          · rw [hgs0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
          · have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
            calc (g s) ^ p₁ = (g s) ^ (p₁ - p) * (g s) ^ p := by
                  rw [← rpow_add hgs_pos, sub_add_cancel]
              _ ≤ c ^ (p₁ - p) * (g s) ^ p :=
                  mul_le_mul_of_nonneg_right (rpow_le_rpow hgs_pos.le hgt (by linarith)) (by positivity)
      have hc_p1p : c ^ (p₁ - p) = lam ^ (q / (2 * q - 3)) := by
        rw [hc_def, ← rpow_mul hlam_pos.le, hp₁_def, hp_def]
        congr 1
        apply mul_right_cancel₀ (mul_ne_zero hq1.ne' h2q3.ne')
        calc (q - 1) * (2 * q / (2 * q - 3) - q / (q - 1)) * ((q - 1) * (2 * q - 3))
            = (q - 1) * (q - 1) * (2 * q / (2 * q - 3) * (2 * q - 3)) -
              (q - 1) * (2 * q - 3) * (q / (q - 1) * (q - 1)) := by ring
          _ = (q - 1) * (q - 1) * (2 * q) - (q - 1) * (2 * q - 3) * q := by
              rw [div_mul_cancel₀ _ h2q3.ne', div_mul_cancel₀ _ hq1.ne']
          _ = q * (q - 1) := by ring
          _ = q / (2 * q - 3) * (2 * q - 3) * (q - 1) := by rw [div_mul_cancel₀ _ h2q3.ne']
          _ = q / (2 * q - 3) * ((q - 1) * (2 * q - 3)) := by ring
      have hI2_le : ∫⁻ s, (g₂ s) ^ p₁ ≤ ENNReal.ofReal (lam ^ (q / (2 * q - 3))) := by
        calc ∫⁻ s, (g₂ s) ^ p₁ ≤ ∫⁻ s, ENNReal.ofReal (c ^ (p₁ - p) * (g s) ^ p) := lintegral_mono hg2_dom
          _ = ENNReal.ofReal (c ^ (p₁ - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal (lam ^ (q / (2 * q - 3))) := by
              rw [hc_p1p, ← ofReal_integral_eq_lintegral_ofReal hg_int
                (Eventually.of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
      have hterm2 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} ≤
          ENNReal.ofReal (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
            ∫⁻ s, (if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) := by
        set M2 : ℝ := (∫⁻ s, (g₂ s) ^ p₁).toReal with hM2_def
        have hI2_ne : ∫⁻ s, (g₂ s) ^ p₁ ≠ ⊤ := (hI2_le.trans_lt ENNReal.ofReal_lt_top).ne
        have hM2_le : M2 ≤ lam ^ (q / (2 * q - 3)) := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI2_le
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
        have hI2_eq : (∫⁻ s, if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) = ENNReal.ofReal M2 := by
          rw [hM2_def, ENNReal.ofReal_toReal hI2_ne]
          refine lintegral_congr fun s => ?_
          simp only [g₂]
          by_cases hle : g s ≤ c
          · rw [if_pos hle, if_neg (not_lt.mpr hle), ENNReal.ofReal_rpow_of_nonneg (hg_nn s) (by positivity)]
          · rw [if_neg hle, if_pos (lt_of_not_ge hle), ENNReal.zero_rpow_of_pos (by positivity)]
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
        have hwk2 := riesz1D_weak_p1 hq hg₂_m hM2_pos (le_of_eq (ENNReal.ofReal_toReal hI2_ne).symm) (by positivity : 0 < lam / 2)
        refine hwk2.trans ?_
        rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hdiv : (lam / 2) ^ (2 * q) = lam ^ (2 * q) / 2 ^ (2 * q) :=
          div_rpow hlam_pos.le (by norm_num) (2 * q)
        rw [hdiv, div_div_eq_mul_div]
        have hM2_pow : M2 ^ (2 * q - 3) ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 := by
          calc M2 ^ (2 * q - 3) = M2 ^ (2 * q - 4) * M2 := by
                conv_lhs => rw [show 2 * q - 3 = (2 * q - 4) + 1 by ring]
                rw [rpow_add hM2_pos, rpow_one]
            _ ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 :=
                mul_le_mul_of_nonneg_right (rpow_le_rpow hM2_pos.le hM2_le (by linarith)) hM2_pos.le
        have hlam_comb : (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) / lam ^ (2 * q) =
            lam ^ (-1 - q / (2 * q - 3) - (q - 1)) := by
          rw [← rpow_mul hlam_pos.le, ← rpow_sub hlam_pos]
          congr 1
          apply mul_right_cancel₀ h2q3.ne'
          calc (q / (2 * q - 3) * (2 * q - 4) - 2 * q) * (2 * q - 3)
              = (q / (2 * q - 3) * (2 * q - 3)) * (2 * q - 4) - 2 * q * (2 * q - 3) := by ring
            _ = q * (2 * q - 4) - 2 * q * (2 * q - 3) := by rw [div_mul_cancel₀ _ h2q3.ne']
            _ = (-1 - (q - 1)) * (2 * q - 3) - q := by ring
            _ = (-1 - (q - 1)) * (2 * q - 3) - (q / (2 * q - 3) * (2 * q - 3)) := by
                rw [div_mul_cancel₀ _ h2q3.ne']
            _ = (-1 - q / (2 * q - 3) - (q - 1)) * (2 * q - 3) := by ring
        calc (2 / (1 - 2 / q)) ^ p₁ * 6 ^ (3 * (2 * q - 4) / (2 * q - 3)) * 2 ^ (2 * q) *
              M2 ^ (2 * q - 3) * 2 ^ (2 * q) / lam ^ (2 * q)
            = K2 * (M2 ^ (2 * q - 3) / lam ^ (2 * q)) := by dsimp only [K2]; ring
          _ ≤ K2 * ((lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 / lam ^ (2 * q)) := by gcongr
          _ = K2 * (((lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) / lam ^ (2 * q)) * M2) := by ring
          _ = K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * M2 := by rw [hlam_comb]; ring
      exact hmeas_add.trans (add_le_add hterm1 hterm2)
    have hstep : ∫⁻ lam in Ioi (0 : ℝ),
          volume {t : ℝ | ENNReal.ofReal lam < riesz1D α (fun s => ENNReal.ofReal (g s)) t} *
          ENNReal.ofReal (q * lam ^ (q - 1)) ≤
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0)) +
        (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          (if g s ≤ lam ^ (q - 1) then
            ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0)) := by
      have hm_part1 : Measurable (fun lam : ℝ => ∫⁻ s,
          if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) := by
        have hprod : Measurable (fun u : ℝ × ℝ =>
            if u.1 ^ (q - 1) < g u.2 then ENNReal.ofReal (q * K1 * g u.2) else 0) :=
          ((measurable_const.mul (hg.comp measurable_snd)).ennreal_ofReal).ite
            (measurableSet_lt (measurable_fst.pow_const (q - 1)) (hg.comp measurable_snd))
            measurable_const
        exact hprod.lintegral_prod_right'
      rw [← lintegral_add_left hm_part1]
      refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun lam hlam => ?_)
      have hlam_pos : 0 < lam := hlam
      have ht := mul_le_mul' (htail lam hlam) (le_refl (ENNReal.ofReal (q * lam ^ (q - 1))))
      refine ht.trans_eq ?_
      rw [add_mul]
      congr 1
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : lam ^ (1 - q) * lam ^ (q - 1) = 1 := by
            rw [← rpow_add hlam_pos, show (1 - q) + (q - 1) = 0 by ring, rpow_zero]
          calc K1 * lam ^ (1 - q) * (q * lam ^ (q - 1)) * g s
              = q * K1 * (lam ^ (1 - q) * lam ^ (q - 1)) * g s := by ring
            _ = q * K1 * g s := by rw [hpow, mul_one]
        · simp
      · rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun s => ?_
        split_ifs
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1) =
              lam ^ (-1 - q / (2 * q - 3)) := by
            rw [← rpow_add hlam_pos, sub_add_cancel]
          calc K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * (q * lam ^ (q - 1)) * (g s) ^ p₁
              = q * K2 * (lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1)) * (g s) ^ p₁ := by ring
            _ = q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁ := by rw [hpow]
        · simp
    refine hstep.trans ?_
    have hP1 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) =
        ENNReal.ofReal (q * K1) := by
      have hm1 : Measurable (fun u : ℝ × ℝ =>
          if u.1 ^ (q - 1) < g u.2 then ENNReal.ofReal (q * K1 * g u.2) else 0) :=
        ((measurable_const.mul (hg.comp measurable_snd)).ennreal_ofReal).ite
          (measurableSet_lt (measurable_fst.pow_const (q - 1)) (hg.comp measurable_snd))
          measurable_const
      rw [lintegral_lintegral_swap hm1.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) =
          ENNReal.ofReal (q * K1 * (g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · have hzero : ∀ lam ∈ Ioi (0 : ℝ), ¬(lam ^ (q - 1) < g s) := fun lam hlam => by
            rw [hgs0]; exact not_lt.mpr (rpow_nonneg (le_of_lt hlam) _)
          rw [setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => if_neg (hzero lam hlam)),
            lintegral_zero, hgs0, Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero]
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (1 / (q - 1))
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (lam ^ (q - 1) < g s ↔ lam < B) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hlt
            have h1 := rpow_lt_rpow (rpow_nonneg hlam_pos.le _) hlt (by positivity : 0 < 1 / (q - 1))
            rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
          · intro hlt
            have h1 := rpow_lt_rpow hlam_pos.le hlt hq1
            rwa [← rpow_mul hgs_pos.le, one_div_mul_cancel hq1.ne', rpow_one] at h1
        have hind : ∀ lam ∈ Ioi (0 : ℝ),
            (if lam ^ (q - 1) < g s then ENNReal.ofReal (q * K1 * g s) else 0) =
            (Iio B).indicator (fun _ => ENNReal.ofReal (q * K1 * g s)) lam := fun lam hlam => by
          simp only [hiff lam hlam, Set.indicator, Set.mem_Iio]
        rw [setLIntegral_congr_fun measurableSet_Ioi hind,
          lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          show Iio B ∩ Ioi (0 : ℝ) = Ioo 0 B from Set.inter_comm _ _,
          setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [B]
        calc q * K1 * g s * (g s) ^ (1 / (q - 1))
            = q * K1 * ((g s) ^ (1 : ℝ) * (g s) ^ (1 / (q - 1))) := by rw [rpow_one]; ring
          _ = q * K1 * (g s) ^ p := by
              rw [← rpow_add hgs_pos, hp_def]
              congr 2; field_simp [hq1.ne']; ring
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul (q * K1))
        (Eventually.of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
        integral_const_mul, hg1, mul_one]
    have hP2 : (∫⁻ lam in Ioi (0 : ℝ), ∫⁻ s,
          if g s ≤ lam ^ (q - 1) then
            ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
        ENNReal.ofReal ((2 * q - 3) * K2) := by
      have hm2 : Measurable (fun u : ℝ × ℝ =>
          if g u.2 ≤ u.1 ^ (q - 1) then
            ENNReal.ofReal (q * K2 * u.1 ^ (-1 - q / (2 * q - 3)) * (g u.2) ^ p₁) else 0) :=
        (((measurable_const.mul (measurable_fst.pow_const (-1 - q / (2 * q - 3)))).mul
          ((hg.comp measurable_snd).pow_const p₁)).ennreal_ofReal).ite
          (measurableSet_le (hg.comp measurable_snd) (measurable_fst.pow_const (q - 1)))
          measurable_const
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      have hinner : ∀ s, (∫⁻ lam in Ioi (0 : ℝ),
            if g s ≤ lam ^ (q - 1) then
              ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
          ENNReal.ofReal ((2 * q - 3) * K2 * (g s) ^ p) := by
        intro s
        by_cases hgs0 : g s = 0
        · simp [hgs0, Real.zero_rpow (by positivity : p₁ ≠ 0), Real.zero_rpow (by positivity : p ≠ 0)]
        have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
        set B : ℝ := (g s) ^ (1 / (q - 1))
        have hB_pos : 0 < B := by positivity
        have hiff : ∀ lam ∈ Ioi (0 : ℝ), (g s ≤ lam ^ (q - 1) ↔ B ≤ lam) := fun lam hlam => by
          have hlam_pos : 0 < lam := hlam
          constructor
          · intro hle
            have h1 := rpow_le_rpow hgs_pos.le hle (by positivity : 0 ≤ 1 / (q - 1))
            rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
          · intro hle
            have h1 := rpow_le_rpow hB_pos.le hle hq1.le
            rwa [← rpow_mul hgs_pos.le, one_div_mul_cancel hq1.ne', rpow_one] at h1
        have hcongr : (∫⁻ lam in Ioi (0 : ℝ),
            if g s ≤ lam ^ (q - 1) then
              ENNReal.ofReal (q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁) else 0) =
            ENNReal.ofReal (q * K2 * (g s) ^ p₁) *
              ∫⁻ lam in Ioi B, ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3))) := by
          have hset_eq : (∫⁻ lam in Ioi B, ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3)))) =
              ∫⁻ lam in Ioi (0 : ℝ),
                (if B ≤ lam then ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3))) else 0) := by
            have hind : ∀ lam : ℝ,
                (if B ≤ lam then ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3))) else 0) =
                (Ici B).indicator (fun lam => ENNReal.ofReal (lam ^ (-1 - q / (2 * q - 3)))) lam :=
              fun lam => by simp [Set.indicator]
            simp_rw [hind]
            rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
              show Ici B ∩ Ioi (0 : ℝ) = Ici B from Set.inter_eq_left.mpr (fun x hx => hB_pos.trans_le hx),
              Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ))).symm]
          rw [hset_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
          simp only [hiff lam hlam]
          by_cases hle : B ≤ lam
          · rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          · rw [if_neg hle, if_neg hle, mul_zero]
        rw [hcongr]
        have hlt_m1 : -1 - q / (2 * q - 3) < -1 := by linarith [div_pos hq_pos h2q3]
        have hint_tail : IntegrableOn (fun lam : ℝ => lam ^ (-1 - q / (2 * q - 3))) (Ioi B) volume :=
          integrableOn_Ioi_rpow_of_lt hlt_m1 hB_pos
        rw [← ofReal_integral_eq_lintegral_ofReal hint_tail
          (ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => rpow_nonneg (hB_pos.trans hlam).le _),
          integral_Ioi_rpow_of_lt hlt_m1 hB_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hexp_t : -1 - q / (2 * q - 3) + 1 = -(q / (2 * q - 3)) := by ring
        rw [hexp_t]
        have hB_pow : B ^ (-(q / (2 * q - 3))) = (g s) ^ (p - p₁) := by
          dsimp only [B]
          rw [← rpow_mul hgs_pos.le, hp_def, hp₁_def]
          congr 1
          apply mul_right_cancel₀ (mul_ne_zero hq1.ne' h2q3.ne')
          calc 1 / (q - 1) * -(q / (2 * q - 3)) * ((q - 1) * (2 * q - 3))
              = -(1 / (q - 1) * (q - 1)) * (q / (2 * q - 3) * (2 * q - 3)) := by ring
            _ = -q := by rw [one_div_mul_cancel hq1.ne', div_mul_cancel₀ _ h2q3.ne']; ring
            _ = q * (2 * q - 3) - 2 * q * (q - 1) := by ring
            _ = (q / (q - 1) * (q - 1)) * (2 * q - 3) - (2 * q / (2 * q - 3) * (2 * q - 3)) * (q - 1) := by
                rw [div_mul_cancel₀ _ hq1.ne', div_mul_cancel₀ _ h2q3.ne']
            _ = (q / (q - 1) - 2 * q / (2 * q - 3)) * ((q - 1) * (2 * q - 3)) := by ring
        rw [hB_pow]
        have hrat : q * K2 * (g s) ^ p₁ * (-(g s) ^ (p - p₁) / -(q / (2 * q - 3))) =
            (2 * q - 3) * K2 * ((g s) ^ p₁ * (g s) ^ (p - p₁)) := by
          field_simp [hq_pos.ne', h2q3.ne']
        rw [hrat, ← rpow_add hgs_pos, add_sub_cancel]
      simp_rw [hinner]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul ((2 * q - 3) * K2))
        (Eventually.of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
        integral_const_mul, hg1, mul_one]
    rw [hP1, hP2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  intro g hg hg_nn hg_int
  set A : ℝ := ∫ s, (g s) ^ p with hA_def
  have hA_nn : 0 ≤ A := integral_nonneg fun s => rpow_nonneg (hg_nn s) _
  by_cases hA0 : A = 0
  · have hgp_ae : (fun s => (g s) ^ p) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun s => rpow_nonneg (hg_nn s) _) hg_int).mp hA0
    have hg_ae0 : g =ᵐ[volume] 0 := by
      filter_upwards [hgp_ae] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      by_contra hne
      have hpos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hne)
      exact (rpow_pos_of_pos hpos p).ne' hs
    have hr0 : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t = 0 := fun t => by
      rw [riesz1D]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      · exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul
          (ENNReal.measurable_ofReal.comp hg)).aemeasurable
      · filter_upwards [hg_ae0] with s hs; simp [hs]
    have hzero : ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q = 0 := by
      simp_rw [hr0, ENNReal.zero_rpow_of_pos hq_pos, lintegral_zero]
    rw [hzero]; exact bot_le
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
  set N : ℝ := A ^ (1 / p) with hN_def
  have hN_pos : 0 < N := by positivity
  let g0 : ℝ → ℝ := fun s => g s / N
  have hg0_m : Measurable g0 := hg.div_const N
  have hg0_nn : ∀ s, 0 ≤ g0 s := fun s => div_nonneg (hg_nn s) hN_pos.le
  have hg0_pow : ∀ s, (g0 s) ^ p = (g s) ^ p / A := fun s => by
    dsimp only [g0]
    rw [div_rpow (hg_nn s) hN_pos.le, hN_def, ← rpow_mul hA_pos.le,
      one_div_mul_cancel (by positivity), rpow_one]
  have hg0_int : Integrable (fun s => (g0 s) ^ p) volume := by
    simp_rw [hg0_pow]; exact hg_int.div_const A
  have hg0_1 : ∫ s, (g0 s) ^ p = 1 := by
    simp_rw [hg0_pow]; rw [integral_div, ← hA_def, div_self hA_pos.ne']
  have hscale : ∀ t, riesz1D α (fun s => ENNReal.ofReal (g s)) t =
      ENNReal.ofReal N * riesz1D α (fun s => ENNReal.ofReal (g0 s)) t := fun t => by
    rw [riesz1D, riesz1D, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul hN_pos.le]
    congr 2; dsimp only [g0]; field_simp [hN_pos.ne']
  simp_rw [hscale, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)]
  calc (ENNReal.ofReal N) ^ q * ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g0 s)) t) ^ q
      ≤ (ENNReal.ofReal N) ^ q * ENNReal.ofReal C :=
        mul_le_mul' le_rfl (hnorm g0 hg0_m hg0_nn hg0_int hg0_1)
    _ = ENNReal.ofReal (C * A ^ (q - 1)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hN_pos.le hq_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hN_def, ← rpow_mul hA_pos.le, hp_def]
        have hexp : 1 / (q / (q - 1)) * q = q - 1 := by field_simp [hq_pos.ne', hq1.ne']
        rw [hexp, mul_comm]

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
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]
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
  by_cases htop : (∫⁻ s in E, (L2LrNorm r' (F s)) ^ q') ^ (1 / q') = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']; exact le_top
  have hpow_ne_top : ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' ≠ ⊤ := by
    intro h; apply htop; rw [h, ENNReal.top_rpow_of_pos (by positivity)]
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

end StrichartzEstimates

section ImprovedStrichartzProof

open MeasureTheory Set Filter Real FourierTransform Complex Function EuclideanSpace NLSCritical
open scoped ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology

noncomputable def Ufree (t : ℝ) (f : R3 → ℂ) (x : R3) : ℂ :=
  𝓕⁻ (fun ξ => schrodMult t ξ * 𝓕 f ξ) x

noncomputable def h1NormSq (w : SchwartzMap R3 ℂ) : ℝ :=
  ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2

lemma freq_kin_integrable (w : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) volume := by
  let Fw : SchwartzMap R3 ℂ := 𝓕 w
  have hF : ∀ ξ : R3, 𝓕 (w : R3 → ℂ) ξ = Fw ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  simp_rw [hF]
  obtain ⟨M, hM⟩ := Fw.decay' 0 0
  have hMle : ∀ ξ : R3, ‖Fw ξ‖ ≤ M := fun ξ => by
    have h1 := hM ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1; exact h1
  have hint1 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖Fw ξ‖) volume := Fw.integrable_pow_mul volume 2
  refine (hint1.const_mul M).mono' (((continuous_norm.pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖Fw ξ‖ ^ 2 ≤ M * ‖Fw ξ‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (hMle ξ) (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
  linarith

lemma plancherel_kinetic_exact (w : SchwartzMap R3 ℂ) :
    ∫ x : R3, (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) =
      (4 * π ^ 2) * h1NormSq w := by
  let Fw : SchwartzMap R3 ℂ := 𝓕 w
  have hF_eq : ∀ ξ : R3, 𝓕 (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) volume :=
    freq_kin_integrable w
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * π ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖𝓕 (djw : R3 → ℂ) ξ‖ ^ 2 := by
      have hsq : ∀ φ : SchwartzMap R3 ℂ, ∫ x : R3, ‖(φ : R3 → ℂ) x‖ ^ 2 = ‖φ.toLp 2 volume‖ ^ 2 := fun φ => by
        have hmem := φ.memLp 2 volume
        have hnorm : ‖φ.toLp 2 volume‖ = (eLpNorm (φ : R3 → ℂ) 2 volume).toReal := by
          have hcoe : (φ.toLp 2 volume : R3 → ℂ) =ᵐ[volume] (φ : R3 → ℂ) := hmem.coeFn_toLp
          rw [Lp.norm_def, eLpNorm_congr_ae hcoe]
        rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
        norm_num
        have hint : Integrable (fun x : R3 => ‖(φ : R3 → ℂ) x‖ ^ 2) volume := by
          simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖𝓕 (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((𝓕 djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (𝓕 djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, 𝓕 (djw : R3 → ℂ) ξ =
        (2 * π * Complex.I * (ξ j : ℂ)) * 𝓕 (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (𝓕 djw : SchwartzMap R3 ℂ) ξ = 𝓕 (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖𝓕 (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * π ^ 2) * ((ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * π * |ξ j|) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * π ^ 2) * (|ξ j| ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * π ^ 2) * ((ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  rw [integral_finset_sum Finset.univ fun j _ => hdj_int j]
  have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      ∑ j : Fin 3, (4 * π ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖𝓕 (w : R3 → ℂ) ξ‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => hterm j
  rw [hsum, ← Finset.mul_sum]; congr 1
  rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
  rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]

lemma h1NormSq_le_energy (w : SchwartzMap R3 ℂ) :
    (2 * π ^ 2) * h1NormSq w ≤ NLSCritical.energy (w : R3 → ℂ) := by
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hsum_int : Integrable (fun x : R3 => ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume :=
    integrable_finset_sum _ fun j _ => hdj_int j
  have h6_int : Integrable (fun x : R3 => (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
    ((w.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul (1 / 6)
  unfold NLSCritical.energy
  rw [integral_add (hsum_int.const_mul (1 / 2)) h6_int, integral_const_mul, plancherel_kinetic_exact w]
  have h6_nn : 0 ≤ ∫ x : R3, (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6 := integral_nonneg fun _ => by positivity
  linarith

lemma Ufree_eq_ae_schrodFun (d : SchwartzMap R3 ℂ) (t : ℝ) :
    (fun y : R3 => Ufree t (d : R3 → ℂ) y) =ᵐ[volume] schrodFun t (d : R3 → ℂ) := by
  symm
  rw [schrodFun_of_memLp _ (d.memLp 2 volume)]
  let g : R3 → ℂ := fun ζ => schrodMult t ζ * 𝓕 (d : R3 → ℂ) ζ
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  have hg1 : Integrable g volume := by
    refine (𝓕 d).integrable.norm.mono'
      (by dsimp only [g]; simp_rw [hFd]; exact ((continuous_schrodMult _).mul (𝓕 d).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFd])
  have hg2 : MemLp g 2 volume := by
    refine ((𝓕 d).memLp 2 volume).norm.mono'
      (by dsimp only [g]; simp_rw [hFd]; exact ((continuous_schrodMult _).mul (𝓕 d).continuous).aestronglyMeasurable)
      (Eventually.of_forall fun ζ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul, hFd])
  have hlp : schrodL2 t ((d.memLp 2 volume).toLp (d : R3 → ℂ)) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
    unfold schrodL2
    simp only [LinearIsometry.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
    refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
    apply Lp.ext
    filter_upwards [schrodMultL2_coeFn t (Lp.fourierTransformₗᵢ R3 ℂ ((d.memLp 2 volume).toLp (d : R3 → ℂ))),
      fourierL2_eq_ae_fourier d.integrable (d.memLp 2 volume), hg2.coeFn_toLp] with ζ h1 h2 h3
    change ((schrodMultL2 t) ((Lp.fourierTransformₗᵢ R3 ℂ) ((d.memLp 2 volume).toLp (d : R3 → ℂ))) : R3 → ℂ) ζ = _
    rw [h1, h2, h3]
  rw [hlp]
  filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with z hz
  rw [hz]; rfl

lemma Ufree_continuous_joint (d : SchwartzMap R3 ℂ) :
    Continuous (fun p : ℝ × R3 => Ufree p.1 (d : R3 → ℂ) p.2) := by
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  have heq : (fun p : ℝ × R3 => Ufree p.1 (d : R3 → ℂ) p.2) =
      fun p => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        (schrodMult p.1 ξ * (𝓕 d : SchwartzMap R3 ℂ) ξ) := by
    ext p; unfold Ufree; rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, hFd]
  rw [heq]
  refine continuous_of_dominated (bound := fun ξ : R3 => ‖(𝓕 d : SchwartzMap R3 ℂ) ξ‖) ?_ ?_
    (𝓕 d).integrable.norm ?_
  · intro p
    have hc : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        (schrodMult p.1 ξ * (𝓕 d : SchwartzMap R3 ℂ) ξ)) := by
      have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
        have h : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
            fun ξ => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
          ext ξ; rw [Real.fourierChar_apply]
        rw [h]
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip p.2).continuous)).mul continuous_const)
      exact h1.mul ((continuous_schrodMult p.1).mul (𝓕 d).continuous)
    exact hc.aestronglyMeasurable
  · intro p; refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_fourierChar_coe, one_mul, norm_mul, norm_schrodMult, one_mul]
  · refine Eventually.of_forall fun ξ => ?_
    have h1 : Continuous (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun p => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext p; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ ξ).continuous.comp continuous_snd))).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × R3 => schrodMult p.1 ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)
    exact h1.mul (h2.mul continuous_const)

lemma Ufree_L10_spatial_integrable (d : SchwartzMap R3 ℂ) (t : ℝ) :
    Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume := by
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  set C₁ : ℝ := ∫ ξ : R3, ‖(𝓕 d : SchwartzMap R3 ℂ) ξ‖
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  have hlinf : ∀ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ≤ C₁ := fun y => by
    unfold Ufree; rw [Real.fourierInv_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (𝓕 d).integrable.norm fun ξ => ?_
    · refine (𝓕 d).integrable.norm.congr (Eventually.of_forall fun ξ => ?_)
      dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        norm_schrodMult, one_mul, hFd]
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
        norm_schrodMult, one_mul, hFd]
  have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
    have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
      rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
    exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
  refine (h2_int.const_mul (C₁ ^ 8)).mono'
    ((((Ufree_continuous_joint d).comp (continuous_const.prodMk continuous_id)).norm.pow 10).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h8 : ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 ≤ C₁ ^ 8 := pow_le_pow_left₀ (norm_nonneg _) (hlinf y) 8
  have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖Ufree t (d : R3 → ℂ) y‖)
  linarith only [hm, show ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 = ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 * ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 by ring]

lemma Ufree_L10_time_integrable (d : SchwartzMap R3 ℂ) :
    Integrable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume := by
  have hFd : ∀ ζ, 𝓕 (d : R3 → ℂ) ζ = (𝓕 d : SchwartzMap R3 ℂ) ζ :=
    fun ζ => (congrFun (SchwartzMap.fourier_coe d) ζ).symm
  set C₁ : ℝ := ∫ ξ : R3, ‖(𝓕 d : SchwartzMap R3 ℂ) ξ‖
  set L1 : ℝ := ∫ y : R3, ‖(d : R3 → ℂ) y‖
  set L2 : ℝ := ∫ y : R3, ‖(d : R3 → ℂ) y‖ ^ 2
  have hC₁_nn : 0 ≤ C₁ := integral_nonneg fun _ => norm_nonneg _
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => norm_nonneg _
  have hL2_nn : 0 ≤ L2 := integral_nonneg fun _ => sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun t : ℝ => ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10) volume :=
    ((((Ufree_continuous_joint d).norm.pow 10).aestronglyMeasurable).integral_prod_right')
  have h2_val : ∀ t : ℝ, ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 = L2 := fun t => by
    have h2s : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
      rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
    have hcongr : ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 = ∫ y : R3, ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2 :=
      integral_congr_ae (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    rw [hcongr, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) h2s.aestronglyMeasurable,
      schrodFun_L2_isometry t (d.memLp 2 volume),
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) ((d.memLp 2 volume).norm.integrable_sq).aestronglyMeasurable]
  have hbd_all : ∀ t : ℝ, ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 ≤ C₁ ^ 8 * L2 := fun t => by
    have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
      have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
        rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
      exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    have hlinf : ∀ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ≤ C₁ := fun y => by
      unfold Ufree; rw [Real.fourierInv_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono ?_ (𝓕 d).integrable.norm fun ξ => ?_
      · refine (𝓕 d).integrable.norm.congr (Eventually.of_forall fun ξ => ?_)
        dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          norm_schrodMult, one_mul, hFd]
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          norm_schrodMult, one_mul, hFd]
    have hmono := integral_mono (Ufree_L10_spatial_integrable d t) (h2_int.const_mul (C₁ ^ 8)) fun y => by
      have h8 := pow_le_pow_left₀ (norm_nonneg _) (hlinf y) 8
      have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖Ufree t (d : R3 → ℂ) y‖)
      linarith only [hm, show ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 = ‖Ufree t (d : R3 → ℂ) y‖ ^ 8 * ‖Ufree t (d : R3 → ℂ) y‖ ^ 2 by ring]
    rwa [integral_const_mul, h2_val t] at hmono
  have hbd_far : ∀ t : ℝ, 1 ≤ |t| → ∫ y : R3, ‖Ufree t (d : R3 → ℂ) y‖ ^ 10 ≤ L1 ^ 8 * L2 / (1 + t ^ 2) := fun t ht => by
    have ht_ne : t ≠ 0 := by intro h0; subst h0; norm_num at ht
    have hdisp := schrodFun_dispersive_L1_Linf ht_ne d.integrable (d.memLp 2 volume)
    set B : ℝ := (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * L1
    have hB_nn : 0 ≤ B := by positivity
    have h2_int : Integrable (fun y : R3 => ‖Ufree t (d : R3 → ℂ) y‖ ^ 2) volume := by
      have hs2 : Integrable (fun y : R3 => ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2) volume := by
        rw [schrodFun_of_memLp _ (d.memLp 2 volume)]; exact (Lp.memLp _).norm.integrable_sq
      exact hs2.congr (by filter_upwards [Ufree_eq_ae_schrodFun d t] with y hy; rw [hy])
    have hmono := integral_mono_ae (Ufree_L10_spatial_integrable d t) (h2_int.const_mul (B ^ 8)) (by
      filter_upwards [Ufree_eq_ae_schrodFun d t, hdisp] with y hy hz
      rw [hy]
      have h8 := pow_le_pow_left₀ (norm_nonneg _) hz 8
      have hm := mul_le_mul_of_nonneg_right h8 (sq_nonneg ‖schrodFun t (d : R3 → ℂ) y‖)
      linarith only [hm, show ‖schrodFun t (d : R3 → ℂ) y‖ ^ 10 = ‖schrodFun t (d : R3 → ℂ) y‖ ^ 8 * ‖schrodFun t (d : R3 → ℂ) y‖ ^ 2 by ring])
    rw [integral_const_mul, h2_val t] at hmono
    refine hmono.trans ?_
    have hB8 : B ^ 8 = (4 * π * |t|) ^ (-(12 : ℝ)) * L1 ^ 8 := by
      dsimp only [B]; rw [mul_pow, ← Real.rpow_natCast ((4 * π * |t|) ^ (-(3 / 2 : ℝ))),
        ← Real.rpow_mul (by positivity)]; norm_num
    rw [hB8, mul_assoc]
    have h4pi : (4 * π * |t|) ^ (-(12 : ℝ)) ≤ (1 + t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine inv_anti₀ (by positivity) ?_
      have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
      have h1 : 1 + t ^ 2 ≤ 2 * t ^ 2 := by linarith
      have h2 : 2 * t ^ 2 ≤ (4 * π * |t|) ^ 2 := by
        have hp : 3 < π := Real.pi_gt_three
        have : (4 * π * |t|) ^ 2 = 16 * π ^ 2 * t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
        rw [this]; have hp2 : 9 < π ^ 2 := by nlinarith [hp]
        nlinarith [sq_nonneg t, hp2]
      have h3 : (1 : ℝ) ≤ 4 * π * |t| := by nlinarith [Real.pi_gt_three]
      have h4 : (4 * π * |t|) ^ 2 ≤ (4 * π * |t|) ^ 12 := pow_le_pow_right₀ h3 (by norm_num)
      linarith only [h1, h2, h4]
    have hm := mul_le_mul_of_nonneg_right h4pi (mul_nonneg (pow_nonneg hL1_nn 8) hL2_nn)
    rwa [inv_mul_eq_div] at hm
  set K : ℝ := 2 * C₁ ^ 8 * L2 + L1 ^ 8 * L2 + 1
  have hK_pos : 0 < K := by positivity
  have hdom : Integrable (fun t : ℝ => K * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul K
  refine hdom.mono' hmeas (Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
  by_cases ht : 1 ≤ |t|
  · have h1 := hbd_far t ht
    rw [div_eq_mul_inv] at h1
    have h2 : L1 ^ 8 * L2 ≤ K := by dsimp only [K]; linarith [show (0 : ℝ) ≤ 2 * C₁ ^ 8 * L2 by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  · push Not at ht
    have h1 := hbd_all t
    have h2 : 1 + t ^ 2 ≤ 2 := by nlinarith [abs_lt.mp ht]
    have h3 : (2 : ℝ)⁻¹ ≤ (1 + t ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : C₁ ^ 8 * L2 = (2 * C₁ ^ 8 * L2) * 2⁻¹ := by ring
    have h5 : (2 * C₁ ^ 8 * L2) * 2⁻¹ ≤ K * (1 + t ^ 2)⁻¹ :=
      mul_le_mul (by dsimp only [K]; linarith [show (0 : ℝ) ≤ L1 ^ 8 * L2 by positivity]) h3 (by positivity) hK_pos.le
    linarith only [h1, h4, h5]

/-! ### Annular Bump Littlewood-Paley Decomposition and Fixed Schwartz Test `χ₀` -/

noncomputable def bumpLP : ContDiffBump (0 : R3) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def ψBump (k : ℤ) (ξ : R3) : ℝ :=
  bumpLP (((2 : ℝ) ^ (-k : ℤ)) • ξ) - bumpLP (((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ)

lemma ψBump_abs_le_one (k : ℤ) (ξ : R3) : |ψBump k ξ| ≤ 1 := by
  unfold ψBump
  rw [abs_le]
  have h1 := bumpLP.nonneg' (((2 : ℝ) ^ (-k : ℤ)) • ξ)
  have h2 := bumpLP.le_one (x := ((2 : ℝ) ^ (-k : ℤ)) • ξ)
  have h3 := bumpLP.nonneg' (((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ)
  have h4 := bumpLP.le_one (x := ((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ)
  constructor <;> linarith

lemma ψBump_eq_zero_of_le (k : ℤ) {ξ : R3} (h : ‖ξ‖ ≤ (2 : ℝ) ^ (k - 1)) :
    ψBump k ξ = 0 := by
  unfold ψBump
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h2km1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
  have h1 : ‖((2 : ℝ) ^ (-k : ℤ)) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) _).le, zpow_neg]
    have hle : ‖ξ‖ ≤ (2 : ℝ) ^ k := h.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    calc ((2 : ℝ) ^ k)⁻¹ * ‖ξ‖ ≤ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := inv_mul_cancel₀ h2k.ne'
  have h2 : ‖((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) _).le, zpow_neg]
    calc ((2 : ℝ) ^ (k - 1))⁻¹ * ‖ξ‖ ≤ ((2 : ℝ) ^ (k - 1))⁻¹ * (2 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := inv_mul_cancel₀ h2km1.ne'
  have hb1 : bumpLP (((2 : ℝ) ^ (-k : ℤ)) • ξ) = 1 :=
    bumpLP.one_of_mem_closedBall (by simpa [bumpLP, Metric.mem_closedBall, dist_zero_right] using h1)
  have hb2 : bumpLP (((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ) = 1 :=
    bumpLP.one_of_mem_closedBall (by simpa [bumpLP, Metric.mem_closedBall, dist_zero_right] using h2)
  rw [hb1, hb2, sub_self]

lemma ψBump_eq_zero_of_ge (k : ℤ) {ξ : R3} (h : (2 : ℝ) ^ (k + 1) ≤ ‖ξ‖) :
    ψBump k ξ = 0 := by
  unfold ψBump
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have h2km1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
  have h1 : 2 ≤ ‖((2 : ℝ) ^ (-k : ℤ)) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) _).le, zpow_neg]
    have hge := mul_le_mul_of_nonneg_left h (inv_pos.mpr h2k).le
    rw [zpow_add_one₀ (by norm_num), ← mul_assoc, inv_mul_cancel₀ h2k.ne', one_mul] at hge
    exact hge
  have h2 : 2 ≤ ‖((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_pos (by norm_num) _).le, zpow_neg]
    have hle : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hge := mul_le_mul_of_nonneg_left (hle.trans h) (inv_pos.mpr h2km1).le
    have hdiv : ((2 : ℝ) ^ (k - 1))⁻¹ * (2 : ℝ) ^ k = 2 := by
      rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega,
        ← mul_assoc, inv_mul_cancel₀ h2km1.ne', one_mul]
    rwa [hdiv] at hge
  have hb1 : bumpLP (((2 : ℝ) ^ (-k : ℤ)) • ξ) = 0 :=
    bumpLP.zero_of_le_dist (by simpa [bumpLP, dist_zero_right] using h1)
  have hb2 : bumpLP (((2 : ℝ) ^ (-(k - 1) : ℤ)) • ξ) = 0 :=
    bumpLP.zero_of_le_dist (by simpa [bumpLP, dist_zero_right] using h2)
  rw [hb1, hb2, sub_self]

noncomputable def hShellFun (η : R3) : ℂ :=
  (((bumpLP η - bumpLP ((2 : ℝ) • η)) * (‖η‖ ^ 2)⁻¹ : ℝ) : ℂ)

lemma hShellFun_contDiff : ContDiff ℝ (⊤ : ℕ∞) hShellFun := by
  refine Complex.ofRealCLM.contDiff.comp ?_
  rw [contDiff_iff_contDiffAt]
  intro η
  by_cases hη : ‖η‖ < 1 / 2
  · have hev : (fun ζ : R3 => (bumpLP ζ - bumpLP ((2 : ℝ) • ζ)) * (‖ζ‖ ^ 2)⁻¹) =ᶠ[𝓝 η] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen (Metric.ball (0 : R3) (1 / 2)) := Metric.isOpen_ball
      have hmem : η ∈ Metric.ball (0 : R3) (1 / 2) := by simpa [Metric.mem_ball, dist_zero_right] using hη
      filter_upwards [hopen.mem_nhds hmem] with ζ hζ
      have hζ_lt : ‖ζ‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have hb1 : bumpLP ζ = 1 := bumpLP.one_of_mem_closedBall (by simp [bumpLP, Metric.mem_closedBall, dist_zero_right]; linarith)
      have hb2 : bumpLP ((2 : ℝ) • ζ) = 1 := bumpLP.one_of_mem_closedBall (by
        simp only [bumpLP, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith)
      rw [hb1, hb2, sub_self, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hη
    have hnz : ‖η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun ζ : R3 => (2 : ℝ) • ζ) :=
      contDiff_id.const_smul (2 : ℝ)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => bumpLP ζ - bumpLP ((2 : ℝ) • ζ)) η :=
      bumpLP.contDiff.contDiffAt.sub (bumpLP.contDiff.comp hsm).contDiffAt
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun ζ : R3 => (‖ζ‖ ^ 2)⁻¹) η :=
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt.inv hnz
    exact h1.mul h2

lemma hShellFun_hasCompactSupport : HasCompactSupport hShellFun := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) 2) fun η hη => ?_
  by_contra hnot
  have hgt : 2 < ‖η‖ := by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hnot
  have hb1 : bumpLP η = 0 := bumpLP.zero_of_le_dist (by simpa [bumpLP, dist_zero_right] using hgt.le)
  have hb2 : bumpLP ((2 : ℝ) • η) = 0 := bumpLP.zero_of_le_dist (by
    simp only [bumpLP, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  apply hη
  unfold hShellFun
  rw [hb1, hb2, sub_self, zero_mul, Complex.ofReal_zero]

noncomputable def Fχ0 : SchwartzMap R3 ℂ :=
  hShellFun_hasCompactSupport.toSchwartzMap hShellFun_contDiff

noncomputable def χ0 : SchwartzMap R3 ℂ :=
  𝓕⁻ Fχ0

lemma fourier_χ0_eq (η : R3) : 𝓕 (χ0 : R3 → ℂ) η = hShellFun η := by
  have h1 := congrFun (SchwartzMap.fourier_coe χ0) η
  rw [← h1]
  exact congrFun (congrArg DFunLike.coe (FourierInvPair.fourier_fourierInv_eq Fχ0)) η

lemma h1NormSq_χ0_pos : 0 < h1NormSq χ0 := by
  unfold h1NormSq
  have hF : ∀ η, 𝓕 (χ0 : R3 → ℂ) η = (Fχ0 : R3 → ℂ) η := fun η => by rw [fourier_χ0_eq]; rfl
  have hcont : Continuous (fun η : R3 => ‖η‖ ^ 2 * ‖𝓕 (χ0 : R3 → ℂ) η‖ ^ 2) := by
    simp_rw [hF]; exact (continuous_norm.pow 2).mul (Fχ0.continuous.norm.pow 2)
  have hint := freq_kin_integrable χ0
  have hpos_pt : 0 < ‖single (0 : Fin 3) (1 : ℝ)‖ ^ 2 * ‖𝓕 (χ0 : R3 → ℂ) (single (0 : Fin 3) (1 : ℝ))‖ ^ 2 := by
    have hnorm1 : ‖single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_single, norm_one]
    rw [fourier_χ0_eq]; unfold hShellFun
    have hb1 : bumpLP (single (0 : Fin 3) (1 : ℝ)) = 1 :=
      bumpLP.one_of_mem_closedBall (by simp [bumpLP, Metric.mem_closedBall, dist_zero_right, hnorm1])
    have hb2 : bumpLP ((2 : ℝ) • single (0 : Fin 3) (1 : ℝ)) = 0 :=
      bumpLP.zero_of_le_dist (by simp [bumpLP, dist_zero_right, norm_smul, hnorm1])
    rw [hb1, hb2, hnorm1]; norm_num
  have hopen : IsOpen {η : R3 | 0 < ‖η‖ ^ 2 * ‖𝓕 (χ0 : R3 → ℂ) η‖ ^ 2} :=
    isOpen_lt continuous_const hcont
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (single (0 : Fin 3) (1 : ℝ)) hpos_pt
  have hsub : Metric.ball (single (0 : Fin 3) (1 : ℝ)) r ⊆ Function.support (fun η : R3 => ‖η‖ ^ 2 * ‖𝓕 (χ0 : R3 → ℂ) η‖ ^ 2) :=
    fun η hη => ne_of_gt (hball hη)
  rw [integral_pos_iff_support_of_nonneg (fun _ => by positivity) hint]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume _ hr) (measure_mono hsub)

lemma fourier_rescale_χ0 {lam : ℝ} (hlam : 0 < lam) (x ξ : R3) :
    𝓕 (fun z : R3 => ((Real.sqrt lam : ℝ) : ℂ) * χ0 (lam • (z - x))) ξ =
      ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ x ξ) • 𝓕 (χ0 : R3 → ℂ) (lam⁻¹ • ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 : ∀ z : R3, Real.fourierChar (-inner ℝ z ξ) • (((Real.sqrt lam : ℝ) : ℂ) * χ0 (lam • (z - x))) =
      ((Real.sqrt lam : ℝ) : ℂ) * ((Real.fourierChar (-inner ℝ x ξ) : ℂ) *
        (Real.fourierChar (-inner ℝ (lam • (z - x)) (lam⁻¹ • ξ)) • (χ0 : R3 → ℂ) (lam • (z - x)))) := fun z => by
    have hin : inner ℝ (lam • (z - x)) (lam⁻¹ • ξ) = inner ℝ z ξ - inner ℝ x ξ := by
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, inner_sub_left]
    have hfc : (Real.fourierChar (-inner ℝ z ξ) : ℂ) =
        (Real.fourierChar (-inner ℝ x ξ) : ℂ) * (Real.fourierChar (-inner ℝ (lam • (z - x)) (lam⁻¹ • ξ)) : ℂ) := by
      rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
      congr 1; rw [hin]; push_cast; ring
    simp only [Circle.smul_def, smul_eq_mul]
    rw [hfc]; ring
  simp_rw [h1]
  rw [integral_const_mul, integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := (volume : Measure R3))
    (fun z : R3 => Real.fourierChar (-inner ℝ (lam • z) (lam⁻¹ • ξ)) • (χ0 : R3 → ℂ) (lam • z)) x
  rw [hshift, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun y : R3 => Real.fourierChar (-inner ℝ y (lam⁻¹ • ξ)) • (χ0 : R3 → ℂ) y)
    lam (hR := hlam.le), finrank_euclideanSpace_fin, Complex.real_smul]
  simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
  ring

lemma continuous_ψBump (k : ℤ) : Continuous (ψBump k) :=
  (bumpLP.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-k : ℤ)))).sub
    (bumpLP.continuous.comp (continuous_const_smul ((2 : ℝ) ^ (-(k - 1) : ℤ))))

noncomputable def vBump (f : SchwartzMap R3 ℂ) (k : ℤ) (t : ℝ) (x : R3) : ℂ :=
  𝓕⁻ (fun ξ => (ψBump k ξ : ℂ) * (schrodMult t ξ * 𝓕 (f : R3 → ℂ) ξ)) x

lemma vBump_eq_pairing (f : SchwartzMap R3 ℂ) (k : ℤ) (t : ℝ) (x : R3) :
    (((((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * vBump f k t x =
      ∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (schrodMult t ξ * 𝓕 (f : R3 → ℂ) ξ *
        star (𝓕 (fun z : R3 => ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * χ0 (((2 : ℝ) ^ k) • (z - x))) ξ)) := by
  set lam : ℝ := (2 : ℝ) ^ k
  have hlam : 0 < lam := zpow_pos (by norm_num) k
  unfold vBump
  rw [Real.fourierInv_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [fourier_rescale_χ0 hlam x ξ, fourier_χ0_eq]
  have hfc_star : star (Real.fourierChar (-inner ℝ x ξ) : ℂ) = (Real.fourierChar (inner ℝ ξ x) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_ofNat, real_inner_comm x ξ]
    ring
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ψBump k 0 = 0 := ψBump_eq_zero_of_le k (by rw [norm_zero]; exact (zpow_pos (by norm_num) _).le)
    simp [h0]
  · have hξn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    have hψ_eq : ψBump k ξ = bumpLP (lam⁻¹ • ξ) - bumpLP ((2 : ℝ) • (lam⁻¹ • ξ)) := by
      unfold ψBump; dsimp only [lam]
      congr 2
      · rw [zpow_neg]
      · rw [smul_smul, zpow_neg]
        congr 1
        rw [show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by rw [← zpow_add_one₀ (by norm_num)]; congr 1; omega,
          mul_inv]
        field_simp [(zpow_pos (by norm_num : (0 : ℝ) < 2) (k - 1)).ne']
    have hnorm_inv : ‖lam⁻¹ • ξ‖ ^ 2 = lam⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam).le, mul_pow]
    have hscal : Real.sqrt lam * lam⁻¹ ^ 3 * (lam⁻¹ ^ 2)⁻¹ = lam ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hlam.le]
      have h1 : lam ^ (1 / 2 : ℝ) * lam⁻¹ = (lam ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hlam, show (1 / 2 : ℝ) + (-1) = -(1 / 2) by norm_num,
          Real.rpow_neg hlam.le]
      calc lam ^ (1 / 2 : ℝ) * lam⁻¹ ^ 3 * (lam⁻¹ ^ 2)⁻¹
          = (lam ^ (1 / 2 : ℝ) * lam⁻¹) * (lam⁻¹ ^ 2 * (lam⁻¹ ^ 2)⁻¹) := by ring
        _ = (lam ^ (1 / 2 : ℝ))⁻¹ * 1 := by rw [h1, mul_inv_cancel₀ (pow_ne_zero 2 (inv_ne_zero hlam.ne'))]
        _ = (lam ^ (1 / 2 : ℝ))⁻¹ := mul_one _
    unfold hShellFun
    rw [hψ_eq, hnorm_inv]
    simp only [Circle.smul_def, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hfc' : (starRingEnd ℂ) (Real.fourierChar (-inner ℝ x ξ) : ℂ) = (Real.fourierChar (inner ℝ ξ x) : ℂ) := hfc_star
    rw [hfc']
    have hnz1 : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hξn)
    have hnz2 : ((lam⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hlam.ne'))
    have hsc_c : ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) * ((lam⁻¹ ^ 2 : ℝ) : ℂ)⁻¹ = ((lam ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hscal]
    rw [← hsc_c]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow] at hnz1 hnz2
    field_simp [hnz1, hnz2]

lemma continuous_vBump_joint (f : SchwartzMap R3 ℂ) (k : ℤ) :
    Continuous (fun p : ℝ × R3 => vBump f k p.1 p.2) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have heq : (fun p : ℝ × R3 => vBump f k p.1 p.2) =
      fun p => ∫ ξ : R3, (Real.fourierChar (inner ℝ ξ p.2) : ℂ) *
        ((ψBump k ξ : ℂ) * (schrodMult p.1 ξ * (𝓕 f : SchwartzMap R3 ℂ) ξ)) := by
    ext p; unfold vBump; rw [Real.fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, hFd]
  rw [heq]
  have hψ_cont : Continuous (ψBump k) := continuous_ψBump k
  refine continuous_of_dominated (bound := fun ξ : R3 => ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖) ?_ ?_
    (𝓕 f).integrable.norm ?_
  · intro p
    have h1 : Continuous (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun ξ : R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun ξ => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext ξ; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ).flip p.2).continuous)).mul continuous_const)
    exact (h1.mul ((Complex.continuous_ofReal.comp hψ_cont).mul ((continuous_schrodMult p.1).mul (𝓕 f).continuous))).aestronglyMeasurable
  · intro p; refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul, norm_fourierChar_coe, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, norm_schrodMult, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (ψBump_abs_le_one k ξ)
  · refine Eventually.of_forall fun ξ => ?_
    have h1 : Continuous (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) := by
      have h : (fun p : ℝ × R3 => (Real.fourierChar (inner ℝ ξ p.2) : ℂ)) =
          fun p => Complex.exp (((2 * π * inner ℝ ξ p.2 : ℝ) : ℂ) * Complex.I) := by
        ext p; rw [Real.fourierChar_apply]
      rw [h]
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul ((innerSL ℝ ξ).continuous.comp continuous_snd))).mul continuous_const)
    have h2 : Continuous (fun p : ℝ × R3 => schrodMult p.1 ξ) := by
      unfold schrodMult
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_fst).mul continuous_const).neg).mul continuous_const)
    exact h1.mul (continuous_const.mul (h2.mul continuous_const))

lemma vBump_tsum_tendsto (f : SchwartzMap R3 ℂ) (s : ℝ) (x : R3) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), vBump f k s x)
      atTop (𝓝 (Ufree s (f : R3 → ℂ) x)) := by
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hsum_ψ : ∀ (N : ℕ) (ξ : R3),
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψBump k ξ =
        bumpLP (((2 : ℝ) ^ (-(N : ℤ))) • ξ) - bumpLP (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ) := fun N ξ => by
    induction N with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, zero_add]
      unfold ψBump; simp
    | succ n ih =>
      have hdecomp : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hmem1 : -((n + 1 : ℕ) : ℤ) ∉ insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hmem2 : ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hdecomp, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih]
      unfold ψBump
      have he1 : -(((n + 1 : ℕ) : ℤ) - 1) = -(n : ℤ) := by push_cast; omega
      have he2 : -(-((n + 1 : ℕ) : ℤ)) = (n : ℤ) + 1 := by push_cast; omega
      have he3 : -(-((n + 1 : ℕ) : ℤ) - 1) = ((n + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
      rw [he1, he2, he3]; ring
  have hsum_int : ∀ N : ℕ,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), vBump f k s x =
        ∫ ξ : R3, Real.fourierChar ⟪ξ, x⟫_ℝ •
          (((bumpLP (((2 : ℝ) ^ (-(N : ℤ))) • ξ) - bumpLP (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ) : ℝ) : ℂ) *
            (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ)) := fun N => by
    unfold vBump; simp_rw [Real.fourierInv_eq]
    rw [← integral_finset_sum]
    · refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, hsum_ψ N ξ]
    · intro k _
      have hψ_cont : Continuous (ψBump k) := continuous_ψBump k
      refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · simp_rw [hFd]
        exact ((Real.continuous_fourierChar.comp ((innerSL ℝ).flip x).continuous).aestronglyMeasurable.smul
          ((Complex.continuous_ofReal.comp hψ_cont).mul ((continuous_schrodMult s).mul (𝓕 f).continuous)).aestronglyMeasurable)
      · rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_schrodMult, one_mul, hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψBump_abs_le_one k ξ)
  simp_rw [hsum_int]
  unfold Ufree; rw [Real.fourierInv_eq]
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖(𝓕 f : SchwartzMap R3 ℂ) ξ‖) ?_ (𝓕 f).integrable.norm ?_ ?_
  · intro N
    have hcont : Continuous (fun ξ : R3 => bumpLP (((2 : ℝ) ^ (-(N : ℤ))) • ξ) - bumpLP (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ)) :=
      (bumpLP.continuous.comp (continuous_const_smul _)).sub
        (bumpLP.continuous.comp (continuous_const_smul _))
    simp_rw [hFd]
    exact ((Real.continuous_fourierChar.comp ((innerSL ℝ).flip x).continuous).aestronglyMeasurable.smul
      ((Complex.continuous_ofReal.comp hcont).mul ((continuous_schrodMult s).mul (𝓕 f).continuous)).aestronglyMeasurable)
  · intro N; refine Eventually.of_forall fun ξ => ?_
    rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_schrodMult, one_mul, hFd]
    have hle1 : |bumpLP (((2 : ℝ) ^ (-(N : ℤ))) • ξ) - bumpLP (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ)| ≤ 1 := by
      rw [abs_le]
      have h1 := bumpLP.nonneg' (((2 : ℝ) ^ (-(N : ℤ))) • ξ)
      have h2 := bumpLP.le_one (x := ((2 : ℝ) ^ (-(N : ℤ))) • ξ)
      have h3 := bumpLP.nonneg' (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ)
      have h4 := bumpLP.le_one (x := ((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ)
      constructor <;> linarith
    exact mul_le_of_le_one_left (norm_nonneg _) hle1
  · have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr (Set.mem_compl_singleton_iff.mp hξ)
    have hev : ∀ᶠ N : ℕ in atTop,
        bumpLP (((2 : ℝ) ^ (-(N : ℤ))) • ξ) - bumpLP (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ) = 1 := by
      set N₀ : ℕ := max (Nat.ceil ‖ξ‖) (Nat.ceil (2 / ‖ξ‖)) + 1
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hN_ge1 : ‖ξ‖ ≤ (2 : ℝ) ^ N := by
        have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : ‖ξ‖ ≤ (N₀ : ℝ) := by
          have := Nat.le_ceil ‖ξ‖
          dsimp only [N₀]; push_cast; linarith [le_max_left ((Nat.ceil ‖ξ‖ : ℕ) : ℝ) ((Nat.ceil (2 / ‖ξ‖) : ℕ) : ℝ)]
        have h3 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hN_ge2 : 2 / ‖ξ‖ ≤ (2 : ℝ) ^ N := by
        have h1 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have h2 : 2 / ‖ξ‖ ≤ (N₀ : ℝ) := by
          have := Nat.le_ceil (2 / ‖ξ‖)
          dsimp only [N₀]; push_cast; linarith [le_max_right ((Nat.ceil ‖ξ‖ : ℕ) : ℝ) ((Nat.ceil (2 / ‖ξ‖) : ℕ) : ℝ)]
        have h3 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hb1 : bumpLP (((2 : ℝ) ^ (-(N : ℤ))) • ξ) = 1 := by
        refine bumpLP.one_of_mem_closedBall ?_
        simp only [bumpLP, Metric.mem_closedBall, dist_zero_right, norm_smul, zpow_neg, zpow_natCast]
        rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)]
        calc ((2 : ℝ) ^ N)⁻¹ * ‖ξ‖ ≤ ((2 : ℝ) ^ N)⁻¹ * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hN_ge1 (by positivity)
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero N (by norm_num))
      have hb2 : bumpLP (((2 : ℝ) ^ ((N : ℤ) + 1)) • ξ) = 0 := by
        refine bumpLP.zero_of_le_dist ?_
        simp only [bumpLP, dist_zero_right, norm_smul, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
        rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N * 2)]
        have hm := (div_le_iff₀ hξ_pos).mp hN_ge2
        linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      rw [hb1, hb2, sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with N hN
    rw [hN, Complex.ofReal_one, one_mul]

lemma tsum_ψBump_sq_le (ξ : R3) (hξ : ξ ≠ 0) :
    ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2) ≤ ENNReal.ofReal (20 * ‖ξ‖ ^ 2) := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set k₀ : ℤ := ⌊Real.logb 2 ‖ξ‖⌋
  have hk0_lo : (2 : ℝ) ^ k₀ ≤ ‖ξ‖ := by
    rw [← Real.rpow_intCast]
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Int.floor_le (Real.logb 2 ‖ξ‖))
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hξ_pos] at h1
  have hk0_hi : ‖ξ‖ < (2 : ℝ) ^ (k₀ + 1) := by
    rw [← Real.rpow_intCast]; push_cast
    have h1 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (Int.lt_floor_add_one (Real.logb 2 ‖ξ‖))
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hξ_pos] at h1
  let S : Finset ℤ := Finset.Icc k₀ (k₀ + 1)
  have hsupp : ∀ k : ℤ, k ∉ S → ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2) = 0 := fun k hk => by
    have hne : k ≤ k₀ - 1 ∨ k₀ + 2 ≤ k := by simp only [S, Finset.mem_Icc] at hk; omega
    rcases hne with hle | hge
    · have h1 : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ k₀ := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [ψBump_eq_zero_of_ge k (h1.trans hk0_lo)]; simp
    · have h1 : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ (k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [ψBump_eq_zero_of_le k (hk0_hi.le.trans h1)]; simp
  rw [tsum_eq_sum hsupp]
  have hS_eq : S = {k₀, k₀ + 1} := by ext k; simp only [S, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hS_eq, Finset.sum_pair (by omega : k₀ ≠ k₀ + 1), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4k0 : (4 : ℝ) ^ k₀ ≤ ‖ξ‖ ^ 2 := by
    have h1 : (4 : ℝ) ^ k₀ = ((2 : ℝ) ^ k₀) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_comm, zpow_mul, zpow_two, sq]
    rw [h1]; exact pow_le_pow_left₀ (zpow_pos (by norm_num) _).le hk0_lo 2
  have h4k1 : (4 : ℝ) ^ (k₀ + 1) ≤ 4 * ‖ξ‖ ^ 2 := by
    rw [zpow_add_one₀ (by norm_num)]; linarith
  have hp0 : (ψBump k₀ ξ) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (ψBump_abs_le_one k₀ ξ) 2; rwa [sq_abs, one_pow] at this
  have hp1 : (ψBump (k₀ + 1) ξ) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) (ψBump_abs_le_one (k₀ + 1) ξ) 2; rwa [sq_abs, one_pow] at this
  have h0 : (4 : ℝ) ^ k₀ * (ψBump k₀ ξ) ^ 2 ≤ (4 : ℝ) ^ k₀ := mul_le_of_le_one_right (zpow_pos (by norm_num) _).le hp0
  have h1 : (4 : ℝ) ^ (k₀ + 1) * (ψBump (k₀ + 1) ξ) ^ 2 ≤ (4 : ℝ) ^ (k₀ + 1) := mul_le_of_le_one_right (zpow_pos (by norm_num) _).le hp1
  have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg ‖ξ‖
  linarith

/-! ### Pointwise Littlewood-Paley Interpolation + `L^{10/3}` Strichartz -/

lemma tsum_rpow_five_thirds_le (a : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, (a k) ^ (5 / 3 : ℝ) ≤ (∑' k : ℤ, a k) ^ (5 / 3 : ℝ) := by
  have hsplit : ∀ k : ℤ, (a k) ^ (5 / 3 : ℝ) = a k * (a k) ^ (2 / 3 : ℝ) := fun k => by
    conv_rhs => arg 1; rw [← ENNReal.rpow_one (a k)]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by norm_num)]
    norm_num
  simp_rw [hsplit]
  calc ∑' k : ℤ, a k * (a k) ^ (2 / 3 : ℝ)
      ≤ ∑' k : ℤ, a k * (∑' j : ℤ, a j) ^ (2 / 3 : ℝ) :=
        ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.le_tsum k) (by norm_num))
    _ = (∑' k : ℤ, a k) * (∑' j : ℤ, a j) ^ (2 / 3 : ℝ) := ENNReal.tsum_mul_right
    _ = (∑' k : ℤ, a k) ^ (5 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← ENNReal.rpow_one (∑' k : ℤ, a k)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by norm_num)]
        norm_num

set_option maxHeartbeats 800000 in
lemma pointwise_LP_interp {c : ℝ} (hc : 0 < c) {u : ℤ → ℂ} {Uval : ℂ}
    (hlim : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u k) atTop (𝓝 Uval))
    (hbd : ∀ k : ℤ, ‖u k‖ ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * c) :
    ENNReal.ofReal (‖Uval‖ ^ 10) ≤
      ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
        ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖u k‖ ^ (10 / 3 : ℝ)) := by
  set Spow : ℝ≥0∞ := ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖u k‖ ^ (10 / 3 : ℝ))
  by_cases htop : Spow = ⊤
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_cases hzero : Spow = 0
  · have hu0 : ∀ k : ℤ, u k = 0 := fun k => by
      have h1 : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖u k‖ ^ (10 / 3 : ℝ)) ≤ 0 := by
        rw [← hzero]; exact ENNReal.le_tsum k
      have h2 : ((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖u k‖ ^ (10 / 3 : ℝ) ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h1 bot_le)
      have h2k : 0 < ((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) := Real.rpow_pos_of_pos (zpow_pos (by norm_num) k) _
      have h3 : ‖u k‖ ^ (10 / 3 : ℝ) = 0 := le_antisymm (nonpos_of_mul_nonpos_right h2 h2k) (Real.rpow_nonneg (norm_nonneg _) _)
      have h4 : ‖u k‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖u k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos (10 / 3 : ℝ)).ne' h3
      exact norm_eq_zero.mp h4
    have hU0 : Uval = 0 := tendsto_nhds_unique hlim (by simp [hu0])
    rw [hU0]; simp
  have hS_pos : 0 < Spow.toReal := ENNReal.toReal_pos hzero htop
  set S : ℝ := (Spow.toReal) ^ (3 / 10 : ℝ)
  have hS : 0 < S := Real.rpow_pos_of_pos hS_pos _
  have hS_pow : S ^ (10 / 3 : ℝ) = Spow.toReal := by
    dsimp only [S]; rw [← Real.rpow_mul hS_pos.le]; norm_num
  have hU_le_tsum : ENNReal.ofReal ‖Uval‖ ≤ ∑' k : ℤ, ENNReal.ofReal ‖u k‖ := by
    have hnorm_lim : Tendsto (fun N : ℕ => ENNReal.ofReal ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u k‖) atTop (𝓝 (ENNReal.ofReal ‖Uval‖)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim.norm
    refine le_of_tendsto hnorm_lim (Eventually.of_forall fun N => ?_)
    calc ENNReal.ofReal ‖∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u k‖
        ≤ ENNReal.ofReal (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖u k‖) := ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ENNReal.ofReal ‖u k‖ := ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
      _ ≤ ∑' k : ℤ, ENNReal.ofReal ‖u k‖ := ENNReal.sum_le_tsum _
  set K : ℤ := ⌊(2 / 3 : ℝ) * Real.logb 2 (S / c)⌋
  have hK_lo : ((2 : ℝ) ^ K) ^ (3 / 2 : ℝ) ≤ S / c := by
    have h1 : (K : ℝ) ≤ (2 / 3 : ℝ) * Real.logb 2 (S / c) := Int.floor_le _
    have h2 : (K : ℝ) * (3 / 2 : ℝ) ≤ Real.logb 2 (S / c) := by linarith
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h2
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hS hc)] at h3
  have hK_hi : S / c < ((2 : ℝ) ^ (K + 1)) ^ (3 / 2 : ℝ) := by
    have h1 : (2 / 3 : ℝ) * Real.logb 2 (S / c) < (K : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : Real.logb 2 (S / c) < ((K : ℝ) + 1) * (3 / 2 : ℝ) := by linarith
    rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    have h3 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h2
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hS hc)] at h3
  -- Split ∑'_{k : ℤ} ≤ ∑'_{n : ℕ} (K - n) + ∑'_{n : ℕ} (K + 1 + n)
  have hsplit : ∑' k : ℤ, ENNReal.ofReal ‖u k‖ ≤
      (∑' n : ℕ, ENNReal.ofReal ‖u (K - (n : ℤ))‖) + (∑' n : ℕ, ENNReal.ofReal ‖u (K + 1 + (n : ℤ))‖) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let s1 : Finset ℕ := (s.filter (fun k : ℤ => k ≤ K)).image (fun k => Int.toNat (K - k))
    let s2 : Finset ℕ := (s.filter (fun k : ℤ => ¬ k ≤ K)).image (fun k => Int.toNat (k - (K + 1)))
    have hle1 : ∑ k ∈ s.filter (fun k : ℤ => k ≤ K), ENNReal.ofReal ‖u k‖ ≤ ∑ n ∈ s1, ENNReal.ofReal ‖u (K - (n : ℤ))‖ := by
      refine le_of_eq (Finset.sum_nbij (fun k => Int.toNat (K - k)) ?_ ?_ ?_ ?_)
      · intro k hk; exact Finset.mem_image_of_mem _ hk
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        have h1 : ((Int.toNat (K - k₁) : ℕ) : ℤ) = K - k₁ := Int.toNat_of_nonneg (by omega)
        have h2 : ((Int.toNat (K - k₂) : ℕ) : ℤ) = K - k₂ := Int.toNat_of_nonneg (by omega)
        have h' : ((Int.toNat (K - k₁) : ℕ) : ℤ) = ((Int.toNat (K - k₂) : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) h
        omega
      · intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn; exact ⟨k, hk, rfl⟩
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter] at hk
        have h1 : ((Int.toNat (K - k) : ℕ) : ℤ) = K - k := Int.toNat_of_nonneg (by omega)
        have h2 : K - ((Int.toNat (K - k) : ℕ) : ℤ) = k := by omega
        rw [h2]
    have hle2 : ∑ k ∈ s.filter (fun k : ℤ => ¬ k ≤ K), ENNReal.ofReal ‖u k‖ ≤ ∑ n ∈ s2, ENNReal.ofReal ‖u (K + 1 + (n : ℤ))‖ := by
      refine le_of_eq (Finset.sum_nbij (fun k => Int.toNat (k - (K + 1))) ?_ ?_ ?_ ?_)
      · intro k hk; exact Finset.mem_image_of_mem _ hk
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
        have h1 : ((Int.toNat (k₁ - (K + 1)) : ℕ) : ℤ) = k₁ - (K + 1) := Int.toNat_of_nonneg (by omega)
        have h2 : ((Int.toNat (k₂ - (K + 1)) : ℕ) : ℤ) = k₂ - (K + 1) := Int.toNat_of_nonneg (by omega)
        have h' : ((Int.toNat (k₁ - (K + 1)) : ℕ) : ℤ) = ((Int.toNat (k₂ - (K + 1)) : ℕ) : ℤ) := congrArg (fun n : ℕ => (n : ℤ)) h
        omega
      · intro n hn; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn; exact ⟨k, hk, rfl⟩
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter] at hk
        have h1 : ((Int.toNat (k - (K + 1)) : ℕ) : ℤ) = k - (K + 1) := Int.toNat_of_nonneg (by omega)
        have h2 : K + 1 + ((Int.toNat (k - (K + 1)) : ℕ) : ℤ) = k := by omega
        rw [h2]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => k ≤ K)]
    exact add_le_add (hle1.trans (ENNReal.sum_le_tsum s1)) (hle2.trans (ENNReal.sum_le_tsum s2))
  -- Low frequencies: ∑_{n ≥ 0} ‖u(K-n)‖ ≤ 5 * c^(2/3) * S^(1/3)
  have hlow : ∑' n : ℕ, ENNReal.ofReal ‖u (K - (n : ℤ))‖ ≤ ENNReal.ofReal (5 * (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ))) := by
    set r1 : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hr1_nn : 0 ≤ r1 := Real.rpow_nonneg (by norm_num) _
    have hr1_lt : r1 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hr1_inv : (1 - r1)⁻¹ ≤ 5 := by
      have hr1_le : r1 ≤ 4 / 5 := by
        dsimp only [r1]; rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        have hs2 : 5 / 4 ≤ Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4) hs2
        linarith only [hinv, show ((5 / 4 : ℝ))⁻¹ = 4 / 5 by norm_num]
      have h1 : 1 / 5 ≤ 1 - r1 := by linarith
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 5) h1
      linarith only [h2, show ((1 / 5 : ℝ))⁻¹ = 5 by norm_num]
    have hgeom : ∑' n : ℕ, ENNReal.ofReal (r1 ^ n) = ENNReal.ofReal ((1 - r1)⁻¹) := by
      simp_rw [ENNReal.ofReal_pow hr1_nn]
      rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr1_nn,
        ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1_lt)]
    have hterm : ∀ n : ℕ, ENNReal.ofReal ‖u (K - (n : ℤ))‖ ≤
        ENNReal.ofReal (((2 : ℝ) ^ K) ^ (1 / 2 : ℝ) * c) * ENNReal.ofReal (r1 ^ n) := fun n => by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((hbd (K - (n : ℤ))).trans (le_of_eq ?_))
      have hpow : ((2 : ℝ) ^ (K - (n : ℤ))) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ K) ^ (1 / 2 : ℝ) * r1 ^ n := by
        rw [zpow_sub₀ (by norm_num), div_eq_mul_inv, Real.mul_rpow (zpow_pos (by norm_num) _).le (inv_pos.mpr (zpow_pos (by norm_num) _)).le]
        congr 1
        dsimp only [r1]
        rw [zpow_natCast, Real.inv_rpow (pow_nonneg (by norm_num) n), ← Real.rpow_neg (pow_nonneg (by norm_num) n),
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) n,
          ← Real.rpow_mul (by norm_num), mul_comm]
      rw [hpow]; ring
    have h1 := (ENNReal.tsum_le_tsum hterm).trans (by rw [ENNReal.tsum_mul_left, hgeom])
    rw [← ENNReal.ofReal_mul (by positivity)] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h2K : ((2 : ℝ) ^ K) ^ (1 / 2 : ℝ) ≤ (S / c) ^ (1 / 3 : ℝ) := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (zpow_pos (by norm_num) K).le _) hK_lo (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (zpow_pos (by norm_num) K).le] at hp; norm_num at hp; exact hp
    have hprod : ((2 : ℝ) ^ K) ^ (1 / 2 : ℝ) * c ≤ c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h2K hc.le
      refine hm.trans (le_of_eq ?_)
      rw [Real.div_rpow hS.le hc.le, div_eq_mul_inv, mul_assoc, mul_comm (c ^ (1 / 3 : ℝ))⁻¹ c,
        ← Real.rpow_neg hc.le]
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc, show (1 : ℝ) + -(1 / 3) = 2 / 3 by norm_num, mul_comm]
    calc ((2 : ℝ) ^ K) ^ (1 / 2 : ℝ) * c * (1 - r1)⁻¹
        ≤ (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) * 5 := mul_le_mul hprod hr1_inv (by positivity) (by positivity)
      _ = 5 * (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) := by ring
  -- High frequencies: ∑_{n ≥ 0} ‖u(K+1+n)‖ ≤ 5 * c^(2/3) * S^(1/3)
  have hhigh : ∑' n : ℕ, ENNReal.ofReal ‖u (K + 1 + (n : ℤ))‖ ≤ ENNReal.ofReal (5 * (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ))) := by
    have hconj : Real.HolderConjugate (10 / 7 : ℝ) (10 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
    let a_n : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((2 : ℝ) ^ (K + 1 + (n : ℤ)))⁻¹)
    let b_n : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((2 : ℝ) ^ (K + 1 + (n : ℤ)) * ‖u (K + 1 + (n : ℤ))‖)
    have hfac : ∀ n : ℕ, ENNReal.ofReal ‖u (K + 1 + (n : ℤ))‖ = a_n n * b_n n := fun n => by
      dsimp only [a_n, b_n]
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, inv_mul_cancel₀ (zpow_pos (by norm_num) _).ne', one_mul]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure ℕ) hconj
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable (f := a_n) (g := b_n)
    simp_rw [lintegral_count, Pi.mul_apply, ← hfac] at hhold
    -- Factor 1: (∑_n (2^{-(K+1+n)})^(10/7))^(7/10) ≤ 5 * (2^{K+1})⁻¹
    set r2 : ℝ := (2 : ℝ) ^ (-(10 / 7 : ℝ))
    have hr2_nn : 0 ≤ r2 := Real.rpow_nonneg (by norm_num) _
    have hr2_lt : r2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hr2_inv : ((1 - r2)⁻¹) ^ (7 / 10 : ℝ) ≤ 5 := by
      have hr2_le : r2 ≤ 1 / 2 := by
        dsimp only [r2]
        calc (2 : ℝ) ^ (-(10 / 7 : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      have h1 : (1 - r2)⁻¹ ≤ 2 := by
        have h' := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ 1 - r2)
        linarith only [h', show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
      have h2 : ((1 - r2)⁻¹) ^ (7 / 10 : ℝ) ≤ (2 : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : (2 : ℝ) ^ (7 / 10 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (7 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      linarith
    have hA_bd : (∑' n : ℕ, (a_n n) ^ (10 / 7 : ℝ)) ^ (1 / (10 / 7 : ℝ)) ≤
        ENNReal.ofReal (5 * ((2 : ℝ) ^ (K + 1))⁻¹) := by
      have hterm : ∀ n : ℕ, (a_n n) ^ (10 / 7 : ℝ) =
          ENNReal.ofReal ((((2 : ℝ) ^ (K + 1))⁻¹) ^ (10 / 7 : ℝ)) * ENNReal.ofReal (r2 ^ n) := fun n => by
        dsimp only [a_n]
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [zpow_add₀ (by norm_num), mul_inv, Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        dsimp only [r2]
        rw [zpow_natCast, Real.inv_rpow (pow_nonneg (by norm_num) n), ← Real.rpow_neg (pow_nonneg (by norm_num) n),
          ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(10 / 7 : ℝ))) n,
          ← Real.rpow_mul (by norm_num), mul_comm]
      have hgeom : ∑' n : ℕ, ENNReal.ofReal (r2 ^ n) = ENNReal.ofReal ((1 - r2)⁻¹) := by
        simp_rw [ENNReal.ofReal_pow hr2_nn]
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr2_nn,
          ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr2_lt)]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, hgeom, show 1 / (10 / 7 : ℝ) = 7 / 10 by norm_num,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.rpow_mul (by positivity), show (10 / 7 : ℝ) * (7 / 10) = 1 by norm_num, Real.rpow_one,
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hr2_inv (by positivity))
    -- Factor 2: (∑_n (b_n n)^(10/3))^(3/10) ≤ ENNReal.ofReal S
    have hB_bd : (∑' n : ℕ, (b_n n) ^ (10 / 3 : ℝ)) ^ (1 / (10 / 3 : ℝ)) ≤ ENNReal.ofReal S := by
      have hsub : ∑' n : ℕ, (b_n n) ^ (10 / 3 : ℝ) ≤ Spow := by
        have hterm : ∀ n : ℕ, (b_n n) ^ (10 / 3 : ℝ) =
            ENNReal.ofReal (((2 : ℝ) ^ (K + 1 + (n : ℤ))) ^ (10 / 3 : ℝ) * ‖u (K + 1 + (n : ℤ))‖ ^ (10 / 3 : ℝ)) := fun n => by
          dsimp only [b_n]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            Real.mul_rpow (zpow_pos (by norm_num) _).le (norm_nonneg _)]
        simp_rw [hterm]
        have hinj : Function.Injective (fun n : ℕ => K + 1 + (n : ℤ)) := fun a b h => by
          dsimp only at h; exact Nat.cast_injective (R := ℤ) (add_left_cancel h)
        exact ENNReal.tsum_comp_le_tsum_of_injective hinj _
      have hp := ENNReal.rpow_le_rpow hsub (by norm_num : (0 : ℝ) ≤ 1 / (10 / 3 : ℝ))
      refine hp.trans (le_of_eq ?_)
      rw [show 1 / (10 / 3 : ℝ) = 3 / 10 by norm_num, ← ENNReal.ofReal_toReal htop,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    refine hhold.trans ((mul_le_mul' hA_bd hB_bd).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2K1 : ((2 : ℝ) ^ (K + 1))⁻¹ ≤ (S / c) ^ (-(2 / 3 : ℝ)) := by
      have hp := Real.rpow_le_rpow (div_pos hS hc).le hK_hi.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul (zpow_pos (by norm_num) (K + 1)).le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at hp
      rw [Real.rpow_neg (div_pos hS hc).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hS hc) _) hp
    have hprod : ((2 : ℝ) ^ (K + 1))⁻¹ * S ≤ c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h2K1 hS.le
      refine hm.trans (le_of_eq ?_)
      rw [Real.rpow_neg (div_pos hS hc).le, Real.div_rpow hS.le hc.le, inv_div, div_eq_mul_inv,
        mul_assoc, mul_comm (S ^ (2 / 3 : ℝ))⁻¹ S, ← Real.rpow_neg hS.le]
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one S]
      rw [← Real.rpow_add hS, show (1 : ℝ) + -(2 / 3) = 1 / 3 by norm_num]
    calc 5 * ((2 : ℝ) ^ (K + 1))⁻¹ * S = 5 * (((2 : ℝ) ^ (K + 1))⁻¹ * S) := by ring
      _ ≤ 5 * (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
  -- Combine low + high: ‖Uval‖ ≤ 10 * c^(2/3) * S^(1/3), raise to 10th power!
  have hU_bd : ENNReal.ofReal ‖Uval‖ ≤ ENNReal.ofReal (10 * (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ))) := by
    refine hU_le_tsum.trans (hsplit.trans ((add_le_add hlow hhigh).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h10 := ENNReal.rpow_le_rpow hU_bd (by norm_num : (0 : ℝ) ≤ 10)
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)] at h10
  refine h10.trans (le_of_eq ?_)
  have hrhs : (10 * (c ^ (2 / 3 : ℝ) * S ^ (1 / 3 : ℝ))) ^ (10 : ℝ) =
      (10 ^ 10 * c ^ (20 / 3 : ℝ)) * Spow.toReal := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_ofNat, ← Real.rpow_mul hc.le, ← Real.rpow_mul hS.le,
      show (2 / 3 : ℝ) * 10 = 20 / 3 by norm_num, show (1 / 3 : ℝ) * 10 = 10 / 3 by norm_num, hS_pow, mul_assoc]
  rw [hrhs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal htop]

set_option maxHeartbeats 1200000 in
lemma improved_strichartz_3d :
    ∃ χ₀ : SchwartzMap R3 ℂ, (0 < ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖𝓕 (χ₀ : R3 → ℂ) ξ‖ ^ 2) ∧
      ∀ E_b δ : ℝ, 0 < E_b → 0 < δ → ∃ c > (0 : ℝ), ∀ f : SchwartzMap R3 ℂ,
        NLSCritical.energy (f : R3 → ℂ) ≤ E_b → δ ≤ ∫ t : ℝ, ∫ y : R3, ‖Ufree t (f : R3 → ℂ) y‖ ^ 10 →
        ∃ lam : ℝ, 0 < lam ∧ ∃ x : R3, ∃ τ : ℝ,
          c ≤ ‖∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (Complex.exp ((-(4 * π ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            𝓕 (f : R3 → ℂ) ξ * star (𝓕 (fun z => ((Real.sqrt lam : ℝ) : ℂ) * χ₀ (lam • (z - x))) ξ))‖ := by
  obtain ⟨C_str, hCstr_pos, h_str⟩ := homogeneous_strichartz (q := 10 / 3) (r := 10 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨χ0, h1NormSq_χ0_pos, fun E_b δ hEb hδ => ?_⟩
  set K_tot : ℝ := 10 ^ 10 * C_str ^ (10 / 3 : ℝ) * (20 * E_b) ^ (5 / 3 : ℝ) + 1
  have hKtot_pos : 0 < K_tot := by positivity
  set c : ℝ := (δ / (2 * K_tot)) ^ (3 / 20 : ℝ)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun f hfE hfL10 => ?_⟩
  by_contra hnot; push Not at hnot
  -- Every shell satisfies ‖vBump f k s y‖ ≤ (2^k)^(1/2) * c!
  have hv_bd : ∀ (k : ℤ) (s : ℝ) (y : R3), ‖vBump f k s y‖ ≤ ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) * c := fun k s y => by
    have hpair : ‖∫ ξ : R3, ((‖ξ‖ ^ 2 : ℝ) : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ *
        star (𝓕 (fun z => ((Real.sqrt ((2 : ℝ) ^ k) : ℝ) : ℂ) * χ0 (((2 : ℝ) ^ k) • (z - y))) ξ))‖ < c :=
      hnot ((2 : ℝ) ^ k) (zpow_pos (by norm_num) k) y s
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num : (0 : ℝ) < 2) k
    have h2k_nn_neg : 0 ≤ ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h2k_pos.le (-(1 / 2 : ℝ))
    rw [← vBump_eq_pairing f k s y, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2k_nn_neg] at hpair
    have hmul := mul_le_mul_of_nonneg_left hpair.le (Real.rpow_nonneg h2k_pos.le (1 / 2 : ℝ))
    rw [← mul_assoc, ← Real.rpow_add h2k_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    exact hmul
  -- Step 1: Pointwise bound integrated over (s, y) ∈ ℝ × R3
  have hL10_le_tsum : ENNReal.ofReal (∫ s : ℝ, ∫ y : R3, ‖Ufree s (f : R3 → ℂ) y‖ ^ 10) ≤
      ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
        ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ)) *
          ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)) := by
    have hfull : ENNReal.ofReal (∫ s : ℝ, ∫ y : R3, ‖Ufree s (f : R3 → ℂ) y‖ ^ 10) =
        ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10) := by
      rw [ofReal_integral_eq_lintegral_ofReal (Ufree_L10_time_integrable f)
        (Eventually.of_forall fun _ => integral_nonneg fun _ => by positivity)]
      refine lintegral_congr fun s => ?_
      exact ofReal_integral_eq_lintegral_ofReal (Ufree_L10_spatial_integrable f s)
        (Eventually.of_forall fun _ => by positivity)
    rw [hfull]
    have hm_sy : ∀ k : ℤ, Measurable (fun p : ℝ × R3 => ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖vBump f k p.1 p.2‖ ^ (10 / 3 : ℝ))) := fun k =>
      (measurable_const.mul (((continuous_vBump_joint f k).norm.rpow_const fun _ => Or.inr (by norm_num)).measurable)).ennreal_ofReal
    have hpt : ∀ (s : ℝ) (y : R3), ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10) ≤
        ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖vBump f k s y‖ ^ (10 / 3 : ℝ)) := fun s y =>
      pointwise_LP_interp hc_pos (vBump_tsum_tendsto f s y) (fun k => hv_bd k s y)
    have h1 : ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖Ufree s (f : R3 → ℂ) y‖ ^ 10) ≤
        ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖vBump f k s y‖ ^ (10 / 3 : ℝ)) :=
      lintegral_mono fun s => lintegral_mono fun y => hpt s y
    refine h1.trans (le_of_eq ?_)
    have hinner : ∀ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖vBump f k s y‖ ^ (10 / 3 : ℝ)) =
        ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
          ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ)) *
            ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)) := fun s => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_tsum (f := fun k y => ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) * ‖vBump f k s y‖ ^ (10 / 3 : ℝ)))
          fun k => ((hm_sy k).comp (measurable_const.prodMk measurable_id)).aemeasurable]
      congr 1; refine tsum_congr fun k => ?_
      have h2k_nn : 0 ≤ ((2 : ℝ) ^ k) ^ (10 / 3 : ℝ) :=
        Real.rpow_nonneg (zpow_pos (by norm_num : (0 : ℝ) < 2) k).le (10 / 3 : ℝ)
      simp_rw [ENNReal.ofReal_mul h2k_nn]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun k s => ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ)) *
        ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)))
        fun k => (measurable_const.mul
          ((((continuous_vBump_joint f k).norm.rpow_const fun _ => Or.inr (by norm_num)).measurable.ennreal_ofReal).lintegral_prod_right')).aemeasurable]
    congr 1; refine tsum_congr fun k => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 2: Apply homogeneous Strichartz (10/3, 10/3) to each shell vBump f k!
  have hFd : ∀ ξ, 𝓕 (f : R3 → ℂ) ξ = (𝓕 f : SchwartzMap R3 ℂ) ξ := fun ξ => (congrFun (SchwartzMap.fourier_coe f) ξ).symm
  have hshell_str : ∀ k : ℤ,
      ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)) ≤
        ENNReal.ofReal (C_str ^ (10 / 3 : ℝ)) *
          (∫⁻ ξ : R3, ENNReal.ofReal ((ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (5 / 3 : ℝ) := fun k => by
    let F0 : R3 → ℂ := fun ξ => (ψBump k ξ : ℂ) * 𝓕 (f : R3 → ℂ) ξ
    have hψ_cont : Continuous (ψBump k) := continuous_ψBump k
    have hF0_1 : Integrable F0 volume := by
      refine (𝓕 f).integrable.norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · dsimp only [F0]; simp_rw [hFd]
        exact ((Complex.continuous_ofReal.comp hψ_cont).mul (𝓕 f).continuous).aestronglyMeasurable
      · dsimp only [F0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψBump_abs_le_one k ξ)
    have hF0_2 : MemLp F0 2 volume := by
      refine ((𝓕 f).memLp 2 volume).norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · dsimp only [F0]; simp_rw [hFd]
        exact ((Complex.continuous_ofReal.comp hψ_cont).mul (𝓕 f).continuous).aestronglyMeasurable
      · dsimp only [F0]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hFd]
        exact mul_le_of_le_one_left (norm_nonneg _) (ψBump_abs_le_one k ξ)
    let w0L2 : L2R3 := (Lp.fourierTransformₗᵢ R3 ℂ).symm (hF0_2.toLp F0)
    have hw0_norm : ENNReal.ofReal ‖w0L2‖ ^ (2 : ℝ) = ∫⁻ ξ : R3, ENNReal.ofReal ((ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) := by
      have hiso : ‖w0L2‖ = ‖hF0_2.toLp F0‖ := (Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map _
      rw [hiso, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae hF0_2.coeFn_toLp, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp only [ENNReal.toReal_ofNat]
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      refine lintegral_congr fun ξ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two]
      dsimp only [F0]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hw_ae : ∀ s : ℝ, (schrodL2 s w0L2 : R3 → ℂ) =ᵐ[volume] vBump f k s := fun s => by
      let g : R3 → ℂ := fun ξ => schrodMult s ξ * F0 ξ
      have hg1 : Integrable g volume := by
        refine hF0_1.norm.mono' ((continuous_schrodMult s).aestronglyMeasurable.mul hF0_1.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul])
      have hg2 : MemLp g 2 volume := by
        refine hF0_2.norm.mono' ((continuous_schrodMult s).aestronglyMeasurable.mul hF0_2.aestronglyMeasurable)
          (Eventually.of_forall fun ξ => by dsimp only [g]; rw [norm_mul, norm_schrodMult, one_mul])
      have hlp : schrodL2 s w0L2 = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
        unfold schrodL2; dsimp only [w0L2]
        simp only [LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.apply_symm_apply]
        refine congrArg (Lp.fourierTransformₗᵢ R3 ℂ).symm ?_
        apply Lp.ext
        filter_upwards [schrodMultL2_coeFn s (hF0_2.toLp F0), hF0_2.coeFn_toLp, hg2.coeFn_toLp] with ξ h1 h2 h3
        change ((schrodMultL2 s) (hF0_2.toLp F0) : R3 → ℂ) ξ = _
        rw [h1, h2, h3]
      rw [hlp]
      have hfn : g = fun ξ => (ψBump k ξ : ℂ) * (schrodMult s ξ * 𝓕 (f : R3 → ℂ) ξ) := by
        ext ξ; dsimp only [g, F0]; ring
      filter_upwards [fourierInvL2_eq_ae_fourierInv hg1 hg2] with y hy
      rw [hy, hfn]; rfl
    have hT_bd : ∀ N : ℕ,
        ∫⁻ s in Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ), ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)) ≤
          ENNReal.ofReal (C_str ^ (10 / 3 : ℝ)) *
            (∫⁻ ξ : R3, ENNReal.ofReal ((ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (5 / 3 : ℝ) := fun N => by
      have hs := h_str ((N + 1 : ℕ) : ℝ) (by positivity) w0L2
      have hp := ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 10 / 3)
      rw [← ENNReal.rpow_mul, show 1 / (10 / 3 : ℝ) * (10 / 3) = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hCstr_pos.le (by norm_num),
        show (ENNReal.ofReal ‖w0L2‖) ^ (10 / 3 : ℝ) = ((ENNReal.ofReal ‖w0L2‖) ^ (2 : ℝ)) ^ (5 / 3 : ℝ) by
          rw [← ENNReal.rpow_mul]; norm_num, hw0_norm] at hp
      refine le_trans (le_of_eq ?_) hp
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [L2LrNorm_eq_of_ae_eq (hw_ae s), ← ENNReal.rpow_mul,
        one_div_mul_cancel (by norm_num : (10 / 3 : ℝ) ≠ 0), ENNReal.rpow_one]
    -- Monotone convergence over Icc (-(N+1)) (N+1) ↑ ℝ
    let G : ℝ → ℝ≥0∞ := fun s => ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ))
    have hGm : Measurable G :=
      (((continuous_vBump_joint f k).norm.rpow_const fun _ => Or.inr (by norm_num)).measurable.ennreal_ofReal).lintegral_prod_right'
    have hmon : Monotone (fun N : ℕ => (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).indicator G) := by
      intro a b hab s
      dsimp only
      by_cases hs : s ∈ Icc (-((a + 1 : ℕ) : ℝ)) ((a + 1 : ℕ) : ℝ)
      · have hs' : s ∈ Icc (-((b + 1 : ℕ) : ℝ)) ((b + 1 : ℕ) : ℝ) := by
          have hle : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hab 1
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs']
      · rw [Set.indicator_of_notMem hs]; exact bot_le
    have hsup : (⨆ N : ℕ, (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).indicator G) = G := by
      ext s
      simp only [iSup_apply]
      refine le_antisymm (iSup_le fun N => Set.indicator_le_self _ _ s) ?_
      set N₀ : ℕ := Nat.ceil |s|
      have hmem : s ∈ Icc (-((N₀ + 1 : ℕ) : ℝ)) ((N₀ + 1 : ℕ) : ℝ) := by
        have h1 : |s| ≤ (N₀ : ℝ) := Nat.le_ceil |s|
        have h2 := abs_le.mp h1
        push_cast; exact ⟨by linarith, by linarith⟩
      calc G s = (Icc (-((N₀ + 1 : ℕ) : ℝ)) ((N₀ + 1 : ℕ) : ℝ)).indicator G s := (Set.indicator_of_mem hmem _).symm
        _ ≤ ⨆ N : ℕ, (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).indicator G s :=
            le_iSup (fun N : ℕ => (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).indicator G s) N₀
    calc ∫⁻ s : ℝ, G s
        = ∫⁻ s : ℝ, (⨆ N : ℕ, (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).indicator G) s := by rw [hsup]
      _ = ⨆ N : ℕ, ∫⁻ s : ℝ, (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).indicator G s := by
          simp_rw [iSup_apply]
          exact lintegral_iSup (fun N => hGm.indicator measurableSet_Icc) hmon
      _ = ⨆ N : ℕ, ∫⁻ s in Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ), G s := by
          congr 1; ext N; exact lintegral_indicator measurableSet_Icc G
      _ ≤ _ := iSup_le hT_bd
  -- Step 3: Sum over k : ℤ using tsum_rpow_five_thirds_le + tsum_ψBump_sq_le!
  have hsum_shells : ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ)) *
        ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)) ≤
      ENNReal.ofReal (C_str ^ (10 / 3 : ℝ)) * ENNReal.ofReal ((20 * E_b) ^ (5 / 3 : ℝ)) := by
    have h1 : ∑' k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ)) *
          ∫⁻ s : ℝ, ∫⁻ y : R3, ENNReal.ofReal (‖vBump f k s y‖ ^ (10 / 3 : ℝ)) ≤
        ENNReal.ofReal (C_str ^ (10 / 3 : ℝ)) *
          ∑' k : ℤ, (∫⁻ ξ : R3, ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) ^ (5 / 3 : ℝ) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      refine (mul_le_mul' le_rfl (hshell_str k)).trans (le_of_eq ?_)
      rw [mul_left_comm]
      congr 1
      have h2_eq : ENNReal.ofReal (((2 : ℝ) ^ k) ^ (10 / 3 : ℝ)) = (ENNReal.ofReal ((4 : ℝ) ^ k)) ^ (5 / 3 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (zpow_pos (by norm_num) k).le (by norm_num)]
        congr 1
        rw [show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ (2 : ℝ) by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_comm, zpow_mul, zpow_two,
            Real.rpow_two, sq],
          ← Real.rpow_mul (zpow_pos (by norm_num) k).le]; norm_num
      rw [h2_eq, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; refine lintegral_congr fun ξ => ?_
      rw [← ENNReal.ofReal_mul (zpow_pos (by norm_num) k).le, mul_assoc]
    refine h1.trans (mul_le_mul' le_rfl ?_)
    refine (tsum_rpow_five_thirds_le _).trans ?_
    have hsum_kin : ∑' k : ℤ, ∫⁻ ξ : R3, ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) ≤
        ENNReal.ofReal (20 * E_b) := by
      have hm_k : ∀ k : ℤ, Measurable (fun ξ : R3 => ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) := fun k => by
        have hψ_cont : Continuous (ψBump k) := continuous_ψBump k
        simp_rw [hFd]
        exact ((measurable_const.mul (hψ_cont.pow 2).measurable).mul ((𝓕 f).continuous.norm.pow 2).measurable).ennreal_ofReal
      rw [← lintegral_tsum fun k => (hm_k k).aemeasurable]
      have hzero : volume ({0} : Set R3) = 0 := measure_singleton 0
      have hpt_ξ : ∀ᵐ ξ : R3 ∂volume,
          ∑' k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) ≤
            ENNReal.ofReal (20 * (‖ξ‖ ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2)) := by
        filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
        have hne : ξ ≠ 0 := Set.mem_compl_singleton_iff.mp hξ
        have hsep : ∀ k : ℤ, ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2 * ‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) =
            ENNReal.ofReal ((4 : ℝ) ^ k * (ψBump k ξ) ^ 2) * ENNReal.ofReal (‖𝓕 (f : R3 → ℂ) ξ‖ ^ 2) := fun k =>
          ENNReal.ofReal_mul (by positivity)
        simp_rw [hsep]
        rw [ENNReal.tsum_mul_right]
        refine (mul_le_mul' (tsum_ψBump_sq_le ξ hne) le_rfl).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      refine (lintegral_mono_ae hpt_ξ).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((freq_kin_integrable f).const_mul 20) (Eventually.of_forall fun _ => by positivity),
        integral_const_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_E : h1NormSq f ≤ E_b := by
        have h1 := (h1NormSq_le_energy f).trans hfE
        have hpi : 1 ≤ 2 * π ^ 2 := by nlinarith [Real.pi_gt_three]
        have hnn : 0 ≤ h1NormSq f := integral_nonneg fun _ => by positivity
        nlinarith
      unfold h1NormSq at hle_E; linarith
    refine (ENNReal.rpow_le_rpow hsum_kin (by norm_num : (0 : ℝ) ≤ 5 / 3)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  -- Step 4: Contradiction δ ≤ ∫∫ ‖Ufree t f y‖^10 ≤ K_tot * c^(20/3) = δ / 2!
  have hfin : ENNReal.ofReal δ ≤ ENNReal.ofReal (δ / 2) := by
    calc ENNReal.ofReal δ
        ≤ ENNReal.ofReal (∫ s : ℝ, ∫ y : R3, ‖Ufree s (f : R3 → ℂ) y‖ ^ 10) := ENNReal.ofReal_le_ofReal hfL10
      _ ≤ ENNReal.ofReal (10 ^ 10 * c ^ (20 / 3 : ℝ)) *
            (ENNReal.ofReal (C_str ^ (10 / 3 : ℝ)) * ENNReal.ofReal ((20 * E_b) ^ (5 / 3 : ℝ))) :=
          hL10_le_tsum.trans (mul_le_mul' le_rfl hsum_shells)
      _ ≤ ENNReal.ofReal (K_tot * c ^ (20 / 3 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle : 10 ^ 10 * C_str ^ (10 / 3 : ℝ) * (20 * E_b) ^ (5 / 3 : ℝ) ≤ K_tot := by dsimp only [K_tot]; linarith
          have hm := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hc_pos.le (20 / 3 : ℝ))
          linarith only [hm, show 10 ^ 10 * c ^ (20 / 3 : ℝ) * (C_str ^ (10 / 3 : ℝ) * (20 * E_b) ^ (5 / 3 : ℝ)) =
            (10 ^ 10 * C_str ^ (10 / 3 : ℝ) * (20 * E_b) ^ (5 / 3 : ℝ)) * c ^ (20 / 3 : ℝ) by ring]
      _ = ENNReal.ofReal (δ / 2) := by
          congr 1
          dsimp only [c]
          rw [← Real.rpow_mul (by positivity), show (3 / 20 : ℝ) * (20 / 3) = 1 by norm_num, Real.rpow_one]
          field_simp [hKtot_pos.ne']
  have hcontr := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ δ / 2)).mp hfin
  linarith

end ImprovedStrichartzProof

end NLSCriticalKeraaniH1R1H1


theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 :=
  NLSCriticalKeraaniH1R1H1.improved_strichartz_3d
