import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Proof of `NLSCritical.NLS_apriori.R1.H1`

Small-energy `L^10_{t,x}` a priori estimate for local Schwartz solutions of the 3D
energy-critical defocusing nonlinear Schrodinger equation.
-/
open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal
open Filter.Eventually (of_forall)
open EuclideanSpace (single)
open Function (uncurry)
open ENNReal (ofReal_rpow_of_nonneg ofReal_ne_top ofReal_le_ofReal ofReal_toReal ofReal_pos ofReal_le_ofReal_iff ofReal_lt_ofReal_iff ofReal_lt_top toReal_ofReal toReal_nonneg toReal_pos toReal_mul toReal_pow toReal_rpow lintegral_mul_le_Lp_mul_Lq mul_rpow_of_nonneg zero_rpow_of_pos top_rpow_of_pos)

namespace NLSCriticalH1Proof

section RealInterpolation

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
 have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ (of_forall hf_nn) hf_m hg_int hg_nn
 convert hlc using 1
 refine lintegral_congr fun x => ?_
 congr 1
 rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
 rw [sub_add_cancel, Real.zero_rpow hr.ne', sub_zero]
 field_simp [hr.ne']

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
 ·have hfn_ae : (fun x => ‖f x‖ ^ r') =ᵐ[μ] 0 :=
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
   exact of_forall fun x => by simp [f₁, Set.indicator]
  have hf₂_m : AEStronglyMeasurable f₂ μ := by
   refine (hf_m.indicator hS.compl).congr ?_
   exact of_forall fun x => by simp [f₂, Set.indicator]
  have hf₁_dom : ∀ᵐ x ∂μ, ‖f₁ x‖ ≤ (c t) ^ (1 - r') * ‖f x‖ ^ r' := by
   filter_upwards [hf0_ae] with x hx
   simp only [f₁, S, Set.mem_ofPred_eq, ← hx]
   split_ifs with hlt
   ·have h1le : 1 ≤ (‖f x‖ / c t) ^ (r' - 1) :=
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
   ·rw [norm_zero]; exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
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
   ·rw [norm_zero, zero_pow (by norm_num)]
    exact mul_nonneg (rpow_nonneg hct_pos.le _) (rpow_nonneg (norm_nonneg _) _)
   ·push Not at hlt
    by_cases hfx0 : ‖f x‖ = 0
    ·rw [hfx0, zero_pow (by norm_num), Real.zero_rpow (by linarith), mul_zero]
    ·have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
     have hpow : ‖f x‖ ^ (2 - r') ≤ (c t) ^ (2 - r') :=
      rpow_le_rpow hfx_pos.le hlt (by linarith)
     calc ‖f x‖ ^ 2 = ‖f x‖ ^ (2 : ℝ) := (rpow_natCast _ 2).symm
      _ = ‖f x‖ ^ (2 - r') * ‖f x‖ ^ r' := by
        rw [← rpow_add hfx_pos, show (2 - r') + r' = 2 by ring]
      _ ≤ (c t) ^ (2 - r') * ‖f x‖ ^ r' :=
        mul_le_mul_of_nonneg_right hpow (rpow_nonneg hfx_pos.le _)
  have hf₂_int : Integrable (fun x => ‖f₂ x‖ ^ 2) μ := by
   refine (hf_int.const_mul ((c t) ^ (2 - r'))).mono' ?_ ?_
   ·exact (hf₂_m.norm.pow 2)
   ·filter_upwards [hf₂_dom] with x hx
    rw [norm_of_nonneg (sq_nonneg _)]; exact hx
  have hf₁_L2 : MemLp f₁ 2 μ := by
   refine (hf_L2.indicator hS).ae_eq ?_
   exact of_forall fun x => by simp [f₁, Set.indicator]
  have hf₂_L2 : MemLp f₂ 2 μ := by
   refine (hf_L2.indicator hS.compl).ae_eq ?_
   exact of_forall fun x => by simp [f₂, Set.indicator]
  have hae_sub : ∀ᵐ x ∂μ, t < ‖T f x‖ → (t / 2) ^ 2 ≤ ‖T f₂ x‖ ^ 2 := by
   filter_upwards [hsub f₁ f₂ hf₁_L2 hf₂_L2, h1 f₁ hf₁_int hf₁_L2] with x htr hT1 hlt
   rw [← hf_split] at htr
   have hT1' : ‖T f₁ x‖ ≤ t / 2 := hT1.trans hf₁_int_le
   have hT2 : t / 2 ≤ ‖T f₂ x‖ := by linarith
   exact pow_le_pow_left₀ (by linarith) hT2 2
  have hμ_le : μ {x | t < ‖T f x‖} ≤ μ {x | ENNReal.ofReal ((t / 2) ^ 2) ≤ ENNReal.ofReal (‖T f₂ x‖ ^ 2)} := by
   apply measure_mono_ae
   filter_upwards [hae_sub] with x hx hlt
   exact ofReal_le_ofReal (hx hlt)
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
  ·rw [if_neg (not_lt.mpr hle), if_pos hle]
  ·rw [if_pos (lt_of_not_ge hle), if_neg hle, norm_zero, zero_pow (by norm_num), ENNReal.ofReal_zero]

 let f0 := hf_m.mk f
 have hf0_m : StronglyMeasurable f0 := hf_m.stronglyMeasurable_mk
 have hf0_ae : f =ᵐ[μ] f0 := hf_m.ae_eq_mk
 have h1_step : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖T f x‖} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
   ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x,
    (if ‖f0 x‖ ≤ c t then ENNReal.ofReal (4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2) else 0) ∂μ := by
  refine setLIntegral_mono_ae' measurableSet_Ioi (of_forall fun t ht => ?_)
  have ht_pos : 0 < t := ht
  have hm := hmeas_bound t ht
  have hmul : μ {x | t < ‖T f x‖} * ENNReal.ofReal (r * t ^ (r - 1)) ≤
    (ENNReal.ofReal (4 / t ^ 2) *
     ∫⁻ x, (if ‖f x‖ ≤ c t then ENNReal.ofReal (‖f x‖ ^ 2) else 0) ∂μ) *
    ENNReal.ofReal (r * t ^ (r - 1)) := by gcongr
  refine hmul.trans_eq ?_
  rw [mul_comm (ENNReal.ofReal (4 / t ^ 2)), mul_assoc,
   ← ENNReal.ofReal_mul (by positivity), mul_comm _ (ENNReal.ofReal _),
   ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hf0_ae] with x hx
  rw [hx]
  split_ifs
  ·rw [← ENNReal.ofReal_mul (by positivity)]
   congr 1
   have hpow : t ^ (r - 1) / t ^ 2 = t ^ (r - 3) := by
    rw [← rpow_natCast t 2, ← rpow_sub ht_pos]
    congr 1; ring
   calc (4 / t ^ 2 * (r * t ^ (r - 1))) * ‖f0 x‖ ^ 2
     = 4 * r * (t ^ (r - 1) / t ^ 2) * ‖f0 x‖ ^ 2 := by ring
    _ = 4 * r * t ^ (r - 3) * ‖f0 x‖ ^ 2 := by rw [hpow]
  ·simp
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
  ·simp [hx0, Real.zero_rpow (show r' ≠ 0 by linarith)]
  have hx_pos : 0 < ‖f0 x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  set B : ℝ := 2 * M * A * ‖f0 x‖ ^ (1 - r') with hB_def
  have hB_pos : 0 < B := by positivity
  have hiff : ∀ t ∈ Ioi (0 : ℝ), (‖f0 x‖ ≤ c t ↔ t ≤ B) := by
   intro t ht
   have ht_pos : 0 < t := ht
   dsimp only [c, B]
   constructor
   ·intro hle
    have h1 := rpow_le_rpow hx_pos.le hle (inv_nonneg.mpr hr1.le)
    rw [← rpow_mul (by positivity), mul_inv_cancel₀ hr1.ne', rpow_one] at h1
    rw [le_div_iff₀ ht_pos] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (rpow_nonneg hx_pos.le (-1 / (r - 1)))
    rw [mul_right_comm, ← rpow_add hx_pos, show (r - 1)⁻¹ + -1 / (r - 1) = 0 by field_simp [hr1.ne']; ring,
     rpow_zero, one_mul] at h2
    simpa [h1_sub_r'] using h2
   ·intro hle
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
   rw [← lintegral_const_mul' _ _ ofReal_ne_top]
   refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   simp only [hiff t ht]
   by_cases hle : t ≤ B
   ·rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
   ·rw [if_neg hle, if_neg hle, mul_zero]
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
  rw [← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hf0_ae] with x hx
  rw [hx, ← ENNReal.ofReal_mul (by positivity)]
 rw [hconst_out, ← ofReal_integral_eq_lintegral_ofReal hf_int
  (of_forall fun x => rpow_nonneg (norm_nonneg _) _),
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

noncomputable def riesz1D (α : ℝ) (g : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
 ∫⁻ s, ENNReal.ofReal (|t - s| ^ (-α)) * g s

lemma measurable_riesz1D (α : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
  Measurable (riesz1D α g) := by
 unfold riesz1D
 have h1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (|p.1 - p.2| ^ (-α)) * g p.2) :=
  ((((measurable_fst.sub measurable_snd).abs.pow_const (-α)).ennreal_ofReal).mul
   (hg.comp measurable_snd))
 exact h1.lintegral_prod_right'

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
  ·rw [if_pos ⟨by linarith, by linarith⟩, if_pos h]
  ·have h' : ¬(-R < -u ∧ -u < 0) := fun ⟨ha, hb⟩ => h ⟨by linarith, by linarith⟩
   rw [if_neg h', if_neg h]
 rw [hneg_int, hpos_int, ← ENNReal.ofReal_add (by positivity) (by positivity)]
 congr 1; ring

lemma lintegral_abs_rpow_gt {β R : ℝ} (hβ : 1 < β) (hR : 0 < R) :
  ∫⁻ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
   ENNReal.ofReal (2 / (β - 1) * R ^ (1 - β)) := by
 have hsub : ∀ u : ℝ, (if R < |u| then ENNReal.ofReal (|u| ^ (-β)) else 0) =
   (Iio (-R) ∪ Ioi R).indicator (fun u => ENNReal.ofReal (|u| ^ (-β))) u := fun u => by
  simp only [Set.indicator, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
  by_cases h : R < u ∨ R < -u
  ·have h' : u < -R ∨ R < u := by rcases h with h1 | h2; exact Or.inr h1; exact Or.inl (by linarith)
   rw [if_pos h, if_pos h']
  ·have h' : ¬(u < -R ∨ R < u) := by
    rintro (h1 | h2)
    ·exact h (Or.inr (by linarith))
    ·exact h (Or.inl h2)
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
  ·rw [if_pos (by linarith), if_pos h]
  ·rw [if_neg (by linarith), if_neg h]
 rw [hneg, hpos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
 congr 1; ring

lemma young_L1_Lp_ennreal {K g : ℝ → ℝ≥0∞} (hK : Measurable K) (hg : Measurable g)
  {p : ℝ} (hp : 1 ≤ p) :
  ∫⁻ t, (∫⁻ s, K (t - s) * g s) ^ p ≤ (∫⁻ u, K u) ^ p * ∫⁻ s, (g s) ^ p := by
 by_cases hp1 : p = 1
 ·subst hp1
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
  have hH := lintegral_mul_le_Lp_mul_Lq volume hp_conj.symm hm1 hm2
  have hH' := ENNReal.rpow_le_rpow hH (by linarith : 0 ≤ p)
  rw [mul_rpow_of_nonneg _ _ (by linarith)] at hH'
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
   rw [mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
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
  ·rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
  ·rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
 have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
  intro t
  have hK₂_le : ∀ s, K₂ (t - s) ≤ ENNReal.ofReal (R ^ (-α)) := fun s => by
   simp only [K₂]
   split_ifs with hgt
   ·exact ofReal_le_ofReal (rpow_le_rpow_of_nonpos hR_pos hgt.le (by linarith))
   ·exact bot_le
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
  ·rw [top_rpow_of_pos hq]
   have hall : ∀ lam ∈ Ioi (0 : ℝ),
     (if ENNReal.ofReal lam < (⊤ : ℝ≥0∞) then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
     ENNReal.ofReal (q * lam ^ (q - 1)) := fun lam _ => if_pos ofReal_lt_top
   rw [setLIntegral_congr_fun measurableSet_Ioi hall]
   symm; rw [eq_top_iff]
   refine le_of_forall_lt fun c hc => ?_
   rcases lt_or_ge c ⊤ with hc_top | _
   ·set B : ℝ := (c.toReal + 1) ^ (1 / q) + 1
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
     rw [← ofReal_toReal hc_top.ne]
     apply ofReal_lt_ofReal_iff (rpow_pos_of_pos hB_pos q) |>.mpr
     have h1 : (c.toReal + 1) ^ (1 / q) < B := by dsimp [B]; linarith
     have h2 : c.toReal + 1 < B ^ q := by
      calc
       c.toReal + 1 = ((c.toReal + 1) ^ (1 / q)) ^ q := by
         rw [← rpow_mul (by positivity), one_div_mul_cancel hq.ne', rpow_one]
       _ < B ^ q := rpow_lt_rpow (by positivity) h1 hq
     linarith
    exact hlt.trans_le (hval ▸ hle)
   ·exact False.elim (not_lt.mpr (le_refl ⊤) (lt_of_le_of_lt (by assumption) hc))
  ·set a : ℝ := y.toReal
   have ha_nn : 0 ≤ a := toReal_nonneg
   have hy_eq : y = ENNReal.ofReal a := (ofReal_toReal hy_top).symm
   rw [hy_eq, ofReal_rpow_of_nonneg ha_nn hq.le]
   have hsub : ∀ lam ∈ Ioi (0 : ℝ),
     (if ENNReal.ofReal lam < ENNReal.ofReal a then ENNReal.ofReal (q * lam ^ (q - 1)) else 0) =
     (Iio a).indicator (fun lam => ENNReal.ofReal (q * lam ^ (q - 1))) lam := fun lam hlam => by
    simp only [Set.indicator, Set.mem_Iio]
    have hiff : ENNReal.ofReal lam < ENNReal.ofReal a ↔ lam < a := by
     constructor
     ·intro h
      by_contra hge
      push Not at hge
      exact not_le.mpr h (ofReal_le_ofReal hge)
     ·intro h
      exact (ofReal_lt_ofReal_iff (lt_trans hlam h)).mpr h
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
  ·rw [if_pos hle, if_neg (not_lt.mpr hle), zero_mul, add_zero]
  ·rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_mul, zero_add]
 have hK₂_norm : ∫⁻ u, (K₂ u) ^ p₁' = ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ)) := by
  have hrew : ∀ u : ℝ, (K₂ u) ^ p₁' =
    if R < |u| then ENNReal.ofReal (|u| ^ (-(4 / 3 : ℝ))) else 0 := fun u => by
   simp only [K₂]
   split_ifs with hgt
   ·rw [ofReal_rpow_of_nonneg (rpow_nonneg (abs_nonneg _) _) (by positivity),
     ← rpow_mul (abs_nonneg _), hα_def, hp₁'_def]
    congr 2
    field_simp [show q ≠ 0 by linarith]; ring
   ·rw [zero_rpow_of_pos (by positivity)]
  simp_rw [hrew]
  rw [lintegral_abs_rpow_gt (by norm_num : (1 : ℝ) < 4 / 3) hR_pos]
  congr 1; norm_num
 have houter : ∀ t : ℝ, ∫⁻ s, K₂ (t - s) * g s ≤ ENNReal.ofReal (lam / 2) := by
  intro t
  have hmK₂ : Measurable (fun s : ℝ => K₂ (t - s)) :=
   hK₂_m.comp (measurable_const.sub measurable_id)
  have hH := lintegral_mul_le_Lp_mul_Lq volume hp₁_conj.symm hmK₂.aemeasurable hg.aemeasurable
  have hshift : ∫⁻ s, (K₂ (t - s)) ^ p₁' = ∫⁻ u, (K₂ u) ^ p₁' :=
   lintegral_sub_left_eq_self (fun u => (K₂ u) ^ p₁') t
  rw [hshift, hK₂_norm] at hH
  calc ∫⁻ s, K₂ (t - s) * g s
    ≤ (ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (∫⁻ s, (g s) ^ p₁) ^ (1 / p₁) := hH
   _ ≤ (ENNReal.ofReal (6 * R ^ (-1 / 3 : ℝ))) ^ (1 / p₁') * (ENNReal.ofReal M) ^ (1 / p₁) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hgp (by positivity))
   _ = ENNReal.ofReal ((6 * R ^ (-1 / 3 : ℝ)) ^ (1 / p₁') * N) := by
      rw [ofReal_rpow_of_nonneg (by positivity) (by positivity),
       ofReal_rpow_of_nonneg hM.le (by positivity),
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
  rw [← ofReal_rpow_of_nonneg (by positivity) (by positivity)]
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
     rw [ofReal_rpow_of_nonneg (by positivity) (by positivity),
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
    ·apply ofReal_le_ofReal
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
    ·exact bot_le
   have hc_1p : c ^ (1 - p) = lam⁻¹ := by
    rw [hc_def, ← rpow_mul hlam_pos.le, hp_def]
    have hexp : (q - 1) * (1 - q / (q - 1)) = -1 := by field_simp [hq1.ne']; ring
    rw [hexp, rpow_neg_one]
   have hI1_le : ∫⁻ s, g₁ s ≤ ENNReal.ofReal (lam⁻¹) := by
    calc ∫⁻ s, g₁ s ≤ ∫⁻ s, ENNReal.ofReal (c ^ (1 - p) * (g s) ^ p) := lintegral_mono hg1_dom
     _ = ENNReal.ofReal (c ^ (1 - p)) * ∫⁻ s, ENNReal.ofReal ((g s) ^ p) := by
       rw [← lintegral_const_mul' _ _ ofReal_ne_top]
       exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
     _ = ENNReal.ofReal (lam⁻¹) := by
       rw [hc_1p, ← ofReal_integral_eq_lintegral_ofReal hg_int
        (of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
   have hterm1 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} ≤
     ENNReal.ofReal (K1 * lam ^ (1 - q)) *
      ∫⁻ s, (if c < g s then ENNReal.ofReal (g s) else 0) := by
    set M1 : ℝ := (∫⁻ s, g₁ s).toReal with hM1_def
    have hI1_ne : ∫⁻ s, g₁ s ≠ ⊤ := (hI1_le.trans_lt ofReal_lt_top).ne
    have hM1_le : M1 ≤ lam⁻¹ := by
     have := ENNReal.toReal_mono ofReal_ne_top hI1_le
     rwa [toReal_ofReal (by positivity)] at this
    by_cases hM1_0 : M1 = 0
    ·have hg1_zero : ∫⁻ s, g₁ s = 0 := by
      rw [← ofReal_toReal hI1_ne, ← hM1_def, hM1_0, ENNReal.ofReal_zero]
     have hg1_ae0 : g₁ =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg₁_m).mp hg1_zero
     have hr_zero : ∀ t, riesz1D α g₁ t = 0 := fun t => by
      rw [riesz1D]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      ·exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₁_m).aemeasurable
      ·filter_upwards [hg1_ae0] with s hs; simp [hs]
     have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₁ t} = ∅ := by
      ext t; simp [hr_zero t]
     rw [hempty, measure_empty]; exact bot_le
    have hM1_pos : 0 < M1 := lt_of_le_of_ne toReal_nonneg (Ne.symm hM1_0)
    have hwk1 := riesz1D_weak_one hq hg₁_m hM1_pos (le_of_eq (ofReal_toReal hI1_ne).symm) (by positivity : 0 < lam / 2)
    refine hwk1.trans ?_
    rw [show (∫⁻ s, if c < g s then ENNReal.ofReal (g s) else 0) = ENNReal.ofReal M1 from
     (ofReal_toReal hI1_ne).symm, ← ENNReal.ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    have hdiv : M1 / (lam / 2) = 2 * (M1 / lam) := by ring
    rw [hdiv, mul_rpow (by norm_num) (by positivity), div_rpow hM1_pos.le hlam_pos.le]
    have hM1_pow : M1 ^ (q / 2) ≤ (lam⁻¹) ^ (q / 2 - 1) * M1 := by
     calc
      M1 ^ (q / 2) = M1 ^ (q / 2 - 1) * M1 := by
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
    ·rw [zero_rpow_of_pos (by positivity)]; exact bot_le
    ·push Not at hgt
     rw [ofReal_rpow_of_nonneg (hg_nn s) (by positivity)]
     apply ofReal_le_ofReal
     by_cases hgs0 : g s = 0
     ·rw [hgs0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
     ·have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
      calc
       (g s) ^ p₁ = (g s) ^ (p₁ - p) * (g s) ^ p := by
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
       rw [← lintegral_const_mul' _ _ ofReal_ne_top]
       exact lintegral_congr fun s => ENNReal.ofReal_mul (by positivity)
     _ = ENNReal.ofReal (lam ^ (q / (2 * q - 3))) := by
       rw [hc_p1p, ← ofReal_integral_eq_lintegral_ofReal hg_int
        (of_forall fun s => rpow_nonneg (hg_nn s) _), hg1, ENNReal.ofReal_one, mul_one]
   have hterm2 : volume {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} ≤
     ENNReal.ofReal (K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1))) *
      ∫⁻ s, (if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) := by
    set M2 : ℝ := (∫⁻ s, (g₂ s) ^ p₁).toReal with hM2_def
    have hI2_ne : ∫⁻ s, (g₂ s) ^ p₁ ≠ ⊤ := (hI2_le.trans_lt ofReal_lt_top).ne
    have hM2_le : M2 ≤ lam ^ (q / (2 * q - 3)) := by
     have := ENNReal.toReal_mono ofReal_ne_top hI2_le
     rwa [toReal_ofReal (by positivity)] at this
    have hI2_eq : (∫⁻ s, if g s ≤ c then ENNReal.ofReal ((g s) ^ p₁) else 0) = ENNReal.ofReal M2 := by
     rw [hM2_def, ofReal_toReal hI2_ne]
     refine lintegral_congr fun s => ?_
     simp only [g₂]
     by_cases hle : g s ≤ c
     ·rw [if_pos hle, if_neg (not_lt.mpr hle), ofReal_rpow_of_nonneg (hg_nn s) (by positivity)]
     ·rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_rpow_of_pos (by positivity)]
    by_cases hM2_0 : M2 = 0
    ·have hg2_zero : ∫⁻ s, (g₂ s) ^ p₁ = 0 := by
      rw [← ofReal_toReal hI2_ne, ← hM2_def, hM2_0, ENNReal.ofReal_zero]
     have hg2_ae0 : (fun s => (g₂ s) ^ p₁) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff (hg₂_m.pow_const p₁)).mp hg2_zero
     have hg2_ae0' : g₂ =ᵐ[volume] 0 := by
      filter_upwards [hg2_ae0] with s hs
      simp only [Pi.zero_apply] at hs ⊢
      exact (ENNReal.rpow_eq_zero_iff.mp hs).elim (fun h => h.1) (fun h => by linarith [h.2])
     have hr_zero : ∀ t, riesz1D α g₂ t = 0 := fun t => by
      rw [riesz1D]
      refine (lintegral_eq_zero_iff' ?_).mpr ?_
      ·exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul hg₂_m).aemeasurable
      ·filter_upwards [hg2_ae0'] with s hs; simp [hs]
     have hempty : {t : ℝ | ENNReal.ofReal (lam / 2) < riesz1D α g₂ t} = ∅ := by
      ext t; simp [hr_zero t]
     rw [hempty, measure_empty]; exact bot_le
    have hM2_pos : 0 < M2 := lt_of_le_of_ne toReal_nonneg (Ne.symm hM2_0)
    have hwk2 := riesz1D_weak_p1 hq hg₂_m hM2_pos (le_of_eq (ofReal_toReal hI2_ne).symm) (by positivity : 0 < lam / 2)
    refine hwk2.trans ?_
    rw [hI2_eq, ← ENNReal.ofReal_mul (by positivity)]
    apply ofReal_le_ofReal
    have hdiv : (lam / 2) ^ (2 * q) = lam ^ (2 * q) / 2 ^ (2 * q) :=
     div_rpow hlam_pos.le (by norm_num) (2 * q)
    rw [hdiv, div_div_eq_mul_div]
    have hM2_pow : M2 ^ (2 * q - 3) ≤ (lam ^ (q / (2 * q - 3))) ^ (2 * q - 4) * M2 := by
     calc
      M2 ^ (2 * q - 3) = M2 ^ (2 * q - 4) * M2 := by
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
   refine setLIntegral_mono_ae' measurableSet_Ioi (of_forall fun lam hlam => ?_)
   have hlam_pos : 0 < lam := hlam
   have ht := mul_le_mul' (htail lam hlam) (le_refl (ENNReal.ofReal (q * lam ^ (q - 1))))
   refine ht.trans_eq ?_
   rw [add_mul]
   congr 1
   ·rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
     ← lintegral_const_mul' _ _ ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    split_ifs
    ·rw [← ENNReal.ofReal_mul (by positivity)]
     congr 1
     have hpow : lam ^ (1 - q) * lam ^ (q - 1) = 1 := by
      rw [← rpow_add hlam_pos, show (1 - q) + (q - 1) = 0 by ring, rpow_zero]
     calc K1 * lam ^ (1 - q) * (q * lam ^ (q - 1)) * g s
       = q * K1 * (lam ^ (1 - q) * lam ^ (q - 1)) * g s := by ring
      _ = q * K1 * g s := by rw [hpow, mul_one]
    ·simp
   ·rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity),
     ← lintegral_const_mul' _ _ ofReal_ne_top]
    refine lintegral_congr fun s => ?_
    split_ifs
    ·rw [← ENNReal.ofReal_mul (by positivity)]
     congr 1
     have hpow : lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1) =
       lam ^ (-1 - q / (2 * q - 3)) := by
      rw [← rpow_add hlam_pos, sub_add_cancel]
     calc K2 * lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * (q * lam ^ (q - 1)) * (g s) ^ p₁
       = q * K2 * (lam ^ (-1 - q / (2 * q - 3) - (q - 1)) * lam ^ (q - 1)) * (g s) ^ p₁ := by ring
      _ = q * K2 * lam ^ (-1 - q / (2 * q - 3)) * (g s) ^ p₁ := by rw [hpow]
    ·simp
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
    ·have hzero : ∀ lam ∈ Ioi (0 : ℝ), ¬(lam ^ (q - 1) < g s) := fun lam hlam => by
      rw [hgs0]; exact not_lt.mpr (rpow_nonneg (le_of_lt hlam) _)
     rw [setLIntegral_congr_fun measurableSet_Ioi (fun lam hlam => if_neg (hzero lam hlam)),
      lintegral_zero, hgs0, Real.zero_rpow (by positivity), mul_zero, ENNReal.ofReal_zero]
    have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
    set B : ℝ := (g s) ^ (1 / (q - 1))
    have hB_pos : 0 < B := by positivity
    have hiff : ∀ lam ∈ Ioi (0 : ℝ), (lam ^ (q - 1) < g s ↔ lam < B) := fun lam hlam => by
     have hlam_pos : 0 < lam := hlam
     constructor
     ·intro hlt
      have h1 := rpow_lt_rpow (rpow_nonneg hlam_pos.le _) hlt (by positivity : 0 < 1 / (q - 1))
      rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
     ·intro hlt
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
    (of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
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
    ·simp [hgs0, Real.zero_rpow (by positivity : p₁ ≠ 0), Real.zero_rpow (by positivity : p ≠ 0)]
    have hgs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s) (Ne.symm hgs0)
    set B : ℝ := (g s) ^ (1 / (q - 1))
    have hB_pos : 0 < B := by positivity
    have hiff : ∀ lam ∈ Ioi (0 : ℝ), (g s ≤ lam ^ (q - 1) ↔ B ≤ lam) := fun lam hlam => by
     have hlam_pos : 0 < lam := hlam
     constructor
     ·intro hle
      have h1 := rpow_le_rpow hgs_pos.le hle (by positivity : 0 ≤ 1 / (q - 1))
      rwa [← rpow_mul hlam_pos.le, mul_one_div_cancel hq1.ne', rpow_one] at h1
     ·intro hle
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
     rw [hset_eq, ← lintegral_const_mul' _ _ ofReal_ne_top]
     refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam => ?_
     simp only [hiff lam hlam]
     by_cases hle : B ≤ lam
     ·rw [if_pos hle, if_pos hle, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
     ·rw [if_neg hle, if_neg hle, mul_zero]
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
    (of_forall fun s => mul_nonneg (by positivity) (rpow_nonneg (hg_nn s) _)),
    integral_const_mul, hg1, mul_one]
  rw [hP1, hP2, ← ENNReal.ofReal_add (by positivity) (by positivity)]

 intro g hg hg_nn hg_int
 set A : ℝ := ∫ s, (g s) ^ p with hA_def
 have hA_nn : 0 ≤ A := integral_nonneg fun s => rpow_nonneg (hg_nn s) _
 by_cases hA0 : A = 0
 ·have hgp_ae : (fun s => (g s) ^ p) =ᵐ[volume] 0 :=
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
   ·exact ((((measurable_const.sub measurable_id).abs.pow_const (-α)).ennreal_ofReal).mul
     (ENNReal.measurable_ofReal.comp hg)).aemeasurable
   ·filter_upwards [hg_ae0] with s hs; simp [hs]
  have hzero : ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g s)) t) ^ q = 0 := by
   simp_rw [hr0, zero_rpow_of_pos hq_pos, lintegral_zero]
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
  rw [riesz1D, riesz1D, ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul hN_pos.le]
  congr 2; dsimp only [g0]; field_simp [hN_pos.ne']
 simp_rw [hscale, mul_rpow_of_nonneg _ _ hq_pos.le]
 rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ofReal_ne_top)]
 calc (ENNReal.ofReal N) ^ q * ∫⁻ t, (riesz1D α (fun s => ENNReal.ofReal (g0 s)) t) ^ q
   ≤ (ENNReal.ofReal N) ^ q * ENNReal.ofReal C :=
    mul_le_mul' le_rfl (hnorm g0 hg0_m hg0_nn hg0_int hg0_1)
  _ = ENNReal.ofReal (C * A ^ (q - 1)) := by
    rw [ofReal_rpow_of_nonneg hN_pos.le hq_pos.le,
     ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hN_def, ← rpow_mul hA_pos.le, hp_def]
    have hexp : 1 / (q / (q - 1)) * q = q - 1 := by field_simp [hq_pos.ne', hq1.ne']
    rw [hexp, mul_comm]

end HardyLittlewoodSobolev1D

section ChristKiselev

def dyadicLeft (k j : ℕ) : Set ℝ :=
 {u : ℝ | (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) ≤ u ∧ u < (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1)}

def dyadicRight (k j : ℕ) : Set ℝ :=
 {v : ℝ | (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v ∧
  if j + 1 = 2 ^ k then v ≤ 1 else v < (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1)}

lemma measurableSet_dyadicLeft (k j : ℕ) : MeasurableSet (dyadicLeft k j) :=
 (measurableSet_le measurable_const measurable_id).inter
  (measurableSet_lt measurable_id measurable_const)

lemma measurableSet_dyadicRight (k j : ℕ) : MeasurableSet (dyadicRight k j) := by
 unfold dyadicRight
 split_ifs
 ·exact (measurableSet_le measurable_const measurable_id).inter
   (measurableSet_le measurable_id measurable_const)
 ·exact (measurableSet_le measurable_const measurable_id).inter
   (measurableSet_lt measurable_id measurable_const)

lemma dyadicRight_pairwiseDisjoint (k : ℕ) :
  Set.PairwiseDisjoint (Finset.range (2 ^ k) : Set ℕ) (dyadicRight k) := by
 intro j₁ hj₁ j₂ hj₂ hne
 rw [Function.onFun, Set.disjoint_left]
 intro v hv₁ hv₂
 simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
 rcases lt_or_gt_of_ne hne with hlt | hlt
 ·have hj₁_ne : j₁ + 1 ≠ 2 ^ k := by omega
  have hupper : v < (2 * j₁ + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
   have := hv₁.2; rwa [if_neg hj₁_ne] at this
  have hlower : (2 * j₂ + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := hv₂.1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hnum : (2 * j₂ + 1 : ℝ) < (2 * j₁ + 2 : ℝ) := by
   have := (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hlower hupper)
   exact this
  have hnat : (2 * j₁ + 2 : ℝ) ≤ (2 * j₂ : ℝ) := by exact_mod_cast (show 2 * j₁ + 2 ≤ 2 * j₂ by omega)
  linarith
 ·have hj₂_ne : j₂ + 1 ≠ 2 ^ k := by omega
  have hupper : v < (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
   have := hv₂.2; rwa [if_neg hj₂_ne] at this
  have hlower : (2 * j₁ + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ v := hv₁.1
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hnum : (2 * j₁ + 1 : ℝ) < (2 * j₂ + 2 : ℝ) :=
   (div_lt_div_iff_of_pos_right hpos).mp (lt_of_le_of_lt hlower hupper)
  have hnat : (2 * j₂ + 2 : ℝ) ≤ (2 * j₁ : ℝ) := by exact_mod_cast (show 2 * j₂ + 2 ≤ 2 * j₁ by omega)
  linarith

lemma dyadic_whitney_exists_unique {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
  ∃! p : Σ k : ℕ, Fin (2 ^ k), u ∈ dyadicLeft p.1 p.2.val ∧ v ∈ dyadicRight p.1 p.2.val := by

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
  ·refine ⟨k, 2 ^ (k + 1) - 1, Nat.sub_lt (pow_pos (by norm_num) _) Nat.one_pos, ?_, ?_⟩
   ·have hcast : ((2 ^ (k + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) - 1 := by
     rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]; simp
    rw [hcast, sub_div, div_self hpow_pos.ne']; linarith
   ·rw [hv1, div_le_one hpow_pos]
    exact_mod_cast Nat.sub_le (2 ^ (k + 1)) 1
  ·have hv_lt1 : v < 1 := lt_of_le_of_ne hv hv1
   have hv_pos : 0 < v := lt_of_le_of_lt hu huv
   set m : ℕ := ⌊v * (2 : ℝ) ^ (k + 1)⌋₊
   have hm_le : (m : ℝ) ≤ v * (2 : ℝ) ^ (k + 1) := Nat.floor_le (mul_nonneg hv_pos.le hpow_pos.le)
   have hm_gt : v * (2 : ℝ) ^ (k + 1) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (v * (2 : ℝ) ^ (k + 1))
    linarith
   refine ⟨k, m, ?_, ?_, (div_le_iff₀ hpow_pos).mpr hm_le⟩
   ·have hlt_r : (m : ℝ) < (2 : ℝ) ^ (k + 1) := by
     calc (m : ℝ) ≤ v * (2 : ℝ) ^ (k + 1) := hm_le
      _ < 1 * (2 : ℝ) ^ (k + 1) := mul_lt_mul_of_pos_right hv_lt1 hpow_pos
      _ = (2 : ℝ) ^ (k + 1) := one_mul _
    exact_mod_cast hlt_r
   ·rw [lt_div_iff₀ hpow_pos]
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
  ·rw [hk0] at hm_lt; norm_num at hm_lt; omega
  ·set k' := k - 1
   have hk_eq : k' + 1 = k := by omega
   apply hk_min k' (by omega)
   refine ⟨m / 2, ?_, ?_, ?_⟩
   ·have hlt' : 2 * (m / 2) < 2 * 2 ^ (k' + 1) := by
     rw [← pow_succ', hk_eq, ← heven]; exact hm_lt
    omega
   ·have hrew : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
     have : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast heven
     rw [this, ← hk_eq, pow_succ]; ring
    rwa [hrew]
   ·have hrew : ((m / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) = (m : ℝ) / (2 : ℝ) ^ (k + 1) := by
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
  ·rw [hk0] at hj_lt; norm_num at hj_lt
   have hj0 : j = 0 := by omega
   rw [hj0] at hlt; simp at hlt; linarith
  ·set k' := k - 1
   have hk_eq : k' + 1 = k := by omega
   apply hk_min k' (by omega)
   refine ⟨j, hk_eq ▸ hj_lt, ?_, ?_⟩
   ·have hrew : (j : ℝ) / (2 : ℝ) ^ (k' + 1) = (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by
     rw [← hk_eq, pow_succ]; ring
    rwa [hrew]
   ·have hrew : (j : ℝ) / (2 : ℝ) ^ (k' + 1) = (2 * j : ℝ) / (2 : ℝ) ^ (k + 1) := by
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
  ·exact hv
  ·by_contra hge
   push Not at hge
   rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
   ·rw [hk0] at hj_lt hlast; norm_num at hj_lt hlast; omega
   ·set k' := k - 1
    have hk_eq : k' + 1 = k := by omega
    apply hk_min k' (by omega)
    refine ⟨j + 1, by rw [hk_eq]; omega, ?_, ?_⟩
    ·have hrew : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) =
       (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, ← hk_eq, pow_succ]; ring
     rw [hrew]
     have hstep : (2 * j + 1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤
       (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
     exact lt_of_lt_of_le hu_lt' hstep
    ·have hrew : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k' + 1) =
       (2 * j + 2 : ℝ) / (2 : ℝ) ^ (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, ← hk_eq, pow_succ]; ring
     rwa [hrew]
 refine ⟨⟨k, ⟨j, hj_lt⟩⟩, ⟨⟨hu_ge, hu_lt'⟩, hv_right⟩, ?_⟩

 rintro ⟨k', ⟨j', hj'⟩⟩ ⟨hu', hv'⟩
 have hk_eq : k' = k := by
  by_contra hne
  have hcontra : ∀ (k₁ k₂ j₁ j₂ : ℕ), k₁ < k₂ → j₁ < 2 ^ k₁ → j₂ < 2 ^ k₂ →
    u ∈ dyadicLeft k₁ j₁ → v ∈ dyadicRight k₁ j₁ →
    u ∈ dyadicLeft k₂ j₂ → v ∈ dyadicRight k₂ j₂ → False := by
   intro k₁ k₂ j₁ j₂ hlt hj₁ hj₂ hu₁ hv₁ hu₂ hv₂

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
    ·have h1 : (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) = 1 := by
      have : (2 * j₂ + 2 : ℝ) = 2 * ((j₂ + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, hlast, pow_succ']; push_cast; field_simp
     rw [h1]; exact h2
    ·exact h2.le
   have hnum_le : (2 * M : ℝ) ≤ (2 * j₂ + 2 : ℝ) :=
    (div_le_div_iff_of_pos_right hpos2).mp (hle_v.trans hv_ub)
   have hM_le : 2 * M ≤ 2 * j₂ + 2 := by exact_mod_cast hnum_le
   have hM_eq : M = j₂ + 1 := by omega

   have hne_last : j₂ + 1 ≠ 2 ^ k₂ := by omega
   have hv_strict : v < (2 * j₂ + 2 : ℝ) / (2 : ℝ) ^ (k₂ + 1) := by
    have h2 := hv₂.2; rwa [if_neg hne_last] at h2
   have h2M : (2 * M : ℝ) = (2 * j₂ + 2 : ℝ) := by exact_mod_cast (show 2 * M = 2 * j₂ + 2 by omega)
   rw [h2M] at hle_v
   exact not_lt.mpr hle_v hv_strict
  rcases lt_or_gt_of_ne hne with hlt | hlt
  ·exact hcontra k' k j' j hlt hj' hj_lt hu' hv' ⟨hu_ge, hu_lt'⟩ hv_right
  ·exact hcontra k k' j j' hlt hj_lt hj' ⟨hu_ge, hu_lt'⟩ hv_right hu' hv'
 subst hk_eq
 have hj_eq : j' = j := by
  by_contra hne
  have hdisj := dyadicRight_pairwiseDisjoint k
   (Finset.mem_coe.mpr (Finset.mem_range.mpr hj'))
   (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt)) hne
  exact Set.disjoint_left.mp hdisj hv' hv_right
 congr 1; exact Fin.ext hj_eq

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
   simp only [Finset.range_zero, Finset.sum_empty, zero_rpow_of_pos hq_pos,
    lintegral_zero, zero_rpow_of_pos (by positivity : 0 < 1 / q), le_refl]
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
   (of_forall hg_nn) (of_forall (Icc_subset_Icc le_rfl hle))
 have hΦ0 : Φ 0 = 0 := by
  rw [hΦ_eq_iI 0 ⟨le_rfl, hT.le⟩, intervalIntegral.integral_same, zero_div]
 have hΦT : Φ T = 1 := by dsimp only [Φ]; rw [hM_eq, div_self hM.ne']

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
  ·exact le_csInf hSa_ne fun s hs => hs.1.1
  ·exact csInf_le hSa_bdd ⟨⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hab.trans hb⟩
 have hsb_mem : sb ∈ Icc 0 T := by
  constructor
  ·exact le_csInf hSb_ne fun s hs => hs.1.1
  ·exact csInf_le hSb_bdd ⟨⟨hT.le, le_rfl⟩, by rw [hΦT]; exact hb⟩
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
     (of_forall hg_nn)).symm
  _ = ENNReal.ofReal (M * (b - a)) := by rw [hdiff]

open Classical in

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
      (of_forall fun r => rpow_nonneg (hw_nn r) _),
     toReal_ofReal (integral_nonneg fun r => rpow_nonneg (hw_nn r) _)]
   exact hfn_eq ▸ htoReal
  exact h1.div_const M
 let Eset : ℕ → ℕ → Set ℝ := fun k j => {s ∈ Icc 0 T | Φ s ∈ dyadicLeft k j}
 have hEset_eq : ∀ k j, Eset k j = Icc 0 T ∩ Φ0 ⁻¹' dyadicLeft k j := fun k j => by
  ext s; simp only [Eset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  ·rintro ⟨hs, hΦ⟩; exact ⟨hs, hΦ_eq_on s hs ▸ hΦ⟩
  ·rintro ⟨hs, hΦ⟩; exact ⟨hs, (hΦ_eq_on s hs).symm ▸ hΦ⟩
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
    (setLIntegral_mono_ae' measurableSet_Icc (of_forall fun t ht =>
     ENNReal.rpow_le_rpow (hpt_le t ht) hq_pos.le))
    (by positivity)
  exact hmono.trans (lintegral_tsum_rpow_le (volume.restrict (Icc 0 T)) hFk_m hq_ge1)

 have hlevel : ∀ k : ℕ, (∫⁻ t in Icc 0 T, (Fk k t) ^ q) ^ (1 / q) ≤
   ENNReal.ofReal (A * M ^ (1 / p) * (2 : ℝ) ^ (-(1 / p))) *
    (ENNReal.ofReal ((2 : ℝ) ^ (-(1 / p - 1 / q)))) ^ k := by
  intro k
  have hFk_pow : ∀ t, (Fk k t) ^ q =
    ∑ j ∈ Finset.range (2 ^ k),
     if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0 := by
   intro t
   by_cases hex : ∃ j ∈ Finset.range (2 ^ k), Φ0 t ∈ dyadicRight k j
   ·rcases hex with ⟨j0, hj0, hmem0⟩
    have hsum1 : Fk k t = Op (Eset k j0) t := by
     dsimp only [Fk]
     rw [Finset.sum_eq_single j0]
     ·exact if_pos hmem0
     ·intro j hj hne
      have hdisj := dyadicRight_pairwiseDisjoint k
       (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj0) hne
      exact if_neg (fun h => Set.disjoint_left.mp hdisj h hmem0)
     ·intro h; exact False.elim (h hj0)
    have hsum2 : (∑ j ∈ Finset.range (2 ^ k),
      if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0) =
      (Op (Eset k j0) t) ^ q := by
     rw [Finset.sum_eq_single j0]
     ·exact if_pos hmem0
     ·intro j hj hne
      have hdisj := dyadicRight_pairwiseDisjoint k
       (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hj0) hne
      exact if_neg (fun h => Set.disjoint_left.mp hdisj h hmem0)
     ·intro h; exact False.elim (h hj0)
    rw [hsum1, hsum2]
   ·push Not at hex
    have h0 : Fk k t = 0 := Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
    have h0' : (∑ j ∈ Finset.range (2 ^ k),
      if Φ0 t ∈ dyadicRight k j then (Op (Eset k j) t) ^ q else 0) = 0 :=
     Finset.sum_eq_zero fun j hj => if_neg (hex j hj)
    rw [h0, h0', zero_rpow_of_pos hq_pos]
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
      rw [mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
       one_div_mul_eq_div, ofReal_rpow_of_nonneg hA.le hq_pos.le,
       ofReal_rpow_of_nonneg (by positivity) (by positivity),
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
  rw [ofReal_rpow_of_nonneg (by positivity) (by positivity),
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
   (of_forall fun s => rpow_nonneg (hw_nn s) _),
   ← hM_def, ofReal_rpow_of_nonneg hM_pos.le (by positivity)]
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

noncomputable def schrodMult (t : ℝ) (ξ : R3) : ℂ :=
 Complex.exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)

lemma norm_schrodMult (t : ℝ) (ξ : R3) : ‖schrodMult t ξ‖ = 1 := by
 unfold schrodMult
 exact Complex.norm_exp_ofReal_mul_I _

lemma measurable_schrodMult (t : ℝ) : Measurable (schrodMult t) := by
 unfold schrodMult
 exact Complex.continuous_exp.measurable.comp
  ((continuous_ofReal.measurable.comp
   ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).neg)).mul measurable_const)

lemma continuous_schrodMult (t : ℝ) : Continuous (schrodMult t) := by
 unfold schrodMult
 exact Complex.continuous_exp.comp
  ((continuous_ofReal.comp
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
 ·exact (measurable_schrodMult t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
 ·exact of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul]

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
  refine eLpNorm_congr_norm_ae (of_forall fun ξ => ?_)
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

noncomputable def schrodFun (t : ℝ) (f : R3 → ℂ) : R3 → ℂ :=
 if h : MemLp f 2 volume then (schrodL2 t (h.toLp f) : R3 → ℂ) else 0

lemma schrodFun_of_memLp (t : ℝ) {f : R3 → ℂ} (hf : MemLp f 2 volume) :
  schrodFun t f = (schrodL2 t (hf.toLp f) : R3 → ℂ) := by
 simp [schrodFun, hf]

lemma aestronglyMeasurable_schrodFun (t : ℝ) (f : R3 → ℂ) :
  AEStronglyMeasurable (schrodFun t f) volume := by
 by_cases h : MemLp f 2 volume
 ·rw [schrodFun_of_memLp t h]; exact Lp.aestronglyMeasurable _
 ·simp [schrodFun, h]; exact aestronglyMeasurable_zero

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
   rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    rpow_two]
  have hfin : eLpNorm (g : R3 → ℂ) 2 volume ≠ ⊤ := Lp.eLpNorm_ne_top g
  rw [he, ENNReal.ofReal_pow toReal_nonneg, ofReal_toReal hfin,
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

lemma norm_fourierChar_coe (r : ℝ) : ‖(fourierChar r : ℂ)‖ = 1 :=
 mem_sphere_zero_iff_norm.mp (fourierChar r).2

lemma fourierL2_eq_ae_fourier {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f := by
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ x, ‖f x‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ x, fourierChar (-⟪x, ξ⟫_ℝ) • f x‖
    ≤ ∫ x, ‖fourierChar (-⟪x, ξ⟫_ℝ) • f x‖ := norm_integral_le_integral_norm _
   _ = ∫ x, ‖f x‖ := by
     refine integral_congr_ae (of_forall fun x => ?_)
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
    ∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ) := fun x => by
   rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
   rw [← integral_conj]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [real_inner_comm x ξ, mul_comm, map_ofNat]
  simp_rw [hconj_finv]
  have hprod_int : Integrable (uncurry fun x ξ : R3 =>
    (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun x ξ : R3 =>
     (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar (-⟪p.1, p.2⟫_ℝ) • (g p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.neg)).smul
      (continuous_ofReal.comp (hg_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun x ξ : R3 => ‖f x‖ * ‖(g ξ : ℂ)‖) (volume.prod volume) :=
    hf1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨x, ξ⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
  have hfub : ∫ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
    ∫ ξ, (g ξ : ℂ) * 𝓕 f ξ := by
   have hpull : ∀ x, (∫ ξ, fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x =
     ∫ ξ, (fourierChar (-⟪x, ξ⟫_ℝ) • (g ξ : ℂ)) * f x :=
    fun x => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun ξ => ?_)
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
  refine h1.congr (of_forall fun ξ => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun ξ => g ξ • 𝓕 f ξ) volume := by
  refine (ψ.integrable.norm.const_mul (∫ x, ‖f x‖)).mono' ?_ ?_
  ·exact (hg_smth.continuous.smul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (abs_nonneg _)
 have hsub_eq : ∫ ξ, g ξ • (((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ - 𝓕 f ξ) =
   (∫ ξ, g ξ • ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) ξ) -
   ∫ ξ, g ξ • 𝓕 f ξ := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

lemma fourierInvL2_eq_ae_fourierInv {g : R3 → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
  (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
 have hFg_cont : Continuous (𝓕⁻ g) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂.neg hg1
 have hFg_bdd : ∀ x, ‖𝓕⁻ g x‖ ≤ ∫ ξ, ‖g ξ‖ := fun x => by
  rw [Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (of_forall fun ξ => ?_)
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
    ∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ) := fun ξ => by
   rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← integral_conj]
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [Circle.smul_def, smul_eq_mul, map_mul, hψ_real]
   congr 1
   rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
   congr 1; simp [mul_comm, map_ofNat]
  simp_rw [hconj_f]
  have hprod_int : Integrable (uncurry fun ξ x : R3 =>
    (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
   have hm : AEStronglyMeasurable (uncurry fun ξ x : R3 =>
     (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 => fourierChar ⟪p.2, p.1⟫_ℝ • (h p.2 : ℂ)) :=
     (continuous_fourierChar.comp (continuous_inner.comp (continuous_snd.prodMk continuous_fst))).smul
      (continuous_ofReal.comp (hh_smth.continuous.comp continuous_snd))
    exact hc1.aestronglyMeasurable.mul (hg1.aestronglyMeasurable.comp_fst)
   have hdom : Integrable (uncurry fun ξ x : R3 => ‖g ξ‖ * ‖(h x : ℂ)‖) (volume.prod volume) :=
    hg1.norm.mul_prod (ψ.integrable.norm)
   refine hdom.mono' hm (of_forall fun ⟨ξ, x⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe, mul_comm]
  have hfub : ∫ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
    ∫ x, (h x : ℂ) * 𝓕⁻ g x := by
   have hpull : ∀ ξ, (∫ x, fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ =
     ∫ x, (fourierChar ⟪x, ξ⟫_ℝ • (h x : ℂ)) * g ξ :=
    fun ξ => (integral_mul_const _ _).symm
   simp_rw [hpull]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun x => ?_)
   dsimp only
   rw [Real.fourierInv_eq, ← integral_const_mul]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul, real_inner_comm ξ x]; ring
  rw [hfub]
  refine integral_congr_ae (of_forall fun x => ?_)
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
  refine h1.congr (of_forall fun x => ?_)
  dsimp only; rw [hψ_apply, Complex.real_smul]
 have hint2 : Integrable (fun x => h x • 𝓕⁻ g x) volume := by
  refine (ψ.integrable.norm.const_mul (∫ ξ, ‖g ξ‖)).mono' ?_ ?_
  ·exact (hh_smth.continuous.smul hFg_cont).aestronglyMeasurable
  ·exact of_forall fun x => by
    rw [norm_smul, norm_eq_abs, hψ_apply, norm_real, norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFg_bdd x) (abs_nonneg _)
 have hsub_eq : ∫ x, h x • ((((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x - 𝓕⁻ g x) =
   (∫ x, h x • (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) : L2R3) : R3 → ℂ) x) -
   ∫ x, h x • 𝓕⁻ g x := by
  simp_rw [smul_sub]
  exact integral_sub hint1 hint2
 rw [hsub_eq, ← hinner_lhs, hinner_eq, sub_self]

lemma schrodFun_dispersive_L1_Linf {t : ℝ} (ht : t ≠ 0) {f : R3 → ℂ}
  (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
  ∀ᵐ x, ‖schrodFun t f x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by

 have hFf_eq : ((Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f) : L2R3) : R3 → ℂ) =ᵐ[volume] 𝓕 f :=
  fourierL2_eq_ae_fourier hf1 hf2
 have hFf_L2 : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq hFf_eq
 have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
  continuous_fourierChar (innerSL ℝ).continuous₂ hf1
 have hFf_bdd : ∀ ξ, ‖𝓕 f ξ‖ ≤ ∫ y, ‖f y‖ := fun ξ => by
  rw [Real.fourier_eq]
  calc ‖∫ y, fourierChar (-⟪y, ξ⟫_ℝ) • f y‖
    ≤ ∫ y, ‖fourierChar (-⟪y, ξ⟫_ℝ) • f y‖ := norm_integral_le_integral_norm _
   _ = ∫ y, ‖f y‖ := by
     refine integral_congr_ae (of_forall fun y => ?_)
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
   rw [norm_real, norm_of_nonneg (by positivity)]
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
  Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (continuous_norm.pow 2)))
 let g : ℕ → R3 → ℂ := fun n ξ => m n ξ * 𝓕 f ξ
 have hg1 : ∀ n, Integrable (g n) volume := fun n => by
  refine ((hm_int n).norm.const_mul (∫ y, ‖f y‖)).mono' ?_ ?_
  ·exact ((hm_cont n).mul hFf_cont).aestronglyMeasurable
  ·exact of_forall fun ξ => by
    dsimp only [g]
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hFf_bdd ξ) (norm_nonneg _)
 have hg2 : ∀ n, MemLp (g n) 2 volume := fun n => by
  refine hFf_L2.mono ((hm_cont n).mul hFf_cont).aestronglyMeasurable (of_forall fun ξ => ?_)
  dsimp only [g]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm_norm_le n ξ)

 have hpoint_bdd : ∀ n x, ‖𝓕⁻ (g n) x‖ ≤ (4 * π * |t|) ^ (-(3 / 2 : ℝ)) * ∫ y, ‖f y‖ := by
  intro n x
  have hprod_int : Integrable (uncurry fun ξ y : R3 =>
    fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
   have hm_meas : AEStronglyMeasurable (uncurry fun ξ y : R3 =>
     fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) (volume.prod volume) := by
    have hc1 : Continuous (fun p : R3 × R3 =>
      fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) := by
     have hc_f1 : Continuous (fun p : R3 × R3 => fourierChar ⟪x, p.1⟫_ℝ) :=
      continuous_fourierChar.comp (continuous_const.inner continuous_fst)
     have hc_f2 : Continuous (fun p : R3 × R3 => (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ)) :=
      continuous_subtype_val.comp
       (continuous_fourierChar.comp ((continuous_snd.inner continuous_fst).neg))
     exact hc_f1.smul (((hm_cont n).comp continuous_fst).mul hc_f2)
    have heq : (uncurry fun ξ y : R3 =>
      fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y))) =
      fun p : R3 × R3 => (fourierChar ⟪x, p.1⟫_ℝ • (m n p.1 * (fourierChar (-⟪p.2, p.1⟫_ℝ) : ℂ))) * f p.2 := by
     ext ⟨ξ, y⟩; simp [uncurry, Circle.smul_def, mul_assoc]
    rw [heq]
    exact hc1.aestronglyMeasurable.mul (hf1.aestronglyMeasurable.comp_snd)
   have hdom : Integrable (uncurry fun ξ y : R3 => ‖m n ξ‖ * ‖f y‖) (volume.prod volume) :=
    (hm_int n).norm.mul_prod hf1.norm
   refine hdom.mono' hm_meas (of_forall fun ⟨ξ, y⟩ => ?_)
   simp [uncurry, Circle.smul_def, norm_fourierChar_coe]
  have hfinv_eq : 𝓕⁻ (g n) x = ∫ y, 𝓕 (m n) (y - x) * f y := by
   rw [Real.fourierInv_eq]
   have hinner : ∀ ξ, fourierChar ⟪ξ, x⟫_ℝ • g n ξ =
     ∫ y, fourierChar ⟪x, ξ⟫_ℝ • (m n ξ * (fourierChar (-⟪y, ξ⟫_ℝ) • f y)) := fun ξ => by
    dsimp only [g]
    rw [real_inner_comm ξ x, Real.fourier_eq, Circle.smul_def, smul_eq_mul,
     ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (of_forall fun y => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
   simp_rw [hinner]
   rw [integral_integral_swap hprod_int]
   refine integral_congr_ae (of_forall fun y => ?_)
   dsimp only
   rw [Real.fourier_eq, ← integral_mul_const]
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp only [Circle.smul_def, smul_eq_mul]
   have hchar : (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) =
     (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) := by
    rw [Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_add]
    congr 1
    rw [inner_sub_right, real_inner_comm ξ y, real_inner_comm ξ x]
    push_cast; ring
   calc (fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (m n ξ * ((fourierChar (-⟪y, ξ⟫_ℝ) : ℂ) * f y))
     = ((fourierChar ⟪x, ξ⟫_ℝ : ℂ) * (fourierChar (-⟪y, ξ⟫_ℝ) : ℂ)) * m n ξ * f y := by ring
    _ = (fourierChar (-⟪ξ, y - x⟫_ℝ) : ℂ) * m n ξ * f y := by rw [hchar]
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
    rw [hnorm_cpow, norm_div, norm_real, norm_of_nonneg pi_pos.le]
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
     refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
      (hf1.norm.const_mul _) (of_forall fun y => ?_)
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
     rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      rpow_two]
    rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
   rw [hsq_eq]
   have hint_sq : Integrable (fun ξ => ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) volume :=
    hmem_sub.norm.integrable_sq
   rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (of_forall fun _ => sq_nonneg _),
    toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hsq_tendsto : Tendsto (fun n : ℕ => ∫ ξ, ‖(m n ξ - schrodMult t ξ) * 𝓕 f ξ‖ ^ 2) atTop (𝓝 0) := by
   have hdom : Integrable (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) volume := hFf_L2.norm.integrable_sq.const_mul 4
   have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
   rw [h0]
   refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖𝓕 f ξ‖ ^ 2) ?_ hdom ?_ ?_
   ·intro n
    exact (((hm_cont n).sub (continuous_schrodMult t)).mul hFf_cont).norm.pow 2 |>.aestronglyMeasurable
   ·intro n
    exact of_forall fun ξ => by
     rw [norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
     have hle : ‖m n ξ - schrodMult t ξ‖ ≤ 2 := by
      calc ‖m n ξ - schrodMult t ξ‖ ≤ ‖m n ξ‖ + ‖schrodMult t ξ‖ := norm_sub_le _ _
       _ ≤ 1 + 1 := add_le_add (hm_norm_le n ξ) (norm_schrodMult t ξ).le
       _ = 2 := by norm_num
     have hsq : ‖m n ξ - schrodMult t ξ‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (m n ξ - schrodMult t ξ)]
     exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
   ·refine of_forall fun ξ => ?_
    have hm_lim : Tendsto (fun n : ℕ => m n ξ) atTop (𝓝 (schrodMult t ξ)) := by
     have hexp_lim : Tendsto (fun n : ℕ => -(b n) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop
       (𝓝 ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I)) := by
      have h1n : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
       tendsto_one_div_add_atTop_nhds_zero_nat
      have h1n_c : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
       (continuous_ofReal.tendsto 0).comp h1n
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
  rw [Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top _)]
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
   rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
  have hsq : ‖schrodMultL2 t g - schrodMultL2 t₀ g‖ ^ 2 =
    (∫⁻ ξ, ENNReal.ofReal (‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)).toReal := by
   rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
   norm_num
  rw [hsq, ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
   (of_forall fun _ => sq_nonneg _),
   toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
 have hsq_lim : Tendsto (fun t : ℝ => ∫ ξ, ‖(schrodMult t ξ - schrodMult t₀ ξ) * (g : R3 → ℂ) ξ‖ ^ 2)
   (𝓝 t₀) (𝓝 0) := by
  have hdom : Integrable (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2) volume :=
   (Lp.memLp g).norm.integrable_sq.const_mul 4
  have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => 4 * ‖(g : R3 → ℂ) ξ‖ ^ 2)
   ?_ ?_ hdom ?_
  ·exact of_forall fun t =>
    (((continuous_schrodMult t).sub (continuous_schrodMult t₀)).aestronglyMeasurable.mul
     (Lp.aestronglyMeasurable g)).norm.pow 2
  ·exact of_forall fun t => of_forall fun ξ => by
    rw [norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hle : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ 2 := by
     calc ‖schrodMult t ξ - schrodMult t₀ ξ‖ ≤ ‖schrodMult t ξ‖ + ‖schrodMult t₀ ξ‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_schrodMult, norm_schrodMult]; norm_num
    have hsq : ‖schrodMult t ξ - schrodMult t₀ ξ‖ ^ 2 ≤ 4 := by
     nlinarith [norm_nonneg (schrodMult t ξ - schrodMult t₀ ξ)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  ·refine of_forall fun ξ => ?_
   have hc : Continuous (fun t : ℝ => schrodMult t ξ) := by
    unfold schrodMult
    exact Complex.continuous_exp.comp
     ((continuous_ofReal.comp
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
 ·refine stronglyMeasurable_of_tendsto atTop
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
 ·filter_upwards [ht.ae_eq_mk, hF.ae_eq_mk] with x h1 h2
  rw [h1, h2]

lemma aestronglyMeasurable_schrodL2_neg {F : ℝ → L2R3} {μ : Measure ℝ}
  (hF : AEStronglyMeasurable F μ) :
  AEStronglyMeasurable (fun s => schrodL2 (-s) (F s)) μ :=
 aestronglyMeasurable_schrodL2_comp continuous_neg.aestronglyMeasurable hF

lemma integrableOn_schrodL2_neg {F : ℝ → L2R3} {E : Set ℝ}
  (hF : IntegrableOn F E volume) :
  IntegrableOn (fun s => schrodL2 (-s) (F s)) E volume :=
 hF.norm.mono' (aestronglyMeasurable_schrodL2_neg hF.aestronglyMeasurable)
  (of_forall fun s => by rw [(schrodL2 (-s)).norm_map])

noncomputable def L2LrPow (r : ℝ) (v : L2R3) : ℝ≥0∞ :=
 ∫⁻ x, ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r)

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
 unfold L2LrNorm; rw [L2LrPow_zero hr, zero_rpow_of_pos (by positivity)]

lemma L2LrPow_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrPow r v = 0 ↔ v = 0 := by
 constructor
 ·intro h0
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
 ·intro h0; rw [h0, L2LrPow_zero hr]

lemma L2LrNorm_eq_zero_iff {r : ℝ} (hr : 0 < r) (v : L2R3) : L2LrNorm r v = 0 ↔ v = 0 := by
 unfold L2LrNorm
 rw [ENNReal.rpow_eq_zero_iff]
 constructor
 ·rintro (⟨h0, _⟩ | ⟨_, hneg⟩)
  ·exact (L2LrPow_eq_zero_iff hr v).mp h0
  ·linarith [show (0 : ℝ) < 1 / r by positivity]
 ·intro h0; left; exact ⟨(L2LrPow_eq_zero_iff hr v).mpr h0, by positivity⟩

lemma L2LrNorm_smul {r : ℝ} (hr : 0 < r) (c : ℂ) (v : L2R3) :
  L2LrNorm r (c • v) = ENNReal.ofReal ‖c‖ * L2LrNorm r v := by
 unfold L2LrNorm
 rw [L2LrPow_eq_of_ae_eq (Lp.coeFn_smul c v)]
 have h1 : ∀ x, ENNReal.ofReal (‖(c • (v : R3 → ℂ)) x‖ ^ r) =
   ENNReal.ofReal (‖c‖ ^ r) * ENNReal.ofReal (‖(v : R3 → ℂ) x‖ ^ r) := fun x => by
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _),
   ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
 simp_rw [h1]
 rw [lintegral_const_mul' _ _ ofReal_ne_top,
  mul_rpow_of_nonneg _ _ (by positivity),
  ofReal_rpow_of_nonneg (rpow_nonneg (norm_nonneg _) _) (by positivity),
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
   ofReal_rpow_of_nonneg (by positivity) hr_pos.le]
  exact ofReal_le_ofReal (rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr_pos.le)
 have h2 := ENNReal.lintegral_Lp_add_le
  ((Lp.aestronglyMeasurable v₁).norm.aemeasurable.ennreal_ofReal)
  ((Lp.aestronglyMeasurable v₂).norm.aemeasurable.ennreal_ofReal) hr
 have hrewrite : ∀ v : L2R3,
   (∫⁻ x, (ENNReal.ofReal ‖(v : R3 → ℂ) x‖) ^ r) ^ (1 / r) = L2LrNorm r v := fun v => by
  unfold L2LrNorm L2LrPow
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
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

lemma L2LrPow_le_liminf {r : ℝ} (hr : 0 < r) {v : ℕ → L2R3} {w : L2R3}
  (hlim : Tendsto v atTop (𝓝 w)) :
  L2LrPow r w ≤ atTop.liminf (fun n => L2LrPow r (v n)) := by
 by_cases htop : atTop.liminf (fun n => L2LrPow r (v n)) = ⊤
 ·rw [htop]; exact le_top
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
  rw [Lp.norm_def, ofReal_toReal (Lp.eLpNorm_ne_top _)]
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
 exact (L2LrPow_le_liminf hr hlim).trans (Filter.liminf_le_of_frequently_le' (of_forall hv).frequently)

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
 ·rw [htop, ENNReal.mul_top]
  ·exact le_top
  ·apply ne_of_gt; rw [ofReal_pos]
   have h1 : 0 < 4 * r * 2 ^ (r - 2) / (r - 2) := by positivity
   have h2 : 0 < (4 * π) ^ (-(3 / 2 : ℝ) * (r - 2)) := rpow_pos_of_pos (by positivity) _
   have h3 : 0 < |t| ^ (-(3 / 2 : ℝ) * (1 - 2 / r)) := rpow_pos_of_pos (abs_pos.mpr ht) _
   positivity
 have hpow_ne_top : L2LrPow r' v ≠ ⊤ := by
  intro h
  apply htop
  unfold L2LrNorm; rw [h, top_rpow_of_pos (by positivity)]
 have hf_int : Integrable (fun x => ‖(v : R3 → ℂ) x‖ ^ r') volume := by
  refine ⟨(((Lp.aestronglyMeasurable v).norm.aemeasurable).pow_const r').aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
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
   (of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
   ofReal_rpow_of_nonneg hint_nn (by positivity)]
 rw [hL2LrNorm_v]
 unfold L2LrNorm
 refine (ENNReal.rpow_le_rpow hpow (by positivity)).trans_eq ?_
 rw [ofReal_rpow_of_nonneg (by positivity) (by positivity),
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
 ·rw [htop, ENNReal.mul_top (ofReal_pos.mpr hC_pos).ne']; exact le_top
 have hpow_ne_top : ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' ≠ ⊤ := by
  intro h; apply htop; rw [h, top_rpow_of_pos (by positivity)]

 let F₀ : ℝ → L2R3 := hF_int.aestronglyMeasurable.mk F
 have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hF₀_ae : F =ᵐ[volume.restrict E] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
 let w : ℝ → ℝ := fun s => if s ∈ E then (L2LrNorm r' (F₀ s)).toReal else 0
 have hw_m : Measurable w :=
  ((measurable_L2LrNorm_comp hr'_pos hF₀_sm).ennreal_toReal).ite hE measurable_const
 have hw_nn : ∀ s, 0 ≤ w s := fun s => by dsimp only [w]; split_ifs <;> [exact toReal_nonneg; exact le_rfl]
 have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict E, L2LrNorm r' (F₀ s) ≠ ⊤ := by
  have hfin : ∫⁻ s in E, (L2LrNorm r' (F₀ s)) ^ q' < ⊤ := by
   have heq : ∫⁻ s in E, (L2LrNorm r' (F₀ s)) ^ q' = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF₀_ae] with s hs; rw [hs]
   rw [heq]; exact hpow_ne_top.lt_top
  have hae := ae_lt_top ((measurable_L2LrNorm_comp hr'_pos hF₀_sm).pow_const q') hfin.ne
  filter_upwards [hae] with s hs htop_s
  rw [htop_s, top_rpow_of_pos hq'_pos] at hs
  exact lt_irrefl ⊤ hs
 have hw_eq_ae : ∀ᵐ s ∂volume.restrict E, ENNReal.ofReal (w s) = L2LrNorm r' (F s) := by
  filter_upwards [ae_restrict_mem hE, hF₀_ae, hL2_ae_ne_top] with s hs hFs hne
  dsimp only [w]; rw [if_pos hs, hFs, ofReal_toReal hne]
 have hw_int : Integrable (fun s => (w s) ^ q') volume := by
  have hm : AEStronglyMeasurable (fun s => (w s) ^ q') volume := (hw_m.pow_const q').aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  have hind : ∀ s, ENNReal.ofReal ((w s) ^ q') = E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := fun s => by
   by_cases hs : s ∈ E
   ·rw [Set.indicator_of_mem hs]
   ·rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
  have hcongr_ind : (∫⁻ s, ENNReal.ofReal ((w s) ^ q')) =
    ∫⁻ s, E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := lintegral_congr hind
  rw [hcongr_ind, lintegral_indicator hE]
  have hcongr : ∫⁻ s in E, ENNReal.ofReal ((w s) ^ q') = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
   refine lintegral_congr_ae ?_
   filter_upwards [hw_eq_ae] with s hs
   rw [← ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le, hs]
  rw [hcongr]
  exact hpow_ne_top.lt_top
 have hw_int_eq : ENNReal.ofReal (∫ s, (w s) ^ q') = ∫⁻ s in E, (L2LrNorm r' (F s)) ^ q' := by
  rw [ofReal_integral_eq_lintegral_ofReal hw_int (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  have hind : ∀ s, ENNReal.ofReal ((w s) ^ q') = E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := fun s => by
   by_cases hs : s ∈ E
   ·rw [Set.indicator_of_mem hs]
   ·rw [Set.indicator_of_notMem hs]; dsimp only [w]; rw [if_neg hs, Real.zero_rpow hq'_pos.ne', ENNReal.ofReal_zero]
  have hcongr_ind : (∫⁻ s, ENNReal.ofReal ((w s) ^ q')) =
    ∫⁻ s, E.indicator (fun s => ENNReal.ofReal ((w s) ^ q')) s := lintegral_congr hind
  rw [hcongr_ind, lintegral_indicator hE]
  refine lintegral_congr_ae ?_
  filter_upwards [hw_eq_ae] with s hs
  rw [← ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le, hs]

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
  refine integral_congr_ae (of_forall fun s => ?_)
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
     (uncurry fun t s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖)
     ((volume.restrict E).prod (volume.restrict E)) :=
    (harg1.inner harg2).norm
   exact hjoint.integral_prod_right'
  refine hdom.mono' hm_inner (of_forall fun t => ?_)
  rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_mul_const]
  refine integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
   (hF_int.norm.mul_const _) (of_forall fun s => ?_)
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
   refine integral_congr_ae (of_forall fun s => ?_)
   dsimp only
   rw [← inner_schrodL2 t, schrodL2_comp, show t + -s = t - s by ring]
  rw [h1]
  exact h2.trans (integral_mono_of_nonneg (of_forall fun _ => norm_nonneg _)
   hint_t_inner (of_forall h3))

 have hofReal_sq : ENNReal.ofReal (‖I‖ ^ 2) ≤
   ∫⁻ t in E, ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ := by
  have hstep1 : ENNReal.ofReal (‖I‖ ^ 2) ≤
    ENNReal.ofReal (∫ t in E, ∫ s in E, ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) :=
   ofReal_le_ofReal hnorm_sq_le
  refine hstep1.trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hint_t_inner (of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)]
  refine lintegral_mono fun t => ?_
  have hint_s : IntegrableOn (fun s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) E volume := by
   have hdom : IntegrableOn (fun s => ‖F s‖ * ‖F t‖) E volume := hF_int.norm.mul_const _
   have hm_s : AEStronglyMeasurable (fun s => ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖) (volume.restrict E) := by
    have h1 : AEStronglyMeasurable (fun s => schrodL2 (t - s) (F s)) (volume.restrict E) :=
     aestronglyMeasurable_schrodL2_comp
      (continuous_const.sub continuous_id).aestronglyMeasurable hF_int.aestronglyMeasurable
    exact (h1.inner aestronglyMeasurable_const).norm
   refine hdom.mono' hm_s (of_forall fun s => ?_)
   rw [norm_of_nonneg (norm_nonneg _)]
   calc ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
     ≤ ‖schrodL2 (t - s) (F s)‖ * ‖F t‖ := norm_inner_le_norm _ _
    _ = ‖F s‖ * ‖F t‖ := by rw [(schrodL2 (t - s)).norm_map]
  rw [ofReal_integral_eq_lintegral_ofReal hint_s (of_forall fun _ => norm_nonneg _)]

 have hinner_pt : ∀ t s : ℝ, t - s ≠ 0 →
   ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
    ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) *
     L2LrNorm r' (F s) * L2LrNorm r' (F t) := fun t s hts => by
  have hL2 : ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖ ≤
    ∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖ := by
   rw [L2.inner_def]
   refine (norm_integral_le_integral_norm _).trans_eq ?_
   refine integral_congr_ae (of_forall fun x => ?_)
   simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
  have hint_prod : Integrable (fun x => ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) volume :=
   (Lp.memLp _).norm.integrable_mul (Lp.memLp _).norm
  have hhol : ENNReal.ofReal (∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) ≤
    L2LrNorm r (schrodL2 (t - s) (F s)) * L2LrNorm r' (F t) := by
   rw [ofReal_integral_eq_lintegral_ofReal hint_prod
    (of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
   have heq : (fun x => ENNReal.ofReal (‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖)) =
     fun x => ENNReal.ofReal ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ENNReal.ofReal ‖(F t : R3 → ℂ) x‖ := by
    ext x; exact ENNReal.ofReal_mul (norm_nonneg _)
   rw [heq]
   have hhl := lintegral_mul_le_Lp_mul_Lq volume hconj_r
    ((Lp.aestronglyMeasurable (schrodL2 (t - s) (F s))).norm.aemeasurable.ennreal_ofReal)
    ((Lp.aestronglyMeasurable (F t)).norm.aemeasurable.ennreal_ofReal)
   refine hhl.trans_eq ?_
   congr 1
   ·unfold L2LrNorm L2LrPow; congr 1
    refine lintegral_congr fun x => ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le
   ·unfold L2LrNorm L2LrPow; congr 1
    refine lintegral_congr fun x => ofReal_rpow_of_nonneg (norm_nonneg _) hr'_pos.le
  have hdisp := L2LrNorm_schrodL2_dispersive hts hr (F s)
  rw [hadm_exp] at hdisp
  have hdisp' : L2LrNorm r (schrodL2 (t - s) (F s)) ≤
    ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) * L2LrNorm r' (F s) := by
   refine hdisp.trans_eq ?_
   rw [ENNReal.ofReal_mul hC_disp_pos.le]
  calc ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
    ≤ ENNReal.ofReal (∫ x, ‖(schrodL2 (t - s) (F s) : R3 → ℂ) x‖ * ‖(F t : R3 → ℂ) x‖) :=
     ofReal_le_ofReal hL2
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
   calc
    ∫⁻ s in E, ENNReal.ofReal ‖inner ℂ (schrodL2 (t - s) (F s)) (F t)‖
     ≤ ∫⁻ s in E, ENNReal.ofReal C_disp * ENNReal.ofReal (|t - s| ^ (-(2 / q))) *
       ENNReal.ofReal (w s) * ENNReal.ofReal (w t) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hne_ae, hw_eq_ae] with s hts hs_eq
      rw [hs_eq, ht_eq]
      exact hinner_pt t s hts
    _ = ENNReal.ofReal C_disp * ENNReal.ofReal (w t) *
       ∫⁻ s in E, ENNReal.ofReal (|t - s| ^ (-(2 / q))) * ENNReal.ofReal (w s) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ofReal_ne_top ofReal_ne_top)]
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
     lintegral_const_mul' _ _ ofReal_ne_top
   _ ≤ ENNReal.ofReal C_disp * ∫⁻ t, ENNReal.ofReal (w t) *
      riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t :=
     mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
 have hholder_t : ∫⁻ t, ENNReal.ofReal (w t) * riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t ≤
   (∫⁻ t, (ENNReal.ofReal (w t)) ^ q') ^ (1 / q') *
   (∫⁻ t, (riesz1D (2 / q) (fun s => ENNReal.ofReal (w s)) t) ^ q) ^ (1 / q) :=
  lintegral_mul_le_Lp_mul_Lq volume hconj_q
   (ENNReal.measurable_ofReal.comp hw_m).aemeasurable
   (measurable_riesz1D (2 / q) (ENNReal.measurable_ofReal.comp hw_m)).aemeasurable
 have hhls := hC_hls w hw_m hw_nn hw_int
 have hW_int : ∫⁻ t, (ENNReal.ofReal (w t)) ^ q' = ENNReal.ofReal (∫ s, (w s) ^ q') := by
  rw [ofReal_integral_eq_lintegral_ofReal hw_int (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  refine lintegral_congr fun s => ofReal_rpow_of_nonneg (hw_nn s) hq'_pos.le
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
     rw [ofReal_rpow_of_nonneg hA_nn (by positivity),
      ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ofReal_rpow_of_nonneg hA_nn (by positivity),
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
      ·rw [hA0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
      ·have hA_pos : 0 < ∫ s, (w s) ^ q' := lt_of_le_of_ne hA_nn (Ne.symm hA0)
       rw [← rpow_add hA_pos]; congr 1; ring
     calc C_disp * ((∫ s, (w s) ^ q') ^ (1 / q') * (C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (1 / q')))
       = C_disp * C_hls ^ (1 / q) * ((∫ s, (w s) ^ q') ^ (1 / q') * (∫ s, (w s) ^ q') ^ (1 / q')) := by ring
      _ = C_disp * C_hls ^ (1 / q) * (∫ s, (w s) ^ q') ^ (2 / q') := by rw [hadd]

 have hsqrt_le := ENNReal.rpow_le_rpow hI_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 2)
 have hlhs : (ENNReal.ofReal (‖I‖ ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖I‖ := by
  rw [ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
   ← rpow_natCast ‖I‖ 2, ← rpow_mul (norm_nonneg _)]
  norm_num
 have hrhs : (ENNReal.ofReal (C_disp * C_hls ^ (1 / q)) *
    (ENNReal.ofReal (∫ s, (w s) ^ q')) ^ (2 / q')) ^ (1 / 2 : ℝ) =
   ENNReal.ofReal C * (∫⁻ s in E, (L2LrNorm r' (F s)) ^ q') ^ (1 / q') := by
  rw [mul_rpow_of_nonneg _ _ (by norm_num),
   ofReal_rpow_of_nonneg (by positivity) (by norm_num),
   ← Real.sqrt_eq_rpow, ← hC_def,
   ← ENNReal.rpow_mul, show 2 / q' * (1 / 2) = 1 / q' by ring, hw_int_eq]
 rw [hlhs, hrhs] at hsqrt_le
 exact hsqrt_le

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
   ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ • (schrodMult t ξ * (Fψ : R3 → ℂ) ξ)
  have hU_ae : ∀ t : ℝ, (schrodL2 t f : R3 → ℂ) =ᵐ[volume] U t := fun t => by
   have h1 : schrodL2 t f =
     (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Fψ.toLp 2 volume)) := by
    show (Lp.fourierTransformₗᵢ R3 ℂ).symm (schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ f)) = _
    congr 2
    exact SchwartzMap.toLp_fourier_eq ψ
   have hg1 : Integrable (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) volume := by
    refine Fψ.integrable.norm.mono'
     ((measurable_schrodMult t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
     (of_forall fun ξ => ?_)
    rw [norm_mul, norm_schrodMult, one_mul]
   have hg2 : MemLp (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
    refine (Fψ.memLp 2 volume).mono
     ((measurable_schrodMult t).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
     (of_forall fun ξ => ?_)
    rw [norm_mul, norm_schrodMult, one_mul]
   have heq_lp : schrodMultL2 t (Fψ.toLp 2 volume) = hg2.toLp (fun ξ => schrodMult t ξ * (Fψ : R3 → ℂ) ξ) := by
    apply Lp.ext
    filter_upwards [schrodMultL2_coeFn t (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
     hg2.coeFn_toLp] with ξ ha hb hc
    rw [ha, hb, hc]
   rw [h1, heq_lp]
   refine (fourierInvL2_eq_ae_fourierInv hg1 hg2).trans (of_forall fun x => ?_)
   exact Real.fourierInv_eq _ _
  have hU_bdd : ∀ t x, ‖U t x‖ ≤ ∫ ξ, ‖(Fψ : R3 → ℂ) ξ‖ := fun t x => by
   dsimp only [U]
   refine (norm_integral_le_integral_norm _).trans_eq ?_
   refine integral_congr_ae (of_forall fun ξ => ?_)
   simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
  have hU_cont : Continuous (uncurry U) := by
   have hdom : Integrable (fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) volume := Fψ.integrable.norm
   refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ hdom ?_
   ·intro ⟨t, x⟩
    have hc : Continuous (fun ξ => fourierChar ⟪ξ, x⟫_ℝ • (schrodMult t ξ * (Fψ : R3 → ℂ) ξ)) :=
     (continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
      ((continuous_schrodMult t).mul Fψ.continuous)
    exact hc.aestronglyMeasurable
   ·intro ⟨t, x⟩
    exact of_forall fun ξ => by
     simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
   ·refine of_forall fun ξ => ?_
    have hc_mult : Continuous (fun t : ℝ => schrodMult t ξ) := by
     unfold schrodMult
     exact Complex.continuous_exp.comp
      ((continuous_ofReal.comp
       (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
    exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
     ((hc_mult.comp continuous_fst).mul continuous_const)
  have hU_cont_x : ∀ t : ℝ, Continuous (U t) := fun t => by
   have hc : Continuous (fun x : R3 => uncurry U (t, x)) :=
    hU_cont.comp (continuous_const.prodMk continuous_id)
   exact hc
  have hU_cont_t : ∀ x : R3, Continuous (fun t => U t x) := fun x => by
   have hc : Continuous (fun t : ℝ => uncurry U (t, x)) :=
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
   ·have hm : Measurable (fun x : R3 => ‖uN N t x‖ ^ r) :=
     (((hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const).norm).pow_const r
    exact hm.aestronglyMeasurable
   ·exact of_forall fun x => by
     rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
     dsimp only [uN]
     split_ifs with hx
     ·rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
     ·simp [Real.zero_rpow hr_pos.ne']
  have hMN_cont : ∀ N : ℕ, Continuous (MN N) := fun N => by
   refine continuous_of_dominated (bound := fun x => B0 ^ r * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
    ?_ ?_ ((hball_int N).const_mul (B0 ^ r)) ?_
   ·intro t
    exact (huN_int_r N t).aestronglyMeasurable
   ·intro t
    exact of_forall fun x => by
     rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
     dsimp only [uN]
     split_ifs with hx
     ·rw [mul_one]; exact rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr_pos.le
     ·simp [Real.zero_rpow hr_pos.ne']
   ·refine of_forall fun x => ?_
    dsimp only [uN]
    by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
    ·simp only [if_pos hx]
     exact ((hU_cont_t x).norm).rpow_const fun _ => Or.inr hr_pos.le
    ·simp only [if_neg hx]; exact continuous_const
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
    rw [norm_mul, norm_mul, norm_real, norm_real,
     norm_of_nonneg (hcoefN_pos t).le,
     norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
    congr 1
    by_cases h0 : ‖uN N t x‖ = 0
    ·rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr1.ne', zero_mul]
    ·have hpos : 0 < ‖uN N t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
     conv_rhs => rw [show r - 1 = (r - 2) + 1 by ring]
     rw [rpow_add hpos, rpow_one]
   have hgN_L2 : ∀ t, MemLp (gN t) 2 volume := fun t => by
    have hm : AEStronglyMeasurable (gN t) volume := by
     have hu_m : Measurable (uN N t) :=
      (hU_cont_x t).measurable.ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
     exact (measurable_const.mul ((continuous_ofReal.measurable.comp
      (hu_m.norm.pow_const (r - 2))).mul hu_m)).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine ((hball_int N).const_mul ((coefN t * B0 ^ (r - 1)) ^ 2)).mono'
     (hm.norm.pow 2) (of_forall fun x => ?_)
    rw [norm_of_nonneg (sq_nonneg _), hgN_norm]
    dsimp only [uN]
    split_ifs with hx
    ·rw [mul_one]
     have hle : coefN t * ‖U t x‖ ^ (r - 1) ≤ coefN t * B0 ^ (r - 1) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) (hU_bdd t x) hr1.le) (hcoefN_pos t).le
     exact pow_le_pow_left₀ (by positivity) hle 2
    ·simp [Real.zero_rpow hr1.ne']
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
      rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
     rw [Lp.norm_def, ← toReal_pow, h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one,
      ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
       (of_forall fun _ => sq_nonneg _),
      toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

    have hcoef_ev : ∀ᶠ t in 𝓝 t₀, coefN t ≤ coefN t₀ + 1 :=
     (hcoefN_cont.tendsto t₀).eventually (Iio_mem_nhds (by linarith)) |>.mono fun _ h => h.le
    have hsq_lim : Tendsto (fun t => ∫ x, ‖gN t x - gN t₀ x‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
     set K := (2 * (coefN t₀ + 1) * B0 ^ (r - 1)) ^ 2
     have h0 : (0 : ℝ) = ∫ _x : R3, (0 : ℝ) := by simp
     rw [h0]
     refine tendsto_integral_filter_of_dominated_convergence
      (fun x => K * if ‖x‖ ≤ (N : ℝ) + 1 then (1 : ℝ) else 0)
      ?_ ?_ ((hball_int N).const_mul K) ?_
     ·exact of_forall fun t =>
       (((hgN_L2 t).aestronglyMeasurable.sub (hgN_L2 t₀).aestronglyMeasurable).norm.pow 2)
     ·refine hcoef_ev.mono fun t ht => of_forall fun x => ?_
      rw [norm_of_nonneg (sq_nonneg _)]
      by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
      ·rw [if_pos hx, mul_one]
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
      ·rw [if_neg hx, mul_zero]
       have h0t : gN t x = 0 := by simp [gN, uN, if_neg hx]
       have h0t0 : gN t₀ x = 0 := by simp [gN, uN, if_neg hx]
       simp [h0t, h0t0]
     ·refine of_forall fun x => ?_
      have hc_g : Continuous (fun t => gN t x) := by
       dsimp only [gN, uN]
       by_cases hx : ‖x‖ ≤ (N : ℝ) + 1
       ·simp only [if_pos hx]
        have hcU : Continuous (fun t => U t x) := hU_cont_t x
        exact (continuous_ofReal.comp hcoefN_cont).mul
         ((continuous_ofReal.comp
          (hcU.norm.rpow_const fun _ => Or.inr hr2.le)).mul hcU)
       ·simp only [if_neg hx, mul_zero]; exact continuous_const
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
    rw [lintegral_const_mul' _ _ ofReal_ne_top,
     ← ofReal_integral_eq_lintegral_ofReal (huN_int_r N t)
      (of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
     ← ENNReal.ofReal_mul (rpow_nonneg (hcoefN_pos t).le _),
     ← ENNReal.rpow_mul, ofReal_rpow_of_nonneg (by positivity) (by positivity)]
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
     ·simp only [if_pos hx, map_mul, Complex.conj_ofReal]
      have hsq : U t x * starRingEnd ℂ (U t x) = ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by
       rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      calc U t x * ((coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) * starRingEnd ℂ (U t x)))
        = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * (U t x * starRingEnd ℂ (U t x)) := by ring
       _ = (coefN t : ℂ) * ((‖U t x‖ ^ (r - 2) : ℝ) : ℂ) * ((‖U t x‖ ^ 2 : ℝ) : ℂ) := by rw [hsq]
       _ = ((coefN t * (‖U t x‖ ^ (r - 2) * ‖U t x‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
       _ = ((coefN t * ‖U t x‖ ^ r : ℝ) : ℂ) := by
         congr 2
         by_cases h0 : ‖U t x‖ = 0
         ·rw [h0, Real.zero_rpow hr2.ne', Real.zero_rpow hr_pos.ne', zero_mul]
         ·have hpos : 0 < ‖U t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          rw [← rpow_natCast ‖U t x‖ 2, ← rpow_add hpos]
          congr 1; norm_num
     ·simp [if_neg hx, Real.zero_rpow hr_pos.ne']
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
     (of_forall fun t => rpow_nonneg (hMN_nn N t) _)).symm
   rw [hJ_lint, ofReal_rpow_of_nonneg hJ_nn (by positivity),
    ← ENNReal.ofReal_mul hC_pos.le]
   apply ofReal_le_ofReal
   by_cases hJ0 : J = 0
   ·rw [hJ0, Real.zero_rpow (by positivity)]; positivity
   have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn (Ne.symm hJ0)
   have hdual_N := hdual EN hEN_m GN hGN_int
   have hGN_norm_eq : ∫⁻ s in EN, (L2LrNorm r' (GN s)) ^ q' = ENNReal.ofReal J := by
    rw [← hJ_lint]
    exact setLIntegral_congr_fun hEN_m hGN_Lr'
   rw [hGN_norm_eq, ofReal_rpow_of_nonneg hJ_nn (by positivity),
    ← ENNReal.ofReal_mul hC_pos.le] at hdual_N
   have hnorm_dual : ‖∫ s in EN, schrodL2 (-s) (GN s)‖ ≤ C * J ^ (1 / q') :=
    (ofReal_le_ofReal_iff (by positivity)).mp hdual_N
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
      refine integral_congr_ae (of_forall fun s => ?_)
      dsimp only
      rw [inner_conj_symm, inner_schrodL2 (-s), neg_neg]
     have hofR : ((J : ℝ) : ℂ) = ∫ t in EN, (((MN N t) ^ (q / r) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hMN_qr_int).symm
     rw [h3, hofR]
     exact setIntegral_congr_fun hEN_m fun t ht => (hGN_inner t ht).symm
    calc J = ‖((J : ℝ) : ℂ)‖ := by rw [norm_real, norm_of_nonneg hJ_nn]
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
      (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
     refine lintegral_congr fun x => ?_
     dsimp only [uN]
     split_ifs with hx
     ·rfl
     ·simp [Real.zero_rpow hr_pos.ne']
    simp_rw [hstep]
    have hmono : Monotone (fun N : ℕ => fun x : R3 =>
      if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := by
     intro n m hnm x
     dsimp only
     split_ifs with h1 h2
     ·exact le_rfl
     ·exfalso; apply h2; linarith [show (n : ℝ) ≤ m by exact_mod_cast hnm]
     ·exact bot_le
     ·exact le_rfl
    have hmeas : ∀ N : ℕ, Measurable (fun x : R3 =>
      if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) := fun N =>
     (((hU_cont_x t).norm.measurable.pow_const r).ennreal_ofReal).ite
      (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
    have hsup : (fun x => ⨆ N : ℕ, if ‖x‖ ≤ (N : ℝ) + 1 then ENNReal.ofReal (‖U t x‖ ^ r) else 0) =
      fun x => ENNReal.ofReal (‖U t x‖ ^ r) := by
     ext x
     apply le_antisymm
     ·exact iSup_le fun N => by split_ifs <;> [exact le_rfl; exact bot_le]
     ·obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      exact le_iSup_of_le N (by rw [if_pos (by linarith)])
    rw [← hsup, lintegral_iSup hmeas hmono]
    exact tendsto_atTop_iSup fun n m hnm => lintegral_mono (hmono hnm)
   by_cases h0 : L2LrPow r (schrodL2 t f) = 0
   ·unfold L2LrNorm; rw [h0, zero_rpow_of_pos (by positivity),
     zero_rpow_of_pos hq_pos]
    exact bot_le
   have hpos_pow : 0 < L2LrPow r (schrodL2 t f) := pos_iff_ne_zero.mpr h0

   have hev : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ MN N t := by
    obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < L2LrPow r (schrodL2 t f) := by
     by_cases htop : L2LrPow r (schrodL2 t f) = ⊤
     ·exact ⟨1, one_pos, by rw [htop]; exact ofReal_lt_top⟩
     ·have htr : 0 < (L2LrPow r (schrodL2 t f)).toReal := toReal_pos h0 htop
      refine ⟨(L2LrPow r (schrodL2 t f)).toReal / 2, by linarith, ?_⟩
      conv_rhs => rw [← ofReal_toReal htop]
      exact (ofReal_lt_ofReal_iff htr).mpr (by linarith)
    have h1 : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c < ENNReal.ofReal (MN N t) :=
     hMN_tendsto.eventually (Ioi_mem_nhds hc_lt)
    have h2 : ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) < c :=
     tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hc_pos)
    filter_upwards [h1, h2] with N h1N h2N
    have hcm : c < MN N t := (ofReal_lt_ofReal_iff (by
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
    rw [if_pos hN, ofReal_rpow_of_nonneg (hMN_nn N t) (by positivity)]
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
     ·rw [if_pos h, Set.indicator_of_mem (show t ∈ EN from ⟨ht, h⟩)]
     ·rw [if_neg h, Set.indicator_of_notMem (fun hmem => h hmem.2)]
    rw [setLIntegral_congr_fun measurableSet_Icc hind, lintegral_indicator hEN_m,
     Measure.restrict_restrict hEN_m, Set.inter_eq_left.mpr (fun _ h => h.1)]
   rw [heq]
   have h1 := ENNReal.rpow_le_rpow (hN_bound N) hq_pos.le
   rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one] at h1
  have hlim_le : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
    (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q :=
   hfatou.trans (Filter.liminf_le_of_frequently_le' (of_forall hterm_le).frequently)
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
   ENNReal.Tendsto.const_mul h1 (Or.inr (ofReal_ne_top (r := C)))
  exact (ENNReal.continuous_rpow_const.tendsto _).comp h2
 have hle_q : ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q ≤
   (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := by
  calc ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t f)) ^ q
    ≤ atTop.liminf (fun n => ∫⁻ t in Icc (-T) T, (L2LrNorm r (schrodL2 t ((ψ n).toLp 2 volume))) ^ q) := hfatou
   _ ≤ atTop.liminf (fun n => (ENNReal.ofReal C * ENNReal.ofReal ‖(ψ n).toLp 2 volume‖) ^ q) :=
     Filter.liminf_le_liminf (of_forall hseq_bdd)
   _ = (ENNReal.ofReal C * ENNReal.ofReal ‖f‖) ^ q := hrhs_lim.liminf_eq
 have hroot := ENNReal.rpow_le_rpow hle_q (by positivity : 0 ≤ 1 / q)
 rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hroot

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
 ·rw [htop, ENNReal.mul_top (ofReal_pos.mpr hK_pos).ne']; exact le_top
 have hpow_ne_top : ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p ≠ ⊤ := by
  intro h; apply htop; rw [h, top_rpow_of_pos (by positivity)]
 let F₀ : ℝ → L2R3 := hF_int.aestronglyMeasurable.mk F
 have hF₀_sm : StronglyMeasurable F₀ := hF_int.aestronglyMeasurable.stronglyMeasurable_mk
 have hF₀_ae : F =ᵐ[volume.restrict (Icc 0 T)] F₀ := hF_int.aestronglyMeasurable.ae_eq_mk
 let w : ℝ → ℝ := fun s => (L2LrNorm r₂' (F₀ s)).toReal
 have hw_m : Measurable w := (measurable_L2LrNorm_comp hr₂'_pos hF₀_sm).ennreal_toReal
 have hw_nn : ∀ s, 0 ≤ w s := fun _ => toReal_nonneg
 have hL2_ae_ne_top : ∀ᵐ s ∂volume.restrict (Icc 0 T), L2LrNorm r₂' (F₀ s) ≠ ⊤ := by
  have hfin : ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F₀ s)) ^ p < ⊤ := by
   have heq : ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F₀ s)) ^ p =
     ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p := by
    refine lintegral_congr_ae ?_
    filter_upwards [hF₀_ae] with s hs; rw [hs]
   rw [heq]; exact hpow_ne_top.lt_top
  have hae := ae_lt_top ((measurable_L2LrNorm_comp hr₂'_pos hF₀_sm).pow_const p) hfin.ne
  filter_upwards [hae] with s hs htop_s
  rw [htop_s, top_rpow_of_pos hp_pos] at hs
  exact lt_irrefl ⊤ hs
 have hw_eq_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ENNReal.ofReal (w s) = L2LrNorm r₂' (F s) := by
  filter_upwards [hF₀_ae, hL2_ae_ne_top] with s hFs hne
  dsimp only [w]; rw [hFs, ofReal_toReal hne]
 have hw_int : IntegrableOn (fun s => (w s) ^ p) (Icc 0 T) volume := by
  refine ⟨(hw_m.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun s => rpow_nonneg (hw_nn s) _)]
  have hcongr : ∫⁻ s in Icc 0 T, ENNReal.ofReal ((w s) ^ p) =
    ∫⁻ s in Icc 0 T, (L2LrNorm r₂' (F s)) ^ p := by
   refine lintegral_congr_ae ?_
   filter_upwards [hw_eq_ae] with s hs
   rw [← ofReal_rpow_of_nonneg (hw_nn s) hp_pos.le, hs]
  rw [hcongr]
  exact hpow_ne_top.lt_top
 set M : ℝ := ∫ s in Icc 0 T, (w s) ^ p with hM_def
 have hM_nn : 0 ≤ M := integral_nonneg fun s => rpow_nonneg (hw_nn s) _

 by_cases hM0 : M = 0
 ·have hwp_ae0 : (fun s => (w s) ^ p) =ᵐ[volume.restrict (Icc 0 T)] 0 :=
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
    rw [hzero_int t ht, map_zero, L2LrNorm_zero hr₁_pos, zero_rpow_of_pos hq₁_pos]
   rw [setLIntegral_congr_fun measurableSet_Icc heq, lintegral_zero,
    zero_rpow_of_pos (by positivity)]
  rw [hzero_lhs]; exact bot_le
 have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)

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
   rw [← hs, ofReal_rpow_of_nonneg (hw_nn s) hp_pos.le]
  rw [hcongr] at h1
  exact h2.trans h1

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
    (of_forall fun r => rpow_nonneg (hw_nn r) _)
    (of_forall (Icc_subset_Icc le_rfl hle))
  have hΦ_bounds : ∀ s ∈ Icc 0 T, 0 ≤ Φ s ∧ Φ s ≤ 1 := fun s hs => by
   constructor
   ·exact div_nonneg (integral_nonneg fun r => rpow_nonneg (hw_nn r) _) hM_pos.le
   ·rw [div_le_one hM_pos]
    exact setIntegral_mono_set hw_int (of_forall fun r => rpow_nonneg (hw_nn r) _)
     (of_forall (Icc_subset_Icc le_rfl hs.2))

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
   ·intro hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rcases lt_or_eq_of_le (hΦ_mono hsT ht hs.2) with hlt | heq
    ·exact Or.inl ⟨hsT, hlt⟩
    ·exact Or.inr ⟨hs, heq⟩
   ·rintro (h | h)
    ·exact hS_lt_sub h
    ·exact h.1
  have hS_eq_F0 : ∀ᵐ s ∂volume.restrict S_eq, F s = 0 := by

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

  have hpartial_tendsto : Tendsto partialL2 atTop (𝓝 (∫ s in S_lt, schrodL2 (-s) (F s))) := by
   let BN : ℕ → Set ℝ := fun N =>
    ⋃ k ∈ Finset.range N, ⋃ j ∈ Finset.range (2 ^ k),
     if Φ t ∈ dyadicRight k j then Eset k j else ∅
   have hBN_sub : ∀ N, BN N ⊆ S_lt := fun N s hs => by
    simp only [BN, Set.mem_iUnion, Finset.mem_range] at hs
    obtain ⟨k, _, j, hj, hmem⟩ := hs
    split_ifs at hmem with hR
    ·refine ⟨hmem.1, lt_of_lt_of_le hmem.2.2 hR.1⟩
    ·exact False.elim hmem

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
    ·exact hk (congrArg Sigma.fst heq)
    ·cases heq; exact hj rfl
   have hpartial_eq : ∀ N, partialL2 N = ∫ s in BN N, schrodL2 (-s) (F s) := fun N => by
    have hint_E : ∀ k j, IntegrableOn (fun s => schrodL2 (-s) (F s)) (Eset k j) volume := fun k j =>
     integrableOn_schrodL2_neg (hF_int.mono_set fun _ h => h.1)

    have hsum_ind : ∀ s, (BN N).indicator (fun s => schrodL2 (-s) (F s)) s =
      ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ dyadicRight k j then (Eset k j).indicator (fun s => schrodL2 (-s) (F s)) s else 0 := by
     intro s
     by_cases hs : s ∈ BN N
     ·rw [Set.indicator_of_mem hs]
      simp only [BN, Set.mem_iUnion, Finset.mem_range] at hs
      obtain ⟨k₀, hk₀, j₀, hj₀, hmem₀⟩ := hs
      have hR₀ : Φ t ∈ dyadicRight k₀ j₀ := by
       by_contra h; rw [if_neg h] at hmem₀; exact hmem₀
      rw [if_pos hR₀] at hmem₀
      rw [Finset.sum_eq_single k₀]
      ·rw [Finset.sum_eq_single j₀]
       ·rw [if_pos hR₀, Set.indicator_of_mem hmem₀]
       ·intro j hj hne
        split_ifs with hR
        ·exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (hdisj_all k₀ j₀ k₀ j hj₀ (Finset.mem_range.mp hj) hR₀ hR (Or.inr hne.symm)) hmem₀) _
        ·rfl
       ·intro h; exact False.elim (h (Finset.mem_range.mpr hj₀))
      ·intro k hk hne
       refine Finset.sum_eq_zero fun j hj => ?_
       split_ifs with hR
       ·exact Set.indicator_of_notMem
         (Set.disjoint_left.mp (hdisj_all k₀ j₀ k j hj₀ (Finset.mem_range.mp hj) hR₀ hR (Or.inl hne.symm)) hmem₀) _
       ·rfl
      ·intro h; exact False.elim (h (Finset.mem_range.mpr hk₀))
     ·rw [Set.indicator_of_notMem hs]
      symm
      refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun j hj => ?_
      split_ifs with hR
      ·refine Set.indicator_of_notMem (fun hmem => hs ?_) _
       simp only [BN, Set.mem_iUnion, Finset.mem_range]
       exact ⟨k, Finset.mem_range.mp hk, j, Finset.mem_range.mp hj, by rw [if_pos hR]; exact hmem⟩
      ·rfl
    have hBN_m : MeasurableSet (BN N) :=
     MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
      MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => by
       split_ifs <;> [exact hEset_m k j; exact MeasurableSet.empty]
    rw [← integral_indicator hBN_m]
    simp_rw [hsum_ind]
    rw [integral_finsetSum]
    ·refine Finset.sum_congr rfl fun k _ => ?_
     dsimp only [termL2]
     rw [integral_finsetSum]
     ·refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      ·exact (integral_indicator (hEset_m k j)).symm
      ·exact (integral_zero ℝ L2R3).symm
     ·intro j _
      split_ifs
      ·exact (integrable_indicator_iff (hEset_m k j)).mpr (hint_E k j)
      ·exact integrable_zero _ _ _
    ·intro k _
     refine integrable_finsetSum _ fun j _ => ?_
     split_ifs
     ·exact (integrable_indicator_iff (hEset_m k j)).mpr (hint_E k j)
     ·exact integrable_zero _ _ _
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
    (fun N => of_forall fun s => ?_)
    (of_forall fun s => ?_)
   ·by_cases hs : s ∈ BN N
    ·rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hBN_sub N hs).1, (schrodL2 (-s)).norm_map]
    ·rw [Set.indicator_of_notMem hs, norm_zero]
     exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
   ·by_cases hs : s ∈ S_lt
    ·obtain ⟨⟨k₀, ⟨j₀, hj₀⟩⟩, ⟨hL₀, hR₀⟩, _⟩ :=
      dyadic_whitney_exists_unique (hΦ_bounds s hs.1).1 hs.2 (hΦ_bounds t ht).2
     refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀ + 1, fun N hN => ?_⟩)
     have hmem : s ∈ BN N := by
      simp only [BN, Set.mem_iUnion, Finset.mem_range]
      exact ⟨k₀, by omega, j₀, hj₀, by rw [if_pos hR₀]; exact ⟨hs.1, hL₀⟩⟩
     dsimp only
     rw [Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
    ·refine tendsto_const_nhds.congr fun N => ?_
     rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs (hBN_sub N h))]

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
      ·exact le_rfl
      ·rw [map_zero, L2LrNorm_zero hr₁_pos]
    _ ≤ ∑' k : ℕ, ∑ j ∈ Finset.range (2 ^ k),
       if Φ t ∈ dyadicRight k j then Op (Eset k j) t else 0 :=
      ENNReal.sum_le_tsum _
  exact hlsc.trans (Filter.liminf_le_of_frequently_le' (of_forall hbound_N).frequently)
 have hck_res := christ_kiselev hp_ge1 hck hT hA_pos hw_m hw_nn hw_int hM_pos hOp_m hOp_bdd hsplit
 refine hck_res.trans_eq ?_
 congr 2
 refine lintegral_congr_ae ?_
 filter_upwards [hw_eq_ae] with s hs
 rw [← hs, ofReal_rpow_of_nonneg (hw_nn s) hp_pos.le]

noncomputable def conjL2 : L2R3 →L[ℝ] L2R3 :=
 Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure R3)

lemma conjL2_coeFn (f : L2R3) :
  (conjL2 f : R3 → ℂ) =ᵐ[volume] fun x => starRingEnd ℂ ((f : R3 → ℂ) x) :=
 Complex.conjCLE.toContinuousLinearMap.coeFn_compLp' f

lemma L2LrNorm_conjL2 {r : ℝ} (f : L2R3) : L2LrNorm r (conjL2 f) = L2LrNorm r f := by
 unfold L2LrNorm L2LrPow
 congr 1
 refine lintegral_congr_ae ?_
 filter_upwards [conjL2_coeFn f] with x hx
 rw [hx, Complex.norm_conj]

lemma fourier_conj_schwartz (ψ : SchwartzMap R3 ℂ) (ξ : R3) :
  𝓕 (fun x => starRingEnd ℂ (ψ x)) ξ = starRingEnd ℂ (𝓕 (ψ : R3 → ℂ) (-ξ)) := by
 rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
 refine integral_congr_ae (of_forall fun x => ?_)
 simp only [Circle.smul_def, smul_eq_mul, map_mul]
 congr 1
 rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
 congr 1
 rw [inner_neg_right, neg_neg]
 simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
 push_cast; ring

lemma schrodL2_eq_ae_fourierInv {t : ℝ} {f g : R3 → ℂ}
  (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
  (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume)
  (hg_eq : ∀ ξ, g ξ = schrodMult t ξ * 𝓕 f ξ) :
  (schrodL2 t (hf2.toLp f) : R3 → ℂ) =ᵐ[volume] 𝓕⁻ g := by
 have hF_ae := fourierL2_eq_ae_fourier hf1 hf2
 have hm_eq : schrodMultL2 t (Lp.fourierTransformₗᵢ R3 ℂ (hf2.toLp f)) = hg2.toLp g := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn t _, hF_ae, hg2.coeFn_toLp] with ξ h1 h2 h3
  rw [h1, h2, h3, hg_eq]
 have hsch : schrodL2 t (hf2.toLp f) = (Lp.fourierTransformₗᵢ R3 ℂ).symm (hg2.toLp g) := by
  rw [← hm_eq]; rfl
 rw [hsch]
 exact fourierInvL2_eq_ae_fourierInv hg1 hg2

lemma fourierInv_conj_neg {g₁ g₂ : R3 → ℂ} (hg : ∀ ξ, g₂ ξ = starRingEnd ℂ (g₁ (-ξ))) (x : R3) :
  𝓕⁻ g₂ x = starRingEnd ℂ (𝓕⁻ g₁ x) := by
 rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_conj,
  ← integral_neg_eq_self (fun ξ : R3 => fourierChar (inner ℝ ξ x) • g₂ ξ) volume]
 refine integral_congr_ae (of_forall fun ξ => ?_)
 simp only [Circle.smul_def, smul_eq_mul, map_mul, hg, neg_neg]
 congr 1
 rw [Real.fourierChar_apply, Real.fourierChar_apply, ← Complex.exp_conj]
 congr 1
 rw [inner_neg_left]
 simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
 push_cast; ring

lemma conjL2_schrodL2_schwartz (t : ℝ) (ψ : SchwartzMap R3 ℂ) :
  conjL2 (schrodL2 t (ψ.toLp 2 volume)) = schrodL2 (-t) (conjL2 (ψ.toLp 2 volume)) := by
 let ψc : R3 → ℂ := fun x => starRingEnd ℂ (ψ x)
 have hψc1 : Integrable ψc volume :=
  ψ.integrable.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable ψ.integrable.aestronglyMeasurable)
   (of_forall fun x => (Complex.norm_conj (ψ x)).le)
 have hψc_ae : (conjL2 (ψ.toLp 2 volume) : R3 → ℂ) =ᵐ[volume] ψc := by
  filter_upwards [conjL2_coeFn (ψ.toLp 2 volume), SchwartzMap.coeFn_toLp ψ 2 volume] with x h1 h2
  exact h1.trans (congrArg (starRingEnd ℂ) h2)
 have hψc2 : MemLp ψc 2 volume := (Lp.memLp (conjL2 (ψ.toLp 2 volume))).ae_eq hψc_ae
 have hψ_eq : ψ.toLp 2 volume = (ψ.memLp 2 volume).toLp (ψ : R3 → ℂ) := by
  apply Lp.ext
  filter_upwards [SchwartzMap.coeFn_toLp ψ 2 volume, (ψ.memLp 2 volume).coeFn_toLp] with x h1 h2
  exact h1.trans h2.symm
 have hconj_eq : conjL2 (ψ.toLp 2 volume) = hψc2.toLp ψc := by
  apply Lp.ext
  filter_upwards [hψc_ae, hψc2.coeFn_toLp] with x h1 h2
  exact h1.trans h2.symm
 let g₁ : R3 → ℂ := fun ξ => schrodMult t ξ * 𝓕 (ψ : R3 → ℂ) ξ
 let g₂ : R3 → ℂ := fun ξ => schrodMult (-t) ξ * 𝓕 ψc ξ
 have hF_eq : ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) = 𝓕 (ψ : R3 → ℂ) := SchwartzMap.fourier_coe ψ
 have hF1 : Integrable (𝓕 (ψ : R3 → ℂ)) volume := hF_eq ▸ (𝓕 ψ).integrable
 have hF2 : MemLp (𝓕 (ψ : R3 → ℂ)) 2 volume := hF_eq ▸ (𝓕 ψ).memLp 2 volume
 have hg₁_norm : ∀ ξ, ‖g₁ ξ‖ ≤ ‖𝓕 (ψ : R3 → ℂ) ξ‖ := fun ξ =>
  ((norm_mul (schrodMult t ξ) (𝓕 (ψ : R3 → ℂ) ξ)).trans
   ((congrArg (· * ‖𝓕 (ψ : R3 → ℂ) ξ‖) (norm_schrodMult t ξ)).trans (one_mul _))).le
 have hg₁_int : Integrable g₁ volume :=
  hF1.norm.mono' ((continuous_schrodMult t).aestronglyMeasurable.mul hF1.aestronglyMeasurable)
   (of_forall hg₁_norm)
 have hg₁_L2 : MemLp g₁ 2 volume :=
  hF2.mono ((continuous_schrodMult t).aestronglyMeasurable.mul hF2.aestronglyMeasurable)
   (of_forall hg₁_norm)
 have hsm_neg : ∀ s ξ, schrodMult s (-ξ) = schrodMult s ξ := fun s ξ => by
  unfold schrodMult; rw [norm_neg]
 have hg₂_eq : ∀ ξ : R3, g₂ ξ = starRingEnd ℂ (g₁ (-ξ)) := fun ξ =>
  (congrArg₂ (· * ·) ((hsm_neg (-t) ξ).symm.trans (conj_schrodMult t (-ξ)).symm)
   (fourier_conj_schwartz ψ ξ)).trans
    (map_mul (starRingEnd ℂ) (schrodMult t (-ξ)) (𝓕 (ψ : R3 → ℂ) (-ξ))).symm
 have hg₂_int : Integrable g₂ volume := by
  have h1 : Integrable (fun ξ => g₁ (-ξ)) volume :=
   ((Measure.measurePreserving_neg (volume : Measure R3)).integrable_comp_emb
    (MeasurableEquiv.neg R3).measurableEmbedding).mpr hg₁_int
  exact (h1.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable)
   (of_forall fun ξ => (Complex.norm_conj (g₁ (-ξ))).le)).congr
    (of_forall fun ξ => (hg₂_eq ξ).symm)
 have hg₂_L2 : MemLp g₂ 2 volume := by
  have h1 := hg₁_L2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  exact (h1.mono (Complex.continuous_conj.comp_aestronglyMeasurable h1.aestronglyMeasurable)
   (of_forall fun ξ => (Complex.norm_conj (g₁ (-ξ))).le)).ae_eq
    (of_forall fun ξ => (hg₂_eq ξ).symm)
 have hLHS_ae := schrodL2_eq_ae_fourierInv ψ.integrable (ψ.memLp 2 volume) hg₁_int hg₁_L2 (fun _ => rfl)
 have hRHS_ae := schrodL2_eq_ae_fourierInv hψc1 hψc2 hg₂_int hg₂_L2 (fun _ => rfl)
 refine (congrArg (fun u => conjL2 (schrodL2 t u)) hψ_eq).trans ?_
 refine (?_ : conjL2 (schrodL2 t ((ψ.memLp 2 volume).toLp (ψ : R3 → ℂ))) =
   schrodL2 (-t) (hψc2.toLp ψc)).trans (congrArg (schrodL2 (-t)) hconj_eq.symm)
 apply Lp.ext
 filter_upwards [conjL2_coeFn (schrodL2 t ((ψ.memLp 2 volume).toLp (ψ : R3 → ℂ))), hLHS_ae, hRHS_ae] with x h1 h2 h3
 exact (h1.trans (congrArg (starRingEnd ℂ) h2)).trans ((fourierInv_conj_neg hg₂_eq x).symm.trans h3.symm)

lemma conjL2_schrodL2 (t : ℝ) (f : L2R3) :
  conjL2 (schrodL2 t f) = schrodL2 (-t) (conjL2 f) := by
 have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure R3)) :=
  SchwartzMap.denseRange_toLpCLM (by norm_num)
 have hcont₁ : Continuous (fun g : L2R3 => conjL2 (schrodL2 t g)) :=
  conjL2.continuous.comp (schrodL2 t).continuous
 have hcont₂ : Continuous (fun g : L2R3 => schrodL2 (-t) (conjL2 g)) :=
  (schrodL2 (-t)).continuous.comp conjL2.continuous
 refine congrFun (hdense.equalizer hcont₁ hcont₂ ?_) f
 funext ψ
 exact conjL2_schrodL2_schwartz t ψ

lemma retarded_strichartz_Icc_neg {q₁ r₁ q₂ r₂ : ℝ}
  (hq₁ : 2 < q₁) (hr₁ : 2 < r₁) (hadm₁ : 2 / q₁ + 3 / r₁ = 3 / 2)
  (hq₂ : 2 < q₂) (hr₂ : 2 < r₂) (hadm₂ : 2 / q₂ + 3 / r₂ = 3 / 2)
  (hck : q₂ / (q₂ - 1) < q₁) :
  ∃ K : ℝ, 0 < K ∧ ∀ (T : ℝ), 0 < T → ∀ (F : ℝ → L2R3), IntegrableOn F (Icc (-T) 0) volume →
   (∫⁻ t in Icc (-T) 0,
    (L2LrNorm r₁ (schrodL2 t (∫ s in Icc t 0, schrodL2 (-s) (F s)))) ^ q₁) ^ (1 / q₁) ≤
    ENNReal.ofReal K *
     (∫⁻ s in Icc (-T) 0, (L2LrNorm (r₂ / (r₂ - 1)) (F s)) ^ (q₂ / (q₂ - 1))) ^ (1 / (q₂ / (q₂ - 1))) := by
 obtain ⟨K, hK_pos, hret⟩ := retarded_strichartz_Icc_zero hq₁ hr₁ hadm₁ hq₂ hr₂ hadm₂ hck
 refine ⟨K, hK_pos, fun T hT F hF_int => ?_⟩
 let G : ℝ → L2R3 := fun σ => conjL2 (F (-σ))
 have hneg_mp : MeasurePreserving (fun s : ℝ => -s) volume volume := Measure.measurePreserving_neg volume
 have hIcc_neg : ∀ a : ℝ, -(Icc (0 : ℝ) a) = Icc (-a) 0 := fun a => by
  ext s; simp only [Set.mem_neg, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
 have hG_int : IntegrableOn G (Icc 0 T) volume := by
  have himg : (fun s : ℝ => -s) ⁻¹' Icc (-T) 0 = Icc 0 T := by
   ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hFn : IntegrableOn (fun σ => F (-σ)) (Icc 0 T) volume := by
   rw [← himg]
   exact (hneg_mp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hF_int
  exact conjL2.integrable_comp hFn
 have hneg_lint : ∀ (f : ℝ → ℝ≥0∞) (S : Set ℝ), ∫⁻ s in (-S), f s = ∫⁻ σ in S, f (-σ) := fun f S => by
  have himg : (fun s : ℝ => -s) ⁻¹' (-S) = S := by ext s; simp
  conv_rhs => rw [← himg]
  exact (hneg_mp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (-S)).symm
 have hneg_int : ∀ (f : ℝ → L2R3) (S : Set ℝ), ∫ s in (-S), f s = ∫ σ in S, f (-σ) := fun f S => by
  have himg : (fun s : ℝ => -s) ⁻¹' (-S) = S := by ext s; simp
  conv_rhs => rw [← himg]
  exact (hneg_mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding f (-S)).symm
 rw [← hIcc_neg T, hneg_lint, hneg_lint]
 have hLHS : ∫⁻ τ in Icc 0 T,
   (L2LrNorm r₁ (schrodL2 (-τ) (∫ s in Icc (-τ) 0, schrodL2 (-s) (F s)))) ^ q₁ =
   ∫⁻ τ in Icc 0 T,
   (L2LrNorm r₁ (schrodL2 τ (∫ σ in Icc 0 τ, schrodL2 (-σ) (G σ)))) ^ q₁ := by
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
  congr 1
  rw [← L2LrNorm_conjL2, conjL2_schrodL2, neg_neg]
  congr 2
  have hint_τ : IntegrableOn (fun s => schrodL2 (-s) (F s)) (Icc (-τ) 0) volume :=
   integrableOn_schrodL2_neg (hF_int.mono_set (Icc_subset_Icc (by linarith [hτ.2]) le_rfl))
  rw [← conjL2.integral_comp_comm hint_τ, ← hIcc_neg τ, hneg_int]
  refine setIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
  rw [conjL2_schrodL2, neg_neg]
 have hRHS : ∫⁻ σ in Icc 0 T, (L2LrNorm (r₂ / (r₂ - 1)) (F (-σ))) ^ (q₂ / (q₂ - 1)) =
   ∫⁻ σ in Icc 0 T, (L2LrNorm (r₂ / (r₂ - 1)) (G σ)) ^ (q₂ / (q₂ - 1)) := by
  refine setLIntegral_congr_fun measurableSet_Icc fun σ _ => ?_
  rw [show G σ = conjL2 (F (-σ)) from rfl, L2LrNorm_conjL2]
 rw [hLHS, hRHS]
 exact hret T hT G hG_int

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
   ·rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
   ·rintro rfl; exact ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, hT.le⟩⟩
  rw [heq, Real.volume_singleton]
 have hsplit_int : ∫⁻ t in Icc (-T) T,
   (L2LrNorm r₁ (schrodL2 t (∫ s in (0 : ℝ)..t, schrodL2 (-s) (F s)))) ^ q₁ ≤
   (∫⁻ t in Icc (-T) 0, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc t 0, schrodL2 (-s) (F s)))) ^ q₁) +
   (∫⁻ t in Icc 0 T, (L2LrNorm r₁ (schrodL2 t (∫ s in Icc 0 t, schrodL2 (-s) (F s)))) ^ q₁) := by
  rw [hunion]
  refine (lintegral_union_le _ _ _).trans (add_le_add ?_ ?_)
  ·refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_) |>.le
   rw [intervalIntegral.integral_of_ge ht.2, map_neg,
    show -(schrodL2 t (∫ s in Ioc t 0, schrodL2 (-s) (F s))) =
     (-1 : ℂ) • (schrodL2 t (∫ s in Ioc t 0, schrodL2 (-s) (F s))) by simp,
    L2LrNorm_smul hr₁_pos, norm_neg, norm_one, ENNReal.ofReal_one, one_mul,
    ← integral_Icc_eq_integral_Ioc (x := t) (y := 0)]
  ·refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_) |>.le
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
     rw [mul_rpow_of_nonneg _ _ hq₁_pos.le, mul_rpow_of_nonneg _ _ hq₁_pos.le,
      ← add_mul, ofReal_rpow_of_nonneg hK_pos.le hq₁_pos.le,
      ofReal_rpow_of_nonneg hC₀_pos.le hq₁_pos.le, add_comm,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
 refine (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq ?_
 rw [mul_rpow_of_nonneg _ _ (by positivity),
  ofReal_rpow_of_nonneg (by positivity) (by positivity),
  ← ENNReal.rpow_mul, mul_one_div_cancel hq₁_pos.ne', ENNReal.rpow_one]

end StrichartzEstimates

section Sobolev3D

open EuclideanGeometry

noncomputable def equivR3Prod : R3 ≃ᵐ ℝ × ℝ × ℝ :=
 (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))))

lemma measurePreserving_equivR3Prod :
  MeasurePreserving equivR3Prod (volume : Measure R3)
   ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
 unfold equivR3Prod
 refine MeasurePreserving.trans ?_ ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
 exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

lemma equivR3Prod_symm_apply (a b c : ℝ) :
  equivR3Prod.symm (a, b, c) = WithLp.toLp 2 ![a, b, c] := by
 ext i
 fin_cases i <;> rfl

lemma lintegral_R3_eq_iterated {f : R3 → ℝ≥0∞} (hf : Measurable f) :
  ∫⁻ x : R3, f x = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, f (WithLp.toLp 2 ![a, b, c]) := by
 have h1 := measurePreserving_equivR3Prod.symm.lintegral_comp_emb equivR3Prod.symm.measurableEmbedding f
 rw [← h1]
 have hm : Measurable (fun p : ℝ × ℝ × ℝ => f (equivR3Prod.symm p)) :=
  hf.comp equivR3Prod.symm.measurable
 rw [lintegral_prod _ hm.aemeasurable]
 refine lintegral_congr fun a => ?_
 have hma : Measurable (fun q : ℝ × ℝ => f (equivR3Prod.symm (a, q))) :=
  hm.comp (measurable_const.prodMk measurable_id)
 rw [lintegral_prod _ hma.aemeasurable]
 refine lintegral_congr fun b => lintegral_congr fun c => ?_
 rw [equivR3Prod_symm_apply]

lemma loomis_whitney_3d {g₀ g₁ g₂ : ℝ × ℝ → ℝ≥0∞}
  (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) :
  (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
    (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) ≤
   (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
   (∫⁻ a : ℝ, ∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
   (∫⁻ a : ℝ, ∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ) := by
 have hconj2 : (2 : ℝ).HolderConjugate 2 := by
  refine Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
 have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
  rw [← ENNReal.rpow_mul]; norm_num

 have hstep_c : ∀ a b : ℝ,
   (∫⁻ c : ℝ, (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) ≤
   (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
    ((∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) := fun a b => by
  have hm₀ : Measurable (fun c : ℝ => (g₀ (b, c)) ^ (1 / 2 : ℝ)) :=
   (hg₀.comp (measurable_const.prodMk measurable_id)).pow_const (1 / 2 : ℝ)
  have hm₁ : Measurable (fun c : ℝ => (g₁ (a, c)) ^ (1 / 2 : ℝ)) :=
   (hg₁.comp (measurable_const.prodMk measurable_id)).pow_const (1 / 2 : ℝ)
  have hpull : (∫⁻ c : ℝ, (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) =
    (∫⁻ c : ℝ, (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ)) * (g₂ (a, b)) ^ (1 / 2 : ℝ) :=
   lintegral_mul_const _ (hm₀.mul hm₁)
  rw [hpull]
  have hcs := lintegral_mul_le_Lp_mul_Lq volume hconj2 hm₀.aemeasurable hm₁.aemeasurable
  simp_rw [hsq] at hcs
  calc (∫⁻ c : ℝ, (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ)) * (g₂ (a, b)) ^ (1 / 2 : ℝ)
    ≤ ((∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) * (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ)) * (g₂ (a, b)) ^ (1 / 2 : ℝ) :=
     mul_le_mul' hcs le_rfl
   _ = (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
      ((∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) := by ring

 have hstep_b : ∀ a : ℝ,
   (∫⁻ b : ℝ, ∫⁻ c : ℝ, (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) ≤
   (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
    ((∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ)) := fun a => by
  have hm₀ : Measurable (fun b : ℝ => (∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ)) :=
   (hg₀.lintegral_prod_right').pow_const (1 / 2 : ℝ)
  have hm₂ : Measurable (fun b : ℝ => (g₂ (a, b)) ^ (1 / 2 : ℝ)) :=
   (hg₂.comp (measurable_const.prodMk measurable_id)).pow_const (1 / 2 : ℝ)
  have h1 := lintegral_mono (μ := volume) (hstep_c a)
  have hprod_m : Measurable (fun b : ℝ => (∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ)) :=
   hm₀.mul hm₂
  rw [lintegral_const_mul _ hprod_m] at h1
  have hcs := lintegral_mul_le_Lp_mul_Lq volume hconj2 hm₀.aemeasurable hm₂.aemeasurable
  simp_rw [hsq] at hcs
  calc (∫⁻ b : ℝ, ∫⁻ c : ℝ, (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ))
    ≤ (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
      ∫⁻ b : ℝ, (∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ) := h1
   _ ≤ (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
      ((∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ)) :=
     mul_le_mul' le_rfl hcs
   _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
      ((∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ)) := by ring

 have hm₁ : Measurable (fun a : ℝ => (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ)) :=
  (hg₁.lintegral_prod_right').pow_const (1 / 2 : ℝ)
 have hm₂ : Measurable (fun a : ℝ => (∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ)) :=
  (hg₂.lintegral_prod_right').pow_const (1 / 2 : ℝ)
 have h1 := lintegral_mono (μ := volume) hstep_b
 have hprod_m : Measurable (fun a : ℝ => (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ)) :=
  hm₁.mul hm₂
 rw [lintegral_const_mul _ hprod_m] at h1
 have hcs := lintegral_mul_le_Lp_mul_Lq volume hconj2 hm₁.aemeasurable hm₂.aemeasurable
 simp_rw [hsq] at hcs
 calc (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ,
     (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ))
   ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
     ∫⁻ a : ℝ, (∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) * (∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ) := h1
  _ ≤ (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
     ((∫⁻ a : ℝ, ∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) * (∫⁻ a : ℝ, ∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ)) :=
    mul_le_mul' le_rfl hcs
  _ = (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ) := by ring

lemma abs_le_lintegral_deriv_1d {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
  (hlim : Tendsto h atBot (𝓝 0)) (t : ℝ) :
  ENNReal.ofReal |h t| ≤ ∫⁻ s : ℝ, ENNReal.ofReal |deriv h s| := by
 by_cases htop : ∫⁻ s : ℝ, ENNReal.ofReal |deriv h s| = ⊤
 ·rw [htop]; exact le_top
 have hderiv_cont : Continuous (deriv h) := hh.continuous_deriv le_rfl
 have hint : Integrable (fun s => |deriv h s|) volume := by
  refine ⟨hderiv_cont.abs.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun _ => abs_nonneg _)]
  exact lt_top_iff_ne_top.mpr htop
 rw [← ofReal_integral_eq_lintegral_ofReal hint (of_forall fun _ => abs_nonneg _)]
 apply ofReal_le_ofReal
 have hle_a : ∀ a ≤ t, |h t - h a| ≤ ∫ s : ℝ, |deriv h s| := fun a hat => by
  have hftc : ∫ s in a..t, deriv h s = h t - h a :=
   intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hh.differentiable (by simp) s).hasDerivAt)
    (hderiv_cont.intervalIntegrable a t)
  rw [← hftc, intervalIntegral.integral_of_le hat]
  calc |∫ s in Ioc a t, deriv h s|
    = ‖∫ s in Ioc a t, deriv h s‖ := (norm_eq_abs _).symm
   _ ≤ ∫ s in Ioc a t, ‖deriv h s‖ := norm_integral_le_integral_norm _
   _ = ∫ s in Ioc a t, |deriv h s| := by simp_rw [norm_eq_abs]
   _ ≤ ∫ s : ℝ, |deriv h s| := setIntegral_le_integral hint (of_forall fun _ => abs_nonneg _)
 have hsub_lim : Tendsto (fun a => |h t - h a|) atBot (𝓝 |h t|) := by
  have h1 := ((tendsto_const_nhds (x := h t)).sub hlim).abs
  simpa using h1
 exact le_of_tendsto hsub_lim (eventually_atBot.mpr ⟨t, hle_a⟩)

lemma sobolev_3d_L1 {g : R3 → ℝ} (hg : ContDiff ℝ 1 g)
  (hlim : Tendsto g (cocompact R3) (𝓝 0)) :
  (∫⁻ x : R3, ENNReal.ofReal (|g x| ^ (3 / 2 : ℝ))) ≤
   (∫⁻ x : R3, ENNReal.ofReal |fderiv ℝ g x (single 0 1)|) ^ (1 / 2 : ℝ) *
   (∫⁻ x : R3, ENNReal.ofReal |fderiv ℝ g x (single 1 1)|) ^ (1 / 2 : ℝ) *
   (∫⁻ x : R3, ENNReal.ofReal |fderiv ℝ g x (single 2 1)|) ^ (1 / 2 : ℝ) := by
 have hg_cont : Continuous g := hg.continuous
 have hfd_cont : ∀ j : Fin 3, Continuous (fun x : R3 => fderiv ℝ g x (single j 1)) := fun j =>
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const
 let d0 : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a b c =>
  ENNReal.ofReal |fderiv ℝ g (WithLp.toLp 2 ![a, b, c]) (single 0 1)|
 let d1 : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a b c =>
  ENNReal.ofReal |fderiv ℝ g (WithLp.toLp 2 ![a, b, c]) (single 1 1)|
 let d2 : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a b c =>
  ENNReal.ofReal |fderiv ℝ g (WithLp.toLp 2 ![a, b, c]) (single 2 1)|
 have htoLp_cont : Continuous (fun p : ℝ × ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2.1, p.2.2] : ℝ × ℝ × ℝ → R3) := by
  have heq : (fun p : ℝ × ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2.1, p.2.2] : ℝ × ℝ × ℝ → R3) =
    fun p => p.1 • single 0 1 + p.2.1 • single 1 1 +
     p.2.2 • single 2 1 := by
   ext ⟨a, b, c⟩ i; fin_cases i <;> simp
  rw [heq]
  exact ((continuous_fst.smul continuous_const).add
   ((continuous_fst.comp continuous_snd).smul continuous_const)).add
   ((continuous_snd.comp continuous_snd).smul continuous_const)
 have hm_d0 : Measurable (fun p : ℝ × ℝ × ℝ => d0 p.1 p.2.1 p.2.2) :=
  (((hfd_cont 0).comp htoLp_cont).abs.measurable).ennreal_ofReal
 have hm_d1 : Measurable (fun p : ℝ × ℝ × ℝ => d1 p.1 p.2.1 p.2.2) :=
  (((hfd_cont 1).comp htoLp_cont).abs.measurable).ennreal_ofReal
 have hm_d2 : Measurable (fun p : ℝ × ℝ × ℝ => d2 p.1 p.2.1 p.2.2) :=
  (((hfd_cont 2).comp htoLp_cont).abs.measurable).ennreal_ofReal
 let g₀ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ a : ℝ, d0 a q.1 q.2
 let g₁ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ b : ℝ, d1 q.1 b q.2
 let g₂ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ c : ℝ, d2 q.1 q.2 c
 have hg₀_m : Measurable g₀ := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => d0 p.2 p.1.1 p.1.2) :=
   hm_d0.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.1, p.1.2))
    (measurable_snd.prodMk measurable_fst)
  exact hm.lintegral_prod_right'
 have hg₁_m : Measurable g₁ := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => d1 p.1.1 p.2 p.1.2) :=
   hm_d1.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2, p.1.2))
    ((measurable_fst.comp measurable_fst).prodMk
     (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact hm.lintegral_prod_right'
 have hg₂_m : Measurable g₂ := by
  have hm : Measurable (fun p : (ℝ × ℝ) × ℝ => d2 p.1.1 p.1.2 p.2) :=
   hm_d2.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2))
    ((measurable_fst.comp measurable_fst).prodMk
     ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact hm.lintegral_prod_right'

 have hline_deriv : ∀ (x₀ : R3) (j : Fin 3),
   ContDiff ℝ 1 (fun s : ℝ => g (x₀ + s • single j 1)) ∧
   (∀ s : ℝ, deriv (fun s : ℝ => g (x₀ + s • single j 1)) s =
    fderiv ℝ g (x₀ + s • single j 1) (single j 1)) ∧
   Tendsto (fun s : ℝ => g (x₀ + s • single j 1)) atBot (𝓝 0) := by
  intro x₀ j
  have hline_cd : ContDiff ℝ 1 (fun s : ℝ => x₀ + s • single j 1) :=
   contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨hg.comp hline_cd, fun s => ?_, ?_⟩
  ·have h1 : HasDerivAt (fun s : ℝ => x₀ + s • single j 1) (single j 1) s := by
    simpa using (hasDerivAt_id s).smul_const (single j (1 : ℝ)) |>.const_add x₀
   exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1).deriv
  ·refine hlim.comp ?_
   rw [Filter.tendsto_def]
   intro S hS
   rw [Filter.mem_cocompact] at hS
   obtain ⟨K, hK, hKS⟩ := hS
   obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R3)
   change ∀ᶠ s in atBot, x₀ + s • single j (1 : ℝ) ∈ S
   rw [Filter.eventually_atBot]
   refine ⟨-(max R 0 + ‖x₀‖ + 1), fun s hs => hKS fun hmem => ?_⟩
   have hleR : ‖x₀ + s • single j (1 : ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
   have hnorm : |s| - ‖x₀‖ ≤ ‖x₀ + s • single j (1 : ℝ)‖ := by
    have h1 : ‖s • single j (1 : ℝ)‖ = |s| := by
     rw [norm_smul, norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
    have h2 : ‖s • single j (1 : ℝ)‖ ≤
      ‖x₀ + s • single j (1 : ℝ)‖ + ‖x₀‖ := by
     calc ‖s • single j (1 : ℝ)‖
       = ‖(x₀ + s • single j (1 : ℝ)) - x₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x₀ + s • single j (1 : ℝ)‖ + ‖x₀‖ := norm_sub_le _ _
    linarith
   have habs : |s| = -s := abs_of_nonpos (by linarith [norm_nonneg x₀, le_max_right R 0])
   linarith [le_max_left R 0]
 have hpt : ∀ a b c : ℝ,
   ENNReal.ofReal (|g (WithLp.toLp 2 ![a, b, c])| ^ (3 / 2 : ℝ)) ≤
    (g₀ (b, c)) ^ (1 / 2 : ℝ) * (g₁ (a, c)) ^ (1 / 2 : ℝ) * (g₂ (a, b)) ^ (1 / 2 : ℝ) := by
  intro a b c
  have h0 : ENNReal.ofReal |g (WithLp.toLp 2 ![a, b, c])| ≤ g₀ (b, c) := by
   obtain ⟨hcd, hder, hbot⟩ := hline_deriv (WithLp.toLp 2 ![0, b, c]) 0
   have hftc := abs_le_lintegral_deriv_1d hcd hbot a
   have heq_pt : ∀ s : ℝ, WithLp.toLp 2 ![0, b, c] + s • single 0 (1 : ℝ) =
     WithLp.toLp 2 ![s, b, c] := fun s => by
    ext i; fin_cases i <;> simp
   rw [heq_pt a] at hftc
   refine hftc.trans_eq ?_
   refine lintegral_congr fun s => ?_
   rw [hder s, heq_pt s]
  have h1 : ENNReal.ofReal |g (WithLp.toLp 2 ![a, b, c])| ≤ g₁ (a, c) := by
   obtain ⟨hcd, hder, hbot⟩ := hline_deriv (WithLp.toLp 2 ![a, 0, c]) 1
   have hftc := abs_le_lintegral_deriv_1d hcd hbot b
   have heq_pt : ∀ s : ℝ, WithLp.toLp 2 ![a, 0, c] + s • single 1 (1 : ℝ) =
     WithLp.toLp 2 ![a, s, c] := fun s => by
    ext i; fin_cases i <;> simp
   rw [heq_pt b] at hftc
   refine hftc.trans_eq ?_
   refine lintegral_congr fun s => ?_
   rw [hder s, heq_pt s]
  have h2 : ENNReal.ofReal |g (WithLp.toLp 2 ![a, b, c])| ≤ g₂ (a, b) := by
   obtain ⟨hcd, hder, hbot⟩ := hline_deriv (WithLp.toLp 2 ![a, b, 0]) 2
   have hftc := abs_le_lintegral_deriv_1d hcd hbot c
   have heq_pt : ∀ s : ℝ, WithLp.toLp 2 ![a, b, 0] + s • single 2 (1 : ℝ) =
     WithLp.toLp 2 ![a, b, s] := fun s => by
    ext i; fin_cases i <;> simp
   rw [heq_pt c] at hftc
   refine hftc.trans_eq ?_
   refine lintegral_congr fun s => ?_
   rw [hder s, heq_pt s]
  have hpow : ENNReal.ofReal (|g (WithLp.toLp 2 ![a, b, c])| ^ (3 / 2 : ℝ)) =
    (ENNReal.ofReal |g (WithLp.toLp 2 ![a, b, c])|) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal |g (WithLp.toLp 2 ![a, b, c])|) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal |g (WithLp.toLp 2 ![a, b, c])|) ^ (1 / 2 : ℝ) := by
   rw [← ENNReal.rpow_add_of_nonneg (1 / 2) (1 / 2) (by norm_num) (by norm_num),
    ← ENNReal.rpow_add_of_nonneg (1 / 2 + 1 / 2) (1 / 2) (by norm_num) (by norm_num),
    ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
   norm_num
  rw [hpow]
  exact mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow h0 (by norm_num))
   (ENNReal.rpow_le_rpow h1 (by norm_num))) (ENNReal.rpow_le_rpow h2 (by norm_num))

 rw [lintegral_R3_eq_iterated ((hg_cont.abs.measurable.pow_const _).ennreal_ofReal)]
 have hlw := loomis_whitney_3d hg₀_m hg₁_m hg₂_m
 have hmain : (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ENNReal.ofReal (|g (WithLp.toLp 2 ![a, b, c])| ^ (3 / 2 : ℝ))) ≤
   (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) ^ (1 / 2 : ℝ) *
   (∫⁻ a : ℝ, ∫⁻ c : ℝ, g₁ (a, c)) ^ (1 / 2 : ℝ) *
   (∫⁻ a : ℝ, ∫⁻ b : ℝ, g₂ (a, b)) ^ (1 / 2 : ℝ) :=
  (lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => hpt a b c).trans hlw
 refine hmain.trans_eq ?_
 have heq0 : (∫⁻ b : ℝ, ∫⁻ c : ℝ, g₀ (b, c)) =
   ∫⁻ x : R3, ENNReal.ofReal |fderiv ℝ g x (single 0 1)| := by
  rw [lintegral_R3_eq_iterated (((hfd_cont 0).abs.measurable).ennreal_ofReal)]

  have hsw1 : ∀ b : ℝ, (∫⁻ c : ℝ, ∫⁻ a : ℝ, d0 a b c) = ∫⁻ a : ℝ, ∫⁻ c : ℝ, d0 a b c := fun b =>
   lintegral_lintegral_swap
    (hm_d0.comp (f := fun p : ℝ × ℝ => (p.2, b, p.1))
     (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable
  simp_rw [g₀, hsw1]
  have hsw2_m : Measurable (fun p : (ℝ × ℝ) × ℝ => d0 p.1.2 p.1.1 p.2) :=
   hm_d0.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.2, p.1.1, p.2))
    ((measurable_snd.comp measurable_fst).prodMk
     ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact lintegral_lintegral_swap hsw2_m.lintegral_prod_right'.aemeasurable
 have heq1 : (∫⁻ a : ℝ, ∫⁻ c : ℝ, g₁ (a, c)) =
   ∫⁻ x : R3, ENNReal.ofReal |fderiv ℝ g x (single 1 1)| := by
  rw [lintegral_R3_eq_iterated (((hfd_cont 1).abs.measurable).ennreal_ofReal)]
  refine lintegral_congr fun a => ?_
  exact lintegral_lintegral_swap
   (hm_d1.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).aemeasurable
 have heq2 : (∫⁻ a : ℝ, ∫⁻ b : ℝ, g₂ (a, b)) =
   ∫⁻ x : R3, ENNReal.ofReal |fderiv ℝ g x (single 2 1)| := by
  rw [lintegral_R3_eq_iterated (((hfd_cont 2).abs.measurable).ennreal_ofReal)]
 rw [heq0, heq1, heq2]

lemma sobolev_3d_C1 {p : ℝ} (hp1 : 1 < p) (hp3 : p < 3) (f : R3 → ℂ)
  (hf_cd : ContDiff ℝ 1 f) (hf_lim : Tendsto f (cocompact R3) (𝓝 0))
  (hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R3, ‖f x‖ ≤ M)
  (hf_int_q : Integrable (fun x : R3 => ‖f x‖ ^ (3 * p / (3 - p))) volume)
  (hdj_int_1 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ f x (single j 1)‖) volume)
  (hdj_int_p : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ f x (single j 1)‖ ^ p) volume) :
  ∫ x : R3, ‖f x‖ ^ (3 * p / (3 - p)) ≤
   (2 * p / (3 - p)) ^ (3 * p / (3 - p)) *
   (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ f x (single j 1)‖ ^ p) ^ (1 / p)) ^
    (3 * p / (3 - p)) := by
 have hp_pos : 0 < p := by linarith
 have h3p : 0 < 3 - p := by linarith
 have hp1_pos : 0 < p - 1 := by linarith
 set q : ℝ := 3 * p / (3 - p) with hq_def
 set s : ℝ := 2 * p / (3 - p) with hs_def
 set p' : ℝ := p / (p - 1) with hp'_def
 have hq_pos : 0 < q := by positivity
 have hs_gt1 : 1 < s := by rw [hs_def, one_lt_div h3p]; linarith
 have hs_pos : 0 < s := by linarith
 have hp'_gt1 : 1 < p' := by rw [hp'_def, one_lt_div hp1_pos]; linarith
 have hp'_pos : 0 < p' := by positivity
 have hconj : p'.HolderConjugate p := by
  refine Real.holderConjugate_iff.mpr ⟨hp'_gt1, ?_⟩
  rw [hp'_def]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
 have hstep_delta : ∀ δ : ℝ, 0 < δ →
   ∫⁻ x : R3, ENNReal.ofReal (|((‖f x‖ ^ 2 + δ ^ 2) ^ (s / 2) - δ ^ s)| ^ (3 / 2 : ℝ)) ≤
    (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + δ ^ 2) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single 0 1)‖)) ^ (1 / 2 : ℝ) *
    (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + δ ^ 2) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single 1 1)‖)) ^ (1 / 2 : ℝ) *
    (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + δ ^ 2) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single 2 1)‖)) ^ (1 / 2 : ℝ) := by
  intro δ hδ
  let hsq : R3 → ℝ := fun x => ‖f x‖ ^ 2 + δ ^ 2
  have hhsq_pos : ∀ x, 0 < hsq x := fun x => by dsimp only [hsq]; positivity
  have hhsq_cd : ContDiff ℝ 1 hsq := by
   have hre : ContDiff ℝ 1 (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf_cd
   have him : ContDiff ℝ 1 (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf_cd
   have heq : hsq = fun x => ((f x).re ^ 2 + (f x).im ^ 2) + δ ^ 2 := by
    ext x; dsimp only [hsq]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
   rw [heq]
   exact ((hre.pow 2).add (him.pow 2)).add contDiff_const
  let g : R3 → ℝ := fun x => (hsq x) ^ (s / 2) - δ ^ s
  have hg_cd : ContDiff ℝ 1 g :=
   (hhsq_cd.rpow_const_of_ne (p := s / 2) (fun x => (hhsq_pos x).ne')).sub contDiff_const
  have hg_lim : Tendsto g (cocompact R3) (𝓝 0) := by
   have h1 : Tendsto hsq (cocompact R3) (𝓝 (δ ^ 2)) := by
    have h0 := (hf_lim.norm.pow 2).add (tendsto_const_nhds (x := δ ^ 2))
    simpa [hsq] using h0
   have h2 : Tendsto (fun x => (hsq x) ^ (s / 2)) (cocompact R3) (𝓝 ((δ ^ 2) ^ (s / 2))) :=
    ((Real.continuousAt_rpow_const (δ ^ 2) (s / 2) (Or.inl (by positivity))).tendsto).comp h1
   have h3 : (δ ^ 2) ^ (s / 2) = δ ^ s := by
    rw [← rpow_natCast δ 2, ← rpow_mul hδ.le]; congr 1; push_cast; ring
   rw [h3] at h2
   simpa [g] using h2.sub (tendsto_const_nhds (x := δ ^ s))
  have hder_bound : ∀ (j : Fin 3) (x : R3),
    |fderiv ℝ g x (single j 1)| ≤
     s * (hsq x) ^ ((s - 1) / 2) * ‖fderiv ℝ f x (single j 1)‖ := by
   intro j x
   set v : R3 := single j 1
   have hfv : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
     simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have hfd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
     rw [zero_smul, add_zero]
     exact (hf_cd.differentiable (by simp) x).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
   have hnormsq : HasDerivAt (fun t : ℝ => hsq (x + t • v))
     (2 * (f x).re * (fderiv ℝ f x v).re +
      2 * (f x).im * (fderiv ℝ f x v).im) 0 := by
    have hre : HasDerivAt (fun t : ℝ => (f (x + t • v)).re)
      (fderiv ℝ f x v).re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hfv
    have him : HasDerivAt (fun t : ℝ => (f (x + t • v)).im)
      (fderiv ℝ f x v).im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hfv
    have hsum := ((hre.pow 2).add (him.pow 2)).add_const (δ ^ 2)
    have heq : (fun t : ℝ => hsq (x + t • v)) =
      fun t => (f (x + t • v)).re ^ 2 + (f (x + t • v)).im ^ 2 + δ ^ 2 := by
     ext t; dsimp only [hsq]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    have hder_eq : ((2 : ℕ) : ℝ) * (f (x + (0 : ℝ) • v)).re ^ (2 - 1) * (fderiv ℝ f x v).re +
      ((2 : ℕ) : ℝ) * (f (x + (0 : ℝ) • v)).im ^ (2 - 1) * (fderiv ℝ f x v).im =
      2 * (f x).re * (fderiv ℝ f x v).re +
      2 * (f x).im * (fderiv ℝ f x v).im := by
     rw [zero_smul, add_zero]; norm_num
    rwa [hder_eq] at hsum
   have hg_der : HasDerivAt (fun t : ℝ => g (x + t • v))
     ((s / 2) * (hsq x) ^ (s / 2 - 1) *
      (2 * (f x).re * (fderiv ℝ f x v).re +
       2 * (f x).im * (fderiv ℝ f x v).im)) 0 := by
    have hpow := (Real.hasDerivAt_rpow_const (p := s / 2) (x := hsq (x + (0 : ℝ) • v))
     (Or.inl (hhsq_pos _).ne')).comp 0 hnormsq
    simpa [g, zero_smul, add_zero] using hpow.sub_const (δ ^ s)
   have hfd_eq : fderiv ℝ g x v =
     (s / 2) * (hsq x) ^ (s / 2 - 1) *
      (2 * (f x).re * (fderiv ℝ f x v).re +
       2 * (f x).im * (fderiv ℝ f x v).im) := by
    have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
     simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have hfd : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
     rw [zero_smul, add_zero]
     exact (hg_cd.differentiable (by simp) x).hasFDerivAt
    have hcomp : HasDerivAt (g ∘ fun t : ℝ => x + t • v) (fderiv ℝ g x v) 0 :=
     hfd.comp_hasDerivAt 0 hline
    exact hcomp.unique hg_der
   rw [hfd_eq]

   have hcs : |(f x).re * (fderiv ℝ f x v).re +
     (f x).im * (fderiv ℝ f x v).im| ≤
     ‖f x‖ * ‖fderiv ℝ f x v‖ := by
    have hinner : (f x).re * (fderiv ℝ f x v).re +
      (f x).im * (fderiv ℝ f x v).im =
      (starRingEnd ℂ (f x) * fderiv ℝ f x v).re := by
     simp [Complex.mul_re]
    rw [hinner]
    calc |(starRingEnd ℂ (f x) * fderiv ℝ f x v).re|
      ≤ ‖starRingEnd ℂ (f x) * fderiv ℝ f x v‖ := Complex.abs_re_le_norm _
     _ = ‖f x‖ * ‖fderiv ℝ f x v‖ := by rw [norm_mul, Complex.norm_conj]
   have hfactor : 2 * (f x).re * (fderiv ℝ f x v).re +
     2 * (f x).im * (fderiv ℝ f x v).im =
     2 * ((f x).re * (fderiv ℝ f x v).re +
        (f x).im * (fderiv ℝ f x v).im) := by ring
   rw [hfactor, show (s / 2) * (hsq x) ^ (s / 2 - 1) * (2 * ((f x).re * (fderiv ℝ f x v).re +
     (f x).im * (fderiv ℝ f x v).im)) =
     s * (hsq x) ^ (s / 2 - 1) * ((f x).re * (fderiv ℝ f x v).re +
     (f x).im * (fderiv ℝ f x v).im) by ring,
    abs_mul, abs_mul, abs_of_pos hs_pos, abs_of_pos (rpow_pos_of_pos (hhsq_pos x) _)]
   have hnorm_le : ‖f x‖ ≤ (hsq x) ^ (1 / 2 : ℝ) := by
    have h1 : ‖f x‖ ^ 2 ≤ hsq x := by dsimp only [hsq]; linarith [sq_nonneg δ]
    have h2 := rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← rpow_natCast ‖f x‖ 2, ← rpow_mul (norm_nonneg _),
     show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, rpow_one] at h2
   have hpow_comb : (hsq x) ^ (s / 2 - 1) * (hsq x) ^ (1 / 2 : ℝ) = (hsq x) ^ ((s - 1) / 2) := by
    rw [← rpow_add (hhsq_pos x)]; congr 1; ring
   calc s * (hsq x) ^ (s / 2 - 1) * |(f x).re * (fderiv ℝ f x v).re +
       (f x).im * (fderiv ℝ f x v).im|
     ≤ s * (hsq x) ^ (s / 2 - 1) * (‖f x‖ * ‖fderiv ℝ f x v‖) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ s * (hsq x) ^ (s / 2 - 1) * ((hsq x) ^ (1 / 2 : ℝ) * ‖fderiv ℝ f x v‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)) (by positivity)
    _ = s * ((hsq x) ^ (s / 2 - 1) * (hsq x) ^ (1 / 2 : ℝ)) * ‖fderiv ℝ f x v‖ := by ring
    _ = s * (hsq x) ^ ((s - 1) / 2) * ‖fderiv ℝ f x v‖ := by rw [hpow_comb]
  refine (sobolev_3d_L1 hg_cd hg_lim).trans ?_
  refine mul_le_mul' (mul_le_mul' ?_ ?_) ?_ <;>
   exact ENNReal.rpow_le_rpow (lintegral_mono fun x => ofReal_le_ofReal (hder_bound _ x)) (by norm_num)

 have hlimit_ineq : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ q) ≤
   (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
    ‖fderiv ℝ f x (single 0 1)‖)) ^ (1 / 2 : ℝ) *
   (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
    ‖fderiv ℝ f x (single 1 1)‖)) ^ (1 / 2 : ℝ) *
   (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
    ‖fderiv ℝ f x (single 2 1)‖)) ^ (1 / 2 : ℝ) := by
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_le1 : ∀ n, δ n ≤ 1 := fun n => by
   dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

  have hlhs_pt : ∀ x : R3, ENNReal.ofReal (‖f x‖ ^ q) =
    atTop.liminf (fun n : ℕ =>
     ENNReal.ofReal (|((‖f x‖ ^ 2 + (δ n) ^ 2) ^ (s / 2) - (δ n) ^ s)| ^ (3 / 2 : ℝ))) := by
   intro x
   have h1 : Tendsto (fun n : ℕ => ‖f x‖ ^ 2 + (δ n) ^ 2) atTop (𝓝 (‖f x‖ ^ 2)) := by
    simpa using (tendsto_const_nhds (x := ‖f x‖ ^ 2)).add (hδ_lim.pow 2)
   have h2 : Tendsto (fun n : ℕ => (‖f x‖ ^ 2 + (δ n) ^ 2) ^ (s / 2)) atTop
     (𝓝 ((‖f x‖ ^ 2) ^ (s / 2))) :=
    ((Real.continuous_rpow_const (by positivity : 0 ≤ s / 2)).tendsto _).comp h1
   have h3 : Tendsto (fun n : ℕ => (δ n) ^ s) atTop (𝓝 0) := by
    have := ((Real.continuous_rpow_const hs_pos.le).tendsto 0).comp hδ_lim
    simpa [Function.comp_def, Real.zero_rpow hs_pos.ne'] using this
   have h4 : (‖f x‖ ^ 2) ^ (s / 2) = ‖f x‖ ^ s := by
    rw [← rpow_natCast ‖f x‖ 2, ← rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
   have h5 : Tendsto (fun n : ℕ => |((‖f x‖ ^ 2 + (δ n) ^ 2) ^ (s / 2) - (δ n) ^ s)| ^ (3 / 2 : ℝ))
     atTop (𝓝 (‖f x‖ ^ q)) := by
    have hsub := (h2.sub h3).abs
    rw [sub_zero, h4, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)] at hsub
    have hpow := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto _).comp hsub
    have hqs : (‖f x‖ ^ s) ^ (3 / 2 : ℝ) = ‖f x‖ ^ q := by
     rw [← rpow_mul (norm_nonneg _), hs_def, hq_def]; congr 1; ring
    rwa [hqs] at hpow
   exact ((ENNReal.continuous_ofReal.tendsto _).comp h5).liminf_eq.symm
  have hfatou : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ q) ≤
    atTop.liminf (fun n : ℕ => ∫⁻ x : R3,
     ENNReal.ofReal (|((‖f x‖ ^ 2 + (δ n) ^ 2) ^ (s / 2) - (δ n) ^ s)| ^ (3 / 2 : ℝ))) := by
   simp_rw [hlhs_pt]
   refine lintegral_liminf_le fun n => ?_
   have hc : Continuous (fun x : R3 =>
     |((‖f x‖ ^ 2 + (δ n) ^ 2) ^ (s / 2) - (δ n) ^ s)| ^ (3 / 2 : ℝ)) :=
    (((hf_cd.continuous.norm.pow 2 |>.add continuous_const).rpow_const fun _ => Or.inr (by positivity)).sub
     continuous_const).abs.rpow_const fun _ => Or.inr (by norm_num)
   exact hc.measurable.ennreal_ofReal

  have hrhs_lim : ∀ j : Fin 3,
    Tendsto (fun n : ℕ =>
     ∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
      ‖fderiv ℝ f x (single j 1)‖))
    atTop (𝓝 (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single j 1)‖))) := by
   intro j
   obtain ⟨M, hM_nn, hM⟩ := hf_bdd
   have hdj_cont : Continuous (fun x : R3 => fderiv ℝ f x (single j 1)) :=
    (hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const
   have hdom_int : Integrable (fun x : R3 => s * (M ^ 2 + 1) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single j 1)‖) volume := (hdj_int_1 j).const_mul _
   have hterm_int : ∀ n : ℕ, Integrable (fun x : R3 =>
     s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
      ‖fderiv ℝ f x (single j 1)‖) volume := fun n => by
    refine hdom_int.mono' ?_ (of_forall fun x => ?_)
    ·exact ((continuous_const.mul ((hf_cd.continuous.norm.pow 2 |>.add continuous_const).rpow_const
      fun _ => Or.inr (by linarith))).mul hdj_cont.norm).aestronglyMeasurable
    ·rw [norm_of_nonneg (by positivity)]
     have hle1 : ‖f x‖ ^ 2 + (δ n) ^ 2 ≤ M ^ 2 + 1 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
      have h2 : (δ n) ^ 2 ≤ 1 := by nlinarith [hδ_pos n, hδ_le1 n]
      linarith
     exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hle1 (by linarith)) hs_pos.le)
      (norm_nonneg _)
   have hlim_int : Integrable (fun x : R3 =>
     s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single j 1)‖) volume := by
    refine hdom_int.mono' ?_ (of_forall fun x => ?_)
    ·exact ((continuous_const.mul (hf_cd.continuous.norm.rpow_const fun _ => Or.inr (by linarith))).mul
      hdj_cont.norm).aestronglyMeasurable
    ·rw [norm_of_nonneg (by positivity)]
     have hle1 : ‖f x‖ ^ 2 ≤ M ^ 2 + 1 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hM x) 2]
     have hle2 : ‖f x‖ ^ (s - 1) ≤ (M ^ 2 + 1) ^ ((s - 1) / 2) := by
      have h1 := rpow_le_rpow (sq_nonneg _) hle1 (by linarith : 0 ≤ (s - 1) / 2)
      rwa [← rpow_natCast ‖f x‖ 2, ← rpow_mul (norm_nonneg _),
       show (2 : ℕ) * ((s - 1) / 2) = s - 1 by push_cast; ring] at h1
     exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hs_pos.le) (norm_nonneg _)
   have hdct : Tendsto (fun n : ℕ => ∫ x : R3,
     s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
      ‖fderiv ℝ f x (single j 1)‖) atTop
     (𝓝 (∫ x : R3, s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single j 1)‖)) := by
    refine tendsto_integral_of_dominated_convergence
     (fun x => s * (M ^ 2 + 1) ^ ((s - 1) / 2) * ‖fderiv ℝ f x (single j 1)‖)
     (fun n => (hterm_int n).aestronglyMeasurable) hdom_int
     (fun n => of_forall fun x => by
      rw [norm_of_nonneg (by positivity)]
      have hle1 : ‖f x‖ ^ 2 + (δ n) ^ 2 ≤ M ^ 2 + 1 := by
       linarith [pow_le_pow_left₀ (norm_nonneg _) (hM x) 2,
        show (δ n) ^ 2 ≤ 1 by nlinarith [hδ_pos n, hδ_le1 n]]
      exact mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hle1 (by linarith)) hs_pos.le)
       (norm_nonneg _))
     (of_forall fun x => by
      have h1 : Tendsto (fun n : ℕ => ‖f x‖ ^ 2 + (δ n) ^ 2) atTop (𝓝 (‖f x‖ ^ 2)) := by
       simpa using (tendsto_const_nhds (x := ‖f x‖ ^ 2)).add (hδ_lim.pow 2)
      have h2 := ((Real.continuous_rpow_const (by linarith : 0 ≤ (s - 1) / 2)).tendsto _).comp h1
      have h3 : (‖f x‖ ^ 2) ^ ((s - 1) / 2) = ‖f x‖ ^ (s - 1) := by
       rw [← rpow_natCast ‖f x‖ 2, ← rpow_mul (norm_nonneg _)]
       congr 1; push_cast; ring
      rw [h3] at h2
      exact (h2.const_mul s).mul_const _)
   have hconv := (ENNReal.continuous_ofReal.tendsto _).comp hdct
   rw [ofReal_integral_eq_lintegral_ofReal hlim_int (of_forall fun _ => by positivity)] at hconv
   refine hconv.congr fun n => ?_
   dsimp only [Function.comp_apply]
   exact ofReal_integral_eq_lintegral_ofReal (hterm_int n) (of_forall fun _ => by positivity)
  have hprod_lim : Tendsto (fun n : ℕ =>
    (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single 0 1)‖)) ^ (1 / 2 : ℝ) *
    (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single 1 1)‖)) ^ (1 / 2 : ℝ) *
    (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
     ‖fderiv ℝ f x (single 2 1)‖)) ^ (1 / 2 : ℝ))
   atTop (𝓝 (
    (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
     ‖fderiv ℝ f x (single 0 1)‖)) ^ (1 / 2 : ℝ) *
    (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
     ‖fderiv ℝ f x (single 1 1)‖)) ^ (1 / 2 : ℝ) *
    (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
     ‖fderiv ℝ f x (single 2 1)‖)) ^ (1 / 2 : ℝ))) := by
   have hfin : ∀ j : Fin 3, (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
     ‖fderiv ℝ f x (single j 1)‖)) ^ (1 / 2 : ℝ) ≠ ⊤ := fun j => by
    obtain ⟨M, hM_nn, hM⟩ := hf_bdd
    have hdj_cont : Continuous (fun x : R3 => fderiv ℝ f x (single j 1)) :=
     (hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint_j : Integrable (fun x : R3 => s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single j 1)‖) volume := by
     refine ((hdj_int_1 j).const_mul (s * M ^ (s - 1))).mono'
      ((continuous_const.mul (hf_cd.continuous.norm.rpow_const fun _ => Or.inr (by linarith))).mul
       hdj_cont.norm).aestronglyMeasurable
      (of_forall fun x => ?_)
     rw [norm_of_nonneg (by positivity)]
     have hMx : ‖f x‖ ≤ M := hM x
     exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hMx (by linarith)) hs_pos.le)
      (norm_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_j (of_forall fun _ => by positivity)]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ofReal_ne_top
   have hp0 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp (hrhs_lim 0)
   have hp1 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp (hrhs_lim 1)
   have hp2 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp (hrhs_lim 2)
   have h01 := ENNReal.Tendsto.mul hp0 (Or.inr (hfin 1)) hp1 (Or.inr (hfin 0))
   exact ENNReal.Tendsto.mul h01 (Or.inr (hfin 2)) hp2 (Or.inr (ENNReal.mul_ne_top (hfin 0) (hfin 1)))
  calc ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ q)
    ≤ atTop.liminf (fun n : ℕ => ∫⁻ x : R3,
      ENNReal.ofReal (|((‖f x‖ ^ 2 + (δ n) ^ 2) ^ (s / 2) - (δ n) ^ s)| ^ (3 / 2 : ℝ))) := hfatou
   _ ≤ atTop.liminf (fun n : ℕ =>
      (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
       ‖fderiv ℝ f x (single 0 1)‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
       ‖fderiv ℝ f x (single 1 1)‖)) ^ (1 / 2 : ℝ) *
      (∫⁻ x : R3, ENNReal.ofReal (s * (‖f x‖ ^ 2 + (δ n) ^ 2) ^ ((s - 1) / 2) *
       ‖fderiv ℝ f x (single 2 1)‖)) ^ (1 / 2 : ℝ)) :=
     Filter.liminf_le_liminf (of_forall fun n => hstep_delta (δ n) (hδ_pos n))
   _ = _ := hprod_lim.liminf_eq

 set Q : ℝ := ∫ x : R3, ‖f x‖ ^ q with hQ_def
 have hQ_nn : 0 ≤ Q := integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _
 set D : Fin 3 → ℝ := fun j => (∫ x : R3, ‖fderiv ℝ f x (single j 1)‖ ^ p) ^ (1 / p)
 have hD_nn : ∀ j, 0 ≤ D j := fun j => rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _
 have hhol_j : ∀ j : Fin 3,
   ∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
    ‖fderiv ℝ f x (single j 1)‖) ≤
   ENNReal.ofReal (s * Q ^ (1 / p') * D j) := by
  intro j
  have hdj_cont : Continuous (fun x : R3 => fderiv ℝ f x (single j 1)) :=
   (hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsplit : ∀ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
     ‖fderiv ℝ f x (single j 1)‖) =
    ENNReal.ofReal s * (ENNReal.ofReal (‖f x‖ ^ (s - 1)) *
     ENNReal.ofReal ‖fderiv ℝ f x (single j 1)‖) := fun x => by
   rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hs_pos.le, mul_assoc]
  simp_rw [hsplit]
  rw [lintegral_const_mul' _ _ ofReal_ne_top]
  have hhl := lintegral_mul_le_Lp_mul_Lq volume hconj
   ((hf_cd.continuous.norm.rpow_const (p := s - 1) fun _ => Or.inr (by linarith)).measurable.ennreal_ofReal).aemeasurable
   (hdj_cont.norm.measurable.ennreal_ofReal.aemeasurable)
  have hpow_f : ∫⁻ x : R3, (ENNReal.ofReal (‖f x‖ ^ (s - 1))) ^ p' = ENNReal.ofReal Q := by
   rw [hQ_def, ofReal_integral_eq_lintegral_ofReal hf_int_q (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
   refine lintegral_congr fun x => ?_
   rw [ofReal_rpow_of_nonneg (rpow_nonneg (norm_nonneg _) _) hp'_pos.le,
    ← rpow_mul (norm_nonneg _)]
   have hexp : (s - 1) * p' = q := by
    rw [hs_def, hp'_def, hq_def]; field_simp [h3p.ne', hp1_pos.ne']; ring
   rw [hexp]
  have hpow_d : ∫⁻ x : R3, (ENNReal.ofReal ‖fderiv ℝ f x (single j 1)‖) ^ p =
    ENNReal.ofReal (∫ x : R3, ‖fderiv ℝ f x (single j 1)‖ ^ p) := by
   rw [ofReal_integral_eq_lintegral_ofReal (hdj_int_p j) (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
   refine lintegral_congr fun x => ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le
  rw [hpow_f, hpow_d, ofReal_rpow_of_nonneg hQ_nn (by positivity),
   ofReal_rpow_of_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) (by positivity)] at hhl
  calc ENNReal.ofReal s * ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ (s - 1)) *
      ENNReal.ofReal ‖fderiv ℝ f x (single j 1)‖
    ≤ ENNReal.ofReal s * (ENNReal.ofReal (Q ^ (1 / p')) * ENNReal.ofReal (D j)) :=
     mul_le_mul' le_rfl hhl
   _ = ENNReal.ofReal (s * Q ^ (1 / p') * D j) := by
     rw [← ENNReal.ofReal_mul (rpow_nonneg hQ_nn _), ← ENNReal.ofReal_mul hs_pos.le, mul_assoc]

 have hQ_le_enn : ENNReal.ofReal Q ≤
   ENNReal.ofReal (s ^ (3 / 2 : ℝ) * Q ^ (3 / (2 * p')) * ((D 0 * D 1 * D 2) ^ (1 / 2 : ℝ))) := by
  have hQ_lint : ∫⁻ x : R3, ENNReal.ofReal (‖f x‖ ^ q) = ENNReal.ofReal Q :=
   (ofReal_integral_eq_lintegral_ofReal hf_int_q (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)).symm
  rw [hQ_lint] at hlimit_ineq
  refine hlimit_ineq.trans ?_
  calc
   (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single 0 1)‖)) ^ (1 / 2 : ℝ) *
     (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single 1 1)‖)) ^ (1 / 2 : ℝ) *
     (∫⁻ x : R3, ENNReal.ofReal (s * ‖f x‖ ^ (s - 1) *
      ‖fderiv ℝ f x (single 2 1)‖)) ^ (1 / 2 : ℝ)
    ≤ (ENNReal.ofReal (s * Q ^ (1 / p') * D 0)) ^ (1 / 2 : ℝ) *
     (ENNReal.ofReal (s * Q ^ (1 / p') * D 1)) ^ (1 / 2 : ℝ) *
     (ENNReal.ofReal (s * Q ^ (1 / p') * D 2)) ^ (1 / 2 : ℝ) :=
     mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow (hhol_j 0) (by norm_num))
      (ENNReal.rpow_le_rpow (hhol_j 1) (by norm_num)))
      (ENNReal.rpow_le_rpow (hhol_j 2) (by norm_num))
   _ = ENNReal.ofReal (s ^ (3 / 2 : ℝ) * Q ^ (3 / (2 * p')) * ((D 0 * D 1 * D 2) ^ (1 / 2 : ℝ))) := by
     rw [ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
     congr 1
     rw [mul_rpow (by positivity) (hD_nn 0), mul_rpow (by positivity) (hD_nn 1),
      mul_rpow (by positivity) (hD_nn 2),
      mul_rpow hs_pos.le (rpow_nonneg hQ_nn _),
      mul_rpow (mul_nonneg (hD_nn 0) (hD_nn 1)) (hD_nn 2),
      mul_rpow (hD_nn 0) (hD_nn 1)]
     have hs32 : s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) = s ^ (3 / 2 : ℝ) := by
      rw [← rpow_add hs_pos, ← rpow_add hs_pos]; norm_num
     have hQ32 : (Q ^ (1 / p')) ^ (1 / 2 : ℝ) * (Q ^ (1 / p')) ^ (1 / 2 : ℝ) *
       (Q ^ (1 / p')) ^ (1 / 2 : ℝ) = Q ^ (3 / (2 * p')) := by
      by_cases hQ0 : Q = 0
      ·rw [hQ0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
        Real.zero_rpow (by positivity), zero_mul, zero_mul]
      ·have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
       rw [← rpow_mul hQ_nn, ← rpow_add hQ_pos, ← rpow_add hQ_pos]
       congr 1; field_simp [hp'_pos.ne']; ring
     calc s ^ (1 / 2 : ℝ) * (Q ^ (1 / p')) ^ (1 / 2 : ℝ) * D 0 ^ (1 / 2 : ℝ) *
        (s ^ (1 / 2 : ℝ) * (Q ^ (1 / p')) ^ (1 / 2 : ℝ) * D 1 ^ (1 / 2 : ℝ)) *
        (s ^ (1 / 2 : ℝ) * (Q ^ (1 / p')) ^ (1 / 2 : ℝ) * D 2 ^ (1 / 2 : ℝ))
       = (s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) *
        ((Q ^ (1 / p')) ^ (1 / 2 : ℝ) * (Q ^ (1 / p')) ^ (1 / 2 : ℝ) * (Q ^ (1 / p')) ^ (1 / 2 : ℝ)) *
        (D 0 ^ (1 / 2 : ℝ) * D 1 ^ (1 / 2 : ℝ) * D 2 ^ (1 / 2 : ℝ)) := by ring
      _ = s ^ (3 / 2 : ℝ) * Q ^ (3 / (2 * p')) *
        (D 0 ^ (1 / 2 : ℝ) * D 1 ^ (1 / 2 : ℝ) * D 2 ^ (1 / 2 : ℝ)) := by rw [hs32, hQ32]
 have hQ_le : Q ≤ s ^ (3 / 2 : ℝ) * Q ^ (3 / (2 * p')) * (D 0 * D 1 * D 2) ^ (1 / 2 : ℝ) :=
  (ofReal_le_ofReal_iff (by positivity)).mp hQ_le_enn

 set S : ℝ := ∑ j : Fin 3, D j
 have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => hD_nn j
 have hprod_le : D 0 * D 1 * D 2 ≤ S ^ 3 := by
  have hDj : ∀ j : Fin 3, D j ≤ S := fun j =>
   Finset.single_le_sum (fun i _ => hD_nn i) (Finset.mem_univ j)
  calc D 0 * D 1 * D 2 ≤ S * S * S :=
     mul_le_mul (mul_le_mul (hDj 0) (hDj 1) (hD_nn 1) hS_nn) (hDj 2) (hD_nn 2) (mul_nonneg hS_nn hS_nn)
   _ = S ^ 3 := by ring
 by_cases hQ0 : Q = 0
 ·rw [hQ0]; positivity
 have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
 have hstep1 : Q ≤ s ^ (3 / 2 : ℝ) * Q ^ (3 / (2 * p')) * S ^ (3 / 2 : ℝ) := by
  have h1 : (D 0 * D 1 * D 2) ^ (1 / 2 : ℝ) ≤ S ^ (3 / 2 : ℝ) := by
   have := rpow_le_rpow (by positivity) hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
   rwa [← rpow_natCast S 3, ← rpow_mul hS_nn, show (3 : ℕ) * (1 / 2 : ℝ) = 3 / 2 by norm_num] at this
  exact hQ_le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
 have hexp_diff : 1 - 3 / (2 * p') = 3 / (2 * q) := by
  rw [hp'_def, hq_def]; field_simp [hp_pos.ne', h3p.ne', hp1_pos.ne']; ring
 have hQ_pow : Q ^ (3 / (2 * q)) ≤ (s * S) ^ (3 / 2 : ℝ) := by
  have hdiv : Q ^ (3 / (2 * q)) = Q / Q ^ (3 / (2 * p')) := by
   rw [eq_div_iff (rpow_pos_of_pos hQ_pos _).ne', ← rpow_add hQ_pos,
    show 3 / (2 * q) + 3 / (2 * p') = 1 by linarith, rpow_one]
  rw [hdiv, div_le_iff₀ (rpow_pos_of_pos hQ_pos _), mul_rpow hs_pos.le hS_nn]
  linarith
 have hfinal := rpow_le_rpow (by positivity) hQ_pow (by positivity : 0 ≤ 2 * q / 3)
 rw [← rpow_mul hQ_pos.le, show 3 / (2 * q) * (2 * q / 3) = 1 by field_simp [hq_pos.ne'], rpow_one,
  ← rpow_mul (by positivity), show (3 / 2 : ℝ) * (2 * q / 3) = q by ring,
  mul_rpow hs_pos.le hS_nn] at hfinal
 exact hfinal


lemma sobolev_3d_schwartz {p : ℝ} (hp1 : 1 < p) (hp3 : p < 3) (f : SchwartzMap R3 ℂ) :
  ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ (3 * p / (3 - p)) ≤
   (2 * p / (3 - p)) ^ (3 * p / (3 - p)) *
   (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ p) ^ (1 / p)) ^
    (3 * p / (3 - p)) := by
 have hp_pos : 0 < p := by linarith
 have h3p : 0 < 3 - p := by linarith
 have hp1_pos : 0 < p - 1 := by linarith
 set q : ℝ := 3 * p / (3 - p)
 have hq_pos : 0 < q := by positivity
 have hq_ge1 : 1 ≤ q := by dsimp only [q]; rw [one_le_div h3p]; linarith
 have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R3, ‖(f : R3 → ℂ) x‖ ≤ M := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have hx := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
  exact hx.trans (le_max_left _ _)
 have hf_int_q : Integrable (fun x : R3 => ‖(f : R3 → ℂ) x‖ ^ q) volume := by
  obtain ⟨M, hM_nn, hM⟩ := hbdd
  refine (f.integrable.norm.const_mul (M ^ (q - 1))).mono'
   (f.continuous.norm.rpow_const fun _ => Or.inr hq_pos.le).aestronglyMeasurable (of_forall fun x => ?_)
  rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  by_cases h0 : ‖(f : R3 → ℂ) x‖ = 0
  ·rw [h0, Real.zero_rpow hq_pos.ne', mul_zero]
  ·have hpos : 0 < ‖(f : R3 → ℂ) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   conv_lhs => rw [show q = (q - 1) + 1 by ring]
   rw [rpow_add hpos, rpow_one]
   exact mul_le_mul_of_nonneg_right (rpow_le_rpow hpos.le (hM x) (by linarith)) hpos.le
 have hdj_s : ∀ j : Fin 3, ∃ g : SchwartzMap R3 ℂ, ∀ x : R3, (g : R3 → ℂ) x = fderiv ℝ (f : R3 → ℂ) x (single j 1) :=
  fun j => ⟨SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f), fun _ => rfl⟩
 refine sobolev_3d_C1 hp1 hp3 (f : R3 → ℂ) (f.smooth 1) f.tendsto_cocompact hbdd hf_int_q ?_ ?_
 ·intro j; obtain ⟨g, hg⟩ := hdj_s j
  have : (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖) = fun x => ‖(g : R3 → ℂ) x‖ := by ext x; rw [hg]
  rw [this]; exact g.integrable.norm
 ·intro j; obtain ⟨g, hg⟩ := hdj_s j
  have : (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ p) = fun x => ‖(g : R3 → ℂ) x‖ ^ p := by ext x; rw [hg]
  rw [this]; obtain ⟨C, hC⟩ := g.decay' 0 0; set M := max C 0
  refine (g.integrable.norm.const_mul (M ^ (p - 1))).mono'
   (g.continuous.norm.rpow_const fun _ => Or.inr hp_pos.le).aestronglyMeasurable (of_forall fun x => ?_)
  rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  have hMx : ‖(g : R3 → ℂ) x‖ ≤ M := by
   have hx := hC x; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx; exact hx.trans (le_max_left _ _)
  by_cases h0 : ‖(g : R3 → ℂ) x‖ = 0
  ·rw [h0, Real.zero_rpow hp_pos.ne', mul_zero]
  ·have hpos : 0 < ‖(g : R3 → ℂ) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   conv_lhs => rw [show p = (p - 1) + 1 by ring]
   rw [rpow_add hpos, rpow_one]
   exact mul_le_mul_of_nonneg_right (rpow_le_rpow hpos.le hMx hp1_pos.le) hpos.le
lemma sobolev_3d_L6_schwartz (f : SchwartzMap R3 ℂ) :
  ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6 ≤
   4 ^ 6 * 3 ^ 6 *
   (∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 3 := by
 have h := sobolev_3d_schwartz (p := 2) (by norm_num) (by norm_num) f
 have h6 : (3 * (2 : ℝ) / (3 - 2)) = 6 := by norm_num
 have h4 : (2 * (2 : ℝ) / (3 - 2)) = 4 := by norm_num
 rw [h6, h4] at h
 have hlhs : (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ (6 : ℝ)) = ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 6 := by
  refine integral_congr_ae (of_forall fun x => ?_); exact rpow_natCast _ 6
 rw [hlhs] at h
 refine h.trans ?_
 have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ 2) volume := by
  intro j
  exact (SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f)).memLp 2 volume
   |>.norm.integrable_sq
 set E := ∫ x : R3, ∑ j : Fin 3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ 2
 have hE_nn : 0 ≤ E := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
 have hsum_le : (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ≤
   3 * E ^ (1 / 2 : ℝ) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
    (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ E ^ (1 / 2 : ℝ) := by
   intro j _
   apply rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _ (by norm_num)
   have h2 : (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (2 : ℝ)) =
     ∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ 2 :=
    integral_congr_ae (of_forall fun x => rpow_natCast _ 2)
   rw [h2]
   refine integral_mono (hdj_int j) (integrable_finsetSum _ fun k _ => hdj_int k) fun x => ?_
   exact Finset.single_le_sum (f := fun k : Fin 3 => ‖fderiv ℝ (f : R3 → ℂ) x (single k 1)‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  calc ∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    ≤ ∑ _j : Fin 3, E ^ (1 / 2 : ℝ) := Finset.sum_le_sum hterm
   _ = 3 * E ^ (1 / 2 : ℝ) := by simp
 have hpow6 : (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (6 : ℝ) ≤
   3 ^ 6 * E ^ 3 := by
  have h1 := rpow_le_rpow (Finset.sum_nonneg fun _ _ => rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _)
   hsum_le (by norm_num : (0 : ℝ) ≤ 6)
  refine h1.trans_eq ?_
  rw [mul_rpow (by norm_num) (rpow_nonneg hE_nn _), ← rpow_mul hE_nn,
   show (1 / 2 : ℝ) * 6 = 3 by norm_num]
  norm_cast
 calc
  (4 : ℝ) ^ (6 : ℝ) * (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (6 : ℝ)
   ≤ 4 ^ 6 * (3 ^ 6 * E ^ 3) := by
    rw [show (4 : ℝ) ^ (6 : ℝ) = (4 : ℝ) ^ (6 : ℕ) by norm_cast]
    exact mul_le_mul_of_nonneg_left hpow6 (by positivity)
  _ = 4 ^ 6 * 3 ^ 6 * E ^ 3 := by ring

lemma sobolev_3d_L10_schwartz (f : SchwartzMap R3 ℂ) :
  ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 10 ≤
   (20 / 3 : ℝ) ^ 10 *
   (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ (f : R3 → ℂ) x (single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ^ 10 := by
 have h := sobolev_3d_schwartz (p := 30 / 13) (by norm_num) (by norm_num) f
 have h10 : (3 * (30 / 13 : ℝ) / (3 - 30 / 13)) = 10 := by norm_num
 have h203 : (2 * (30 / 13 : ℝ) / (3 - 30 / 13)) = 20 / 3 := by norm_num
 have hinv : (1 / (30 / 13 : ℝ)) = 13 / 30 := by norm_num
 rw [h10, h203, hinv] at h
 have hlhs : (∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ (10 : ℝ)) = ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 10 :=
  integral_congr_ae (of_forall fun x => rpow_natCast _ 10)
 rw [hlhs] at h
 exact_mod_cast h

end Sobolev3D

section WeakDuhamel

open EuclideanGeometry FourierTransform Laplacian
open scoped RealInnerProductSpace InnerProductSpace

noncomputable def schrodSchwartz (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ • (schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzD1 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ •
  (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzD2 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ •
  (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

noncomputable def schrodSchwartzDt (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) : ℂ :=
 ∫ ξ, fourierChar ⟪ξ, x⟫_ℝ •
  (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * ((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)

lemma contDiff_schrodSchwartz (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  ContDiff ℝ 2 (schrodSchwartz ψ τ) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have h1 := VectorFourier.contDiff_fourierIntegral (V := R3) (W := R3) (E := ℂ) (N := 2)
  (μ := volume) (-innerSL ℝ) (f := fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) (fun n _ => by
   have hdom : Integrable (fun ξ : R3 => ‖ξ‖ ^ n * ‖(Fψ : R3 → ℂ) ξ‖) volume :=
    Fψ.integrable_pow_mul volume n
   refine hdom.congr (of_forall fun ξ => ?_)
   dsimp only
   rw [norm_mul, norm_schrodMult, one_mul])
 have heq : VectorFourier.fourierIntegral fourierChar volume (-innerSL ℝ).toLinearMap₁₂
   (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) = schrodSchwartz ψ τ := by
  ext x
  unfold VectorFourier.fourierIntegral schrodSchwartz
  refine integral_congr_ae (of_forall fun ξ => ?_)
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
   (of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul])
 have hg2 : MemLp (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) 2 volume := by
  refine (Fψ.memLp 2 volume).mono
   ((measurable_schrodMult τ).aestronglyMeasurable.mul Fψ.continuous.aestronglyMeasurable)
   (of_forall fun ξ => by rw [norm_mul, norm_schrodMult, one_mul])
 have heq_lp : schrodMultL2 τ (Fψ.toLp 2 volume) =
   hg2.toLp (fun ξ => schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
  apply Lp.ext
  filter_upwards [schrodMultL2_coeFn τ (Fψ.toLp 2 volume), SchwartzMap.coeFn_toLp Fψ 2 volume,
   hg2.coeFn_toLp] with ξ ha hb hc
  rw [ha, hb, hc]
 rw [h1, heq_lp]
 refine (fourierInvL2_eq_ae_fourierInv hg1 hg2).trans (of_forall fun x => ?_)
 exact Real.fourierInv_eq _ _

lemma continuous_schrodSchwartz (ψ : SchwartzMap R3 ℂ) :
  Continuous (uncurry (schrodSchwartz ψ)) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 refine continuous_of_dominated (bound := fun ξ => ‖(Fψ : R3 → ℂ) ξ‖) ?_ ?_ Fψ.integrable.norm ?_
 ·intro ⟨τ, x⟩
  exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ, x⟩
  exact of_forall fun ξ => by
   simp [Fψ, Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]
 ·refine of_forall fun ξ => ?_
  have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
   unfold schrodMult
   exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp
     (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
  exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
   ((hc_mult.comp continuous_fst).mul continuous_const)

lemma continuous_schrodSchwartzD1 (ψ : SchwartzMap R3 ℂ) (j : Fin 3) :
  Continuous (uncurry (schrodSchwartzD1 ψ j)) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
 refine continuous_of_dominated (bound := fun ξ => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
 ·intro ⟨τ, x⟩
  have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
   (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
  exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ, x⟩
  exact of_forall fun ξ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
    norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, pow_one]
   rw [abs_of_pos two_pos, abs_of_pos pi_pos]
   have hle : |ξ j| ≤ ‖ξ‖ := by
    simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
   calc 2 * π * |ξ j| * ‖((𝓕 ψ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖
     = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by dsimp only [Fψ]; ring
    _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
 ·refine of_forall fun ξ => ?_
  have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
   unfold schrodMult
   exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp
     (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
  exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
   (((continuous_const.mul (hc_mult.comp continuous_fst))).mul continuous_const)

lemma continuous_schrodSchwartzDt (ψ : SchwartzMap R3 ℂ) :
  Continuous (uncurry (schrodSchwartzDt ψ)) := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
 refine continuous_of_dominated (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) ?_ ?_ hdom ?_
 ·intro ⟨τ, x⟩
  have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
   (continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const
  exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
 ·intro ⟨τ, x⟩
  exact of_forall fun ξ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
    norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
   rw [abs_of_nonneg (by positivity), mul_assoc]
 ·refine of_forall fun ξ => ?_
  have hc_mult : Continuous (fun τ : ℝ => schrodMult τ ξ) := by
   unfold schrodMult
   exact Complex.continuous_exp.comp
    ((continuous_ofReal.comp
     (((continuous_const.mul continuous_id).mul continuous_const).neg)).mul continuous_const)
  exact (continuous_fourierChar.comp (continuous_const.inner continuous_snd)).smul
   (((continuous_const.mul (hc_mult.comp continuous_fst))).mul continuous_const)

lemma hasDerivAt_schrodSchwartz_t (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
  HasDerivAt (fun s => schrodSchwartz ψ s x) (schrodSchwartzDt ψ τ x) τ := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
 have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (s := Set.univ) Filter.univ_mem
  (F := fun s ξ => fourierChar ⟪ξ, x⟫_ℝ • (schrodMult s ξ * (Fψ : R3 → ℂ) ξ))
  (F' := fun s ξ => fourierChar ⟪ξ, x⟫_ℝ •
   (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult s ξ * (Fψ : R3 → ℂ) ξ))
  (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖))
  (of_forall fun s =>
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((continuous_schrodMult s).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
   (of_forall fun ξ => by simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]))
  (by
   have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)).mul continuous_const
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (of_forall fun ξ s _ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
    norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
   rw [abs_of_nonneg (by positivity), mul_assoc])
  hdom
  (of_forall fun ξ s _ => by
   have harg : HasDerivAt (fun r : ℝ => ((-(4 * π ^ 2 * r * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)
     (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ => -(4 * π ^ 2 * r * ‖ξ‖ ^ 2)) (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) s := by
     have h0 : HasDerivAt (fun r : ℝ => -(4 * π ^ 2 * ‖ξ‖ ^ 2) * r) (-(4 * π ^ 2 * ‖ξ‖ ^ 2)) s := by
      simpa using (hasDerivAt_id s).const_mul (-(4 * π ^ 2 * ‖ξ‖ ^ 2))
     have heq : (fun r : ℝ => -(4 * π ^ 2 * r * ‖ξ‖ ^ 2)) = fun r => -(4 * π ^ 2 * ‖ξ‖ ^ 2) * r := by
      ext r; ring
     rwa [heq]
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).mul_const Complex.I
    exact h2
   have hexp : HasDerivAt (fun r : ℝ => schrodMult r ξ)
     (schrodMult s ξ * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I)) s :=
    harg.cexp
   have h2 := (hexp.mul_const ((Fψ : R3 → ℂ) ξ)).const_mul (fourierChar ⟪ξ, x⟫_ℝ : ℂ)
   have hfun_eq : (fun r : ℝ => (fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (schrodMult r ξ * (Fψ : R3 → ℂ) ξ)) =
     (fun r : ℝ => fourierChar ⟪ξ, x⟫_ℝ • (schrodMult r ξ * (Fψ : R3 → ℂ) ξ)) := by
    ext r; simp [Circle.smul_def]
   have hval_eq : (fourierChar ⟪ξ, x⟫_ℝ : ℂ) *
     (schrodMult s ξ * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I) * (Fψ : R3 → ℂ) ξ) =
     fourierChar ⟪ξ, x⟫_ℝ •
      (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult s ξ * (Fψ : R3 → ℂ) ξ) := by
    simp only [Circle.smul_def, smul_eq_mul]; ring
   rw [← hfun_eq, ← hval_eq]
   exact h2)
 exact hres.2

lemma hasDerivAt_schrodSchwartz_coord (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
  HasDerivAt (fun s : ℝ => schrodSchwartz ψ τ (x + s • single j (1 : ℝ)))
   (schrodSchwartzD1 ψ j τ x) 0 := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
 have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
  (s := Set.univ) Filter.univ_mem
  (F := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
  (F' := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
  (bound := fun ξ => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖))
  (of_forall fun s =>
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable)
  (Fψ.integrable.norm.mono'
   ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((continuous_schrodMult τ).mul Fψ.continuous)).aestronglyMeasurable
   (of_forall fun ξ => by simp [Circle.smul_def, norm_fourierChar_coe, norm_schrodMult]))
  (by
   have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (of_forall fun ξ s _ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
    norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, pow_one]
   rw [abs_of_pos two_pos, abs_of_pos pi_pos]
   have hle : |ξ j| ≤ ‖ξ‖ := by
    simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
   calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
     = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
    _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
  hdom
  (of_forall fun ξ s _ => by
   have hinner : ∀ r : ℝ, ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ = ⟪ξ, x⟫_ℝ + r * ξ j := fun r => by
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp
   have hchar_eq : ∀ r : ℝ, (fourierChar ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ : ℂ) =
     Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) := fun r => by
    rw [Real.fourierChar_apply, hinner r]; congr 1; push_cast; ring
   have harg : HasDerivAt (fun r : ℝ => 2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ))
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ => ⟪ξ, x⟫_ℝ + r * ξ j) (ξ j) s := by
     simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ, x⟫_ℝ
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2 * π * Complex.I)
    have hvd : (2 * ↑π * Complex.I) * (Complex.ofRealCLM (ξ j)) =
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) := by
     rw [Complex.ofRealCLM_apply]; push_cast; ring
    rwa [hvd] at h2
   have hexp := harg.cexp.mul_const (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)
   have hfun_eq : (fun r : ℝ => Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) *
     (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) =
     (fun r : ℝ => fourierChar ⟪ξ, x + r • single j 1⟫_ℝ •
      (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) := by
    ext r; simp only [Circle.smul_def, smul_eq_mul, hchar_eq r]
   have hval_eq : Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + s * ξ j : ℝ) : ℂ)) *
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * (schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) =
     fourierChar ⟪ξ, x + s • single j 1⟫_ℝ •
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
    simp only [Circle.smul_def, smul_eq_mul, hchar_eq s]; ring
   rw [← hfun_eq, ← hval_eq]; exact hexp)
 have h2 := hres.2
 simp only [zero_smul, add_zero] at h2
 exact h2

lemma hasDerivAt_schrodSchwartzD1_coord (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
  HasDerivAt (fun s : ℝ => schrodSchwartzD1 ψ j τ (x + s • single j (1 : ℝ)))
   (schrodSchwartzD2 ψ j τ x) 0 := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
  (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
 have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := (0 : ℝ))
  (s := Set.univ) Filter.univ_mem
  (F := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
  (F' := fun s ξ => fourierChar ⟪ξ, x + s • single j (1 : ℝ)⟫_ℝ •
   (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ))
  (bound := fun ξ => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖))
  (of_forall fun s => by
   have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (by
   have hdom1 : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
    (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
   have hcξ : Continuous (fun ξ : R3 => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I)) :=
    (continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const
   refine hdom1.mono' ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
    (of_forall fun ξ => by
     simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe, Complex.norm_I,
      norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, pow_one]
     rw [abs_of_pos two_pos, abs_of_pos pi_pos]
     have hle : |ξ j| ≤ ‖ξ‖ := by
      simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
     calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
       = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
      _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)))
  (by
   have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
    continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
   exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
    ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable)
  (of_forall fun ξ s _ => by
   simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
    norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
   rw [abs_of_nonneg (by positivity), mul_assoc]
   have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
    nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
   exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
  hdom
  (of_forall fun ξ s _ => by
   have hinner : ∀ r : ℝ, ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ = ⟪ξ, x⟫_ℝ + r * ξ j := fun r => by
    rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]; simp
   have hchar_eq : ∀ r : ℝ, (fourierChar ⟪ξ, x + r • single j (1 : ℝ)⟫_ℝ : ℂ) =
     Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) := fun r => by
    rw [Real.fourierChar_apply, hinner r]; congr 1; push_cast; ring
   have harg : HasDerivAt (fun r : ℝ => 2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ))
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) s := by
    have h1 : HasDerivAt (fun r : ℝ => ⟪ξ, x⟫_ℝ + r * ξ j) (ξ j) s := by
     simpa using ((hasDerivAt_id s).mul_const (ξ j)).const_add ⟪ξ, x⟫_ℝ
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (2 * π * Complex.I)
    have hvd : (2 * ↑π * Complex.I) * (Complex.ofRealCLM (ξ j)) =
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) := by
     rw [Complex.ofRealCLM_apply]; push_cast; ring
    rwa [hvd] at h2
   have hexp := harg.cexp.mul_const ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)
   have hfun_eq : (fun r : ℝ => Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + r * ξ j : ℝ) : ℂ)) *
     ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) =
     (fun r : ℝ => fourierChar ⟪ξ, x + r • single j 1⟫_ℝ •
      (((2 * π * ξ j : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) := by
    ext r; simp only [Circle.smul_def, smul_eq_mul, hchar_eq r]
   have hval_eq : Complex.exp (2 * π * Complex.I * ((⟪ξ, x⟫_ℝ + s * ξ j : ℝ) : ℂ)) *
     (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) *
     ((((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) =
     fourierChar ⟪ξ, x + s • single j 1⟫_ℝ •
      (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by
    simp only [Circle.smul_def, smul_eq_mul, hchar_eq s]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    calc Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
        (2 * ↑π * ↑(ξ j) * Complex.I) * (2 * ↑π * ↑(ξ j) * Complex.I * schrodMult τ ξ * Fψ ξ)
      = Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
        (4 * ↑π ^ 2 * ↑(ξ j) ^ 2 * (Complex.I * Complex.I) * schrodMult τ ξ * Fψ ξ) := by ring
     _ = Complex.exp (2 * π * Complex.I * (↑⟪ξ, x⟫_ℝ + ↑s * ↑(ξ j))) *
        (-(4 * ↑π ^ 2 * ↑(ξ j) ^ 2) * schrodMult τ ξ * Fψ ξ) := by rw [hI2]; ring
   rw [← hfun_eq, ← hval_eq]; exact hexp)
 have h2 := hres.2
 simp only [zero_smul, add_zero] at h2
 exact h2

lemma schrodSchwartzDt_eq_I_mul_sum_D2 (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
  schrodSchwartzDt ψ τ x = Complex.I * ∑ j : Fin 3, schrodSchwartzD2 ψ j τ x := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 =>
   fourierChar ⟪ξ, x⟫_ℝ • (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) volume := by
  intro j
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2)
  have hcξ : Continuous (fun ξ : R3 => (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) :=
   continuous_ofReal.comp ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).pow 2)).neg)
  refine hdom.mono' ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
   ((hcξ.mul (continuous_schrodMult τ)).mul Fψ.continuous)).aestronglyMeasurable
   (of_forall fun ξ => by
    simp only [Circle.smul_def, smul_eq_mul, norm_mul, norm_fourierChar_coe,
     norm_schrodMult, one_mul, mul_one, norm_real, norm_eq_abs, abs_neg]
    rw [abs_of_nonneg (by positivity), mul_assoc]
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
     have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
     nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity))
 unfold schrodSchwartzDt schrodSchwartzD2
 rw [← integral_finsetSum _ fun j _ => hint_j j, ← integral_const_mul]
 refine integral_congr_ae (of_forall fun ξ => ?_)
 have hnorm_sq : ∑ j : Fin 3, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [norm_eq_abs, sq_abs]
 simp only [Circle.smul_def, smul_eq_mul, Finset.mul_sum]
 have hsum_c : (∑ j : Fin 3, (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) =
   (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← hnorm_sq, Finset.sum_neg_distrib, ← Finset.mul_sum]
 calc (fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (((-(4 * π ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) * Complex.I * schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)
   = Complex.I * ((fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (∑ j : Fin 3, (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ))) *
     schrodMult τ ξ * (Fψ : R3 → ℂ) ξ) := by rw [hsum_c]; ring
  _ = ∑ j : Fin 3, Complex.I * ((fourierChar ⟪ξ, x⟫_ℝ : ℂ) * (((-(4 * π ^ 2 * (ξ j) ^ 2) : ℝ) : ℂ) *
     schrodMult τ ξ * (Fψ : R3 → ℂ) ξ)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma schrodSchwartz_L2_const (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  Integrable (fun x : R3 => ‖schrodSchwartz ψ τ x‖ ^ 2) volume ∧
  ∫ x : R3, ‖schrodSchwartz ψ τ x‖ ^ 2 = ‖ψ.toLp 2 volume‖ ^ 2 := by
 have hae := schrodSchwartz_ae_eq ψ τ
 have hmem : MemLp (schrodSchwartz ψ τ) 2 volume := (Lp.memLp _).ae_eq hae
 refine ⟨hmem.norm.integrable_sq, ?_⟩
 have h1 : ∫⁻ x, ENNReal.ofReal (‖schrodSchwartz ψ τ x‖ ^ 2) =
   ∫⁻ x, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) := by
  have h2 := schrodFun_L2_isometry τ (Lp.memLp (ψ.toLp 2 volume))
  rw [schrodFun_of_memLp τ (Lp.memLp _), Lp.toLp_coeFn] at h2
  rw [← h2]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx; rw [hx]
 have h2 : ∫⁻ x, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2) =
   ENNReal.ofReal (‖ψ.toLp 2 volume‖ ^ 2) := by
  have hlp : eLpNorm (ψ.toLp 2 volume : R3 → ℂ) 2 volume =
    (∫⁻ x, ENNReal.ofReal (‖(ψ.toLp 2 volume : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1; refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
  rw [Lp.norm_def, ENNReal.ofReal_pow toReal_nonneg,
   ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 rw [h2, ← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
  (of_forall fun _ => sq_nonneg _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1


lemma schrodSchwartzD1_L2_const (ψ : SchwartzMap R3 ℂ) (j : Fin 3) :
  ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ,
   Integrable (fun x : R3 => ‖schrodSchwartzD1 ψ j τ x‖ ^ 2) volume ∧
   ∫ x : R3, ‖schrodSchwartzD1 ψ j τ x‖ ^ 2 = M := by
 let Fψ : SchwartzMap R3 ℂ := 𝓕 ψ
 let g0 : R3 → ℂ := fun ξ => (((2 * π * ξ j : ℝ) : ℂ) * Complex.I) * (Fψ : R3 → ℂ) ξ
 have hg0_cont : Continuous g0 :=
  ((continuous_ofReal.comp (continuous_const.mul (PiLp.continuous_apply 2 _ j))).mul continuous_const).mul Fψ.continuous
 have hg0_L1 : Integrable g0 volume := by
  have hdom : Integrable (fun ξ : R3 => (2 * π) * (‖ξ‖ ^ 1 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 1).const_mul (2 * π)
  refine hdom.mono' hg0_cont.aestronglyMeasurable (of_forall fun ξ => ?_)
  dsimp only [g0]
  simp only [norm_mul, Complex.norm_I, mul_one, norm_real, norm_eq_abs, pow_one]
  rw [abs_of_pos two_pos, abs_of_pos pi_pos]
  have hle : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
  calc 2 * π * |ξ j| * ‖(Fψ : R3 → ℂ) ξ‖
    = (2 * π) * (|ξ j| * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
   _ ≤ (2 * π) * (‖ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖) :=
     mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) (by positivity)
 have hg0_L2 : MemLp g0 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hg0_cont.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := Fψ.decay' 0 0
  set B := max C 0
  have hdom : Integrable (fun ξ : R3 => (4 * π ^ 2 * B) * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) volume :=
   (Fψ.integrable_pow_mul volume 2).const_mul (4 * π ^ 2 * B)
  refine hdom.mono' (hg0_cont.norm.pow 2).aestronglyMeasurable (of_forall fun ξ => ?_)
  rw [norm_of_nonneg (sq_nonneg _)]
  dsimp only [g0]
  simp only [norm_mul, Complex.norm_I, mul_one, norm_real, norm_eq_abs, mul_pow]
  rw [abs_of_pos two_pos, abs_of_pos pi_pos, sq_abs]
  have hB : ‖(Fψ : R3 → ℂ) ξ‖ ≤ B := by
   have hx := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hx
   exact hx.trans (le_max_left _ _)
  have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by
   have h1 : |ξ j| ≤ ‖ξ‖ := by simpa [norm_eq_abs] using PiLp.norm_apply_le (p := 2) ξ j
   nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
  have hle2 : (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2 ≤ B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by
   calc (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
     = (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * ‖(Fψ : R3 → ℂ) ξ‖ := by ring
    _ ≤ ‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ * B :=
      mul_le_mul (mul_le_mul_of_nonneg_right hle (norm_nonneg _)) hB (norm_nonneg _) (by positivity)
    _ = B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
  calc 2 ^ 2 * π ^ 2 * (ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2
    = 4 * π ^ 2 * ((ξ j) ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖ ^ 2) := by ring
   _ ≤ 4 * π ^ 2 * (B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖)) :=
     mul_le_mul_of_nonneg_left hle2 (by positivity)
   _ = 4 * π ^ 2 * B * (‖ξ‖ ^ 2 * ‖(Fψ : R3 → ℂ) ξ‖) := by ring
 refine ⟨‖hg0_L2.toLp g0‖ ^ 2, sq_nonneg _, fun τ => ?_⟩
 let gτ : R3 → ℂ := fun ξ => schrodMult τ ξ * g0 ξ
 have hgτ_L1 : Integrable gτ volume :=
  hg0_L1.norm.mono' ((measurable_schrodMult τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
   (of_forall fun ξ => by dsimp only [gτ]; rw [norm_mul, norm_schrodMult, one_mul])
 have hgτ_L2 : MemLp gτ 2 volume :=
  hg0_L2.mono ((measurable_schrodMult τ).aestronglyMeasurable.mul hg0_cont.aestronglyMeasurable)
   (of_forall fun ξ => by dsimp only [gτ]; rw [norm_mul, norm_schrodMult, one_mul])
 have hae : (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) =ᵐ[volume]
   schrodSchwartzD1 ψ j τ := by
  refine (fourierInvL2_eq_ae_fourierInv hgτ_L1 hgτ_L2).trans (of_forall fun x => ?_)
  rw [Real.fourierInv_eq]
  unfold schrodSchwartzD1
  refine integral_congr_ae (of_forall fun ξ => ?_)
  dsimp only [gτ, g0]
  congr 1; ring
 have hmem : MemLp (schrodSchwartzD1 ψ j τ) 2 volume := (Lp.memLp _).ae_eq hae
 refine ⟨hmem.norm.integrable_sq, ?_⟩
 have hnorm_eq : ‖(Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ)‖ = ‖hg0_L2.toLp g0‖ := by
  rw [(Lp.fourierTransformₗᵢ R3 ℂ).symm.norm_map]
  have hmult : hgτ_L2.toLp gτ = schrodMultL2 τ (hg0_L2.toLp g0) := by
   apply Lp.ext
   filter_upwards [hgτ_L2.coeFn_toLp, schrodMultL2_coeFn τ (hg0_L2.toLp g0), hg0_L2.coeFn_toLp] with ξ h1 h2 h3
   rw [h1, h2, h3]
  rw [hmult, (schrodMultL2 τ).norm_map]
 have h1 : ∫⁻ x, ENNReal.ofReal (‖schrodSchwartzD1 ψ j τ x‖ ^ 2) =
   ENNReal.ofReal (‖hg0_L2.toLp g0‖ ^ 2) := by
  rw [← hnorm_eq]
  have hcongr : ∫⁻ x, ENNReal.ofReal (‖schrodSchwartzD1 ψ j τ x‖ ^ 2) =
    ∫⁻ x, ENNReal.ofReal (‖(((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) x‖ ^ 2) := by
   refine lintegral_congr_ae ?_
   filter_upwards [hae] with x hx; rw [hx]
  rw [hcongr]
  have hlp : eLpNorm (((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) 2 volume =
    (∫⁻ x, ENNReal.ofReal (‖(((Lp.fourierTransformₗᵢ R3 ℂ).symm (hgτ_L2.toLp gτ) : L2R3) : R3 → ℂ) x‖ ^ 2)) ^ (1 / 2 : ℝ) := by
   rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
   simp only [ENNReal.toReal_ofNat]
   congr 1; refine lintegral_congr fun x => ?_
   rw [← ofReal_norm, ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
  rw [Lp.norm_def, ENNReal.ofReal_pow toReal_nonneg,
   ofReal_toReal (Lp.eLpNorm_ne_top _), hlp, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
 rw [← ofReal_integral_eq_lintegral_ofReal hmem.norm.integrable_sq
  (of_forall fun _ => sq_nonneg _)] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)).mp h1

lemma laplacian_eq_sum_second_coord_deriv {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
  Δ u x = ∑ j : Fin 3,
   deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • single j 1) +
    r • single j 1)) 0) 0 := by
 have hlap := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
  (EuclideanSpace.basisFun (Fin 3) ℝ)) x
 rw [hlap]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [EuclideanSpace.basisFun_apply]
 set v : R3 := single j 1
 rw [iteratedFDeriv_two_apply]
 have h1 : ∀ y : R3, deriv (fun r : ℝ => u (y + r • v)) 0 = fderiv ℝ u y v := fun y => by
  have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
   simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
  have hfd : HasFDerivAt u (fderiv ℝ u y) (y + (0 : ℝ) • v) := by
   rw [zero_smul, add_zero]
   exact (hu.differentiable (by norm_num) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv
 simp_rw [h1]
 have hfd_u : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
 have hline : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
 have hfd2 : HasFDerivAt (fun y : R3 => fderiv ℝ u y v)
   ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ u) x)) (x + (0 : ℝ) • v) := by
  rw [zero_smul, add_zero]
  exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
   (hfd_u.differentiable (by simp) x).hasFDerivAt
 have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ u (x + s • v) v)
   (fderiv ℝ (fderiv ℝ u) x v v) 0 := by
  simpa [Function.comp_def] using hfd2.comp_hasDerivAt 0 hline
 exact hcomp.deriv.symm

lemma hasCompactSupport_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R3 → F} (hf : HasCompactSupport f) (v : R3) :
  HasCompactSupport (fun x => fderiv ℝ f x v) :=
 (hf.fderiv ℝ).comp_left (g := fun L : R3 →L[ℝ] F => L v) rfl

lemma contDiff_one_fderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : R3 → F} (hf : ContDiff ℝ 2 f) (v : R3) :
  ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
 (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma ibp_line_twice {g u : R3 → ℂ} (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g)
  (hu : ContDiff ℝ 2 u) (j : Fin 3) (x₀ : R3) :
  ∫ t : ℝ, g (x₀ + t • single j (1 : ℝ)) *
    fderiv ℝ (fun y => fderiv ℝ u y (single j (1 : ℝ)))
     (x₀ + t • single j (1 : ℝ)) (single j (1 : ℝ)) =
  ∫ t : ℝ, fderiv ℝ (fun y => fderiv ℝ g y (single j (1 : ℝ)))
     (x₀ + t • single j (1 : ℝ)) (single j (1 : ℝ)) *
    u (x₀ + t • single j (1 : ℝ)) := by
 set v : R3 := single j (1 : ℝ)
 let dg : R3 → ℂ := fun y => fderiv ℝ g y v
 let d2g : R3 → ℂ := fun y => fderiv ℝ dg y v
 let du : R3 → ℂ := fun y => fderiv ℝ u y v
 let d2u : R3 → ℂ := fun y => fderiv ℝ du y v
 have hdg_cd : ContDiff ℝ 1 dg := contDiff_one_fderiv_apply hg v
 have hdu_cd : ContDiff ℝ 1 du := contDiff_one_fderiv_apply hu v
 have hdg_cont : Continuous dg := hdg_cd.continuous
 have hd2g_cont : Continuous d2g := (hdg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hdu_cont : Continuous du := hdu_cd.continuous
 have hd2u_cont : Continuous d2u := (hdu_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hdg_supp : HasCompactSupport dg := hasCompactSupport_fderiv_apply hg_supp v
 have hd2g_supp : HasCompactSupport d2g := hasCompactSupport_fderiv_apply hdg_supp v
 let a : ℝ → ℂ := fun t => g (x₀ + t • v)
 let a' : ℝ → ℂ := fun t => dg (x₀ + t • v)
 let a'' : ℝ → ℂ := fun t => d2g (x₀ + t • v)
 let b : ℝ → ℂ := fun t => u (x₀ + t • v)
 let b' : ℝ → ℂ := fun t => du (x₀ + t • v)
 let b'' : ℝ → ℂ := fun t => d2u (x₀ + t • v)
 have hline_at : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x₀ + s • v) v t := fun t => by
  simpa using (hasDerivAt_id t).smul_const v |>.const_add x₀
 have ha_der : ∀ t, HasDerivAt a (a' t) t := fun t =>
  (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have ha'_der : ∀ t, HasDerivAt a' (a'' t) t := fun t =>
  (hdg_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hb_der : ∀ t, HasDerivAt b (b' t) t := fun t =>
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hb'_der : ∀ t, HasDerivAt b' (b'' t) t := fun t =>
  (hdu_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hline_at t)
 have hsupp_slice : ∀ {φ : R3 → ℂ}, HasCompactSupport φ → HasCompactSupport (fun t : ℝ => φ (x₀ + t • v)) := by
  intro φ hφ
  obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : R3)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0 + ‖x₀‖)) (b := max R 0 + ‖x₀‖)) ?_
  intro t ht
  have hmem : x₀ + t • v ∈ tsupport φ := subset_tsupport φ ht
  have hleR : ‖x₀ + t • v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have habs : |t| ≤ ‖x₀ + t • v‖ + ‖x₀‖ := by
   have h1 : |t| = ‖t • v‖ := by
    rw [norm_smul, norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
   calc |t| = ‖t • v‖ := h1
    _ = ‖(x₀ + t • v) - x₀‖ := by congr 1; abel
    _ ≤ ‖x₀ + t • v‖ + ‖x₀‖ := norm_sub_le (x₀ + t • v) x₀
  exact abs_le.mp (by linarith [le_max_left R 0])
 have hcont_line : Continuous (fun t : ℝ => x₀ + t • v) := continuous_const.add (continuous_id.smul continuous_const)
 have ha_supp : HasCompactSupport a := hsupp_slice hg_supp
 have ha'_supp : HasCompactSupport a' := hsupp_slice hdg_supp
 have ha''_supp : HasCompactSupport a'' := hsupp_slice hd2g_supp
 have step1 : ∫ t : ℝ, a t * b'' t = - ∫ t : ℝ, a' t * b' t :=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (fun t _ => ha_der t) (fun t _ => hb'_der t)
   (((hg.continuous.comp hcont_line).mul (hd2u_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
   (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
   (((hg.continuous.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha_supp.mul_right)
 have step2 : ∫ t : ℝ, a' t * b' t = - ∫ t : ℝ, a'' t * b t :=
  MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
   (fun t _ => ha'_der t) (fun t _ => hb_der t)
   (((hdg_cont.comp hcont_line).mul (hdu_cont.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
   (((hd2g_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha''_supp.mul_right)
   (((hdg_cont.comp hcont_line).mul (hu.continuous.comp hcont_line)).integrable_of_hasCompactSupport ha'_supp.mul_right)
 rw [step1, step2, neg_neg]

lemma ibp_coord_twice_3d {g u : R3 → ℂ} (hg : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g)
  (hu : ContDiff ℝ 2 u) (j : Fin 3) :
  ∫ x : R3, g x *
    deriv (fun s : ℝ => deriv (fun r : ℝ => u ((x + s • single j 1) +
     r • single j 1)) 0) 0 =
  ∫ x : R3,
    deriv (fun s : ℝ => deriv (fun r : ℝ => g ((x + s • single j 1) +
     r • single j 1)) 0) 0 * u x := by
 set v : R3 := single j (1 : ℝ)
 have hd1 : ∀ (f : R3 → ℂ), ContDiff ℝ 1 f → ∀ y : R3,
   deriv (fun r : ℝ => f (y + r • v)) 0 = fderiv ℝ f y v := fun f hf y => by
  have hline : HasDerivAt (fun r : ℝ => y + r • v) v 0 := by
   simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
  have hfd : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
   rw [zero_smul, add_zero]; exact (hf.differentiable (by simp) y).hasFDerivAt
  exact (hfd.comp_hasDerivAt 0 hline).deriv
 have hd2 : ∀ (f : R3 → ℂ), ContDiff ℝ 2 f → ∀ y : R3,
   deriv (fun s : ℝ => deriv (fun r : ℝ => f ((y + s • v) + r • v)) 0) 0 =
    fderiv ℝ (fun z => fderiv ℝ f z v) y v := fun f hf y => by
  simp_rw [hd1 f (hf.of_le (by norm_num))]
  exact hd1 (fun z => fderiv ℝ f z v) (contDiff_one_fderiv_apply hf v) y
 simp_rw [hd2 u hu, hd2 g hg]
 have hdg_cd : ContDiff ℝ 1 (fun y => fderiv ℝ g y v) := contDiff_one_fderiv_apply hg v
 have hdu_cd : ContDiff ℝ 1 (fun y => fderiv ℝ u y v) := contDiff_one_fderiv_apply hu v
 have hd2g_cont : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) y v) :=
  (hdg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hd2u_cont : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ u z v) y v) :=
  (hdu_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hd2g_supp : HasCompactSupport (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) y v) :=
  hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply hg_supp v) v
 have hint_lhs : Integrable (fun x : R3 => g x * fderiv ℝ (fun z => fderiv ℝ u z v) x v) volume :=
  (hg.continuous.mul hd2u_cont).integrable_of_hasCompactSupport (hg_supp.mul_right)
 have hint_rhs : Integrable (fun x : R3 => fderiv ℝ (fun z => fderiv ℝ g z v) x v * u x) volume :=
  (hd2g_cont.mul hu.continuous).integrable_of_hasCompactSupport (hd2g_supp.mul_right)
 let e_j : R3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
   (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
 have he_mp : MeasurePreserving e_j (volume : Measure R3) ((volume : Measure ℝ).prod volume) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
   (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
 have hrewrite : ∀ (F : R3 → ℂ), Integrable F volume →
   ∫ x : R3, F x = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, F (e_j.symm (t, y)) := fun F hF => by
  rw [← he_mp.symm.integral_comp e_j.symm.measurableEmbedding F]
  have hF' : Integrable (fun p : ℝ × (Fin 2 → ℝ) => F (e_j.symm p)) (volume.prod volume) :=
   (he_mp.symm.integrable_comp_emb e_j.symm.measurableEmbedding).mpr hF
  rw [integral_prod_symm _ hF']
 rw [hrewrite _ hint_lhs, hrewrite _ hint_rhs]
 refine integral_congr_ae (of_forall fun y => ?_)
 have hslice : ∀ t : ℝ, e_j.symm (t, y) = e_j.symm (0, y) + t • v := fun t => by
  ext i
  dsimp only [e_j, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
   MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp,
   MeasurableEquiv.piFinSuccAbove_symm_apply]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  ·subst hij; simp [v]
  ·obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
   simp [v, Fin.succAbove_ne]
 have hL : ∫ t : ℝ, g (e_j.symm (t, y)) * fderiv ℝ (fun z => fderiv ℝ u z v) (e_j.symm (t, y)) v =
   ∫ t : ℝ, g (e_j.symm (0, y) + t • v) * fderiv ℝ (fun z => fderiv ℝ u z v) (e_j.symm (0, y) + t • v) v :=
  integral_congr_ae (of_forall fun t => by dsimp only; rw [hslice t])
 have hR : ∫ t : ℝ, fderiv ℝ (fun z => fderiv ℝ g z v) (e_j.symm (t, y)) v * u (e_j.symm (t, y)) =
   ∫ t : ℝ, fderiv ℝ (fun z => fderiv ℝ g z v) (e_j.symm (0, y) + t • v) v * u (e_j.symm (0, y) + t • v) :=
  integral_congr_ae (of_forall fun t => by dsimp only; rw [hslice t])
 dsimp only
 rw [hL, hR]
 exact ibp_line_twice hg hg_supp hu j (e_j.symm (0, y))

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
 simp only [cutoffBump, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_eq_abs,
  abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
 exact hx

lemma cutoffFun_eq_zero_of_le_norm {R : ℝ} (hR : 0 < R) {x : R3} (hx : 2 * R ≤ ‖x‖) :
  cutoffFun R x = 0 := by
 apply cutoffBump.zero_of_le_dist
 simp only [cutoffBump, dist_zero_right, norm_smul, norm_eq_abs, abs_inv, abs_of_pos hR,
  le_inv_mul_iff₀ hR]
 linarith

lemma hasCompactSupport_cutoffFun {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffFun R) := by
 refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) (2 * R)) ?_
 intro x hx
 simp only [Metric.mem_closedBall, dist_zero_right]
 by_contra hgt; push Not at hgt
 exact hx (cutoffFun_eq_zero_of_le_norm hR hgt.le)

lemma cutoffFun_deriv_eq_zero_of_not_annulus {R : ℝ} (hR : 0 < R) (j : Fin 3) {x : R3}
  (hor : ‖x‖ < R ∨ 2 * R < ‖x‖) :
  deriv (fun s : ℝ => cutoffFun R (x + s • single j (1 : ℝ))) 0 = 0 ∧
  deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • single j (1 : ℝ)) +
   r • single j (1 : ℝ))) 0) 0 = 0 := by
 set v : R3 := single j (1 : ℝ)
 have hev_const : ∃ c : ℝ, cutoffFun R =ᶠ[𝓝 x] fun _ => c := by
  rcases hor with hlt | hgt
  ·refine ⟨1, Filter.eventually_of_mem
    ((Metric.isOpen_ball (x := (0 : R3)) (ε := R)).mem_nhds
     (by simpa [Metric.mem_ball, dist_zero_right] using hlt)) fun y hy => ?_⟩
   exact cutoffFun_eq_one_of_norm_le hR (by rw [Metric.mem_ball, dist_zero_right] at hy; exact hy.le)
  ·refine ⟨0, Filter.eventually_of_mem
    ((Metric.isClosed_closedBall (x := (0 : R3)) (ε := 2 * R)).isOpen_compl.mem_nhds
     (by simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr hgt])) fun y hy => ?_⟩
   exact cutoffFun_eq_zero_of_le_norm hR (by simp [Metric.mem_closedBall, dist_zero_right] at hy; linarith)
 obtain ⟨c, hc⟩ := hev_const
 have hd1_zero : ∀ᶠ y in 𝓝 x, deriv (fun s : ℝ => cutoffFun R (y + s • v)) 0 = 0 := by
  filter_upwards [hc.eventually_nhds] with y hy
  have h1 : (fun s : ℝ => cutoffFun R (y + s • v)) =ᶠ[𝓝 (0 : ℝ)] fun _ => c := by
   have hcont : Tendsto (fun s : ℝ => y + s • v) (𝓝 (0 : ℝ)) (𝓝 (y + (0 : ℝ) • v)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
   rw [zero_smul, add_zero] at hcont
   exact hcont.eventually hy
  rw [h1.deriv_eq, deriv_const]
 refine ⟨hd1_zero.self_of_nhds, ?_⟩
 have h2 : (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • v) + r • v)) 0) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
  have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • v)) :=
   (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  rw [zero_smul, add_zero] at hcont
  exact hcont.eventually hd1_zero
 rw [h2.deriv_eq, deriv_const]

lemma cutoffFun_deriv_bounds :
  ∃ M : ℝ, 0 < M ∧ ∀ (R : ℝ), 0 < R → ∀ (j : Fin 3) (x : R3),
   (‖x‖ < R ∨ 2 * R < ‖x‖ →
    deriv (fun s : ℝ => cutoffFun R (x + s • single j (1 : ℝ))) 0 = 0 ∧
    deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • single j (1 : ℝ)) +
     r • single j (1 : ℝ))) 0) 0 = 0) ∧
   |deriv (fun s : ℝ => cutoffFun R (x + s • single j (1 : ℝ))) 0| ≤ M / R ∧
   |deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • single j (1 : ℝ)) +
    r • single j (1 : ℝ))) 0) 0| ≤ M / R ^ 2 := by
 have hχ_cd : ContDiff ℝ 2 cutoffBump := cutoffBump.contDiff (n := 2)
 have hbd1 : ∀ j : Fin 3, ∃ M : ℝ, ∀ y : R3, |fderiv ℝ cutoffBump y (single j (1 : ℝ))| ≤ M := by
  intro j
  have hc : Continuous (fun y : R3 => fderiv ℝ cutoffBump y (single j (1 : ℝ))) :=
   (contDiff_one_fderiv_apply hχ_cd (single j (1 : ℝ))).continuous
  have hsupp : HasCompactSupport (fun y : R3 => fderiv ℝ cutoffBump y (single j (1 : ℝ))) :=
   hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport _
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
  exact ⟨M, fun y => by simpa [norm_eq_abs] using hM y⟩
 have hbd2 : ∀ j : Fin 3, ∃ M : ℝ, ∀ y : R3,
   |fderiv ℝ (fun z => fderiv ℝ cutoffBump z (single j (1 : ℝ))) y
    (single j (1 : ℝ))| ≤ M := by
  intro j
  set v : R3 := single j (1 : ℝ)
  have hd1_cd : ContDiff ℝ 1 (fun z => fderiv ℝ cutoffBump z v) := contDiff_one_fderiv_apply hχ_cd v
  have hc : Continuous (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) y v) :=
   (hd1_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsupp : HasCompactSupport (fun y : R3 => fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) y v) :=
   hasCompactSupport_fderiv_apply (hasCompactSupport_fderiv_apply cutoffBump.hasCompactSupport v) v
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
  exact ⟨M, fun y => by simpa [norm_eq_abs] using hM y⟩
 choose M1 hM1 using hbd1
 choose M2 hM2 using hbd2
 set M : ℝ := max 1 (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun j : Fin 3 => max (M1 j) (M2 j))
 have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
 have hM1_le : ∀ j : Fin 3, M1 j ≤ M := fun j =>
  (le_max_left _ _).trans ((Finset.le_sup' (fun k : Fin 3 => max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
 have hM2_le : ∀ j : Fin 3, M2 j ≤ M := fun j =>
  (le_max_right _ _).trans ((Finset.le_sup' (fun k : Fin 3 => max (M1 k) (M2 k)) (Finset.mem_univ j)).trans (le_max_right _ _))
 refine ⟨M, hM_pos, fun R hR j x => ?_⟩
 set v : R3 := single j (1 : ℝ)
 have hd1_eq : ∀ y : R3, deriv (fun s : ℝ => cutoffFun R (y + s • v)) 0 =
   R⁻¹ * fderiv ℝ cutoffBump (R⁻¹ • y) v := fun y => by
  have hline : HasDerivAt (fun s : ℝ => R⁻¹ • (y + s • v)) (R⁻¹ • v) 0 := by
   have h1 : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add y
   exact h1.const_smul R⁻¹
  have hfd : HasFDerivAt cutoffBump (fderiv ℝ cutoffBump (R⁻¹ • y)) (R⁻¹ • (y + (0 : ℝ) • v)) := by
   rw [zero_smul, add_zero]; exact (hχ_cd.differentiable (by norm_num) _).hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hline
  change deriv (cutoffBump ∘ fun s : ℝ => R⁻¹ • (y + s • v)) 0 = _
  rw [hcomp.deriv, map_smul, smul_eq_mul]
 have hd2_eq : deriv (fun s : ℝ => deriv (fun r : ℝ => cutoffFun R ((x + s • v) + r • v)) 0) 0 =
   R⁻¹ * R⁻¹ * fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x) v := by
  simp_rw [hd1_eq]
  have hline : HasDerivAt (fun s : ℝ => R⁻¹ • (x + s • v)) (R⁻¹ • v) 0 := by
   have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
   exact h1.const_smul R⁻¹
  have hd1_cd : ContDiff ℝ 1 (fun z => fderiv ℝ cutoffBump z v) := contDiff_one_fderiv_apply hχ_cd v
  have hfd2 : HasFDerivAt (fun z : R3 => fderiv ℝ cutoffBump z v)
    (fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x))
    (R⁻¹ • (x + (0 : ℝ) • v)) := by
   rw [zero_smul, add_zero]
   exact (hd1_cd.differentiable (by simp) _).hasFDerivAt
  have hcomp := (hfd2.comp_hasDerivAt 0 hline).const_mul R⁻¹
  have hval : R⁻¹ * (fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x) (R⁻¹ • v)) =
    R⁻¹ * R⁻¹ * fderiv ℝ (fun z => fderiv ℝ cutoffBump z v) (R⁻¹ • x) v := by
   rw [map_smul, smul_eq_mul]; ring
  rw [← hval]
  exact hcomp.deriv
 refine ⟨fun hor => cutoffFun_deriv_eq_zero_of_not_annulus hR j hor, ?_, ?_⟩
 ·rw [hd1_eq x, abs_mul, abs_inv, abs_of_pos hR, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hM1 j _).trans (hM1_le j)) hR.le
 ·rw [hd2_eq, abs_mul, abs_mul, abs_inv, abs_of_pos hR, ← sq, inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hM2 j _).trans (hM2_le j)) (sq_nonneg R)


lemma continuous_schrodSchwartz_x (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  Continuous (schrodSchwartz ψ τ) := by
 have h : schrodSchwartz ψ τ = uncurry (schrodSchwartz ψ) ∘ Prod.mk τ := rfl
 rw [h]
 exact (continuous_schrodSchwartz ψ).comp (Continuous.prodMk_right τ)

lemma continuous_schrodSchwartzD1_x (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) :
  Continuous (schrodSchwartzD1 ψ j τ) := by
 have h : schrodSchwartzD1 ψ j τ = uncurry (schrodSchwartzD1 ψ j) ∘ Prod.mk τ := rfl
 rw [h]
 exact (continuous_schrodSchwartzD1 ψ j).comp (Continuous.prodMk_right τ)

lemma continuous_schrodSchwartzDt_x (ψ : SchwartzMap R3 ℂ) (τ : ℝ) :
  Continuous (schrodSchwartzDt ψ τ) := by
 have h : schrodSchwartzDt ψ τ = uncurry (schrodSchwartzDt ψ) ∘ Prod.mk τ := rfl
 rw [h]
 exact (continuous_schrodSchwartzDt ψ).comp (Continuous.prodMk_right τ)

noncomputable def cutoffD1 (R : ℝ) (j : Fin 3) (x : R3) : ℝ :=
 deriv (fun a : ℝ => cutoffFun R (x + a • single j (1 : ℝ))) 0

noncomputable def cutoffD2 (R : ℝ) (j : Fin 3) (x : R3) : ℝ :=
 deriv (fun a : ℝ => cutoffD1 R j (x + a • single j (1 : ℝ))) 0

lemma cutoffD1_eq_fderiv (R : ℝ) (j : Fin 3) (x : R3) :
  cutoffD1 R j x = fderiv ℝ (cutoffFun R) x (single j (1 : ℝ)) := by
 set v : R3 := single j (1 : ℝ)
 have hline : HasDerivAt (fun a : ℝ => x + a • v) v 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
 have hfd : HasFDerivAt (cutoffFun R) (fderiv ℝ (cutoffFun R) x) (x + (0 : ℝ) • v) := by
  rw [zero_smul, add_zero]; exact ((contDiff_cutoffFun R).differentiable (by norm_num) x).hasFDerivAt
 exact (hfd.comp_hasDerivAt 0 hline).deriv


/- ### Section: One-Sided Small Linear Strichartz Scattering -/

lemma sobolev_3d_L10_compact (f : R3 → ℂ) (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f) :
  ∫ x : R3, ‖f x‖ ^ 10 ≤
   (20 / 3 : ℝ) ^ 10 *
   (∑ j : Fin 3, (∫ x : R3, ‖fderiv ℝ f x (single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ^ 10 := by
 have hf_lim : Tendsto f (cocompact R3) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf_cs.isCompact.compl_mem_cocompact] with x hx
  exact (image_eq_zero_of_notMem_tsupport hx).symm
 have hf_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R3, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf_cs.isCompact.exists_bound_of_continuousOn hf_cd.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  ·exact (hC x hx).trans (le_max_left _ _)
  ·rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
 have hsupp_norm : HasCompactSupport (fun x : R3 => ‖f x‖ ^ (3 * (30 / 13 : ℝ) / (3 - 30 / 13))) := by
  refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
  by_contra hnot
  have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hnot
  simp only [Function.mem_support, h0, norm_zero] at hx
  exact hx (Real.zero_rpow (by norm_num))
 have hf_int_q : Integrable (fun x : R3 => ‖f x‖ ^ (3 * (30 / 13 : ℝ) / (3 - 30 / 13))) volume :=
  (hf_cd.continuous.norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport hsupp_norm
 have hdj_zero : ∀ j : Fin 3, ∀ x : R3, x ∉ tsupport f → fderiv ℝ f x (single j 1) = 0 := by
  intro j x hnot
  have hev : f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
   filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
   exact image_eq_zero_of_notMem_tsupport hy
  rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℂ) x).fderiv]; rfl
 have hdj_cont : ∀ j : Fin 3, Continuous (fun x : R3 => fderiv ℝ f x (single j 1)) := fun j =>
  (hf_cd.continuous_fderiv (by simp)).clm_apply continuous_const
 have hdj_int_1 : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ f x (single j 1)‖) volume := fun j => by
  have hcs : HasCompactSupport (fun x : R3 => ‖fderiv ℝ f x (single j 1)‖) := by
   refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
   by_contra hnot; simp [hdj_zero j x hnot] at hx
  exact (hdj_cont j).norm.integrable_of_hasCompactSupport hcs
 have hdj_int_p : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ f x (single j 1)‖ ^ (30 / 13 : ℝ)) volume := fun j => by
  have hcs : HasCompactSupport (fun x : R3 => ‖fderiv ℝ f x (single j 1)‖ ^ (30 / 13 : ℝ)) := by
   refine HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun x hx => ?_
   by_contra hnot
   simp only [Function.mem_support, hdj_zero j x hnot, norm_zero] at hx
   exact hx (Real.zero_rpow (by norm_num))
  exact ((hdj_cont j).norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport hcs
 have h := sobolev_3d_C1 (p := 30 / 13) (by norm_num) (by norm_num) f hf_cd hf_lim hf_bdd hf_int_q hdj_int_1 hdj_int_p
 have h10 : (3 * (30 / 13 : ℝ) / (3 - 30 / 13)) = 10 := by norm_num
 have h203 : (2 * (30 / 13 : ℝ) / (3 - 30 / 13)) = 20 / 3 := by norm_num
 have hinv : (1 / (30 / 13 : ℝ)) = 13 / 30 := by norm_num
 rw [h10, h203, hinv] at h
 have hlhs : (∫ x : R3, ‖f x‖ ^ (10 : ℝ)) = ∫ x : R3, ‖f x‖ ^ 10 :=
  integral_congr_ae (of_forall fun x => rpow_natCast _ 10)
 rw [hlhs] at h
 exact_mod_cast h

lemma sobolev_3d_L10_v (v : R3 → ℂ) (hv_cd : ContDiff ℝ 1 v)
  (hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : R3, ‖v x‖ ≤ M)
  (hv_L2 : Integrable (fun x : R3 => ‖v x‖ ^ 2) volume) :
  ∫⁻ x : R3, ENNReal.ofReal (‖v x‖ ^ 10) ≤
   ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
    (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) := by
 by_cases htop : ∃ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ)) = ⊤
 ·obtain ⟨j, hj⟩ := htop
  have hsum_top' : ∑ k : Fin 3, (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single k 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) = ⊤ := by
   rw [eq_top_iff]
   have hle := Finset.single_le_sum (f := fun k : Fin 3 =>
     (∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single k 1)‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ))
     (fun _ _ => by positivity) (Finset.mem_univ j)
   rw [hj, top_rpow_of_pos (by norm_num)] at hle
   exact hle
  rw [hsum_top', ENNReal.mul_top (ofReal_pos.mpr (by positivity)).ne']
  exact le_top
 push Not at htop
 have hfin : ∀ j : Fin 3, ∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ)) < ⊤ :=
  fun j => lt_top_iff_ne_top.mpr (htop j)
 obtain ⟨M_v, hMv_nn, hMv⟩ := hv_bdd
 obtain ⟨M_c, hMc_pos, hMc⟩ := cutoffFun_deriv_bounds
 have hv_p : Integrable (fun x : R3 => ‖v x‖ ^ (30 / 13 : ℝ)) volume := by
  refine (hv_L2.const_mul (M_v ^ (4 / 13 : ℝ))).mono'
   (hv_cd.continuous.norm.rpow_const fun _ => Or.inr (by norm_num)).aestronglyMeasurable
   (of_forall fun x => ?_)
  rw [norm_of_nonneg (rpow_nonneg (norm_nonneg _) _)]
  by_cases h0 : ‖v x‖ = 0
  ·rw [h0, Real.zero_rpow (by norm_num)]; positivity
  ·have hpos : 0 < ‖v x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
   have h1 : ‖v x‖ ^ (30 / 13 : ℝ) = ‖v x‖ ^ (4 / 13 : ℝ) * ‖v x‖ ^ 2 := by
    rw [← rpow_natCast ‖v x‖ 2, ← rpow_add hpos]; norm_num
   rw [h1]
   exact mul_le_mul_of_nonneg_right (rpow_le_rpow (norm_nonneg _) (hMv x) (by norm_num)) (sq_nonneg _)
 set V : ℝ := (∫ x : R3, ‖v x‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)
 have hV_nn : 0 ≤ V := rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _
 let Rn : ℕ → ℝ := fun n => (n : ℝ) + 1
 have hRn_pos : ∀ n : ℕ, 0 < Rn n := fun n => by dsimp only [Rn]; positivity
 let vn : ℕ → R3 → ℂ := fun n x => ((cutoffFun (Rn n) x : ℝ) : ℂ) * v x
 have hvn_cd : ∀ n : ℕ, ContDiff ℝ 1 (vn n) := fun n =>
  ((Complex.ofRealCLM.contDiff.comp (contDiff_cutoffFun (Rn n))).of_le (by norm_num)).mul hv_cd
 have hvn_cs : ∀ n : ℕ, HasCompactSupport (vn n) := fun n => by
  refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_cutoffFun (hRn_pos n)).isCompact fun x hx => ?_
  by_contra hnot
  have h0 : cutoffFun (Rn n) x = 0 := image_eq_zero_of_notMem_tsupport hnot
  simp [vn, h0] at hx
 have hvn_fderiv : ∀ n : ℕ, ∀ j : Fin 3, ∀ x : R3,
   ‖fderiv ℝ (vn n) x (single j 1)‖ ≤
    ‖fderiv ℝ v x (single j 1)‖ + (M_c / Rn n) * ‖v x‖ := by
  intro n j x
  have hd_cut : DifferentiableAt ℝ (cutoffFun (Rn n)) x :=
   ((contDiff_cutoffFun (Rn n)).differentiable (by norm_num)) x
  have hd_v : DifferentiableAt ℝ v x := (hv_cd.differentiable one_ne_zero) x
  have hfd_c : HasFDerivAt (fun y : R3 => ((cutoffFun (Rn n) y : ℝ) : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ (cutoffFun (Rn n)) x)) x :=
   Complex.ofRealCLM.hasFDerivAt.comp x hd_cut.hasFDerivAt
  have hprod := hfd_c.mul hd_v.hasFDerivAt
  have hfeq : fderiv ℝ (vn n) x (single j 1) =
    ((cutoffFun (Rn n) x : ℝ) : ℂ) * fderiv ℝ v x (single j 1) +
     ((fderiv ℝ (cutoffFun (Rn n)) x (single j 1) : ℝ) : ℂ) * v x := by
   change fderiv ℝ ((fun y => ((cutoffFun (Rn n) y : ℝ) : ℂ)) * v) x (single j 1) = _
   rw [hprod.fderiv]; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Function.comp_apply]; ring
  rw [hfeq]
  have h1 := norm_add_le (((cutoffFun (Rn n) x : ℝ) : ℂ) * fderiv ℝ v x (single j 1))
   (((fderiv ℝ (cutoffFun (Rn n)) x (single j 1) : ℝ) : ℂ) * v x)
  have h2 : ‖((cutoffFun (Rn n) x : ℝ) : ℂ) * fderiv ℝ v x (single j 1)‖ ≤ ‖fderiv ℝ v x (single j 1)‖ := by
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffFun_nonneg _ _)]
   exact mul_le_of_le_one_left (norm_nonneg _) (cutoffFun_le_one _ _)
  have h3 : ‖((fderiv ℝ (cutoffFun (Rn n)) x (single j 1) : ℝ) : ℂ) * v x‖ ≤ (M_c / Rn n) * ‖v x‖ := by
   rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← cutoffD1_eq_fderiv (Rn n) j x]
   exact mul_le_mul_of_nonneg_right (hMc (Rn n) (hRn_pos n) j x).2.1 (norm_nonneg _)
  linarith
 let D : Fin 3 → ℝ := fun j =>
  ((∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ))).toReal) ^ (13 / 30 : ℝ)
 have hD_nn : ∀ j, 0 ≤ D j := fun j => rpow_nonneg toReal_nonneg _
 have hvn_bound : ∀ n : ℕ,
   ∫⁻ x : R3, ENNReal.ofReal (‖vn n x‖ ^ 10) ≤
    ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, (D j + (M_c / Rn n) * V)) ^ 10) := by
  intro n
  have hsob := sobolev_3d_L10_compact (vn n) (hvn_cd n) (hvn_cs n)
  have hvn_int10 : Integrable (fun x : R3 => ‖vn n x‖ ^ 10) volume := by
   have hcs : HasCompactSupport (fun x : R3 => ‖vn n x‖ ^ 10) := by
    refine HasCompactSupport.of_support_subset_isCompact (hvn_cs n).isCompact fun x hx => ?_
    by_contra hnot; simp [image_eq_zero_of_notMem_tsupport hnot] at hx
   exact ((hvn_cd n).continuous.norm.pow 10).integrable_of_hasCompactSupport hcs
  rw [← ofReal_integral_eq_lintegral_ofReal hvn_int10 (of_forall fun _ => by positivity)]
  refine ofReal_le_ofReal (hsob.trans ?_)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
    rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) _) ?_ 10) (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  have hdj_int : Integrable (fun x : R3 => ‖fderiv ℝ (vn n) x (single j 1)‖ ^ (30 / 13 : ℝ)) volume := by
   have hcs : HasCompactSupport (fun x : R3 => ‖fderiv ℝ (vn n) x (single j 1)‖ ^ (30 / 13 : ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hvn_cs n).isCompact fun x hx => ?_
    by_contra hnot
    have hev : vn n =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
     filter_upwards [(isClosed_tsupport (vn n)).isOpen_compl.mem_nhds hnot] with y hy
     exact image_eq_zero_of_notMem_tsupport hy
    have h0 : fderiv ℝ (vn n) x (single j 1) = 0 := by rw [hev.fderiv_eq, (hasFDerivAt_const (0 : ℂ) x).fderiv]; rfl
    simp only [Function.mem_support, h0, norm_zero] at hx
    exact hx (Real.zero_rpow (by norm_num))
   exact (((((hvn_cd n).continuous_fderiv (by simp)).clm_apply continuous_const).norm).rpow_const
    fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport hcs
  have henn : ENNReal.ofReal ((∫ x : R3, ‖fderiv ℝ (vn n) x (single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ)) ≤
    ENNReal.ofReal (D j + (M_c / Rn n) * V) := by
   rw [← ofReal_rpow_of_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal hdj_int (of_forall fun _ => rpow_nonneg (norm_nonneg _) _)]
   have hpt : ∀ x : R3, ENNReal.ofReal (‖fderiv ℝ (vn n) x (single j 1)‖ ^ (30 / 13 : ℝ)) ≤
     (ENNReal.ofReal ‖fderiv ℝ v x (single j 1)‖ + ENNReal.ofReal ((M_c / Rn n) * ‖v x‖)) ^ (30 / 13 : ℝ) := fun x => by
    rw [← ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
     ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    exact ENNReal.rpow_le_rpow (ofReal_le_ofReal (hvn_fderiv n j x)) (by norm_num)
   have hm1 : AEMeasurable (fun x : R3 => ENNReal.ofReal ‖fderiv ℝ v x (single j 1)‖) volume :=
    (((hv_cd.continuous_fderiv (by simp)).clm_apply continuous_const).norm.measurable.ennreal_ofReal).aemeasurable
   have hm2 : AEMeasurable (fun x : R3 => ENNReal.ofReal ((M_c / Rn n) * ‖v x‖)) volume :=
    ((continuous_const.mul hv_cd.continuous.norm).measurable.ennreal_ofReal).aemeasurable
   have hmink := ENNReal.lintegral_Lp_add_le hm1 hm2 (by norm_num : (1 : ℝ) ≤ 30 / 13)
   rw [show (1 : ℝ) / (30 / 13) = 13 / 30 by norm_num] at hmink
   refine (ENNReal.rpow_le_rpow (lintegral_mono hpt) (by norm_num)).trans (hmink.trans ?_)
   have h1 : (∫⁻ x : R3, ENNReal.ofReal ‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) = ENNReal.ofReal (D j) := by
    have hcongr : ∫⁻ x : R3, ENNReal.ofReal ‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ) =
      ∫⁻ x : R3, ENNReal.ofReal (‖fderiv ℝ v x (single j 1)‖ ^ (30 / 13 : ℝ)) :=
     lintegral_congr fun x => ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)
    rw [hcongr, ← ofReal_toReal (hfin j).ne, ofReal_rpow_of_nonneg toReal_nonneg (by norm_num)]
   have h2 : (∫⁻ x : R3, ENNReal.ofReal ((M_c / Rn n) * ‖v x‖) ^ (30 / 13 : ℝ)) ^ (13 / 30 : ℝ) =
     ENNReal.ofReal ((M_c / Rn n) * V) := by
    have hcongr : ∫⁻ x : R3, ENNReal.ofReal ((M_c / Rn n) * ‖v x‖) ^ (30 / 13 : ℝ) =
      ENNReal.ofReal ((M_c / Rn n) ^ (30 / 13 : ℝ)) * ∫⁻ x : R3, ENNReal.ofReal (‖v x‖ ^ (30 / 13 : ℝ)) := by
     rw [← lintegral_const_mul' _ _ ofReal_ne_top]
     refine lintegral_congr fun x => ?_
     rw [ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ofReal_rpow_of_nonneg (by positivity) (by norm_num), ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hv_p (of_forall fun _ => rpow_nonneg (norm_nonneg _) _),
     ← ENNReal.ofReal_mul (by positivity), ofReal_rpow_of_nonneg (by positivity) (by norm_num),
     mul_rpow (by positivity) (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _),
     ← rpow_mul (by positivity), show (30 / 13 : ℝ) * (13 / 30) = 1 by norm_num, rpow_one]
   rw [h1, h2, ENNReal.ofReal_add (hD_nn j) (by positivity)]
  exact (ofReal_le_ofReal_iff (by positivity)).mp henn
 have hfatou : ∫⁻ x : R3, ENNReal.ofReal (‖v x‖ ^ 10) ≤
   atTop.liminf (fun n : ℕ => ∫⁻ x : R3, ENNReal.ofReal (‖vn n x‖ ^ 10)) := by
  have hpt : ∀ x : R3, ENNReal.ofReal (‖v x‖ ^ 10) = atTop.liminf (fun n : ℕ => ENNReal.ofReal (‖vn n x‖ ^ 10)) := fun x => by
   have hev : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (‖vn n x‖ ^ 10) = ENNReal.ofReal (‖v x‖ ^ 10) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
    have hle : ‖x‖ ≤ Rn n := by
     have h1 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
     have h2 : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
     dsimp only [Rn]; linarith
    simp only [vn, cutoffFun_eq_one_of_norm_le (hRn_pos n) hle, Complex.ofReal_one, one_mul]
   exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq.symm
  simp_rw [hpt]
  exact lintegral_liminf_le fun n => ((hvn_cd n).continuous.norm.pow 10).measurable.ennreal_ofReal
 have hrhs_lim : Tendsto (fun n : ℕ =>
   ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, (D j + (M_c / Rn n) * V)) ^ 10))
   atTop (𝓝 (ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10))) := by
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  have h1 : Tendsto (fun n : ℕ => M_c / Rn n * V) atTop (𝓝 0) := by
   have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
   have hmul := (hinv.const_mul M_c).mul_const V
   rw [mul_zero, zero_mul] at hmul
   exact hmul.congr fun n => by dsimp only [Rn]; ring
  have hsum : Tendsto (fun n : ℕ => ∑ j : Fin 3, (D j + (M_c / Rn n) * V)) atTop (𝓝 (∑ j : Fin 3, D j)) := by
   refine tendsto_finset_sum Finset.univ fun j _ => ?_
   simpa only [add_zero] using tendsto_const_nhds.add h1
  exact (hsum.pow 10).const_mul _
 have hle_sum : ∫⁻ x : R3, ENNReal.ofReal (‖v x‖ ^ 10) ≤
   ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10) := by
  calc ∫⁻ x : R3, ENNReal.ofReal (‖v x‖ ^ 10)
    ≤ atTop.liminf (fun n : ℕ => ∫⁻ x : R3, ENNReal.ofReal (‖vn n x‖ ^ 10)) := hfatou
   _ ≤ atTop.liminf (fun n : ℕ => ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, (D j + (M_c / Rn n) * V)) ^ 10)) :=
     Filter.liminf_le_liminf (of_forall hvn_bound)
   _ = ENNReal.ofReal ((20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10) := hrhs_lim.liminf_eq
 have hsum10 : (∑ j : Fin 3, D j) ^ 10 ≤ 3 ^ 10 * ∑ j : Fin 3, (D j) ^ 10 := by
  set m : ℝ := max (D 0) (max (D 1) (D 2))
  have hm_nn : 0 ≤ m := (hD_nn 0).trans (le_max_left _ _)
  have hsum_le : ∑ j : Fin 3, D j ≤ 3 * m := by
   rw [Fin.sum_univ_three]
   linarith [le_max_left (D 0) (max (D 1) (D 2)),
    (le_max_left (D 1) (D 2)).trans (le_max_right (D 0) _),
    (le_max_right (D 1) (D 2)).trans (le_max_right (D 0) _)]
  have hm10_le : m ^ 10 ≤ ∑ j : Fin 3, (D j) ^ 10 := by
   rw [Fin.sum_univ_three]; dsimp only [m]
   have h0 : 0 ≤ D 0 ^ 10 := pow_nonneg (hD_nn 0) 10
   have h1 : 0 ≤ D 1 ^ 10 := pow_nonneg (hD_nn 1) 10
   have h2 : 0 ≤ D 2 ^ 10 := pow_nonneg (hD_nn 2) 10
   rcases le_total (D 1) (D 2) with h12 | h21
   ·rw [max_eq_right h12]
    rcases le_total (D 0) (D 2) with h02 | h20
    ·rw [max_eq_right h02]; linarith
    ·rw [max_eq_left h20]; linarith
   ·rw [max_eq_left h21]
    rcases le_total (D 0) (D 1) with h01 | h10
    ·rw [max_eq_right h01]; linarith
    ·rw [max_eq_left h10]; linarith
  calc (∑ j : Fin 3, D j) ^ 10 ≤ (3 * m) ^ 10 := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => hD_nn j) hsum_le 10
   _ = 3 ^ 10 * m ^ 10 := by ring
   _ ≤ 3 ^ 10 * ∑ j : Fin 3, (D j) ^ 10 := mul_le_mul_of_nonneg_left hm10_le (by positivity)
 refine hle_sum.trans ((ofReal_le_ofReal (by
   calc (20 / 3 : ℝ) ^ 10 * (∑ j : Fin 3, D j) ^ 10
     ≤ (20 / 3 : ℝ) ^ 10 * (3 ^ 10 * ∑ j : Fin 3, (D j) ^ 10) := mul_le_mul_of_nonneg_left hsum10 (by positivity)
    _ = 20 ^ 10 * ∑ j : Fin 3, (D j) ^ 10 := by ring)).trans_eq ?_)
 rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun j _ => pow_nonneg (hD_nn j) 10]
 congr 1; refine Finset.sum_congr rfl fun j _ => ?_
 dsimp only [D]
 rw [← rpow_natCast (_ ^ (13 / 30 : ℝ)) 10, ← rpow_mul toReal_nonneg,
  show (13 / 30 : ℝ) * (10 : ℕ) = 13 / 3 by norm_num,
  ← ofReal_rpow_of_nonneg toReal_nonneg (by norm_num), ofReal_toReal (hfin j).ne]


lemma fderiv_schrodSchwartz_eq (ψ : SchwartzMap R3 ℂ) (j : Fin 3) (τ : ℝ) (x : R3) :
  fderiv ℝ (schrodSchwartz ψ τ) x (single j 1) = schrodSchwartzD1 ψ j τ x := by
 have hline : HasDerivAt (fun r : ℝ => x + r • single j 1) (single j 1) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const (single j 1) |>.const_add x
 have hfd : HasFDerivAt (schrodSchwartz ψ τ) (fderiv ℝ (schrodSchwartz ψ τ) x) (x + (0 : ℝ) • single j 1) := by
  rw [zero_smul, add_zero]
  exact ((contDiff_schrodSchwartz ψ τ).differentiable (by norm_num) x).hasFDerivAt
 have hder : HasDerivAt (fun r : ℝ => schrodSchwartz ψ τ (x + r • single j 1)) (fderiv ℝ (schrodSchwartz ψ τ) x (single j 1)) 0 := by
  simpa only [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
 exact hder.unique (hasDerivAt_schrodSchwartz_coord ψ j τ x)

lemma schrodSchwartz_eq_U (ψ : SchwartzMap R3 ℂ) (τ : ℝ) (x : R3) :
  schrodSchwartz ψ τ x = FourierTransform.fourierInv (fun ξ =>
   Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
    FourierTransform.fourier (ψ : R3 → ℂ) ξ) x := by
 rw [Real.fourierInv_eq]
 unfold schrodSchwartz schrodMult
 refine integral_congr_ae (of_forall fun ξ => ?_)
 rfl


lemma integrable_schrodSchwartz_L10_and_bound {Ch10 : ℝ} (hCh10_pos : 0 < Ch10)
  (hhom10 : ∀ (D : ℝ), 0 < D → ∀ (f : L2R3),
   (∫⁻ σ in Icc (-D) D, (L2LrNorm (30 / 13) (schrodL2 σ f)) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) ≤
    ENNReal.ofReal Ch10 * ENNReal.ofReal ‖f‖) (f₀ : SchwartzMap R3 ℂ) :
  Integrable (fun σ : ℝ => ∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10) volume ∧
   ∫ σ : ℝ, ∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10 ≤
    3 * 20 ^ 10 * Ch10 ^ 10 * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f₀ : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 5 := by
 let F₀ : SchwartzMap R3 ℂ := 𝓕 f₀
 set B₀ : ℝ := ∫ ξ : R3, ‖(F₀ : R3 → ℂ) ξ‖
 have hB₀_nn : 0 ≤ B₀ := integral_nonneg fun _ => norm_nonneg _
 have hB₀ : ∀ σ : ℝ, ∀ x : R3, ‖schrodSchwartz f₀ σ x‖ ≤ B₀ := fun σ x => by
  unfold schrodSchwartz
  refine (norm_integral_le_integral_norm _).trans (integral_mono ?_ F₀.integrable.norm fun ξ => ?_)
  ·refine F₀.integrable.norm.mono' ?_ (of_forall fun ξ => ?_)
   ·exact ((continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
     ((continuous_schrodMult _).mul F₀.continuous)).norm.aestronglyMeasurable
   ·rw [Real.norm_of_nonneg (norm_nonneg _), Circle.smul_def, smul_eq_mul, norm_mul, norm_mul,
     Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I, norm_schrodMult, one_mul, one_mul]
  ·rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul,
    Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I, norm_schrodMult, one_mul, one_mul]
 have hU_int_x : ∀ σ : ℝ, Integrable (fun x : R3 => ‖schrodSchwartz f₀ σ x‖ ^ 10) volume := fun σ => by
  have hmem : MemLp (schrodSchwartz f₀ σ) 2 volume :=
   (Lp.memLp (schrodL2 σ (f₀.toLp 2 volume))).ae_eq (schrodSchwartz_ae_eq f₀ σ)
  refine (hmem.norm.integrable_sq.const_mul (B₀ ^ 8)).mono'
   ((continuous_schrodSchwartz_x f₀ σ).norm.pow 10).aestronglyMeasurable (of_forall fun x => ?_)
  rw [norm_of_nonneg (by positivity)]
  calc ‖schrodSchwartz f₀ σ x‖ ^ 10 = ‖schrodSchwartz f₀ σ x‖ ^ 8 * ‖schrodSchwartz f₀ σ x‖ ^ 2 := by ring
   _ ≤ B₀ ^ 8 * ‖schrodSchwartz f₀ σ x‖ ^ 2 :=
     mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB₀ σ x) 8) (sq_nonneg _)
 have hD1_eq_L2 : ∀ j : Fin 3, ∀ σ : ℝ,
   (schrodL2 σ ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume) : R3 → ℂ) =ᵐ[volume]
   schrodSchwartzD1 f₀ j σ := by
  intro j σ
  let g : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)
  refine (schrodSchwartz_ae_eq g σ).trans (of_forall fun x => ?_)
  unfold schrodSchwartz schrodSchwartzD1
  refine integral_congr_ae (of_forall fun ξ => ?_)
  have hFg : ((𝓕 g : SchwartzMap R3 ℂ) : R3 → ℂ) ξ = ((2 * π * ξ j : ℝ) : ℂ) * Complex.I * ((𝓕 f₀ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ := by
   have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) f₀ = g := rfl
   have hsm := congr_arg (fun ψ : SchwartzMap R3 ℂ => ψ ξ) (SchwartzMap.fourier_lineDerivOp_eq f₀ (single j (1 : ℝ)))
   rw [hline] at hsm
   have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by simp [EuclideanSpace.inner_single_right]
   have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
    ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
   change (FourierTransform.fourier g : SchwartzMap R3 ℂ) ξ = _
   rw [hsm]
   simp only [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply htemp,
    h2, Complex.real_smul, smul_eq_mul]
   push_cast; ring
  dsimp only
  rw [hFg]; congr 1; ring
 have hfin_D : ∀ D : ℝ, 0 < D → ∫⁻ σ in Icc (-D) D, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) ≤
   ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
    ENNReal.ofReal ((Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10) := by
  intro D hD
  have hpt : ∀ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) ≤
    ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
     (∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartzD1 f₀ j σ x‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) := fun σ => by
   have hmem : MemLp (schrodSchwartz f₀ σ) 2 volume :=
    (Lp.memLp (schrodL2 σ (f₀.toLp 2 volume))).ae_eq (schrodSchwartz_ae_eq f₀ σ)
   have hsob := sobolev_3d_L10_v (schrodSchwartz f₀ σ) ((contDiff_schrodSchwartz f₀ σ).of_le (by norm_num))
    ⟨B₀, hB₀_nn, hB₀ σ⟩ hmem.norm.integrable_sq
   refine hsob.trans_eq ?_
   congr 1; refine Finset.sum_congr rfl fun j _ => ?_
   congr 1; refine lintegral_congr fun x => ?_
   rw [fderiv_schrodSchwartz_eq]
  have hm_j : ∀ j : Fin 3, AEMeasurable (fun σ : ℝ =>
    (∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartzD1 f₀ j σ x‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ)) (volume.restrict (Icc (-D) D)) := fun j =>
   ((ENNReal.continuous_ofReal.comp ((continuous_schrodSchwartzD1 f₀ j).norm.rpow_const
    fun _ => Or.inr (by norm_num))).measurable.lintegral_prod_right'.pow_const _).aemeasurable
  refine (setLIntegral_mono_ae' measurableSet_Icc (of_forall fun σ _ => hpt σ)).trans ?_
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_finsetSum' _ fun j _ => hm_j j]
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_)
  let gj : L2R3 := (SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume
  have hcongr : ∫⁻ σ in Icc (-D) D, (∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartzD1 f₀ j σ x‖ ^ (30 / 13 : ℝ))) ^ (13 / 3 : ℝ) =
    ∫⁻ σ in Icc (-D) D, (L2LrNorm (30 / 13) (schrodL2 σ gj)) ^ (10 : ℝ) := by
   refine lintegral_congr fun σ => ?_
   unfold L2LrNorm
   rw [← ENNReal.rpow_mul, show (1 : ℝ) / (30 / 13) * 10 = 13 / 3 by norm_num]
   congr 1
   exact (L2LrPow_eq_of_ae_eq (hD1_eq_L2 j σ)).symm
  rw [hcongr]
  have h1 := ENNReal.rpow_le_rpow (hhom10 D hD gj) (by norm_num : (0 : ℝ) ≤ 10)
  rw [← ENNReal.rpow_mul, show (1 / 10 : ℝ) * 10 = 1 by norm_num, ENNReal.rpow_one,
   ← ENNReal.ofReal_mul hCh10_pos.le, ofReal_rpow_of_nonneg (by positivity) (by norm_num),
   show (10 : ℝ) = (10 : ℕ) by norm_num, rpow_natCast] at h1
  exact h1
 have hlint_lt : ∫⁻ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) < ⊤ := by
  have hm_all : Measurable (fun σ : ℝ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10)) :=
   (ENNReal.continuous_ofReal.comp ((continuous_schrodSchwartz f₀).norm.pow 10)).measurable.lintegral_prod_right'
  let M : ℝ≥0∞ := ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
   ENNReal.ofReal ((Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10)
  have hM_lt : M < ⊤ := ENNReal.mul_lt_top ofReal_lt_top (ENNReal.sum_lt_top.mpr fun _ _ => ofReal_lt_top)
  have hle_M : ∫⁻ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) ≤ M := by
   have hpt : ∀ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) =
     atTop.liminf (fun n : ℕ => (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
      (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ) := fun σ => by
    have hev : ∀ᶠ n : ℕ in atTop, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
      (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ =
      ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) := by
     filter_upwards [eventually_ge_atTop (Nat.ceil |σ|)] with n hn
     have h1 : |σ| ≤ (n : ℝ) + 1 := by
      have ha : |σ| ≤ (Nat.ceil |σ| : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil |σ| : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
     exact indicator_of_mem (show σ ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) from abs_le.mp h1) _
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq.symm
   calc ∫⁻ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10)
     = ∫⁻ σ : ℝ, atTop.liminf (fun n : ℕ => (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
       (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ) := lintegral_congr hpt
    _ ≤ atTop.liminf (fun n : ℕ => ∫⁻ σ : ℝ, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
       (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ) :=
       lintegral_liminf_le fun n => hm_all.indicator measurableSet_Icc
    _ ≤ M := by
       refine Filter.liminf_le_of_frequently_le' (of_forall fun n => ?_).frequently
       rw [lintegral_indicator measurableSet_Icc]
       exact hfin_D ((n : ℝ) + 1) (by positivity)
  exact lt_of_le_of_lt hle_M hM_lt
 have hm_real : Measurable (fun σ : ℝ => ∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10) := by
  have heq : (fun σ : ℝ => ∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10) =
    fun σ => (∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10)).toReal := by
   ext σ; rw [← ofReal_integral_eq_lintegral_ofReal (hU_int_x σ) (of_forall fun _ => by positivity),
    toReal_ofReal (integral_nonneg fun _ => by positivity)]
  rw [heq]
  exact ((ENNReal.continuous_ofReal.comp ((continuous_schrodSchwartz f₀).norm.pow 10)).measurable.lintegral_prod_right').ennreal_toReal
 have hcongr_all : ∫⁻ σ : ℝ, ENNReal.ofReal (∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10) =
   ∫⁻ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) :=
  lintegral_congr fun σ => ofReal_integral_eq_lintegral_ofReal (hU_int_x σ) (of_forall fun _ => by positivity)
 have hint_all : Integrable (fun σ : ℝ => ∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10) volume := by
  refine ⟨hm_real.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (of_forall fun _ => integral_nonneg fun _ => by positivity), hcongr_all]
  exact hlint_lt
 refine ⟨hint_all, ?_⟩
 have hnorm_sq : ∀ j : Fin 3,
   ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖ ^ 2 =
    ∫ x : R3, ‖fderiv ℝ (f₀ : R3 → ℂ) x (single j 1)‖ ^ 2 := fun j => by
  let gj : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)
  have hmem : MemLp (gj : R3 → ℂ) 2 volume := gj.memLp 2 volume
  have hnorm : ‖gj.toLp 2 volume‖ = (eLpNorm (gj : R3 → ℂ) 2 volume).toReal := by
   rw [Lp.norm_def, eLpNorm_congr_ae (SchwartzMap.coeFn_toLp gj 2 volume)]
  rw [hnorm, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul toReal_nonneg]
  norm_num
  have hint : Integrable (fun x : R3 => ‖(gj : R3 → ℂ) x‖ ^ 2) volume := hmem.norm.integrable_sq
  change (∫⁻ x : R3, ‖(gj : R3 → ℂ) x‖ₑ ^ (2 : ℕ)).toReal = ∫ x : R3, ‖(gj : R3 → ℂ) x‖ ^ 2
  rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
  congr 1; refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
 have hle_real : ENNReal.ofReal (∫ σ : ℝ, ∫ x : R3, ‖schrodSchwartz f₀ σ x‖ ^ 10) ≤
   ENNReal.ofReal (3 * 20 ^ 10 * Ch10 ^ 10 * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (f₀ : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 5) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint_all (of_forall fun _ => integral_nonneg fun _ => by positivity), hcongr_all]
  have hle_M' : ∫⁻ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) ≤
    ENNReal.ofReal (20 ^ 10) * ∑ j : Fin 3,
     ENNReal.ofReal ((Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10) := by
   have hm_all : Measurable (fun σ : ℝ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10)) :=
    (ENNReal.continuous_ofReal.comp ((continuous_schrodSchwartz f₀).norm.pow 10)).measurable.lintegral_prod_right'
   have hpt : ∀ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) =
     atTop.liminf (fun n : ℕ => (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
      (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ) := fun σ => by
    have hev : ∀ᶠ n : ℕ in atTop, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
      (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ =
      ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10) := by
     filter_upwards [eventually_ge_atTop (Nat.ceil |σ|)] with n hn
     have h1 : |σ| ≤ (n : ℝ) + 1 := by
      have ha : |σ| ≤ (Nat.ceil |σ| : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil |σ| : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
     exact indicator_of_mem (show σ ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) from abs_le.mp h1) _
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).liminf_eq.symm
   calc ∫⁻ σ : ℝ, ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ σ x‖ ^ 10)
     = ∫⁻ σ : ℝ, atTop.liminf (fun n : ℕ => (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
       (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ) := lintegral_congr hpt
    _ ≤ atTop.liminf (fun n : ℕ => ∫⁻ σ : ℝ, (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
       (fun τ => ∫⁻ x : R3, ENNReal.ofReal (‖schrodSchwartz f₀ τ x‖ ^ 10)) σ) :=
       lintegral_liminf_le fun n => hm_all.indicator measurableSet_Icc
    _ ≤ _ := by
       refine Filter.liminf_le_of_frequently_le' (of_forall fun n => ?_).frequently
       rw [lintegral_indicator measurableSet_Icc]
       exact hfin_D ((n : ℝ) + 1) (by positivity)
  refine hle_M'.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul (by positivity)]
  refine ofReal_le_ofReal ?_
  set S : ℝ := ∑ k : Fin 3, ∫ x : R3, ‖fderiv ℝ (f₀ : R3 → ℂ) x (single k 1)‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hsum_le : ∑ j : Fin 3, (Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10 ≤
    3 * Ch10 ^ 10 * S ^ 5 := by
   have hterm : ∀ j : Fin 3, (Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10 ≤
     Ch10 ^ 10 * S ^ 5 := fun j => by
    rw [mul_pow, show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, pow_mul, hnorm_sq j]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) ?_ 5) (by positivity)
    exact Finset.single_le_sum (f := fun k : Fin 3 => ∫ x : R3, ‖fderiv ℝ (f₀ : R3 → ℂ) x (single k 1)‖ ^ 2)
     (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
   calc ∑ j : Fin 3, (Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10
     ≤ ∑ _j : Fin 3, Ch10 ^ 10 * S ^ 5 := Finset.sum_le_sum fun j _ => hterm j
    _ = 3 * Ch10 ^ 10 * S ^ 5 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc 20 ^ 10 * ∑ j : Fin 3, (Ch10 * ‖(SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ f₀)).toLp 2 volume‖) ^ 10
    ≤ 20 ^ 10 * (3 * Ch10 ^ 10 * S ^ 5) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
   _ = 3 * 20 ^ 10 * Ch10 ^ 10 * S ^ 5 := by ring
 exact (ofReal_le_ofReal_iff (by positivity)).mp hle_real




/- ### Section: Single-Profile Dominance Consequences (`LinearProfileDichotomy.R1.H2`) -/

lemma finrank_R3_lp : Module.finrank ℝ R3 = 3 := by
  simp [R3, finrank_euclideanSpace_fin]

lemma norm_add_pow6_le (a b : ℂ) : ‖a + b‖ ^ 6 ≤ 32 * ‖a‖ ^ 6 + 32 * ‖b‖ ^ 6 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 6 ≤ (‖a‖ + ‖b‖) ^ 6 := pow_le_pow_left₀ (norm_nonneg _) h1 6
  have h3 : (‖a‖ + ‖b‖) ^ 6 ≤ 32 * ‖a‖ ^ 6 + 32 * ‖b‖ ^ 6 := by
    have h4 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    have h5 : (‖a‖ + ‖b‖) ^ 6 ≤ (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h4 3
    have h6 : (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ 3 ≤ 4 * (‖a‖ ^ 6 + ‖b‖ ^ 6) := by
      have ha : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
      have hb : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2), mul_nonneg (add_nonneg ha hb) (sq_nonneg (‖a‖ ^ 2 - ‖b‖ ^ 2))]
    nlinarith
  exact h2.trans h3

lemma norm_add_pow2_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma norm_add_pow10_le_lp (a b : ℂ) : ‖a + b‖ ^ 10 ≤ 2 ^ 10 * ‖a‖ ^ 10 + 2 ^ 10 * ‖b‖ ^ 10 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ≤ 2 * max ‖a‖ ‖b‖ := by linarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖]
  have h3 : ‖a + b‖ ^ 10 ≤ (2 * max ‖a‖ ‖b‖) ^ 10 := pow_le_pow_left₀ (norm_nonneg _) h2 10
  rw [mul_pow] at h3
  have h4 : (max ‖a‖ ‖b‖) ^ 10 ≤ ‖a‖ ^ 10 + ‖b‖ ^ 10 := by
    rcases le_total ‖a‖ ‖b‖ with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg a) 10]
    · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg b) 10]
  nlinarith

lemma schwartz_translate (φ : SchwartzMap R3 ℂ) (x₀ : R3) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y = φ (y - x₀) := by
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : R3 => φ (y - x₀)) :=
    φ.smooth'.comp (contDiff_id.sub contDiff_const)
  have hdec : ∀ k n : ℕ, ∃ C : ℝ, ∀ y : R3, ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y‖ ≤ C := by
    intro k n
    obtain ⟨C1, hC1⟩ := φ.decay' k n
    obtain ⟨C2, hC2⟩ := φ.decay' 0 n
    have hC1_nn : 0 ≤ C1 := le_trans (by positivity) (hC1 0)
    have hC2_nn : 0 ≤ C2 := le_trans (by positivity) (hC2 0)
    refine ⟨(2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2, fun y => ?_⟩
    have hder : iteratedFDeriv ℝ n (fun z : R3 => φ (z - x₀)) y = iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀) :=
      iteratedFDeriv_comp_sub n x₀ y
    rw [hder]
    have hy : ‖y‖ ≤ 2 * max ‖y - x₀‖ ‖x₀‖ := by
      have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (y - x₀) x₀
      linarith [le_max_left ‖y - x₀‖ ‖x₀‖, le_max_right ‖y - x₀‖ ‖x₀‖]
    have hyk : ‖y‖ ^ k ≤ (2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k := by
      have h1 : ‖y‖ ^ k ≤ (2 * max ‖y - x₀‖ ‖x₀‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) hy k
      rw [mul_pow] at h1
      have h2 : (max ‖y - x₀‖ ‖x₀‖) ^ k ≤ ‖y - x₀‖ ^ k + ‖x₀‖ ^ k := by
        rcases le_total ‖y - x₀‖ ‖x₀‖ with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (y - x₀)) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg x₀) k]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    have hb1 : ‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C1 := hC1 (y - x₀)
    have hb2 : ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := by
      have h : ‖y - x₀‖ ^ 0 * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ ≤ C2 := hC2 (y - x₀)
      simpa only [pow_zero, one_mul] using h
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖
        ≤ ((2 : ℝ) ^ k * ‖y - x₀‖ ^ k + (2 : ℝ) ^ k * ‖x₀‖ ^ k) * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ :=
          mul_le_mul_of_nonneg_right hyk (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖y - x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖) +
          (2 : ℝ) ^ k * ‖x₀‖ ^ k * ‖iteratedFDeriv ℝ n (φ : R3 → ℂ) (y - x₀)‖ := by ring
      _ ≤ (2 : ℝ) ^ k * C1 + (2 : ℝ) ^ k * ‖x₀‖ ^ k * C2 :=
          add_le_add (mul_le_mul_of_nonneg_left hb1 (by positivity))
            (mul_le_mul_of_nonneg_left hb2 (by positivity))
  exact ⟨⟨fun y => φ (y - x₀), hcd, hdec⟩, fun _ => rfl⟩

lemma schwartz_rescale_translate (φ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) :
    ∃ ψ : SchwartzMap R3 ℂ, ∀ y : R3, (ψ : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x)) := by
  obtain ⟨φ₁, hφ₁⟩ := schwartz_translate φ (lam • x)
  let e : R3 ≃L[ℝ] R3 :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ R3 lam hlam.ne'
      continuous_toFun := continuous_const.smul continuous_id
      continuous_invFun := continuous_const.smul continuous_id }
  let φ₂ : SchwartzMap R3 ℂ := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e φ₁
  refine ⟨((Real.sqrt lam : ℝ) : ℂ) • φ₂, fun y => ?_⟩
  change ((Real.sqrt lam : ℝ) : ℂ) * φ₁ (lam • y) = _
  rw [hφ₁ (lam • y), smul_sub]

lemma U_zero_eq_self (ψ : SchwartzMap R3 ℂ) (y : R3) :
    FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) y = ψ y := by
  have hfun : (fun ξ : R3 =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (0 : ℝ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) =
      (FourierTransform.fourier ψ : SchwartzMap R3 ℂ) := by
    ext ξ
    simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    exact (congrFun (SchwartzMap.fourier_coe ψ) ξ).symm
  rw [hfun, ← congrFun (SchwartzMap.fourierInv_coe (FourierTransform.fourier ψ)) y,
    FourierPair.fourierInv_fourier_eq ψ]

lemma fourier_rescale_translate (φ φ_sc : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3)
    (hφ_sc : ∀ y : R3, (φ_sc : R3 → ℂ) y = ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (y - x))) (ξ : R3) :
    FourierTransform.fourier (φ_sc : R3 → ℂ) ξ =
      ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (-inner ℝ x ξ) • FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure R3))
    (fun y : R3 => Real.fourierChar (-inner ℝ y ξ) • (φ_sc : R3 → ℂ) y) x
  rw [← hshift]
  have h1 : ∀ y : R3, Real.fourierChar (-inner ℝ (y + x) ξ) • (φ_sc : R3 → ℂ) (y + x) =
      (((Real.sqrt lam : ℝ) : ℂ) * (Real.fourierChar (-inner ℝ x ξ) : ℂ)) *
        (Real.fourierChar (-inner ℝ (lam • y) (lam⁻¹ • ξ)) • (φ : R3 → ℂ) (lam • y)) := fun y => by
    rw [hφ_sc (y + x), add_sub_cancel_right]
    have hin1 : -inner ℝ (y + x) ξ = (-inner ℝ x ξ) + (-inner ℝ y ξ) := by
      rw [inner_add_left]; ring
    have hin2 : inner ℝ (lam • y) (lam⁻¹ • ξ) = inner ℝ y ξ := by
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    rw [hin1, hin2, AddChar.map_add_eq_mul]
    simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
    ring
  simp_rw [h1, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun z : R3 => Real.fourierChar (-inner ℝ z (lam⁻¹ • ξ)) • (φ : R3 → ℂ) z)
    lam (hR := hlam.le), finrank_R3_lp]
  simp only [Circle.smul_def, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv, inv_pow]
  ring

lemma plancherel_kinetic_le_energy_lp (w : SchwartzMap R3 ℂ) :
    ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤ NLSCritical.energy (w : R3 → ℂ) := by
  let Fw : SchwartzMap R3 ℂ := FourierTransform.fourier w
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (w : R3 → ℂ) ξ = Fw ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe w) ξ).symm
  have hint_norm2 : Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := Fw.decay' 0 0
    refine ((Fw.integrable_pow_mul volume 2).const_mul C).mono'
      (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), hF_eq]
    have hb : ‖(Fw : R3 → ℂ) ξ‖ ≤ C := by
      have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
    calc ‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * ‖(Fw : R3 → ℂ) ξ‖ := by ring
      _ ≤ (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C * (‖ξ‖ ^ 2 * ‖(Fw : R3 → ℂ) ξ‖) := by ring
  have hint_j : ∀ j : Fin 3, Integrable (fun ξ : R3 => (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) volume := fun j => by
    refine hint_norm2.mono'
      (by simp_rw [hF_eq]; exact (((PiLp.continuous_apply 2 _ j).pow 2).mul (Fw.continuous.norm.pow 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
    have hle : (ξ j) ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_abs (ξ j), abs_nonneg (ξ j), norm_nonneg ξ]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hterm : ∀ j : Fin 3,
      ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := fun j => by
    let djw : SchwartzMap R3 ℂ := SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)
    have hl2 : ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = ∫ ξ : R3, ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2 := by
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
        rw [integral_eq_lintegral_of_nonneg_ae (of_forall fun _ => sq_nonneg _) hint.aestronglyMeasurable]
        congr 1; refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
      have hF : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => ‖((FourierTransform.fourier djw : SchwartzMap R3 ℂ) : R3 → ℂ) ξ‖ ^ 2 := by
        ext ξ; exact congrArg (fun z => ‖z‖ ^ 2) (congrFun (SchwartzMap.fourier_coe djw) ξ).symm
      rw [hF, hsq (FourierTransform.fourier djw), hsq djw, ← SchwartzMap.toLp_fourier_eq djw]
      change ‖djw.toLp 2 volume‖ ^ 2 = ‖Lp.fourierTransformₗᵢ R3 ℂ (djw.toLp 2 volume)‖ ^ 2
      rw [(Lp.fourierTransformₗᵢ R3 ℂ).norm_map]
    change ∫ x : R3, ‖(djw : R3 → ℂ) x‖ ^ 2 = _
    rw [hl2]
    have hF_dj : ∀ ξ : R3, FourierTransform.fourier (djw : R3 → ℂ) ξ =
        (2 * Real.pi * Complex.I * (ξ j : ℂ)) * FourierTransform.fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hline : LineDeriv.lineDerivOp (single j (1 : ℝ)) w = djw := rfl
      have h := congr_arg (fun f : SchwartzMap R3 ℂ => f ξ) (SchwartzMap.fourier_lineDerivOp_eq w (single j (1 : ℝ)))
      rw [hline] at h
      have h1 : (FourierTransform.fourier djw : SchwartzMap R3 ℂ) ξ = FourierTransform.fourier (djw : R3 → ℂ) ξ :=
        congrFun (SchwartzMap.fourier_coe djw) ξ
      have h2 : (inner ℝ ξ (single j (1 : ℝ)) : ℝ) = ξ j := by rw [EuclideanSpace.inner_single_right]; simp
      have htemp : Function.HasTemperateGrowth (fun y : R3 => inner ℝ y (single j (1 : ℝ))) :=
        ((innerSL ℝ).flip (single j (1 : ℝ))).hasTemperateGrowth
      rw [← h1, h]
      simp only [SchwartzMap.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htemp, h2, congrFun (SchwartzMap.fourier_coe w) ξ, Complex.real_smul]
      ring
    have hfun : (fun ξ : R3 => ‖FourierTransform.fourier (djw : R3 → ℂ) ξ‖ ^ 2) =
        fun ξ => (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by
      ext ξ; rw [hF_dj ξ, norm_mul, mul_pow, norm_mul, norm_mul, norm_mul]
      simp only [Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
      have hsq : |ξ j| ^ 2 = (ξ j) ^ 2 := sq_abs _
      calc (2 * Real.pi * |ξ j|) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2
          = (4 * Real.pi ^ 2) * (|ξ j| ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by ring
        _ = (4 * Real.pi ^ 2) * ((ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := by rw [hsq]
    rw [hfun, integral_const_mul]
  have hkin : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
      (4 * Real.pi ^ 2) * ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 := by
    have hsum : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 =
        ∑ j : Fin 3, (4 * Real.pi ^ 2) * ∫ ξ : R3, (ξ j) ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => hterm j
    rw [hsum, ← Finset.mul_sum]; congr 1
    rw [← integral_finset_sum Finset.univ (fun j _ => hint_j j)]; congr 1; ext ξ
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ w)).memLp 2 volume).norm.integrable_sq
  have hE_int : Integrable (fun x : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6) volume :=
    ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _).add
      (((w.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)
  have hgrad_le : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (w : R3 → ℂ) x (single j 1)‖ ^ 2 ≤
      NLSCritical.energy (w : R3 → ℂ) := by
    rw [← integral_finset_sum Finset.univ fun j _ => hdj_int j, ← integral_const_mul]
    exact integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _) hE_int
      fun x => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(w : R3 → ℂ) x‖ ^ 6 by positivity]
  have hK_nn : 0 ≤ ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 :=
    integral_nonneg fun _ => by positivity
  have hpi : (2 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith

lemma energy_density_integrable (φ : SchwartzMap R3 ℂ) :
    Integrable (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2) +
      (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) y‖ ^ 6) volume :=
  ((integrable_finset_sum Finset.univ fun j _ =>
    ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ φ)).memLp 2 volume).norm.integrable_sq).const_mul _).add
    (((φ.memLp 6 volume).integrable_norm_pow (by norm_num)).const_mul _)

lemma freq_kin_integrable (φ : SchwartzMap R3 ℂ) :
    Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2) volume := by
  let Fφ : SchwartzMap R3 ℂ := FourierTransform.fourier φ
  have hF_eq : ∀ ξ : R3, FourierTransform.fourier (φ : R3 → ℂ) ξ = Fφ ξ := fun ξ =>
    (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
  obtain ⟨C, hC⟩ := Fφ.decay' 0 0
  refine ((Fφ.integrable_pow_mul volume 2).const_mul C).mono'
    (by simp_rw [hF_eq]; exact ((continuous_norm.pow 2).mul (Fφ.continuous.norm.pow 2)).aestronglyMeasurable)
    (of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), hF_eq]
  have hb : ‖(Fφ : R3 → ℂ) ξ‖ ≤ C := by
    have hξ := hC ξ; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hξ; exact hξ
  calc ‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖ ^ 2 = (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) * ‖(Fφ : R3 → ℂ) ξ‖ := by ring
    _ ≤ (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) * C := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * (‖ξ‖ ^ 2 * ‖(Fφ : R3 → ℂ) ξ‖) := by ring

lemma schwartz_tails_small (φ : SchwartzMap R3 ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧
      (∫ y in {y : R3 | R ≤ ‖y‖},
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2) +
          (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) y‖ ^ 6) ≤ δ) ∧
      (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 1 / R ∨ R ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2 ≤ δ) := by
  let f₁ : R3 → ℝ := fun y => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) y (single j 1)‖ ^ 2) +
    (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) y‖ ^ 6
  let f₂ : R3 → ℝ := fun ξ => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖ ^ 2
  have hf1_int : Integrable f₁ volume := energy_density_integrable φ
  have hf2_int : Integrable f₂ volume := freq_kin_integrable φ
  have htend1 : Tendsto (fun n : ℕ => ∫ y in {y : R3 | ((n : ℝ) + 1) ≤ ‖y‖}, f₁ y) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ∫ y in {y : R3 | ((n : ℝ) + 1) ≤ ‖y‖}, f₁ y =
        ∫ y : R3, ({y : R3 | ((n : ℝ) + 1) ≤ ‖y‖}).indicator f₁ y := fun n =>
      (integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet).symm
    simp_rw [heq]
    have h0 : (0 : ℝ) = ∫ _y : R3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence f₁
      (fun n => hf1_int.aestronglyMeasurable.indicator (isClosed_le continuous_const continuous_norm).measurableSet)
      hf1_int (fun n => of_forall fun y => ?_) (of_forall fun y => ?_)
    · by_cases hy : y ∈ {y : R3 | ((n : ℝ) + 1) ≤ ‖y‖}
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (by dsimp only [f₁]; positivity)]
      · rw [indicator_of_notMem hy, norm_zero]; dsimp only [f₁]; positivity
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ‖y‖ + 1)] with n hn
      have hnot : y ∉ {y : R3 | ((n : ℝ) + 1) ≤ ‖y‖} := by
        simp only [mem_setOf_eq, not_le]
        have h1 : ‖y‖ ≤ (Nat.ceil ‖y‖ : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ‖y‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      rw [indicator_of_notMem hnot]
  have htend2 : Tendsto (fun n : ℕ => ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}, f₂ ξ) atTop (𝓝 0) := by
    have hS_meas : ∀ n : ℕ, MeasurableSet {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖} := fun n =>
      (isClosed_le continuous_norm continuous_const).measurableSet.union
        (isClosed_le continuous_const continuous_norm).measurableSet
    have heq : ∀ n : ℕ, ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}, f₂ ξ =
        ∫ ξ : R3, ({ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}).indicator f₂ ξ := fun n =>
      (integral_indicator (hS_meas n)).symm
    simp_rw [heq]
    have h0 : (0 : ℝ) = ∫ _ξ : R3, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence f₂
      (fun n => hf2_int.aestronglyMeasurable.indicator (hS_meas n))
      hf2_int (fun n => of_forall fun ξ => ?_) (of_forall fun ξ => ?_)
    · by_cases hξ : ξ ∈ {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}
      · rw [indicator_of_mem hξ, Real.norm_of_nonneg (by dsimp only [f₂]; positivity)]
      · rw [indicator_of_notMem hξ, norm_zero]; dsimp only [f₂]; positivity
    · by_cases hξ0 : ξ = 0
      · subst hξ0
        have h0f : ∀ n : ℕ, ({ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}).indicator f₂ 0 = 0 := fun n => by
          by_cases h : (0 : R3) ∈ {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}
          · rw [indicator_of_mem h]; dsimp only [f₂]; simp
          · rw [indicator_of_notMem h]
        simp_rw [h0f]; exact tendsto_const_nhds
      · have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max (Nat.ceil ‖ξ‖ + 1) (Nat.ceil (1 / ‖ξ‖) + 1))] with n hn
        have hn1 : Nat.ceil ‖ξ‖ + 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn2 : Nat.ceil (1 / ‖ξ‖) + 1 ≤ n := le_trans (le_max_right _ _) hn
        have hnot1 : ¬ ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) := by
          have h1 : 1 / ‖ξ‖ ≤ (Nat.ceil (1 / ‖ξ‖) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (1 / ‖ξ‖) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn2
          have h3 : 1 / ‖ξ‖ < (n : ℝ) + 1 := by linarith
          have h4 : 1 / ((n : ℝ) + 1) < ‖ξ‖ := by
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            have := (div_lt_iff₀ hpos).mp h3; linarith
          linarith
        have hnot2 : ¬ ((n : ℝ) + 1) ≤ ‖ξ‖ := by
          have h1 : ‖ξ‖ ≤ (Nat.ceil ‖ξ‖ : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil ‖ξ‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        have hnot : ξ ∉ {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖} := by
          simp only [mem_setOf_eq, not_or]; exact ⟨hnot1, hnot2⟩
        rw [indicator_of_notMem hnot]
  have hev1 : ∀ᶠ n : ℕ in atTop, ∫ y in {y : R3 | ((n : ℝ) + 1) ≤ ‖y‖}, f₁ y < δ :=
    htend1.eventually (Iio_mem_nhds hδ)
  have hev2 : ∀ᶠ n : ℕ in atTop, ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∨ ((n : ℝ) + 1) ≤ ‖ξ‖}, f₂ ξ < δ :=
    htend2.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  exact ⟨(n : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) n], hn1.le, hn2.le⟩

lemma tightness_perturbation_part :
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * FourierTransform.fourier g ξ)
    ∀ η > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ φ : SchwartzMap R3 ℂ, ∃ R : ℝ, 1 ≤ R ∧
      ∀ lam : ℝ, 0 < lam → ∀ x : R3, ∀ g w : SchwartzMap R3 ℂ,
        (∀ y, g y = U 0 (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) y + w y) →
        NLSCritical.energy w ≤ ε₁ →
        (∫ y in {y | R / lam ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (single j 1)‖ ^ 2) +
            (1 / 6) * ‖g y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤ η) := by
  intro U η hη
  refine ⟨η / 64, by positivity, fun φ => ?_⟩
  obtain ⟨R, hR1, htail_p, htail_f⟩ := schwartz_tails_small φ (by positivity : 0 < η / 64)
  refine ⟨R, hR1, fun lam hlam x g w hg hw_E => ?_⟩
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hg_eq : ∀ y : R3, (g : R3 → ℂ) y = (φ_sc : R3 → ℂ) y + (w : R3 → ℂ) y := fun y => by
    have h1 := hg y
    have hfun : (fun z : R3 => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) := by
      ext z; exact (hφ_sc z).symm
    dsimp only [U] at h1
    rw [hfun, U_zero_eq_self φ_sc y] at h1
    exact h1
  have hR_pos : 0 < R := by linarith
  constructor
  · -- Physical energy tail
    have htail_sc : ∫ y in {y : R3 | R / lam ≤ ‖y - x‖},
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2) +
          (1 / 6 : ℝ) * ‖(φ_sc : R3 → ℂ) y‖ ^ 6) ≤ η / 64 := by
      have hfd_sc : ∀ (y : R3) (j : Fin 3), ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 =
          lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := fun y j => by
        have hfun : (φ_sc : R3 → ℂ) = fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x)) := funext hφ_sc
        have haff : HasFDerivAt (fun z : R3 => lam • (z - x)) (lam • ContinuousLinearMap.id ℝ R3) y := by
          have h1 : (fun z : R3 => lam • (z - x)) = fun z => (lam • ContinuousLinearMap.id ℝ R3) z + -(lam • x) := by
            ext z; simp [smul_sub, sub_eq_add_neg]
          rw [h1]
          exact (lam • ContinuousLinearMap.id ℝ R3).hasFDerivAt.add_const _
        have hcomp : HasFDerivAt (φ_sc : R3 → ℂ)
            ((((Real.sqrt lam : ℝ) : ℂ) • (fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)))).comp (lam • ContinuousLinearMap.id ℝ R3)) y := by
          rw [hfun]
          exact (φ.differentiableAt.hasFDerivAt.comp y haff).const_mul ((Real.sqrt lam : ℝ) : ℂ)
        rw [hcomp.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
          map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg lam),
          abs_of_pos hlam, mul_pow]
        have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
        calc lam ^ 2 * (Real.sqrt lam ^ 2 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2)
            = lam ^ 2 * (lam * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2) := by rw [hsq]
          _ = lam ^ 3 * ‖fderiv ℝ (φ : R3 → ℂ) (lam • (y - x)) (single j 1)‖ ^ 2 := by ring
      have hpow6_sc : ∀ y : R3, ‖(φ_sc : R3 → ℂ) y‖ ^ 6 = lam ^ 3 * ‖(φ : R3 → ℂ) (lam • (y - x))‖ ^ 6 := fun y => by
        rw [hφ_sc y, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg lam)]
        have hsq : Real.sqrt lam ^ 6 = lam ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
        rw [hsq]
      let E_φ : R3 → ℝ := fun z => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ : R3 → ℂ) z (single j 1)‖ ^ 2) +
        (1 / 6 : ℝ) * ‖(φ : R3 → ℂ) z‖ ^ 6
      have hE_eq : (fun y : R3 => (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2) +
          (1 / 6 : ℝ) * ‖(φ_sc : R3 → ℂ) y‖ ^ 6) = fun y => lam ^ 3 * E_φ (lam • (y - x)) := by
        ext y; simp_rw [hfd_sc, hpow6_sc, ← Finset.mul_sum]; dsimp only [E_φ]; ring
      rw [hE_eq, integral_const_mul]
      have hmeas_s : MeasurableSet {y : R3 | R / lam ≤ ‖y - x‖} :=
        isClosed_le continuous_const (continuous_id.sub continuous_const).norm |>.measurableSet
      have hmeas_t : MeasurableSet {z : R3 | R ≤ ‖z‖} :=
        isClosed_le continuous_const continuous_norm |>.measurableSet
      rw [← integral_indicator hmeas_s]
      have hshift := integral_add_right_eq_self (μ := (volume : Measure R3))
        (fun y : R3 => ({y : R3 | R / lam ≤ ‖y - x‖}).indicator (fun y => E_φ (lam • (y - x))) y) x
      rw [← hshift]
      have hind_eq : (fun y : R3 => ({y : R3 | R / lam ≤ ‖y - x‖}).indicator (fun y => E_φ (lam • (y - x))) (y + x)) =
          fun y => ({z : R3 | R ≤ ‖z‖}).indicator E_φ (lam • y) := by
        ext y
        have hiff : y + x ∈ {y : R3 | R / lam ≤ ‖y - x‖} ↔ lam • y ∈ {z : R3 | R ≤ ‖z‖} := by
          simp only [mem_setOf_eq, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, div_le_iff₀ hlam]
          constructor <;> intro h <;> linarith
        by_cases h : y + x ∈ {y : R3 | R / lam ≤ ‖y - x‖}
        · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h), add_sub_cancel_right]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
      rw [hind_eq, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := ({z : R3 | R ≤ ‖z‖}).indicator E_φ) lam (hR := hlam.le),
        finrank_R3_lp, smul_eq_mul, integral_indicator hmeas_t, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), one_mul]
      exact htail_p
    have hpt : ∀ y : R3,
        (1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖(g : R3 → ℂ) y‖ ^ 6 ≤
        32 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖(φ_sc : R3 → ℂ) y‖ ^ 6) +
        32 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) y (single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖(w : R3 → ℂ) y‖ ^ 6) := fun y => by
      have hfd_add : ∀ j : Fin 3, fderiv ℝ (g : R3 → ℂ) y (single j 1) =
          fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1) + fderiv ℝ (w : R3 → ℂ) y (single j 1) := fun j => by
        have hfun : (g : R3 → ℂ) = (φ_sc : R3 → ℂ) + (w : R3 → ℂ) := funext hg_eq
        rw [hfun, fderiv_add φ_sc.differentiableAt w.differentiableAt]; rfl
      have hsum_le : ∑ j : Fin 3, ‖fderiv ℝ (g : R3 → ℂ) y (single j 1)‖ ^ 2 ≤
          2 * ∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 +
          2 * ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) y (single j 1)‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => by rw [hfd_add j]; exact norm_add_pow2_le _ _
      have h6_le : ‖(g : R3 → ℂ) y‖ ^ 6 ≤ 32 * ‖(φ_sc : R3 → ℂ) y‖ ^ 6 + 32 * ‖(w : R3 → ℂ) y‖ ^ 6 := by
        rw [hg_eq y]; exact norm_add_pow6_le _ _
      have hnn1 : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) y (single j 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hmeas_s : MeasurableSet {y : R3 | R / lam ≤ ‖y - x‖} :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
    have hint_rhs : IntegrableOn (fun y : R3 =>
        32 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (φ_sc : R3 → ℂ) y (single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖(φ_sc : R3 → ℂ) y‖ ^ 6) +
        32 * ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) y (single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖(w : R3 → ℂ) y‖ ^ 6))
        {y : R3 | R / lam ≤ ‖y - x‖} volume :=
      (((energy_density_integrable φ_sc).const_mul 32).add ((energy_density_integrable w).const_mul 32)).integrableOn
    have hmono := setIntegral_mono_on (energy_density_integrable g).integrableOn hint_rhs hmeas_s fun y _ => hpt y
    rw [integral_add ((energy_density_integrable φ_sc).const_mul 32).integrableOn
      ((energy_density_integrable w).const_mul 32).integrableOn, integral_const_mul, integral_const_mul] at hmono
    have hw_tail : ∫ y in {y : R3 | R / lam ≤ ‖y - x‖},
        ((1 / 2 : ℝ) * (∑ j : Fin 3, ‖fderiv ℝ (w : R3 → ℂ) y (single j 1)‖ ^ 2) + (1 / 6 : ℝ) * ‖(w : R3 → ℂ) y‖ ^ 6) ≤
        NLSCritical.energy (w : R3 → ℂ) := by
      have h := setIntegral_mono_set (energy_density_integrable w).integrableOn
        (of_forall fun _ => by positivity) (LE.le.eventuallyLE (subset_univ {y : R3 | R / lam ≤ ‖y - x‖}))
      rwa [Measure.restrict_univ] at h
    linarith
  · -- Frequency kinetic tail
    have hF_add : ∀ ξ : R3, FourierTransform.fourier (g : R3 → ℂ) ξ =
        FourierTransform.fourier (φ_sc : R3 → ℂ) ξ + FourierTransform.fourier (w : R3 → ℂ) ξ := fun ξ => by
      have hg_s : g = φ_sc + w := by ext y; exact hg_eq y
      rw [← congrFun (SchwartzMap.fourier_coe g) ξ, ← congrFun (SchwartzMap.fourier_coe φ_sc) ξ,
        ← congrFun (SchwartzMap.fourier_coe w) ξ, hg_s]
      have hlin := map_add (SchwartzMap.fourierTransformCLM ℝ : SchwartzMap R3 ℂ →L[ℝ] SchwartzMap R3 ℂ) φ_sc w
      exact congrFun (congrArg DFunLike.coe hlin) ξ
    have htail_f_sc : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ_sc : R3 → ℂ) ξ‖ ^ 2 ≤ η / 64 := by
      have hfun : (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ_sc : R3 → ℂ) ξ‖ ^ 2) =
          fun ξ => lam⁻¹ ^ 3 * (‖lam⁻¹ • ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) := by
        ext ξ
        rw [fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ, Circle.smul_def, smul_eq_mul,
          norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ Real.sqrt lam * lam⁻¹ ^ 3),
          Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I, one_mul,
          norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
        have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
        calc ‖ξ‖ ^ 2 * (Real.sqrt lam * lam⁻¹ ^ 3 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖) ^ 2
            = ‖ξ‖ ^ 2 * (Real.sqrt lam ^ 2 * lam⁻¹ ^ 6 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) := by ring
          _ = ‖ξ‖ ^ 2 * (lam * lam⁻¹ ^ 6 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) := by rw [hsq]
          _ = lam⁻¹ ^ 3 * ((lam⁻¹ * ‖ξ‖) ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) := by
              field_simp [hlam.ne']
      rw [hfun, integral_const_mul]
      have hmeas_s : MeasurableSet {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖} :=
        (isClosed_le continuous_norm continuous_const).measurableSet.union
          (isClosed_le continuous_const continuous_norm).measurableSet
      have hmeas_t : MeasurableSet {ξ : R3 | ‖ξ‖ ≤ 1 / R ∨ R ≤ ‖ξ‖} :=
        (isClosed_le continuous_norm continuous_const).measurableSet.union
          (isClosed_le continuous_const continuous_norm).measurableSet
      rw [← integral_indicator hmeas_s]
      have hind_eq : (fun ξ : R3 => ({ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖}).indicator
          (fun ξ => ‖lam⁻¹ • ξ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ)‖ ^ 2) ξ) =
          fun ξ => ({ζ : R3 | ‖ζ‖ ≤ 1 / R ∨ R ≤ ‖ζ‖}).indicator
            (fun ζ => ‖ζ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ζ‖ ^ 2) (lam⁻¹ • ξ) := by
        ext ξ
        have hiff : ξ ∈ {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖} ↔
            lam⁻¹ • ξ ∈ {ζ : R3 | ‖ζ‖ ≤ 1 / R ∨ R ≤ ‖ζ‖} := by
          simp only [mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
          constructor
          · rintro (h | h)
            · left; rw [← div_eq_inv_mul, div_le_div_iff₀ hlam hR_pos]; have := (le_div_iff₀ hR_pos).mp h; linarith
            · right; rw [← div_eq_inv_mul, le_div_iff₀ hlam]; linarith
          · rintro (h | h)
            · left; rw [← div_eq_inv_mul, div_le_div_iff₀ hlam hR_pos] at h; rw [le_div_iff₀ hR_pos]; linarith
            · right; rw [← div_eq_inv_mul, le_div_iff₀ hlam] at h; linarith
        by_cases h : ξ ∈ {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖}
        · rw [indicator_of_mem h, indicator_of_mem (hiff.mp h)]
        · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.mpr h)]
      rw [hind_eq, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := ({ζ : R3 | ‖ζ‖ ≤ 1 / R ∨ R ≤ ‖ζ‖}).indicator
          (fun ζ => ‖ζ‖ ^ 2 * ‖FourierTransform.fourier (φ : R3 → ℂ) ζ‖ ^ 2))
        lam⁻¹ (hR := by positivity),
        finrank_R3_lp, smul_eq_mul, integral_indicator hmeas_t, inv_pow, inv_inv, ← mul_assoc,
        inv_mul_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), one_mul]
      exact htail_f
    have hmeas_s : MeasurableSet {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖} :=
      (isClosed_le continuous_norm continuous_const).measurableSet.union
        (isClosed_le continuous_const continuous_norm).measurableSet
    have hpt : ∀ ξ : R3, ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (g : R3 → ℂ) ξ‖ ^ 2 ≤
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ_sc : R3 → ℂ) ξ‖ ^ 2) +
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2) := fun ξ => by
      rw [hF_add ξ]
      have h2 := norm_add_pow2_le (FourierTransform.fourier (φ_sc : R3 → ℂ) ξ) (FourierTransform.fourier (w : R3 → ℂ) ξ)
      have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖ξ‖)
      linarith
    have hint_rhs : IntegrableOn (fun ξ : R3 =>
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (φ_sc : R3 → ℂ) ξ‖ ^ 2) +
        2 * (‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2))
        {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖} volume :=
      (((freq_kin_integrable φ_sc).const_mul 2).add ((freq_kin_integrable w).const_mul 2)).integrableOn
    have hmono := setIntegral_mono_on (freq_kin_integrable g).integrableOn hint_rhs hmeas_s fun ξ _ => hpt ξ
    rw [integral_add ((freq_kin_integrable φ_sc).const_mul 2).integrableOn
      ((freq_kin_integrable w).const_mul 2).integrableOn, integral_const_mul, integral_const_mul] at hmono
    have hw_tail : ∫ ξ in {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (w : R3 → ℂ) ξ‖ ^ 2 ≤
        NLSCritical.energy (w : R3 → ℂ) := by
      have h := setIntegral_mono_set (freq_kin_integrable w).integrableOn
        (of_forall fun _ => by positivity) (LE.le.eventuallyLE (subset_univ {ξ : R3 | ‖ξ‖ ≤ lam / R ∨ R * lam ≤ ‖ξ‖}))
      rw [Measure.restrict_univ] at h
      exact h.trans (plancherel_kinetic_le_energy_lp w)
    linarith

lemma U_schwartz_add_lp (ψ₁ ψ₂ : SchwartzMap R3 ℂ) (τ : ℝ) (y : R3) :
    FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier ((ψ₁ + ψ₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) y =
    FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ) y +
    FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ) y := by
  have hint : ∀ φ : SchwartzMap R3 ℂ, Integrable (fun ξ : R3 =>
      Real.fourierChar (inner ℝ ξ y) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ : R3 → ℂ) ξ)) volume := fun φ => by
    let Fφ : SchwartzMap R3 ℂ := FourierTransform.fourier φ
    have hFφ : ∀ ξ, FourierTransform.fourier (φ : R3 → ℂ) ξ = Fφ ξ := fun ξ =>
      (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
    refine Fφ.integrable.norm.mono' ?_ (of_forall fun ξ => ?_)
    · simp_rw [hFφ]
      exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fφ.continuous)).aestronglyMeasurable
    · rw [hFφ, Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.fourierChar_apply,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  have hF_add : ∀ ξ : R3, FourierTransform.fourier ((ψ₁ + ψ₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ =
      FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ + FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ := fun ξ => by
    rw [← congrFun (SchwartzMap.fourier_coe (ψ₁ + ψ₂)) ξ, ← congrFun (SchwartzMap.fourier_coe ψ₁) ξ,
      ← congrFun (SchwartzMap.fourier_coe ψ₂) ξ]
    have hlin := map_add (SchwartzMap.fourierTransformCLM ℝ : SchwartzMap R3 ℂ →L[ℝ] SchwartzMap R3 ℂ) ψ₁ ψ₂
    exact congrFun (congrArg DFunLike.coe hlin) ξ
  rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  have hfun : (fun ξ : R3 => Real.fourierChar (inner ℝ ξ y) •
      (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier ((ψ₁ + ψ₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ)) =
      fun ξ => Real.fourierChar (inner ℝ ξ y) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ) +
      Real.fourierChar (inner ℝ ξ y) •
        (Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ) := by
    ext ξ; rw [hF_add ξ, mul_add, smul_add]
  rw [hfun]
  exact integral_add (hint ψ₁) (hint ψ₂)

lemma U_profile_norm_eq (φ ψ : SchwartzMap R3 ℂ) {lam : ℝ} (hlam : 0 < lam) (x : R3) (τ t : ℝ)
    (hψ : ∀ y : R3, (ψ : R3 → ℂ) y = FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (fun z => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) ξ) y) (y : R3) :
    ‖FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ =
    Real.sqrt lam * ‖FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (φ : R3 → ℂ) ξ) (lam • (y - x))‖ := by
  obtain ⟨φ_sc, hφ_sc⟩ := schwartz_rescale_translate φ hlam x
  have hφ_sc_fn : (fun z : R3 => ((Real.sqrt lam : ℝ) : ℂ) * φ (lam • (z - x))) = (φ_sc : R3 → ℂ) := by
    ext z; exact (hφ_sc z).symm
  let g_hat : R3 → ℂ := fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
    FourierTransform.fourier (φ_sc : R3 → ℂ) ξ
  have hg_cont : Continuous g_hat := by
    let Fsc : SchwartzMap R3 ℂ := FourierTransform.fourier φ_sc
    have hFsc : ∀ ξ, FourierTransform.fourier (φ_sc : R3 → ℂ) ξ = Fsc ξ := fun ξ =>
      (congrFun (SchwartzMap.fourier_coe φ_sc) ξ).symm
    have : g_hat = fun ξ => Complex.exp ((-(4 * Real.pi ^ 2 * (-τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) * Fsc ξ := by
      ext ξ; dsimp only [g_hat]; rw [hFsc]
    rw [this]
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_norm.pow 2)).neg).mul continuous_const)).mul Fsc.continuous
  have hg_int : Integrable g_hat volume := by
    let Fsc : SchwartzMap R3 ℂ := FourierTransform.fourier φ_sc
    have hFsc : ∀ ξ, FourierTransform.fourier (φ_sc : R3 → ℂ) ξ = Fsc ξ := fun ξ =>
      (congrFun (SchwartzMap.fourier_coe φ_sc) ξ).symm
    refine Fsc.integrable.norm.mono' hg_cont.aestronglyMeasurable (of_forall fun ξ => ?_)
    dsimp only [g_hat]; rw [hFsc, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hinv_eq : FourierTransform.fourierInv g_hat = (ψ : R3 → ℂ) := by
    ext z; rw [hψ z, hφ_sc_fn]
  have hF_g_int : Integrable (FourierTransform.fourier g_hat) volume := by
    have hfg : FourierTransform.fourier g_hat = fun z => (ψ : R3 → ℂ) (-z) := by
      ext z
      rw [← hinv_eq, Real.fourier_eq, Real.fourierInv_eq]
      congr 1; ext ξ; rw [inner_neg_right]
    rw [hfg]
    exact ψ.integrable.comp_neg
  have hF_ψ : ∀ ξ : R3, FourierTransform.fourier (ψ : R3 → ℂ) ξ = g_hat ξ := fun ξ => by
    rw [← hinv_eq]
    exact hg_int.fourier_fourierInv_eq hF_g_int hg_cont.continuousAt
  have hgrp : FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (ψ : R3 → ℂ) ξ) y =
      FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ_sc : R3 → ℂ) ξ) y := by
    refine congrFun (congrArg FourierTransform.fourierInv (funext fun ξ => ?_)) y
    rw [hF_ψ ξ]; dsimp only [g_hat]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hgrp, Real.fourierInv_eq, Real.fourierInv_eq]
  have hsub : ∀ ξ : R3, Real.fourierChar (inner ℝ ξ y) •
      (Complex.exp ((-(4 * Real.pi ^ 2 * (t - τ) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (φ_sc : R3 → ℂ) ξ) =
      ((Real.sqrt lam * lam⁻¹ ^ 3 : ℝ) : ℂ) *
        (Real.fourierChar (inner ℝ (lam⁻¹ • ξ) (lam • (y - x))) •
          (Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖lam⁻¹ • ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (φ : R3 → ℂ) (lam⁻¹ • ξ))) := fun ξ => by
    rw [fourier_rescale_translate φ φ_sc hlam x hφ_sc ξ]
    have hin : inner ℝ (lam⁻¹ • ξ) (lam • (y - x)) = inner ℝ ξ y + (-inner ℝ x ξ) := by
      rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, inner_sub_right, real_inner_comm x ξ]; ring
    have hnsq : lam ^ 2 * (t - τ) * ‖lam⁻¹ • ξ‖ ^ 2 = (t - τ) * ‖ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam), mul_pow]
      field_simp [hlam.ne']
    rw [hin, AddChar.map_add_eq_mul, show 4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖lam⁻¹ • ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * (t - τ) * ‖ξ‖ ^ 2 by nlinarith]
    simp only [Circle.smul_def, smul_eq_mul, Circle.coe_mul]
    ring
  simp_rw [hsub, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
    (f := fun ζ : R3 => Real.fourierChar (inner ℝ ζ (lam • (y - x))) •
      (Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖ζ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (φ : R3 → ℂ) ζ))
    lam⁻¹ (hR := by positivity),
    finrank_R3_lp, Complex.real_smul, ← mul_assoc, inv_pow, inv_inv,
    ← Complex.ofReal_mul, show (Real.sqrt lam * (lam ^ 3)⁻¹) * lam ^ 3 = Real.sqrt lam by
      rw [mul_assoc, inv_mul_cancel₀ (by positivity : (lam ^ 3 : ℝ) ≠ 0), mul_one],
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg lam)]

lemma linear_profile_h2_main : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  refine ⟨tightness_perturbation_part, ?_⟩
  obtain ⟨Ch10, hCh10_pos, hhom10⟩ := homogeneous_strichartz (q := 10) (r := 30 / 13) (by norm_num) (by norm_num) (by norm_num)
  let C_raw : ℝ := 3 * 20 ^ 10 * Ch10 ^ 10
  have hCraw_pos : 0 < C_raw := by dsimp only [C_raw]; positivity
  refine ⟨32 * C_raw, by positivity, ?_, ?_, ?_⟩
  · -- One-sided free L^10 Strichartz bounded by C_S * energy^5
    intro ψ
    have hU_eq : ∀ τ x, FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : R3 → ℂ) ξ) x = schrodSchwartz ψ τ x := fun τ x =>
      (schrodSchwartz_eq_U ψ τ x).symm
    have hU_int : Integrable (fun τ : ℝ => ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10) volume := by
      have : (fun τ : ℝ => ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10) =
          fun τ => ∫ y : R3, ‖schrodSchwartz ψ τ y‖ ^ 10 := by ext τ; congr 1; ext y; rw [hU_eq]
      rw [this]; exact (integrable_schrodSchwartz_L10_and_bound hCh10_pos hhom10 ψ).1
    have hU_full : ∫ τ : ℝ, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10 ≤
        32 * C_raw * (NLSCritical.energy (ψ : R3 → ℂ)) ^ 5 := by
      have h1 : ∫ τ : ℝ, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10 ≤
          C_raw * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 5 := by
        have heq : ∫ τ : ℝ, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10 =
            ∫ τ : ℝ, ∫ y : R3, ‖schrodSchwartz ψ τ y‖ ^ 10 := by
          congr 1; ext τ; congr 1; ext y; rw [hU_eq]
        rw [heq]; exact (integrable_schrodSchwartz_L10_and_bound hCh10_pos hhom10 ψ).2
      have hdj_int : ∀ j : Fin 3, Integrable (fun x : R3 => ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2) volume := fun j =>
        ((SchwartzMap.evalCLM ℝ R3 ℂ (single j 1) (SchwartzMap.fderivCLM ℝ R3 ℂ ψ)).memLp 2 volume).norm.integrable_sq
      have hgrad_le : ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2 ≤
          2 * NLSCritical.energy (ψ : R3 → ℂ) := by
        have hle1 : (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2 ≤
            NLSCritical.energy (ψ : R3 → ℂ) := by
          rw [← integral_finset_sum Finset.univ fun j _ => hdj_int j, ← integral_const_mul]
          exact integral_mono ((integrable_finset_sum Finset.univ fun j _ => hdj_int j).const_mul _)
            (energy_density_integrable ψ)
            fun x => by linarith [show (0 : ℝ) ≤ (1 / 6 : ℝ) * ‖(ψ : R3 → ℂ) x‖ ^ 6 by positivity]
        linarith
      have hgrad_nn : 0 ≤ ∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hpow5 : (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 5 ≤
          32 * (NLSCritical.energy (ψ : R3 → ℂ)) ^ 5 := by
        calc (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 5
            ≤ (2 * NLSCritical.energy (ψ : R3 → ℂ)) ^ 5 := pow_le_pow_left₀ hgrad_nn hgrad_le 5
          _ = 32 * (NLSCritical.energy (ψ : R3 → ℂ)) ^ 5 := by ring
      calc _ ≤ C_raw * (∑ j : Fin 3, ∫ x : R3, ‖fderiv ℝ (ψ : R3 → ℂ) x (single j 1)‖ ^ 2) ^ 5 := h1
        _ ≤ C_raw * (32 * (NLSCritical.energy (ψ : R3 → ℂ)) ^ 5) := mul_le_mul_of_nonneg_left hpow5 hCraw_pos.le
        _ = 32 * C_raw * (NLSCritical.energy (ψ : R3 → ℂ)) ^ 5 := by ring
    constructor
    · have h := setIntegral_mono_set hU_int.integrableOn
        (of_forall fun _ => integral_nonneg fun _ => by positivity)
        (HasSubset.Subset.eventuallyLE (subset_univ (Ici (0 : ℝ))))
      rw [Measure.restrict_univ] at h; exact h.trans hU_full
    · have h := setIntegral_mono_set hU_int.integrableOn
        (of_forall fun _ => integral_nonneg fun _ => by positivity)
        (HasSubset.Subset.eventuallyLE (subset_univ (Iic (0 : ℝ))))
      rw [Measure.restrict_univ] at h; exact h.trans hU_full
  · -- One-sided triangle inequality for U τ (ψ₁ + ψ₂)
    intro ψ₁ ψ₂
    have hU_int : ∀ φ : SchwartzMap R3 ℂ, Integrable (fun τ : ℝ => ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ : R3 → ℂ) ξ) y‖ ^ 10) volume := fun φ => by
      have : (fun τ : ℝ => ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (φ : R3 → ℂ) ξ) y‖ ^ 10) =
          fun τ => ∫ y : R3, ‖schrodSchwartz φ τ y‖ ^ 10 := by
        ext τ; congr 1; ext y; rw [schrodSchwartz_eq_U φ τ y]
      rw [this]; exact (integrable_schrodSchwartz_L10_and_bound hCh10_pos hhom10 φ).1
    have hU_x_int : ∀ (φ : SchwartzMap R3 ℂ) (τ : ℝ), Integrable (fun y : R3 => ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (φ : R3 → ℂ) ξ) y‖ ^ 10) volume := fun φ τ => by
      have h1 : (fun y : R3 => ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (φ : R3 → ℂ) ξ) y‖ ^ 10) =
          fun y => ‖schrodSchwartz φ τ y‖ ^ 10 := by ext y; rw [schrodSchwartz_eq_U φ τ y]
      rw [h1]
      have hL2 : Integrable (fun y : R3 => ‖schrodSchwartz φ τ y‖ ^ 2) volume :=
        ((Lp.memLp (schrodL2 τ (φ.toLp 2 volume))).ae_eq (schrodSchwartz_ae_eq φ τ)).norm.integrable_sq
      have hFint : Integrable (fun ξ : R3 => ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖) volume := by
        have : (fun ξ : R3 => ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖) =
            fun ξ => ‖(FourierTransform.fourier φ : SchwartzMap R3 ℂ) ξ‖ := by
          ext ξ; exact congrArg norm (congrFun (SchwartzMap.fourier_coe φ) ξ).symm
        rw [this]; exact (FourierTransform.fourier φ).integrable.norm
      set B : ℝ := ∫ ξ : R3, ‖FourierTransform.fourier (φ : R3 → ℂ) ξ‖
      have hB : ∀ y : R3, ‖schrodSchwartz φ τ y‖ ≤ B := fun y => by
        rw [schrodSchwartz_eq_U φ τ y, Real.fourierInv_eq]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (of_forall fun ξ => ?_))
        dsimp only; rw [Circle.smul_def, smul_eq_mul, norm_mul, norm_mul, Real.fourierChar_apply,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
      have hcont : Continuous (schrodSchwartz φ τ) := (contDiff_schrodSchwartz φ τ).continuous
      refine (hL2.const_mul (B ^ 8)).mono' (hcont.norm.pow 10).aestronglyMeasurable (of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖schrodSchwartz φ τ y‖ ^ 10 = ‖schrodSchwartz φ τ y‖ ^ 8 * ‖schrodSchwartz φ τ y‖ ^ 2 := by ring
        _ ≤ B ^ 8 * ‖schrodSchwartz φ τ y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB y) 8) (sq_nonneg _)
    have hpt_τ : ∀ τ : ℝ, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier ((ψ₁ + ψ₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) y‖ ^ 10 ≤
        2 ^ 10 * (∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ) y‖ ^ 10) +
        2 ^ 10 * (∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ) y‖ ^ 10) := fun τ => by
      have hint_rhs : Integrable (fun y : R3 =>
          2 ^ 10 * ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ) y‖ ^ 10 +
          2 ^ 10 * ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ) y‖ ^ 10) volume :=
        ((hU_x_int ψ₁ τ).const_mul (2 ^ 10)).add ((hU_x_int ψ₂ τ).const_mul (2 ^ 10))
      have h1 := integral_mono (hU_x_int (ψ₁ + ψ₂) τ) hint_rhs fun y => by
        rw [U_schwartz_add_lp ψ₁ ψ₂ τ y]; exact norm_add_pow10_le_lp _ _
      rwa [integral_add ((hU_x_int ψ₁ τ).const_mul _) ((hU_x_int ψ₂ τ).const_mul _),
        integral_const_mul, integral_const_mul] at h1
    have hset : ∀ S : Set ℝ, MeasurableSet S →
        ∫ τ in S, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier ((ψ₁ + ψ₂ : SchwartzMap R3 ℂ) : R3 → ℂ) ξ) y‖ ^ 10 ≤
        2 ^ 10 * (∫ τ in S, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ) y‖ ^ 10) +
        2 ^ 10 * (∫ τ in S, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ) y‖ ^ 10) := fun S hS => by
      have hint_rhs : IntegrableOn (fun τ : ℝ =>
          2 ^ 10 * (∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (ψ₁ : R3 → ℂ) ξ) y‖ ^ 10) +
          2 ^ 10 * (∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * τ * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (ψ₂ : R3 → ℂ) ξ) y‖ ^ 10)) S volume :=
        (((hU_int ψ₁).const_mul (2 ^ 10)).add ((hU_int ψ₂).const_mul (2 ^ 10))).integrableOn
      have h1 := setIntegral_mono_on (hU_int (ψ₁ + ψ₂)).integrableOn hint_rhs hS fun τ _ => hpt_τ τ
      rwa [integral_add ((hU_int ψ₁).const_mul _).integrableOn ((hU_int ψ₂).const_mul _).integrableOn,
        integral_const_mul, integral_const_mul] at h1
    exact ⟨hset (Ici 0) measurableSet_Ici, hset (Iic 0) measurableSet_Iic⟩
  · -- One-sided free L^10 vanishing for time-divergent profiles
    intro φ δ hδ
    let F : ℝ → ℝ := fun s => ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
      Complex.exp ((-(4 * Real.pi ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
        FourierTransform.fourier (φ : R3 → ℂ) ξ) y‖ ^ 10
    have hF_int : Integrable F volume := by
      have : F = fun s => ∫ y : R3, ‖schrodSchwartz φ s y‖ ^ 10 := by
        ext s; dsimp only [F]; congr 1; ext y; rw [schrodSchwartz_eq_U φ s y]
      rw [this]; exact (integrable_schrodSchwartz_L10_and_bound hCh10_pos hhom10 φ).1
    have hF_nn : ∀ s : ℝ, 0 ≤ F s := fun s => integral_nonneg fun _ => by positivity
    have htend_neg : Tendsto (fun n : ℕ => ∫ s in Iic (-((n : ℝ) + 1)), F s) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ s in Iic (-((n : ℝ) + 1)), F s =
          ∫ s : ℝ, (Iic (-((n : ℝ) + 1))).indicator F s := fun n => (integral_indicator measurableSet_Iic).symm
      simp_rw [heq]; rw [show (0 : ℝ) = ∫ _s : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence F
        (fun n => hF_int.aestronglyMeasurable.indicator measurableSet_Iic)
        hF_int (fun n => of_forall fun s => ?_) (of_forall fun s => ?_)
      · by_cases hs : s ∈ Iic (-((n : ℝ) + 1))
        · rw [indicator_of_mem hs, Real.norm_of_nonneg (hF_nn s)]
        · rw [indicator_of_notMem hs, norm_zero]; exact hF_nn s
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil (-s) + 1)] with n hn
        have hnot : s ∉ Iic (-((n : ℝ) + 1)) := by
          simp only [mem_Iic, not_le]
          have h1 : -s ≤ (Nat.ceil (-s) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (-s) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [indicator_of_notMem hnot]
    have htend_pos : Tendsto (fun n : ℕ => ∫ s in Ici ((n : ℝ) + 1), F s) atTop (𝓝 0) := by
      have heq : ∀ n : ℕ, ∫ s in Ici ((n : ℝ) + 1), F s =
          ∫ s : ℝ, (Ici ((n : ℝ) + 1)).indicator F s := fun n => (integral_indicator measurableSet_Ici).symm
      simp_rw [heq]; rw [show (0 : ℝ) = ∫ _s : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence F
        (fun n => hF_int.aestronglyMeasurable.indicator measurableSet_Ici)
        hF_int (fun n => of_forall fun s => ?_) (of_forall fun s => ?_)
      · by_cases hs : s ∈ Ici ((n : ℝ) + 1)
        · rw [indicator_of_mem hs, Real.norm_of_nonneg (hF_nn s)]
        · rw [indicator_of_notMem hs, norm_zero]; exact hF_nn s
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil s + 1)] with n hn
        have hnot : s ∉ Ici ((n : ℝ) + 1) := by
          simp only [mem_Ici, not_le]
          have h1 : s ≤ (Nat.ceil s : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil s : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        rw [indicator_of_notMem hnot]
    obtain ⟨n, hn_neg, hn_pos⟩ :=
      ((htend_neg.eventually (Iio_mem_nhds hδ)).and (htend_pos.eventually (Iio_mem_nhds hδ))).exists
    set T₀ : ℝ := (n : ℝ) + 1
    refine ⟨T₀, by positivity, fun lam hlam x τ ψ hψ => ?_⟩
    have hpt_t : ∀ t : ℝ, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
        Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
          FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10 =
        lam ^ 2 * F (lam ^ 2 * (t - τ)) := fun t => by
      have hfun : (fun y : R3 => ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10) =
          fun y => lam ^ 5 * ‖FourierTransform.fourierInv (fun ξ =>
            Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
              FourierTransform.fourier (φ : R3 → ℂ) ξ) (lam • (y - x))‖ ^ 10 := by
        ext y; rw [U_profile_norm_eq φ ψ hlam x τ t hψ y, mul_pow]
        have hsq : Real.sqrt lam ^ 10 = lam ^ 5 := by
          rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, Real.sq_sqrt hlam.le]
        rw [hsq]
      rw [hfun, integral_const_mul]
      have hshift := integral_add_right_eq_self (μ := (volume : Measure R3))
        (fun y : R3 => ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (φ : R3 → ℂ) ξ) (lam • (y - x))‖ ^ 10) x
      rw [← hshift]
      simp_rw [add_sub_cancel_right]
      rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure R3))
        (f := fun y : R3 => ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * (lam ^ 2 * (t - τ)) * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (φ : R3 → ℂ) ξ) y‖ ^ 10)
        lam (hR := hlam.le),
        finrank_R3_lp, smul_eq_mul, ← mul_assoc]
      congr 1; field_simp [hlam.ne']
    have hchg_set : ∀ (S T : Set ℝ), MeasurableSet S → MeasurableSet T →
        (∀ t : ℝ, t ∈ S ↔ lam ^ 2 * (t - τ) ∈ T) →
        ∫ t in S, ∫ y : R3, ‖FourierTransform.fourierInv (fun ξ =>
          Complex.exp ((-(4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * Complex.I) *
            FourierTransform.fourier (ψ : R3 → ℂ) ξ) y‖ ^ 10 =
        ∫ s in T, F s := fun S T hS hT hiff => by
      simp_rw [hpt_t, integral_const_mul]
      rw [← integral_indicator hS, ← integral_indicator hT]
      have hind : (fun t : ℝ => S.indicator (fun t => F (lam ^ 2 * (t - τ))) t) =
          fun t => T.indicator F ((lam ^ 2 : ℝ) • t + (-lam ^ 2 * τ)) := by
        ext t
        have heq : (lam ^ 2 : ℝ) • t + (-lam ^ 2 * τ) = lam ^ 2 * (t - τ) := by simp only [smul_eq_mul]; ring
        rw [heq]
        by_cases ht : t ∈ S
        · rw [indicator_of_mem ht, indicator_of_mem ((hiff t).mp ht)]
        · rw [indicator_of_notMem ht, indicator_of_notMem (mt (hiff t).mpr ht)]
      rw [hind, Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℝ))
        (f := fun u : ℝ => T.indicator F (u + (-lam ^ 2 * τ))) (lam ^ 2) (hR := by positivity),
        Module.finrank_self, pow_one, smul_eq_mul,
        integral_add_right_eq_self (μ := (volume : Measure ℝ)) (T.indicator F) (-lam ^ 2 * τ),
        ← mul_assoc, mul_inv_cancel₀ (by positivity : (lam ^ 2 : ℝ) ≠ 0), one_mul]
    constructor
    · intro hT_le
      rw [hchg_set (Iic (0 : ℝ)) (Iic (-(lam ^ 2 * τ))) measurableSet_Iic measurableSet_Iic fun t => by
        simp only [mem_Iic]
        have hl2 : 0 < lam ^ 2 := by positivity
        constructor <;> intro h <;> nlinarith]
      refine (setIntegral_mono_set hF_int.integrableOn (of_forall hF_nn)
        (of_forall fun s hs => show s ≤ -T₀ by have hs' : s ≤ -(lam ^ 2 * τ) := hs; linarith)).trans hn_neg.le
    · intro hT_le
      rw [hchg_set (Ici (0 : ℝ)) (Ici (-(lam ^ 2 * τ))) measurableSet_Ici measurableSet_Ici fun t => by
        simp only [mem_Ici]
        have hl2 : 0 < lam ^ 2 := by positivity
        constructor <;> intro h <;> nlinarith]
      refine (setIntegral_mono_set hF_int.integrableOn (of_forall hF_nn)
        (of_forall fun s hs => show T₀ ≤ s by have hs' : -(lam ^ 2 * τ) ≤ s := hs; linarith)).trans hn_pos.le

end WeakDuhamel

end NLSCriticalH1Proof

theorem OMA.solution : OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  NLSCriticalH1Proof.linear_profile_h2_main
