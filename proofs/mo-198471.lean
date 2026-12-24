import OMAStatements.S_mo_198471
import Mathlib

-- Problem: Multivariate Maximal Hilbert Transform (mo-198471)
-- Credit: @meishijin10086

namespace OMA_mo_198471

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-! ### Stage 1: ENNReal Layercake, Marcinkiewicz Interpolation, and 1D Hardy-Littlewood Maximal Inequality -/

lemma lintegral_Ioi_rpow_indicator {q : ℝ} (hq : 0 < q) (y : ℝ≥0∞) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      (Set.indicator {t : ℝ | ENNReal.ofReal t < y} (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t)) =
    y ^ q := by
  by_cases hy0 : y = 0
  · subst hy0
    simp [ENNReal.zero_rpow_of_pos hq]
  by_cases hytop : y = ⊤
  · subst hytop
    rw [ENNReal.top_rpow_of_pos hq]
    have hind : ∀ t ∈ Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t =
        ENNReal.ofReal (q * t ^ (q - 1)) := by
      intro t _
      simp [Set.indicator_of_mem, ENNReal.ofReal_lt_top]
    rw [setLIntegral_congr_fun measurableSet_Ioi hind]
    rw [eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun B hB => ?_
    obtain ⟨b, hb⟩ : ∃ b : ℝ, 0 < b ∧ B ≤ ENNReal.ofReal (b ^ q) := by
      refine ⟨max 1 ((B.toReal + 1) ^ q⁻¹), by positivity, ?_⟩
      have hBne : B ≠ ⊤ := hB.ne
      have h1 : B.toReal ≤ (max 1 ((B.toReal + 1) ^ q⁻¹)) ^ q := by
        have h2 : (B.toReal + 1) ^ q⁻¹ ≤ max 1 ((B.toReal + 1) ^ q⁻¹) := le_max_right _ _
        have h3 : ((B.toReal + 1) ^ q⁻¹) ^ q = B.toReal + 1 := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hq.ne', Real.rpow_one]
        calc B.toReal ≤ B.toReal + 1 := by linarith
          _ = ((B.toReal + 1) ^ q⁻¹) ^ q := h3.symm
          _ ≤ (max 1 ((B.toReal + 1) ^ q⁻¹)) ^ q := Real.rpow_le_rpow (by positivity) h2 hq.le
      calc B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hBne).symm
        _ ≤ ENNReal.ofReal ((max 1 ((B.toReal + 1) ^ q⁻¹)) ^ q) := ENNReal.ofReal_le_ofReal h1
    refine hb.2.trans ?_
    have hsub : Set.Ioc (0 : ℝ) b ⊆ Set.Ioi (0 : ℝ) := fun _ ht => ht.1
    refine le_trans ?_ (lintegral_mono_set hsub)
    have hint_eq : ∫ t in (0 : ℝ)..b, q * t ^ (q - 1) = b ^ q := by
      have h1 := integral_rpow (a := (0 : ℝ)) (b := b) (r := q - 1) (Or.inl (by linarith))
      rw [intervalIntegral.integral_const_mul, h1]
      have h0 : (0 : ℝ) ^ (q - 1 + 1) = 0 := by
        rw [sub_add_cancel]; exact Real.zero_rpow hq.ne'
      rw [h0, sub_zero, sub_add_cancel]
      field_simp [hq.ne']
    have hint_int : IntervalIntegrable (fun t : ℝ => q * t ^ (q - 1)) volume 0 b :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
    have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) b, 0 ≤ q * t ^ (q - 1) := fun t ht =>
      mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _)
    have hlint := ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp hint_int)
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)
    rw [← intervalIntegral.integral_of_le hb.1.le, hint_eq] at hlint
    exact hlint.le
  · set c : ℝ := y.toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos hy0 hytop
    have hy_eq : y = ENNReal.ofReal c := (ENNReal.ofReal_toReal hytop).symm
    rw [hy_eq, ENNReal.ofReal_rpow_of_pos hc_pos]
    have hind : ∀ t ∈ Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal c}
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t =
        Set.indicator (Set.Ioo (0 : ℝ) c) (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t := by
      intro t ht
      by_cases htc : t < c
      · have h1 : ENNReal.ofReal t < ENNReal.ofReal c := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr htc
        simp [h1, Set.mem_Ioi.mp ht, htc]
      · have h1 : ¬ ENNReal.ofReal t < ENNReal.ofReal c := by
          rw [ENNReal.ofReal_lt_ofReal_iff hc_pos]; exact htc
        have h2 : t ∉ Set.Ioo (0 : ℝ) c := fun h => htc h.2
        simp [h1, h2]
    rw [setLIntegral_congr_fun measurableSet_Ioi hind,
      lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo (0 : ℝ) c ∩ Set.Ioi 0 = Set.Ioo 0 c := Set.inter_eq_left.mpr fun _ h => h.1
    rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hint_eq : ∫ t in (0 : ℝ)..c, q * t ^ (q - 1) = c ^ q := by
      have h1 := integral_rpow (a := (0 : ℝ)) (b := c) (r := q - 1) (Or.inl (by linarith))
      rw [intervalIntegral.integral_const_mul, h1]
      have h0 : (0 : ℝ) ^ (q - 1 + 1) = 0 := by
        rw [sub_add_cancel]; exact Real.zero_rpow hq.ne'
      rw [h0, sub_zero, sub_add_cancel]
      field_simp [hq.ne']
    have hint_int : IntervalIntegrable (fun t : ℝ => q * t ^ (q - 1)) volume 0 c :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul q
    have hnn : ∀ t ∈ Set.Ioc (0 : ℝ) c, 0 ≤ q * t ^ (q - 1) := fun t ht =>
      mul_nonneg hq.le (Real.rpow_nonneg ht.1.le _)
    have hlint := ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc_pos.le).mp hint_int)
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn)
    rw [← intervalIntegral.integral_of_le hc_pos.le, hint_eq] at hlint
    exact hlint.symm

lemma lintegral_rpow_eq_layercake {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {q : ℝ} (hq : 0 < q) :
    (∫⁻ x, (g x) ^ q ∂μ) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 1)) * μ {x | ENNReal.ofReal t < g x} := by
  let g' : α → ℝ≥0∞ := hg.mk g
  have hg'_m : Measurable g' := hg.measurable_mk
  have hge : g =ᵐ[μ] g' := hg.ae_eq_mk
  have hlhs : (∫⁻ x, (g x) ^ q ∂μ) = ∫⁻ x, (g' x) ^ q ∂μ :=
    lintegral_congr_ae (hge.mono fun _ h => by dsimp only; rw [h])
  have hrhs : (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 1)) * μ {x | ENNReal.ofReal t < g x}) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 1)) * μ {x | ENNReal.ofReal t < g' x} := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 1
    exact measure_congr (hge.mono fun _ h => by change (ENNReal.ofReal t < g _) = (ENNReal.ofReal t < g' _); rw [h])
  rw [hlhs, hrhs]
  have hS_meas : MeasurableSet {p : α × ℝ | ENNReal.ofReal p.2 < g' p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg'_m.comp measurable_fst)
  have hF_meas : Measurable (Function.uncurry fun (x : α) (t : ℝ) =>
      Set.indicator {t : ℝ | ENNReal.ofReal t < g' x}
        (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t) := by
    have heq : (Function.uncurry fun (x : α) (t : ℝ) =>
        Set.indicator {t : ℝ | ENNReal.ofReal t < g' x}
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t) =
        Set.indicator {p : α × ℝ | ENNReal.ofReal p.2 < g' p.1}
          (fun p => ENNReal.ofReal (q * p.2 ^ (q - 1))) := by
      ext ⟨x, t⟩; by_cases h : ENNReal.ofReal t < g' x <;> simp [h]
    rw [heq]
    refine Measurable.indicator ?_ hS_meas
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const (q - 1)))
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    hF_meas.aemeasurable
  have hleft : (∫⁻ x, (g' x) ^ q ∂μ) =
      ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal t < g' x}
          (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t) ∂μ := by
    refine lintegral_congr fun x => (lintegral_Ioi_rpow_indicator hq (g' x)).symm
  rw [hleft, hswap]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hset : MeasurableSet {x : α | ENNReal.ofReal t < g' x} :=
    measurableSet_lt measurable_const hg'_m
  have hind_eq : (fun x : α =>
      Set.indicator {t : ℝ | ENNReal.ofReal t < g' x}
        (fun t => ENNReal.ofReal (q * t ^ (q - 1))) t) =
      Set.indicator {x : α | ENNReal.ofReal t < g' x} (fun _ => ENNReal.ofReal (q * t ^ (q - 1))) := by
    ext x; by_cases hx : ENNReal.ofReal t < g' x <;> simp [hx]
  rw [hind_eq, lintegral_indicator hset, setLIntegral_const]

lemma lintegral_Ioi_pow_le {a : ℝ} (ha : 0 < a) (c : ℝ) (hc : 0 ≤ c) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      Set.indicator {t : ℝ | t < c} (fun t => ENNReal.ofReal (t ^ (a - 1))) t) =
    ENNReal.ofReal (c ^ a / a) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hind : ∀ t ∈ Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | t < (0 : ℝ)} (fun t => ENNReal.ofReal (t ^ (a - 1))) t = 0 := by
      intro t ht
      exact Set.indicator_of_notMem (show t ∉ {t : ℝ | t < 0} from not_lt.mpr (Set.mem_Ioi.mp ht).le) _
    rw [setLIntegral_congr_fun measurableSet_Ioi hind, lintegral_zero, Real.zero_rpow ha.ne',
      zero_div, ENNReal.ofReal_zero]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := lintegral_Ioi_rpow_indicator ha (ENNReal.ofReal c)
    rw [ENNReal.ofReal_rpow_of_pos hc_pos] at h1
    have hfactor : ∀ t ∈ Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal t < ENNReal.ofReal c}
          (fun t => ENNReal.ofReal (a * t ^ (a - 1))) t =
        ENNReal.ofReal a *
          Set.indicator {t : ℝ | t < c} (fun t => ENNReal.ofReal (t ^ (a - 1))) t := by
      intro t ht
      by_cases htc : t < c
      · have hm : ENNReal.ofReal t < ENNReal.ofReal c := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr htc
        simp [hm, htc, ENNReal.ofReal_mul ha.le]
      · have hm : ¬ ENNReal.ofReal t < ENNReal.ofReal c := by
          rw [ENNReal.ofReal_lt_ofReal_iff hc_pos]; exact htc
        simp [hm, htc]
    rw [setLIntegral_congr_fun measurableSet_Ioi hfactor,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have ha_ne0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
    have hdiv : (∫⁻ t in Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | t < c} (fun t => ENNReal.ofReal (t ^ (a - 1))) t) =
        (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (c ^ a) := by
      rw [← h1, ← mul_assoc, ENNReal.inv_mul_cancel ha_ne0 ENNReal.ofReal_ne_top, one_mul]
    rw [hdiv, ← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
      inv_mul_eq_div]

lemma lintegral_Ioi_pow_ge {b : ℝ} (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    (∫⁻ t in Set.Ioi (0 : ℝ),
      Set.indicator {t : ℝ | c ≤ t} (fun t => ENNReal.ofReal (t ^ (-b - 1))) t) =
    ENNReal.ofReal (c ^ (-b) / b) := by
  have hind : ∀ t ∈ Set.Ioi (0 : ℝ),
      Set.indicator {t : ℝ | c ≤ t} (fun t => ENNReal.ofReal (t ^ (-b - 1))) t =
      Set.indicator (Set.Ici c) (fun t => ENNReal.ofReal (t ^ (-b - 1))) t := fun _ _ => rfl
  rw [setLIntegral_congr_fun measurableSet_Ioi hind,
    lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  have hinter : Set.Ici c ∩ Set.Ioi (0 : ℝ) = Set.Ici c := Set.inter_eq_left.mpr fun _ h => hc.trans_le h
  rw [hinter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hint_eq : ∫ t in Set.Ioi c, t ^ (-b - 1) = c ^ (-b) / b := by
    have h1 := integral_Ioi_rpow_of_lt (a := -b - 1) (c := c) (by linarith) hc
    have h2 : (-b - 1 : ℝ) + 1 = -b := by ring
    rw [h2] at h1
    rw [h1]
    field_simp [hb.ne']
  have hint_int : IntegrableOn (fun t : ℝ => t ^ (-b - 1)) (Set.Ioi c) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hc
  have hnn : ∀ t ∈ Set.Ioi c, 0 ≤ t ^ (-b - 1) := fun t ht =>
    Real.rpow_nonneg (hc.trans ht).le _
  have hlint := ofReal_integral_eq_lintegral_ofReal hint_int
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)
  rw [hint_eq] at hlint
  exact hlint.symm

lemma meas_lt_le_lintegral_rpow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    μ {x | ENNReal.ofReal t < g x} ≤ ENNReal.ofReal (t⁻¹ ^ p) * ∫⁻ x, (g x) ^ p ∂μ := by
  have hsub : {x | ENNReal.ofReal t < g x} ⊆ {x | ENNReal.ofReal (t ^ p) ≤ (g x) ^ p} := by
    intro x hx
    change ENNReal.ofReal (t ^ p) ≤ (g x) ^ p
    rw [← ENNReal.ofReal_rpow_of_pos ht]
    exact ENNReal.rpow_le_rpow hx.le hp.le
  have hmark := mul_meas_ge_le_lintegral₀ (hg.pow_const p) (ENNReal.ofReal (t ^ p))
  have hle : ENNReal.ofReal (t ^ p) * μ {x | ENNReal.ofReal t < g x} ≤ ∫⁻ x, (g x) ^ p ∂μ :=
    (mul_le_mul_right (measure_mono hsub) _).trans hmark
  have hpos : ENNReal.ofReal (t ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht p)).ne'
  calc μ {x | ENNReal.ofReal t < g x}
      = (ENNReal.ofReal (t ^ p))⁻¹ * (ENNReal.ofReal (t ^ p) * μ {x | ENNReal.ofReal t < g x}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal (t ^ p))⁻¹ * ∫⁻ x, (g x) ^ p ∂μ := mul_le_mul_right hle _
    _ = ENNReal.ofReal (t⁻¹ ^ p) * ∫⁻ x, (g x) ^ p ∂μ := by
        rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht p), Real.inv_rpow ht.le]

/-- Elementary layercake Marcinkiewicz interpolation between strong (p0, p0) and strong (p1, p1). -/
lemma marcinkiewicz_interp_strong {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {E : Type*} [NormedAddCommGroup E]
    {T : (α → E) → (α → ℝ≥0∞)}
    {p₀ p₁ p : ℝ} (hp₀ : 0 < p₀) (hp0p : p₀ < p) (hpp1 : p < p₁)
    {A₀ A₁ : ℝ≥0∞}
    (hT_meas : ∀ g : α → E, AEStronglyMeasurable g μ → AEMeasurable (T g) μ)
    (hT_sub : ∀ g₁ g₂ : α → E, MemLp g₁ (ENNReal.ofReal p₀) μ → MemLp g₂ (ENNReal.ofReal p₁) μ →
      ∀ x, T (g₁ + g₂) x ≤ T g₁ x + T g₂ x)
    (hT_p0 : ∀ g : α → E, MemLp g (ENNReal.ofReal p₀) μ →
      (∫⁻ x, (T g x) ^ p₀ ∂μ) ≤ A₀ * ∫⁻ x, (ENNReal.ofReal ‖g x‖) ^ p₀ ∂μ)
    (hT_p1 : ∀ g : α → E, MemLp g (ENNReal.ofReal p₁) μ →
      (∫⁻ x, (T g x) ^ p₁ ∂μ) ≤ A₁ * ∫⁻ x, (ENNReal.ofReal ‖g x‖) ^ p₁ ∂μ)
    {f : α → E} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫⁻ x, (T f x) ^ p ∂μ) ≤
      (ENNReal.ofReal (p * 2 ^ p₀ / (p - p₀)) * A₀ +
       ENNReal.ofReal (p * 2 ^ p₁ / (p₁ - p)) * A₁) *
      ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
  have hp : 0 < p := hp₀.trans hp0p
  have hp₁ : 0 < p₁ := hp.trans hpp1
  let f' : α → E := hf.aestronglyMeasurable.mk f
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf_int_lt : ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ < ⊤ := by
    have hsn := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top] at hsn
    rw [ENNReal.toReal_ofReal hp.le] at hsn
    have h1 : (∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ) ^ (1 / p) < ⊤ := by
      simpa only [ofReal_norm] using hsn
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at h1
    exact lt_irrefl ⊤ h1
  rw [lintegral_rpow_eq_layercake (hT_meas f hf.aestronglyMeasurable) hp]
  have htail : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | ENNReal.ofReal t < T f x} ≤
        (ENNReal.ofReal (p * 2 ^ p₀) * A₀) *
          (∫⁻ x, Set.indicator {x | t < ‖f' x‖}
            (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) +
        (ENNReal.ofReal (p * 2 ^ p₁) * A₁) *
          (∫⁻ x, Set.indicator {x | ‖f' x‖ ≤ t}
            (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) := by
    intro t ht
    have ht_pos : 0 < t := ht
    let S₁ : Set α := {x | t < ‖f' x‖}
    let S₂ : Set α := {x | ‖f' x‖ ≤ t}
    have hS₁_m : MeasurableSet S₁ := measurableSet_lt measurable_const hf'_sm.norm.measurable
    have hS₂_m : MeasurableSet S₂ := measurableSet_le hf'_sm.norm.measurable measurable_const
    let f₁ : α → E := Set.indicator {x | t < ‖f x‖} f
    let f₂ : α → E := Set.indicator {x | ‖f x‖ ≤ t} f
    have hsplit : f = f₁ + f₂ := by
      ext x
      by_cases hx : t < ‖f x‖
      · have hx2 : ¬ ‖f x‖ ≤ t := not_le.mpr hx
        simp [f₁, f₂, hx, hx2]
      · have hx2 : ‖f x‖ ≤ t := not_lt.mp hx
        simp [f₁, f₂, hx, hx2]
    have hf₁_ae : f₁ =ᵐ[μ] Set.indicator S₁ f' :=
      hff'.mono fun x hx => by by_cases h : t < ‖f' x‖ <;> simp [f₁, S₁, hx, h]
    have hf₂_ae : f₂ =ᵐ[μ] Set.indicator S₂ f' :=
      hff'.mono fun x hx => by by_cases h : ‖f' x‖ ≤ t <;> simp [f₂, S₂, hx, h]
    have hf₁_sm : AEStronglyMeasurable f₁ μ :=
      (hf'_sm.indicator hS₁_m).aestronglyMeasurable.congr hf₁_ae.symm
    have hf₂_sm : AEStronglyMeasurable f₂ μ :=
      (hf'_sm.indicator hS₂_m).aestronglyMeasurable.congr hf₂_ae.symm
    have hf₁_mem : MemLp f₁ (ENNReal.ofReal p₀) μ := by
      refine ⟨hf₁_sm, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp₀).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp₀.le]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      have hle : (∫⁻ x, (‖f₁ x‖ₑ) ^ p₀ ∂μ) ≤
          ENNReal.ofReal (t ^ (p₀ - p)) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        by_cases hx : t < ‖f x‖
        · simp only [f₁, Set.indicator_of_mem (show x ∈ {x | t < ‖f x‖} from hx), ← ofReal_norm]
          rw [ENNReal.ofReal_rpow_of_pos (ht_pos.trans hx),
            ENNReal.ofReal_rpow_of_pos (ht_pos.trans hx),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : ‖f x‖ ^ (p₀ - p) ≤ t ^ (p₀ - p) :=
            Real.rpow_le_rpow_of_nonpos ht_pos hx.le (by linarith)
          calc ‖f x‖ ^ p₀ = ‖f x‖ ^ (p₀ - p) * ‖f x‖ ^ p := by
                rw [← Real.rpow_add (ht_pos.trans hx), sub_add_cancel]
            _ ≤ t ^ (p₀ - p) * ‖f x‖ ^ p :=
                mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (ht_pos.trans hx).le _)
        · simp [f₁, Set.indicator_of_notMem (show x ∉ {x | t < ‖f x‖} from hx), ENNReal.zero_rpow_of_pos hp₀]
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int_lt)
    have hf₂_mem : MemLp f₂ (ENNReal.ofReal p₁) μ := by
      refine ⟨hf₂_sm, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp₁).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hp₁.le]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
      have hle : (∫⁻ x, (‖f₂ x‖ₑ) ^ p₁ ∂μ) ≤
          ENNReal.ofReal (t ^ (p₁ - p)) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        by_cases hx : ‖f x‖ ≤ t
        · simp only [f₂, Set.indicator_of_mem (show x ∈ {x | ‖f x‖ ≤ t} from hx), ← ofReal_norm]
          by_cases hfx0 : ‖f x‖ = 0
          · simp [hfx0, ENNReal.zero_rpow_of_pos hp₁]
          · have hfx_pos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx0)
            rw [ENNReal.ofReal_rpow_of_pos hfx_pos, ENNReal.ofReal_rpow_of_pos hfx_pos,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow : ‖f x‖ ^ (p₁ - p) ≤ t ^ (p₁ - p) :=
              Real.rpow_le_rpow hfx_pos.le hx (by linarith)
            calc ‖f x‖ ^ p₁ = ‖f x‖ ^ (p₁ - p) * ‖f x‖ ^ p := by
                  rw [← Real.rpow_add hfx_pos, sub_add_cancel]
              _ ≤ t ^ (p₁ - p) * ‖f x‖ ^ p :=
                  mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hfx_pos.le _)
        · simp [f₂, Set.indicator_of_notMem (show x ∉ {x | ‖f x‖ ≤ t} from hx), ENNReal.zero_rpow_of_pos hp₁]
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int_lt)
    have hsub_set : {x | ENNReal.ofReal t < T f x} ⊆
        {x | ENNReal.ofReal (t / 2) < T f₁ x} ∪ {x | ENNReal.ofReal (t / 2) < T f₂ x} := by
      intro x hx
      rw [hsplit] at hx
      have hle := hT_sub f₁ f₂ hf₁_mem hf₂_mem x
      by_contra hnot
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hnot
      have hsum : T f₁ x + T f₂ x ≤ ENNReal.ofReal t := by
        calc T f₁ x + T f₂ x ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) :=
              add_le_add hnot.1 hnot.2
          _ = ENNReal.ofReal (t / 2 + t / 2) := (ENNReal.ofReal_add (by linarith) (by linarith)).symm
          _ = ENNReal.ofReal t := by ring_nf
      exact not_lt_of_ge (hle.trans hsum) hx
    have hmu_le : μ {x | ENNReal.ofReal t < T f x} ≤
        ENNReal.ofReal ((t / 2)⁻¹ ^ p₀) * (A₀ * ∫⁻ x, (ENNReal.ofReal ‖f₁ x‖) ^ p₀ ∂μ) +
        ENNReal.ofReal ((t / 2)⁻¹ ^ p₁) * (A₁ * ∫⁻ x, (ENNReal.ofReal ‖f₂ x‖) ^ p₁ ∂μ) := by
      refine (measure_mono hsub_set).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
      · exact (meas_lt_le_lintegral_rpow (hT_meas f₁ hf₁_sm) hp₀ (by linarith)).trans
          (mul_le_mul_right (hT_p0 f₁ hf₁_mem) _)
      · exact (meas_lt_le_lintegral_rpow (hT_meas f₂ hf₂_sm) hp₁ (by linarith)).trans
          (mul_le_mul_right (hT_p1 f₂ hf₂_mem) _)
    have h1_eq : (∫⁻ x, (ENNReal.ofReal ‖f₁ x‖) ^ p₀ ∂μ) =
        ∫⁻ x, Set.indicator S₁ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ := by
      refine lintegral_congr_ae (hf₁_ae.mono fun x hx => ?_)
      dsimp only
      rw [hx]
      by_cases hxS : x ∈ S₁
      · simp [hxS]
      · simp [hxS, ENNReal.zero_rpow_of_pos hp₀]
    have h2_eq : (∫⁻ x, (ENNReal.ofReal ‖f₂ x‖) ^ p₁ ∂μ) =
        ∫⁻ x, Set.indicator S₂ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ := by
      refine lintegral_congr_ae (hf₂_ae.mono fun x hx => ?_)
      dsimp only
      rw [hx]
      by_cases hxS : x ∈ S₂
      · simp [hxS]
      · simp [hxS, ENNReal.zero_rpow_of_pos hp₁]
    have hcoeff0 : ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal ((t / 2)⁻¹ ^ p₀) =
        ENNReal.ofReal (p * 2 ^ p₀) * ENNReal.ofReal (t ^ (p - p₀ - 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have htinv : (t / 2)⁻¹ ^ p₀ = 2 ^ p₀ * t ^ (-p₀) := by
        rw [inv_div, div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr ht_pos.le),
          Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
      rw [htinv]
      have hpow : t ^ (p - 1) * t ^ (-p₀) = t ^ (p - p₀ - 1) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc p * t ^ (p - 1) * (2 ^ p₀ * t ^ (-p₀)) = p * 2 ^ p₀ * (t ^ (p - 1) * t ^ (-p₀)) := by ring
        _ = p * 2 ^ p₀ * t ^ (p - p₀ - 1) := by rw [hpow]
    have hcoeff1 : ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal ((t / 2)⁻¹ ^ p₁) =
        ENNReal.ofReal (p * 2 ^ p₁) * ENNReal.ofReal (t ^ (p - p₁ - 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have htinv : (t / 2)⁻¹ ^ p₁ = 2 ^ p₁ * t ^ (-p₁) := by
        rw [inv_div, div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr ht_pos.le),
          Real.inv_rpow ht_pos.le, Real.rpow_neg ht_pos.le]
      rw [htinv]
      have hpow : t ^ (p - 1) * t ^ (-p₁) = t ^ (p - p₁ - 1) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc p * t ^ (p - 1) * (2 ^ p₁ * t ^ (-p₁)) = p * 2 ^ p₁ * (t ^ (p - 1) * t ^ (-p₁)) := by ring
        _ = p * 2 ^ p₁ * t ^ (p - p₁ - 1) := by rw [hpow]
    refine (mul_le_mul_right hmu_le _).trans ?_
    rw [mul_add, h1_eq, h2_eq]
    refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
    · calc ENNReal.ofReal (p * t ^ (p - 1)) *
              (ENNReal.ofReal ((t / 2)⁻¹ ^ p₀) * (A₀ * ∫⁻ x, Set.indicator S₁ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ))
          = (ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal ((t / 2)⁻¹ ^ p₀)) *
              (A₀ * ∫⁻ x, Set.indicator S₁ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) := by ring
        _ = (ENNReal.ofReal (p * 2 ^ p₀) * A₀) *
              (ENNReal.ofReal (t ^ (p - p₀ - 1)) * ∫⁻ x, Set.indicator S₁ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) := by
              rw [hcoeff0]; ring
        _ = (ENNReal.ofReal (p * 2 ^ p₀) * A₀) *
              ∫⁻ x, Set.indicator S₁ (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ := by
              congr 1
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun x => ?_
              by_cases hx : x ∈ S₁ <;> simp [hx]
    · calc ENNReal.ofReal (p * t ^ (p - 1)) *
              (ENNReal.ofReal ((t / 2)⁻¹ ^ p₁) * (A₁ * ∫⁻ x, Set.indicator S₂ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ))
          = (ENNReal.ofReal (p * t ^ (p - 1)) * ENNReal.ofReal ((t / 2)⁻¹ ^ p₁)) *
              (A₁ * ∫⁻ x, Set.indicator S₂ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) := by ring
        _ = (ENNReal.ofReal (p * 2 ^ p₁) * A₁) *
              (ENNReal.ofReal (t ^ (p - p₁ - 1)) * ∫⁻ x, Set.indicator S₂ (fun x => (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) := by
              rw [hcoeff1]; ring
        _ = (ENNReal.ofReal (p * 2 ^ p₁) * A₁) *
              ∫⁻ x, Set.indicator S₂ (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ := by
              congr 1
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun x => ?_
              by_cases hx : x ∈ S₂ <;> simp [hx]
  have hI1_m : Measurable (Function.uncurry fun (t : ℝ) (x : α) =>
      Set.indicator {x : α | t < ‖f' x‖}
        (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x) := by
    have heq : (Function.uncurry fun (t : ℝ) (x : α) =>
        Set.indicator {x : α | t < ‖f' x‖}
          (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x) =
        Set.indicator {q : ℝ × α | q.1 < ‖f' q.2‖}
          (fun q => ENNReal.ofReal (q.1 ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' q.2‖) ^ p₀) := by
      ext ⟨t, x⟩; by_cases h : t < ‖f' x‖ <;> simp [h]
    rw [heq]
    refine Measurable.indicator ?_ (measurableSet_lt measurable_fst (hf'_sm.norm.measurable.comp measurable_snd))
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      ((ENNReal.measurable_ofReal.comp (hf'_sm.norm.measurable.comp measurable_snd)).pow_const _)
  have hI2_m : Measurable (Function.uncurry fun (t : ℝ) (x : α) =>
      Set.indicator {x : α | ‖f' x‖ ≤ t}
        (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x) := by
    have heq : (Function.uncurry fun (t : ℝ) (x : α) =>
        Set.indicator {x : α | ‖f' x‖ ≤ t}
          (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x) =
        Set.indicator {q : ℝ × α | ‖f' q.2‖ ≤ q.1}
          (fun q => ENNReal.ofReal (q.1 ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' q.2‖) ^ p₁) := by
      ext ⟨t, x⟩; by_cases h : ‖f' x‖ ≤ t <;> simp [h]
    rw [heq]
    refine Measurable.indicator ?_ (measurableSet_le (hf'_sm.norm.measurable.comp measurable_snd) measurable_fst)
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
      ((ENNReal.measurable_ofReal.comp (hf'_sm.norm.measurable.comp measurable_snd)).pow_const _)
  have hterm1 :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ x, Set.indicator {x | t < ‖f' x‖}
          (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) =
      ENNReal.ofReal ((p - p₀)⁻¹) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
    have hsw := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := μ) hI1_m.aemeasurable
    have hrew : (∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ x, Set.indicator {x | t < ‖f' x‖}
          (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) =
        ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
          Set.indicator {t : ℝ | t < ‖f' x‖}
            (fun t => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) t) ∂μ := hsw
    rw [hrew]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner : ∀ x : α,
        (∫⁻ t in Set.Ioi (0 : ℝ),
          Set.indicator {t : ℝ | t < ‖f' x‖}
            (fun t => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) t) =
        ENNReal.ofReal (p - p₀)⁻¹ * (ENNReal.ofReal ‖f' x‖) ^ p := by
      intro x
      have hpull : (fun t : ℝ =>
          Set.indicator {t : ℝ | t < ‖f' x‖}
            (fun t => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) t) =
          fun t => Set.indicator {t : ℝ | t < ‖f' x‖}
            (fun t => ENNReal.ofReal (t ^ (p - p₀ - 1))) t * (ENNReal.ofReal ‖f' x‖) ^ p₀ := by
        ext t; by_cases ht : t < ‖f' x‖ <;> simp [ht]
      rw [hpull, lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₀.le ENNReal.ofReal_ne_top),
        lintegral_Ioi_pow_le (sub_pos.mpr hp0p) ‖f' x‖ (norm_nonneg _)]
      by_cases h0 : ‖f' x‖ = 0
      · simp [h0, Real.zero_rpow (sub_pos.mpr hp0p).ne', ENNReal.zero_rpow_of_pos hp₀,
          ENNReal.zero_rpow_of_pos hp]
      · have hpos : 0 < ‖f' x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_inv_mul, mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
    simp_rw [hinner]
    exact lintegral_congr_ae (hff'.symm.mono fun x hx => by dsimp only; rw [hx])
  have hterm2 :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ x, Set.indicator {x | ‖f' x‖ ≤ t}
          (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) =
      ENNReal.ofReal ((p₁ - p)⁻¹) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
    have hsw := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := μ) hI2_m.aemeasurable
    have hrew : (∫⁻ t in Set.Ioi (0 : ℝ),
        ∫⁻ x, Set.indicator {x | ‖f' x‖ ≤ t}
          (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) =
        ∫⁻ x, (∫⁻ t in Set.Ioi (0 : ℝ),
          Set.indicator {t : ℝ | ‖f' x‖ ≤ t}
            (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) t) ∂μ := hsw
    rw [hrew]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner : ∀ x : α,
        (∫⁻ t in Set.Ioi (0 : ℝ),
          Set.indicator {t : ℝ | ‖f' x‖ ≤ t}
            (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) t) =
        ENNReal.ofReal (p₁ - p)⁻¹ * (ENNReal.ofReal ‖f' x‖) ^ p := by
      intro x
      by_cases h0 : ‖f' x‖ = 0
      · simp [h0, ENNReal.zero_rpow_of_pos hp₁, ENNReal.zero_rpow_of_pos hp]
      · have hpos : 0 < ‖f' x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hpull : (fun t : ℝ =>
            Set.indicator {t : ℝ | ‖f' x‖ ≤ t}
              (fun t => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) t) =
            fun t => Set.indicator {t : ℝ | ‖f' x‖ ≤ t}
              (fun t => ENNReal.ofReal (t ^ (-(p₁ - p) - 1))) t * (ENNReal.ofReal ‖f' x‖) ^ p₁ := by
          ext t
          have hexp : p - p₁ - 1 = -(p₁ - p) - 1 := by ring
          by_cases ht : ‖f' x‖ ≤ t <;> simp [ht, hexp]
        rw [hpull, lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₁.le ENNReal.ofReal_ne_top),
          lintegral_Ioi_pow_ge (sub_pos.mpr hpp1) hpos]
        rw [ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_eq_inv_mul, mul_assoc, ← Real.rpow_add hpos]
        congr 2; ring
    simp_rw [hinner]
    exact lintegral_congr_ae (hff'.symm.mono fun x hx => by dsimp only; rw [hx])
  calc (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {x | ENNReal.ofReal t < T f x})
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          ((ENNReal.ofReal (p * 2 ^ p₀) * A₀) *
            (∫⁻ x, Set.indicator {x | t < ‖f' x‖}
              (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) +
          (ENNReal.ofReal (p * 2 ^ p₁) * A₁) *
            (∫⁻ x, Set.indicator {x | ‖f' x‖ ≤ t}
              (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ htail)
    _ = (ENNReal.ofReal (p * 2 ^ p₀) * A₀) *
          (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x, Set.indicator {x | t < ‖f' x‖}
            (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) +
        (ENNReal.ofReal (p * 2 ^ p₁) * A₁) *
          (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x, Set.indicator {x | ‖f' x‖ ≤ t}
            (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) := by
        have hm1 : Measurable (fun t : ℝ => ∫⁻ x, Set.indicator {x | t < ‖f' x‖}
            (fun x => ENNReal.ofReal (t ^ (p - p₀ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₀) x ∂μ) :=
          hI1_m.lintegral_prod_right'
        have hm2 : Measurable (fun t : ℝ => ∫⁻ x, Set.indicator {x | ‖f' x‖ ≤ t}
            (fun x => ENNReal.ofReal (t ^ (p - p₁ - 1)) * (ENNReal.ofReal ‖f' x‖) ^ p₁) x ∂μ) :=
          hI2_m.lintegral_prod_right'
        rw [lintegral_add_left (hm1.const_mul _),
          lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
    _ = (ENNReal.ofReal (p * 2 ^ p₀) * A₀) * (ENNReal.ofReal (p - p₀)⁻¹ * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ) +
        (ENNReal.ofReal (p * 2 ^ p₁) * A₁) * (ENNReal.ofReal (p₁ - p)⁻¹ * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ) := by
        rw [hterm1, hterm2]
    _ = (ENNReal.ofReal (p * 2 ^ p₀ / (p - p₀)) * A₀ +
         ENNReal.ofReal (p * 2 ^ p₁ / (p₁ - p)) * A₁) *
        ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ := by
        have hc0 : ENNReal.ofReal (p * 2 ^ p₀) * ENNReal.ofReal (p - p₀)⁻¹ =
            ENNReal.ofReal (p * 2 ^ p₀ / (p - p₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
        have hc1 : ENNReal.ofReal (p * 2 ^ p₁) * ENNReal.ofReal (p₁ - p)⁻¹ =
            ENNReal.ofReal (p * 2 ^ p₁ / (p₁ - p)) := by
          rw [← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
        rw [add_mul, ← hc0, ← hc1]
        ring

/-- 1D finite 3x Vitali covering lemma for open intervals (c_i - r_i, c_i + r_i). -/
lemma vitali_1d_intervals {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t ⊆ s,
      (t : Set ι).PairwiseDisjoint (fun i => Set.Ioo (c i - r i) (c i + r i)) ∧
      (⋃ i ∈ s, Set.Ioo (c i - r i) (c i + r i)) ⊆
        ⋃ j ∈ t, Set.Ioo (c j - 3 * r j) (c j + 3 * r j) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨j₀, hj₀, hmax⟩ := s.exists_max_image r hs
      let s' : Finset ι := s.filter fun i =>
        Disjoint (Set.Ioo (c i - r i) (c i + r i)) (Set.Ioo (c j₀ - r j₀) (c j₀ + r j₀))
      have hs'_sub : s' ⊆ s := Finset.filter_subset _ s
      have hj₀_not : j₀ ∉ s' := by
        intro hmem
        have hdisj := (Finset.mem_filter.mp hmem).2
        have hne : (Set.Ioo (c j₀ - r j₀) (c j₀ + r j₀)).Nonempty :=
          ⟨c j₀, by linarith [hr j₀ hj₀], by linarith [hr j₀ hj₀]⟩
        exact Set.not_disjoint_iff_nonempty_inter.mpr (by simpa using hne) hdisj
      have hcard : s'.card < k := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs'_sub, fun heq => hj₀_not (heq ▸ hj₀)⟩)
      obtain ⟨t', ht'_sub, ht'_disj, ht'_cov⟩ := ih s'.card hcard s' (fun i hi => hr i (hs'_sub hi)) rfl
      refine ⟨insert j₀ t', Finset.insert_subset hj₀ (ht'_sub.trans hs'_sub), ?_, ?_⟩
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨ht'_disj, fun i hi _ => ?_⟩
        exact ((Finset.mem_filter.mp (ht'_sub hi)).2).symm
      · intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨i, hi, hxi⟩ := hx
        by_cases hi' : i ∈ s'
        · have hx' : x ∈ ⋃ a ∈ s', Set.Ioo (c a - r a) (c a + r a) :=
            Set.mem_biUnion hi' hxi
          obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (ht'_cov hx')
          exact ⟨j, Finset.mem_insert_of_mem hj, hxj⟩
        · refine ⟨j₀, Finset.mem_insert_self j₀ t', ?_⟩
          have hnot_disj : ¬ Disjoint (Set.Ioo (c i - r i) (c i + r i)) (Set.Ioo (c j₀ - r j₀) (c j₀ + r j₀)) :=
            fun hd => hi' (Finset.mem_filter.mpr ⟨hi, hd⟩)
          obtain ⟨y, hyi, hyj₀⟩ := Set.not_disjoint_iff.mp hnot_disj
          have hri : r i ≤ r j₀ := hmax i hi
          constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2, hyj₀.1, hyj₀.2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-- Centered 1D Hardy-Littlewood maximal operator on ℝ≥0∞-valued functions. -/
def hlMax (g : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r}, (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), g t

lemma isOpen_hlMax_gt {g : ℝ → ℝ≥0∞} (hg : Measurable g) (α : ℝ≥0∞) :
    IsOpen {x : ℝ | α < hlMax g x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_setOf_eq, hlMax, lt_iSup_iff] at hx
  obtain ⟨⟨r, hr⟩, hα⟩ := hx
  have h2r_pos : 0 < 2 * r := by linarith
  have h2r_ne0 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr h2r_pos).ne'
  have hlt : ENNReal.ofReal (2 * r) * α < ∫⁻ t in Set.Ioo (x - r) (x + r), g t := by
    by_contra hnot
    push Not at hnot
    have hle : (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in Set.Ioo (x - r) (x + r), g t ≤ α := by
      calc (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in Set.Ioo (x - r) (x + r), g t
          ≤ (ENNReal.ofReal (2 * r))⁻¹ * (ENNReal.ofReal (2 * r) * α) := mul_le_mul_right hnot _
        _ = α := by rw [← mul_assoc, ENNReal.inv_mul_cancel h2r_ne0 ENNReal.ofReal_ne_top, one_mul]
    exact not_lt_of_ge hle hα
  let S : ℕ → Set ℝ := fun n => Set.Ioo (x - r * (1 - 1 / ((n : ℝ) + 2))) (x + r * (1 - 1 / ((n : ℝ) + 2)))
  have hS_mono : Monotone S := by
    intro m n hmn t ht
    have hdiv : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    constructor <;> nlinarith [ht.1, ht.2]
  have hS_union : (⋃ n : ℕ, S n) = Set.Ioo (x - r) (x + r) := by
    ext t
    simp only [Set.mem_iUnion, S, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      have hdiv : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      set δ : ℝ := min (t - (x - r)) ((x + r) - t)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
      refine ⟨n, ?_, ?_⟩
      · have h3 : r / ((n : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have : r < δ * (n : ℝ) := (div_lt_iff₀ hδ).mp hn |> fun h => by linarith
          nlinarith
        have h4 : δ ≤ t - (x - r) := min_le_left _ _
        nlinarith [show r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) by ring]
      · have h3 : r / ((n : ℝ) + 2) < δ := by
          rw [div_lt_iff₀ (by positivity)]
          have : r < δ * (n : ℝ) := (div_lt_iff₀ hδ).mp hn |> fun h => by linarith
          nlinarith
        have h4 : δ ≤ (x + r) - t := min_le_right _ _
        nlinarith [show r * (1 - 1 / ((n : ℝ) + 2)) = r - r / ((n : ℝ) + 2) by ring]
  have hsup : (∫⁻ t in Set.Ioo (x - r) (x + r), g t) = ⨆ n : ℕ, ∫⁻ t in S n, g t := by
    have hind_sup : ∀ t, Set.indicator (Set.Ioo (x - r) (x + r)) g t =
        ⨆ n : ℕ, Set.indicator (S n) g t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (x - r) (x + r)
      · rw [Set.indicator_of_mem ht]
        rw [← hS_union, Set.mem_iUnion] at ht
        obtain ⟨n₀, hn₀⟩ := ht
        refine le_antisymm ?_ (iSup_le fun n => Set.indicator_le_self _ _ t)
        exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
      · rw [Set.indicator_of_notMem ht]
        symm; refine le_antisymm (iSup_le fun n => ?_) (bot_le)
        rw [Set.indicator_of_notMem]
        intro hmem; exact ht (hS_union ▸ Set.mem_iUnion.mpr ⟨n, hmem⟩)
    rw [← lintegral_indicator measurableSet_Ioo]
    have hSn : ∀ n, ∫⁻ t in S n, g t = ∫⁻ t, Set.indicator (S n) g t := fun n =>
      (lintegral_indicator measurableSet_Ioo g).symm
    simp_rw [hSn]
    rw [← lintegral_iSup (fun _ => hg.indicator measurableSet_Ioo)
      (fun m n hmn t => Set.indicator_le_indicator_of_subset (hS_mono hmn) (fun _ => bot_le) t)]
    exact lintegral_congr hind_sup
  rw [hsup, lt_iSup_iff] at hlt
  obtain ⟨n, hn⟩ := hlt
  let δ : ℝ := r / ((n : ℝ) + 2)
  have hδ : 0 < δ := by positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x hδ) fun y hy => ?_
  rw [Metric.mem_ball, Real.dist_eq] at hy
  simp only [Set.mem_setOf_eq, hlMax, lt_iSup_iff]
  refine ⟨⟨r, hr⟩, ?_⟩
  have hsub : S n ⊆ Set.Ioo (y - r) (y + r) := by
    intro t ht
    have habs := abs_lt.mp hy
    have heq : r * (1 - 1 / ((n : ℝ) + 2)) = r - δ := by simp only [δ]; ring
    simp only [S, Set.mem_Ioo, heq] at ht
    constructor <;> linarith [ht.1, ht.2, habs.1, habs.2]
  have hlt2 : ENNReal.ofReal (2 * r) * α < ∫⁻ t in Set.Ioo (y - r) (y + r), g t :=
    hn.trans_le (lintegral_mono_set hsub)
  have hne : α ≠ ⊤ := by
    intro htop; rw [htop, ENNReal.mul_top h2r_ne0] at hlt2; exact not_top_lt hlt2
  calc α = (ENNReal.ofReal (2 * r))⁻¹ * (ENNReal.ofReal (2 * r) * α) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h2r_ne0 ENNReal.ofReal_ne_top, one_mul]
    _ < (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in Set.Ioo (y - r) (y + r), g t :=
        ENNReal.mul_lt_mul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr h2r_ne0) hlt2

lemma measurable_hlMax {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (hlMax g) :=
  measurable_of_Ioi fun α => (isOpen_hlMax_gt hg α).measurableSet

lemma hlMax_add_le (g₁ g₂ : ℝ → ℝ≥0∞) (hg₁ : Measurable g₁) (x : ℝ) :
    hlMax (fun t => g₁ t + g₂ t) x ≤ hlMax g₁ x + hlMax g₂ x := by
  refine iSup_le fun r => ?_
  rw [lintegral_add_left hg₁, mul_add]
  exact add_le_add (le_iSup (fun s : {s : ℝ // 0 < s} =>
      (ENNReal.ofReal (2 * s.1))⁻¹ * ∫⁻ t in Set.Ioo (x - s.1) (x + s.1), g₁ t) r)
    (le_iSup (fun s : {s : ℝ // 0 < s} =>
      (ENNReal.ofReal (2 * s.1))⁻¹ * ∫⁻ t in Set.Ioo (x - s.1) (x + s.1), g₂ t) r)

lemma hlMax_le_const {g : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hg : ∀ t, g t ≤ C) (x : ℝ) :
    hlMax g x ≤ C := by
  refine iSup_le fun ⟨r, hr⟩ => ?_
  calc (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ t in Set.Ioo (x - r) (x + r), g t
      ≤ (ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ _ in Set.Ioo (x - r) (x + r), C :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t _ => hg t) _
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (C * volume (Set.Ioo (x - r) (x + r))) := by
        rw [setLIntegral_const]
    _ = (ENNReal.ofReal (2 * r))⁻¹ * (C * ENNReal.ofReal (2 * r)) := by
        rw [Real.volume_Ioo]; congr 3; ring
    _ = ((ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (2 * r)) * C := by ring
    _ = C := by
        rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
          one_mul]

/-- Weak-(1,1) inequality for 1D Hardy-Littlewood maximal operator. -/
lemma hlMax_weak_one {g : ℝ → ℝ≥0∞} (hg : Measurable g) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | ENNReal.ofReal t < hlMax g x} ≤ ENNReal.ofReal (3 / t) * ∫⁻ y, g y := by
  have hopen : IsOpen {x : ℝ | ENNReal.ofReal t < hlMax g x} := isOpen_hlMax_gt hg (ENNReal.ofReal t)
  rw [hopen.measurableSet.measure_eq_iSup_isCompact]
  refine iSup₂_le fun K hKsub => iSup_le fun hK => ?_
  have hex : ∀ x : K, ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal t * ENNReal.ofReal (2 * r) < ∫⁻ y in Set.Ioo (x.1 - r) (x.1 + r), g y := by
    intro x
    have hx : ENNReal.ofReal t < hlMax g x.1 := hKsub x.2
    simp only [hlMax, lt_iSup_iff] at hx
    obtain ⟨⟨r, hr⟩, hlt⟩ := hx
    refine ⟨r, hr, ?_⟩
    have h2r : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    calc ENNReal.ofReal t * ENNReal.ofReal (2 * r)
        < ((ENNReal.ofReal (2 * r))⁻¹ * ∫⁻ y in Set.Ioo (x.1 - r) (x.1 + r), g y) *
            ENNReal.ofReal (2 * r) :=
          ENNReal.mul_lt_mul_left h2r ENNReal.ofReal_ne_top hlt
      _ = ((ENNReal.ofReal (2 * r))⁻¹ * ENNReal.ofReal (2 * r)) *
            ∫⁻ y in Set.Ioo (x.1 - r) (x.1 + r), g y := by ring
      _ = ∫⁻ y in Set.Ioo (x.1 - r) (x.1 + r), g y := by
          rw [ENNReal.inv_mul_cancel h2r ENNReal.ofReal_ne_top, one_mul]
  choose rad hrad_pos hrad_int using hex
  have hcov : K ⊆ ⋃ x : K, Set.Ioo (x.1 - rad x) (x.1 + rad x) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by linarith [hrad_pos ⟨y, hy⟩], by linarith [hrad_pos ⟨y, hy⟩]⟩
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover (fun x : K => Set.Ioo (x.1 - rad x) (x.1 + rad x))
    (fun _ => isOpen_Ioo) hcov
  obtain ⟨T, hTF, hTdisj, hTcov⟩ := vitali_1d_intervals F (fun x => x.1) rad (fun x _ => hrad_pos x)
  have hK_le : volume K ≤ ∑ x ∈ T, ENNReal.ofReal (6 * rad x) := by
    calc volume K
        ≤ volume (⋃ x ∈ T, Set.Ioo (x.1 - 3 * rad x) (x.1 + 3 * rad x)) :=
          measure_mono (hFcov.trans hTcov)
      _ ≤ ∑ x ∈ T, volume (Set.Ioo (x.1 - 3 * rad x) (x.1 + 3 * rad x)) := measure_biUnion_finset_le _ _
      _ = ∑ x ∈ T, ENNReal.ofReal (6 * rad x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Real.volume_Ioo]; congr 1; ring
  have hsum_le : ∑ x ∈ T, ENNReal.ofReal (6 * rad x) ≤
      ENNReal.ofReal (3 / t) * ∑ x ∈ T, ∫⁻ y in Set.Ioo (x.1 - rad x) (x.1 + rad x), g y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h6 : ENNReal.ofReal (6 * rad x) = ENNReal.ofReal (3 / t) * (ENNReal.ofReal t * ENNReal.ofReal (2 * rad x)) := by
      rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [ht.ne']; ring
    rw [h6]
    exact mul_le_mul_right (hrad_int x).le _
  have hdisj_sum : (∑ x ∈ T, ∫⁻ y in Set.Ioo (x.1 - rad x) (x.1 + rad x), g y) ≤ ∫⁻ y, g y := by
    rw [← lintegral_biUnion_finset hTdisj (fun _ _ => measurableSet_Ioo)]
    exact setLIntegral_le_lintegral _ _
  exact hK_le.trans (hsum_le.trans (mul_le_mul_right hdisj_sum _))

/-- Strong-(q,q) Hardy-Littlewood maximal inequality on ℝ for every q > 1. -/
lemma hlMax_strong {g : ℝ → ℝ≥0∞} (hg : Measurable g) {q : ℝ} (hq : 1 < q) :
    (∫⁻ x, (hlMax g x) ^ q) ≤
      ENNReal.ofReal (6 * q * 2 ^ (q - 1) / (q - 1)) * ∫⁻ x, (g x) ^ q := by
  have hq0 : 0 < q := by linarith
  rw [lintegral_rpow_eq_layercake (measurable_hlMax hg).aemeasurable hq0]
  have htail : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (q * t ^ (q - 1)) * volume {x | ENNReal.ofReal t < hlMax g x} ≤
        ENNReal.ofReal (6 * q) *
          ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y}
            (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y := by
    intro t ht
    have ht_pos : 0 < t := ht
    let S : Set ℝ := {y | ENNReal.ofReal (t / 2) < g y}
    have hS_m : MeasurableSet S := measurableSet_lt measurable_const hg
    let g₁ : ℝ → ℝ≥0∞ := Set.indicator S g
    let g₂ : ℝ → ℝ≥0∞ := Set.indicator Sᶜ g
    have hg₁_m : Measurable g₁ := hg.indicator hS_m
    have hsplit : g = fun y => g₁ y + g₂ y := by
      ext y; by_cases hy : y ∈ S <;> simp [g₁, g₂, hy]
    have hg₂_le : ∀ y, g₂ y ≤ ENNReal.ofReal (t / 2) := by
      intro y
      by_cases hy : y ∈ S
      · simp [g₂, hy]
      · simp only [g₂, Set.indicator_of_mem (Set.mem_compl hy)]
        exact not_lt.mp hy
    have hsub : {x | ENNReal.ofReal t < hlMax g x} ⊆ {x | ENNReal.ofReal (t / 2) < hlMax g₁ x} := by
      intro x hx
      rw [hsplit] at hx
      have h1 : hlMax (fun y => g₁ y + g₂ y) x ≤ hlMax g₁ x + ENNReal.ofReal (t / 2) :=
        (hlMax_add_le g₁ g₂ hg₁_m x).trans (add_le_add_right (hlMax_le_const hg₂_le x) _)
      by_contra hnot
      rw [Set.mem_setOf_eq, not_lt] at hnot
      have hle : hlMax g₁ x + ENNReal.ofReal (t / 2) ≤ ENNReal.ofReal t := by
        calc hlMax g₁ x + ENNReal.ofReal (t / 2)
            ≤ ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_le_add_left hnot _
          _ = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      exact not_lt_of_ge (h1.trans hle) hx
    have hwk := (measure_mono hsub).trans (hlMax_weak_one hg₁_m (by linarith))
    calc ENNReal.ofReal (q * t ^ (q - 1)) * volume {x | ENNReal.ofReal t < hlMax g x}
        ≤ ENNReal.ofReal (q * t ^ (q - 1)) * (ENNReal.ofReal (3 / (t / 2)) * ∫⁻ y, g₁ y) :=
          mul_le_mul_right hwk _
      _ = (ENNReal.ofReal (q * t ^ (q - 1)) * ENNReal.ofReal (3 / (t / 2))) * ∫⁻ y, g₁ y := by ring
      _ = (ENNReal.ofReal (6 * q) * ENNReal.ofReal (t ^ (q - 2))) * ∫⁻ y, g₁ y := by
          congr 1
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : t ^ (q - 1) * t⁻¹ = t ^ (q - 2) := by
            rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; ring_nf
          have h3 : 3 / (t / 2) = 6 * t⁻¹ := by field_simp [ht_pos.ne']; norm_num
          rw [h3]
          calc q * t ^ (q - 1) * (6 * t⁻¹) = 6 * q * (t ^ (q - 1) * t⁻¹) := by ring
            _ = 6 * q * t ^ (q - 2) := by rw [hpow]
      _ = ENNReal.ofReal (6 * q) * (ENNReal.ofReal (t ^ (q - 2)) * ∫⁻ y, g₁ y) := by ring
      _ = ENNReal.ofReal (6 * q) * ∫⁻ y, Set.indicator S (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y := by
          congr 1
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ S <;> simp [g₁, hy]
  have hF_m : Measurable (Function.uncurry fun (t y : ℝ) =>
      Set.indicator {y : ℝ | ENNReal.ofReal (t / 2) < g y}
        (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y) := by
    have heq : (Function.uncurry fun (t y : ℝ) =>
        Set.indicator {y : ℝ | ENNReal.ofReal (t / 2) < g y}
          (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y) =
        Set.indicator {u : ℝ × ℝ | ENNReal.ofReal (u.1 / 2) < g u.2}
          (fun u => ENNReal.ofReal (u.1 ^ (q - 2)) * g u.2) := by
      ext ⟨t, y⟩; by_cases h : ENNReal.ofReal (t / 2) < g y <;> simp [h]
    rw [heq]
    refine Measurable.indicator ?_
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_fst.div_const 2)) (hg.comp measurable_snd))
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul (hg.comp measurable_snd)
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume) hF_m.aemeasurable
  have hinner : ∀ y : ℝ,
      (∫⁻ t in Set.Ioi (0 : ℝ),
        Set.indicator {t : ℝ | ENNReal.ofReal (t / 2) < g y}
          (fun t => ENNReal.ofReal (t ^ (q - 2)) * g y) t) =
      ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) * (g y) ^ q := by
    intro y
    by_cases hy0 : g y = 0
    · simp [hy0, ENNReal.zero_rpow_of_pos hq0]
    by_cases hytop : g y = ⊤
    · rw [hytop, ENNReal.top_rpow_of_pos hq0,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      rw [eq_top_iff]
      have h1 : ∀ t ∈ Set.Ioi (0 : ℝ),
          Set.indicator {t : ℝ | ENNReal.ofReal (t / 2) < (⊤ : ℝ≥0∞)}
            (fun t => ENNReal.ofReal (t ^ (q - 2)) * ⊤) t = ⊤ := by
        intro t ht
        simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ENNReal.ofReal (t / 2) < ⊤} from ENNReal.ofReal_lt_top)]
        exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
      rw [setLIntegral_congr_fun measurableSet_Ioi h1, setLIntegral_const, Real.volume_Ioi]
      simp [ENNReal.top_mul_top]
    · set c : ℝ := (g y).toReal
      have hc_pos : 0 < c := ENNReal.toReal_pos hy0 hytop
      have hgy : g y = ENNReal.ofReal c := (ENNReal.ofReal_toReal hytop).symm
      rw [hgy]
      have hset_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
          Set.indicator {t : ℝ | ENNReal.ofReal (t / 2) < ENNReal.ofReal c}
            (fun t => ENNReal.ofReal (t ^ (q - 2)) * ENNReal.ofReal c) t =
          Set.indicator {t : ℝ | t < 2 * c}
            (fun t => ENNReal.ofReal (t ^ ((q - 1) - 1))) t * ENNReal.ofReal c := by
        intro t _
        have hexp : q - 2 = (q - 1) - 1 := by ring
        by_cases htc : t < 2 * c
        · have hm : ENNReal.ofReal (t / 2) < ENNReal.ofReal c :=
            (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by linarith)
          simp [hm, htc, hexp]
        · have hm : ¬ ENNReal.ofReal (t / 2) < ENNReal.ofReal c := by
            rw [ENNReal.ofReal_lt_ofReal_iff hc_pos]; linarith
          simp [hm, htc]
      rw [setLIntegral_congr_fun measurableSet_Ioi hset_eq,
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_pow_le (sub_pos.mpr hq) (2 * c) (by positivity),
        ENNReal.ofReal_rpow_of_pos hc_pos,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow zero_le_two hc_pos.le]
      have hpow : c ^ (q - 1) * c = c ^ q := by
        conv_rhs => rw [← sub_add_cancel q 1]
        rw [Real.rpow_add hc_pos, Real.rpow_one]
      rw [div_mul_eq_mul_div, mul_assoc, hpow]; ring
  calc (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (q * t ^ (q - 1)) * volume {x | ENNReal.ofReal t < hlMax g x})
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (6 * q) *
          ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y}
            (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ htail)
    _ = ENNReal.ofReal (6 * q) * ∫⁻ t in Set.Ioi (0 : ℝ),
          ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y}
            (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (6 * q) * ∫⁻ y, ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) * (g y) ^ q := by
        congr 1
        rw [show (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y, Set.indicator {y | ENNReal.ofReal (t / 2) < g y}
            (fun y => ENNReal.ofReal (t ^ (q - 2)) * g y) y) =
          ∫⁻ y, ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator {t | ENNReal.ofReal (t / 2) < g y}
            (fun t => ENNReal.ofReal (t ^ (q - 2)) * g y) t from hswap]
        exact lintegral_congr hinner
    _ = ENNReal.ofReal (6 * q * 2 ^ (q - 1) / (q - 1)) * ∫⁻ y, (g y) ^ q := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_div_assoc]

/-! ### Stage 2A: 1D Poisson / Conjugate Poisson Kernel Identity and Uniform L^(2m) Bound for Truncated Hilbert Transform -/

lemma integrable_inv_sq_add_sq {y : ℝ} (hy : 0 < y) (u : ℝ) :
    Integrable (fun x : ℝ => ((x - u) ^ 2 + y ^ 2)⁻¹) := by
  have h1 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := by
    simpa [one_div] using integrable_inv_one_add_sq
  have h2 : Integrable (fun x : ℝ => (1 + ((x - u) / y) ^ 2)⁻¹) := by
    have hcomp := h1.comp_div hy.ne'
    simpa [sub_eq_add_neg] using hcomp.comp_sub_right u
  have h3 := h2.const_mul (y ^ 2)⁻¹
  refine h3.congr (ae_of_all _ fun x => ?_)
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
  field_simp [hy.ne', hy2]
  ring

lemma integral_poisson_kernel {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ∫ x : ℝ, y / (Real.pi * ((x - u) ^ 2 + y ^ 2)) = 1 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun x => Real.arctan ((x - u) / y) / Real.pi)
        (y / (Real.pi * ((x - u) ^ 2 + y ^ 2))) x := by
    intro x
    have hsub : HasDerivAt (fun x => (x - u) / y) (1 / y) x :=
      ((hasDerivAt_id x).sub_const u).div_const y
    have harc := (Real.hasDerivAt_arctan ((x - u) / y)).comp x hsub
    have hdiv := harc.div_const Real.pi
    refine hdiv.congr_deriv ?_
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
    have hden : (x - u) ^ 2 + y ^ 2 ≠ 0 := by positivity
    rw [div_pow, one_add_div hy2]
    field_simp [hy.ne', hy2, hden, Real.pi_ne_zero]
    ring
  have hint : Integrable (fun x : ℝ => y / (Real.pi * ((x - u) ^ 2 + y ^ 2))) := by
    have h := (integrable_inv_sq_add_sq hy u).const_mul (y / Real.pi)
    refine h.congr (ae_of_all _ fun x => ?_)
    have hden : (x - u) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hden]
  have hlin_top : Tendsto (fun x : ℝ => (x - u) / y) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hy
  have hlin_bot : Tendsto (fun x : ℝ => (x - u) / y) atBot atBot :=
    (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const hy
  have htop : Tendsto (fun x : ℝ => Real.arctan ((x - u) / y) / Real.pi) atTop (𝓝 ((Real.pi / 2) / Real.pi)) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlin_top).div_const Real.pi
  have hbot : Tendsto (fun x : ℝ => Real.arctan ((x - u) / y) / Real.pi) atBot (𝓝 ((-(Real.pi / 2)) / Real.pi)) :=
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hlin_bot).div_const Real.pi
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]
  field_simp [Real.pi_ne_zero]
  ring

lemma complex_sub_ne_zero_of_im_pos (x : ℝ) {a : ℂ} (ha : 0 < a.im) : (x : ℂ) - a ≠ 0 := by
  intro h
  have him : ((x : ℂ) - a).im = 0 := by rw [h]; simp
  simp at him
  linarith

lemma norm_complex_sub_ge_im (x : ℝ) {a : ℂ} (ha : 0 < a.im) : a.im ≤ ‖(x : ℂ) - a‖ := by
  have h1 : |((x : ℂ) - a).im| ≤ ‖(x : ℂ) - a‖ := Complex.abs_im_le_norm _
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos ha] at h1
  exact h1

lemma norm_sq_complex_sub (x : ℝ) (a : ℂ) :
    ‖(x : ℂ) - a‖ ^ 2 = (x - a.re) ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring

lemma integrable_prod_inv_complex_sub {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℂ}
    (ha : ∀ j, 0 < (a j).im) :
    Integrable (fun x : ℝ => ∏ j : Fin k, ((x : ℂ) - a j)⁻¹) := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  haveI : Nonempty (Fin k) := ⟨i0⟩
  let v0 : ℝ := (a i0).im
  let v1 : ℝ := (a i1).im
  have hv0 : 0 < v0 := ha i0
  have hv1 : 0 < v1 := ha i1
  let vMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k => (a j).im)
  have hvMin_pos : 0 < vMin := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin k => (a j).im)
    change 0 < Finset.univ.inf' Finset.univ_nonempty (fun j : Fin k => (a j).im)
    rw [hj]; exact ha j
  have hvMin_le : ∀ j : Fin k, vMin ≤ (a j).im := fun j =>
    Finset.inf'_le (fun j : Fin k => (a j).im) (Finset.mem_univ j)
  have hcont : Continuous (fun x : ℝ => ∏ j : Fin k, ((x : ℂ) - a j)⁻¹) := by
    refine continuous_finset_prod _ fun j _ => ?_
    exact (Complex.continuous_ofReal.sub continuous_const).inv₀ fun x => complex_sub_ne_zero_of_im_pos x (ha j)
  let dom : ℝ → ℝ := fun x =>
    (2 * vMin ^ (k - 2))⁻¹ * (((x - (a i0).re) ^ 2 + v0 ^ 2)⁻¹ + ((x - (a i1).re) ^ 2 + v1 ^ 2)⁻¹)
  have hdom_int : Integrable dom :=
    ((integrable_inv_sq_add_sq hv0 (a i0).re).add (integrable_inv_sq_add_sq hv1 (a i1).re)).const_mul _
  refine hdom_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_prod]
  have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hsplit : (∏ j : Fin k, ‖((x : ℂ) - a j)⁻¹‖) =
      ‖((x : ℂ) - a i0)⁻¹‖ * ‖((x : ℂ) - a i1)⁻¹‖ *
        ∏ j ∈ (Finset.univ.erase i0).erase i1, ‖((x : ℂ) - a j)⁻¹‖ := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
      mul_assoc]
  rw [hsplit]
  have hrest : (∏ j ∈ (Finset.univ.erase i0).erase i1, ‖((x : ℂ) - a j)⁻¹‖) ≤ (vMin ^ (k - 2))⁻¹ := by
    have hcard : ((Finset.univ.erase i0).erase i1).card = k - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      omega
    calc (∏ j ∈ (Finset.univ.erase i0).erase i1, ‖((x : ℂ) - a j)⁻¹‖)
        ≤ ∏ _j ∈ (Finset.univ.erase i0).erase i1, vMin⁻¹ := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_inv]
          exact inv_anti₀ hvMin_pos ((hvMin_le j).trans (norm_complex_sub_ge_im x (ha j)))
      _ = (vMin⁻¹) ^ (k - 2) := by rw [Finset.prod_const, hcard]
      _ = (vMin ^ (k - 2))⁻¹ := by rw [inv_pow]
  have hamgm : ‖((x : ℂ) - a i0)⁻¹‖ * ‖((x : ℂ) - a i1)⁻¹‖ ≤
      2⁻¹ * (((x - (a i0).re) ^ 2 + v0 ^ 2)⁻¹ + ((x - (a i1).re) ^ 2 + v1 ^ 2)⁻¹) := by
    have hsq0 : ‖((x : ℂ) - a i0)⁻¹‖ ^ 2 = ((x - (a i0).re) ^ 2 + v0 ^ 2)⁻¹ := by
      rw [norm_inv, inv_pow, norm_sq_complex_sub]
    have hsq1 : ‖((x : ℂ) - a i1)⁻¹‖ ^ 2 = ((x - (a i1).re) ^ 2 + v1 ^ 2)⁻¹ := by
      rw [norm_inv, inv_pow, norm_sq_complex_sub]
    rw [← hsq0, ← hsq1]
    nlinarith [sq_nonneg (‖((x : ℂ) - a i0)⁻¹‖ - ‖((x : ℂ) - a i1)⁻¹‖)]
  calc ‖((x : ℂ) - a i0)⁻¹‖ * ‖((x : ℂ) - a i1)⁻¹‖ *
        ∏ j ∈ (Finset.univ.erase i0).erase i1, ‖((x : ℂ) - a j)⁻¹‖
      ≤ (2⁻¹ * (((x - (a i0).re) ^ 2 + v0 ^ 2)⁻¹ + ((x - (a i1).re) ^ 2 + v1 ^ 2)⁻¹)) *
          (vMin ^ (k - 2))⁻¹ :=
        mul_le_mul hamgm hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = dom x := by simp only [dom]; ring

lemma integral_inv_pow_complex_sub_eq_zero {k : ℕ} (hk : 2 ≤ k) {a : ℂ} (ha : 0 < a.im) :
    ∫ x : ℝ, (((x : ℂ) - a)⁻¹) ^ k = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  let F : ℝ → ℂ := fun x => -(((m + 1 : ℕ) : ℂ)⁻¹ * (((x : ℂ) - a)⁻¹) ^ (m + 1))
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hderiv : ∀ x : ℝ, HasDerivAt F ((((x : ℂ) - a)⁻¹) ^ (m + 2)) x := by
    intro x
    have hne : (x : ℂ) - a ≠ 0 := complex_sub_ne_zero_of_im_pos x ha
    have h1 : HasDerivAt (fun z : ℂ => z - a) 1 (x : ℂ) := (hasDerivAt_id (x : ℂ)).sub_const a
    have h2 := h1.inv hne
    have h3 := h2.pow (m + 1)
    have h4 := ((h3.const_mul (((m + 1 : ℕ) : ℂ)⁻¹)).neg).comp_ofReal
    refine h4.congr_deriv ?_
    simp only [Pi.inv_apply, Nat.add_sub_cancel, inv_pow]
    have hpow : ((x : ℂ) - a) ^ (m + 2) = ((x : ℂ) - a) ^ m * ((x : ℂ) - a) ^ 2 := by rw [pow_add]
    rw [hpow]
    field_simp [hm1_ne, hne]
  have hint : Integrable (fun x : ℝ => (((x : ℂ) - a)⁻¹) ^ (m + 2)) := by
    have h := integrable_prod_inv_complex_sub hk (a := fun _ : Fin (m + 2) => a) (fun _ => ha)
    simpa [Finset.prod_const] using h
  have htend : ∀ (l : Filter ℝ), (Tendsto (fun x : ℝ => |x|) l atTop) → Tendsto F l (𝓝 0) := by
    intro l hl
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ x : ℝ, ‖F x‖ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (max (|x| - |a.re|) a.im)⁻¹ ^ (m + 1) := by
      intro x
      simp only [F, norm_neg, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ (m + 1)
      have hbd : max (|x| - |a.re|) a.im ≤ ‖(x : ℂ) - a‖ := by
        refine max_le ?_ (norm_complex_sub_ge_im x ha)
        have hre : |x - a.re| ≤ ‖(x : ℂ) - a‖ := by
          simpa using Complex.abs_re_le_norm ((x : ℂ) - a)
        linarith [abs_sub_abs_le_abs_sub x a.re]
      exact inv_anti₀ (lt_of_lt_of_le ha (le_max_right _ _)) hbd
    have h0 : Tendsto (fun x : ℝ => ((m + 1 : ℕ) : ℝ)⁻¹ * (max (|x| - |a.re|) a.im)⁻¹ ^ (m + 1)) l (𝓝 0) := by
      have hmax : Tendsto (fun x : ℝ => max (|x| - |a.re|) a.im) l atTop :=
        tendsto_atTop_mono (fun x => le_max_left _ _) (hl.atTop_add tendsto_const_nhds)
      have hinv : Tendsto (fun x : ℝ => (max (|x| - |a.re|) a.im)⁻¹) l (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hmax
      have hpow : Tendsto (fun x : ℝ => (max (|x| - |a.re|) a.im)⁻¹ ^ (m + 1)) l (𝓝 (0 ^ (m + 1))) :=
        hinv.pow (m + 1)
      rw [zero_pow (Nat.succ_ne_zero m)] at hpow
      simpa using hpow.const_mul ((m + 1 : ℕ) : ℝ)⁻¹
    exact squeeze_zero (fun _ => norm_nonneg _) hle h0
  have htop : Tendsto F atTop (𝓝 0) := htend atTop (tendsto_abs_atTop_atTop)
  have hbot : Tendsto F atBot (𝓝 0) := htend atBot (tendsto_abs_atBot_atTop)
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, sub_self]

lemma tendsto_quad_ratio (u₁ v₁ u₂ v₂ : ℝ) (hv₂ : 0 < v₂) {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ => |x|) l atTop) :
    Tendsto (fun x : ℝ => ((x - u₁) ^ 2 + v₁ ^ 2) / ((x - u₂) ^ 2 + v₂ ^ 2)) l (𝓝 1) := by
  have hinv_x : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_inv_atTop_zero.comp hl).congr fun x => by simp [Real.norm_eq_abs, abs_inv]
  have hnum : Tendsto (fun x : ℝ => (1 - u₁ * x⁻¹) ^ 2 + (v₁ * x⁻¹) ^ 2) l (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_x.const_mul u₁)).pow 2).add
      ((hinv_x.const_mul v₁).pow 2)
    simpa using h1
  have hden : Tendsto (fun x : ℝ => (1 - u₂ * x⁻¹) ^ 2 + (v₂ * x⁻¹) ^ 2) l (𝓝 1) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv_x.const_mul u₂)).pow 2).add
      ((hinv_x.const_mul v₂).pow 2)
    simpa using h1
  have hquot : Tendsto (fun x : ℝ => ((1 - u₁ * x⁻¹) ^ 2 + (v₁ * x⁻¹) ^ 2) /
      ((1 - u₂ * x⁻¹) ^ 2 + (v₂ * x⁻¹) ^ 2)) l (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    rwa [div_one] at h
  refine hquot.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hpos : (x - u₂) ^ 2 + v₂ ^ 2 ≠ 0 := by positivity
  field_simp [hx0, hpos]

lemma integral_inv_complex_sub_pair {a₁ a₂ : ℂ} (ha₁ : 0 < a₁.im) (ha₂ : 0 < a₂.im) :
    ∫ x : ℝ, ((x : ℂ) - a₁)⁻¹ * ((x : ℂ) - a₂)⁻¹ = 0 := by
  by_cases hEq : a₁ = a₂
  · subst hEq
    simpa [sq] using integral_inv_pow_complex_sub_eq_zero (k := 2) le_rfl ha₁
  · set u₁ := a₁.re; set v₁ := a₁.im
    set u₂ := a₂.re; set v₂ := a₂.im
    let g₁ : ℝ → ℝ := fun x => (x - u₁) ^ 2 + v₁ ^ 2
    let g₂ : ℝ → ℝ := fun x => (x - u₂) ^ 2 + v₂ ^ 2
    let F : ℝ → ℂ := fun x =>
      (a₁ - a₂)⁻¹ *
        ((((1 / 2 : ℝ) * Real.log (g₁ x / g₂ x) : ℝ) : ℂ) +
          Complex.I * (((Real.arctan ((x - u₁) / v₁) - Real.arctan ((x - u₂) / v₂) : ℝ) : ℂ)))
    have hg₁_pos : ∀ x, 0 < g₁ x := fun x => by dsimp [g₁]; positivity
    have hg₂_pos : ∀ x, 0 < g₂ x := fun x => by dsimp [g₂]; positivity
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) - a₁)⁻¹ * ((x : ℂ) - a₂)⁻¹) x := by
      intro x
      have hd_g1 : HasDerivAt g₁ (2 * (x - u₁)) x := by
        simpa [g₁] using (((hasDerivAt_id x).sub_const u₁).pow 2).add_const (v₁ ^ 2)
      have hd_g2 : HasDerivAt g₂ (2 * (x - u₂)) x := by
        simpa [g₂] using (((hasDerivAt_id x).sub_const u₂).pow 2).add_const (v₂ ^ 2)
      have hd_log : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.log (g₁ t / g₂ t))
          ((x - u₁) / g₁ x - (x - u₂) / g₂ x) x := by
        have h1 := (hd_g1.div hd_g2 (hg₂_pos x).ne').log (div_pos (hg₁_pos x) (hg₂_pos x)).ne'
        have h2 := h1.const_mul (1 / 2 : ℝ)
        refine h2.congr_deriv ?_
        have h1ne : g₁ x ≠ 0 := (hg₁_pos x).ne'
        have h2ne : g₂ x ≠ 0 := (hg₂_pos x).ne'
        simp only [Pi.div_apply]
        field_simp [h1ne, h2ne]
      have hd_arc1 : HasDerivAt (fun t => Real.arctan ((t - u₁) / v₁)) (v₁ / g₁ x) x := by
        have h := (Real.hasDerivAt_arctan ((x - u₁) / v₁)).comp x (((hasDerivAt_id x).sub_const u₁).div_const v₁)
        refine h.congr_deriv ?_
        have hv1ne : v₁ ≠ 0 := ha₁.ne'
        have hv12 : v₁ ^ 2 ≠ 0 := pow_ne_zero 2 hv1ne
        have h1ne : g₁ x ≠ 0 := (hg₁_pos x).ne'
        dsimp [g₁] at h1ne ⊢
        rw [div_pow, one_add_div hv12]
        field_simp [hv1ne, hv12, h1ne]; ring
      have hd_arc2 : HasDerivAt (fun t => Real.arctan ((t - u₂) / v₂)) (v₂ / g₂ x) x := by
        have h := (Real.hasDerivAt_arctan ((x - u₂) / v₂)).comp x (((hasDerivAt_id x).sub_const u₂).div_const v₂)
        refine h.congr_deriv ?_
        have hv2ne : v₂ ≠ 0 := ha₂.ne'
        have hv22 : v₂ ^ 2 ≠ 0 := pow_ne_zero 2 hv2ne
        have h2ne : g₂ x ≠ 0 := (hg₂_pos x).ne'
        dsimp [g₂] at h2ne ⊢
        rw [div_pow, one_add_div hv22]
        field_simp [hv2ne, hv22, h2ne]; ring
      have hd_C1 : HasDerivAt (fun t => (((1 / 2 : ℝ) * Real.log (g₁ t / g₂ t) : ℝ) : ℂ))
          ((((x - u₁) / g₁ x - (x - u₂) / g₂ x : ℝ) : ℂ)) x :=
        hd_log.ofReal_comp
      have hd_C2 : HasDerivAt (fun t => Complex.I *
            (((Real.arctan ((t - u₁) / v₁) - Real.arctan ((t - u₂) / v₂) : ℝ) : ℂ)))
          (Complex.I * (((v₁ / g₁ x - v₂ / g₂ x : ℝ) : ℂ))) x :=
        (hd_arc1.sub hd_arc2).ofReal_comp.const_mul Complex.I
      have hdF := (hd_C1.add hd_C2).const_mul (a₁ - a₂)⁻¹
      refine hdF.congr_deriv ?_
      have hne1 : (x : ℂ) - a₁ ≠ 0 := complex_sub_ne_zero_of_im_pos x ha₁
      have hne2 : (x : ℂ) - a₂ ≠ 0 := complex_sub_ne_zero_of_im_pos x ha₂
      have hne12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hEq
      have hpf : ((x : ℂ) - a₁)⁻¹ * ((x : ℂ) - a₂)⁻¹ =
          (a₁ - a₂)⁻¹ * (((x : ℂ) - a₁)⁻¹ - ((x : ℂ) - a₂)⁻¹) := by
        field_simp [hne1, hne2, hne12]; ring
      have hinv_eq : ∀ (a : ℂ), 0 < a.im →
          ((x : ℂ) - a)⁻¹ =
            (((x - a.re) / ((x - a.re) ^ 2 + a.im ^ 2) : ℝ) : ℂ) +
              Complex.I * (((a.im / ((x - a.re) ^ 2 + a.im ^ 2) : ℝ) : ℂ)) := by
        intro a ha
        have hden : (x - a.re) ^ 2 + a.im ^ 2 ≠ 0 := by positivity
        apply Complex.ext
        · simp only [Complex.inv_re, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, zero_sub, zero_mul, sub_zero, mul_zero, add_zero]
          field_simp [hden]
        · simp only [Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, zero_sub, sub_zero, mul_zero, one_mul, zero_add, neg_neg]
          field_simp [hden]
      rw [hpf, hinv_eq a₁ ha₁, hinv_eq a₂ ha₂]
      simp only [g₁, g₂, u₁, v₁, u₂, v₂]
      push_cast
      ring
    have hint : Integrable (fun x : ℝ => ((x : ℂ) - a₁)⁻¹ * ((x : ℂ) - a₂)⁻¹) := by
      have h := integrable_prod_inv_complex_sub (k := 2) le_rfl
        (a := ![a₁, a₂]) (fun j => by fin_cases j <;> assumption)
      exact h.congr (ae_of_all _ fun x => by simp [Fin.prod_univ_two, mul_comm])
    have htop : Tendsto F atTop (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log (g₁ x / g₂ x)) atTop (𝓝 0) := by
        have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp
          (tendsto_quad_ratio u₁ v₁ u₂ v₂ ha₂ tendsto_abs_atTop_atTop)).const_mul (1 / 2 : ℝ)
        simpa [Real.log_one] using h
      have harc : Tendsto (fun x : ℝ => Real.arctan ((x - u₁) / v₁) - Real.arctan ((x - u₂) / v₂)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.arctan ((x - u₁) / v₁)) atTop (𝓝 (Real.pi / 2)) :=
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
            ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha₁)
        have h2 : Tendsto (fun x : ℝ => Real.arctan ((x - u₂) / v₂)) atTop (𝓝 (Real.pi / 2)) :=
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
            ((tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const ha₂)
        simpa using h1.sub h2
      have hcomb := ((Complex.continuous_ofReal.tendsto 0).comp hlog).add
        (((Complex.continuous_ofReal.tendsto 0).comp harc).const_mul Complex.I)
      simpa [F] using hcomb.const_mul (a₁ - a₂)⁻¹
    have hbot : Tendsto F atBot (𝓝 0) := by
      have hlog : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log (g₁ x / g₂ x)) atBot (𝓝 0) := by
        have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp
          (tendsto_quad_ratio u₁ v₁ u₂ v₂ ha₂ tendsto_abs_atBot_atTop)).const_mul (1 / 2 : ℝ)
        simpa [Real.log_one] using h
      have harc : Tendsto (fun x : ℝ => Real.arctan ((x - u₁) / v₁) - Real.arctan ((x - u₂) / v₂)) atBot (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => Real.arctan ((x - u₁) / v₁)) atBot (𝓝 (-(Real.pi / 2))) :=
          (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
            ((tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const ha₁)
        have h2 : Tendsto (fun x : ℝ => Real.arctan ((x - u₂) / v₂)) atBot (𝓝 (-(Real.pi / 2))) :=
          (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
            ((tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const ha₂)
        simpa using h1.sub h2
      have hcomb := ((Complex.continuous_ofReal.tendsto 0).comp hlog).add
        (((Complex.continuous_ofReal.tendsto 0).comp harc).const_mul Complex.I)
      simpa [F] using hcomb.const_mul (a₁ - a₂)⁻¹
    rw [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop, sub_self]

lemma integral_prod_inv_complex_sub_eq_zero :
    ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℂ), (∀ j, 0 < (a j).im) →
      ∫ x : ℝ, (∏ j : Fin k, ((x : ℂ) - a j)⁻¹) = 0
  | 0, hk, _, _ => by omega
  | 1, hk, _, _ => by omega
  | 2, _, a, ha => by
    simp_rw [Fin.prod_univ_two]
    exact integral_inv_complex_sub_pair (ha 0) (ha 1)
  | k + 3, _, a, ha => by
    by_cases hall : ∀ j : Fin (k + 3), a j = a 0
    · have heq : (fun x : ℝ => ∏ j : Fin (k + 3), ((x : ℂ) - a j)⁻¹) =
          fun x : ℝ => (((x : ℂ) - a 0)⁻¹) ^ (k + 3) := by
        ext x
        simp [hall, Finset.prod_const]
      rw [heq]
      exact integral_inv_pow_complex_sub_eq_zero (by omega) (ha 0)
    · push Not at hall
      obtain ⟨j₀, hj₀_ne⟩ := hall
      have hj₀_ne0 : j₀ ≠ 0 := fun h => hj₀_ne (h ▸ rfl)
      let e0 : Fin (k + 2) ≃ {j : Fin (k + 3) // j ∈ Finset.univ.erase (0 : Fin (k + 3))} :=
        Fintype.equivOfCardEq (by simp)
      let ej : Fin (k + 2) ≃ {j : Fin (k + 3) // j ∈ Finset.univ.erase j₀} :=
        Fintype.equivOfCardEq (by simp)
      let a0 : Fin (k + 2) → ℂ := fun i => a (e0 i).1
      let aj : Fin (k + 2) → ℂ := fun i => a (ej i).1
      have hpf : ∀ x : ℝ,
          (∏ j : Fin (k + 3), ((x : ℂ) - a j)⁻¹) =
            (a 0 - a j₀)⁻¹ *
              ((∏ i : Fin (k + 2), ((x : ℂ) - aj i)⁻¹) -
               (∏ i : Fin (k + 2), ((x : ℂ) - a0 i)⁻¹)) := by
        intro x
        have hne0 : (x : ℂ) - a 0 ≠ 0 := complex_sub_ne_zero_of_im_pos x (ha 0)
        have hnej : (x : ℂ) - a j₀ ≠ 0 := complex_sub_ne_zero_of_im_pos x (ha j₀)
        have hne0j : a 0 - a j₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hj₀_ne)
        have hprod_j : (∏ i : Fin (k + 2), ((x : ℂ) - aj i)⁻¹) =
            ∏ j ∈ Finset.univ.erase j₀, ((x : ℂ) - a j)⁻¹ := by
          rw [← Finset.prod_coe_sort (Finset.univ.erase j₀)]
          exact Fintype.prod_equiv ej _ _ fun i => rfl
        have hprod_0 : (∏ i : Fin (k + 2), ((x : ℂ) - a0 i)⁻¹) =
            ∏ j ∈ Finset.univ.erase 0, ((x : ℂ) - a j)⁻¹ := by
          rw [← Finset.prod_coe_sort (Finset.univ.erase 0)]
          exact Fintype.prod_equiv e0 _ _ fun i => rfl
        have hfull : (∏ j : Fin (k + 3), ((x : ℂ) - a j)⁻¹) =
            ((x : ℂ) - a 0)⁻¹ * ((x : ℂ) - a j₀)⁻¹ *
              ∏ j ∈ (Finset.univ.erase 0).erase j₀, ((x : ℂ) - a j)⁻¹ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 0),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne0, Finset.mem_univ j₀⟩),
            mul_assoc]
        have hrem_j : (∏ j ∈ Finset.univ.erase j₀, ((x : ℂ) - a j)⁻¹) =
            ((x : ℂ) - a 0)⁻¹ * ∏ j ∈ (Finset.univ.erase 0).erase j₀, ((x : ℂ) - a j)⁻¹ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne0.symm, Finset.mem_univ 0⟩),
            Finset.erase_right_comm]
        have hrem_0 : (∏ j ∈ Finset.univ.erase 0, ((x : ℂ) - a j)⁻¹) =
            ((x : ℂ) - a j₀)⁻¹ * ∏ j ∈ (Finset.univ.erase 0).erase j₀, ((x : ℂ) - a j)⁻¹ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj₀_ne0, Finset.mem_univ j₀⟩)]
        rw [hprod_j, hprod_0, hfull, hrem_j, hrem_0]
        field_simp [hne0, hnej, hne0j]
        ring
      simp_rw [hpf]
      rw [integral_const_mul,
        integral_sub (integrable_prod_inv_complex_sub (by omega) (fun i => ha (ej i).1))
          (integrable_prod_inv_complex_sub (by omega) (fun i => ha (e0 i).1)),
        integral_prod_inv_complex_sub_eq_zero (by omega) aj (fun i => ha (ej i).1),
        integral_prod_inv_complex_sub_eq_zero (by omega) a0 (fun i => ha (e0 i).1),
        sub_self, mul_zero]

/-- 1D Poisson convolution P_y * f. -/
def poissonConv (y : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t

/-- 1D conjugate Poisson convolution Q_y * f. -/
def conjPoissonConv (y : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, ((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t

/-- 1D truncated Hilbert transform H^(ε) f. -/
def hilbert1D (ε : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in {t : ℝ | ε ≤ |x - t|}, f t / ((x - t : ℝ) : ℂ)

lemma integral_poisson_sub_I_conj_pow_eq_zero {y : ℝ} (hy : 0 < y) {f : ℝ → ℝ} (hf : Integrable f)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ x : ℝ, (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)) = 0 := by
  let f' : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_int : Integrable f' := hf.congr hff'
  have hP_eq : ∀ x, poissonConv y f x = poissonConv y f' x := fun x =>
    integral_congr_ae (hff'.mono fun t ht => by dsimp only; rw [ht])
  have hQ_eq : ∀ x, conjPoissonConv y f x = conjPoissonConv y f' x := fun x =>
    integral_congr_ae (hff'.mono fun t ht => by dsimp only; rw [ht])
  simp_rw [hP_eq, hQ_eq]
  suffices hmain : ∀ (f : ℝ → ℝ), StronglyMeasurable f → Integrable f →
      ∫ x : ℝ, (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)) = 0 from
    hmain f' hf'_sm hf'_int
  intro f hf'_sm hf
  have hkernel : ∀ (x t : ℝ),
      ((y / (Real.pi * ((x - t) ^ 2 + y ^ 2)) * f t : ℝ) : ℂ) -
        Complex.I * (((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2)) * f t : ℝ) : ℂ) =
      ((-Complex.I) / (Real.pi : ℂ)) * ((f t : ℂ) * ((x : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ)))⁻¹) := by
    intro x t
    have hden : (x - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
      field_simp [hden, Real.pi_ne_zero]; ring
    · simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.inv_re, Complex.inv_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
      field_simp [hden, Real.pi_ne_zero]; ring
  have hP_int : ∀ x : ℝ, Integrable (fun t : ℝ => (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) := by
    intro x
    refine (hf.norm.const_mul (y / (Real.pi * y ^ 2))).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((continuous_const.div (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).add continuous_const))
        (fun t => mul_ne_zero Real.pi_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')).aestronglyMeasurable).mul
        hf.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact div_le_div_of_nonneg_left hy.le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le)
  have hQ_int : ∀ x : ℝ, Integrable (fun t : ℝ => ((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) := by
    intro x
    refine (hf.norm.const_mul (1 / (Real.pi * y))).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (((continuous_const.sub continuous_id).div
        (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).add continuous_const))
        (fun t => mul_ne_zero Real.pi_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy)).ne')).aestronglyMeasurable).mul
        hf.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.pi * ((x - t) ^ 2 + y ^ 2))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hsq : |x - t| * y ≤ (x - t) ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg (|x - t| - y), sq_abs (x - t)]
      nlinarith [Real.pi_pos]
  have hPQ_eq : ∀ x : ℝ,
      (poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ) =
      ((-Complex.I) / (Real.pi : ℂ)) *
        ∫ t : ℝ, (f t : ℂ) * ((x : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ)))⁻¹ := by
    intro x
    unfold poissonConv conjPoissonConv
    have hP_c : Complex.ofRealCLM (∫ t : ℝ, (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) =
        ∫ t : ℝ, Complex.ofRealCLM ((y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) :=
      (Complex.ofRealCLM.integral_comp_comm (hP_int x)).symm
    have hQ_c : Complex.ofRealCLM (∫ t : ℝ, ((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) =
        ∫ t : ℝ, Complex.ofRealCLM (((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) :=
      (Complex.ofRealCLM.integral_comp_comm (hQ_int x)).symm
    have hP_intC : Integrable (fun t : ℝ => Complex.ofRealCLM ((y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t)) :=
      Complex.ofRealCLM.integrable_comp (hP_int x)
    have hQ_intC : Integrable (fun t : ℝ => Complex.ofRealCLM (((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t)) :=
      Complex.ofRealCLM.integrable_comp (hQ_int x)
    change Complex.ofRealCLM (∫ t : ℝ, (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) -
        Complex.I * Complex.ofRealCLM (∫ t : ℝ, ((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f t) = _
    rw [hP_c, hQ_c, ← integral_const_mul, ← integral_sub hP_intC (hQ_intC.const_mul Complex.I)]
    simp_rw [Complex.ofRealCLM_apply, hkernel]
    rw [integral_const_mul]
  simp_rw [hPQ_eq, mul_pow]
  rw [integral_const_mul]
  suffices hzero :
      ∫ x : ℝ, (∫ t : ℝ, (f t : ℂ) * ((x : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ)))⁻¹) ^ (2 * m) = 0 by
    rw [hzero, mul_zero]
  let k : ℕ := 2 * m
  have hk : 2 ≤ k := by omega
  let μk : Measure (Fin k → ℝ) := Measure.pi (fun _ : Fin k => (volume : Measure ℝ))
  have hpow_eq : ∀ x : ℝ,
      (∫ t : ℝ, (f t : ℂ) * ((x : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ)))⁻¹) ^ k =
      ∫ t : Fin k → ℝ, (∏ j : Fin k, (f (t j) : ℂ) * ((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹) ∂μk := by
    intro x
    rw [integral_fintype_prod_eq_prod (f := fun (_ : Fin k) (t : ℝ) =>
      (f t : ℂ) * ((x : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ)))⁻¹)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change ∫ x : ℝ, (∫ t : ℝ, (f t : ℂ) * ((x : ℂ) - ((t : ℂ) + Complex.I * (y : ℂ)))⁻¹) ^ k = 0
  simp_rw [hpow_eq]
  -- Show joint integrability on ℝ × (Fin k → ℝ) for Fubini
  let G : ℝ × (Fin k → ℝ) → ℂ := fun p =>
    ∏ j : Fin k, (f (p.2 j) : ℂ) * ((p.1 : ℂ) - ((p.2 j : ℂ) + Complex.I * (y : ℂ)))⁻¹
  have hG_sm : StronglyMeasurable G := by
    refine Finset.stronglyMeasurable_fun_prod _ fun j _ => ?_
    have hf_j : StronglyMeasurable (fun p : ℝ × (Fin k → ℝ) => (f (p.2 j) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        (hf'_sm.measurable.comp ((measurable_pi_apply j).comp measurable_snd))).stronglyMeasurable
    have hker_c : Continuous (fun p : ℝ × (Fin k → ℝ) =>
        ((p.1 : ℂ) - ((p.2 j : ℂ) + Complex.I * (y : ℂ)))⁻¹) := by
      refine ((Complex.continuous_ofReal.comp continuous_fst).sub
        ((Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)).add continuous_const)).inv₀ ?_
      intro p
      exact complex_sub_ne_zero_of_im_pos p.1 (by simp [hy])
    exact hf_j.mul hker_c.stronglyMeasurable
  have hG_int : Integrable G (volume.prod μk) := by
    rw [integrable_prod_iff' hG_sm.aestronglyMeasurable]
    have hbound_x : ∀ (t : Fin k → ℝ),
        ∫⁻ x : ℝ, ‖G (x, t)‖ₑ ≤
          ENNReal.ofReal (Real.pi / y ^ (k - 1)) * ∏ j : Fin k, ENNReal.ofReal ‖f (t j)‖ := by
      intro t
      have hfactor : ∀ x : ℝ,
          ‖G (x, t)‖ₑ = (∏ j : Fin k, ENNReal.ofReal ‖f (t j)‖) *
            ENNReal.ofReal (∏ j : Fin k, ‖((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹‖) := by
        intro x
        rw [← ofReal_norm]
        simp only [G, norm_prod, norm_mul, Complex.norm_real]
        rw [Finset.prod_mul_distrib, ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => norm_nonneg _),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      simp_rw [hfactor]
      rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top), mul_comm]
      refine mul_le_mul_left ?_ _
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have hle_pt : ∀ x : ℝ,
          (∏ j : Fin k, ‖((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹‖) ≤
            (Real.pi / (2 * y ^ (k - 1))) *
              (y / (Real.pi * ((x - t i0) ^ 2 + y ^ 2)) + y / (Real.pi * ((x - t i1) ^ 2 + y ^ 2))) := by
        intro x
        have hsplit : (∏ j : Fin k, ‖((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹‖) =
            ‖((x : ℂ) - ((t i0 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ *
            ‖((x : ℂ) - ((t i1 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ *
            ∏ j ∈ (Finset.univ.erase i0).erase i1, ‖((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩), mul_assoc]
        rw [hsplit]
        have hrest : (∏ j ∈ (Finset.univ.erase i0).erase i1,
            ‖((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹‖) ≤ (y ^ (k - 2))⁻¹ := by
          have hcard : ((Finset.univ.erase i0).erase i1).card = k - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]; omega
          calc _ ≤ ∏ _j ∈ (Finset.univ.erase i0).erase i1, y⁻¹ := by
                refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
                rw [norm_inv]
                exact inv_anti₀ hy (by simpa using norm_complex_sub_ge_im x (a := (t j : ℂ) + Complex.I * (y : ℂ)) (by simp [hy]))
            _ = (y ^ (k - 2))⁻¹ := by rw [Finset.prod_const, hcard, inv_pow]
        have hamgm : ‖((x : ℂ) - ((t i0 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ *
            ‖((x : ℂ) - ((t i1 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ≤
            2⁻¹ * (((x - t i0) ^ 2 + y ^ 2)⁻¹ + ((x - t i1) ^ 2 + y ^ 2)⁻¹) := by
          have hsq0 : ‖((x : ℂ) - ((t i0 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ^ 2 = ((x - t i0) ^ 2 + y ^ 2)⁻¹ := by
            rw [norm_inv, inv_pow, norm_sq_complex_sub]; simp
          have hsq1 : ‖((x : ℂ) - ((t i1 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ ^ 2 = ((x - t i1) ^ 2 + y ^ 2)⁻¹ := by
            rw [norm_inv, inv_pow, norm_sq_complex_sub]; simp
          rw [← hsq0, ← hsq1]
          nlinarith [sq_nonneg (‖((x : ℂ) - ((t i0 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖ -
            ‖((x : ℂ) - ((t i1 : ℂ) + Complex.I * (y : ℂ)))⁻¹‖)]
        have hpow_y : y ^ (k - 1) = y * y ^ (k - 2) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ, mul_comm]
        calc _ ≤ (2⁻¹ * (((x - t i0) ^ 2 + y ^ 2)⁻¹ + ((x - t i1) ^ 2 + y ^ 2)⁻¹)) * (y ^ (k - 2))⁻¹ :=
              mul_le_mul hamgm hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = (Real.pi / (2 * y ^ (k - 1))) *
                (y / (Real.pi * ((x - t i0) ^ 2 + y ^ 2)) + y / (Real.pi * ((x - t i1) ^ 2 + y ^ 2))) := by
              rw [hpow_y]; field_simp [hy.ne', Real.pi_ne_zero]
      have hdom_int : Integrable (fun x : ℝ =>
          (Real.pi / (2 * y ^ (k - 1))) *
            (y / (Real.pi * ((x - t i0) ^ 2 + y ^ 2)) + y / (Real.pi * ((x - t i1) ^ 2 + y ^ 2)))) := by
        refine Integrable.const_mul ?_ _
        refine Integrable.add ?_ ?_
        · exact ((integrable_inv_sq_add_sq hy (t i0)).const_mul (y / Real.pi)).congr
            (ae_of_all _ fun _ => by field_simp [Real.pi_ne_zero])
        · exact ((integrable_inv_sq_add_sq hy (t i1)).const_mul (y / Real.pi)).congr
            (ae_of_all _ fun _ => by field_simp [Real.pi_ne_zero])
      have hdom_val : ∫ x : ℝ, (Real.pi / (2 * y ^ (k - 1))) *
            (y / (Real.pi * ((x - t i0) ^ 2 + y ^ 2)) + y / (Real.pi * ((x - t i1) ^ 2 + y ^ 2))) =
          Real.pi / y ^ (k - 1) := by
        rw [integral_const_mul,
          integral_add
            (((integrable_inv_sq_add_sq hy (t i0)).const_mul (y / Real.pi)).congr
              (ae_of_all _ fun _ => by field_simp [Real.pi_ne_zero]))
            (((integrable_inv_sq_add_sq hy (t i1)).const_mul (y / Real.pi)).congr
              (ae_of_all _ fun _ => by field_simp [Real.pi_ne_zero])),
          integral_poisson_kernel hy (t i0), integral_poisson_kernel hy (t i1)]
        ring
      calc ∫⁻ x : ℝ, ENNReal.ofReal (∏ j : Fin k, ‖((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹‖)
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((Real.pi / (2 * y ^ (k - 1))) *
              (y / (Real.pi * ((x - t i0) ^ 2 + y ^ 2)) + y / (Real.pi * ((x - t i1) ^ 2 + y ^ 2)))) :=
            lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle_pt x)
        _ = ENNReal.ofReal (Real.pi / y ^ (k - 1)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun _ => by positivity), hdom_val]
    constructor
    · refine ae_of_all _ fun t => ?_
      have hcont : Continuous (fun x : ℝ => G (x, t)) := by
        dsimp only [G]
        refine continuous_finsetProd _ fun j _ => continuous_const.mul ?_
        exact (Complex.continuous_ofReal.sub continuous_const).inv₀ fun x =>
          complex_sub_ne_zero_of_im_pos x (by simp [hy])
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      exact lt_of_le_of_lt (hbound_x t) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)))
    · have hnorm_int : ∫⁻ t : Fin k → ℝ, (∏ j : Fin k, ENNReal.ofReal ‖f (t j)‖) ∂μk < ⊤ := by
        have hf_prod : Integrable (fun t : Fin k → ℝ => ∏ j : Fin k, ‖f (t j)‖) μk :=
          Integrable.fintype_prod (fun _ : Fin k => hf.norm)
        have hfin := hf_prod.hasFiniteIntegral
        refine lt_of_eq_of_lt ?_ hfin
        refine lintegral_congr fun t => ?_
        rw [← ofReal_norm, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _),
          ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      have hbound_int : (∫⁻ t : Fin k → ℝ, ENNReal.ofReal (∫ x : ℝ, ‖G (x, t)‖) ∂μk) < ⊤ := by
        have hle : ∀ t : Fin k → ℝ,
            ENNReal.ofReal (∫ x : ℝ, ‖G (x, t)‖) ≤
              ENNReal.ofReal (Real.pi / y ^ (k - 1)) * ∏ j : Fin k, ENNReal.ofReal ‖f (t j)‖ := by
          intro t
          have hint_t : Integrable (fun x : ℝ => ‖G (x, t)‖) := by
            have hcont : Continuous (fun x : ℝ => G (x, t)) := by
              dsimp only [G]
              refine continuous_finsetProd _ fun j _ => continuous_const.mul ?_
              exact (Complex.continuous_ofReal.sub continuous_const).inv₀ fun x =>
                complex_sub_ne_zero_of_im_pos x (by simp [hy])
            exact (Integrable.norm ⟨hcont.aestronglyMeasurable,
              lt_of_le_of_lt (hbound_x t) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                (lt_top_iff_ne_top.mpr (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)))⟩)
          rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => norm_nonneg _)]
          simpa only [ofReal_norm] using hbound_x t
        calc ∫⁻ t : Fin k → ℝ, ENNReal.ofReal (∫ x : ℝ, ‖G (x, t)‖) ∂μk
            ≤ ∫⁻ t : Fin k → ℝ, (ENNReal.ofReal (Real.pi / y ^ (k - 1)) *
                ∏ j : Fin k, ENNReal.ofReal ‖f (t j)‖) ∂μk := lintegral_mono hle
          _ = ENNReal.ofReal (Real.pi / y ^ (k - 1)) *
                ∫⁻ t : Fin k → ℝ, (∏ j : Fin k, ENNReal.ofReal ‖f (t j)‖) ∂μk :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnorm_int
      refine ⟨?_, ?_⟩
      · exact hG_sm.norm.integral_prod_left.aestronglyMeasurable
      · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => integral_nonneg fun _ => norm_nonneg _)).mpr
          hbound_int
  rw [← integral_prod G hG_int, integral_prod_symm G hG_int]
  have hinner0 : ∀ t : Fin k → ℝ, ∫ x : ℝ, G (x, t) = 0 := by
    intro t
    have hfac : ∀ x : ℝ, G (x, t) = (∏ j : Fin k, (f (t j) : ℂ)) *
        ∏ j : Fin k, ((x : ℂ) - ((t j : ℂ) + Complex.I * (y : ℂ)))⁻¹ := by
      intro x; simp only [G, Finset.prod_mul_distrib]
    simp_rw [hfac]
    rw [integral_const_mul,
      integral_prod_inv_complex_sub_eq_zero hk (fun j => (t j : ℂ) + Complex.I * (y : ℂ))
        (fun j => by simp [hy]), mul_zero]
  simp [hinner0]

/-! ### Stage 2B: Uniform L^p Bound for 1D Truncated Hilbert Transform (all 1 < p < ∞) -/

lemma pi_mul_sq_add_sq_ne_zero {y : ℝ} (hy : 0 < y) (u : ℝ) :
    Real.pi * (u ^ 2 + y ^ 2) ≠ 0 :=
  mul_ne_zero Real.pi_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hy)).ne'

lemma poissonConv_integrable_L2m {y : ℝ} (hy : 0 < y) {f : ℝ → ℝ} (hf : Integrable f)
    {m : ℕ} (hm : 1 ≤ m) :
    Integrable (fun x : ℝ => (poissonConv y f x) ^ (2 * m)) ∧
    Integrable (fun x : ℝ => (conjPoissonConv y f x) ^ (2 * m)) := by
  let f' : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_int : Integrable f' := hf.congr hff'
  have hP_eq : ∀ x, poissonConv y f x = poissonConv y f' x := fun x =>
    integral_congr_ae (hff'.mono fun t ht => by dsimp only; rw [ht])
  have hQ_eq : ∀ x, conjPoissonConv y f x = conjPoissonConv y f' x := fun x =>
    integral_congr_ae (hff'.mono fun t ht => by dsimp only; rw [ht])
  simp_rw [hP_eq, hQ_eq]
  -- Both P_y * f' and Q_y * f' are measurable and bounded by (1/π) ∫ |f'(t)| / √((x-t)^2 + y^2) dt
  have hkerP_m : StronglyMeasurable (fun p : ℝ × ℝ =>
      (y / (Real.pi * ((p.1 - p.2) ^ 2 + y ^ 2))) * f' p.2) := by
    refine StronglyMeasurable.mul ?_ (hf'_sm.comp_measurable measurable_snd)
    exact (continuous_const.div (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
      (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).stronglyMeasurable
  have hkerQ_m : StronglyMeasurable (fun p : ℝ × ℝ =>
      ((p.1 - p.2) / (Real.pi * ((p.1 - p.2) ^ 2 + y ^ 2))) * f' p.2) := by
    refine StronglyMeasurable.mul ?_ (hf'_sm.comp_measurable measurable_snd)
    exact ((continuous_fst.sub continuous_snd).div
      (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
      (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).stronglyMeasurable
  have hP_sm : StronglyMeasurable (poissonConv y f') := hkerP_m.integral_prod_right
  have hQ_sm : StronglyMeasurable (conjPoissonConv y f') := hkerQ_m.integral_prod_right
  -- Bound |P_y * f'(x)| and |Q_y * f'(x)| by H(x) = (1/π) ∫ |f'(t)| / √((x-t)^2 + y^2) dt
  let H : ℝ → ℝ := fun x => ∫ t : ℝ, |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))
  have hP_le_H : ∀ x : ℝ, |poissonConv y f' x| ≤ H x := by
    intro x
    have hbd : ∀ t : ℝ, ‖(y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f' t‖ ≤
        |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2)) := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hsq : y ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hy.le]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - t)])
      have hpos_r : 0 < Real.sqrt ((x - t) ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : Real.sqrt ((x - t) ^ 2 + y ^ 2) ^ 2 = (x - t) ^ 2 + y ^ 2 :=
        Real.sq_sqrt (by positivity)
      calc y / (Real.pi * ((x - t) ^ 2 + y ^ 2)) * |f' t|
          = |f' t| * (y / (Real.pi * (Real.sqrt ((x - t) ^ 2 + y ^ 2) * Real.sqrt ((x - t) ^ 2 + y ^ 2)))) := by
            rw [← sq, hsq2]; ring
        _ ≤ |f' t| * (Real.sqrt ((x - t) ^ 2 + y ^ 2) /
              (Real.pi * (Real.sqrt ((x - t) ^ 2 + y ^ 2) * Real.sqrt ((x - t) ^ 2 + y ^ 2)))) := by
            gcongr
        _ = |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2)) := by
            field_simp [hpos_r.ne', Real.pi_ne_zero]
    have hH_int : Integrable (fun t : ℝ => |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))) := by
      refine (hf'_int.norm.const_mul (1 / (Real.pi * y))).mono' ?_ (ae_of_all _ fun t => ?_)
      · exact (hf'_sm.norm.measurable.div (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_const.sub measurable_id).pow_const 2).add measurable_const)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
        have hsq : y ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hy.le]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - t)])
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [Real.pi_pos])
    calc |poissonConv y f' x| = ‖poissonConv y f' x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t : ℝ, ‖(y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f' t‖ := norm_integral_le_integral_norm _
      _ ≤ H x := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hH_int (ae_of_all _ hbd)
  have hQ_le_H : ∀ x : ℝ, |conjPoissonConv y f' x| ≤ H x := by
    intro x
    have hbd : ∀ t : ℝ, ‖((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f' t‖ ≤
        |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2)) := by
      intro t
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.pi * ((x - t) ^ 2 + y ^ 2))]
      have hsq : |x - t| ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
      have hpos_r : 0 < Real.sqrt ((x - t) ^ 2 + y ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq2 : Real.sqrt ((x - t) ^ 2 + y ^ 2) ^ 2 = (x - t) ^ 2 + y ^ 2 :=
        Real.sq_sqrt (by positivity)
      calc |x - t| / (Real.pi * ((x - t) ^ 2 + y ^ 2)) * |f' t|
          = |f' t| * (|x - t| / (Real.pi * (Real.sqrt ((x - t) ^ 2 + y ^ 2) * Real.sqrt ((x - t) ^ 2 + y ^ 2)))) := by
            rw [← sq, hsq2]; ring
        _ ≤ |f' t| * (Real.sqrt ((x - t) ^ 2 + y ^ 2) /
              (Real.pi * (Real.sqrt ((x - t) ^ 2 + y ^ 2) * Real.sqrt ((x - t) ^ 2 + y ^ 2)))) := by
            gcongr
        _ = |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2)) := by
            field_simp [hpos_r.ne', Real.pi_ne_zero]
    have hH_int : Integrable (fun t : ℝ => |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))) := by
      refine (hf'_int.norm.const_mul (1 / (Real.pi * y))).mono' ?_ (ae_of_all _ fun t => ?_)
      · exact (hf'_sm.norm.measurable.div (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_const.sub measurable_id).pow_const 2).add measurable_const)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
        have hsq : y ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hy.le]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - t)])
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [Real.pi_pos])
    calc |conjPoissonConv y f' x| = ‖conjPoissonConv y f' x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t : ℝ, ‖((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * f' t‖ := norm_integral_le_integral_norm _
      _ ≤ H x := integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hH_int (ae_of_all _ hbd)
  -- Show H^2 is integrable (and H is bounded by ‖f'‖_1 / (π y)), hence H^(2m) is integrable!
  have hH_nn : ∀ x, 0 ≤ H x := fun x => integral_nonneg fun _ => by positivity
  have hH_le_C : ∀ x, H x ≤ (∫ t : ℝ, |f' t|) / (Real.pi * y) := by
    intro x
    rw [← integral_div]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (hf'_int.abs.div_const _)
      (ae_of_all _ fun t => ?_)
    have hsq : y ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq hy.le]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - t)])
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [Real.pi_pos])
  -- By Cauchy-Schwarz (or Tonelli on H^2), ∫ H(x)^2 dx ≤ (∫ |f'|)^2 / (π y)
  have hH_sq_int : Integrable (fun x : ℝ => (H x) ^ 2) := by
    have hH_sm : StronglyMeasurable H := by
      have h2m : StronglyMeasurable (fun p : ℝ × ℝ =>
          |f' p.2| / (Real.pi * Real.sqrt ((p.1 - p.2) ^ 2 + y ^ 2))) := by
        refine (hf'_sm.norm.comp_measurable measurable_snd).div ?_
        exact (continuous_const.mul (Real.continuous_sqrt.comp
          (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))).stronglyMeasurable
      exact h2m.integral_prod_right
    have hsq_le : ∀ x : ℝ, (H x) ^ 2 ≤
        (∫ t : ℝ, |f' t|) * ∫ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)) := by
      intro x
      -- Cauchy-Schwarz: (∫ √|f'| * (√|f'| / (π √(...))))^2 ≤ (∫ |f'|) * (∫ |f'| / (π^2 (...)))
      have ha_int : Integrable (fun t : ℝ => |f' t|) := hf'_int.abs
      have hb_int : Integrable (fun t : ℝ => |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) := by
        refine (hf'_int.abs.const_mul (1 / (Real.pi ^ 2 * y ^ 2))).mono' ?_ (ae_of_all _ fun t => ?_)
        · exact (hf'_sm.norm.measurable.div (measurable_const.mul
            (((measurable_const.sub measurable_id).pow_const 2).add measurable_const))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (x - t)]) (sq_nonneg Real.pi))
      have hH_int : Integrable (fun t : ℝ => |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))) := by
        refine (hf'_int.abs.const_mul (1 / (Real.pi * y))).mono' ?_ (ae_of_all _ fun t => ?_)
        · exact (hf'_sm.norm.measurable.div (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp
              (((measurable_const.sub measurable_id).pow_const 2).add measurable_const)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div]
          have hsq : y ≤ Real.sqrt ((x - t) ^ 2 + y ^ 2) := by
            conv_lhs => rw [← Real.sqrt_sq hy.le]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - t)])
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [Real.pi_pos])
      by_cases hA0 : ∫ t : ℝ, |f' t| = 0
      · have hae0 : ∀ᵐ t : ℝ, |f' t| = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) ha_int).mp hA0
        have hHx0 : H x = 0 := by
          refine integral_eq_zero_of_ae (hae0.mono fun t ht => by simp [ht])
        rw [hHx0, zero_pow two_ne_zero, hA0, zero_mul]
      · have hA_pos : 0 < ∫ t : ℝ, |f' t| :=
          lt_of_le_of_ne (integral_nonneg fun _ => abs_nonneg _) (Ne.symm hA0)
        by_cases hB0 : ∫ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)) = 0
        · have hae0 : ∀ᵐ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)) = 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hb_int).mp hB0
          have hHx0 : H x = 0 := by
            refine integral_eq_zero_of_ae (hae0.mono fun t ht => ?_)
            have hf0 : |f' t| = 0 := by
              rcases div_eq_zero_iff.mp ht with h | h
              · exact h
              · exfalso; exact (mul_pos (sq_pos_of_pos Real.pi_pos) (by positivity)).ne' h
            simp [hf0]
          rw [hHx0, zero_pow two_ne_zero, hB0, mul_zero]
        · have hB_pos : 0 < ∫ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)) :=
            lt_of_le_of_ne (integral_nonneg fun _ => by positivity) (Ne.symm hB0)
          -- AM-GM: 2 * u * v ≤ s * u^2 + s⁻¹ * v^2 with s = √(B/A)
          set A := ∫ t : ℝ, |f' t|
          set B := ∫ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))
          set s := Real.sqrt (B / A)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
          have hpt : ∀ t : ℝ, 2 * (|f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))) ≤
              s * |f' t| + s⁻¹ * (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) := by
            intro t
            have hsq_nonneg := sq_nonneg (Real.sqrt s * Real.sqrt |f' t| -
              (Real.sqrt s)⁻¹ * (Real.sqrt |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))))
            have h1 : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs_pos.le
            have h2 : (Real.sqrt |f' t|) ^ 2 = |f' t| := Real.sq_sqrt (abs_nonneg _)
            have h3 : (Real.sqrt ((x - t) ^ 2 + y ^ 2)) ^ 2 = (x - t) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
            have hsr : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
            have hden : Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2) ≠ 0 := by positivity
            have hexp : (Real.sqrt s * Real.sqrt |f' t| -
                (Real.sqrt s)⁻¹ * (Real.sqrt |f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2)))) ^ 2 =
                s * |f' t| + s⁻¹ * (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) -
                2 * (|f' t| / (Real.pi * Real.sqrt ((x - t) ^ 2 + y ^ 2))) := by
              rw [sub_sq, mul_pow, mul_pow, inv_pow, div_pow, mul_pow, h1, h2, h3]
              field_simp [hsr, hden, Real.pi_ne_zero]
              rw [h2]; ring
            linarith
          have hint_le := integral_mono (hH_int.const_mul 2)
            ((ha_int.const_mul s).add (hb_int.const_mul s⁻¹)) hpt
          rw [integral_const_mul] at hint_le
          have hadd_eq : (∫ t : ℝ, (s * |f' t| + s⁻¹ * (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))))) =
              s * A + s⁻¹ * B := by
            rw [integral_add (ha_int.const_mul s) (hb_int.const_mul s⁻¹), integral_const_mul, integral_const_mul]
          change 2 * H x ≤ ∫ t : ℝ, (s * |f' t| + s⁻¹ * (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)))) at hint_le
          rw [hadd_eq] at hint_le
          have hrhs : s * A + s⁻¹ * B = 2 * Real.sqrt (A * B) := by
            have hs2 : s ^ 2 = B / A := Real.sq_sqrt (div_nonneg hB_pos.le hA_pos.le)
            have hAB : Real.sqrt (A * B) = s * A := by
              rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hs2]
              field_simp [hA_pos.ne']
            rw [hAB]
            have hinv : s⁻¹ * B = s * A := by
              apply mul_left_cancel₀ hs_pos.ne'
              rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, ← mul_assoc, ← sq, hs2]
              field_simp [hA_pos.ne']
            linarith
          have hH_le_sqrt : H x ≤ Real.sqrt (A * B) := by linarith
          calc (H x) ^ 2 ≤ (Real.sqrt (A * B)) ^ 2 := pow_le_pow_left₀ (hH_nn x) hH_le_sqrt 2
            _ = A * B := Real.sq_sqrt (by positivity)
    have hrhs_int : Integrable (fun x : ℝ =>
        (∫ t : ℝ, |f' t|) * ∫ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) := by
      refine Integrable.const_mul ?_ _
      have hprod_m : Measurable (Function.uncurry fun (x t : ℝ) =>
          ENNReal.ofReal (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)))) := by
        refine ENNReal.measurable_ofReal.comp ((hf'_sm.norm.measurable.comp measurable_snd).div ?_)
        exact measurable_const.mul (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const)
      have hfin_ton : (∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)))) < ⊤ := by
        rw [lintegral_lintegral_swap hprod_m.aemeasurable]
        have hinner : ∀ t : ℝ,
            (∫⁻ x : ℝ, ENNReal.ofReal (|f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2)))) =
            ENNReal.ofReal ((Real.pi * y)⁻¹) * ENNReal.ofReal |f' t| := by
          intro t
          have hint_x : Integrable (fun x : ℝ => |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) := by
            have h := (integrable_inv_sq_add_sq hy t).const_mul (|f' t| / Real.pi ^ 2)
            exact h.congr (ae_of_all _ fun x => by field_simp [Real.pi_ne_zero])
          rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun _ => by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hrew : (fun x : ℝ => |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) =
              fun x => ((Real.pi * y)⁻¹ * |f' t|) * (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) := by
            ext x; have hden : (x - t) ^ 2 + y ^ 2 ≠ 0 := by positivity
            field_simp [Real.pi_ne_zero, hy.ne', hden]
          rw [hrew, integral_const_mul, integral_poisson_kernel hy t, mul_one]
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have hfin := hf'_int.2
        refine lt_of_eq_of_lt ?_ hfin
        refine lintegral_congr fun t => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]
      have hsm_int : StronglyMeasurable (fun x : ℝ => ∫ t : ℝ, |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) := by
        refine StronglyMeasurable.integral_prod_right ?_
        refine (hf'_sm.norm.comp_measurable measurable_snd).div ?_
        exact (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const)).stronglyMeasurable
      refine ⟨hsm_int.aestronglyMeasurable, ?_⟩
      refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => integral_nonneg fun _ => by positivity)).mpr ?_
      refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin_ton
      have hint_t : Integrable (fun t : ℝ => |f' t| / (Real.pi ^ 2 * ((x - t) ^ 2 + y ^ 2))) := by
        refine (hf'_int.abs.const_mul (1 / (Real.pi ^ 2 * y ^ 2))).mono' ?_ (ae_of_all _ fun t => ?_)
        · exact (hf'_sm.norm.measurable.div (measurable_const.mul
            (((measurable_const.sub measurable_id).pow_const 2).add measurable_const))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (x - t)]) (sq_nonneg Real.pi))
      rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun _ => by positivity)]
    exact hrhs_int.mono' (hH_sm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le x)
  -- Since H ≤ M and H^2 is integrable, H^(2m) ≤ M^(2m - 2) * H^2 is integrable!
  set M : ℝ := (∫ t : ℝ, |f' t|) / (Real.pi * y)
  have hM_nn : 0 ≤ M := div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hH_2m_int : Integrable (fun x : ℝ => (H x) ^ (2 * m)) := by
    have hpow_le : ∀ x : ℝ, (H x) ^ (2 * m) ≤ M ^ (2 * m - 2) * (H x) ^ 2 := by
      intro x
      have hexp : 2 * m = (2 * m - 2) + 2 := by omega
      rw [hexp, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hH_nn x) (hH_le_C x) _) (sq_nonneg _)
    refine (hH_sq_int.const_mul (M ^ (2 * m - 2))).mono' ?_ (ae_of_all _ fun x => ?_)
    · have hH_sm : StronglyMeasurable H := by
        refine StronglyMeasurable.integral_prod_right ?_
        refine (hf'_sm.norm.comp_measurable measurable_snd).div ?_
        exact (continuous_const.mul (Real.continuous_sqrt.comp
          (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))).stronglyMeasurable
      exact (hH_sm.pow (2 * m)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hH_nn x) _)]
      exact hpow_le x
  constructor
  · refine hH_2m_int.mono' (hP_sm.pow (2 * m)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hP_le_H x) (2 * m)
  · refine hH_2m_int.mono' (hQ_sm.pow (2 * m)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQ_le_H x) (2 * m)

lemma poissonConv_Lp_le {y p : ℝ} (hy : 0 < y) (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    (∫⁻ x : ℝ, (ENNReal.ofReal |poissonConv y f x|) ^ p) ≤ ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ p := by
  let f' : ℝ → ℝ := hf.aestronglyMeasurable.mk f
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hP_eq : ∀ x, poissonConv y f x = poissonConv y f' x := fun x =>
    integral_congr_ae (hff'.mono fun t ht => by dsimp only; rw [ht])
  simp_rw [hP_eq]
  have hrhs_eq : (∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ p) = ∫⁻ x : ℝ, (ENNReal.ofReal |f' x|) ^ p :=
    lintegral_congr_ae (hff'.mono fun x hx => by dsimp only; rw [hx])
  rw [hrhs_eq]
  have hp_pos : 0 < p := by linarith
  let K : ℝ → ℝ := fun u => y / (Real.pi * (u ^ 2 + y ^ 2))
  have hK_nn : ∀ u, 0 ≤ K u := fun u => by dsimp [K]; positivity
  have hK_int_one : ∀ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) = 1 := by
    intro x
    have hint : Integrable (fun t : ℝ => K (x - t)) := by
      have h := (integrable_inv_sq_add_sq hy x).const_mul (y / Real.pi)
      refine h.congr (ae_of_all _ fun t => ?_)
      have hsq : (x - t) ^ 2 = (t - x) ^ 2 := by ring
      dsimp [K]; rw [hsq]; field_simp [Real.pi_ne_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => hK_nn _)]
    have hval : ∫ t : ℝ, K (x - t) = 1 := by
      have hsym : (fun t : ℝ => K (x - t)) = fun t => y / (Real.pi * ((t - x) ^ 2 + y ^ 2)) := by
        ext t; dsimp [K]; congr 2; ring
      rw [hsym]
      exact integral_poisson_kernel hy x
    rw [hval, ENNReal.ofReal_one]
  have hpt : ∀ x : ℝ, (ENNReal.ofReal |poissonConv y f' x|) ^ p ≤
      ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p := by
    intro x
    have h1 : ENNReal.ofReal |poissonConv y f' x| ≤
        ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * ENNReal.ofReal |f' t| := by
      calc ENNReal.ofReal |poissonConv y f' x|
          = ‖poissonConv y f' x‖ₑ := by rw [← Real.norm_eq_abs, ofReal_norm]
        _ ≤ ∫⁻ t : ℝ, ‖K (x - t) * f' t‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * ENNReal.ofReal |f' t| := by
            refine lintegral_congr fun t => ?_
            rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn _),
              ENNReal.ofReal_mul (hK_nn _)]
    by_cases hp1 : p = 1
    · subst hp1; simpa using h1
    · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
      let q : ℝ := p / (p - 1)
      have hpq : p.HolderConjugate q := by
        refine Real.holderConjugate_iff.mpr ⟨hp_gt, ?_⟩
        dsimp [q]; field_simp [(sub_pos.mpr hp_gt).ne']; ring
      have hq_pos : 0 < q := hpq.symm.pos
      have hK_m : Measurable (fun t : ℝ => ENNReal.ofReal (K (x - t))) :=
        ENNReal.measurable_ofReal.comp ((continuous_const.div (continuous_const.mul
          (((continuous_const.sub continuous_id).pow 2).add continuous_const))
          (fun t => pi_mul_sq_add_sq_ne_zero hy (x - t))).measurable)
      have hsplit : ∀ t : ℝ,
          ENNReal.ofReal (K (x - t)) * ENNReal.ofReal |f' t| =
          ((ENNReal.ofReal (K (x - t))) ^ (1 / p) * ENNReal.ofReal |f' t|) *
            (ENNReal.ofReal (K (x - t))) ^ (1 / q) := by
        intro t
        have hsum : (1 : ℝ) / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
        calc ENNReal.ofReal (K (x - t)) * ENNReal.ofReal |f' t|
            = ENNReal.ofReal (K (x - t)) ^ ((1 : ℝ) / p + 1 / q) * ENNReal.ofReal |f' t| := by
              rw [hsum, ENNReal.rpow_one]
          _ = (ENNReal.ofReal (K (x - t)) ^ (1 / p) * ENNReal.ofReal (K (x - t)) ^ (1 / q)) *
                ENNReal.ofReal |f' t| := by
              rw [ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)]
          _ = ((ENNReal.ofReal (K (x - t))) ^ (1 / p) * ENNReal.ofReal |f' t|) *
                (ENNReal.ofReal (K (x - t))) ^ (1 / q) := by ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
        ((hK_m.pow_const (1 / p)).mul (ENNReal.measurable_ofReal.comp hf'_sm.norm.measurable)).aemeasurable
        (hK_m.pow_const (1 / q)).aemeasurable
      have hq_term : (∫⁻ t : ℝ, ((ENNReal.ofReal (K (x - t))) ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
        have heq : (∫⁻ t : ℝ, ((ENNReal.ofReal (K (x - t))) ^ (1 / q)) ^ q) =
            ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) := lintegral_congr fun t => by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        rw [heq, hK_int_one x, ENNReal.one_rpow]
      have hp_term : ∀ t : ℝ, ((ENNReal.ofReal (K (x - t))) ^ (1 / p) * ENNReal.ofReal |f' t|) ^ p =
          ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p := fun t => by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      simp_rw [hsplit] at h1
      have h2 := h1.trans hhold
      rw [hq_term, mul_one] at h2
      have h2' : ENNReal.ofReal |poissonConv y f' x| ≤
          (∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p) ^ (1 / p) := by
        refine h2.trans (le_of_eq ?_)
        congr 1
        exact lintegral_congr hp_term
      calc (ENNReal.ofReal |poissonConv y f' x|) ^ p
          ≤ ((∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p) ^ (1 / p)) ^ p :=
            ENNReal.rpow_le_rpow h2' hp_pos.le
        _ = ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
  have hF_m : Measurable (Function.uncurry fun (x t : ℝ) =>
      ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p) := by
    refine Measurable.mul ?_ ((ENNReal.measurable_ofReal.comp (hf'_sm.norm.measurable.comp measurable_snd)).pow_const p)
    exact ENNReal.measurable_ofReal.comp ((continuous_const.div (continuous_const.mul
      (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
      (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).measurable)
  calc (∫⁻ x : ℝ, (ENNReal.ofReal |poissonConv y f' x|) ^ p)
      ≤ ∫⁻ x : ℝ, ∫⁻ t : ℝ, ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p :=
        lintegral_mono hpt
    _ = ∫⁻ t : ℝ, ∫⁻ x : ℝ, ENNReal.ofReal (K (x - t)) * (ENNReal.ofReal |f' t|) ^ p :=
        lintegral_lintegral_swap hF_m.aemeasurable
    _ = ∫⁻ t : ℝ, (ENNReal.ofReal |f' t|) ^ p := by
        refine lintegral_congr fun t => ?_
        rw [lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
        have hsym : (∫⁻ x : ℝ, ENNReal.ofReal (K (x - t))) = 1 := by
          have heq : ∀ x : ℝ, K (x - t) = K (t - x) := fun x => by dsimp [K]; congr 2; ring
          simp_rw [heq]; exact hK_int_one t
        rw [hsym, one_mul]

/-- Algebraic core of M. Riesz's theorem at even exponents 2m:
if 2 * B^(2m) ≤ (A + B)^(2m) with A, B ≥ 0, then B ≤ (2^(1/(2m)) - 1)⁻¹ * A. -/
lemma riesz_even_alg {m : ℕ} (hm : 1 ≤ m) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : 2 * B ^ (2 * m) ≤ (A + B) ^ (2 * m)) :
    B ≤ ((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹ * A := by
  have hk_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) :=
    Real.one_lt_rpow one_lt_two (inv_pos.mpr hk_pos)
  have hsub_pos : 0 < (2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1 := sub_pos.mpr hr_gt
  have hstep : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) * B ≤ A + B := by
    by_contra hlt
    push Not at hlt
    have hpow : (A + B) ^ (2 * m) < ((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) * B) ^ (2 * m) :=
      pow_lt_pow_left₀ hlt (add_nonneg hA hB) (by omega)
    have hrhs : ((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) * B) ^ (2 * m) = 2 * B ^ (2 * m) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
    linarith
  rw [inv_mul_eq_div, le_div_iff₀' hsub_pos]
  linarith

/-- Uniform L^(2m) bound for conjugate Poisson convolution Q_y * f on L^1 ∩ L^(2m). -/
lemma conjPoissonConv_L2m_bound {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf1 : Integrable f) (hf2m : MemLp f (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) volume) :
    (∫⁻ x : ℝ, (ENNReal.ofReal |conjPoissonConv y f x|) ^ ((2 * m : ℕ) : ℝ)) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m)) *
        ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ ((2 * m : ℕ) : ℝ) := by
  have hPQ_int := poissonConv_integrable_L2m hy hf1 hm
  have hP2m_int : Integrable (fun x : ℝ => (poissonConv y f x) ^ (2 * m)) := hPQ_int.1
  have hQ2m_int : Integrable (fun x : ℝ => (conjPoissonConv y f x) ^ (2 * m)) := hPQ_int.2
  have hzero := integral_poisson_sub_I_conj_pow_eq_zero hy hf1 hm
  have hre_zero : ∫ x : ℝ, (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)).re = 0 := by
    have hZ_int : Integrable (fun x : ℝ => ((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)) := by
      have hsm : AEStronglyMeasurable (fun x : ℝ =>
          ((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)) volume := by
        have hP_sm : AEStronglyMeasurable (poissonConv y f) volume := by
          have hker : StronglyMeasurable (Function.uncurry fun (x t : ℝ) =>
              (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * hf1.aestronglyMeasurable.mk f t) := by
            refine StronglyMeasurable.mul ?_ (hf1.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
            exact (continuous_const.div (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
              (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).stronglyMeasurable
          refine (hker.integral_prod_right (ν := volume)).aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
          exact integral_congr_ae (hf1.aestronglyMeasurable.ae_eq_mk.symm.mono fun t ht => by dsimp only; rw [ht])
        have hQ_sm : AEStronglyMeasurable (conjPoissonConv y f) volume := by
          have hker : StronglyMeasurable (Function.uncurry fun (x t : ℝ) =>
              ((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * hf1.aestronglyMeasurable.mk f t) := by
            refine StronglyMeasurable.mul ?_ (hf1.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
            exact ((continuous_fst.sub continuous_snd).div
              (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
              (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).stronglyMeasurable
          refine (hker.integral_prod_right (ν := volume)).aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
          exact integral_congr_ae (hf1.aestronglyMeasurable.ae_eq_mk.symm.mono fun t ht => by dsimp only; rw [ht])
        exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hP_sm).sub
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hQ_sm).const_mul Complex.I)).pow (2 * m)
      refine ((hP2m_int.add hQ2m_int).const_mul ((2 : ℝ) ^ (2 * m))).mono' hsm (ae_of_all _ fun x => ?_)
      rw [norm_pow]
      have hnorm : ‖(poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)‖ ≤
          |poissonConv y f x| + |conjPoissonConv y f x| := by
        calc _ ≤ ‖(poissonConv y f x : ℂ)‖ + ‖Complex.I * (conjPoissonConv y f x : ℂ)‖ := norm_sub_le _ _
          _ = |poissonConv y f x| + |conjPoissonConv y f x| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
      have hmax : (|poissonConv y f x| + |conjPoissonConv y f x|) ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * ((poissonConv y f x) ^ (2 * m) + (conjPoissonConv y f x) ^ (2 * m)) := by
        have hle_max : |poissonConv y f x| + |conjPoissonConv y f x| ≤
            2 * max |poissonConv y f x| |conjPoissonConv y f x| := by
          linarith [le_max_left |poissonConv y f x| |conjPoissonConv y f x|,
            le_max_right |poissonConv y f x| |conjPoissonConv y f x|]
        calc _ ≤ (2 * max |poissonConv y f x| |conjPoissonConv y f x|) ^ (2 * m) :=
              pow_le_pow_left₀ (by positivity) hle_max _
          _ = (2 : ℝ) ^ (2 * m) * (max |poissonConv y f x| |conjPoissonConv y f x|) ^ (2 * m) := by rw [mul_pow]
          _ ≤ (2 : ℝ) ^ (2 * m) * ((poissonConv y f x) ^ (2 * m) + (conjPoissonConv y f x) ^ (2 * m)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hev : Even (2 * m) := even_two_mul m
              rcases le_total |poissonConv y f x| |conjPoissonConv y f x| with h | h
              · rw [max_eq_right h, hev.pow_abs]; linarith [hev.pow_nonneg (poissonConv y f x)]
              · rw [max_eq_left h, hev.pow_abs]; linarith [hev.pow_nonneg (conjPoissonConv y f x)]
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm _).trans hmax
    have hre := Complex.reCLM.integral_comp_comm hZ_int
    change ∫ x : ℝ, Complex.reCLM _ = _
    rw [hre, hzero, map_zero]
  -- Pointwise binomial expansion of Re((P - I*Q)^(2m)):
  -- Re((P - I*Q)^(2m)) = (-1)^m Q^(2m) + ∑_{k=1}^{2m} C(2m,k) P^k Q^(2m-k) * Re((-I)^(2m-k))
  -- Hence Q^(2m) ≤ (-1)^m * Re((P - I*Q)^(2m)) + ∑_{k=1}^{2m} C(2m,k) |P|^k |Q|^(2m-k)
  have hbin_pt : ∀ x : ℝ,
      (conjPoissonConv y f x) ^ (2 * m) ≤
        (-1 : ℝ) ^ m * (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)).re +
        ∑ k ∈ Finset.Icc 1 (2 * m),
          ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k) := by
    intro x
    set P := poissonConv y f x
    set Q := conjPoissonConv y f x
    have hexp : ((P : ℂ) - Complex.I * (Q : ℂ)) ^ (2 * m) =
        ∑ k ∈ Finset.range (2 * m + 1),
          ((P : ℂ) ^ k * (-Complex.I * (Q : ℂ)) ^ (2 * m - k) * ((2 * m).choose k : ℂ)) := by
      rw [sub_eq_add_neg, show -(Complex.I * (Q : ℂ)) = (-Complex.I) * (Q : ℂ) by ring, add_pow]
    have hre_sum : (((P : ℂ) - Complex.I * (Q : ℂ)) ^ (2 * m)).re =
        (-1 : ℝ) ^ m * Q ^ (2 * m) +
        ∑ k ∈ Finset.Icc 1 (2 * m),
          ((2 * m).choose k : ℝ) * P ^ k * Q ^ (2 * m - k) * ((-Complex.I) ^ (2 * m - k)).re := by
      rw [hexp, Complex.re_sum, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
          mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
        have hI2m : ((-Complex.I) ^ (2 * m)).re = (-1 : ℝ) ^ m := by
          rw [pow_mul, neg_sq, Complex.I_sq]
          norm_cast
        rw [hI2m]
      · refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          rw [mul_pow]
          have hreal : (P : ℂ) ^ (k + 1) * ((-Complex.I) ^ (2 * m - (k + 1)) * (Q : ℂ) ^ (2 * m - (k + 1))) *
              (((2 * m).choose (k + 1) : ℕ) : ℂ) =
              ((((2 * m).choose (k + 1) : ℝ) * P ^ (k + 1) * Q ^ (2 * m - (k + 1)) : ℝ) : ℂ) *
                (-Complex.I) ^ (2 * m - (k + 1)) := by
            push_cast; ring
          rw [hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hmul_m : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]; norm_num
    have hstep1 : Q ^ (2 * m) =
        (-1 : ℝ) ^ m * (((P : ℂ) - Complex.I * (Q : ℂ)) ^ (2 * m)).re -
        (-1 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 (2 * m),
          ((2 * m).choose k : ℝ) * P ^ k * Q ^ (2 * m - k) * ((-Complex.I) ^ (2 * m - k)).re := by
      rw [hre_sum, mul_add, ← mul_assoc, hmul_m, one_mul]; ring
    rw [hstep1]
    have hneg_le : -((-1 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 (2 * m),
          ((2 * m).choose k : ℝ) * P ^ k * Q ^ (2 * m - k) * ((-Complex.I) ^ (2 * m - k)).re) ≤
        ∑ k ∈ Finset.Icc 1 (2 * m),
          ((2 * m).choose k : ℝ) * |P| ^ k * |Q| ^ (2 * m - k) := by
      calc _ ≤ |(-1 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 (2 * m),
              ((2 * m).choose k : ℝ) * P ^ k * Q ^ (2 * m - k) * ((-Complex.I) ^ (2 * m - k)).re| :=
            neg_le_abs _
        _ = |∑ k ∈ Finset.Icc 1 (2 * m),
              ((2 * m).choose k : ℝ) * P ^ k * Q ^ (2 * m - k) * ((-Complex.I) ^ (2 * m - k)).re| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * m),
              |((2 * m).choose k : ℝ) * P ^ k * Q ^ (2 * m - k) * ((-Complex.I) ^ (2 * m - k)).re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * m),
              ((2 * m).choose k : ℝ) * |P| ^ k * |Q| ^ (2 * m - k) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
            have hre_le : |((-Complex.I) ^ (2 * m - k)).re| ≤ 1 := by
              calc |((-Complex.I) ^ (2 * m - k)).re| ≤ ‖(-Complex.I) ^ (2 * m - k)‖ :=
                    Complex.abs_re_le_norm _
                _ = 1 := by rw [norm_pow, norm_neg, Complex.norm_I, one_pow]
            calc ((2 * m).choose k : ℝ) * |P| ^ k * |Q| ^ (2 * m - k) * |((-Complex.I) ^ (2 * m - k)).re|
                ≤ ((2 * m).choose k : ℝ) * |P| ^ k * |Q| ^ (2 * m - k) * 1 :=
                  mul_le_mul_of_nonneg_left hre_le (by positivity)
              _ = ((2 * m).choose k : ℝ) * |P| ^ k * |Q| ^ (2 * m - k) := mul_one _
    linarith
  -- Integrate hbin_pt and bound each mixed term by Holder (AM-GM / Young's inequality)
  let A : ℝ := (∫ x : ℝ, (poissonConv y f x) ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹)
  let B : ℝ := (∫ x : ℝ, (conjPoissonConv y f x) ^ (2 * m)) ^ (((2 * m : ℕ) : ℝ)⁻¹)
  have hev : Even (2 * m) := even_two_mul m
  have hP_nn : 0 ≤ ∫ x : ℝ, (poissonConv y f x) ^ (2 * m) := integral_nonneg fun _ => hev.pow_nonneg _
  have hQ_nn : 0 ≤ ∫ x : ℝ, (conjPoissonConv y f x) ^ (2 * m) := integral_nonneg fun _ => hev.pow_nonneg _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hP_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hQ_nn _
  have hk_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pow : A ^ (2 * m) = ∫ x : ℝ, (poissonConv y f x) ^ (2 * m) := by
    dsimp [A]; rw [← Real.rpow_natCast, ← Real.rpow_mul hP_nn, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have hB_pow : B ^ (2 * m) = ∫ x : ℝ, (conjPoissonConv y f x) ^ (2 * m) := by
    dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_nn, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  -- Young/Holder bound on ∫ |P|^k |Q|^(2m-k) ≤ A^k * B^(2m-k)
  have hterm_le : ∀ k ∈ Finset.Icc 1 (2 * m),
      Integrable (fun x : ℝ => |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) ∧
      (∫ x : ℝ, |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) ≤ A ^ k * B ^ (2 * m - k) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsm : AEStronglyMeasurable (fun x : ℝ =>
        |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) volume := by
      have hP_sm : AEStronglyMeasurable (fun x => |poissonConv y f x|) volume := by
        have h := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ)⁻¹)).comp_aestronglyMeasurable
          hP2m_int.aestronglyMeasurable.norm
        refine h.congr (ae_of_all _ fun x => ?_)
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
      have hQ_sm : AEStronglyMeasurable (fun x => |conjPoissonConv y f x|) volume := by
        have h := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ)⁻¹)).comp_aestronglyMeasurable
          hQ2m_int.aestronglyMeasurable.norm
        refine h.congr (ae_of_all _ fun x => ?_)
        dsimp only [Function.comp_apply]
        rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
      exact (hP_sm.pow k).mul (hQ_sm.pow (2 * m - k))
    have hint : Integrable (fun x : ℝ => |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) := by
      refine (hP2m_int.add hQ2m_int).mono' hsm (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases le_total |poissonConv y f x| |conjPoissonConv y f x| with h | h
      · calc |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)
            ≤ |conjPoissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k) := by gcongr
          _ = |conjPoissonConv y f x| ^ (2 * m) := by rw [← pow_add, Nat.add_sub_of_le hk.2]
          _ = (conjPoissonConv y f x) ^ (2 * m) := hev.pow_abs _
          _ ≤ (poissonConv y f x) ^ (2 * m) + (conjPoissonConv y f x) ^ (2 * m) :=
              le_add_of_nonneg_left (hev.pow_nonneg _)
      · calc |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)
            ≤ |poissonConv y f x| ^ k * |poissonConv y f x| ^ (2 * m - k) := by gcongr
          _ = |poissonConv y f x| ^ (2 * m) := by rw [← pow_add, Nat.add_sub_of_le hk.2]
          _ = (poissonConv y f x) ^ (2 * m) := hev.pow_abs _
          _ ≤ (poissonConv y f x) ^ (2 * m) + (conjPoissonConv y f x) ^ (2 * m) :=
              le_add_of_nonneg_right (hev.pow_nonneg _)
    refine ⟨hint, ?_⟩
    by_cases hk2m : k = 2 * m
    · subst hk2m
      simp only [Nat.sub_self, pow_zero, mul_one]
      rw [hA_pow]
      refine le_of_eq (integral_congr_ae (ae_of_all _ fun x => hev.pow_abs _))
    · have hk_lt : k < 2 * m := lt_of_le_of_ne hk.2 hk2m
      have hp_val : (1 : ℝ) < ((2 * m : ℕ) : ℝ) / (k : ℝ) := by
        rw [one_lt_div (Nat.cast_pos.mpr (by omega))]; exact Nat.cast_lt.mpr hk_lt
      have hpq : (((2 * m : ℕ) : ℝ) / (k : ℝ)).HolderConjugate (((2 * m : ℕ) : ℝ) / ((2 * m - k : ℕ) : ℝ)) := by
        refine Real.holderConjugate_iff.mpr ⟨hp_val, ?_⟩
        have h1 : (k : ℝ) + ((2 * m - k : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hk.2
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmk_ne : ((2 * m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_pos.ne', hk_ne, hmk_ne]; linarith
      have hP_sm_k : AEMeasurable (fun x : ℝ => ENNReal.ofReal (|poissonConv y f x| ^ k)) volume := by
        have hP_sm : AEStronglyMeasurable (fun x => |poissonConv y f x|) volume := by
          have h := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ)⁻¹)).comp_aestronglyMeasurable
            hP2m_int.aestronglyMeasurable.norm
          refine h.congr (ae_of_all _ fun x => ?_)
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
        exact ENNReal.measurable_ofReal.comp_aemeasurable (hP_sm.pow k).aemeasurable
      have hQ_sm_k : AEMeasurable (fun x : ℝ => ENNReal.ofReal (|conjPoissonConv y f x| ^ (2 * m - k))) volume := by
        have hQ_sm : AEStronglyMeasurable (fun x => |conjPoissonConv y f x|) volume := by
          have h := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ)⁻¹)).comp_aestronglyMeasurable
            hQ2m_int.aestronglyMeasurable.norm
          refine h.congr (ae_of_all _ fun x => ?_)
          dsimp only [Function.comp_apply]
          rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
        exact ENNReal.measurable_ofReal.comp_aemeasurable (hQ_sm.pow (2 * m - k)).aemeasurable
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hP_sm_k hQ_sm_k
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => by positivity)]
      have hlhs_eq : (∫⁻ x : ℝ, ENNReal.ofReal (|poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k))) =
          ∫⁻ x : ℝ, ENNReal.ofReal (|poissonConv y f x| ^ k) *
            ENNReal.ofReal (|conjPoissonConv y f x| ^ (2 * m - k)) :=
        lintegral_congr fun x => ENNReal.ofReal_mul (by positivity)
      rw [hlhs_eq]
      refine hhold.trans ?_
      have hL1 : (∫⁻ x : ℝ, (ENNReal.ofReal (|poissonConv y f x| ^ k)) ^
            (((2 * m : ℕ) : ℝ) / (k : ℝ))) ^ (1 / (((2 * m : ℕ) : ℝ) / (k : ℝ))) =
          ENNReal.ofReal (A ^ k) := by
        have hinner : ∀ x : ℝ,
            (ENNReal.ofReal (|poissonConv y f x| ^ k)) ^ (((2 * m : ℕ) : ℝ) / (k : ℝ)) =
            ENNReal.ofReal ((poissonConv y f x) ^ (2 * m)) := by
          intro x
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast, hev.pow_abs]
        simp_rw [hinner]
        rw [← ofReal_integral_eq_lintegral_ofReal hP2m_int (ae_of_all _ fun _ => hev.pow_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg hP_nn (by positivity)]
        congr 1
        dsimp [A]
        rw [one_div_div, ← Real.rpow_natCast, ← Real.rpow_mul hP_nn, inv_mul_eq_div]
      have hL2 : (∫⁻ x : ℝ, (ENNReal.ofReal (|conjPoissonConv y f x| ^ (2 * m - k))) ^
            (((2 * m : ℕ) : ℝ) / ((2 * m - k : ℕ) : ℝ))) ^ (1 / (((2 * m : ℕ) : ℝ) / ((2 * m - k : ℕ) : ℝ))) =
          ENNReal.ofReal (B ^ (2 * m - k)) := by
        have hinner : ∀ x : ℝ,
            (ENNReal.ofReal (|conjPoissonConv y f x| ^ (2 * m - k))) ^
              (((2 * m : ℕ) : ℝ) / ((2 * m - k : ℕ) : ℝ)) =
            ENNReal.ofReal ((conjPoissonConv y f x) ^ (2 * m)) := by
          intro x
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_natCast, hev.pow_abs]
        simp_rw [hinner]
        rw [← ofReal_integral_eq_lintegral_ofReal hQ2m_int (ae_of_all _ fun _ => hev.pow_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg hQ_nn (by positivity)]
        congr 1
        dsimp [B]
        rw [one_div_div, ← Real.rpow_natCast, ← Real.rpow_mul hQ_nn, inv_mul_eq_div]
      rw [hL1, hL2, ENNReal.ofReal_mul (by positivity)]
  have hZre_int : Integrable (fun x : ℝ =>
      (-1 : ℝ) ^ m * (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)).re) := by
    have hsum_int : Integrable (fun x : ℝ => ∑ k ∈ Finset.Icc 1 (2 * m),
        ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) := by
      refine integrable_finset_sum _ fun k hk => ?_
      have h := (hterm_le k hk).1.const_mul ((2 * m).choose k : ℝ)
      exact h.congr (ae_of_all _ fun _ => by ring)
    have hsm : AEStronglyMeasurable (fun x : ℝ =>
        (-1 : ℝ) ^ m * (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)).re) volume := by
      have hP_sm : AEStronglyMeasurable (poissonConv y f) volume := by
        have hker : StronglyMeasurable (Function.uncurry fun (x t : ℝ) =>
            (y / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * hf1.aestronglyMeasurable.mk f t) := by
          refine StronglyMeasurable.mul ?_ (hf1.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
          exact (continuous_const.div (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
            (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).stronglyMeasurable
        refine (hker.integral_prod_right (ν := volume)).aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
        exact integral_congr_ae (hf1.aestronglyMeasurable.ae_eq_mk.symm.mono fun t ht => by dsimp only; rw [ht])
      have hQ_sm : AEStronglyMeasurable (conjPoissonConv y f) volume := by
        have hker : StronglyMeasurable (Function.uncurry fun (x t : ℝ) =>
            ((x - t) / (Real.pi * ((x - t) ^ 2 + y ^ 2))) * hf1.aestronglyMeasurable.mk f t) := by
          refine StronglyMeasurable.mul ?_ (hf1.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd)
          exact ((continuous_fst.sub continuous_snd).div
            (continuous_const.mul (((continuous_fst.sub continuous_snd).pow 2).add continuous_const))
            (fun p => pi_mul_sq_add_sq_ne_zero hy (p.1 - p.2))).stronglyMeasurable
        refine (hker.integral_prod_right (ν := volume)).aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
        exact integral_congr_ae (hf1.aestronglyMeasurable.ae_eq_mk.symm.mono fun t ht => by dsimp only; rw [ht])
      exact (Complex.continuous_re.comp_aestronglyMeasurable
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable hP_sm).sub
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable hQ_sm).const_mul Complex.I)).pow (2 * m))).const_mul _
    refine ((hP2m_int.add hQ2m_int).const_mul ((2 : ℝ) ^ (2 * m))).mono' hsm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |(((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)).re|
        ≤ ‖((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)‖ := Complex.abs_re_le_norm _
      _ ≤ (2 : ℝ) ^ (2 * m) * ((poissonConv y f x) ^ (2 * m) + (conjPoissonConv y f x) ^ (2 * m)) := by
          rw [norm_pow]
          have hnorm : ‖(poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)‖ ≤
              2 * max |poissonConv y f x| |conjPoissonConv y f x| := by
            calc _ ≤ ‖(poissonConv y f x : ℂ)‖ + ‖Complex.I * (conjPoissonConv y f x : ℂ)‖ := norm_sub_le _ _
              _ = |poissonConv y f x| + |conjPoissonConv y f x| := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 2 * max |poissonConv y f x| |conjPoissonConv y f x| := by
                  linarith [le_max_left |poissonConv y f x| |conjPoissonConv y f x|,
                    le_max_right |poissonConv y f x| |conjPoissonConv y f x|]
          calc _ ≤ (2 * max |poissonConv y f x| |conjPoissonConv y f x|) ^ (2 * m) :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm _
            _ = (2 : ℝ) ^ (2 * m) * (max |poissonConv y f x| |conjPoissonConv y f x|) ^ (2 * m) := by rw [mul_pow]
            _ ≤ (2 : ℝ) ^ (2 * m) * ((poissonConv y f x) ^ (2 * m) + (conjPoissonConv y f x) ^ (2 * m)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total |poissonConv y f x| |conjPoissonConv y f x| with h | h
                · rw [max_eq_right h, hev.pow_abs]; linarith [hev.pow_nonneg (poissonConv y f x)]
                · rw [max_eq_left h, hev.pow_abs]; linarith [hev.pow_nonneg (conjPoissonConv y f x)]
  have hsum_int : Integrable (fun x : ℝ => ∑ k ∈ Finset.Icc 1 (2 * m),
      ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) := by
    refine integrable_finset_sum _ fun k hk => ?_
    exact ((hterm_le k hk).1.const_mul ((2 * m).choose k : ℝ)).congr (ae_of_all _ fun _ => by ring)
  have hint_bd : B ^ (2 * m) ≤ ∑ k ∈ Finset.Icc 1 (2 * m), ((2 * m).choose k : ℝ) * A ^ k * B ^ (2 * m - k) := by
    rw [hB_pow]
    have h1 := integral_mono hQ2m_int (hZre_int.add hsum_int) hbin_pt
    have hadd_int : (∫ x : ℝ, (((-1 : ℝ) ^ m * (((poissonConv y f x : ℂ) - Complex.I * (conjPoissonConv y f x : ℂ)) ^ (2 * m)).re) +
        ∑ k ∈ Finset.Icc 1 (2 * m),
          ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k))) =
        ∑ k ∈ Finset.Icc 1 (2 * m),
          ∫ x : ℝ, ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k) := by
      rw [integral_add hZre_int hsum_int, integral_const_mul, hre_zero, mul_zero, zero_add,
        integral_finset_sum _ fun k hk => ((hterm_le k hk).1.const_mul ((2 * m).choose k : ℝ)).congr
          (ae_of_all _ fun _ => by ring)]
    have h1' : ∫ x : ℝ, (conjPoissonConv y f x) ^ (2 * m) ≤
        ∑ k ∈ Finset.Icc 1 (2 * m),
          ∫ x : ℝ, ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k) :=
      h1.trans (le_of_eq hadd_int)
    refine h1'.trans (Finset.sum_le_sum fun k hk => ?_)
    have hrew : (fun x : ℝ => ((2 * m).choose k : ℝ) * |poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) =
        fun x => ((2 * m).choose k : ℝ) * (|poissonConv y f x| ^ k * |conjPoissonConv y f x| ^ (2 * m - k)) := by
      ext x; ring
    rw [hrew, integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hterm_le k hk).2 (Nat.cast_nonneg _)
  have h2B : 2 * B ^ (2 * m) ≤ (A + B) ^ (2 * m) := by
    have hbin_AB : (A + B) ^ (2 * m) = B ^ (2 * m) +
        ∑ k ∈ Finset.Icc 1 (2 * m), ((2 * m).choose k : ℝ) * A ^ k * B ^ (2 * m - k) := by
      rw [add_pow, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp
      · refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; ring
    linarith
  have hB_le_A : B ≤ ((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹ * A :=
    riesz_even_alg hm hA_nn hB_nn h2B
  have hB2m_le : B ^ (2 * m) ≤ (((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m) * A ^ (2 * m) := by
    calc B ^ (2 * m) ≤ (((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹ * A) ^ (2 * m) :=
          pow_le_pow_left₀ hB_nn hB_le_A _
      _ = (((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m) * A ^ (2 * m) := mul_pow _ _ _
  have hQ_lint : (∫⁻ x : ℝ, (ENNReal.ofReal |conjPoissonConv y f x|) ^ ((2 * m : ℕ) : ℝ)) =
      ENNReal.ofReal (B ^ (2 * m)) := by
    rw [hB_pow, ofReal_integral_eq_lintegral_ofReal hQ2m_int (ae_of_all _ fun _ => hev.pow_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), hev.pow_abs]
  have hP_lint : (∫⁻ x : ℝ, (ENNReal.ofReal |poissonConv y f x|) ^ ((2 * m : ℕ) : ℝ)) =
      ENNReal.ofReal (A ^ (2 * m)) := by
    rw [hA_pow, ofReal_integral_eq_lintegral_ofReal hP2m_int (ae_of_all _ fun _ => hev.pow_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), hev.pow_abs]
  have hC_nn : 0 ≤ (((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m) := by
    have : 1 < (2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) := Real.one_lt_rpow one_lt_two (inv_pos.mpr hk_pos)
    exact pow_nonneg (inv_nonneg.mpr (by linarith)) _
  calc (∫⁻ x : ℝ, (ENNReal.ofReal |conjPoissonConv y f x|) ^ ((2 * m : ℕ) : ℝ))
      = ENNReal.ofReal (B ^ (2 * m)) := hQ_lint
    _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m) * A ^ (2 * m)) :=
        ENNReal.ofReal_le_ofReal hB2m_le
    _ = ENNReal.ofReal ((((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m)) * ENNReal.ofReal (A ^ (2 * m)) :=
        ENNReal.ofReal_mul hC_nn
    _ = ENNReal.ofReal ((((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m)) *
          ∫⁻ x : ℝ, (ENNReal.ofReal |poissonConv y f x|) ^ ((2 * m : ℕ) : ℝ) := by rw [hP_lint]
    _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m)) *
          ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ ((2 * m : ℕ) : ℝ) :=
        mul_le_mul_right (poissonConv_Lp_le hy (by exact_mod_cast (by omega : 1 ≤ 2 * m)) hf2m) _

/-- Pointwise comparison between truncated Hilbert transform and conjugate Poisson convolution. -/
lemma hilbert1D_real_sub_conjPoisson_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    |(Real.pi)⁻¹ * (∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)) - conjPoissonConv ε f x| ≤
      poissonConv ε (fun t => |f t|) x := by
  have hQ_int : Integrable (fun t : ℝ => ((x - t) / (Real.pi * ((x - t) ^ 2 + ε ^ 2))) * f t) := by
    refine (hf.norm.const_mul (1 / (Real.pi * ε))).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact (((continuous_const.sub continuous_id).div
        (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).add continuous_const))
        (fun t => mul_ne_zero Real.pi_ne_zero (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne')).aestronglyMeasurable).mul
        hf.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.pi * ((x - t) ^ 2 + ε ^ 2))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hsq : |x - t| * ε ≤ (x - t) ^ 2 + ε ^ 2 := by
        nlinarith [sq_nonneg (|x - t| - ε), sq_abs (x - t)]
      nlinarith [Real.pi_pos]
  have hS_m : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hH_int : Integrable (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => (Real.pi)⁻¹ * (f t / (x - t)))) := by
    refine (hf.norm.const_mul ((Real.pi * ε)⁻¹)).mono' ?_ (ae_of_all _ fun t => ?_)
    · refine AEStronglyMeasurable.indicator ?_ hS_m
      exact (hf.aestronglyMeasurable.mul (measurable_const.sub measurable_id).inv.aestronglyMeasurable).const_mul _
    · by_cases ht : ε ≤ |x - t|
      · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht),
          Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos Real.pi_pos, abs_div]
        rw [mul_inv, mul_assoc, div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hε ht) (abs_nonneg _)
      · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
        positivity
  have hP_int : Integrable (fun t : ℝ => (ε / (Real.pi * ((x - t) ^ 2 + ε ^ 2))) * |f t|) := by
    refine (hf.norm.const_mul (ε / (Real.pi * ε ^ 2))).mono' ?_ (ae_of_all _ fun t => ?_)
    · exact ((continuous_const.div (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).add continuous_const))
        (fun t => pi_mul_sq_add_sq_ne_zero hε (x - t))).aestronglyMeasurable).mul
        hf.norm.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact div_le_div_of_nonneg_left hε.le (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) Real.pi_pos.le)
  have hrew : (Real.pi)⁻¹ * (∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)) - conjPoissonConv ε f x =
      ∫ t : ℝ, (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => (Real.pi)⁻¹ * (f t / (x - t))) t -
        ((x - t) / (Real.pi * ((x - t) ^ 2 + ε ^ 2))) * f t) := by
    unfold conjPoissonConv
    rw [← integral_indicator hS_m, ← integral_const_mul]
    have hind_eq : (fun t : ℝ => (Real.pi)⁻¹ * Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f t / (x - t)) t) =
        Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => (Real.pi)⁻¹ * (f t / (x - t))) := by
      ext t; by_cases ht : ε ≤ |x - t| <;> simp [ht]
    rw [hind_eq, integral_sub hH_int hQ_int]
  rw [hrew]
  calc |∫ t : ℝ, (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => (Real.pi)⁻¹ * (f t / (x - t))) t -
          ((x - t) / (Real.pi * ((x - t) ^ 2 + ε ^ 2))) * f t)|
      = ‖∫ t : ℝ, (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => (Real.pi)⁻¹ * (f t / (x - t))) t -
          ((x - t) / (Real.pi * ((x - t) ^ 2 + ε ^ 2))) * f t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t : ℝ, ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => (Real.pi)⁻¹ * (f t / (x - t))) t -
          ((x - t) / (Real.pi * ((x - t) ^ 2 + ε ^ 2))) * f t‖ := norm_integral_le_integral_norm _
    _ ≤ poissonConv ε (fun t => |f t|) x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hP_int (ae_of_all _ fun t => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        by_cases ht : ε ≤ |x - t|
        · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht)]
          have hne : x - t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
          have hden : (x - t) ^ 2 + ε ^ 2 ≠ 0 := by positivity
          have halg : (Real.pi)⁻¹ * (f t / (x - t)) - (x - t) / (Real.pi * ((x - t) ^ 2 + ε ^ 2)) * f t =
              (ε ^ 2 / (Real.pi * (x - t) * ((x - t) ^ 2 + ε ^ 2))) * f t := by
            field_simp [Real.pi_ne_zero, hne, hden]; ring
          rw [halg, abs_mul, abs_div, abs_of_nonneg (sq_nonneg ε), abs_mul, abs_mul,
            abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < (x - t) ^ 2 + ε ^ 2)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hε2 : ε ^ 2 ≤ ε * |x - t| := by rw [sq]; exact mul_le_mul_of_nonneg_left ht hε.le
          have hpos_d : 0 < Real.pi * ((x - t) ^ 2 + ε ^ 2) := by positivity
          calc ε ^ 2 * (Real.pi * ((x - t) ^ 2 + ε ^ 2))
              ≤ (ε * |x - t|) * (Real.pi * ((x - t) ^ 2 + ε ^ 2)) := mul_le_mul_of_nonneg_right hε2 hpos_d.le
            _ = ε * (Real.pi * |x - t| * ((x - t) ^ 2 + ε ^ 2)) := by ring
        · simp only [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht),
            zero_sub, abs_neg, abs_mul, abs_div, abs_of_pos (by positivity : 0 < Real.pi * ((x - t) ^ 2 + ε ^ 2))]
          have hlt : |x - t| < ε := not_le.mp ht
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hlt.le (by positivity)) (abs_nonneg _)

/-! ### Stage 2C: Completing the Uniform 1D L^p Bound for hilbert1D (all 1 < p < ∞) -/

lemma lintegral_inv_abs_rpow_outside {ε q : ℝ} (hε : 0 < ε) (hq : 1 < q) (x : ℝ) :
    (∫⁻ t in {t : ℝ | ε ≤ |x - t|}, (ENNReal.ofReal |x - t|⁻¹) ^ q) < ⊤ := by
  have hS_eq : {t : ℝ | ε ≤ |x - t|} = Set.Iic (x - ε) ∪ Set.Ici (x + ε) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · left; linarith
      · right; linarith
  rw [hS_eq]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have hint : IntegrableOn (fun u : ℝ => u ^ (-q)) (Set.Ioi ε) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hε
    have hcomp : IntegrableOn (fun t : ℝ => (x - t) ^ (-q)) (Set.Iio (x - ε)) volume := by
      have hmp : MeasurePreserving (fun t : ℝ => x - t) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hpre : (fun t : ℝ => x - t) ⁻¹' Set.Ioi ε = Set.Iio (x - ε) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.subLeft x).measurableEmbedding).mpr hint
    have hfin := hcomp.2
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at hfin
    refine lt_of_eq_of_lt ?_ hfin
    refine setLIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    have hpos : 0 < x - t := by linarith [Set.mem_Iic.mp ht]
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      abs_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
  · have hint : IntegrableOn (fun u : ℝ => u ^ (-q)) (Set.Ioi ε) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hε
    have hcomp : IntegrableOn (fun t : ℝ => (t - x) ^ (-q)) (Set.Ioi (x + ε)) volume := by
      have hmp : MeasurePreserving (fun t : ℝ => t + (-x)) volume volume :=
        measurePreserving_add_right volume (-x)
      have hpre : (fun t : ℝ => t + (-x)) ⁻¹' Set.Ioi ε = Set.Ioi (x + ε) := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
      have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addRight (-x)).measurableEmbedding).mpr hint
      rw [hpre] at h1
      exact h1.congr_fun (fun t _ => by simp [sub_eq_add_neg]) measurableSet_Ioi
    have hfin := hcomp.2
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici] at hfin
    refine lt_of_eq_of_lt ?_ hfin
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    have hpos : 0 < t - x := by linarith [Set.mem_Ici.mp ht]
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      abs_sub_comm, abs_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
      Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]

lemma memLp_inv_sub_outside {ε q : ℝ} (hε : 0 < ε) (hq : 1 < q) (x : ℝ) :
    MemLp (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t : ℝ => (((x - t : ℝ) : ℂ))⁻¹))
      (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hS_m : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hsm : StronglyMeasurable (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t : ℝ => (((x - t : ℝ) : ℂ))⁻¹)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).measurable.inv.stronglyMeasurable.indicator hS_m
  refine ⟨hsm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have heq : (∫⁻ t : ℝ, ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t : ℝ => (((x - t : ℝ) : ℂ))⁻¹) t‖ₑ ^ q) =
      ∫⁻ t in {t : ℝ | ε ≤ |x - t|}, (ENNReal.ofReal |x - t|⁻¹) ^ q := by
    rw [← lintegral_indicator hS_m]
    refine lintegral_congr fun t => ?_
    by_cases ht : ε ≤ |x - t|
    · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), ← ofReal_norm,
        norm_inv, Complex.norm_real, Real.norm_eq_abs]
    · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht),
        ENNReal.zero_rpow_of_pos hq0]
  rw [heq]
  exact lintegral_inv_abs_rpow_outside hε hq x

lemma hilbert1D_integrable {ε p : ℝ} (hε : 0 < ε) (hp : 1 < p)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ) :
    Integrable (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t : ℝ => f t / ((x - t : ℝ) : ℂ))) := by
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by
    dsimp [q]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    have hr : p.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      dsimp [q]; field_simp [(sub_pos.mpr hp).ne']; ring
    exact ENNReal.holderConjugate_iff.mpr (by
      rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos (by linarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hr.inv_add_inv_eq_one, ENNReal.ofReal_one])
  have hker := memLp_inv_sub_outside hε hq x
  have hmul : Integrable (fun t : ℝ => f t * Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t : ℝ => (((x - t : ℝ) : ℂ))⁻¹) t) :=
    hf.integrable_mul hker (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
  refine hmul.congr (ae_of_all _ fun t => ?_)
  by_cases ht : ε ≤ |x - t|
  · simp [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), div_eq_mul_inv]
  · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]

lemma hilbert1D_aestronglyMeasurable {ε : ℝ} {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (hilbert1D ε f) volume := by
  let f' : ℝ → ℂ := hf.mk f
  have hf'_sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hf.ae_eq_mk
  have hS_m : MeasurableSet {p : ℝ × ℝ | ε ≤ |p.1 - p.2|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
  have hker_sm : StronglyMeasurable (Function.uncurry fun (x t : ℝ) =>
      Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f' t / ((x - t : ℝ) : ℂ)) t) := by
    have heq : (Function.uncurry fun (x t : ℝ) =>
        Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f' t / ((x - t : ℝ) : ℂ)) t) =
        Set.indicator {p : ℝ × ℝ | ε ≤ |p.1 - p.2|} (fun p => f' p.2 / ((p.1 - p.2 : ℝ) : ℂ)) := by
      ext ⟨x, t⟩; by_cases h : ε ≤ |x - t| <;> simp [h]
    rw [heq]
    refine StronglyMeasurable.indicator ?_ hS_m
    exact (hf'_sm.comp_measurable measurable_snd).mul
      ((Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd)).measurable.inv.stronglyMeasurable)
  refine (hker_sm.integral_prod_right (ν := volume)).aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
  dsimp only
  unfold hilbert1D
  have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  rw [← integral_indicator hSx]
  exact integral_congr_ae (hff'.symm.mono fun t ht => by
    by_cases h : ε ≤ |x - t| <;> simp [h, ht])

lemma hilbert1D_add {ε p : ℝ} (hε : 0 < ε) (hp : 1 < p)
    {f g : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal p) volume) (x : ℝ) :
    hilbert1D ε (f + g) x = hilbert1D ε f x + hilbert1D ε g x := by
  unfold hilbert1D
  have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  rw [← integral_indicator hSx, ← integral_indicator hSx, ← integral_indicator hSx,
    ← integral_add (hilbert1D_integrable hε hp hf x) (hilbert1D_integrable hε hp hg x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : ε ≤ |x - t|
  · simp [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), add_div]
  · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]

/-- Uniform L^(2m) bound for 1D truncated Hilbert transform on L^1 ∩ L^(2m) (real-valued). -/
lemma hilbert1D_real_L2m_bound_L1 {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} (hf1 : Integrable f) (hf2m : MemLp f (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) volume) :
    (∫⁻ x : ℝ, (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)|) ^ ((2 * m : ℕ) : ℝ)) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ (2 * m) * ((((2 : ℝ) ^ (((2 * m : ℕ) : ℝ)⁻¹) - 1)⁻¹) ^ (2 * m) + 1)) *
        ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ ((2 * m : ℕ) : ℝ) := by
  set k : ℕ := 2 * m
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ x : ℝ,
      (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)|) ^ (k : ℝ) ≤
      ENNReal.ofReal ((2 * Real.pi) ^ k) *
        ((ENNReal.ofReal |conjPoissonConv ε f x|) ^ (k : ℝ) +
         (ENNReal.ofReal |poissonConv ε (fun t => |f t|) x|) ^ (k : ℝ)) := by
    intro x
    have hdiff := hilbert1D_real_sub_conjPoisson_le hε hf1 x
    have hP_nn : 0 ≤ poissonConv ε (fun t => |f t|) x := integral_nonneg fun _ => by positivity
    have hle1 : |∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)| ≤
        Real.pi * (|conjPoissonConv ε f x| + |poissonConv ε (fun t => |f t|) x|) := by
      have htri : |(Real.pi)⁻¹ * (∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t))| ≤
          |conjPoissonConv ε f x| + |poissonConv ε (fun t => |f t|) x| := by
        rw [abs_of_nonneg hP_nn]
        have := abs_sub_abs_le_abs_sub ((Real.pi)⁻¹ * (∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)))
          (conjPoissonConv ε f x)
        linarith
      rw [abs_mul, abs_inv, abs_of_pos Real.pi_pos, inv_mul_eq_div, div_le_iff₀' Real.pi_pos] at htri
      exact htri
    have hsum_pow : (|conjPoissonConv ε f x| + |poissonConv ε (fun t => |f t|) x|) ^ k ≤
        (2 : ℝ) ^ k * (|conjPoissonConv ε f x| ^ k + |poissonConv ε (fun t => |f t|) x| ^ k) := by
      have hmax : |conjPoissonConv ε f x| + |poissonConv ε (fun t => |f t|) x| ≤
          2 * max |conjPoissonConv ε f x| |poissonConv ε (fun t => |f t|) x| := by
        linarith [le_max_left |conjPoissonConv ε f x| |poissonConv ε (fun t => |f t|) x|,
          le_max_right |conjPoissonConv ε f x| |poissonConv ε (fun t => |f t|) x|]
      calc _ ≤ (2 * max |conjPoissonConv ε f x| |poissonConv ε (fun t => |f t|) x|) ^ k :=
            pow_le_pow_left₀ (by positivity) hmax k
        _ = (2 : ℝ) ^ k * (max |conjPoissonConv ε f x| |poissonConv ε (fun t => |f t|) x|) ^ k := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ k * (|conjPoissonConv ε f x| ^ k + |poissonConv ε (fun t => |f t|) x| ^ k) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rcases le_total |conjPoissonConv ε f x| |poissonConv ε (fun t => |f t|) x| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (conjPoissonConv ε f x)) k]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg (poissonConv ε (fun t => |f t|) x)) k]
    have hpow_le : |∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)| ^ k ≤
        (2 * Real.pi) ^ k * (|conjPoissonConv ε f x| ^ k + |poissonConv ε (fun t => |f t|) x| ^ k) := by
      calc |∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)| ^ k
          ≤ (Real.pi * (|conjPoissonConv ε f x| + |poissonConv ε (fun t => |f t|) x|)) ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) hle1 k
        _ = Real.pi ^ k * (|conjPoissonConv ε f x| + |poissonConv ε (fun t => |f t|) x|) ^ k := mul_pow _ _ _
        _ ≤ Real.pi ^ k * ((2 : ℝ) ^ k * (|conjPoissonConv ε f x| ^ k + |poissonConv ε (fun t => |f t|) x| ^ k)) :=
            mul_le_mul_of_nonneg_left hsum_pow (by positivity)
        _ = (2 * Real.pi) ^ k * (|conjPoissonConv ε f x| ^ k + |poissonConv ε (fun t => |f t|) x| ^ k) := by
            rw [mul_pow]; ring
    simp only [ENNReal.rpow_natCast]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpow_le
  have hQ_m : AEMeasurable (fun x : ℝ => (ENNReal.ofReal |conjPoissonConv ε f x|) ^ (k : ℝ)) volume := by
    have hQ2m := (poissonConv_integrable_L2m hε hf1 hm).2
    have hsm := (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)).comp_aestronglyMeasurable
      hQ2m.aestronglyMeasurable.norm
    have heq : (fun x : ℝ => |conjPoissonConv ε f x|) =ᵐ[volume]
        fun x => ‖(conjPoissonConv ε f x) ^ k‖ ^ (k : ℝ)⁻¹ :=
      ae_of_all _ fun x => by
        dsimp only
        rw [Real.norm_eq_abs, abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
    exact (ENNReal.measurable_ofReal.comp_aemeasurable (hsm.aemeasurable.congr heq.symm)).pow_const (k : ℝ)
  have hQ_bd : (∫⁻ x : ℝ, (ENNReal.ofReal |conjPoissonConv ε f x|) ^ (k : ℝ)) ≤
      ENNReal.ofReal ((((2 : ℝ) ^ ((k : ℝ)⁻¹) - 1)⁻¹) ^ k) * ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ (k : ℝ) :=
    conjPoissonConv_L2m_bound hε hm hf1 hf2m
  have hP_bd : (∫⁻ x : ℝ, (ENNReal.ofReal |poissonConv ε (fun t => |f t|) x|) ^ (k : ℝ)) ≤
      ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ (k : ℝ) := by
    have h := poissonConv_Lp_le hε (by exact_mod_cast (by omega : 1 ≤ k)) hf2m.norm
    simpa only [Real.norm_eq_abs, abs_abs] using h
  have hC_nn : 0 ≤ (((2 : ℝ) ^ ((k : ℝ)⁻¹) - 1)⁻¹) ^ k := by
    have : 1 < (2 : ℝ) ^ ((k : ℝ)⁻¹) := Real.one_lt_rpow one_lt_two (inv_pos.mpr hk_pos)
    exact pow_nonneg (inv_nonneg.mpr (by linarith)) _
  calc (∫⁻ x : ℝ, (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, f t / (x - t)|) ^ (k : ℝ))
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((2 * Real.pi) ^ k) *
          ((ENNReal.ofReal |conjPoissonConv ε f x|) ^ (k : ℝ) +
           (ENNReal.ofReal |poissonConv ε (fun t => |f t|) x|) ^ (k : ℝ)) := lintegral_mono hpt
    _ = ENNReal.ofReal ((2 * Real.pi) ^ k) *
          ((∫⁻ x : ℝ, (ENNReal.ofReal |conjPoissonConv ε f x|) ^ (k : ℝ)) +
           (∫⁻ x : ℝ, (ENNReal.ofReal |poissonConv ε (fun t => |f t|) x|) ^ (k : ℝ))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hQ_m]
    _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ k) *
          (ENNReal.ofReal ((((2 : ℝ) ^ ((k : ℝ)⁻¹) - 1)⁻¹) ^ k) * (∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ (k : ℝ)) +
           1 * (∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ (k : ℝ))) := by
        gcongr
        simpa only [one_mul] using hP_bd
    _ = ENNReal.ofReal ((2 * Real.pi) ^ k * ((((2 : ℝ) ^ ((k : ℝ)⁻¹) - 1)⁻¹) ^ k + 1)) *
          ∫⁻ x : ℝ, (ENNReal.ofReal |f x|) ^ (k : ℝ) := by
        rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hC_nn zero_le_one,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Uniform L^(2m) bound for 1D truncated Hilbert transform on all of L^(2m)(ℝ, ℂ). -/
lemma hilbert1D_L2m_bound {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ (f : ℝ → ℂ), MemLp f (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) volume →
        (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ ((2 * m : ℕ) : ℝ)) ≤
          C * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ ((2 * m : ℕ) : ℝ) := by
  set k : ℕ := 2 * m
  have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  set C0 : ℝ := (2 * Real.pi) ^ k * ((((2 : ℝ) ^ ((k : ℝ)⁻¹) - 1)⁻¹) ^ k + 1)
  have hC0_nn : 0 ≤ C0 := by
    have : 1 < (2 : ℝ) ^ ((k : ℝ)⁻¹) := Real.one_lt_rpow one_lt_two (inv_pos.mpr hk_pos)
    exact mul_nonneg (by positivity) (add_nonneg (pow_nonneg (inv_nonneg.mpr (by linarith)) _) zero_le_one)
  refine ⟨ENNReal.ofReal (2 * (2 : ℝ) ^ k * C0), ENNReal.ofReal_lt_top, fun {ε} hε f hf => ?_⟩
  -- Step 1: prove for any g ∈ L^1 ∩ L^k (ℂ-valued) by splitting into Re and Im
  have hL1 : ∀ (g : ℝ → ℂ), Integrable g → MemLp g (ENNReal.ofReal (k : ℝ)) volume →
      (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ (k : ℝ)) ≤
        ENNReal.ofReal (2 * (2 : ℝ) ^ k * C0) * ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ (k : ℝ) := by
    intro g hg1 hgk
    let u : ℝ → ℝ := fun t => (g t).re
    let v : ℝ → ℝ := fun t => (g t).im
    have hu1 : Integrable u := Complex.reCLM.integrable_comp hg1
    have hv1 : Integrable v := Complex.imCLM.integrable_comp hg1
    have huk : MemLp u (ENNReal.ofReal (k : ℝ)) volume :=
      ⟨hu1.aestronglyMeasurable, (eLpNorm_mono_ae (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm (g t))).trans_lt hgk.2⟩
    have hvk : MemLp v (ENNReal.ofReal (k : ℝ)) volume :=
      ⟨hv1.aestronglyMeasurable, (eLpNorm_mono_ae (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm (g t))).trans_lt hgk.2⟩
    have hsplit : ∀ x : ℝ,
        hilbert1D ε g x =
          ((∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t) : ℝ) : ℂ) +
            Complex.I * ((∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t) : ℝ) : ℂ) := by
      intro x
      unfold hilbert1D
      have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
        measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      have hint_g : IntegrableOn (fun t : ℝ => g t / ((x - t : ℝ) : ℂ)) {t : ℝ | ε ≤ |x - t|} volume :=
        (integrable_indicator_iff hSx).mp (hilbert1D_integrable hε hk_gt hgk x)
      have hre_g : (∫ t in {t : ℝ | ε ≤ |x - t|}, g t / ((x - t : ℝ) : ℂ)).re =
          ∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t) := by
        have h := (Complex.reCLM.integral_comp_comm hint_g).symm
        change _ = ∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)
        rw [show (∫ t in {t : ℝ | ε ≤ |x - t|}, g t / ((x - t : ℝ) : ℂ)).re =
            Complex.reCLM (∫ t in {t : ℝ | ε ≤ |x - t|}, g t / ((x - t : ℝ) : ℂ)) from rfl, h]
        refine setIntegral_congr_fun hSx fun t _ => ?_
        exact Complex.div_ofReal_re (g t) (x - t)
      have him_g : (∫ t in {t : ℝ | ε ≤ |x - t|}, g t / ((x - t : ℝ) : ℂ)).im =
          ∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t) := by
        have h := (Complex.imCLM.integral_comp_comm hint_g).symm
        rw [show (∫ t in {t : ℝ | ε ≤ |x - t|}, g t / ((x - t : ℝ) : ℂ)).im =
            Complex.imCLM (∫ t in {t : ℝ | ε ≤ |x - t|}, g t / ((x - t : ℝ) : ℂ)) from rfl, h]
        refine setIntegral_congr_fun hSx fun t _ => ?_
        exact Complex.div_ofReal_im (g t) (x - t)
      rw [← hre_g, ← him_g, mul_comm Complex.I, Complex.re_add_im]
    have hpt : ∀ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ (k : ℝ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ k) *
          ((ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)|) ^ (k : ℝ) +
           (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t)|) ^ (k : ℝ)) := by
      intro x
      set a := |∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)|
      set b := |∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t)|
      have hnorm : ‖hilbert1D ε g x‖ ≤ a + b := by
        rw [hsplit x]
        calc _ ≤ ‖((∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t) : ℝ) : ℂ)‖ +
              ‖Complex.I * ((∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t) : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = a + b := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
      have hpow : ‖hilbert1D ε g x‖ ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
        have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
        calc ‖hilbert1D ε g x‖ ^ k ≤ (2 * max a b) ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hmax) k
          _ = (2 : ℝ) ^ k * (max a b) ^ k := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total a b with h | h
              · rw [max_eq_right h]; linarith [pow_nonneg (show 0 ≤ a from abs_nonneg _) k]
              · rw [max_eq_left h]; linarith [pow_nonneg (show 0 ≤ b from abs_nonneg _) k]
      simp only [ENNReal.rpow_natCast]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hpow
    have hu_m : AEMeasurable (fun x : ℝ =>
        (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)|) ^ (k : ℝ)) volume := by
      have h1 := hilbert1D_aestronglyMeasurable (ε := ε) (f := fun t => (u t : ℂ))
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hu1.aestronglyMeasurable)
      have heq : (fun x : ℝ => ‖hilbert1D ε (fun t => (u t : ℂ)) x‖) =
          fun x => |∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)| := by
        ext x
        unfold hilbert1D
        have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
          measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
        have hint_u : IntegrableOn (fun t : ℝ => u t / (x - t)) {t : ℝ | ε ≤ |x - t|} volume := by
          have h := (integrable_indicator_iff hSx).mp (hilbert1D_integrable hε hk_gt
            ⟨Complex.continuous_ofReal.comp_aestronglyMeasurable hu1.aestronglyMeasurable,
              (eLpNorm_mono_ae (ae_of_all _ fun t => by rw [Complex.norm_real])).trans_lt huk.2⟩ x)
          have hre := Complex.reCLM.integrable_comp h
          refine hre.congr (ae_of_all _ fun t => ?_)
          exact Complex.div_ofReal_re (u t : ℂ) (x - t)
        have hc := Complex.ofRealCLM.integral_comp_comm hint_u
        have heq_i : (∫ t in {t : ℝ | ε ≤ |x - t|}, (u t : ℂ) / ((x - t : ℝ) : ℂ)) =
            ((∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t) : ℝ) : ℂ) := by
          simpa [Complex.ofReal_div] using hc
        rw [heq_i, Complex.norm_real, Real.norm_eq_abs]
      exact (ENNReal.measurable_ofReal.comp_aemeasurable
        (heq ▸ h1.norm.aemeasurable)).pow_const (k : ℝ)
    have hu_le : (∫⁻ x : ℝ, (ENNReal.ofReal |u x|) ^ (k : ℝ)) ≤
        ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ (k : ℝ) :=
      lintegral_mono fun x => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm (g x))) hk_pos.le
    have hv_le : (∫⁻ x : ℝ, (ENNReal.ofReal |v x|) ^ (k : ℝ)) ≤
        ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ (k : ℝ) :=
      lintegral_mono fun x => ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm (g x))) hk_pos.le
    calc (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ (k : ℝ))
        ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((2 : ℝ) ^ k) *
            ((ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)|) ^ (k : ℝ) +
             (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t)|) ^ (k : ℝ)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ k) *
            ((∫⁻ x : ℝ, (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, u t / (x - t)|) ^ (k : ℝ)) +
             (∫⁻ x : ℝ, (ENNReal.ofReal |∫ t in {t : ℝ | ε ≤ |x - t|}, v t / (x - t)|) ^ (k : ℝ))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hu_m]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k) *
            (ENNReal.ofReal C0 * (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ (k : ℝ)) +
             ENNReal.ofReal C0 * (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ (k : ℝ))) := by
          gcongr
          · exact (hilbert1D_real_L2m_bound_L1 hε hm hu1 huk).trans (mul_le_mul_right hu_le _)
          · exact (hilbert1D_real_L2m_bound_L1 hε hm hv1 hvk).trans (mul_le_mul_right hv_le _)
      _ = ENNReal.ofReal (2 * (2 : ℝ) ^ k * C0) * ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ (k : ℝ) := by
          rw [← two_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  -- Step 2: extend from L^1 ∩ L^k to all f ∈ L^k via truncation f_n = 1_{[-n, n]} f + DCT + Fatou
  let fn : ℕ → ℝ → ℂ := fun n => Set.indicator (Set.Icc (-(n : ℝ)) (n : ℝ)) f
  have hfn_mem : ∀ n : ℕ, MemLp (fn n) (ENNReal.ofReal (k : ℝ)) volume := fun n =>
    hf.indicator measurableSet_Icc
  have hfn_int : ∀ n : ℕ, Integrable (fn n) := by
    intro n
    have hmem1 : MemLp (fn n) 1 volume := by
      have hle_fin : volume (Set.Icc (-(n : ℝ)) (n : ℝ)) < ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have h1 : MemLp (fn n) (ENNReal.ofReal (k : ℝ)) (volume.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) :=
        (hfn_mem n).restrict _
      haveI : IsFiniteMeasure (volume.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) :=
        ⟨by simpa using hle_fin⟩
      have h2 : MemLp (fn n) 1 (volume.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) :=
        h1.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hk_gt.le)
      have h2_int : IntegrableOn (fn n) (Set.Icc (-(n : ℝ)) (n : ℝ)) volume := memLp_one_iff_integrable.mp h2
      have heq : Set.indicator (Set.Icc (-(n : ℝ)) (n : ℝ)) (fn n) = fn n := by
        ext t; by_cases h : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ) <;> simp [fn, h]
      exact memLp_one_iff_integrable.mpr (heq ▸ (integrable_indicator_iff measurableSet_Icc).mpr h2_int)
    exact memLp_one_iff_integrable.mp hmem1
  have hconv : ∀ x : ℝ, Tendsto (fun n : ℕ => (ENNReal.ofReal ‖hilbert1D ε (fn n) x‖) ^ (k : ℝ))
      atTop (𝓝 ((ENNReal.ofReal ‖hilbert1D ε f x‖) ^ (k : ℝ))) := by
    intro x
    have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    have hdom := hilbert1D_integrable hε hk_gt hf x
    have htend : Tendsto (fun n : ℕ => hilbert1D ε (fn n) x) atTop (𝓝 (hilbert1D ε f x)) := by
      unfold hilbert1D
      simp_rw [← integral_indicator hSx]
      refine tendsto_integral_of_dominated_convergence (fun t => ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f t / ((x - t : ℝ) : ℂ)) t‖)
        (fun n => (hilbert1D_integrable hε hk_gt (hfn_mem n) x).aestronglyMeasurable) hdom.norm
        (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
      · by_cases ht : ε ≤ |x - t|
        · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), fn]
          by_cases hI : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
          · simp [hI]
          · simp [hI]; positivity
        · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt |t|
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hI : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
          have h1 : |t| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          rw [abs_lt] at h1
          exact ⟨h1.1.le, h1.2.le⟩
        by_cases ht : ε ≤ |x - t|
        · simp [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), fn, hI]
        · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
    exact ((ENNReal.continuous_rpow_const (y := (k : ℝ))).comp
      (ENNReal.continuous_ofReal.comp continuous_norm)).continuousAt.tendsto.comp htend
  have hfatou : (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ (k : ℝ)) ≤
      Filter.liminf (fun n : ℕ => ∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε (fn n) x‖) ^ (k : ℝ)) atTop := by
    have hlim_eq : (fun x : ℝ => (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ (k : ℝ)) =
        fun x => Filter.liminf (fun n : ℕ => (ENNReal.ofReal ‖hilbert1D ε (fn n) x‖) ^ (k : ℝ)) atTop :=
      funext fun x => (hconv x).liminf_eq.symm
    rw [hlim_eq]
    exact lintegral_liminf_le' fun n =>
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hilbert1D_aestronglyMeasurable (hfn_mem n).aestronglyMeasurable).norm.aemeasurable).pow_const (k : ℝ)
  refine hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((hL1 (fn n) (hfn_int n) (hfn_mem n)).trans (mul_le_mul_right (lintegral_mono fun x => ?_) _))
  by_cases hI : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
  · simp [fn, hI]
  · simp [fn, hI, ENNReal.zero_rpow_of_pos hk_pos]

/-- Uniform L^p bound for 1D truncated Hilbert transform for all p ≥ 2 (via Marcinkiewicz interpolation). -/
lemma hilbert1D_Lp_bound_ge_two {p : ℝ} (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ (f : ℝ → ℂ), MemLp f (ENNReal.ofReal p) volume →
        (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ p) ≤
          C * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨C, hC, hbd⟩ := hilbert1D_L2m_bound (m := 1) le_rfl
    exact ⟨C, hC, fun {ε} hε f hf => by simpa using hbd hε f (by simpa using hf)⟩
  · have hp_gt : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
    let m : ℕ := Nat.floor p + 1
    have hm : 1 ≤ m := by omega
    have hpm : p < ((2 * m : ℕ) : ℝ) := by
      have h1 : p < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one p
      have h2 : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by push_cast; linarith
      linarith
    obtain ⟨C2, hC2_lt, hbd2⟩ := hilbert1D_L2m_bound (m := 1) le_rfl
    obtain ⟨C2m, hC2m_lt, hbd2m⟩ := hilbert1D_L2m_bound (m := m) hm
    let C : ℝ≥0∞ :=
      ENNReal.ofReal (p * (2 : ℝ) ^ (2 : ℝ) / (p - 2)) * C2 +
      ENNReal.ofReal (p * (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) - p)) * C2m
    refine ⟨C, ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC2_lt,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC2m_lt⟩, fun {ε} hε f hf => ?_⟩
    -- Apply Marcinkiewicz interpolation between p0 = 2 and p1 = 2m
    -- Note: T(g)(x) = ofReal ‖hilbert1D ε g x‖ is subadditive on MemLp g p0 / p1,
    -- wait: marcinkiewicz_interp_strong only calls hT_sub on f = f1 + f2 where f1 ∈ L^2, f2 ∈ L^(2m)!
    -- Actually, hilbert1D_add holds when both f1, f2 are integrable against 1/|x-t| on {|x-t|≥ε}!
    -- Even better: for ANY g1, g2, if g1 ∈ L^2 and g2 ∈ L^(2m), both are integrable on {|x-t|≥ε}!
    -- Wait: marcinkiewicz_interp_strong currently expects hT_sub for ALL g1, g2. Let's check!
    have hsub_all : ∀ (g₁ g₂ : ℝ → ℂ),
        MemLp g₁ (ENNReal.ofReal 2) volume → MemLp g₂ (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) volume →
        ∀ x : ℝ, ENNReal.ofReal ‖hilbert1D ε (g₁ + g₂) x‖ ≤
          ENNReal.ofReal ‖hilbert1D ε g₁ x‖ + ENNReal.ofReal ‖hilbert1D ε g₂ x‖ := by
      intro g₁ g₂ hg₁ hg₂ x
      have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
        measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      have hi1 := hilbert1D_integrable hε (by norm_num : (1 : ℝ) < 2) hg₁ x
      have hi2 := hilbert1D_integrable hε (by linarith : (1 : ℝ) < ((2 * m : ℕ) : ℝ)) hg₂ x
      have hadd : hilbert1D ε (g₁ + g₂) x = hilbert1D ε g₁ x + hilbert1D ε g₂ x := by
        unfold hilbert1D
        rw [← integral_indicator hSx, ← integral_indicator hSx, ← integral_indicator hSx,
          ← integral_add hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        by_cases ht : ε ≤ |x - t|
        · simp [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), add_div]
        · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
      rw [hadd, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    exact marcinkiewicz_interp_strong (p₀ := 2) (p₁ := ((2 * m : ℕ) : ℝ)) (p := p)
      (by norm_num) hp_gt hpm
      (fun g hg => ENNReal.measurable_ofReal.comp_aemeasurable (hilbert1D_aestronglyMeasurable hg).norm.aemeasurable)
      hsub_all
      (fun g hg => by simpa using hbd2 hε g (by simpa using hg))
      (fun g hg => hbd2m hε g hg) hf

/-- Uniform L^p bound for 1D truncated Hilbert transform for ALL 1 < p < ∞ (duality for 1 < p < 2). -/
lemma hilbert1D_Lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ (f : ℝ → ℂ), MemLp f (ENNReal.ofReal p) volume →
        (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ p) ≤
          C * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
  by_cases hp2 : 2 ≤ p
  · exact hilbert1D_Lp_bound_ge_two hp2
  · push Not at hp2
    have hp_pos : 0 < p := by linarith
    let q : ℝ := p / (p - 1)
    have hq_ge2 : 2 ≤ q := by
      dsimp [q]; rw [le_div_iff₀ (sub_pos.mpr hp)]; linarith
    have hq_gt1 : 1 < q := by linarith
    have hq_pos : 0 < q := by linarith
    have hpq : p.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      dsimp [q]; field_simp [(sub_pos.mpr hp).ne']; ring
    obtain ⟨Cq, hCq_lt, hbd_q⟩ := hilbert1D_Lp_bound_ge_two hq_ge2
    refine ⟨Cq ^ (p / q), ENNReal.rpow_lt_top_of_nonneg (by positivity) hCq_lt.ne, fun {ε} hε f hf => ?_⟩
    -- Step 1: prove for any integrable f ∈ L^1 ∩ L^p by duality on [-R, R]
    have hL1 : ∀ (g : ℝ → ℂ), Integrable g → MemLp g (ENNReal.ofReal p) volume →
        (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p) ≤
          Cq ^ (p / q) * ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p := by
      intro g hg1 hgp
      -- For every R : ℕ, bound ∫_{-R}^R ‖H^ε g‖^p via dual test function
      have hR_bd : ∀ R : ℕ,
          (∫⁻ x in Set.Icc (-(R : ℝ)) (R : ℝ), (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p) ≤
            Cq ^ (p / q) * ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p := by
        intro R
        let I : Set ℝ := Set.Icc (-(R : ℝ)) (R : ℝ)
        -- Notice ‖hilbert1D ε g x‖ ≤ (1/ε) * ∫ ‖g‖ everywhere!
        have hH_bd : ∀ x : ℝ, ‖hilbert1D ε g x‖ ≤ ε⁻¹ * ∫ t : ℝ, ‖g t‖ := by
          intro x
          unfold hilbert1D
          have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
            measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
          rw [← integral_indicator hSx]
          calc ‖∫ t : ℝ, Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => g t / ((x - t : ℝ) : ℂ)) t‖
              ≤ ∫ t : ℝ, ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => g t / ((x - t : ℝ) : ℂ)) t‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ t : ℝ, ε⁻¹ * ‖g t‖ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  (hg1.norm.const_mul ε⁻¹) (ae_of_all _ fun t => ?_)
                by_cases ht : ε ≤ |x - t|
                · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht),
                    norm_div, Complex.norm_real, Real.norm_eq_abs]
                  rw [div_eq_inv_mul]
                  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε ht) (norm_nonneg (g t))
                · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
                  positivity
            _ = ε⁻¹ * ∫ t : ℝ, ‖g t‖ := integral_const_mul _ _
        set M : ℝ := ε⁻¹ * ∫ t : ℝ, ‖g t‖
        have hM_nn : 0 ≤ M := mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ => norm_nonneg _)
        -- Dual test function h(x) = 1_I(x) * ‖H^ε g x‖^(p - 2) * conj(H^ε g x)  (0 if H^ε g x = 0)
        let h : ℝ → ℂ := Set.indicator I fun x =>
          if hilbert1D ε g x = 0 then 0
          else ((‖hilbert1D ε g x‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (hilbert1D ε g x)
        have hH_sm : AEStronglyMeasurable (hilbert1D ε g) volume :=
          hilbert1D_aestronglyMeasurable hg1.aestronglyMeasurable
        have hh_norm : ∀ x : ℝ, ‖h x‖ = if x ∈ I then ‖hilbert1D ε g x‖ ^ (p - 1) else 0 := by
          intro x
          by_cases hxI : x ∈ I
          · simp only [h, Set.indicator_of_mem hxI, hxI, ↓reduceIte]
            by_cases h0 : hilbert1D ε g x = 0
            · simp [h0, Real.zero_rpow (sub_pos.mpr hp).ne']
            · simp only [h0, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (hilbert1D ε g x)) _), RCLike.norm_conj]
              have hpos : 0 < ‖hilbert1D ε g x‖ := norm_pos_iff.mpr h0
              conv_rhs => rw [show p - 1 = (p - 2) + 1 by ring]
              rw [Real.rpow_add hpos, Real.rpow_one]
          · simp [h, hxI]
        have hh_pair : ∀ x : ℝ, hilbert1D ε g x * h x =
            if x ∈ I then ((‖hilbert1D ε g x‖ ^ p : ℝ) : ℂ) else 0 := by
          intro x
          by_cases hxI : x ∈ I
          · simp only [h, Set.indicator_of_mem hxI, hxI, ↓reduceIte]
            by_cases h0 : hilbert1D ε g x = 0
            · simp [h0, Real.zero_rpow hp_pos.ne']
            · simp only [h0, ↓reduceIte]
              have hpos : 0 < ‖hilbert1D ε g x‖ := norm_pos_iff.mpr h0
              have hzc : hilbert1D ε g x * starRingEnd ℂ (hilbert1D ε g x) =
                  ((‖hilbert1D ε g x‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
              calc hilbert1D ε g x * (((‖hilbert1D ε g x‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ (hilbert1D ε g x))
                  = ((‖hilbert1D ε g x‖ ^ (p - 2) : ℝ) : ℂ) * (hilbert1D ε g x * starRingEnd ℂ (hilbert1D ε g x)) := by ring
                _ = ((‖hilbert1D ε g x‖ ^ (p - 2) * ‖hilbert1D ε g x‖ ^ 2 : ℝ) : ℂ) := by
                    rw [hzc, Complex.ofReal_mul]
                _ = ((‖hilbert1D ε g x‖ ^ p : ℝ) : ℂ) := by
                    congr 1; rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; congr 1; norm_num
          · simp [h, hxI]
        have hh_sm : AEStronglyMeasurable h volume := by
          -- Notice h x = Set.indicator I (fun x => (‖H x‖^(p-1) / ‖H x‖) * conj(H x)), continuous off 0,
          -- even simpler: ‖H x‖^(p-2) * conj(H x) is measurable since it's a Borel function of H x!
          have hborel : Measurable (fun z : ℂ =>
              if z = 0 then (0 : ℂ) else ((‖z‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ z) := by
            refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
            exact (Complex.continuous_ofReal.measurable.comp
              (continuous_norm.measurable.pow_const (p - 2))).mul Complex.continuous_conj.measurable
          exact (hborel.comp_aemeasurable hH_sm.aemeasurable).aestronglyMeasurable.indicator measurableSet_Icc
        have hh_le_M : ∀ x : ℝ, ‖h x‖ ≤ Set.indicator I (fun _ => M ^ (p - 1)) x := by
          intro x
          rw [hh_norm]
          by_cases hxI : x ∈ I
          · simp only [hxI, ↓reduceIte, Set.indicator_of_mem hxI]
            exact Real.rpow_le_rpow (norm_nonneg _) (hH_bd x) (sub_nonneg.mpr hp.le)
          · simp [hxI]
        have hh_int : Integrable h := by
          have hconst : Integrable (Set.indicator I (fun _ : ℝ => M ^ (p - 1))) :=
            (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
          exact hconst.mono' hh_sm (ae_of_all _ hh_le_M)
        have hh_memq : MemLp h (ENNReal.ofReal q) volume := by
          refine ⟨hh_sm, ?_⟩
          rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hq_pos.le]
          refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
          have hle : (∫⁻ x : ℝ, ‖h x‖ₑ ^ q) ≤
              ENNReal.ofReal ((M ^ (p - 1)) ^ q) * volume I := by
            rw [← setLIntegral_const, ← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun x => ?_
            by_cases hxI : x ∈ I
            · simp only [I, Set.indicator_of_mem (show x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) from hxI), ← ofReal_norm]
              rw [← ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hM_nn _) hq_pos.le]
              refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq_pos.le
              simpa [hxI] using hh_le_M x
            · simp [I, Set.indicator_of_notMem (show x ∉ Set.Icc (-(R : ℝ)) (R : ℝ) from hxI),
                h, hxI, ENNReal.zero_rpow_of_pos hq_pos]
          exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
        -- Fubini skew-symmetry: ∫ (H^ε g)(x) * h(x) dx = - ∫ g(t) * (H^ε h)(t) dt
        have hfub : ∫ x : ℝ, hilbert1D ε g x * h x = - ∫ t : ℝ, g t * hilbert1D ε h t := by
          let g' : ℝ → ℂ := hg1.aestronglyMeasurable.mk g
          let h' : ℝ → ℂ := hh_int.aestronglyMeasurable.mk h
          have hgg' : g =ᵐ[volume] g' := hg1.aestronglyMeasurable.ae_eq_mk
          have hhh' : h =ᵐ[volume] h' := hh_int.aestronglyMeasurable.ae_eq_mk
          have hS_m : MeasurableSet {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} :=
            measurableSet_le measurable_const (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable
          let K : ℝ × ℝ → ℂ := Set.indicator {u : ℝ × ℝ | ε ≤ |u.1 - u.2|}
            (fun u => g' u.2 * h' u.1 / ((u.1 - u.2 : ℝ) : ℂ))
          have hK_sm : StronglyMeasurable K := by
            refine StronglyMeasurable.indicator ?_ hS_m
            exact ((hg1.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_snd).mul
              (hh_int.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable measurable_fst)).mul
              ((Complex.continuous_ofReal.comp (continuous_fst.sub continuous_snd)).measurable.inv.stronglyMeasurable)
          have hK_int : Integrable K (volume.prod volume) := by
            have hdom : Integrable (fun u : ℝ × ℝ => ε⁻¹ * (‖h' u.1‖ * ‖g' u.2‖)) (volume.prod volume) :=
              ((hh_int.congr hhh').norm.mul_prod (hg1.congr hgg').norm).const_mul ε⁻¹
            refine hdom.mono' hK_sm.aestronglyMeasurable (ae_of_all _ fun u => ?_)
            by_cases hu : ε ≤ |u.1 - u.2|
            · simp only [K, Set.indicator_of_mem (show u ∈ {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} from hu),
                norm_div, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
              rw [mul_comm ‖g' u.2‖]
              exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hu) (by positivity)
            · simp [K, Set.indicator_of_notMem (show u ∉ {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} from hu)]
              positivity
          have hlhs : ∫ x : ℝ, hilbert1D ε g x * h x = ∫ x : ℝ, ∫ t : ℝ, K (x, t) := by
            refine integral_congr_ae (hhh'.mono fun x hx => ?_)
            dsimp only
            rw [hx]
            unfold hilbert1D
            have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
              measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
            rw [← integral_indicator hSx, ← integral_mul_const]
            refine integral_congr_ae (hgg'.mono fun t ht => ?_)
            by_cases hxt : ε ≤ |x - t|
            · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from hxt),
                K, Set.indicator_of_mem (show (x, t) ∈ {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} from hxt), ht]
              ring
            · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from hxt),
                K, Set.indicator_of_notMem (show (x, t) ∉ {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} from hxt)]
          have hrhs : - ∫ t : ℝ, g t * hilbert1D ε h t = ∫ t : ℝ, ∫ x : ℝ, K (x, t) := by
            rw [← integral_neg]
            refine integral_congr_ae (hgg'.mono fun t ht => ?_)
            dsimp only
            rw [ht]
            unfold hilbert1D
            have hSt : MeasurableSet {x : ℝ | ε ≤ |t - x|} :=
              measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
            rw [← integral_indicator hSt, ← integral_const_mul, ← integral_neg]
            refine integral_congr_ae (hhh'.mono fun x hx => ?_)
            have habs : |x - t| = |t - x| := abs_sub_comm x t
            by_cases htx : ε ≤ |t - x|
            · have hxt : ε ≤ |x - t| := habs ▸ htx
              simp only [Set.indicator_of_mem (show x ∈ {x : ℝ | ε ≤ |t - x|} from htx),
                K, Set.indicator_of_mem (show (x, t) ∈ {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} from hxt), hx]
              have hne : (t : ℂ) - (x : ℂ) ≠ 0 := by
                intro h0; have : t - x = 0 := Complex.ofReal_eq_zero.mp (by exact_mod_cast h0); rw [this, abs_zero] at htx; linarith
              have hne' : (x : ℂ) - (t : ℂ) ≠ 0 := by
                intro h0; have : x - t = 0 := Complex.ofReal_eq_zero.mp (by exact_mod_cast h0); rw [this, abs_zero] at hxt; linarith
              push_cast
              field_simp [hne, hne']; ring
            · have hxt : ¬ ε ≤ |x - t| := habs ▸ htx
              simp [Set.indicator_of_notMem (show x ∉ {x : ℝ | ε ≤ |t - x|} from htx),
                K, Set.indicator_of_notMem (show (x, t) ∉ {u : ℝ × ℝ | ε ≤ |u.1 - u.2|} from hxt)]
          rw [hlhs, hrhs, ← integral_prod K hK_int, integral_prod_symm K hK_int]
        -- Take norms and apply Holder on the RHS!
        set J : ℝ≥0∞ := ∫⁻ x in I, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p
        have hJ_lt : J < ⊤ := by
          have hle : J ≤ ENNReal.ofReal (M ^ p) * volume I := by
            dsimp only [J]
            rw [← setLIntegral_const]
            refine setLIntegral_mono' measurableSet_Icc fun x _ => ?_
            rw [← ENNReal.ofReal_rpow_of_nonneg hM_nn hp_pos.le]
            exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hH_bd x)) hp_pos.le
          exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top))
        have hJ_eq_norm : J = ENNReal.ofReal ‖∫ x : ℝ, hilbert1D ε g x * h x‖ := by
          have hpair_int : Integrable (fun x : ℝ => if x ∈ I then ‖hilbert1D ε g x‖ ^ p else 0) := by
            have hconst : Integrable (Set.indicator I (fun _ : ℝ => M ^ p)) :=
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
            refine hconst.mono' ?_ (ae_of_all _ fun x => ?_)
            · have heq : (fun x : ℝ => if x ∈ I then ‖hilbert1D ε g x‖ ^ p else 0) =
                  Set.indicator I (fun x => ‖hilbert1D ε g x‖ ^ p) := by
                ext x; by_cases hx : x ∈ I <;> simp [hx]
              rw [heq]
              exact ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hH_sm.norm).indicator measurableSet_Icc
            · by_cases hx : x ∈ I
              · simp only [hx, ↓reduceIte, Set.indicator_of_mem hx, Real.norm_eq_abs,
                  abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
                exact Real.rpow_le_rpow (norm_nonneg _) (hH_bd x) hp_pos.le
              · simp [hx]
          have hc_eq : ∫ x : ℝ, hilbert1D ε g x * h x =
              ((∫ x : ℝ, if x ∈ I then ‖hilbert1D ε g x‖ ^ p else 0 : ℝ) : ℂ) := by
            simp_rw [hh_pair]
            have hof := Complex.ofRealCLM.integral_comp_comm hpair_int
            have hrew : (fun x : ℝ => if x ∈ I then ((‖hilbert1D ε g x‖ ^ p : ℝ) : ℂ) else 0) =
                fun x => Complex.ofRealCLM (if x ∈ I then ‖hilbert1D ε g x‖ ^ p else 0) := by
              ext x; by_cases hx : x ∈ I <;> simp [hx]
            rw [hrew, hof]; rfl
          rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun x => by by_cases hx : x ∈ I <;> simp [hx]; positivity),
            ofReal_integral_eq_lintegral_ofReal hpair_int (ae_of_all _ fun x => by by_cases hx : x ∈ I <;> simp [hx]; positivity)]
          dsimp only [J]
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ I
          · simp only [I, Set.indicator_of_mem (show x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) from hx), hx, ↓reduceIte]
            exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le
          · simp [I, Set.indicator_of_notMem (show x ∉ Set.Icc (-(R : ℝ)) (R : ℝ) from hx), hx]
        have hh_Lq : (∫⁻ x : ℝ, (ENNReal.ofReal ‖h x‖) ^ q) = J := by
          dsimp only [J]
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun x => ?_
          rw [hh_norm]
          by_cases hx : x ∈ I
          · simp only [I, hx, ↓reduceIte, Set.indicator_of_mem (show x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) from hx)]
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
              ← Real.rpow_mul (norm_nonneg _)]
            congr 2
            dsimp [q]; field_simp [(sub_pos.mpr hp).ne']
          · simp [I, Set.indicator_of_notMem (show x ∉ Set.Icc (-(R : ℝ)) (R : ℝ) from hx),
              hx, ENNReal.zero_rpow_of_pos hq_pos]
        have hJ_le : J ≤ (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p) ^ (1 / p) *
            (Cq ^ (1 / q) * J ^ (1 / q)) := by
          conv_lhs => rw [hJ_eq_norm, hfub, norm_neg]
          have h1 : ENNReal.ofReal ‖∫ t : ℝ, g t * hilbert1D ε h t‖ ≤
              ∫⁻ t : ℝ, ENNReal.ofReal ‖g t‖ * ENNReal.ofReal ‖hilbert1D ε h t‖ := by
            calc ENNReal.ofReal ‖∫ t : ℝ, g t * hilbert1D ε h t‖
                = ‖∫ t : ℝ, g t * hilbert1D ε h t‖ₑ := ofReal_norm _
              _ ≤ ∫⁻ t : ℝ, ‖g t * hilbert1D ε h t‖ₑ := enorm_integral_le_lintegral_enorm _
              _ = ∫⁻ t : ℝ, ENNReal.ofReal ‖g t‖ * ENNReal.ofReal ‖hilbert1D ε h t‖ := by
                  refine lintegral_congr fun t => ?_
                  rw [← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
          have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq
            (ENNReal.measurable_ofReal.comp_aemeasurable hg1.aestronglyMeasurable.norm.aemeasurable)
            (ENNReal.measurable_ofReal.comp_aemeasurable
              (hilbert1D_aestronglyMeasurable (ε := ε) hh_int.aestronglyMeasurable).norm.aemeasurable)
          refine h1.trans (hhold.trans (mul_le_mul_right ?_ _))
          calc (∫⁻ t : ℝ, (ENNReal.ofReal ‖hilbert1D ε h t‖) ^ q) ^ (1 / q)
              ≤ (Cq * ∫⁻ t : ℝ, (ENNReal.ofReal ‖h t‖) ^ q) ^ (1 / q) :=
                ENNReal.rpow_le_rpow (hbd_q hε h hh_memq) (by positivity)
            _ = Cq ^ (1 / q) * J ^ (1 / q) := by
                rw [hh_Lq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
        -- Cancel J^(1/q) from J = J^(1/p) * J^(1/q) ≤ G^(1/p) * Cq^(1/q) * J^(1/q)
        by_cases hJ0 : J = 0
        · rw [hJ0]; exact bot_le
        · have hJq_ne0 : J ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hJ0) hJ_lt.ne).ne'
          have hJq_ne_top : J ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJ_lt.ne
          have hJ_split : J = J ^ (1 / p) * J ^ (1 / q) := by
            have hsum : (1 : ℝ) / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
            calc J = J ^ ((1 : ℝ) / p + 1 / q) := by rw [hsum, ENNReal.rpow_one]
              _ = J ^ (1 / p) * J ^ (1 / q) := ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity)
          have hJp_le : J ^ (1 / p) ≤ Cq ^ (1 / q) * (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p) ^ (1 / p) := by
            have hle2 : J ^ (1 / p) * J ^ (1 / q) ≤
                (Cq ^ (1 / q) * (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p) ^ (1 / p)) * J ^ (1 / q) := by
              calc J ^ (1 / p) * J ^ (1 / q) = J := hJ_split.symm
                _ ≤ (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p) ^ (1 / p) * (Cq ^ (1 / q) * J ^ (1 / q)) := hJ_le
                _ = (Cq ^ (1 / q) * (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p) ^ (1 / p)) * J ^ (1 / q) := by ring
            exact (ENNReal.mul_le_mul_iff_left hJq_ne0 hJq_ne_top).mp hle2
          calc J = (J ^ (1 / p)) ^ p := by
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
            _ ≤ (Cq ^ (1 / q) * (∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p) ^ (1 / p)) ^ p :=
                ENNReal.rpow_le_rpow hJp_le hp_pos.le
            _ = Cq ^ (p / q) * ∫⁻ x : ℝ, (ENNReal.ofReal ‖g x‖) ^ p := by
                rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
                  one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one, one_div_mul_eq_div]
      -- Monotone convergence as R → ∞
      have hsup_eq : (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p) =
          ⨆ R : ℕ, ∫⁻ x in Set.Icc (-(R : ℝ)) (R : ℝ), (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p := by
        have hunion : (⋃ R : ℕ, Set.Icc (-(R : ℝ)) (R : ℝ)) = Set.univ := by
          ext x; simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
          obtain ⟨R, hR⟩ := exists_nat_gt |x|
          have habs := abs_lt.mp hR
          exact ⟨R, habs.1.le, habs.2.le⟩
        have hind_sup : ∀ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p =
            ⨆ R : ℕ, Set.indicator (Set.Icc (-(R : ℝ)) (R : ℝ)) (fun y => (ENNReal.ofReal ‖hilbert1D ε g y‖) ^ p) x := by
          intro x
          obtain ⟨R, hR⟩ := exists_nat_gt |x|
          have hxR : x ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := ⟨(abs_lt.mp hR).1.le, (abs_lt.mp hR).2.le⟩
          refine le_antisymm (le_iSup_of_le R (by rw [Set.indicator_of_mem hxR]))
            (iSup_le fun n => Set.indicator_le_self _ _ x)
        have hm_g : AEMeasurable (fun x : ℝ => (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p) volume :=
          (ENNReal.measurable_ofReal.comp_aemeasurable
            (hilbert1D_aestronglyMeasurable hg1.aestronglyMeasurable).norm.aemeasurable).pow_const p
        have hIcc : ∀ R : ℕ, ∫⁻ x in Set.Icc (-(R : ℝ)) (R : ℝ), (ENNReal.ofReal ‖hilbert1D ε g x‖) ^ p =
            ∫⁻ x : ℝ, Set.indicator (Set.Icc (-(R : ℝ)) (R : ℝ)) (fun y => (ENNReal.ofReal ‖hilbert1D ε g y‖) ^ p) x :=
          fun R => (lintegral_indicator measurableSet_Icc _).symm
        simp_rw [hIcc]
        rw [← lintegral_iSup' (fun _ => hm_g.indicator measurableSet_Icc)]
        · exact lintegral_congr hind_sup
        · refine ae_of_all _ fun x m n hmn => Set.indicator_le_indicator_of_subset (fun y hy => ?_) (fun _ => bot_le) x
          exact ⟨by linarith [hy.1, (Nat.cast_le (α := ℝ)).mpr hmn], by linarith [hy.2, (Nat.cast_le (α := ℝ)).mpr hmn]⟩
      rw [hsup_eq]
      exact iSup_le hR_bd
    -- Step 2: extend from L^1 ∩ L^p to all f ∈ L^p via truncation f_n = 1_{[-n, n]} f + DCT + Fatou
    let fn : ℕ → ℝ → ℂ := fun n => Set.indicator (Set.Icc (-(n : ℝ)) (n : ℝ)) f
    have hfn_mem : ∀ n : ℕ, MemLp (fn n) (ENNReal.ofReal p) volume := fun n => hf.indicator measurableSet_Icc
    have hfn_int : ∀ n : ℕ, Integrable (fn n) := by
      intro n
      have hle_fin : volume (Set.Icc (-(n : ℝ)) (n : ℝ)) < ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have h1 : MemLp (fn n) (ENNReal.ofReal p) (volume.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) :=
        (hfn_mem n).restrict _
      haveI : IsFiniteMeasure (volume.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) := ⟨by simpa using hle_fin⟩
      have h2 : IntegrableOn (fn n) (Set.Icc (-(n : ℝ)) (n : ℝ)) volume :=
        memLp_one_iff_integrable.mp (h1.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le))
      have heq : Set.indicator (Set.Icc (-(n : ℝ)) (n : ℝ)) (fn n) = fn n := by
        ext t; by_cases h : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ) <;> simp [fn, h]
      exact heq ▸ (integrable_indicator_iff measurableSet_Icc).mpr h2
    have hconv : ∀ x : ℝ, Tendsto (fun n : ℕ => (ENNReal.ofReal ‖hilbert1D ε (fn n) x‖) ^ p)
        atTop (𝓝 ((ENNReal.ofReal ‖hilbert1D ε f x‖) ^ p)) := by
      intro x
      have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
        measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      have hdom := hilbert1D_integrable hε hp hf x
      have htend : Tendsto (fun n : ℕ => hilbert1D ε (fn n) x) atTop (𝓝 (hilbert1D ε f x)) := by
        unfold hilbert1D
        simp_rw [← integral_indicator hSx]
        refine tendsto_integral_of_dominated_convergence
          (fun t => ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f t / ((x - t : ℝ) : ℂ)) t‖)
          (fun n => (hilbert1D_integrable hε hp (hfn_mem n) x).aestronglyMeasurable) hdom.norm
          (fun n => ae_of_all _ fun t => ?_) (ae_of_all _ fun t => ?_)
        · by_cases ht : ε ≤ |x - t|
          · simp only [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), fn]
            by_cases hI : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
            · simp [hI]
            · simp [hI]; positivity
          · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
        · refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt |t|
          filter_upwards [Filter.eventually_ge_atTop N] with n hn
          have hI : t ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := by
            have h1 : |t| < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
            exact ⟨(abs_lt.mp h1).1.le, (abs_lt.mp h1).2.le⟩
          by_cases ht : ε ≤ |x - t|
          · simp [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from ht), fn, hI]
          · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from ht)]
      exact ((ENNReal.continuous_rpow_const (y := p)).comp
        (ENNReal.continuous_ofReal.comp continuous_norm)).continuousAt.tendsto.comp htend
    have hfatou : (∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ p) ≤
        Filter.liminf (fun n : ℕ => ∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D ε (fn n) x‖) ^ p) atTop := by
      have hlim_eq : (fun x : ℝ => (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ p) =
          fun x => Filter.liminf (fun n : ℕ => (ENNReal.ofReal ‖hilbert1D ε (fn n) x‖) ^ p) atTop :=
        funext fun x => (hconv x).liminf_eq.symm
      rw [hlim_eq]
      exact lintegral_liminf_le' fun n =>
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (hilbert1D_aestronglyMeasurable (hfn_mem n).aestronglyMeasurable).norm.aemeasurable).pow_const p
    refine hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ((hL1 (fn n) (hfn_int n) (hfn_mem n)).trans (mul_le_mul_right (lintegral_mono fun x => ?_) _))
    by_cases hI : x ∈ Set.Icc (-(n : ℝ)) (n : ℝ)
    · simp [fn, hI]
    · simp [fn, hI, ENNReal.zero_rpow_of_pos hp_pos]

/-! ### Stage 3: 1D Finite-Cutoff L^s-Cotlar Inequality and 1D Maximal Hilbert Transform L^p Bound -/

/-- Three-term ENNReal rpow inequality: (a + b + c)^r ≤ 3^r * (a^r + b^r + c^r) for r > 0. -/
lemma ennreal_add3_rpow_le (a b c : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (a + b + c) ^ r ≤ ENNReal.ofReal ((3 : ℝ) ^ r) * (a ^ r + b ^ r + c ^ r) := by
  let m : ℝ≥0∞ := max (max a b) c
  have hsum : a + b + c ≤ 3 * m := by
    have h1 : a ≤ m := (le_max_left a b).trans (le_max_left _ c)
    have h2 : b ≤ m := (le_max_right a b).trans (le_max_left _ c)
    have h3 : c ≤ m := le_max_right _ c
    calc a + b + c ≤ m + m + m := add_le_add (add_le_add h1 h2) h3
      _ = 3 * m := by ring
  have hm_pow : m ^ r ≤ a ^ r + b ^ r + c ^ r := by
    rcases le_total (max a b) c with hc | hc
    · have : m = c := max_eq_right hc
      rw [this]; exact le_add_of_nonneg_left bot_le
    · have : m = max a b := max_eq_left hc
      rw [this]
      rcases le_total a b with hab | hab
      · rw [max_eq_right hab]
        exact (le_add_of_nonneg_left bot_le).trans (le_add_of_nonneg_right bot_le)
      · rw [max_eq_left hab]
        exact (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
  calc (a + b + c) ^ r ≤ (3 * m) ^ r := ENNReal.rpow_le_rpow hsum hr.le
    _ = (3 : ℝ≥0∞) ^ r * m ^ r := ENNReal.mul_rpow_of_nonneg _ _ hr.le
    _ = ENNReal.ofReal ((3 : ℝ) ^ r) * m ^ r := by
        rw [← ENNReal.ofReal_ofNat 3, ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ r) * (a ^ r + b ^ r + c ^ r) := mul_le_mul_right hm_pow _

/-- Pointwise finite-cutoff 1D Cotlar inequality (before taking L^s average in z):
for 0 < η ≤ ε / 2 and |z - x| < ε / 2,
‖H^ε f(x)‖ ≤ ‖H^η f(z)‖ + ‖H^η f₁(z)‖ + 8 * hlMax(‖f‖)(x),
where f₁ = 1_{|x - t| ≤ 2ε} * f. -/
lemma cotlar_1d_pointwise {p ε η : ℝ} (hp : 1 < p) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε / 2)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x z : ℝ) (hz : |z - x| < ε / 2) :
    ENNReal.ofReal ‖hilbert1D ε f x‖ ≤
      ENNReal.ofReal ‖hilbert1D η f z‖ +
      ENNReal.ofReal ‖hilbert1D η (Set.indicator {t : ℝ | |x - t| ≤ 2 * ε} f) z‖ +
      8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x := by
  let S₁ : Set ℝ := {t : ℝ | |x - t| ≤ 2 * ε}
  let S₂ : Set ℝ := {t : ℝ | 2 * ε < |x - t|}
  have hS₁_m : MeasurableSet S₁ :=
    measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_id)).measurable measurable_const
  have hS₂_m : MeasurableSet S₂ :=
    measurableSet_lt measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  let f₁ : ℝ → ℂ := Set.indicator S₁ f
  let f₂ : ℝ → ℂ := Set.indicator S₂ f
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal p) volume := hf.indicator hS₁_m
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal p) volume := hf.indicator hS₂_m
  have hsplit : f = f₁ + f₂ := by
    ext t; by_cases h : |x - t| ≤ 2 * ε
    · have h2 : ¬ 2 * ε < |x - t| := not_lt.mpr h
      simp [f₁, f₂, S₁, S₂, h, h2]
    · have h2 : 2 * ε < |x - t| := not_le.mp h
      simp [f₁, f₂, S₁, S₂, h, h2]
  -- Split H^ε f(x) = H^ε f₁(x) + H^ε f₂(x), and H^η f₂(z) = H^η f(z) - H^η f₁(z)
  have hHx : hilbert1D ε f x = hilbert1D ε f₁ x + hilbert1D ε f₂ x := by
    conv_lhs => rw [hsplit]
    exact hilbert1D_add hε hp hf₁_mem hf₂_mem x
  have hHz : hilbert1D η f z = hilbert1D η f₁ z + hilbert1D η f₂ z := by
    conv_lhs => rw [hsplit]
    exact hilbert1D_add hη hp hf₁_mem hf₂_mem z
  have htri : ‖hilbert1D ε f x‖ ≤
      ‖hilbert1D η f z‖ + ‖hilbert1D η f₁ z‖ +
        (‖hilbert1D ε f₁ x‖ + ‖hilbert1D ε f₂ x - hilbert1D η f₂ z‖) := by
    have h1 : hilbert1D ε f x = hilbert1D η f z - hilbert1D η f₁ z +
        (hilbert1D ε f₁ x + (hilbert1D ε f₂ x - hilbert1D η f₂ z)) := by
      rw [hHx, hHz]; ring
    rw [h1]
    calc ‖hilbert1D η f z - hilbert1D η f₁ z + (hilbert1D ε f₁ x + (hilbert1D ε f₂ x - hilbert1D η f₂ z))‖
        ≤ ‖hilbert1D η f z - hilbert1D η f₁ z‖ + ‖hilbert1D ε f₁ x + (hilbert1D ε f₂ x - hilbert1D η f₂ z)‖ :=
          norm_add_le _ _
      _ ≤ (‖hilbert1D η f z‖ + ‖hilbert1D η f₁ z‖) + (‖hilbert1D ε f₁ x‖ + ‖hilbert1D ε f₂ x - hilbert1D η f₂ z‖) :=
          add_le_add (norm_sub_le _ _) (norm_add_le _ _)
  -- Piece A: ‖H^ε f₁(x)‖ ≤ 4 * hlMax(‖f‖)(x)
  have hPieceA : ENNReal.ofReal ‖hilbert1D ε f₁ x‖ ≤ 4 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x := by
    have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    unfold hilbert1D
    rw [← integral_indicator hSx]
    have hle1 : ENNReal.ofReal ‖∫ t : ℝ, Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₁ t / ((x - t : ℝ) : ℂ)) t‖ ≤
        (ENNReal.ofReal ε)⁻¹ * ∫⁻ t in Set.Ioo (x - 2 * ε) (x + 2 * ε), ENNReal.ofReal ‖f t‖ := by
      calc ENNReal.ofReal ‖∫ t : ℝ, Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₁ t / ((x - t : ℝ) : ℂ)) t‖
          = ‖∫ t : ℝ, Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₁ t / ((x - t : ℝ) : ℂ)) t‖ₑ := ofReal_norm _
        _ ≤ ∫⁻ t : ℝ, ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₁ t / ((x - t : ℝ) : ℂ)) t‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ t in Set.Icc (x - 2 * ε) (x + 2 * ε), (ENNReal.ofReal ε)⁻¹ * ENNReal.ofReal ‖f t‖ := by
            rw [← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun t => ?_
            by_cases h1 : t ∈ S₁
            · have hIcc : t ∈ Set.Icc (x - 2 * ε) (x + 2 * ε) := by
                have := abs_le.mp (show |x - t| ≤ 2 * ε from h1)
                exact ⟨by linarith, by linarith⟩
              rw [Set.indicator_of_mem hIcc]
              by_cases h2 : ε ≤ |x - t|
              · dsimp only [f₁]
                rw [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from h2),
                  Set.indicator_of_mem h1, ← ofReal_norm, norm_div, Complex.norm_real,
                  Real.norm_eq_abs, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),
                  ← ENNReal.ofReal_inv_of_pos hε]
                exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ hε h2)) _
              · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from h2)]
            · have h0 : f₁ t = 0 := Set.indicator_of_notMem h1 _
              by_cases h2 : ε ≤ |x - t|
              · simp [Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from h2), h0]
              · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from h2)]
        _ = (ENNReal.ofReal ε)⁻¹ * ∫⁻ t in Set.Icc (x - 2 * ε) (x + 2 * ε), ENNReal.ofReal ‖f t‖ :=
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε).ne')
        _ = (ENNReal.ofReal ε)⁻¹ * ∫⁻ t in Set.Ioo (x - 2 * ε) (x + 2 * ε), ENNReal.ofReal ‖f t‖ := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have h4 : (ENNReal.ofReal ε)⁻¹ = 4 * (ENNReal.ofReal (2 * (2 * ε)))⁻¹ := by
      have h4eq : 2 * (2 * ε) = 4 * ε := by ring
      rw [h4eq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat 4,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [h4, mul_assoc] at hle1
    refine hle1.trans (mul_le_mul_right ?_ 4)
    exact le_iSup (fun r : {r : ℝ // 0 < r} =>
      (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), ENNReal.ofReal ‖f t‖)
      ⟨2 * ε, by linarith⟩
  -- Piece B: ‖H^ε f₂(x) - H^η f₂(z)‖ ≤ 4 * hlMax(‖f‖)(x) via dyadic annuli
  have hPieceB : ENNReal.ofReal ‖hilbert1D ε f₂ x - hilbert1D η f₂ z‖ ≤
      4 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x := by
    have hSx : MeasurableSet {t : ℝ | ε ≤ |x - t|} :=
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    have hSz : MeasurableSet {t : ℝ | η ≤ |z - t|} :=
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    unfold hilbert1D
    rw [← integral_indicator hSx, ← integral_indicator hSz,
      ← integral_sub (hilbert1D_integrable hε hp hf₂_mem x) (hilbert1D_integrable hη hp hf₂_mem z)]
    have hdiff_le : ENNReal.ofReal ‖∫ t : ℝ,
        (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₂ t / ((x - t : ℝ) : ℂ)) t -
         Set.indicator {t : ℝ | η ≤ |z - t|} (fun t => f₂ t / ((z - t : ℝ) : ℂ)) t)‖ ≤
        ∫⁻ t in S₂, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖ := by
      calc _ = ‖∫ t : ℝ, (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₂ t / ((x - t : ℝ) : ℂ)) t -
                Set.indicator {t : ℝ | η ≤ |z - t|} (fun t => f₂ t / ((z - t : ℝ) : ℂ)) t)‖ₑ := ofReal_norm _
        _ ≤ ∫⁻ t : ℝ, ‖Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₂ t / ((x - t : ℝ) : ℂ)) t -
                Set.indicator {t : ℝ | η ≤ |z - t|} (fun t => f₂ t / ((z - t : ℝ) : ℂ)) t‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ t : ℝ, Set.indicator S₂ (fun t => ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖) t := by
            refine lintegral_mono fun t => ?_
            by_cases ht : t ∈ S₂
            · have hxt_gt : 2 * ε < |x - t| := ht
              have hxt_ge : ε ≤ |x - t| := by linarith
              have hzt_ge : |x - t| / 2 ≤ |z - t| := by
                have h1 : |x - t| - |z - x| ≤ |z - t| := by
                  have := abs_sub_abs_le_abs_sub (x - t) (x - z)
                  have heq : (x - t) - (x - z) = z - t := by ring
                  rw [heq, abs_sub_comm x z] at this
                  linarith
                linarith
              have hzt_ge_eta : η ≤ |z - t| := by linarith
              dsimp only [f₂]
              rw [Set.indicator_of_mem ht,
                Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from hxt_ge),
                Set.indicator_of_mem (show t ∈ {t : ℝ | η ≤ |z - t|} from hzt_ge_eta),
                Set.indicator_of_mem ht,
                ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hxt_ne : ((x - t : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0, abs_zero] at hxt_gt; linarith)
              have hzt_ne : ((z - t : ℝ) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0, abs_zero] at hzt_ge; linarith)
              have halg : f t / ((x - t : ℝ) : ℂ) - f t / ((z - t : ℝ) : ℂ) =
                  f t * (((z - x : ℝ) : ℂ) / (((x - t : ℝ) : ℂ) * ((z - t : ℝ) : ℂ))) := by
                field_simp [hxt_ne, hzt_ne]; push_cast; ring
              rw [halg, norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
                Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm ‖f t‖]
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              have hpos_den : 0 < |x - t| * |z - t| := mul_pos (by linarith) (by linarith)
              rw [div_le_div_iff₀ hpos_den (sq_pos_of_pos (by linarith))]
              calc |z - x| * |x - t| ^ 2 ≤ (ε / 2) * |x - t| ^ 2 :=
                    mul_le_mul_of_nonneg_right hz.le (sq_nonneg _)
                _ = ε * (|x - t| * (|x - t| / 2)) := by ring
                _ ≤ ε * (|x - t| * |z - t|) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzt_ge (by linarith)) hε.le
            · have h0 : f₂ t = 0 := Set.indicator_of_notMem ht _
              have hlhs0 : Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₂ t / ((x - t : ℝ) : ℂ)) t -
                  Set.indicator {t : ℝ | η ≤ |z - t|} (fun t => f₂ t / ((z - t : ℝ) : ℂ)) t = 0 := by
                by_cases h1 : ε ≤ |x - t| <;> by_cases h2 : η ≤ |z - t| <;> simp [h1, h2, h0]
              rw [hlhs0, enorm_zero]; exact bot_le
        _ = ∫⁻ t in S₂, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖ :=
            lintegral_indicator hS₂_m _
    -- Decompose S₂ = ⋃ n : ℕ, A n where A n = {t | 2^(n+1)*ε < |x - t| ∧ |x - t| ≤ 2^(n+2)*ε}
    let A : ℕ → Set ℝ := fun n => {t : ℝ | (2 : ℝ) ^ (n + 1) * ε < |x - t| ∧ |x - t| ≤ (2 : ℝ) ^ (n + 2) * ε}
    have hA_m : ∀ n, MeasurableSet (A n) := fun n =>
      (measurableSet_lt measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable).inter
        (measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_id)).measurable measurable_const)
    have hS₂_sub : S₂ ⊆ ⋃ n : ℕ, A n := by
      intro t ht
      have hgt : 2 * ε < |x - t| := ht
      have hpos : 1 < |x - t| / (2 * ε) := by rw [one_lt_div (by linarith)]; exact hgt
      obtain ⟨n, hn⟩ := exists_nat_gt (|x - t| / (2 * ε))
      have hex : ∃ m : ℕ, |x - t| ≤ (2 : ℝ) ^ (m + 2) * ε := by
        refine ⟨n, ?_⟩
        have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have h1 : |x - t| < (n : ℝ) * (2 * ε) := (div_lt_iff₀ (by linarith)).mp hn
        have h2 : (2 : ℝ) ^ (n + 2) * ε = 2 * ((2 : ℝ) ^ n * (2 * ε)) := by rw [pow_succ, pow_succ]; ring
        nlinarith [mul_le_mul_of_nonneg_right h2n (by linarith : (0 : ℝ) ≤ 2 * ε)]
      let m₀ := Nat.find hex
      have hm₀ : |x - t| ≤ (2 : ℝ) ^ (m₀ + 2) * ε := Nat.find_spec hex
      refine Set.mem_iUnion.mpr ⟨m₀, ?_, hm₀⟩
      cases hm0_eq : m₀ with
      | zero => simpa using hgt
      | succ m' =>
        have hnot : ¬ |x - t| ≤ (2 : ℝ) ^ (m' + 2) * ε := Nat.find_min hex (by omega)
        have hlt := not_le.mp hnot
        simpa [Nat.succ_eq_add_one, add_assoc] using hlt
    have hshell : ∀ n : ℕ,
        (∫⁻ t in A n, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖) ≤
        ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ n) * hlMax (fun t => ENNReal.ofReal ‖f t‖) x := by
      intro n
      let rn : ℝ := (2 : ℝ) ^ (n + 2) * ε
      have hrn_pos : 0 < rn := by dsimp [rn]; positivity
      have hAn_sub : A n ⊆ Set.Icc (x - rn) (x + rn) := by
        intro t ht
        have := abs_le.mp ht.2
        exact ⟨by linarith, by linarith⟩
      calc (∫⁻ t in A n, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖)
          ≤ ∫⁻ t in A n, ENNReal.ofReal (ε / ((2 : ℝ) ^ (n + 1) * ε) ^ 2) * ENNReal.ofReal ‖f t‖ := by
            refine setLIntegral_mono' (hA_m n) fun t ht => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            exact div_le_div_of_nonneg_left hε.le (by positivity)
              (pow_le_pow_left₀ (by positivity) ht.1.le 2)
        _ ≤ ∫⁻ t in Set.Icc (x - rn) (x + rn),
              ENNReal.ofReal (ε / ((2 : ℝ) ^ (n + 1) * ε) ^ 2) * ENNReal.ofReal ‖f t‖ :=
            lintegral_mono_set hAn_sub
        _ = ENNReal.ofReal (ε / ((2 : ℝ) ^ (n + 1) * ε) ^ 2) *
              ∫⁻ t in Set.Ioo (x - rn) (x + rn), ENNReal.ofReal ‖f t‖ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        _ = ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ n) *
              ((ENNReal.ofReal (2 * rn))⁻¹ * ∫⁻ t in Set.Ioo (x - rn) (x + rn), ENNReal.ofReal ‖f t‖) := by
            rw [← mul_assoc]
            congr 1
            rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [rn]
            rw [inv_pow, pow_succ, pow_succ]
            have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp [hε.ne', h2n]
            ring
        _ ≤ ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ n) * hlMax (fun t => ENNReal.ofReal ‖f t‖) x :=
            mul_le_mul_right (le_iSup (fun r : {r : ℝ // 0 < r} =>
              (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), ENNReal.ofReal ‖f t‖)
              ⟨rn, hrn_pos⟩) _
    have hgeom : (∑' n : ℕ, ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ n)) = 4 := by
      have hts := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hts2 : HasSum (fun n : ℕ => 2 * ((2 : ℝ)⁻¹) ^ n) 4 := by
        have hval : (2 : ℝ) * (1 - (2 : ℝ)⁻¹)⁻¹ = 4 := by norm_num
        rw [← hval]
        exact hts.mul_left 2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hts2.summable, hts2.tsum_eq,
        ENNReal.ofReal_ofNat 4]
    calc ENNReal.ofReal ‖∫ t : ℝ,
          (Set.indicator {t : ℝ | ε ≤ |x - t|} (fun t => f₂ t / ((x - t : ℝ) : ℂ)) t -
           Set.indicator {t : ℝ | η ≤ |z - t|} (fun t => f₂ t / ((z - t : ℝ) : ℂ)) t)‖
        ≤ ∫⁻ t in S₂, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖ := hdiff_le
      _ ≤ ∫⁻ t in ⋃ n : ℕ, A n, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖ :=
          lintegral_mono_set hS₂_sub
      _ ≤ ∑' n : ℕ, ∫⁻ t in A n, ENNReal.ofReal (ε / |x - t| ^ 2) * ENNReal.ofReal ‖f t‖ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ n) * hlMax (fun t => ENNReal.ofReal ‖f t‖) x :=
          ENNReal.tsum_le_tsum hshell
      _ = (∑' n : ℕ, ENNReal.ofReal (2 * ((2 : ℝ)⁻¹) ^ n)) * hlMax (fun t => ENNReal.ofReal ‖f t‖) x :=
          ENNReal.tsum_mul_right
      _ = 4 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x := by rw [hgeom]
  calc ENNReal.ofReal ‖hilbert1D ε f x‖
      ≤ ENNReal.ofReal (‖hilbert1D η f z‖ + ‖hilbert1D η f₁ z‖ +
          (‖hilbert1D ε f₁ x‖ + ‖hilbert1D ε f₂ x - hilbert1D η f₂ z‖)) :=
        ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal ‖hilbert1D η f z‖ + ENNReal.ofReal ‖hilbert1D η f₁ z‖ +
          (ENNReal.ofReal ‖hilbert1D ε f₁ x‖ + ENNReal.ofReal ‖hilbert1D ε f₂ x - hilbert1D η f₂ z‖) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    _ ≤ ENNReal.ofReal ‖hilbert1D η f z‖ + ENNReal.ofReal ‖hilbert1D η f₁ z‖ +
          (4 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x + 4 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x) :=
        add_le_add_right (add_le_add hPieceA hPieceB) _
    _ = ENNReal.ofReal ‖hilbert1D η f z‖ + ENNReal.ofReal ‖hilbert1D η f₁ z‖ +
          8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x := by ring

/-- Integrated L^s-Cotlar inequality (for 1 < s < p and 0 < η ≤ ε / 2):
(‖H^ε f(x)‖)^s ≤ 3^s * M(‖H^η f‖^s)(x) + 3^s * 4 * C_s * M(‖f‖^s)(x) + 24^s * (M(‖f‖)(x))^s. -/
lemma cotlar_1d_Ls {p s ε η : ℝ} (hs : 1 < s) (hsp : s < p) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε / 2)
    {Cs : ℝ≥0∞}
    (hCs : ∀ {δ : ℝ}, 0 < δ → ∀ (g : ℝ → ℂ), MemLp g (ENNReal.ofReal s) volume →
      (∫⁻ z : ℝ, (ENNReal.ofReal ‖hilbert1D δ g z‖) ^ s) ≤ Cs * ∫⁻ z : ℝ, (ENNReal.ofReal ‖g z‖) ^ s)
    {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ) :
    (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s ≤
      ENNReal.ofReal ((3 : ℝ) ^ s) * hlMax (fun z => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) x +
      ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs) * hlMax (fun t => (ENNReal.ofReal ‖f t‖) ^ s) x +
      ENNReal.ofReal ((24 : ℝ) ^ s) * (hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s := by
  have hp : 1 < p := hs.trans hsp
  have hs0 : 0 < s := by linarith
  let S₁ : Set ℝ := {t : ℝ | |x - t| ≤ 2 * ε}
  have hS₁_m : MeasurableSet S₁ :=
    measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_id)).measurable measurable_const
  let f₁ : ℝ → ℂ := Set.indicator S₁ f
  have hf₁_mem_s : MemLp f₁ (ENNReal.ofReal s) volume := by
    have hS₁_eq : S₁ = Set.Icc (x - 2 * ε) (x + 2 * ε) := by
      ext t; simp only [S₁, Set.mem_setOf_eq, Set.mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hfin : volume S₁ < ⊤ := by rw [hS₁_eq, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict S₁) := ⟨by simpa using hfin⟩
    have h1 : MemLp f₁ (ENNReal.ofReal p) (volume.restrict S₁) := (hf.indicator hS₁_m).restrict _
    have h2 : MemLp f₁ (ENNReal.ofReal s) (volume.restrict S₁) :=
      h1.mono_exponent (ENNReal.ofReal_le_ofReal hsp.le)
    refine ⟨(hf.indicator hS₁_m).aestronglyMeasurable, ?_⟩
    have hsn := h2.2
    refine lt_of_eq_of_lt ?_ hsn
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs0.le]
    congr 1
    rw [← lintegral_indicator hS₁_m]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ S₁
    · simp [ht]
    · simp [f₁, ht, ENNReal.zero_rpow_of_pos hs0]
  -- Average over z ∈ Ioo (x - ε/2) (x + ε/2) of length ε
  let B : Set ℝ := Set.Ioo (x - ε / 2) (x + ε / 2)
  have hB_vol : volume B = ENNReal.ofReal ε := by
    dsimp [B]; rw [Real.volume_Ioo]; congr 1; ring
  have havg_eq : (ENNReal.ofReal ε)⁻¹ * ∫⁻ _z in B, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s =
      (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s := by
    rw [setLIntegral_const, hB_vol, mul_comm ((ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s),
      ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top, one_mul]
  have hpt_z : ∀ z ∈ B,
      (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s ≤
        ENNReal.ofReal ((3 : ℝ) ^ s) *
          ((ENNReal.ofReal ‖hilbert1D η f z‖) ^ s +
           (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s +
           (8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s) := by
    intro z hz
    have hz_abs : |z - x| < ε / 2 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact (ENNReal.rpow_le_rpow (cotlar_1d_pointwise hp hε hη hηε hf x z hz_abs) hs0.le).trans
      (ennreal_add3_rpow_le _ _ _ hs0)
  have hm1 : AEMeasurable (fun z : ℝ => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) (volume.restrict B) :=
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      (hilbert1D_aestronglyMeasurable hf.aestronglyMeasurable).norm.aemeasurable).pow_const s).restrict
  have hm2 : AEMeasurable (fun z : ℝ => (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s) (volume.restrict B) :=
    ((ENNReal.measurable_ofReal.comp_aemeasurable
      (hilbert1D_aestronglyMeasurable hf₁_mem_s.aestronglyMeasurable).norm.aemeasurable).pow_const s).restrict
  have hterm1 : (ENNReal.ofReal ε)⁻¹ * ∫⁻ z in B, (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s ≤
      hlMax (fun z => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) x := by
    have h2 : 2 * (ε / 2) = ε := by ring
    have hle := le_iSup (fun r : {r : ℝ // 0 < r} =>
      (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ z in Set.Ioo (x - r.1) (x + r.1), (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s)
      ⟨ε / 2, by linarith⟩
    simpa only [hlMax, h2, B] using hle
  have hterm2 : (ENNReal.ofReal ε)⁻¹ * ∫⁻ z in B, (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s ≤
      (4 * Cs) * hlMax (fun t => (ENNReal.ofReal ‖f t‖) ^ s) x := by
    have hS₁_eq : S₁ = Set.Icc (x - 2 * ε) (x + 2 * ε) := by
      ext t; simp only [S₁, Set.mem_setOf_eq, Set.mem_Icc, abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hf₁_int : (∫⁻ t : ℝ, (ENNReal.ofReal ‖f₁ t‖) ^ s) =
        ∫⁻ t in Set.Ioo (x - 2 * ε) (x + 2 * ε), (ENNReal.ofReal ‖f t‖) ^ s := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← hS₁_eq, ← lintegral_indicator hS₁_m]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ S₁
      · simp [f₁, ht]
      · simp [f₁, ht, ENNReal.zero_rpow_of_pos hs0]
    have h4 : (ENNReal.ofReal ε)⁻¹ = 4 * (ENNReal.ofReal (2 * (2 * ε)))⁻¹ := by
      have h4eq : 2 * (2 * ε) = 4 * ε := by ring
      rw [h4eq, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat 4,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    calc (ENNReal.ofReal ε)⁻¹ * ∫⁻ z in B, (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s
        ≤ (ENNReal.ofReal ε)⁻¹ * ∫⁻ z : ℝ, (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ ≤ (ENNReal.ofReal ε)⁻¹ * (Cs * ∫⁻ t : ℝ, (ENNReal.ofReal ‖f₁ t‖) ^ s) :=
          mul_le_mul_right (hCs hη f₁ hf₁_mem_s) _
      _ = (4 * Cs) * ((ENNReal.ofReal (2 * (2 * ε)))⁻¹ *
            ∫⁻ t in Set.Ioo (x - 2 * ε) (x + 2 * ε), (ENNReal.ofReal ‖f t‖) ^ s) := by
          rw [hf₁_int, h4]; ring
      _ ≤ (4 * Cs) * hlMax (fun t => (ENNReal.ofReal ‖f t‖) ^ s) x :=
          mul_le_mul_right (le_iSup (fun r : {r : ℝ // 0 < r} =>
            (ENNReal.ofReal (2 * r.1))⁻¹ * ∫⁻ t in Set.Ioo (x - r.1) (x + r.1), (ENNReal.ofReal ‖f t‖) ^ s)
            ⟨2 * ε, by linarith⟩) _
  have hterm3 : (ENNReal.ofReal ε)⁻¹ * ∫⁻ _z in B, (8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s =
      ENNReal.ofReal ((8 : ℝ) ^ s) * (hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s := by
    rw [setLIntegral_const, hB_vol, mul_comm ((8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s),
      ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top,
      one_mul, ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.ofReal_ofNat 8,
      ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h24 : ENNReal.ofReal ((3 : ℝ) ^ s) * ENNReal.ofReal ((8 : ℝ) ^ s) = ENNReal.ofReal ((24 : ℝ) ^ s) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  calc (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s
      = (ENNReal.ofReal ε)⁻¹ * ∫⁻ _z in B, (ENNReal.ofReal ‖hilbert1D ε f x‖) ^ s := havg_eq.symm
    _ ≤ (ENNReal.ofReal ε)⁻¹ * ∫⁻ z in B,
          ENNReal.ofReal ((3 : ℝ) ^ s) *
            ((ENNReal.ofReal ‖hilbert1D η f z‖) ^ s +
             (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s +
             (8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hpt_z) _
    _ = ENNReal.ofReal ((3 : ℝ) ^ s) *
          (((ENNReal.ofReal ε)⁻¹ * ∫⁻ z in B, (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) +
           ((ENNReal.ofReal ε)⁻¹ * ∫⁻ z in B, (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s) +
           ((ENNReal.ofReal ε)⁻¹ * ∫⁻ _z in B, (8 * hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s)) := by
        have hm12 : AEMeasurable (fun z : ℝ => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s +
            (ENNReal.ofReal ‖hilbert1D η f₁ z‖) ^ s) (volume.restrict B) := hm1.add hm2
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left' hm12, lintegral_add_left' hm1]
        ring
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ s) *
          (hlMax (fun z => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) x +
           (4 * Cs) * hlMax (fun t => (ENNReal.ofReal ‖f t‖) ^ s) x +
           ENNReal.ofReal ((8 : ℝ) ^ s) * (hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s) := by
        rw [hterm3]
        gcongr
    _ = ENNReal.ofReal ((3 : ℝ) ^ s) * hlMax (fun z => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) x +
        ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs) * hlMax (fun t => (ENNReal.ofReal ‖f t‖) ^ s) x +
        ENNReal.ofReal ((24 : ℝ) ^ s) * (hlMax (fun t => ENNReal.ofReal ‖f t‖) x) ^ s := by
        rw [mul_add, mul_add, ← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ s)) (4 * Cs),
          ← mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ s)) (ENNReal.ofReal ((8 : ℝ) ^ s)), h24]

/-- 1D maximal Hilbert transform. -/
def hilbert1DMax (f : ℝ → ℂ) (x : ℝ) : ℝ≥0∞ :=
  ⨆ ε : {r : ℝ // 0 < r}, ENNReal.ofReal ‖hilbert1D ε.1 f x‖

/-- Continuity of ε ↦ hilbert1D ε f x on (0, ∞) for f ∈ L^p(ℝ, ℂ). -/
lemma continuousOn_hilbert1D_eps {p : ℝ} (hp : 1 < p) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : ℝ) :
    ContinuousOn (fun ε : ℝ => hilbert1D ε f x) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  refine Metric.continuous_iff.mpr fun ⟨ε, hε⟩ δ hδ => ?_
  -- Use sequential continuity on (0, ∞) via DCT
  have hε0 : 0 < ε := hε
  have hcontAt : ContinuousAt (fun ε : ℝ => hilbert1D ε f x) ε := by
    rw [Metric.continuousAt_iff]
    by_contra hnot
    push Not at hnot
    obtain ⟨η0, hη0, hseq⟩ := hnot
    have hex : ∀ n : ℕ, ∃ r : ℝ, dist r ε < min (ε / 2) (1 / ((n : ℝ) + 1)) ∧
        η0 ≤ dist (hilbert1D r f x) (hilbert1D ε f x) := fun n =>
      hseq (min (ε / 2) (1 / ((n : ℝ) + 1))) (lt_min (by linarith) (by positivity))
    choose r hr_dist hr_far using hex
    have hr_tend : Tendsto r atTop (𝓝 ε) := by
      rw [Metric.tendsto_atTop]
      intro a ha
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
      refine ⟨N, fun n hn => (hr_dist n).trans_le ((min_le_right _ _).trans ?_)⟩
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < a * (N : ℝ) := (div_lt_iff₀ ha).mp hN |> fun h => by linarith
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    have hr_ge : ∀ n : ℕ, ε / 2 ≤ r n := by
      intro n
      have h1 := (hr_dist n).trans_le (min_le_left _ _)
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    have hdom := hilbert1D_integrable (by linarith : 0 < ε / 2) hp hf x
    have hSx : ∀ s : ℝ, MeasurableSet {t : ℝ | s ≤ |x - t|} := fun s =>
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    have hlim : Tendsto (fun n : ℕ => hilbert1D (r n) f x) atTop (𝓝 (hilbert1D ε f x)) := by
      unfold hilbert1D
      simp_rw [← integral_indicator (hSx _)]
      refine tendsto_integral_of_dominated_convergence
        (fun t => ‖Set.indicator {t : ℝ | ε / 2 ≤ |x - t|} (fun t => f t / ((x - t : ℝ) : ℂ)) t‖)
        (fun n => (hilbert1D_integrable (by linarith [hr_ge n]) hp hf x).aestronglyMeasurable)
        hdom.norm (fun n => ae_of_all _ fun t => ?_) ?_
      · by_cases h1 : r n ≤ |x - t|
        · have h2 : ε / 2 ≤ |x - t| := (hr_ge n).trans h1
          simp [Set.indicator_of_mem (show t ∈ {t : ℝ | r n ≤ |x - t|} from h1),
            Set.indicator_of_mem (show t ∈ {t : ℝ | ε / 2 ≤ |x - t|} from h2)]
        · simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | r n ≤ |x - t|} from h1)]
      · have hnull : volume ({x - ε, x + ε} : Set ℝ) = 0 :=
          (Set.toFinite ({x - ε, x + ε} : Set ℝ)).measure_zero volume
        have hae : ∀ᵐ t : ℝ, t ∉ ({x - ε, x + ε} : Set ℝ) := by
          rw [ae_iff, show {t : ℝ | ¬ t ∉ ({x - ε, x + ε} : Set ℝ)} = {x - ε, x + ε} by ext t; simp; tauto, hnull]
        refine hae.mono fun t ht => ?_
        have hne_abs : |x - t| ≠ ε := by
          intro heq
          rcases (abs_eq hε0.le).mp heq with h1 | h1
          · exact ht (by simp; left; linarith)
          · exact ht (by simp; right; linarith)
        rcases lt_or_gt_of_ne hne_abs with hlt | hgt
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hr_tend.eventually (Ioi_mem_nhds hlt)] with n hn
          have h1 : ¬ r n ≤ |x - t| := not_le.mpr hn
          have h2 : ¬ ε ≤ |x - t| := not_le.mpr hlt
          simp [Set.indicator_of_notMem (show t ∉ {t : ℝ | r n ≤ |x - t|} from h1),
            Set.indicator_of_notMem (show t ∉ {t : ℝ | ε ≤ |x - t|} from h2)]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hr_tend.eventually (Iio_mem_nhds hgt)] with n hn
          have h1 : r n ≤ |x - t| := (Set.mem_Iio.mp hn).le
          have h2 : ε ≤ |x - t| := hgt.le
          simp [Set.indicator_of_mem (show t ∈ {t : ℝ | r n ≤ |x - t|} from h1),
            Set.indicator_of_mem (show t ∈ {t : ℝ | ε ≤ |x - t|} from h2)]
    have hclose := Metric.tendsto_atTop.mp hlim η0 hη0
    obtain ⟨N, hN⟩ := hclose
    exact not_lt_of_ge (hr_far N) (hN N le_rfl)
  obtain ⟨γ, hγ, hγ_ball⟩ := Metric.continuousAt_iff.mp hcontAt δ hδ
  exact ⟨γ, hγ, fun y hy => hγ_ball hy⟩

lemma hilbert1DMax_eq_iSup_rat {p : ℝ} (hp : 1 < p) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : ℝ) :
    hilbert1DMax f x = ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖hilbert1D (q.1 : ℝ) f x‖ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨ε, hε⟩ => ?_
    have hcont : ContinuousAt (fun r : ℝ => ENNReal.ofReal ‖hilbert1D r f x‖) ε :=
      (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.comp
        ((continuousOn_hilbert1D_eps hp hf x).continuousAt (Ioi_mem_nhds hε))
    refine le_of_forall_lt_imp_le_of_dense fun B hB => ?_
    have hmem : {r : ℝ | B < ENNReal.ofReal ‖hilbert1D r f x‖} ∈ 𝓝 ε :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds hB)
    have hinter : ({r : ℝ | B < ENNReal.ofReal ‖hilbert1D r f x‖} ∩ Set.Ioi 0) ∈ 𝓝 ε :=
      Filter.inter_mem hmem (Ioi_mem_nhds hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hinter
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε < ε + δ by linarith)
    have hq_mem : (q : ℝ) ∈ Metric.ball ε δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (hε.trans hq1)
    exact (hball hq_mem).1.le.trans (le_iSup (fun q : {q : ℚ // 0 < q} => ENNReal.ofReal ‖hilbert1D (q.1 : ℝ) f x‖) ⟨q, hq_pos⟩)
  · refine iSup_le fun ⟨q, hq⟩ => ?_
    exact le_iSup (fun r : {r : ℝ // 0 < r} => ENNReal.ofReal ‖hilbert1D r.1 f x‖) ⟨(q : ℝ), by exact_mod_cast hq⟩

lemma hilbert1DMax_aemeasurable {p : ℝ} (hp : 1 < p) {f : ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) :
    AEMeasurable (hilbert1DMax f) volume := by
  have heq : hilbert1DMax f = fun x => ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖hilbert1D (q.1 : ℝ) f x‖ :=
    funext (hilbert1DMax_eq_iSup_rat hp hf)
  rw [heq]
  exact AEMeasurable.iSup fun q =>
    ENNReal.measurable_ofReal.comp_aemeasurable (hilbert1D_aestronglyMeasurable hf.aestronglyMeasurable).norm.aemeasurable

/-- 1D Maximal Hilbert Transform L^p Bound for all 1 < p < ∞. -/
lemma hilbert1DMax_Lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : ℝ → ℂ), MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ x : ℝ, (hilbert1DMax f x) ^ p) ≤ C * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
  let s : ℝ := (1 + p) / 2
  have hs : 1 < s := by dsimp [s]; linarith
  have hsp : s < p := by dsimp [s]; linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hps_gt1 : 1 < p / s := by rw [one_lt_div hs0]; exact hsp
  have hps_pos : 0 < p / s := by positivity
  obtain ⟨Cs, hCs_lt, hCs⟩ := hilbert1D_Lp_bound hs
  obtain ⟨Cp, hCp_lt, hCp⟩ := hilbert1D_Lp_bound hp
  let Mps : ℝ≥0∞ := ENNReal.ofReal (6 * (p / s) * (2 : ℝ) ^ (p / s - 1) / (p / s - 1))
  let Mp : ℝ≥0∞ := ENNReal.ofReal (6 * p * (2 : ℝ) ^ (p - 1) / (p - 1))
  let K : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
    (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * Cp +
     (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps +
     ENNReal.ofReal ((24 : ℝ) ^ p) * Mp)
  have hK_lt : K < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩)
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hCp_lt
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hps_pos.le
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hCs_lt)).ne) ENNReal.ofReal_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  refine ⟨K, hK_lt, fun f hf => ?_⟩
  -- Enumerate positive rationals
  have hQ_inf : Infinite {q : ℚ // 0 < q} :=
    Infinite.of_injective (fun n : ℕ => ⟨(n + 1 : ℚ), by positivity⟩) (fun a b h => by
      have hv : (a : ℚ) + 1 = (b : ℚ) + 1 := congrArg Subtype.val h
      exact_mod_cast add_right_cancel hv)
  let eQ : ℕ ≃ {q : ℚ // 0 < q} := (Denumerable.ofEncodableOfInfinite {q : ℚ // 0 < q}).eqv.symm
  let GN : ℕ → ℝ → ℝ≥0∞ := fun N x =>
    ⨆ k ∈ Finset.range (N + 1), ENNReal.ofReal ‖hilbert1D ((eQ k).1 : ℝ) f x‖
  have hGN_mono : ∀ x : ℝ, Monotone (fun N => (GN N x) ^ p) := by
    intro x m n hmn
    refine ENNReal.rpow_le_rpow (iSup₂_le fun k hk => ?_) hp0.le
    exact le_iSup₂_of_le k (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1))) le_rfl
  have hGN_sup : ∀ x : ℝ, (hilbert1DMax f x) ^ p = ⨆ N : ℕ, (GN N x) ^ p := by
    intro x
    rw [hilbert1DMax_eq_iSup_rat hp hf x]
    have hsup1 : (⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖hilbert1D (q.1 : ℝ) f x‖) = ⨆ N : ℕ, GN N x := by
      refine le_antisymm ?_ (iSup_le fun N => iSup₂_le fun k _ =>
        le_iSup (fun q : {q : ℚ // 0 < q} => ENNReal.ofReal ‖hilbert1D (q.1 : ℝ) f x‖) (eQ k))
      refine iSup_le fun q => ?_
      exact le_iSup_of_le (eQ.symm q) (le_iSup₂_of_le (eQ.symm q) (Finset.mem_range.mpr (Nat.lt_succ_self _))
        (by simp))
    rw [hsup1]
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (le_iSup (fun N : ℕ => GN N x) N) hp0.le)
    have h1 : (⨆ N : ℕ, GN N x) ≤ (⨆ N : ℕ, (GN N x) ^ p) ^ (1 / p) := by
      refine iSup_le fun N => ?_
      calc GN N x = ((GN N x) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ (⨆ M : ℕ, (GN M x) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (le_iSup (fun M : ℕ => (GN M x) ^ p) N) (by positivity)
    calc (⨆ N : ℕ, GN N x) ^ p ≤ ((⨆ N : ℕ, (GN N x) ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
      _ = ⨆ N : ℕ, (GN N x) ^ p := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hGN_meas : ∀ N : ℕ, AEMeasurable (fun x : ℝ => (GN N x) ^ p) volume := fun N =>
    (AEMeasurable.iSup fun k => AEMeasurable.iSup fun _ =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hilbert1D_aestronglyMeasurable hf.aestronglyMeasurable).norm.aemeasurable).pow_const p
  rw [show (∫⁻ x : ℝ, (hilbert1DMax f x) ^ p) = ∫⁻ x : ℝ, ⨆ N : ℕ, (GN N x) ^ p from lintegral_congr hGN_sup,
    lintegral_iSup' hGN_meas (ae_of_all _ hGN_mono)]
  refine iSup_le fun N => ?_
  -- Choose η = (1/2) * min_{k ≤ N} (eQ k) > 0
  let η : ℝ := ((Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k => ((eQ k).1 : ℝ))) / 2
  have hη_pos : 0 < η := by
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k => ((eQ k).1 : ℝ))
    dsimp [η]
    rw [hk0]
    have hpos : (0 : ℝ) < ((eQ k0).1 : ℝ) := by exact_mod_cast (eQ k0).2
    linarith
  have hη_le : ∀ k ∈ Finset.range (N + 1), η ≤ ((eQ k).1 : ℝ) / 2 := fun k hk =>
    div_le_div_of_nonneg_right (Finset.inf'_le (fun k => ((eQ k).1 : ℝ)) hk) zero_le_two
  -- Replace f and H^η f by measurable versions for hlMax_strong
  let f' : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  let Hf' : ℝ → ℂ := (hilbert1D_aestronglyMeasurable hf.aestronglyMeasurable).mk (hilbert1D η f)
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hHf' : hilbert1D η f =ᵐ[volume] Hf' := (hilbert1D_aestronglyMeasurable hf.aestronglyMeasurable).ae_eq_mk
  have hhl_f : ∀ x, hlMax (fun t => ENNReal.ofReal ‖f t‖) x = hlMax (fun t => ENNReal.ofReal ‖f' t‖) x := fun x =>
    iSup_congr fun r => by congr 1; exact lintegral_congr_ae (ae_restrict_of_ae (hff'.mono fun _ h => by dsimp only; rw [h]))
  have hhl_fs : ∀ x, hlMax (fun t => (ENNReal.ofReal ‖f t‖) ^ s) x = hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x := fun x =>
    iSup_congr fun r => by congr 1; exact lintegral_congr_ae (ae_restrict_of_ae (hff'.mono fun _ h => by dsimp only; rw [h]))
  have hhl_Hfs : ∀ x, hlMax (fun z => (ENNReal.ofReal ‖hilbert1D η f z‖) ^ s) x =
      hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x := fun x =>
    iSup_congr fun r => by congr 1; exact lintegral_congr_ae (ae_restrict_of_ae (hHf'.mono fun _ h => by dsimp only; rw [h]))
  -- Pointwise bound on (GN N x)^p from cotlar_1d_Ls
  have hpt : ∀ x : ℝ, (GN N x) ^ p ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
        (ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s) +
         (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s) +
         ENNReal.ofReal ((24 : ℝ) ^ p) * (hlMax (fun t => ENNReal.ofReal ‖f' t‖) x) ^ p) := by
    intro x
    have hGs : (GN N x) ^ s ≤
        ENNReal.ofReal ((3 : ℝ) ^ s) * hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x +
        ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs) * hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x +
        ENNReal.ofReal ((24 : ℝ) ^ s) * (hlMax (fun t => ENNReal.ofReal ‖f' t‖) x) ^ s := by
      have hsup_s : (GN N x) ^ s = ⨆ k ∈ Finset.range (N + 1), (ENNReal.ofReal ‖hilbert1D ((eQ k).1 : ℝ) f x‖) ^ s := by
        dsimp [GN]
        refine le_antisymm ?_ (iSup₂_le fun k hk => ENNReal.rpow_le_rpow (le_iSup₂_of_le k hk le_rfl) hs0.le)
        have hfin_ne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        obtain ⟨k₀, hk₀, hmax⟩ := (Finset.range (N + 1)).exists_max_image
          (fun k => ENNReal.ofReal ‖hilbert1D ((eQ k).1 : ℝ) f x‖) hfin_ne
        have hle_max : (⨆ k ∈ Finset.range (N + 1), ENNReal.ofReal ‖hilbert1D ((eQ k).1 : ℝ) f x‖) ≤
            ENNReal.ofReal ‖hilbert1D ((eQ k₀).1 : ℝ) f x‖ := iSup₂_le hmax
        exact (ENNReal.rpow_le_rpow hle_max hs0.le).trans (le_iSup₂_of_le k₀ hk₀ le_rfl)
      rw [hsup_s]
      refine iSup₂_le fun k hk => ?_
      have hek_pos : (0 : ℝ) < ((eQ k).1 : ℝ) := by exact_mod_cast (eQ k).2
      have hc := cotlar_1d_Ls hs hsp hek_pos hη_pos (hη_le k hk) hCs hf x
      rwa [hhl_f x, hhl_fs x, hhl_Hfs x] at hc
    have hGp : (GN N x) ^ p = ((GN N x) ^ s) ^ (p / s) := by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
    rw [hGp]
    refine (ENNReal.rpow_le_rpow hGs hps_pos.le).trans ((ennreal_add3_rpow_le _ _ _ hps_pos).trans ?_)
    refine mul_le_mul_right (le_of_eq ?_) _
    have h3 : (ENNReal.ofReal ((3 : ℝ) ^ s)) ^ (p / s) = ENNReal.ofReal ((3 : ℝ) ^ p) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        mul_div_cancel₀ _ hs0.ne']
    have h24 : (ENNReal.ofReal ((24 : ℝ) ^ s)) ^ (p / s) = ENNReal.ofReal ((24 : ℝ) ^ p) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
        mul_div_cancel₀ _ hs0.ne']
    rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((3 : ℝ) ^ s)) _ hps_pos.le, h3,
      ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) _ hps_pos.le,
      ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((24 : ℝ) ^ s)) _ hps_pos.le, h24,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
  have hm_f' : Measurable (fun t : ℝ => ENNReal.ofReal ‖f' t‖) :=
    ENNReal.measurable_ofReal.comp hf.aestronglyMeasurable.stronglyMeasurable_mk.norm.measurable
  have hm_Hf' : Measurable (fun z : ℝ => (ENNReal.ofReal ‖Hf' z‖) ^ s) :=
    (ENNReal.measurable_ofReal.comp (hilbert1D_aestronglyMeasurable hf.aestronglyMeasurable).stronglyMeasurable_mk.norm.measurable).pow_const s
  have hhl1 : (∫⁻ x : ℝ, (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s)) ≤
      Mps * (Cp * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p) := by
    refine (hlMax_strong hm_Hf' hps_gt1).trans (mul_le_mul_right ?_ _)
    have heq : (∫⁻ x : ℝ, ((ENNReal.ofReal ‖Hf' x‖) ^ s) ^ (p / s)) =
        ∫⁻ x : ℝ, (ENNReal.ofReal ‖hilbert1D η f x‖) ^ p := by
      refine lintegral_congr_ae (hHf'.symm.mono fun x hx => ?_)
      dsimp only; rw [hx, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
    rw [heq]
    exact hCp hη_pos f hf
  have hhl2 : (∫⁻ x : ℝ, (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s)) ≤
      Mps * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
    refine (hlMax_strong (hm_f'.pow_const s) hps_gt1).trans (mul_le_mul_right (le_of_eq ?_) _)
    refine lintegral_congr_ae (hff'.symm.mono fun x hx => ?_)
    dsimp only; rw [hx, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
  have hhl3 : (∫⁻ x : ℝ, (hlMax (fun t => ENNReal.ofReal ‖f' t‖) x) ^ p) ≤
      Mp * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
    refine (hlMax_strong hm_f' hp).trans (mul_le_mul_right (le_of_eq ?_) _)
    exact lintegral_congr_ae (hff'.symm.mono fun x hx => by dsimp only; rw [hx])
  calc (∫⁻ x : ℝ, (GN N x) ^ p)
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
          (ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s) +
           (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s) +
           ENNReal.ofReal ((24 : ℝ) ^ p) * (hlMax (fun t => ENNReal.ofReal ‖f' t‖) x) ^ p) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
          (ENNReal.ofReal ((3 : ℝ) ^ p) * (∫⁻ x : ℝ, (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s)) +
           (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (∫⁻ x : ℝ, (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s)) +
           ENNReal.ofReal ((24 : ℝ) ^ p) * (∫⁻ x : ℝ, (hlMax (fun t => ENNReal.ofReal ‖f' t‖) x) ^ p)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have m1 : Measurable (fun x => ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s)) :=
          measurable_const.mul ((measurable_hlMax hm_Hf').pow_const _)
        have m2 : Measurable (fun x => (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) *
            (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s)) :=
          measurable_const.mul ((measurable_hlMax (hm_f'.pow_const s)).pow_const _)
        have m12 : Measurable (fun x => ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s) +
            (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) *
              (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s)) := m1.add m2
        rw [lintegral_add_left m12, lintegral_add_left m1,
          lintegral_const_mul _ ((measurable_hlMax hm_Hf').pow_const _),
          lintegral_const_mul _ ((measurable_hlMax (hm_f'.pow_const s)).pow_const _),
          lintegral_const_mul _ ((measurable_hlMax hm_f').pow_const _)]
    _ ≤ K * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
        dsimp [K]
        have hstep : ENNReal.ofReal ((3 : ℝ) ^ p) * (∫⁻ x : ℝ, (hlMax (fun z => (ENNReal.ofReal ‖Hf' z‖) ^ s) x) ^ (p / s)) +
            (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (∫⁻ x : ℝ, (hlMax (fun t => (ENNReal.ofReal ‖f' t‖) ^ s) x) ^ (p / s)) +
            ENNReal.ofReal ((24 : ℝ) ^ p) * (∫⁻ x : ℝ, (hlMax (fun t => ENNReal.ofReal ‖f' t‖) x) ^ p) ≤
            (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * Cp +
             (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps +
             ENNReal.ofReal ((24 : ℝ) ^ p) * Mp) * (∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p) := by
          have h1 := mul_le_mul_right hhl1 (ENNReal.ofReal ((3 : ℝ) ^ p))
          have h2 := mul_le_mul_right hhl2 ((ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s))
          have h3 := mul_le_mul_right hhl3 (ENNReal.ofReal ((24 : ℝ) ^ p))
          calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * (Mps * (Cp * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p)) +
                  (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (Mps * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p) +
                  ENNReal.ofReal ((24 : ℝ) ^ p) * (Mp * ∫⁻ x : ℝ, (ENNReal.ofReal ‖f x‖) ^ p) :=
                add_le_add (add_le_add h1 h2) h3
            _ = _ := by ring
        conv_rhs => rw [mul_assoc]
        exact mul_le_mul_right hstep _

/-! ### Stage 4: 2D Rectangular Maximal Hilbert Transforms and Final Assembly -/

lemma truncated_integrable {p δ ε : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hε : 0 < ε)
    {f : ℝ × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ × ℝ) :
    Integrable (Set.indicator {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|}
      (fun y : ℝ × ℝ => f y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ))) := by
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp [q]; rw [one_lt_div (sub_pos.mpr hp)]; linarith
  have hq0 : 0 < q := by linarith
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
    have hr : p.HolderConjugate q := by
      refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
      dsimp [q]; field_simp [(sub_pos.mpr hp).ne']; ring
    exact ENNReal.holderConjugate_iff.mpr (by
      rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_inv_of_pos hq0,
        ← ENNReal.ofReal_add (by positivity) (by positivity), hr.inv_add_inv_eq_one, ENNReal.ofReal_one])
  let S : Set (ℝ × ℝ) := {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|}
  have hS_m : MeasurableSet S :=
    (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable).inter
      (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable)
  let K : ℝ × ℝ → ℂ := Set.indicator S (fun y => (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)⁻¹)
  have hK_mem : MemLp K (ENNReal.ofReal q) volume := by
    have hK_sm : StronglyMeasurable K :=
      ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).mul
        (continuous_const.sub continuous_snd))).measurable.inv.stronglyMeasurable).indicator hS_m
    refine ⟨hK_sm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, lintegral_prod]
    swap
    · exact (hK_sm.enorm.pow_const q).aemeasurable
    have hsplit : ∀ y : ℝ × ℝ,
        ‖K y‖ₑ ^ q =
          Set.indicator {u : ℝ | δ ≤ |x.1 - u|} (fun u => (ENNReal.ofReal |x.1 - u|⁻¹) ^ q) y.1 *
          Set.indicator {v : ℝ | ε ≤ |x.2 - v|} (fun v => (ENNReal.ofReal |x.2 - v|⁻¹) ^ q) y.2 := by
      intro ⟨y1, y2⟩
      by_cases h1 : δ ≤ |x.1 - y1| <;> by_cases h2 : ε ≤ |x.2 - y2|
      · simp only [K, S, Set.indicator_of_mem (show (y1, y2) ∈ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from ⟨h1, h2⟩),
          Set.indicator_of_mem (show y1 ∈ {u : ℝ | δ ≤ |x.1 - u|} from h1),
          Set.indicator_of_mem (show y2 ∈ {v : ℝ | ε ≤ |x.2 - v|} from h2),
          ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_inv,
          ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)), ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      · simp [K, S, h1, h2, ENNReal.zero_rpow_of_pos hq0]
      · simp [K, S, h1, h2, ENNReal.zero_rpow_of_pos hq0]
      · simp [K, S, h1, h2, ENNReal.zero_rpow_of_pos hq0]
    simp_rw [hsplit]
    have hS1_m : MeasurableSet {u : ℝ | δ ≤ |x.1 - u|} :=
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    have hS2_m : MeasurableSet {v : ℝ | ε ≤ |x.2 - v|} :=
      measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
    have hinner : ∀ y1 : ℝ,
        (∫⁻ y2 : ℝ, Set.indicator {u : ℝ | δ ≤ |x.1 - u|} (fun u => (ENNReal.ofReal |x.1 - u|⁻¹) ^ q) y1 *
          Set.indicator {v : ℝ | ε ≤ |x.2 - v|} (fun v => (ENNReal.ofReal |x.2 - v|⁻¹) ^ q) y2) =
        Set.indicator {u : ℝ | δ ≤ |x.1 - u|} (fun u => (ENNReal.ofReal |x.1 - u|⁻¹) ^ q) y1 *
          ∫⁻ y2 in {v : ℝ | ε ≤ |x.2 - v|}, (ENNReal.ofReal |x.2 - y2|⁻¹) ^ q := by
      intro y1
      rw [lintegral_const_mul' _ _ (by
        by_cases h1 : δ ≤ |x.1 - y1|
        · simp only [Set.indicator_of_mem (show y1 ∈ {u : ℝ | δ ≤ |x.1 - u|} from h1)]
          exact ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
        · simp [Set.indicator_of_notMem (show y1 ∉ {u : ℝ | δ ≤ |x.1 - u|} from h1)]),
        lintegral_indicator hS2_m]
    simp_rw [hinner]
    rw [lintegral_mul_const' _ _ (lintegral_inv_abs_rpow_outside hε hq x.2).ne,
      lintegral_indicator hS1_m]
    exact ENNReal.mul_lt_top (lintegral_inv_abs_rpow_outside hδ hq x.1)
      (lintegral_inv_abs_rpow_outside hε hq x.2)
  have hmul : Integrable (fun y : ℝ × ℝ => f y * K y) :=
    hf.integrable_mul hK_mem (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
  refine hmul.congr (ae_of_all _ fun y => ?_)
  change f y * K y = Set.indicator S (fun y => f y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)) y
  by_cases hy : y ∈ S
  · simp only [K, Set.indicator_of_mem hy, div_eq_mul_inv]
  · simp only [K, Set.indicator_of_notMem hy, mul_zero]

lemma truncated_aestronglyMeasurable {δ ε : ℝ} {f : ℝ × ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (OMA.S_mo_198471.truncated f δ ε) volume := by
  let f' : ℝ × ℝ → ℂ := hf.mk f
  have hf'_sm : StronglyMeasurable f' := hf.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hf.ae_eq_mk
  let S_prod : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {u | δ ≤ |u.1.1 - u.2.1| ∧ ε ≤ |u.1.2 - u.2.2|}
  have hS_prod_m : MeasurableSet S_prod :=
    (measurableSet_le measurable_const (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd))).measurable).inter
    (measurableSet_le measurable_const (continuous_abs.comp ((continuous_snd.comp continuous_fst).sub
      (continuous_snd.comp continuous_snd))).measurable)
  have hker_sm : StronglyMeasurable (Function.uncurry fun (x y : ℝ × ℝ) =>
      Set.indicator {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|}
        (fun y => f' y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)) y) := by
    have heq : (Function.uncurry fun (x y : ℝ × ℝ) =>
        Set.indicator {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|}
          (fun y => f' y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)) y) =
        Set.indicator S_prod (fun u => f' u.2 / (((u.1.1 - u.2.1) * (u.1.2 - u.2.2) : ℝ) : ℂ)) := by
      ext ⟨x, y⟩; by_cases h : δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2| <;> simp [S_prod, h]
    rw [heq]
    refine StronglyMeasurable.indicator ?_ hS_prod_m
    exact (hf'_sm.comp_measurable measurable_snd).mul
      ((Complex.continuous_ofReal.comp
        (((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).mul
         ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))).measurable.inv.stronglyMeasurable)
  refine (hker_sm.integral_prod_right (ν := volume)).aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
  dsimp only
  unfold OMA.S_mo_198471.truncated
  have hSx : MeasurableSet {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} :=
    (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable).inter
      (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable)
  rw [← integral_indicator hSx]
  exact integral_congr_ae (hff'.symm.mono fun y hy => by
    by_cases h : δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2| <;> simp [h, hy])

/-- Continuity of (δ, ε) ↦ truncated f δ ε x on (0, ∞) × (0, ∞). -/
lemma continuousAt_truncated_cutoffs {p δ ε : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hε : 0 < ε)
    {f : ℝ × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ × ℝ) :
    ContinuousAt (fun q : ℝ × ℝ => OMA.S_mo_198471.truncated f q.1 q.2 x) (δ, ε) := by
  rw [Metric.continuousAt_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨η0, hη0, hseq⟩ := hnot
  let r0 : ℝ := min (δ / 2) (ε / 2)
  have hr0 : 0 < r0 := lt_min (by linarith) (by linarith)
  have hex : ∀ n : ℕ, ∃ q : ℝ × ℝ, dist q (δ, ε) < min r0 (1 / ((n : ℝ) + 1)) ∧
      η0 ≤ dist (OMA.S_mo_198471.truncated f q.1 q.2 x) (OMA.S_mo_198471.truncated f δ ε x) := fun n =>
    hseq (min r0 (1 / ((n : ℝ) + 1))) (lt_min hr0 (by positivity))
  choose q hq_dist hq_far using hex
  have hq_tend : Tendsto q atTop (𝓝 (δ, ε)) := by
    rw [Metric.tendsto_atTop]
    intro a ha
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
    refine ⟨N, fun n hn => (hq_dist n).trans_le ((min_le_right _ _).trans ?_)⟩
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < a * (N : ℝ) := (div_lt_iff₀ ha).mp hN |> fun h => by linarith
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hq1_tend : Tendsto (fun n => (q n).1) atTop (𝓝 δ) := continuous_fst.continuousAt.tendsto.comp hq_tend
  have hq2_tend : Tendsto (fun n => (q n).2) atTop (𝓝 ε) := continuous_snd.continuousAt.tendsto.comp hq_tend
  have hq_ge : ∀ n : ℕ, δ / 2 ≤ (q n).1 ∧ ε / 2 ≤ (q n).2 := by
    intro n
    have h1 := (hq_dist n).trans_le (min_le_left _ _)
    have hd1 : dist (q n).1 δ < δ / 2 := (le_max_left _ _).trans_lt (h1.trans_le (min_le_left _ _))
    have hd2 : dist (q n).2 ε < ε / 2 := (le_max_right _ _).trans_lt (h1.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    exact ⟨by linarith, by linarith⟩
  have hdom := truncated_integrable hp (by linarith : 0 < δ / 2) (by linarith : 0 < ε / 2) hf x
  have hS : ∀ a b : ℝ, MeasurableSet {y : ℝ × ℝ | a ≤ |x.1 - y.1| ∧ b ≤ |x.2 - y.2|} := fun a b =>
    (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable).inter
      (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable)
  have hlim : Tendsto (fun n : ℕ => OMA.S_mo_198471.truncated f (q n).1 (q n).2 x) atTop
      (𝓝 (OMA.S_mo_198471.truncated f δ ε x)) := by
    unfold OMA.S_mo_198471.truncated
    simp_rw [← integral_indicator (hS _ _)]
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖Set.indicator {y : ℝ × ℝ | δ / 2 ≤ |x.1 - y.1| ∧ ε / 2 ≤ |x.2 - y.2|}
        (fun y => f y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)) y‖)
      (fun n => (truncated_integrable hp (by linarith [(hq_ge n).1]) (by linarith [(hq_ge n).2]) hf x).aestronglyMeasurable)
      hdom.norm (fun n => ae_of_all _ fun y => ?_) ?_
    · by_cases h1 : (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|
      · have h2 : δ / 2 ≤ |x.1 - y.1| ∧ ε / 2 ≤ |x.2 - y.2| :=
          ⟨(hq_ge n).1.trans h1.1, (hq_ge n).2.trans h1.2⟩
        simp [Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|} from h1),
          Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | δ / 2 ≤ |x.1 - y.1| ∧ ε / 2 ≤ |x.2 - y.2|} from h2)]
      · simp [Set.indicator_of_notMem (show y ∉ {y : ℝ × ℝ | (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|} from h1)]
    · -- Boundary lines have 2D Lebesgue measure 0
      let B1 : Set (ℝ × ℝ) := ({x.1 - δ, x.1 + δ} : Set ℝ) ×ˢ (Set.univ : Set ℝ)
      let B2 : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ ({x.2 - ε, x.2 + ε} : Set ℝ)
      have hB1 : volume B1 = 0 := by
        change (volume.prod volume) B1 = 0
        rw [Measure.prod_prod, (Set.toFinite ({x.1 - δ, x.1 + δ} : Set ℝ)).measure_zero volume, zero_mul]
      have hB2 : volume B2 = 0 := by
        change (volume.prod volume) B2 = 0
        rw [Measure.prod_prod, (Set.toFinite ({x.2 - ε, x.2 + ε} : Set ℝ)).measure_zero volume, mul_zero]
      have hae : ∀ᵐ y : ℝ × ℝ, y ∉ B1 ∪ B2 := by
        rw [ae_iff, show {y : ℝ × ℝ | ¬ y ∉ B1 ∪ B2} = B1 ∪ B2 by ext y; simp; tauto]
        exact le_antisymm ((measure_union_le B1 B2).trans (by rw [hB1, hB2, add_zero])) bot_le
      refine hae.mono fun y hy => ?_
      have hne1 : |x.1 - y.1| ≠ δ := by
        intro heq; rcases (abs_eq hδ.le).mp heq with h | h
        · exact hy (Or.inl ⟨by simp; left; linarith, trivial⟩)
        · exact hy (Or.inl ⟨by simp; right; linarith, trivial⟩)
      have hne2 : |x.2 - y.2| ≠ ε := by
        intro heq; rcases (abs_eq hε.le).mp heq with h | h
        · exact hy (Or.inr ⟨trivial, by simp; left; linarith⟩)
        · exact hy (Or.inr ⟨trivial, by simp; right; linarith⟩)
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hq1_tend.eventually (Ioi_mem_nhds hlt1)] with n hn
        have h1 : ¬ ((q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|) := fun h => not_le.mpr hn h.1
        have h2 : ¬ (δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|) := fun h => not_le.mpr hlt1 h.1
        simp [Set.indicator_of_notMem (show y ∉ {y : ℝ × ℝ | (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|} from h1),
          Set.indicator_of_notMem (show y ∉ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from h2)]
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hq2_tend.eventually (Ioi_mem_nhds hlt2)] with n hn
          have h1 : ¬ ((q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|) := fun h => not_le.mpr hn h.2
          have h2 : ¬ (δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|) := fun h => not_le.mpr hlt2 h.2
          simp [Set.indicator_of_notMem (show y ∉ {y : ℝ × ℝ | (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|} from h1),
            Set.indicator_of_notMem (show y ∉ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from h2)]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hq1_tend.eventually (Iio_mem_nhds hgt1), hq2_tend.eventually (Iio_mem_nhds hgt2)] with n hn1 hn2
          have h1 : (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2| := ⟨(Set.mem_Iio.mp hn1).le, (Set.mem_Iio.mp hn2).le⟩
          have h2 : δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2| := ⟨hgt1.le, hgt2.le⟩
          simp [Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | (q n).1 ≤ |x.1 - y.1| ∧ (q n).2 ≤ |x.2 - y.2|} from h1),
            Set.indicator_of_mem (show y ∈ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from h2)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim η0 hη0
  exact not_lt_of_ge (hq_far N) (hN N le_rfl)

lemma commonCutoff_eq_iSup_rat {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : ℝ × ℝ) :
    OMA.S_mo_198471.commonCutoff f x =
      ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖OMA.S_mo_198471.truncated f (q.1 : ℝ) (q.1 : ℝ) x‖ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨ε, hε⟩ => ?_
    have hdiag : ContinuousAt (fun r : ℝ => (r, r)) ε := (continuous_id.prodMk continuous_id).continuousAt
    have hcont0 : ContinuousAt (fun r : ℝ => OMA.S_mo_198471.truncated f r r x) ε :=
      (continuousAt_truncated_cutoffs hp hε hε hf x).comp_of_eq hdiag rfl
    have hcont : ContinuousAt (fun r : ℝ => ENNReal.ofReal ‖OMA.S_mo_198471.truncated f r r x‖) ε :=
      (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.comp hcont0
    refine le_of_forall_lt_imp_le_of_dense fun B hB => ?_
    have hmem : ({r : ℝ | B < ENNReal.ofReal ‖OMA.S_mo_198471.truncated f r r x‖} ∩ Set.Ioi 0) ∈ 𝓝 ε :=
      Filter.inter_mem (hcont.preimage_mem_nhds (Ioi_mem_nhds hB)) (Ioi_mem_nhds hε)
    obtain ⟨γ, hγ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε < ε + γ by linarith)
    have hq_mem : (q : ℝ) ∈ Metric.ball ε γ := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    have hq_pos : (0 : ℚ) < q := by exact_mod_cast (hε.trans hq1)
    exact (hball hq_mem).1.le.trans (le_iSup (fun q : {q : ℚ // 0 < q} =>
      ENNReal.ofReal ‖OMA.S_mo_198471.truncated f (q.1 : ℝ) (q.1 : ℝ) x‖) ⟨q, hq_pos⟩)
  · refine iSup_le fun ⟨q, hq⟩ => ?_
    exact le_iSup (fun r : {r : ℝ // 0 < r} => ENNReal.ofReal ‖OMA.S_mo_198471.truncated f r.1 r.1 x‖)
      ⟨(q : ℝ), by exact_mod_cast hq⟩

lemma separateCutoffs_eq_iSup_rat {p : ℝ} (hp : 1 < p) {f : ℝ × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (x : ℝ × ℝ) :
    OMA.S_mo_198471.separateCutoffs f x =
      ⨆ q₁ : {q : ℚ // 0 < q}, ⨆ q₂ : {q : ℚ // 0 < q},
        ENNReal.ofReal ‖OMA.S_mo_198471.truncated f (q₁.1 : ℝ) (q₂.1 : ℝ) x‖ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨δ, hδ⟩ => iSup_le fun ⟨ε, hε⟩ => ?_
    have hcont : ContinuousAt (fun u : ℝ × ℝ => ENNReal.ofReal ‖OMA.S_mo_198471.truncated f u.1 u.2 x‖) (δ, ε) :=
      (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.comp
        (continuousAt_truncated_cutoffs hp hδ hε hf x)
    refine le_of_forall_lt_imp_le_of_dense fun B hB => ?_
    have hmem : {u : ℝ × ℝ | B < ENNReal.ofReal ‖OMA.S_mo_198471.truncated f u.1 u.2 x‖} ∈ 𝓝 (δ, ε) :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds hB)
    obtain ⟨γ, hγ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    obtain ⟨q₁, hq1a, hq1b⟩ := exists_rat_btwn (show δ < δ + γ by linarith)
    obtain ⟨q₂, hq2a, hq2b⟩ := exists_rat_btwn (show ε < ε + γ by linarith)
    have hq_mem : ((q₁ : ℝ), (q₂ : ℝ)) ∈ Metric.ball (δ, ε) γ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hq1_pos : (0 : ℚ) < q₁ := by exact_mod_cast (hδ.trans hq1a)
    have hq2_pos : (0 : ℚ) < q₂ := by exact_mod_cast (hε.trans hq2a)
    exact (hball hq_mem).le.trans (le_iSup₂_of_le ⟨q₁, hq1_pos⟩ ⟨q₂, hq2_pos⟩ le_rfl)
  · refine iSup_le fun ⟨q₁, hq1⟩ => iSup_le fun ⟨q₂, hq2⟩ => ?_
    exact le_iSup₂_of_le ⟨(q₁ : ℝ), by exact_mod_cast hq1⟩ ⟨(q₂ : ℝ), by exact_mod_cast hq2⟩ le_rfl

/-- Exact Fubini factorization and commutation of 2D truncated Hilbert transform. -/
lemma truncated_eq_iterated_12 {p δ ε : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hε : 0 < ε)
    {f : ℝ × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ × ℝ) :
    OMA.S_mo_198471.truncated f δ ε x =
      hilbert1D δ (fun y₁ => hilbert1D ε (fun y₂ => f (y₁, y₂)) x.2) x.1 := by
  unfold OMA.S_mo_198471.truncated hilbert1D
  have hS : MeasurableSet {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} :=
    (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable).inter
      (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable)
  have hS1 : MeasurableSet {u : ℝ | δ ≤ |x.1 - u|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hS2 : MeasurableSet {v : ℝ | ε ≤ |x.2 - v|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  rw [← integral_indicator hS, ← integral_indicator hS1]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, integral_prod _ (truncated_integrable hp hδ hε hf x)]
  refine integral_congr_ae (ae_of_all _ fun y₁ => ?_)
  by_cases h1 : δ ≤ |x.1 - y₁|
  · simp only [Set.indicator_of_mem (show y₁ ∈ {u : ℝ | δ ≤ |x.1 - u|} from h1)]
    rw [← integral_indicator hS2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y₂ => ?_)
    by_cases h2 : ε ≤ |x.2 - y₂|
    · simp only [Set.indicator_of_mem (show (y₁, y₂) ∈ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from ⟨h1, h2⟩),
        Set.indicator_of_mem (show y₂ ∈ {v : ℝ | ε ≤ |x.2 - v|} from h2), Complex.ofReal_mul, div_div,
        mul_comm ((x.2 - y₂ : ℝ) : ℂ)]
    · simp [Set.indicator_of_notMem (show (y₁, y₂) ∉ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from fun h => h2 h.2),
        Set.indicator_of_notMem (show y₂ ∉ {v : ℝ | ε ≤ |x.2 - v|} from h2)]
  · simp only [Set.indicator_of_notMem (show y₁ ∉ {u : ℝ | δ ≤ |x.1 - u|} from h1)]
    have h0 : (fun y₂ : ℝ => Set.indicator {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|}
        (fun y => f y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)) (y₁, y₂)) = 0 := by
      ext y₂; exact Set.indicator_of_notMem (fun h => h1 h.1) _
    rw [h0]; simp

lemma truncated_eq_iterated_21 {p δ ε : ℝ} (hp : 1 < p) (hδ : 0 < δ) (hε : 0 < ε)
    {f : ℝ × ℝ → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) (x : ℝ × ℝ) :
    OMA.S_mo_198471.truncated f δ ε x =
      hilbert1D ε (fun y₂ => hilbert1D δ (fun y₁ => f (y₁, y₂)) x.1) x.2 := by
  unfold OMA.S_mo_198471.truncated hilbert1D
  have hS : MeasurableSet {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} :=
    (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable).inter
      (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable)
  have hS1 : MeasurableSet {u : ℝ | δ ≤ |x.1 - u|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hS2 : MeasurableSet {v : ℝ | ε ≤ |x.2 - v|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  rw [← integral_indicator hS, ← integral_indicator hS2]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, integral_prod_symm _ (truncated_integrable hp hδ hε hf x)]
  refine integral_congr_ae (ae_of_all _ fun y₂ => ?_)
  by_cases h2 : ε ≤ |x.2 - y₂|
  · simp only [Set.indicator_of_mem (show y₂ ∈ {v : ℝ | ε ≤ |x.2 - v|} from h2)]
    rw [← integral_indicator hS1, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun y₁ => ?_)
    by_cases h1 : δ ≤ |x.1 - y₁|
    · simp only [Set.indicator_of_mem (show (y₁, y₂) ∈ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from ⟨h1, h2⟩),
        Set.indicator_of_mem (show y₁ ∈ {u : ℝ | δ ≤ |x.1 - u|} from h1), Complex.ofReal_mul, div_div]
    · simp [Set.indicator_of_notMem (show (y₁, y₂) ∉ {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|} from fun h => h1 h.1),
        Set.indicator_of_notMem (show y₁ ∉ {u : ℝ | δ ≤ |x.1 - u|} from h1)]
  · simp only [Set.indicator_of_notMem (show y₂ ∉ {v : ℝ | ε ≤ |x.2 - v|} from h2)]
    have h0 : (fun y₁ : ℝ => Set.indicator {y : ℝ × ℝ | δ ≤ |x.1 - y.1| ∧ ε ≤ |x.2 - y.2|}
        (fun y => f y / (((x.1 - y.1) * (x.2 - y.2) : ℝ) : ℂ)) (y₁, y₂)) = 0 := by
      ext y₁; exact Set.indicator_of_notMem (fun h => h2 h.2) _
    rw [h0]; simp

/-- Main 2D L^p theorem for separateCutoffs and commonCutoff (all 1 < p < ∞). -/
lemma separateCutoffs_Lp_bound {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (f : ℝ × ℝ → ℂ), MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ x : ℝ × ℝ, (OMA.S_mo_198471.separateCutoffs f x) ^ p) ≤
        C * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f x‖) ^ p := by
  let s : ℝ := (1 + p) / 2
  have hs : 1 < s := by dsimp [s]; linarith
  have hsp : s < p := by dsimp [s]; linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hps_gt1 : 1 < p / s := by rw [one_lt_div hs0]; exact hsp
  have hps_pos : 0 < p / s := by positivity
  obtain ⟨Cs, hCs_lt, hCs⟩ := hilbert1D_Lp_bound hs
  obtain ⟨Cp, hCp_lt, hCp⟩ := hilbert1D_Lp_bound hp
  obtain ⟨Cmax, hCmax_lt, hCmax⟩ := hilbert1DMax_Lp_bound hp
  let Mps : ℝ≥0∞ := ENNReal.ofReal (6 * (p / s) * (2 : ℝ) ^ (p / s - 1) / (p / s - 1))
  let Mp : ℝ≥0∞ := ENNReal.ofReal (6 * p * (2 : ℝ) ^ (p - 1) / (p - 1))
  let C2 : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
    (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * Cmax * Cp +
     (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * Cmax +
     ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * Cmax)
  have hC2_lt : C2 < ⊤ := by
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨?_, ?_⟩, ?_⟩)
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hCmax_lt) hCp_lt
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hps_pos.le
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by norm_num) hCs_lt)).ne) ENNReal.ofReal_lt_top) hCmax_lt
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hCmax_lt
  refine ⟨C2, hC2_lt, fun f hf => ?_⟩
  -- Work with measurable representative f' of f (truncated f = truncated f' everywhere!)
  let f' : ℝ × ℝ → ℂ := hf.aestronglyMeasurable.mk f
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_mem : MemLp f' (ENNReal.ofReal p) volume := hf.ae_eq hff'
  have htrunc_eq : ∀ (δ ε : ℝ) (x : ℝ × ℝ),
      OMA.S_mo_198471.truncated f δ ε x = OMA.S_mo_198471.truncated f' δ ε x := by
    intro δ ε x
    unfold OMA.S_mo_198471.truncated
    exact setIntegral_congr_ae (by
      exact (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable).inter
        (measurableSet_le measurable_const (continuous_abs.comp (continuous_const.sub continuous_snd)).measurable))
      (hff'.mono fun y hy _ => by rw [hy])
  have hsep_eq : ∀ x, OMA.S_mo_198471.separateCutoffs f x = OMA.S_mo_198471.separateCutoffs f' x := fun x => by
    unfold OMA.S_mo_198471.separateCutoffs; simp_rw [htrunc_eq]
  have hrhs_eq : (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f x‖) ^ p) = ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p :=
    lintegral_congr_ae (hff'.mono fun x hx => by dsimp only; rw [hx])
  simp_rw [hsep_eq]; rw [hrhs_eq]
  have hf'_int_lt : ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p < ⊤ := by
    have hsn := hf'_mem.2
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le] at hsn
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have h1 : (∫⁻ x : ℝ × ℝ, ‖f' x‖ₑ ^ p) ^ (1 / p) = ⊤ := by
      have : (∫⁻ x : ℝ × ℝ, ‖f' x‖ₑ ^ p) = ⊤ := by simpa only [← ofReal_norm] using htop
      rw [this, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0)]
    exact lt_irrefl ⊤ (h1 ▸ hsn)
  -- Enumerate positive rationals
  have hQ_inf : Infinite {q : ℚ // 0 < q} :=
    Infinite.of_injective (fun n : ℕ => ⟨(n + 1 : ℚ), by positivity⟩) (fun a b h => by
      have hv : (a : ℚ) + 1 = (b : ℚ) + 1 := congrArg Subtype.val h
      exact_mod_cast add_right_cancel hv)
  let eQ : ℕ ≃ {q : ℚ // 0 < q} := (Denumerable.ofEncodableOfInfinite {q : ℚ // 0 < q}).eqv.symm
  let GN : ℕ → ℝ × ℝ → ℝ≥0∞ := fun N x =>
    ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1),
      ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' ((eQ i).1 : ℝ) ((eQ j).1 : ℝ) x‖
  have hGN_mono : ∀ x : ℝ × ℝ, Monotone (fun N => (GN N x) ^ p) := by
    intro x m n hmn
    refine ENNReal.rpow_le_rpow (iSup₂_le fun i hi => iSup₂_le fun j hj => ?_) hp0.le
    exact le_iSup₂_of_le i (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.add_le_add_right hmn 1)))
      (le_iSup₂_of_le j (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hmn 1))) le_rfl)
  have hGN_sup : ∀ x : ℝ × ℝ, (OMA.S_mo_198471.separateCutoffs f' x) ^ p = ⨆ N : ℕ, (GN N x) ^ p := by
    intro x
    rw [separateCutoffs_eq_iSup_rat hp hf'_mem x]
    have hsup1 : (⨆ q₁ : {q : ℚ // 0 < q}, ⨆ q₂ : {q : ℚ // 0 < q},
        ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' (q₁.1 : ℝ) (q₂.1 : ℝ) x‖) = ⨆ N : ℕ, GN N x := by
      refine le_antisymm ?_ (iSup_le fun N => iSup₂_le fun i _ => iSup₂_le fun j _ =>
        le_iSup₂_of_le (eQ i) (eQ j) le_rfl)
      refine iSup_le fun q₁ => iSup_le fun q₂ => ?_
      let M := max (eQ.symm q₁) (eQ.symm q₂)
      exact le_iSup_of_le M (le_iSup₂_of_le (eQ.symm q₁) (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left _ _)))
        (le_iSup₂_of_le (eQ.symm q₂) (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) (by simp)))
    rw [hsup1]
    refine le_antisymm ?_ (iSup_le fun N => ENNReal.rpow_le_rpow (le_iSup (fun N : ℕ => GN N x) N) hp0.le)
    have h1 : (⨆ N : ℕ, GN N x) ≤ (⨆ N : ℕ, (GN N x) ^ p) ^ (1 / p) := by
      refine iSup_le fun N => ?_
      calc GN N x = ((GN N x) ^ p) ^ (1 / p) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
        _ ≤ (⨆ M : ℕ, (GN M x) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (le_iSup (fun M : ℕ => (GN M x) ^ p) N) (by positivity)
    calc (⨆ N : ℕ, GN N x) ^ p ≤ ((⨆ N : ℕ, (GN N x) ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow h1 hp0.le
      _ = ⨆ N : ℕ, (GN N x) ^ p := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hGN_meas : ∀ N : ℕ, AEMeasurable (fun x : ℝ × ℝ => (GN N x) ^ p) volume := fun N =>
    (AEMeasurable.iSup fun i => AEMeasurable.iSup fun _ => AEMeasurable.iSup fun j => AEMeasurable.iSup fun _ =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (truncated_aestronglyMeasurable hf'_sm.aestronglyMeasurable).norm.aemeasurable).pow_const p
  rw [show (∫⁻ x : ℝ × ℝ, (OMA.S_mo_198471.separateCutoffs f' x) ^ p) = ∫⁻ x : ℝ × ℝ, ⨆ N : ℕ, (GN N x) ^ p from
      lintegral_congr hGN_sup,
    lintegral_iSup' hGN_meas (ae_of_all _ hGN_mono)]
  refine iSup_le fun N => ?_
  -- Choose η = (1/2) * min_{i ≤ N} (eQ i) > 0
  let η : ℝ := ((Finset.range (N + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun k => ((eQ k).1 : ℝ))) / 2
  have hη_pos : 0 < η := by
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun k => ((eQ k).1 : ℝ))
    dsimp [η]
    rw [hk0]
    have hpos : (0 : ℝ) < ((eQ k0).1 : ℝ) := by exact_mod_cast (eQ k0).2
    linarith
  have hη_le : ∀ i ∈ Finset.range (N + 1), η ≤ ((eQ i).1 : ℝ) / 2 := fun i hi =>
    div_le_div_of_nonneg_right (Finset.inf'_le (fun k => ((eQ k).1 : ℝ)) hi) zero_le_two
  -- Define 2D functions:
  -- H1_η(x1, x2) = hilbert1D η (fun y1 => f'(y1, x2)) x1
  -- H2_j(x1, x2) = hilbert1D (eQ j) (fun y2 => f'(x1, y2)) x2
  -- F2(x1, x2)   = ⨆ j ≤ N, ofReal ‖H2_j(x1, x2)‖   (dominated by hilbert1DMax (f'(x1, ·)) x2)
  -- G2(x1, x2)   = ⨆ j ≤ N, ofReal ‖truncated f' η (eQ j) (x1, x2)‖  (dominated by hilbert1DMax (H1_η(x1, ·)) x2)
  let H1η : ℝ × ℝ → ℂ := fun x => hilbert1D η (fun y₁ => f' (y₁, x.2)) x.1
  have hH1η_sm : StronglyMeasurable H1η := by
    have hS_m : MeasurableSet {u : (ℝ × ℝ) × ℝ | η ≤ |u.1.1 - u.2|} :=
      measurableSet_le measurable_const (continuous_abs.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).measurable
    have hker : StronglyMeasurable (Function.uncurry fun (x : ℝ × ℝ) (y₁ : ℝ) =>
        Set.indicator {t : ℝ | η ≤ |x.1 - t|} (fun t => f' (t, x.2) / ((x.1 - t : ℝ) : ℂ)) y₁) := by
      have heq : (Function.uncurry fun (x : ℝ × ℝ) (y₁ : ℝ) =>
          Set.indicator {t : ℝ | η ≤ |x.1 - t|} (fun t => f' (t, x.2) / ((x.1 - t : ℝ) : ℂ)) y₁) =
          Set.indicator {u : (ℝ × ℝ) × ℝ | η ≤ |u.1.1 - u.2|}
            (fun u => f' (u.2, u.1.2) / ((u.1.1 - u.2 : ℝ) : ℂ)) := by
        ext ⟨x, y₁⟩; by_cases h : η ≤ |x.1 - y₁| <;> simp [h]
      rw [heq]
      refine StronglyMeasurable.indicator ?_ hS_m
      exact (hf'_sm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
        ((Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_fst).sub continuous_snd)).measurable.inv.stronglyMeasurable)
    have hint := hker.integral_prod_right (ν := volume)
    have hfun_eq : (fun x : ℝ × ℝ => ∫ y₁ : ℝ, Set.indicator {t : ℝ | η ≤ |x.1 - t|}
        (fun t => f' (t, x.2) / ((x.1 - t : ℝ) : ℂ)) y₁) = H1η := by
      ext x; dsimp [H1η, hilbert1D]
      exact integral_indicator (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_const.sub continuous_id)).measurable)
    exact hfun_eq ▸ hint
  have hm_f'p : Measurable (fun x : ℝ × ℝ => (ENNReal.ofReal ‖f' x‖) ^ p) :=
    (ENNReal.measurable_ofReal.comp hf'_sm.norm.measurable).pow_const p
  have hm_H1ηp : Measurable (fun x : ℝ × ℝ => (ENNReal.ofReal ‖H1η x‖) ^ p) :=
    (ENNReal.measurable_ofReal.comp hH1η_sm.norm.measurable).pow_const p
  -- Slices of f' are in L^p(ℝ) for a.e. x1 (and a.e. x2)
  have hf'_ae_x1 : ∀ᵐ x₁ : ℝ, MemLp (fun y₂ : ℝ => f' (x₁, y₂)) (ENNReal.ofReal p) volume := by
    have hton : ∫⁻ x₁ : ℝ, ∫⁻ y₂ : ℝ, (ENNReal.ofReal ‖f' (x₁, y₂)‖) ^ p < ⊤ := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [← lintegral_prod _ hm_f'p.aemeasurable]
      exact hf'_int_lt
    refine (ae_lt_top hm_f'p.lintegral_prod_right' hton.ne).mono fun x₁ hx₁ => ?_
    refine ⟨(hf'_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simpa only [← ofReal_norm] using hx₁
  have hf'_ae_x2 : ∀ᵐ x₂ : ℝ, MemLp (fun y₁ : ℝ => f' (y₁, x₂)) (ENNReal.ofReal p) volume := by
    have hton : ∫⁻ x₂ : ℝ, ∫⁻ y₁ : ℝ, (ENNReal.ofReal ‖f' (y₁, x₂)‖) ^ p < ⊤ := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [← lintegral_prod_symm _ hm_f'p.aemeasurable]
      exact hf'_int_lt
    refine (ae_lt_top hm_f'p.lintegral_prod_left' hton.ne).mono fun x₂ hx₂ => ?_
    refine ⟨(hf'_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simpa only [← ofReal_norm] using hx₂
  -- H1η has L^p norm ≤ Cp * ‖f'‖_p^p, so a.e. x1-slice of H1η is in L^p(ℝ)!
  have hH1η_Lp : (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖H1η x‖) ^ p) ≤
      Cp * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, lintegral_prod_symm _ hm_H1ηp.aemeasurable,
      lintegral_prod_symm _ hm_f'p.aemeasurable,
      ← lintegral_const_mul' _ _ hCp_lt.ne]
    refine lintegral_mono_ae (hf'_ae_x2.mono fun x₂ hx₂ => ?_)
    exact hCp hη_pos (fun y₁ => f' (y₁, x₂)) hx₂
  have hH1η_ae_x1 : ∀ᵐ x₁ : ℝ, MemLp (fun y₂ : ℝ => H1η (x₁, y₂)) (ENNReal.ofReal p) volume := by
    have hton : ∫⁻ x₁ : ℝ, ∫⁻ y₂ : ℝ, (ENNReal.ofReal ‖H1η (x₁, y₂)‖) ^ p < ⊤ := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [← lintegral_prod _ hm_H1ηp.aemeasurable]
      exact lt_of_le_of_lt hH1η_Lp (ENNReal.mul_lt_top hCp_lt hf'_int_lt)
    refine (ae_lt_top hm_H1ηp.lintegral_prod_right' hton.ne).mono fun x₁ hx₁ => ?_
    refine ⟨(hH1η_sm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simpa only [← ofReal_norm] using hx₁
  -- For each j ≤ N, H2_j(y₁, x₂) = hilbert1D (eQ j) (f'(y₁, ·)) x₂ is strongly measurable on ℝ × ℝ
  -- and has finite L^p norm, so for a.e. x₂, y₁ ↦ H2_j(y₁, x₂) is in L^p(ℝ)!
  let H2 : ℕ → ℝ × ℝ → ℂ := fun j x => hilbert1D ((eQ j).1 : ℝ) (fun y₂ => f' (x.1, y₂)) x.2
  have hH2_sm : ∀ j : ℕ, StronglyMeasurable (H2 j) := by
    intro j
    have hS_m : MeasurableSet {u : (ℝ × ℝ) × ℝ | ((eQ j).1 : ℝ) ≤ |u.1.2 - u.2|} :=
      measurableSet_le measurable_const (continuous_abs.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).measurable
    have hker : StronglyMeasurable (Function.uncurry fun (x : ℝ × ℝ) (y₂ : ℝ) =>
        Set.indicator {t : ℝ | ((eQ j).1 : ℝ) ≤ |x.2 - t|} (fun t => f' (x.1, t) / ((x.2 - t : ℝ) : ℂ)) y₂) := by
      have heq : (Function.uncurry fun (x : ℝ × ℝ) (y₂ : ℝ) =>
          Set.indicator {t : ℝ | ((eQ j).1 : ℝ) ≤ |x.2 - t|} (fun t => f' (x.1, t) / ((x.2 - t : ℝ) : ℂ)) y₂) =
          Set.indicator {u : (ℝ × ℝ) × ℝ | ((eQ j).1 : ℝ) ≤ |u.1.2 - u.2|}
            (fun u => f' (u.1.1, u.2) / ((u.1.2 - u.2 : ℝ) : ℂ)) := by
        ext ⟨x, y₂⟩; by_cases h : ((eQ j).1 : ℝ) ≤ |x.2 - y₂| <;> simp [h]
      rw [heq]
      refine StronglyMeasurable.indicator ?_ hS_m
      exact (hf'_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((Complex.continuous_ofReal.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).measurable.inv.stronglyMeasurable)
    have hint := hker.integral_prod_right (ν := volume)
    have hfun_eq : (fun x : ℝ × ℝ => ∫ y₂ : ℝ, Set.indicator {t : ℝ | ((eQ j).1 : ℝ) ≤ |x.2 - t|}
        (fun t => f' (x.1, t) / ((x.2 - t : ℝ) : ℂ)) y₂) = H2 j := by
      ext x; dsimp [H2, hilbert1D]
      exact integral_indicator (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_const.sub continuous_id)).measurable)
    exact hfun_eq ▸ hint
  have hm_H2p : ∀ j : ℕ, Measurable (fun x : ℝ × ℝ => (ENNReal.ofReal ‖H2 j x‖) ^ p) := fun j =>
    (ENNReal.measurable_ofReal.comp (hH2_sm j).norm.measurable).pow_const p
  have hH2_ae_x2 : ∀ j : ℕ, ∀ᵐ x₂ : ℝ, MemLp (fun y₁ : ℝ => H2 j (y₁, x₂)) (ENNReal.ofReal p) volume := by
    intro j
    have hej_pos : (0 : ℝ) < ((eQ j).1 : ℝ) := by exact_mod_cast (eQ j).2
    have hLp : (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖H2 j x‖) ^ p) ≤
        Cp * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [hvol, lintegral_prod _ (hm_H2p j).aemeasurable,
        lintegral_prod _ hm_f'p.aemeasurable,
        ← lintegral_const_mul' _ _ hCp_lt.ne]
      refine lintegral_mono_ae (hf'_ae_x1.mono fun x₁ hx₁ => ?_)
      exact hCp hej_pos (fun y₂ => f' (x₁, y₂)) hx₁
    have hton : ∫⁻ x₂ : ℝ, ∫⁻ y₁ : ℝ, (ENNReal.ofReal ‖H2 j (y₁, x₂)‖) ^ p < ⊤ := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [← lintegral_prod_symm _ (hm_H2p j).aemeasurable]
      exact lt_of_le_of_lt hLp (ENNReal.mul_lt_top hCp_lt hf'_int_lt)
    refine (ae_lt_top (hm_H2p j).lintegral_prod_left' hton.ne).mono fun x₂ hx₂ => ?_
    refine ⟨((hH2_sm j).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
    simpa only [← ofReal_norm] using hx₂
  have hall_H2_ae : ∀ᵐ x₂ : ℝ, ∀ j ∈ Finset.range (N + 1),
      MemLp (fun y₁ : ℝ => H2 j (y₁, x₂)) (ENNReal.ofReal p) volume :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ => hH2_ae_x2 j
  -- Define measurable finite maxima in variable 2:
  let F2 : ℝ × ℝ → ℝ≥0∞ := fun x => ⨆ j ∈ Finset.range (N + 1), ENNReal.ofReal ‖H2 j x‖
  let G2 : ℝ × ℝ → ℝ≥0∞ := fun x =>
    ⨆ j ∈ Finset.range (N + 1), ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' η ((eQ j).1 : ℝ) x‖
  have hF2_m : Measurable F2 :=
    Measurable.iSup fun j => Measurable.iSup fun _ => ENNReal.measurable_ofReal.comp (hH2_sm j).norm.measurable
  have hG2_sm : ∀ j : ℕ, StronglyMeasurable (fun x : ℝ × ℝ => hilbert1D ((eQ j).1 : ℝ) (fun y₂ => H1η (x.1, y₂)) x.2) := by
    intro j
    have hS_m : MeasurableSet {u : (ℝ × ℝ) × ℝ | ((eQ j).1 : ℝ) ≤ |u.1.2 - u.2|} :=
      measurableSet_le measurable_const (continuous_abs.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).measurable
    have hker : StronglyMeasurable (Function.uncurry fun (x : ℝ × ℝ) (y₂ : ℝ) =>
        Set.indicator {t : ℝ | ((eQ j).1 : ℝ) ≤ |x.2 - t|} (fun t => H1η (x.1, t) / ((x.2 - t : ℝ) : ℂ)) y₂) := by
      have heq : (Function.uncurry fun (x : ℝ × ℝ) (y₂ : ℝ) =>
          Set.indicator {t : ℝ | ((eQ j).1 : ℝ) ≤ |x.2 - t|} (fun t => H1η (x.1, t) / ((x.2 - t : ℝ) : ℂ)) y₂) =
          Set.indicator {u : (ℝ × ℝ) × ℝ | ((eQ j).1 : ℝ) ≤ |u.1.2 - u.2|}
            (fun u => H1η (u.1.1, u.2) / ((u.1.2 - u.2 : ℝ) : ℂ)) := by
        ext ⟨x, y₂⟩; by_cases h : ((eQ j).1 : ℝ) ≤ |x.2 - y₂| <;> simp [h]
      rw [heq]
      refine StronglyMeasurable.indicator ?_ hS_m
      exact (hH1η_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((Complex.continuous_ofReal.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).measurable.inv.stronglyMeasurable)
    have hint := hker.integral_prod_right (ν := volume)
    have hfun_eq : (fun x : ℝ × ℝ => ∫ y₂ : ℝ, Set.indicator {t : ℝ | ((eQ j).1 : ℝ) ≤ |x.2 - t|}
        (fun t => H1η (x.1, t) / ((x.2 - t : ℝ) : ℂ)) y₂) =
        fun x : ℝ × ℝ => hilbert1D ((eQ j).1 : ℝ) (fun y₂ => H1η (x.1, y₂)) x.2 := by
      ext x; dsimp [hilbert1D]
      exact integral_indicator (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_const.sub continuous_id)).measurable)
    exact hfun_eq ▸ hint
  have hG2_eq : G2 = fun x => ⨆ j ∈ Finset.range (N + 1),
      ENNReal.ofReal ‖hilbert1D ((eQ j).1 : ℝ) (fun y₂ => H1η (x.1, y₂)) x.2‖ := by
    ext x; dsimp [G2]
    refine iSup_congr fun j => iSup_congr fun _ => ?_
    have hej_pos : (0 : ℝ) < ((eQ j).1 : ℝ) := by exact_mod_cast (eQ j).2
    rw [truncated_eq_iterated_21 hp hη_pos hej_pos hf'_mem x]
  have hG2_m : Measurable G2 := by
    rw [hG2_eq]
    exact Measurable.iSup fun j => Measurable.iSup fun _ =>
      ENNReal.measurable_ofReal.comp (hG2_sm j).norm.measurable
  -- For a.e. x₂ and every x₁, apply 1D L^s-Cotlar in variable 1!
  have hslice_bd : ∀ᵐ x₂ : ℝ, ∀ x₁ : ℝ,
      (GN N (x₁, x₂)) ^ p ≤
        ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
          (ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁) ^ (p / s) +
           (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁) ^ (p / s) +
           ENNReal.ofReal ((24 : ℝ) ^ p) * (hlMax (fun t₁ => F2 (t₁, x₂)) x₁) ^ p) := by
    refine hall_H2_ae.mono fun x₂ hx₂ x₁ => ?_
    have hGs : (GN N (x₁, x₂)) ^ s ≤
        ENNReal.ofReal ((3 : ℝ) ^ s) * hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁ +
        ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs) * hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁ +
        ENNReal.ofReal ((24 : ℝ) ^ s) * (hlMax (fun t₁ => F2 (t₁, x₂)) x₁) ^ s := by
      have hsup_s : (GN N (x₁, x₂)) ^ s =
          ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1),
            (ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' ((eQ i).1 : ℝ) ((eQ j).1 : ℝ) (x₁, x₂)‖) ^ s := by
        dsimp [GN]
        refine le_antisymm ?_ (iSup₂_le fun i hi => iSup₂_le fun j hj =>
          ENNReal.rpow_le_rpow (le_iSup₂_of_le i hi (le_iSup₂_of_le j hj le_rfl)) hs0.le)
        let P := (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))
        have hP_ne : P.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.succ_pos N), Finset.mem_range.mpr (Nat.succ_pos N)⟩⟩
        obtain ⟨⟨i₀, j₀⟩, hij₀, hmax⟩ := P.exists_max_image
          (fun p => ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' ((eQ p.1).1 : ℝ) ((eQ p.2).1 : ℝ) (x₁, x₂)‖) hP_ne
        have hle_max : (⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1),
            ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' ((eQ i).1 : ℝ) ((eQ j).1 : ℝ) (x₁, x₂)‖) ≤
            ENNReal.ofReal ‖OMA.S_mo_198471.truncated f' ((eQ i₀).1 : ℝ) ((eQ j₀).1 : ℝ) (x₁, x₂)‖ :=
          iSup₂_le fun i hi => iSup₂_le fun j hj => hmax (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
        rcases Finset.mem_product.mp hij₀ with ⟨hi₀, hj₀⟩
        exact (ENNReal.rpow_le_rpow hle_max hs0.le).trans (le_iSup₂_of_le i₀ hi₀ (le_iSup₂_of_le j₀ hj₀ le_rfl))
      rw [hsup_s]
      refine iSup₂_le fun i hi => iSup₂_le fun j hj => ?_
      have hei_pos : (0 : ℝ) < ((eQ i).1 : ℝ) := by exact_mod_cast (eQ i).2
      have hej_pos : (0 : ℝ) < ((eQ j).1 : ℝ) := by exact_mod_cast (eQ j).2
      rw [truncated_eq_iterated_12 hp hei_pos hej_pos hf'_mem (x₁, x₂)]
      have hcot := cotlar_1d_Ls hs hsp hei_pos hη_pos (hη_le i hi) hCs (hx₂ j hj) x₁
      refine hcot.trans (add_le_add (add_le_add ?_ ?_) ?_)
      · refine mul_le_mul_right (iSup_mono fun r => mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun z₁ _ => ?_) _) _
        rw [← truncated_eq_iterated_12 hp hη_pos hej_pos hf'_mem (z₁, x₂)]
        exact ENNReal.rpow_le_rpow (le_iSup₂_of_le j hj le_rfl) hs0.le
      · refine mul_le_mul_right (iSup_mono fun r => mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun t₁ _ => ?_) _) _
        exact ENNReal.rpow_le_rpow (le_iSup₂_of_le j hj le_rfl) hs0.le
      · refine mul_le_mul_right (ENNReal.rpow_le_rpow (iSup_mono fun r => mul_le_mul_right
          (setLIntegral_mono' measurableSet_Ioo fun t₁ _ => le_iSup₂_of_le j hj le_rfl) _) hs0.le) _
    have hGp : (GN N (x₁, x₂)) ^ p = ((GN N (x₁, x₂)) ^ s) ^ (p / s) := by
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
    rw [hGp]
    refine (ENNReal.rpow_le_rpow hGs hps_pos.le).trans ((ennreal_add3_rpow_le _ _ _ hps_pos).trans ?_)
    refine mul_le_mul_right (le_of_eq ?_) _
    have h3 : (ENNReal.ofReal ((3 : ℝ) ^ s)) ^ (p / s) = ENNReal.ofReal ((3 : ℝ) ^ p) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        mul_div_cancel₀ _ hs0.ne']
    have h24 : (ENNReal.ofReal ((24 : ℝ) ^ s)) ^ (p / s) = ENNReal.ofReal ((24 : ℝ) ^ p) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24),
        mul_div_cancel₀ _ hs0.ne']
    rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((3 : ℝ) ^ s)) _ hps_pos.le, h3,
      ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) _ hps_pos.le,
      ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal ((24 : ℝ) ^ s)) _ hps_pos.le, h24,
      ← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
  -- Integrate in x₁ using hlMax_strong, then integrate in x₂ using hilbert1DMax_Lp_bound + hilbert1D_Lp_bound!
  have hF2_Lp : (∫⁻ x : ℝ × ℝ, (F2 x) ^ p) ≤ Cmax * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hvol, lintegral_prod _ (hF2_m.pow_const p).aemeasurable,
      lintegral_prod _ hm_f'p.aemeasurable,
      ← lintegral_const_mul' _ _ hCmax_lt.ne]
    refine lintegral_mono_ae (hf'_ae_x1.mono fun x₁ hx₁ => ?_)
    refine (lintegral_mono fun x₂ => ENNReal.rpow_le_rpow (iSup₂_le fun j _ => ?_) hp0.le).trans
      (hCmax (fun y₂ => f' (x₁, y₂)) hx₁)
    exact le_iSup (fun r : {r : ℝ // 0 < r} => ENNReal.ofReal ‖hilbert1D r.1 (fun y₂ => f' (x₁, y₂)) x₂‖)
      ⟨((eQ j).1 : ℝ), by exact_mod_cast (eQ j).2⟩
  have hG2_Lp : (∫⁻ x : ℝ × ℝ, (G2 x) ^ p) ≤ Cmax * (Cp * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p) := by
    have h1 : (∫⁻ x : ℝ × ℝ, (G2 x) ^ p) ≤ Cmax * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖H1η x‖) ^ p := by
      have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
      rw [hvol, lintegral_prod _ (hG2_m.pow_const p).aemeasurable,
        lintegral_prod _ hm_H1ηp.aemeasurable,
        ← lintegral_const_mul' _ _ hCmax_lt.ne]
      refine lintegral_mono_ae (hH1η_ae_x1.mono fun x₁ hx₁ => ?_)
      refine (lintegral_mono fun x₂ => ENNReal.rpow_le_rpow ?_ hp0.le).trans
        (hCmax (fun y₂ => H1η (x₁, y₂)) hx₁)
      rw [hG2_eq]
      refine iSup₂_le fun j _ => ?_
      exact le_iSup (fun r : {r : ℝ // 0 < r} => ENNReal.ofReal ‖hilbert1D r.1 (fun y₂ => H1η (x₁, y₂)) x₂‖)
        ⟨((eQ j).1 : ℝ), by exact_mod_cast (eQ j).2⟩
    exact h1.trans (mul_le_mul_right hH1η_Lp _)
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, lintegral_prod_symm _ (hGN_meas N)]
  have hx2_step : ∀ᵐ x₂ : ℝ,
      (∫⁻ x₁ : ℝ, (GN N (x₁, x₂)) ^ p) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
          (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p) +
           (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p) +
           ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p)) := by
    refine hslice_bd.mono fun x₂ hx₂ => ?_
    have hmG : Measurable (fun z₁ : ℝ => (G2 (z₁, x₂)) ^ s) :=
      (hG2_m.comp (measurable_id.prodMk measurable_const)).pow_const s
    have hmF : Measurable (fun t₁ : ℝ => F2 (t₁, x₂)) :=
      hF2_m.comp (measurable_id.prodMk measurable_const)
    have h1 : (∫⁻ x₁ : ℝ, (hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁) ^ (p / s)) ≤
        Mps * ∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p := by
      refine (hlMax_strong hmG hps_gt1).trans (mul_le_mul_right (le_of_eq ?_) _)
      exact lintegral_congr fun x₁ => by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
    have h2 : (∫⁻ x₁ : ℝ, (hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁) ^ (p / s)) ≤
        Mps * ∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p := by
      refine (hlMax_strong (hmF.pow_const s) hps_gt1).trans (mul_le_mul_right (le_of_eq ?_) _)
      exact lintegral_congr fun x₁ => by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne']
    have h3 : (∫⁻ x₁ : ℝ, (hlMax (fun t₁ => F2 (t₁, x₂)) x₁) ^ p) ≤
        Mp * ∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p := hlMax_strong hmF hp
    calc (∫⁻ x₁ : ℝ, (GN N (x₁, x₂)) ^ p)
        ≤ ∫⁻ x₁ : ℝ, ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
            (ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁) ^ (p / s) +
             (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁) ^ (p / s) +
             ENNReal.ofReal ((24 : ℝ) ^ p) * (hlMax (fun t₁ => F2 (t₁, x₂)) x₁) ^ p) := lintegral_mono hx₂
      _ = ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
            (ENNReal.ofReal ((3 : ℝ) ^ p) * (∫⁻ x₁ : ℝ, (hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁) ^ (p / s)) +
             (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * (∫⁻ x₁ : ℝ, (hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁) ^ (p / s)) +
             ENNReal.ofReal ((24 : ℝ) ^ p) * (∫⁻ x₁ : ℝ, (hlMax (fun t₁ => F2 (t₁, x₂)) x₁) ^ p)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          have m1 : Measurable (fun x₁ => ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁) ^ (p / s)) :=
            measurable_const.mul ((measurable_hlMax hmG).pow_const _)
          have m2 : Measurable (fun x₁ => (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) *
              (hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁) ^ (p / s)) :=
            measurable_const.mul ((measurable_hlMax (hmF.pow_const s)).pow_const _)
          have m12 : Measurable (fun x₁ => ENNReal.ofReal ((3 : ℝ) ^ p) * (hlMax (fun z₁ => (G2 (z₁, x₂)) ^ s) x₁) ^ (p / s) +
              (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) *
                (hlMax (fun t₁ => (F2 (t₁, x₂)) ^ s) x₁) ^ (p / s)) := m1.add m2
          rw [lintegral_add_left m12, lintegral_add_left m1,
            lintegral_const_mul _ ((measurable_hlMax hmG).pow_const _),
            lintegral_const_mul _ ((measurable_hlMax (hmF.pow_const s)).pow_const _),
            lintegral_const_mul _ ((measurable_hlMax hmF).pow_const _)]
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
            (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p) +
             (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p) +
             ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p)) := by
          refine mul_le_mul_right ?_ _
          rw [mul_assoc (ENNReal.ofReal ((3 : ℝ) ^ p)), mul_assoc ((ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s)),
            mul_assoc (ENNReal.ofReal ((24 : ℝ) ^ p))]
          exact add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)) (mul_le_mul_right h3 _)
  have hm_intG : Measurable (fun x₂ : ℝ => ∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p) :=
    (hG2_m.pow_const p).lintegral_prod_left'
  have hm_intF : Measurable (fun x₂ : ℝ => ∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p) :=
    (hF2_m.pow_const p).lintegral_prod_left'
  calc (∫⁻ x₂ : ℝ, ∫⁻ x₁ : ℝ, (GN N (x₁, x₂)) ^ p)
      ≤ ∫⁻ x₂ : ℝ, ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
          (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p) +
           (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p) +
           ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p)) :=
        lintegral_mono_ae hx2_step
    _ = ENNReal.ofReal ((3 : ℝ) ^ (p / s)) *
          (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (∫⁻ x : ℝ × ℝ, (G2 x) ^ p) +
           (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (∫⁻ x : ℝ × ℝ, (F2 x) ^ p) +
           ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * (∫⁻ x : ℝ × ℝ, (F2 x) ^ p)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have hm1 : Measurable (fun x₂ : ℝ => ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * ∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p) :=
          measurable_const.mul hm_intG
        have hm2 : Measurable (fun x₂ : ℝ => (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * ∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p) :=
          measurable_const.mul hm_intF
        have hm12 : Measurable (fun x₂ : ℝ => ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (∫⁻ x₁ : ℝ, (G2 (x₁, x₂)) ^ p) +
            (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (∫⁻ x₁ : ℝ, (F2 (x₁, x₂)) ^ p)) :=
          hm1.add hm2
        rw [lintegral_add_left hm12, lintegral_add_left hm1,
          lintegral_const_mul (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps) hm_intG,
          lintegral_const_mul ((ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps) hm_intF,
          lintegral_const_mul (ENNReal.ofReal ((24 : ℝ) ^ p) * Mp) hm_intF,
          ← lintegral_prod_symm _ (hG2_m.pow_const p).aemeasurable,
          ← lintegral_prod_symm _ (hF2_m.pow_const p).aemeasurable]
        rfl
    _ ≤ C2 * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p := by
        dsimp [C2]
        have hstep : ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (∫⁻ x : ℝ × ℝ, (G2 x) ^ p) +
            (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (∫⁻ x : ℝ × ℝ, (F2 x) ^ p) +
            ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * (∫⁻ x : ℝ × ℝ, (F2 x) ^ p) ≤
            (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * Cmax * Cp +
             (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * Cmax +
             ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * Cmax) * (∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p) := by
          have h1 := mul_le_mul_right hG2_Lp (ENNReal.ofReal ((3 : ℝ) ^ p) * Mps)
          have h2 := mul_le_mul_right hF2_Lp ((ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps)
          have h3 := mul_le_mul_right hF2_Lp (ENNReal.ofReal ((24 : ℝ) ^ p) * Mp)
          calc _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * Mps * (Cmax * (Cp * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p)) +
                  (ENNReal.ofReal ((3 : ℝ) ^ s) * (4 * Cs)) ^ (p / s) * Mps * (Cmax * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p) +
                  ENNReal.ofReal ((24 : ℝ) ^ p) * Mp * (Cmax * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f' x‖) ^ p) :=
                add_le_add (add_le_add h1 h2) h3
            _ = _ := by ring
        conv_rhs => rw [mul_assoc]
        exact mul_le_mul_right hstep _

end

end OMA_mo_198471

theorem OMA.solution : type_of% @OMA.S_mo_198471.main := by
  intro p hp
  obtain ⟨C, hC_lt, hC⟩ := OMA_mo_198471.separateCutoffs_Lp_bound hp
  refine ⟨C, hC_lt, fun f hf => ?_⟩
  have hle : ∀ x : ℝ × ℝ, OMA.S_mo_198471.commonCutoff f x ≤ OMA.S_mo_198471.separateCutoffs f x := fun x =>
    iSup_le fun ε => le_iSup₂_of_le ε ε le_rfl
  have hcomm_m : AEMeasurable (OMA.S_mo_198471.commonCutoff f) MeasureTheory.volume := by
    have heq : OMA.S_mo_198471.commonCutoff f =
        fun x => ⨆ q : {q : ℚ // 0 < q}, ENNReal.ofReal ‖OMA.S_mo_198471.truncated f (q.1 : ℝ) (q.1 : ℝ) x‖ :=
      funext (OMA_mo_198471.commonCutoff_eq_iSup_rat hp hf)
    rw [heq]
    exact AEMeasurable.iSup fun q =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (OMA_mo_198471.truncated_aestronglyMeasurable hf.aestronglyMeasurable).norm.aemeasurable
  have hsep_m : AEMeasurable (OMA.S_mo_198471.separateCutoffs f) MeasureTheory.volume := by
    have heq : OMA.S_mo_198471.separateCutoffs f =
        fun x => ⨆ q₁ : {q : ℚ // 0 < q}, ⨆ q₂ : {q : ℚ // 0 < q},
          ENNReal.ofReal ‖OMA.S_mo_198471.truncated f (q₁.1 : ℝ) (q₂.1 : ℝ) x‖ :=
      funext (OMA_mo_198471.separateCutoffs_eq_iSup_rat hp hf)
    rw [heq]
    exact AEMeasurable.iSup fun q₁ => AEMeasurable.iSup fun q₂ =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        (OMA_mo_198471.truncated_aestronglyMeasurable hf.aestronglyMeasurable).norm.aemeasurable
  have hsep_bd := hC f hf
  have hcomm_bd : (∫⁻ x : ℝ × ℝ, (OMA.S_mo_198471.commonCutoff f x) ^ p) ≤
      C * ∫⁻ x : ℝ × ℝ, (ENNReal.ofReal ‖f x‖) ^ p :=
    (MeasureTheory.lintegral_mono fun x => ENNReal.rpow_le_rpow (hle x) (by linarith)).trans hsep_bd
  exact ⟨hcomm_m, hsep_m, hle, hcomm_bd, hsep_bd⟩
