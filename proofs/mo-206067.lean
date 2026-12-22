import OMAStatements.S_mo_206067

/-!
Express the Gaussian as a positive superposition of indicators of closed
balls. Lebesgue differentiation gives decay of the ball integrals after
division by the radius to the dimension. The Gaussian moment provides
an integrable bound for the superposition, so dominated convergence
gives the corresponding kernel estimate.
-/

open Filter MeasureTheory Set Metric
open scoped Topology

namespace OMA.S_mo_206067

noncomputable def gaussianWeight (u : ℝ) : ℝ := 2 * u * Real.exp (-(u ^ 2))

theorem gaussianWeight_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ gaussianWeight u :=
  mul_nonneg (mul_nonneg (by norm_num) hu) (Real.exp_nonneg _)

theorem gaussianWeight_pow_integrable (d : ℕ) :
    IntegrableOn (fun u : ℝ => gaussianWeight u * u ^ d) (Ioi 0) := by
  have hd : (-1 : ℝ) < ((d + 1 : ℕ) : ℝ) :=
    (show (-1 : ℝ) < 0 by norm_num).trans_le (by positivity)
  have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) hd).const_mul (2 : ℝ)
  have heq : (fun u : ℝ => gaussianWeight u * u ^ d) =
      (fun u : ℝ => 2 * (u ^ ((d + 1 : ℕ) : ℝ) * Real.exp (-1 * u ^ 2))) := by
    funext u
    simp only [gaussianWeight, Real.rpow_natCast, neg_mul, one_mul, pow_succ]
    ring
  rw [heq]
  exact h

theorem integral_gaussianWeight (a : ℝ) (ha : 0 ≤ a) :
    (∫ u in Ioi a, gaussianWeight u) = Real.exp (-(a ^ 2)) := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => -Real.exp (-(u ^ 2))) (gaussianWeight u) u := by
    have hbase : HasDerivAt (fun v : ℝ => -(v ^ 2)) (-(2 * u)) u := by
      have h := ((hasDerivAt_id u).pow 2).neg
      change HasDerivAt (fun v : ℝ => -(v ^ 2))
        (-((2 : ℝ) * u ^ (2 - 1 : ℕ) * 1)) u at h
      simpa only [Nat.reduceSub, pow_one, mul_one] using h
    have scalar : -(Real.exp (-(u ^ 2)) * -(2 * u)) = gaussianWeight u := by
      unfold gaussianWeight
      ring
    exact scalar ▸ hbase.exp.neg
  have hI : IntegrableOn gaussianWeight (Ioi a) := by
    have h := gaussianWeight_pow_integrable 0
    simp only [pow_zero, mul_one] at h
    exact h.mono_set (Ioi_subset_Ioi ha)
  have hq : Tendsto (fun u : ℝ => -(u ^ 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hlim : Tendsto (fun u : ℝ => -Real.exp (-(u ^ 2))) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp hq).neg
  simpa only [zero_sub, neg_neg] using
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => hd u) hI hlim

section Layers

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SigmaFinite μ]

theorem gaussian_ball_layers {x : E} {r : ℝ} (hr : 0 < r)
    {g : E → ℝ} (hg : Integrable g μ) :
    (∫ y, Real.exp (-((dist y x / r) ^ 2)) * g y ∂μ) =
      ∫ u in Ioi (0 : ℝ), gaussianWeight u * (∫ y in closedBall x (r * u), g y ∂μ) := by
  let ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let S : Set (E × ℝ) := {p | dist p.1 x ≤ r * p.2}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.dist measurable_const) (measurable_const.mul measurable_snd)
  let F : E × ℝ → ℝ := S.indicator (fun p => g p.1 * gaussianWeight p.2)
  have hw : Integrable gaussianWeight ν := by
    simpa only [ν, IntegrableOn, pow_zero, mul_one] using gaussianWeight_pow_integrable 0
  have hF : Integrable F (μ.prod ν) := (hg.mul_prod hw).indicator hS
  have hfst (y : E) :
      (∫ u, F (y, u) ∂ν) = Real.exp (-((dist y x / r) ^ 2)) * g y := by
    let a := dist y x / r
    have ha : 0 ≤ a := div_nonneg dist_nonneg hr.le
    have hfun : (fun u => F (y, u)) =
        (Ici a).indicator (fun u => g y * gaussianWeight u) := by
      funext u
      have hu : (y, u) ∈ S ↔ u ∈ Ici a := by
        change dist y x ≤ r * u ↔ a ≤ u
        rw [show a ≤ u ↔ dist y x ≤ u * r from div_le_iff₀ hr, mul_comm u r]
      simp only [F, indicator, hu]
    have hmeas : ν.restrict (Ici a) = (volume : Measure ℝ).restrict (Ioi a) := by
      rw [Measure.restrict_congr_set (μ := ν) Ioi_ae_eq_Ici.symm]
      dsimp only [ν]
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ha)]
    rw [hfun, integral_indicator measurableSet_Ici, hmeas, integral_const_mul,
      integral_gaussianWeight a ha, mul_comm]
  have hsnd (u : ℝ) :
      (∫ y, F (y, u) ∂μ) = gaussianWeight u * (∫ y in closedBall x (r * u), g y ∂μ) := by
    have hfun : (fun y => F (y, u)) =
        (closedBall x (r * u)).indicator (fun y => g y * gaussianWeight u) := by
      funext y
      simp only [F, indicator, S, mem_ofPred_eq, mem_closedBall]
    rw [hfun, integral_indicator isClosed_closedBall.measurableSet, integral_mul_const, mul_comm]
  simp_rw [← hfst, ← hsnd]
  exact integral_integral_swap hF

end Layers
end OMA.S_mo_206067

open Filter MeasureTheory Set Metric
open scoped Topology

namespace OMA.S_mo_206067

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure E} [SigmaFinite μ]

theorem gaussian_decay_of_small_balls {x : E} (d : ℕ)
    {g : E → ℝ} (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (hball : Tendsto (fun r : ℝ => (∫ y in closedBall x r, g y ∂μ) / r ^ d)
      (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun r : ℝ => (∫ y, Real.exp (-((dist y x / r) ^ 2)) * g y ∂μ) / r ^ d)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let mass : ℝ → ℝ := fun r => ∫ y in closedBall x r, g y ∂μ
  let ratio : ℝ → ℝ := fun r => mass r / r ^ d
  have hmass₀ (r : ℝ) : 0 ≤ mass r := setIntegral_nonneg isClosed_closedBall.measurableSet
    (fun y _ => hg₀ y)
  have hmassmono : Monotone mass := fun _ _ h =>
    setIntegral_mono_set hg.integrableOn (.of_forall hg₀) (closedBall_subset_closedBall h).eventuallyLE
  have hratio : Measurable ratio := hmassmono.measurable.div (measurable_id.pow_const d)
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ratio r < 1 :=
    (tendsto_order.mp hball).2 _ zero_lt_one
  obtain ⟨δ, hδ, hδsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  let B : ℝ := max 1 ((∫ y, g y ∂μ) / δ ^ d)
  have hB : ∀ {r : ℝ}, 0 < r → 0 ≤ ratio r ∧ ratio r ≤ B := by
    intro r hr
    refine ⟨div_nonneg (hmass₀ _) (by positivity), ?_⟩
    by_cases h : r < δ
    · exact (hδsmall ⟨hr, h⟩).le.trans (le_max_left _ _)
    · have hmass : mass r ≤ ∫ y, g y ∂μ :=
        setIntegral_le_integral hg (Filter.Eventually.of_forall hg₀)
      refine (div_le_div_of_nonneg_left (hmass₀ _) (pow_pos hδ _)
        (pow_le_pow_left₀ hδ.le (le_of_not_gt h) _)).trans ?_
      exact (div_le_div_of_nonneg_right hmass (pow_nonneg hδ.le _)).trans (le_max_right _ _)
  let ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun r u => gaussianWeight u * u ^ d * ratio (r * u)
  have hDCT : Tendsto (fun r => ∫ u, F r u ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 (∫ _u : ℝ, (0 : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ => gaussianWeight u * u ^ d * B)
    · exact .of_forall (fun r => ((by unfold gaussianWeight; fun_prop :
          Measurable (fun u : ℝ => gaussianWeight u * u ^ d)).mul
            (hratio.comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hb := hB (mul_pos hr hu)
      have hw : 0 ≤ gaussianWeight u * u ^ d :=
        mul_nonneg (gaussianWeight_nonneg hu.le) (pow_nonneg hu.le _)
      rw [show F r u = gaussianWeight u * u ^ d * ratio (r * u) by rfl,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hb.1)]
      exact mul_le_mul_of_nonneg_left hb.2 hw
    · exact (gaussianWeight_pow_integrable d).mul_const B
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hru : Tendsto (fun r : ℝ => r * u) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hid : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
            tendsto_id'.2 nhdsWithin_le_nhds
          simpa only [zero_mul] using hid.mul_const u
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact mul_pos hr hu
      simpa only [F, ratio, mass, Function.comp_def, mul_zero] using (hball.comp hru).const_mul (gaussianWeight u * u ^ d)
  simp only [integral_zero] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [gaussian_ball_layers hr hg, div_eq_mul_inv, ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only [F, ratio, mass]
  have hs : r ≠ 0 := ne_of_gt hr
  have hu₀ : u ≠ 0 := ne_of_gt hu
  rw [mul_pow]
  field_simp

end OMA.S_mo_206067

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace OMA.S_mo_206067

theorem ae_small_ball_error {d : ℕ} {Ω : Set (Point d)}
    {f : Point d → ℝ} (hf : Integrable f (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun r : ℝ =>
        (∫ y in closedBall x r, ‖f y - f x‖ ∂(volume.restrict Ω)) / r ^ d)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := (volume : Measure (Point d)).restrict Ω
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hf.locallyIntegrable]
    with x hx
  have havg := hx.comp (Besicovitch.tendsto_filterAt μ x)
  let V := (volume : Measure (Point d)).real (ball 0 1)
  have hlim : Tendsto (fun r : ℝ => (⨍ y in closedBall x r, ‖f y - f x‖ ∂μ) * V)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using havg.mul_const V
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg
      (setIntegral_nonneg isClosed_closedBall.measurableSet (fun _ _ => norm_nonneg _))
      (pow_pos hr d).le
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let J := closedBall x r
  have hm : μ J ≠ ∞ := ne_top_of_le_ne_top ((isCompact_closedBall x r).measure_lt_top (μ := (volume : Measure (Point d)))).ne
    (Measure.restrict_le_self J)
  have hmV : μ.real J ≤ r ^ d * V := by
    rw [show μ.real J = (volume : Measure (Point d)).real (J ∩ Ω) from
      measureReal_restrict_apply isClosed_closedBall.measurableSet]
    apply (measureReal_mono Set.inter_subset_left
      ((isCompact_closedBall x r).measure_lt_top (μ := (volume : Measure (Point d)))).ne).trans_eq
    simpa only [V, J, Point, finrank_euclideanSpace_fin] using
      (volume : Measure (Point d)).addHaar_real_closedBall x hr.le
  have havg₀ : 0 ≤ ⨍ y in J, ‖f y - f x‖ ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg isClosed_closedBall.measurableSet (fun _ _ => norm_nonneg _))
  change (∫ y in J, ‖f y - f x‖ ∂μ) / r ^ d ≤ (⨍ y in J, ‖f y - f x‖ ∂μ) * V
  rw [div_le_iff₀ (pow_pos hr _), ← measure_smul_setAverage _ hm, smul_eq_mul]
  calc
    μ.real J * (⨍ y in J, ‖f y - f x‖ ∂μ) ≤
        (r ^ d * V) * (⨍ y in J, ‖f y - f x‖ ∂μ) := mul_le_mul_of_nonneg_right hmV havg₀
    _ = (⨍ y in J, ‖f y - f x‖ ∂μ) * V * r ^ d := by ring

end OMA.S_mo_206067

open Filter MeasureTheory Set Metric OMA.S_mo_206067
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_206067.main := by
  intro d Ω _ hOpen hBound μ K C c hC hc hMeas hK hMass f hf
  have : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact hBound.measure_lt_top⟩
  have hfI := hf.integrable (by norm_num)
  filter_upwards [hMass, ae_small_ball_error hfI, ae_restrict_mem hOpen.measurableSet]
    with x hmx hball hx
  let g := fun y : Point d => ‖f y - f x‖
  have hgI : Integrable g μ := (hfI.sub (integrable_const (f x))).norm
  let s := fun t : ℝ => Real.sqrt (c * t)
  let A := C * c ^ ((d : ℝ) / 2)
  have hA : 0 < A := mul_pos hC (Real.rpow_pos_of_pos hc _)
  have hs {t : ℝ} (ht : 0 < t) : 0 < s t := Real.sqrt_pos_of_pos (mul_pos hc ht)
  have hscale : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id'.2 nhdsWithin_le_nhds
      have ht : Tendsto (fun t : ℝ => c * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [mul_zero] using hid.const_mul c
      simpa only [s, Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hs ht
  have hpow {t : ℝ} (ht : 0 < t) : C / t ^ ((d : ℝ) / 2) = A / s t ^ d := by
    have hsPow : s t ^ d = c ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (mul_nonneg hc.le ht.le),
        show (1 / (2 : ℝ)) * (d : ℝ) = (d : ℝ) / 2 by ring,
        Real.mul_rpow hc.le ht.le]
    rw [hsPow]
    dsimp only [A]
    field_simp
  have harg {t : ℝ} (ht : 0 < t) (y : Point d) :
      (dist y x / s t) ^ 2 = ‖x - y‖ ^ 2 / (c * t) := by
    rw [div_pow, dist_comm, dist_eq_norm]
    dsimp only [s]
    rw [Real.sq_sqrt (mul_nonneg hc.le ht.le)]
  have hT := ((gaussian_decay_of_small_balls d hgI (fun _ => norm_nonneg _) hball).comp hscale).const_mul A
  simp only [Function.comp_def, mul_zero] at hT
  have hKt {t : ℝ} (ht : 0 < t) (htle : t ≤ 1) :
      ∀ᵐ y ∂μ, 0 ≤ K t x y ∧ K t x y ≤ (A / s t ^ d) * Real.exp (-((dist y x / s t) ^ 2)) := by
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with y hy
    rw [harg ht y, ← hpow ht]
    change 0 ≤ K t x y ∧ K t x y ≤
      C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-(‖x - y‖ ^ 2 / (c * t)))
    simpa only [neg_div] using hK t x y ht htle hx hy
  have htime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  have hInt {t : ℝ} (ht : 0 < t) (htle : t ≤ 1) {v : Point d → ℝ} (hv : Integrable v μ) :
      Integrable (fun y => K t x y * v y) μ := by
    apply hv.bdd_mul (c := A / s t ^ d) (hMeas t x ht hx).aestronglyMeasurable
    filter_upwards [hKt ht htle] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    refine hy.2.trans ?_
    exact mul_le_of_le_one_right (div_nonneg hA.le (pow_pos (hs ht) _).le)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have herr : Tendsto (fun t => ∫ y, K t x y * (f y - f x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hT
    filter_upwards [htime] with t ht
    have hi := hInt ht.1 ht.2 (hfI.sub (integrable_const (f x)))
    let w : Point d → ℝ := fun y => Real.exp (-((dist y x / s t) ^ 2))
    have hw₀ : ∀ y, 0 ≤ w y := fun _ => Real.exp_nonneg _
    have hwI : Integrable (fun y => w y * g y) μ :=
      hgI.bdd_mul (c := 1) (by fun_prop) (.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ y)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
    have hW : Integrable (fun y => (A / s t ^ d) * (w y * g y)) μ := hwI.const_mul _
    calc
      ‖∫ y, K t x y * (f y - f x) ∂μ‖ ≤
          ∫ y, ‖K t x y * (f y - f x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (A / s t ^ d) * (w y * g y) ∂μ := by
        apply integral_mono_ae hi.norm hW
        filter_upwards [hKt ht.1 ht.2] with y hy
        rw [norm_mul, Real.norm_eq_abs (K t x y), abs_of_nonneg hy.1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hy.2 (norm_nonneg _)
      _ = A * ((∫ y, w y * g y ∂μ) / s t ^ d) := by rw [integral_const_mul]; ring
  have htend := herr.add (hmx.mul_const (f x))
  simp only [one_mul, zero_add] at htend
  refine htend.congr' ?_
  filter_upwards [htime] with t ht
  have hdiff : Integrable (fun y => K t x y * (f y - f x)) μ :=
    hInt ht.1 ht.2 (hfI.sub (integrable_const (f x)))
  have hconst : Integrable (fun y => K t x y * f x) μ :=
    hInt ht.1 ht.2 (integrable_const (f x))
  rw [← integral_mul_const, ← integral_add hdiff hconst]
  apply integral_congr_ae
  exact .of_forall (fun y => by ring)
