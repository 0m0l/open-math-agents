import OMAStatements.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

open Filter MeasureTheory Set
open scoped ENNReal Topology ComplexConjugate
open OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0

namespace OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R2

/-- Restrict to a common level set of the density bound and the potential.
For a ball meeting that set, move the centre to a point in the intersection
and enlarge the radius to a rational number between twice and three times it. -/
private theorem extract_piece {K : Set ℂ} (μ : Measure K) [IsFiniteMeasure μ]
    (hpos : 0 < μ univ) (c : K → K → K → ℝ≥0∞)
    (hc : Measurable (fun p : (K × K) × K => c p.1.1 p.1.2 p.2))
    (hgood : ∀ᵐ x ∂μ, (∃ N : ℕ, ∀ q : ℚ, μ (Metric.ball x (q : ℝ)) ≤
        ENNReal.ofReal ((N : ℝ) * q)) ∧
        (∫⁻ y, ∫⁻ z, c x y z ∂μ ∂μ) < ⊤) :
    ∃ ν : Measure K, IsFiniteMeasure ν ∧ 0 < ν univ ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (x : K) (r : ℝ), 0 < r →
        ν (Metric.ball x r) ≤ ENNReal.ofReal (C * r)) ∧
      (∫⁻ x, ∫⁻ y, ∫⁻ z, c x y z ∂ν ∂ν ∂ν) < ⊤ := by
  let V := fun x => ∫⁻ y, ∫⁻ z, c x y z ∂μ ∂μ
  have hV : Measurable V := hc.lintegral_prod_right'.lintegral_prod_right'
  let S := fun i : ℕ × ℕ => {x : K | V x ≤ i.1} ∩
    ⋂ q : ℚ, {x : K | μ (Metric.ball x (q : ℝ)) ≤ ENNReal.ofReal ((i.2 : ℝ) * q)}
  have hS (i : ℕ × ℕ) : MeasurableSet (S i) := by
    refine (measurableSet_le hV measurable_const).inter (MeasurableSet.iInter fun q => ?_)
    have hm : Measurable (fun x : K => μ (Metric.ball x (q : ℝ))) :=
      measurable_measure_prodMk_left (s := {p : K × K | dist p.2 p.1 < (q : ℝ)})
        (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    exact measurableSet_le hm measurable_const
  have hex : ∃ i, μ (S i) ≠ 0 := by
    by_contra! hall
    have hcover : (univ : Set K) ≤ᵐ[μ] ⋃ i, S i := by
      filter_upwards [hgood] with x hx
      obtain ⟨⟨n, hn⟩, hv⟩ := hx
      obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hv.ne
      exact fun _ => mem_iUnion.mpr ⟨(m,n), hm.le, mem_iInter.mpr hn⟩
    exact hpos.not_ge ((measure_mono_ae hcover).trans_eq (measure_iUnion_null hall))
  obtain ⟨i, hi⟩ := hex
  refine ⟨μ.restrict (S i), inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact pos_of_ne_zero hi
  · refine ⟨3 * (i.2 : ℝ) + 1, by positivity, ?_⟩
    intro x r hr
    rw [Measure.restrict_apply measurableSet_ball]
    by_cases hnull : μ (Metric.ball x r ∩ S i) = 0
    · rw [hnull]
      exact zero_le
    obtain ⟨y, hy, _, hd⟩ := nonempty_of_measure_ne_zero hnull
    obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show 2*r < 3*r by linarith)
    have hxy : dist x y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
    have hsub : Metric.ball x r ⊆ Metric.ball y (q : ℝ) :=
      Metric.ball_subset_ball' (by linarith)
    refine (measure_mono (inter_subset_left.trans hsub)).trans ?_
    refine (mem_iInter.mp hd q).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_le_mul_of_nonneg_left hhi.le (Nat.cast_nonneg (α := ℝ) i.2)]
  · have hb : ∀ᵐ x ∂μ.restrict (S i),
        (∫⁻ y, ∫⁻ z, c x y z ∂μ.restrict (S i) ∂μ.restrict (S i)) ≤ (i.1 : ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem (hS i)] with x hx
      refine le_trans ?_ hx.1
      exact lintegral_mono' Measure.restrict_le_self fun y =>
        lintegral_mono' Measure.restrict_le_self le_rfl
    refine lt_of_le_of_lt (lintegral_mono_ae hb) ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top (measure_lt_top _ _)

private theorem kernel_analytic {E : Set ℂ} (hE : IsCompact E)
    (μ : Measure E) [IsFiniteMeasure μ] :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ w : E, (z - (w : ℂ))⁻¹ ∂μ) Eᶜ := by
  let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
  have hop := hE.isClosed.isOpen_compl
  refine DifferentiableOn.analyticOnNhd ?_ hop
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds hz)
  have hdist (x : ℂ) (hx : x ∈ Metric.ball z (r / 2)) (w : E) :
      r / 2 ≤ ‖x - (w : ℂ)‖ := by
    have hfar : r ≤ dist (w : ℂ) z := le_of_not_gt fun h =>
      hball (Metric.mem_ball.mpr h) w.property
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle (w : ℂ) x z, Metric.mem_ball.mp hx]
  have hne (x : ℂ) (hx : x ∈ Metric.ball z (r / 2)) (w : E) : x - (w : ℂ) ≠ 0 :=
    norm_pos_iff.mp ((half_pos hr).trans_le (hdist x hx w))
  have hz' := Metric.mem_ball_self (x := z) (half_pos hr)
  have hc (x : ℂ) (hx : x ∈ Metric.ball z (r / 2)) :
      Continuous (fun w : E => (x - (w : ℂ))⁻¹) :=
    (continuous_const.sub continuous_subtype_val).inv₀ (hne x hx)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (x : ℂ) (w : E) => (x - (w : ℂ))⁻¹)
    (F' := fun (x : ℂ) (w : E) => -1 / (x - (w : ℂ)) ^ 2)
    (Metric.ball_mem_nhds z (half_pos hr))
    (eventually_of_mem (Metric.ball_mem_nhds z (half_pos hr))
      fun x hx => (hc x hx).aestronglyMeasurable)
    ((hc z hz').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (μ := μ)
    (show Continuous (fun w : E => -1 / (z - (w : ℂ)) ^ 2) from
      continuous_const.div ((continuous_const.sub continuous_subtype_val).pow 2)
        (fun w => pow_ne_zero _ (hne z hz' w))).aestronglyMeasurable
    (ae_of_all _ fun w x hx => by
      rw [norm_div, norm_neg, norm_one, norm_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (half_pos hr).le (hdist x hx w) 2))
    (integrable_const (1 / (r / 2) ^ 2 : ℝ))
    (ae_of_all _ fun w x hx =>
      ((hasDerivAt_id' x).sub_const (w : ℂ)).fun_inv (hne x hx w))
  exact hd.2.differentiableAt.differentiableWithinAt

/-- Compact support gives a uniform bound of two for the rescaled kernel
outside a sufficiently large disk. Its pointwise limit is one. -/
private theorem kernel_mass {E : Set ℂ} (hE : IsCompact E)
    (μ : Measure E) [IsFiniteMeasure μ] :
    Tendsto (fun z : ℂ => z * ∫ w : E, (z - (w : ℂ))⁻¹ ∂μ)
      (cocompact ℂ) (𝓝 (μ.real univ : ℂ)) := by
  obtain ⟨R, hR⟩ := hE.isBounded.exists_norm_le
  have hlarge : ∀ᶠ z : ℂ in cocompact ℂ, 2 * |R| + 1 ≤ ‖z‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop _)
  have hsep (z : ℂ) (hz : 2 * |R| + 1 ≤ ‖z‖) (w : E) :
      0 < ‖z - (w : ℂ)‖ ∧ ‖z‖ ≤ 2 * ‖z - (w : ℂ)‖ := by
    constructor <;> linarith [norm_sub_norm_le z (w : ℂ), hR w w.property,
      le_abs_self R, abs_nonneg R]
  have hlim (w : E) :
      Tendsto (fun z : ℂ => z * (z - (w : ℂ))⁻¹) (cocompact ℂ) (𝓝 1) := by
    have hfar : Tendsto (fun z : ℂ => ‖z - (w : ℂ)‖) (cocompact ℂ) atTop := by
      refine tendsto_atTop_mono (fun z => norm_sub_norm_le z (w : ℂ)) ?_
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    have hi : Tendsto (fun z : ℂ => (z - (w : ℂ))⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hfar)
    have ht := (tendsto_const_nhds (x := (1 : ℂ))).add (hi.const_mul (w : ℂ))
    rw [mul_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hlarge] with z hz
    have hn := norm_pos_iff.mp (hsep z hz w).1
    field_simp
    ring
  have _ : (cocompact ℂ).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    infer_instance
  have H := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := cocompact ℂ)
    (F := fun (z : ℂ) (w : E) => z * (z - (w : ℂ))⁻¹) (f := fun _ => (1 : ℂ))
    (fun _ => (2 : ℝ))
    (by
      filter_upwards [hlarge] with z hz
      have hc : Continuous (fun w : E => (z - (w : ℂ))⁻¹) :=
        (continuous_const.sub continuous_subtype_val).inv₀
          (fun w => norm_pos_iff.mp (hsep z hz w).1)
      exact (continuous_const.mul hc).aestronglyMeasurable)
    (by
      filter_upwards [hlarge] with z hz
      refine ae_of_all _ fun w => ?_
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_le_iff₀ (hsep z hz w).1).mpr (hsep z hz w).2)
    (integrable_const _) (ae_of_all _ hlim)
  simpa only [integral_const_mul, integral_const, Complex.real_smul, mul_one] using H

/-- The vanishing coefficient test excludes every compact subset carrying
a nonzero measure with bounded reciprocal integral. -/
private theorem mass_zero {K E : Set ℂ} (hcap : ZeroAnalyticCapacity K)
    (hE : IsCompact E) (hsub : E ⊆ K) (μ : Measure E) [IsFiniteMeasure μ]
    (hb : ∀ z ∉ E, ‖∫ w : E, (z - (w : ℂ))⁻¹ ∂μ‖ ≤ 1) :
    μ univ = 0 := by
  let f := fun z : ℂ => ∫ w : E, (z - (w : ℂ))⁻¹ ∂μ
  have ht : Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 (μ.real univ : ℂ)) :=
    kernel_mass hE μ
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hf : Tendsto f (cocompact ℂ) (𝓝 0) := by
    have hprod := hinv.mul ht
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
      with z hz
    exact inv_mul_cancel_left₀ (norm_pos_iff.mp hz) _
  have hz := hcap f ((kernel_analytic hE μ).mono (compl_subset_compl.mpr hsub))
    (fun z h => hb z (fun he => h (hsub he))) hf
  have _ : NeBot (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    infer_instance
  by_contra hpos
  have hr : 0 < μ.real univ := ENNReal.toReal_pos hpos (measure_ne_top μ _)
  exact (Complex.ofReal_ne_zero.mpr hr.ne') (tendsto_nhds_unique ht hz)

/-- The geometric input asks for pointwise control only. The squared reciprocal
circumradius is zero for repeated points by the convention for division by zero. -/
def H1 : Prop :=
  ∀ K : Set ℂ, IsCompact K → 0 < favardLength K →
    let c := fun x y z : K => ENNReal.ofReal
      ((2 * (((y : ℂ) - x) * conj ((z : ℂ) - x)).im /
        (dist x y * dist y z * dist z x)) ^ 2)
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ 0 < μ univ ∧
      ∀ᵐ x ∂μ, (∃ N : ℕ, ∀ q : ℚ, μ (Metric.ball x (q : ℝ)) ≤
        ENNReal.ofReal ((N : ℝ) * q)) ∧
        (∫⁻ y, ∫⁻ z, c x y z ∂μ ∂μ) < ⊤

/-- The singular integral input uses uniform linear growth and finite total
curvature. The measure in the conclusion may differ from the original one. -/
def H2 : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    let c := fun x y z : K => ENNReal.ofReal
      ((2 * (((y : ℂ) - x) * conj ((z : ℂ) - x)).im /
        (dist x y * dist y z * dist z x)) ^ 2)
    ∀ μ : Measure K, IsFiniteMeasure μ → 0 < μ univ →
      (∃ C : ℝ, 0 < C ∧ ∀ (x : K) (r : ℝ), 0 < r →
        μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r)) →
      (∫⁻ x, ∫⁻ y, ∫⁻ z, c x y z ∂μ ∂μ ∂μ) < ⊤ →
      ∃ ν : Measure K, IsFiniteMeasure ν ∧ 0 < ν univ ∧
        ∀ z ∉ K, ‖∫ w : K, (z - (w : ℂ))⁻¹ ∂ν‖ ≤ 1

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0.main := by
  intro hgeom htransform K hK hcap
  by_contra hne
  obtain ⟨μ, hfin, hpos, hgood⟩ := hgeom K hK (pos_of_ne_zero hne)
  let c := fun x y z : K => ENNReal.ofReal
    ((2 * (((y : ℂ) - x) * conj ((z : ℂ) - x)).im /
      (dist x y * dist y z * dist z x)) ^ 2)
  have hc : Measurable (fun p : (K × K) × K => c p.1.1 p.1.2 p.2) := by
    unfold c
    fun_prop
  obtain ⟨ρ, hf, hp, hg, he⟩ := extract_piece μ hpos c hc hgood
  obtain ⟨ν, hν, hmass, hb⟩ := htransform K hK ρ hf hp hg he
  exact hmass.ne' (mass_zero hcap hK (Subset.refl K) ν hb)

end OMA.R_wp_vitushkin_s_conjecture_on_compact_subsets_of_mathbb_c_with_analytic_capacity_0_R2
