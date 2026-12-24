import OMAStatements.S_mo_337435

open OMA.S_mo_337435

namespace OMA.P_mo_337435

open Filter Function MeasureTheory Set
open scoped NNReal ENNReal ContDiff Convolution

/- Part 1: Coordinate splitting and volume of a Lipschitz slab -/

lemma norm_horizontal_le {d : ℕ} (x : Space (d + 1)) :
    ‖horizontal x‖ ≤ ‖x‖ := by
  have h1 : ‖horizontal x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [horizontal, PiLp.toLp_apply, le_add_iff_nonneg_right]
    exact sq_nonneg _
  nlinarith [norm_nonneg (horizontal x), norm_nonneg x]

lemma abs_last_le_norm {d : ℕ} (x : Space (d + 1)) :
    |x (Fin.last d)| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x (Fin.last d))

lemma horizontal_sub {d : ℕ} (x y : Space (d + 1)) :
    horizontal (x - y) = horizontal x - horizontal y := by
  ext i
  simp [horizontal]

noncomputable def splitEquiv (d : ℕ) :
    Space (d + 1) ≃ₗᵢ[ℝ] WithLp 2 (Space d × ℝ) where
  toFun x := WithLp.toLp 2 (horizontal x, x (Fin.last d))
  invFun p := WithLp.toLp 2 (Fin.snoc (WithLp.ofLp p).1 (WithLp.ofLp p).2)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext i
    · simp [horizontal]
    · simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext i
    · simp [horizontal]
    · simp
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp [horizontal]
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext i
    · simp [horizontal]
    · simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (horizontal x, x (Fin.last d))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (horizontal x, x (Fin.last d))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_castSucc]
      simp [horizontal, Real.norm_eq_abs]
    nlinarith [norm_nonneg (WithLp.toLp 2 (horizontal x, x (Fin.last d))), norm_nonneg x]

lemma measurePreserving_split (d : ℕ) :
    MeasurePreserving (fun x : Space (d + 1) => (horizontal x, x (Fin.last d)))
      volume volume := by
  have h1 : MeasurePreserving (splitEquiv d) volume volume :=
    (splitEquiv d).measurePreserving
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (Space d × ℝ)) volume volume :=
    WithLp.volume_preserving_ofLp (Space d) ℝ
  exact h2.comp h1

lemma volume_lipschitz_slab {d : ℕ} (R : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1))
    (x₀ : Space (d + 1)) (φ : Space d → ℝ) (hφ : Continuous φ)
    (r M : ℝ) (hM : 0 ≤ M) :
    volume {x : Space (d + 1) |
      ‖horizontal (R (x - x₀))‖ < r ∧
      φ (horizontal (R (x - x₀))) < R (x - x₀) (Fin.last d) ∧
      R (x - x₀) (Fin.last d) < φ (horizontal (R (x - x₀))) + M} ≤
      volume (Metric.ball (0 : Space d) r) * ENNReal.ofReal M := by
  let T : Space (d + 1) → Space d × ℝ :=
    fun x => (horizontal (R (x - x₀)), R (x - x₀) (Fin.last d))
  have hT : MeasurePreserving T volume volume := by
    have hsub : MeasurePreserving (fun x : Space (d + 1) => x - x₀) volume volume :=
      measurePreserving_sub_right volume x₀
    exact (measurePreserving_split d).comp (R.measurePreserving.comp hsub)
  let S : Set (Space d × ℝ) :=
    {p | p.1 ∈ Metric.ball (0 : Space d) r ∧ p.2 ∈ Set.Ioo (φ p.1) (φ p.1 + M)}
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : Space d × ℝ | p.1 ∈ Metric.ball (0 : Space d) r} :=
      Metric.isOpen_ball.measurableSet.preimage measurable_fst
    have h2 : MeasurableSet {p : Space d × ℝ | φ p.1 < p.2} :=
      isOpen_lt (hφ.comp continuous_fst) continuous_snd |>.measurableSet
    have h3 : MeasurableSet {p : Space d × ℝ | p.2 < φ p.1 + M} :=
      isOpen_lt continuous_snd ((hφ.comp continuous_fst).add continuous_const) |>.measurableSet
    exact h1.inter (h2.inter h3)
  have hpre :
      {x : Space (d + 1) |
        ‖horizontal (R (x - x₀))‖ < r ∧
        φ (horizontal (R (x - x₀))) < R (x - x₀) (Fin.last d) ∧
        R (x - x₀) (Fin.last d) < φ (horizontal (R (x - x₀))) + M} = T ⁻¹' S := by
    ext x
    simp [T, S, Metric.mem_ball, dist_zero_right, Set.mem_Ioo]
  rw [hpre, hT.measure_preimage hS_meas.nullMeasurableSet]
  change (volume.prod volume) S ≤ _
  rw [Measure.prod_apply hS_meas]
  have hsec : ∀ h : Space d,
      volume (Prod.mk h ⁻¹' S) =
        (Metric.ball (0 : Space d) r).indicator (fun _ => ENNReal.ofReal M) h := by
    intro h
    by_cases hh : h ∈ Metric.ball (0 : Space d) r
    · have heq : Prod.mk h ⁻¹' S = Set.Ioo (φ h) (φ h + M) := by
        ext t
        have hh' : ‖h‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hh
        simp [S, hh']
      rw [heq, Set.indicator_of_mem hh, Real.volume_Ioo]
      simp
    · have heq : Prod.mk h ⁻¹' S = ∅ := by
        ext t
        have hh' : ¬ (‖h‖ < r) := by simpa [Metric.mem_ball, dist_zero_right] using hh
        simp [S, hh']
      rw [heq, Set.indicator_of_notMem hh, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const]
  rw [mul_comm]

lemma infDist_compl_pos {d : ℕ} {Ω : Set (Space (d + 1))} (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) {x : Space (d + 1)} (hx : x ∈ Ω) :
    0 < Metric.infDist x Ωᶜ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hle : r ≤ Metric.infDist x Ωᶜ := by
    refine (Metric.le_infDist hΩc).2 fun y hy => ?_
    by_contra hlt
    push_neg at hlt
    exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))
  exact lt_of_lt_of_le hr hle

lemma exists_volume_near_boundary {d : ℕ} {Ω : Set (Space (d + 1))}
    (hΩ : HasLipschitzBoundary Ω) (hΩc : Ωᶜ.Nonempty)
    {K : Set (Space (d + 1))} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
        volume {x : Space (d + 1) | x ∈ Ω ∧ x ∈ K ∧ Metric.infDist x Ωᶜ < 3 * ε} ≤
          ENNReal.ofReal (C * ε) := by
  have hKfr : IsCompact (K ∩ frontier Ω) := hK.inter_right isClosed_frontier
  choose r hr R φ L hL hφ0 hchart using hΩ.2
  have hcov : K ∩ frontier Ω ⊆ ⋃ p : ↑(K ∩ frontier Ω), Metric.ball (p : Space (d + 1)) (r p p.2.2 / 2) := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr x hx.2))⟩
  obtain ⟨t, ht⟩ := hKfr.elim_finite_subcover
    (fun p : ↑(K ∩ frontier Ω) => Metric.ball (p : Space (d + 1)) (r p p.2.2 / 2))
    (fun _ => Metric.isOpen_ball) hcov
  let U : Set (Space (d + 1)) := ⋃ p ∈ t, Metric.ball (p : Space (d + 1)) (r p p.2.2 / 2)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK_diff_cl : IsCompact ((K \ U) ∩ closure Ω) :=
    (hK.diff hU_open).inter_right isClosed_closure
  have hK_diff_sub : (K \ U) ∩ closure Ω ⊆ Ω := by
    intro x ⟨⟨hxK, hxU⟩, hxcl⟩
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := by
      rw [frontier, hΩ.1.interior_eq]
      exact ⟨hxcl, hxΩ⟩
    exact hxU (ht ⟨hxK, hxfr⟩)
  have hδ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ x ∈ (K \ U) ∩ closure Ω, δ₁ ≤ Metric.infDist x Ωᶜ := by
    by_cases hne : ((K \ U) ∩ closure Ω).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_diff_cl.exists_isMinOn hne
        (Metric.continuous_infDist_pt Ωᶜ).continuousOn
      refine ⟨Metric.infDist x₀ Ωᶜ, infDist_compl_pos hΩ.1 hΩc (hK_diff_sub hx₀), fun x hx => hmin hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, by simp [hne]⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ := hδ₁
  have hδ₂ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ p ∈ t, δ₂ ≤ r p p.2.2 / 6 := by
    by_cases htn : t.Nonempty
    · refine ⟨t.inf' htn (fun p => r p p.2.2 / 6), ?_, fun p hp => Finset.inf'_le _ hp⟩
      rw [Finset.lt_inf'_iff]
      intro p _
      linarith [hr p p.2.2]
    · rw [Finset.not_nonempty_iff_eq_empty] at htn
      exact ⟨1, zero_lt_one, by simp [htn]⟩
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := hδ₂
  let C : ℝ :=
    ∑ p ∈ t, (volume (Metric.ball (0 : Space d) (r p p.2.2))).toReal * (3 * (1 + (L p p.2.2 : ℝ)))
  have hC_nonneg : 0 ≤ C := by
    refine Finset.sum_nonneg fun p _ => mul_nonneg ENNReal.toReal_nonneg ?_
    positivity
  refine ⟨C, hC_nonneg, min (δ₁ / 3) δ₂, lt_min (by positivity) hδ₂_pos, ?_⟩
  intro ε hε_pos hε_lt
  have hε₁ : 3 * ε < δ₁ := by linarith [lt_of_lt_of_le hε_lt (min_le_left _ _)]
  have hε₂ : ε < δ₂ := lt_of_lt_of_le hε_lt (min_le_right _ _)
  let A := {x : Space (d + 1) | x ∈ Ω ∧ x ∈ K ∧ Metric.infDist x Ωᶜ < 3 * ε}
  let Slab (p : ↑(K ∩ frontier Ω)) :=
    {x : Space (d + 1) |
      ‖horizontal (R p p.2.2 (x - p))‖ < r p p.2.2 ∧
      φ p p.2.2 (horizontal (R p p.2.2 (x - p))) < R p p.2.2 (x - p) (Fin.last d) ∧
      R p p.2.2 (x - p) (Fin.last d) <
        φ p p.2.2 (horizontal (R p p.2.2 (x - p))) + 3 * (1 + (L p p.2.2 : ℝ)) * ε}
  have hA_sub : A ⊆ ⋃ p ∈ t, Slab p := by
    intro x ⟨hxΩ, hxK, hxdist⟩
    have hxU : x ∈ U := by
      by_contra hxU
      have hge := hδ₁_le x ⟨⟨hxK, hxU⟩, subset_closure hxΩ⟩
      linarith
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hxU
    refine Set.mem_iUnion₂.2 ⟨p, hp, ?_⟩
    obtain ⟨z, hzΩc, hxz⟩ := (Metric.infDist_lt_iff hΩc).1 hxdist
    have hrp : 3 * ε < r p p.2.2 / 2 := by
      have := hδ₂_le p hp
      linarith
    have hxp_ball : x ∈ Metric.ball (p : Space (d + 1)) (r p p.2.2) := by
      rw [Metric.mem_ball] at hxp ⊢
      linarith [hr p p.2.2]
    have hzp_ball : z ∈ Metric.ball (p : Space (d + 1)) (r p p.2.2) := by
      rw [Metric.mem_ball] at hxp ⊢
      calc dist z (p : Space (d + 1)) ≤ dist z x + dist x (p : Space (d + 1)) := dist_triangle _ _ _
        _ = dist x z + dist x (p : Space (d + 1)) := by rw [dist_comm]
        _ < 3 * ε + r p p.2.2 / 2 := add_lt_add hxz hxp
        _ < r p p.2.2 := by linarith
    have hx_chart : φ p p.2.2 (horizontal (R p p.2.2 (x - p))) < R p p.2.2 (x - p) (Fin.last d) :=
      (hchart p p.2.2 x hxp_ball).1 hxΩ
    have hz_chart : R p p.2.2 (z - p) (Fin.last d) ≤ φ p p.2.2 (horizontal (R p p.2.2 (z - p))) := by
      by_contra hlt
      push_neg at hlt
      exact hzΩc ((hchart p p.2.2 z hzp_ball).2 hlt)
    have hdiff_norm : ‖R p p.2.2 (x - p) - R p p.2.2 (z - p)‖ < 3 * ε := by
      rw [← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
      simpa [dist_eq_norm] using hxz
    have hlast_le : |R p p.2.2 (x - p) (Fin.last d) - R p p.2.2 (z - p) (Fin.last d)| < 3 * ε := by
      have h1 := abs_last_le_norm (R p p.2.2 (x - p) - R p p.2.2 (z - p))
      simp only [PiLp.sub_apply] at h1
      linarith
    have hhoriz_le :
        ‖horizontal (R p p.2.2 (x - p)) - horizontal (R p p.2.2 (z - p))‖ < 3 * ε := by
      rw [← horizontal_sub]
      exact lt_of_le_of_lt (norm_horizontal_le _) hdiff_norm
    have hφ_le :
        |φ p p.2.2 (horizontal (R p p.2.2 (z - p))) - φ p p.2.2 (horizontal (R p p.2.2 (x - p)))| ≤
          (L p p.2.2 : ℝ) * (3 * ε) := by
      have hlip := (hL p p.2.2).dist_le_mul
        (horizontal (R p p.2.2 (z - p))) (horizontal (R p p.2.2 (x - p)))
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left hhoriz_le.le (NNReal.coe_nonneg _))
    have hhoriz_r : ‖horizontal (R p p.2.2 (x - p))‖ < r p p.2.2 := by
      calc ‖horizontal (R p p.2.2 (x - p))‖
          ≤ ‖R p p.2.2 (x - p)‖ := norm_horizontal_le _
        _ = ‖x - (p : Space (d + 1))‖ := LinearIsometryEquiv.norm_map _ _
        _ = dist x (p : Space (d + 1)) := (dist_eq_norm _ _).symm
        _ < r p p.2.2 := by simpa [Metric.mem_ball] using hxp_ball
    refine ⟨hhoriz_r, hx_chart, ?_⟩
    have h1 : R p p.2.2 (x - p) (Fin.last d) - R p p.2.2 (z - p) (Fin.last d) < 3 * ε :=
      (abs_lt.1 hlast_le).2
    have h2 : φ p p.2.2 (horizontal (R p p.2.2 (z - p))) -
        φ p p.2.2 (horizontal (R p p.2.2 (x - p))) ≤ (L p p.2.2 : ℝ) * (3 * ε) :=
      (abs_le.1 hφ_le).2
    linarith
  calc volume A
      ≤ volume (⋃ p ∈ t, Slab p) := measure_mono hA_sub
    _ ≤ ∑ p ∈ t, volume (Slab p) := measure_biUnion_finset_le t Slab
    _ ≤ ∑ p ∈ t, volume (Metric.ball (0 : Space d) (r p p.2.2)) *
          ENNReal.ofReal (3 * (1 + (L p p.2.2 : ℝ)) * ε) := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact volume_lipschitz_slab (R p p.2.2) p (φ p p.2.2) (hL p p.2.2).continuous
          (r p p.2.2) (3 * (1 + (L p p.2.2 : ℝ)) * ε) (by positivity)
    _ = ENNReal.ofReal (C * ε) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun p _ => ?_
          have hfin : volume (Metric.ball (0 : Space d) (r p p.2.2)) ≠ ⊤ :=
            measure_ball_lt_top.ne
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          congr 1; ring
        · intro p _
          have h1 : 0 ≤ (volume (Metric.ball (0 : Space d) (r p p.2.2))).toReal :=
            ENNReal.toReal_nonneg
          positivity

/- Part 2: Smooth mollified cutoffs with Lipschitz bound C / ε -/

lemma exists_lipschitz_of_contDiff_hasCompactSupport {d : ℕ}
    {f : Space (d + 1) → ℝ} (hf : ContDiff ℝ ∞ f) (hsf : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨C, hC⟩ := hsf.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  let L : ℝ≥0 := Real.toNNReal (max C 0)
  refine ⟨L, lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) fun x => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right _ _)]
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · have h0 : fderiv ℝ f x = 0 := by
      have hnhds : f =ᶠ[nhds x] 0 := by
        filter_upwards [(isOpen_compl_iff.2 hsf.isClosed).mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      simpa using hnhds.fderiv_eq
    simp [h0]

noncomputable def stdBump (d : ℕ) : ContDiffBump (0 : Space (d + 1)) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def stdMollifier (d : ℕ) : Space (d + 1) → ℝ :=
  (stdBump d).normed volume

noncomputable def scaledMollifier (d : ℕ) (δ : ℝ) (x : Space (d + 1)) : ℝ :=
  (δ ^ (d + 1))⁻¹ * stdMollifier d (δ⁻¹ • x)

lemma scaledMollifier_nonneg {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (x : Space (d + 1)) :
    0 ≤ scaledMollifier d δ x :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hδ.le _)) ((stdBump d).nonneg_normed _)

lemma scaledMollifier_contDiff {d : ℕ} (δ : ℝ) :
    ContDiff ℝ ∞ (scaledMollifier d δ) := by
  unfold scaledMollifier stdMollifier
  exact contDiff_const.mul
    (((stdBump d).contDiff_normed (μ := volume)).comp (contDiff_id.const_smul δ⁻¹))

lemma scaledMollifier_eq_zero_of_le_norm {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x : Space (d + 1)} (hx : δ ≤ ‖x‖) :
    scaledMollifier d δ x = 0 := by
  unfold scaledMollifier stdMollifier
  have hnot : δ⁻¹ • x ∉ Function.support ((stdBump d).normed volume) := by
    rw [(stdBump d).support_normed_eq, Metric.mem_ball, dist_zero_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
    change ¬ (δ⁻¹ * ‖x‖ < 1)
    rw [not_lt]
    exact (one_le_inv_mul₀ hδ).2 hx
  rw [Function.notMem_support.1 hnot, mul_zero]

lemma scaledMollifier_hasCompactSupport {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (scaledMollifier d δ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space (d + 1)) δ) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push_neg at hlt
  exact hx (scaledMollifier_eq_zero_of_le_norm hδ hlt.le)

lemma scaledMollifier_integrable {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (scaledMollifier d δ) volume :=
  (scaledMollifier_contDiff δ).continuous.integrable_of_hasCompactSupport
    (scaledMollifier_hasCompactSupport hδ)

lemma scaledMollifier_integral {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, scaledMollifier d δ x = 1 := by
  unfold scaledMollifier stdMollifier
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := volume) _ δ⁻¹ (hR := (inv_pos.2 hδ).le)]
  have hfin : Module.finrank ℝ (Space (d + 1)) = d + 1 := by
    simp [Space]
  rw [hfin, inv_pow, inv_inv, smul_eq_mul, (stdBump d).integral_normed, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ hδ.ne')]

noncomputable def mollifiedCutoff {d : ℕ} (Ω : Set (Space (d + 1))) (ε R : ℝ) :
    Space (d + 1) → ℝ :=
  ({x : Space (d + 1) | 2 * ε ≤ Metric.infDist x Ωᶜ ∧ ‖x‖ ≤ R}.indicator (fun _ => (1 : ℝ))) ⋆[
    ContinuousLinearMap.mul ℝ ℝ, volume] (scaledMollifier d (ε / 2))

lemma mollifiedCutoff_apply {d : ℕ} (Ω : Set (Space (d + 1))) (ε R : ℝ) (x : Space (d + 1)) :
    mollifiedCutoff Ω ε R x =
      ∫ y, ({z : Space (d + 1) | 2 * ε ≤ Metric.infDist z Ωᶜ ∧ ‖z‖ ≤ R}.indicator
        (fun _ => (1 : ℝ)) y) * scaledMollifier d (ε / 2) (x - y) := rfl

lemma isClosed_cutoffCore {d : ℕ} (Ω : Set (Space (d + 1))) (ε R : ℝ) :
    IsClosed {x : Space (d + 1) | 2 * ε ≤ Metric.infDist x Ωᶜ ∧ ‖x‖ ≤ R} :=
  (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)).inter
    (isClosed_le continuous_norm continuous_const)

lemma mollifiedCutoff_contDiff {d : ℕ} (Ω : Set (Space (d + 1))) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ContDiff ℝ ∞ (mollifiedCutoff Ω ε R) := by
  let E := {x : Space (d + 1) | 2 * ε ≤ Metric.infDist x Ωᶜ ∧ ‖x‖ ≤ R}
  have hE_meas : MeasurableSet E := (isClosed_cutoffCore Ω ε R).measurableSet
  have hE_loc : LocallyIntegrable (E.indicator (fun _ => (1 : ℝ))) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hE_meas
  exact (scaledMollifier_hasCompactSupport (half_pos hε)).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hE_loc (scaledMollifier_contDiff (ε / 2))

lemma mollifiedCutoff_nonneg {d : ℕ} (Ω : Set (Space (d + 1))) {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    (x : Space (d + 1)) : 0 ≤ mollifiedCutoff Ω ε R x := by
  rw [mollifiedCutoff_apply]
  refine integral_nonneg fun y => mul_nonneg ?_ (scaledMollifier_nonneg (half_pos hε) _)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) y

lemma mollifiedCutoff_le_one {d : ℕ} (Ω : Set (Space (d + 1))) {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    (x : Space (d + 1)) : mollifiedCutoff Ω ε R x ≤ 1 := by
  rw [mollifiedCutoff_apply]
  let E := {z : Space (d + 1) | 2 * ε ≤ Metric.infDist z Ωᶜ ∧ ‖z‖ ≤ R}
  have hE_meas : MeasurableSet E := (isClosed_cutoffCore Ω ε R).measurableSet
  have hint_g : Integrable (fun y => scaledMollifier d (ε / 2) (x - y)) volume :=
    (scaledMollifier_integrable (half_pos hε)).comp_sub_left x
  have hint_f : Integrable (fun y => E.indicator (fun _ => (1 : ℝ)) y *
      scaledMollifier d (ε / 2) (x - y)) volume := by
    have heq : (fun y => E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d (ε / 2) (x - y)) =
        E.indicator (fun y => scaledMollifier d (ε / 2) (x - y)) := by
      ext y
      by_cases hy : y ∈ E <;> simp [hy]
    rw [heq]
    exact hint_g.indicator hE_meas
  calc ∫ y, E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d (ε / 2) (x - y)
      ≤ ∫ y, scaledMollifier d (ε / 2) (x - y) := by
        refine integral_mono hint_f hint_g fun y => ?_
        by_cases hy : y ∈ E
        · simp [hy]
        · simp [hy, scaledMollifier_nonneg (half_pos hε)]
    _ = ∫ y, scaledMollifier d (ε / 2) y := integral_sub_left_eq_self _ volume x
    _ = 1 := scaledMollifier_integral (half_pos hε)

lemma mollifiedCutoff_eq_one {d : ℕ} (Ω : Set (Space (d + 1))) {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    {x : Space (d + 1)} (hd : 3 * ε ≤ Metric.infDist x Ωᶜ) (hR : ‖x‖ ≤ R - ε) :
    mollifiedCutoff Ω ε R x = 1 := by
  rw [mollifiedCutoff_apply]
  let E := {z : Space (d + 1) | 2 * ε ≤ Metric.infDist z Ωᶜ ∧ ‖z‖ ≤ R}
  have heq : ∀ y, E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d (ε / 2) (x - y) =
      scaledMollifier d (ε / 2) (x - y) := by
    intro y
    by_cases hxy : ε / 2 ≤ ‖x - y‖
    · rw [scaledMollifier_eq_zero_of_le_norm (half_pos hε) hxy, mul_zero]
    · push_neg at hxy
      have hyE : y ∈ E := by
        refine ⟨?_, ?_⟩
        · have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ωᶜ)
          rw [dist_eq_norm] at htri
          linarith
        · calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
            _ ≤ R := by linarith
      rw [Set.indicator_of_mem hyE, one_mul]
  change ∫ y, E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d (ε / 2) (x - y) = 1
  simp_rw [heq]
  rw [integral_sub_left_eq_self _ volume x, scaledMollifier_integral (half_pos hε)]

lemma mollifiedCutoff_eq_zero {d : ℕ} (Ω : Set (Space (d + 1))) {ε : ℝ} (hε : 0 < ε) (R : ℝ)
    {x : Space (d + 1)} (h : Metric.infDist x Ωᶜ < 3 / 2 * ε ∨ R + ε / 2 < ‖x‖) :
    mollifiedCutoff Ω ε R x = 0 := by
  rw [mollifiedCutoff_apply]
  let E := {z : Space (d + 1) | 2 * ε ≤ Metric.infDist z Ωᶜ ∧ ‖z‖ ≤ R}
  have heq : ∀ y, E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d (ε / 2) (x - y) = 0 := by
    intro y
    by_cases hxy : ε / 2 ≤ ‖x - y‖
    · rw [scaledMollifier_eq_zero_of_le_norm (half_pos hε) hxy, mul_zero]
    · push_neg at hxy
      have hyE : y ∉ E := by
        intro ⟨hyd, hyR⟩
        rcases h with hd | hR
        · have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := Ωᶜ)
          rw [dist_eq_norm, norm_sub_rev] at htri
          linarith
        · have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
            calc ‖x‖ = ‖y + (x - y)‖ := by abel_nf
              _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
          linarith
      rw [Set.indicator_of_notMem hyE, zero_mul]
  change ∫ y, E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d (ε / 2) (x - y) = 0
  simp_rw [heq, integral_zero]

lemma mollifiedCutoff_tsupport_subset {d : ℕ} {Ω : Set (Space (d + 1))} (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    tsupport (mollifiedCutoff Ω ε R) ⊆
      {x : Space (d + 1) | 3 / 2 * ε ≤ Metric.infDist x Ωᶜ ∧ ‖x‖ ≤ R + ε / 2} := by
  have hcl : IsClosed {x : Space (d + 1) | 3 / 2 * ε ≤ Metric.infDist x Ωᶜ ∧ ‖x‖ ≤ R + ε / 2} :=
    (isClosed_le continuous_const (Metric.continuous_infDist_pt Ωᶜ)).inter
      (isClosed_le continuous_norm continuous_const)
  refine closure_minimal ?_ hcl
  intro x hx
  by_contra hnot
  simp only [Set.mem_setOf_eq, not_and_or, not_le] at hnot
  exact hx (mollifiedCutoff_eq_zero Ω hε R hnot)

lemma mollifiedCutoff_hasCompactSupport {d : ℕ} {Ω : Set (Space (d + 1))} (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    HasCompactSupport (mollifiedCutoff Ω ε R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space (d + 1)) (R + ε / 2)) ?_
  intro x hx
  have hmem := mollifiedCutoff_tsupport_subset hΩ hΩc hε R (subset_closure hx)
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem.2

lemma mollifiedCutoff_tsupport_subset_open {d : ℕ} {Ω : Set (Space (d + 1))} (hΩ : IsOpen Ω)
    (hΩc : Ωᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    tsupport (mollifiedCutoff Ω ε R) ⊆ Ω := by
  intro x hx
  have hmem := mollifiedCutoff_tsupport_subset hΩ hΩc hε R hx
  have hpos : 0 < Metric.infDist x Ωᶜ := by linarith [hmem.1]
  by_contra hxΩ
  have h0 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hxΩ
  linarith

lemma exists_mollifiedCutoff_lipschitz_const (d : ℕ) :
    ∃ C_q : ℝ, 0 ≤ C_q ∧
      ∀ (Ω : Set (Space (d + 1))) (ε R : ℝ), 0 < ε →
        ∀ x₁ x₂ : Space (d + 1),
          |mollifiedCutoff Ω ε R x₁ - mollifiedCutoff Ω ε R x₂| ≤ (C_q / ε) * ‖x₁ - x₂‖ := by
  obtain ⟨Lρ, hLρ⟩ := exists_lipschitz_of_contDiff_hasCompactSupport
    ((stdBump d).contDiff_normed (μ := volume))
    ((stdBump d).hasCompactSupport_normed (μ := volume))
  let V₁ : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
  refine ⟨4 * V₁ * (Lρ : ℝ), by positivity, ?_⟩
  intro Ω ε R hε x₁ x₂
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let E := {z : Space (d + 1) | 2 * ε ≤ Metric.infDist z Ωᶜ ∧ ‖z‖ ≤ R}
  have hE_meas : MeasurableSet E := (isClosed_cutoffCore Ω ε R).measurableSet
  have hint1 : Integrable (fun y => E.indicator (fun _ => (1 : ℝ)) y *
      scaledMollifier d δ (x₁ - y)) volume := by
    have heq : (fun y => E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₁ - y)) =
        E.indicator (fun y => scaledMollifier d δ (x₁ - y)) := by
      ext y; by_cases hy : y ∈ E <;> simp [hy]
    rw [heq]
    exact ((scaledMollifier_integrable hδ).comp_sub_left x₁).indicator hE_meas
  have hint2 : Integrable (fun y => E.indicator (fun _ => (1 : ℝ)) y *
      scaledMollifier d δ (x₂ - y)) volume := by
    have heq : (fun y => E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₂ - y)) =
        E.indicator (fun y => scaledMollifier d δ (x₂ - y)) := by
      ext y; by_cases hy : y ∈ E <;> simp [hy]
    rw [heq]
    exact ((scaledMollifier_integrable hδ).comp_sub_left x₂).indicator hE_meas
  let B := Metric.ball x₁ δ ∪ Metric.ball x₂ δ
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet.union Metric.isOpen_ball.measurableSet
  have hB_fin : volume B < ⊤ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_ball_lt_top, measure_ball_lt_top⟩)
  let M : ℝ := (δ ^ (d + 1))⁻¹ * (Lρ : ℝ) * δ⁻¹ * ‖x₁ - x₂‖
  have hM_nonneg : 0 ≤ M := by positivity
  have hpw : ∀ y,
      ‖E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₁ - y) -
        E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₂ - y)‖ ≤
      B.indicator (fun _ => M) y := by
    intro y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      have hind : |E.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
        by_cases hyE : y ∈ E <;> simp [hyE]
      have hdiff : |scaledMollifier d δ (x₁ - y) - scaledMollifier d δ (x₂ - y)| ≤ M := by
        unfold scaledMollifier stdMollifier
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hδ _))]
        have hlip := hLρ.dist_le_mul (δ⁻¹ • (x₁ - y)) (δ⁻¹ • (x₂ - y))
        rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hδ)] at hlip
        have hsub : x₁ - y - (x₂ - y) = x₁ - x₂ := by abel
        rw [hsub] at hlip
        calc (δ ^ (d + 1))⁻¹ * |(stdBump d).normed volume (δ⁻¹ • (x₁ - y)) -
              (stdBump d).normed volume (δ⁻¹ • (x₂ - y))|
            ≤ (δ ^ (d + 1))⁻¹ * ((Lρ : ℝ) * (δ⁻¹ * ‖x₁ - x₂‖)) :=
              mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 (pow_nonneg hδ.le _))
          _ = M := by ring
      calc |E.indicator (fun _ => (1 : ℝ)) y| *
            |scaledMollifier d δ (x₁ - y) - scaledMollifier d δ (x₂ - y)|
          ≤ 1 * M := mul_le_mul hind hdiff (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · rw [Set.indicator_of_notMem hyB]
      have h1 : δ ≤ ‖x₁ - y‖ := by
        have : y ∉ Metric.ball x₁ δ := fun h => hyB (Or.inl h)
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using this
      have h2 : δ ≤ ‖x₂ - y‖ := by
        have : y ∉ Metric.ball x₂ δ := fun h => hyB (Or.inr h)
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using this
      rw [scaledMollifier_eq_zero_of_le_norm hδ h1, scaledMollifier_eq_zero_of_le_norm hδ h2]
      simp
  have hB_vol : (volume B).toReal ≤ 2 * δ ^ (d + 1) * V₁ := by
    have hfin : Module.finrank ℝ (Space (d + 1)) = d + 1 := by simp [Space]
    have hball : ∀ c : Space (d + 1),
        volume (Metric.ball c δ) = ENNReal.ofReal δ ^ (d + 1) * volume (Metric.ball (0 : Space (d + 1)) 1) := by
      intro c
      rw [Measure.addHaar_ball volume c hδ.le, hfin, ENNReal.ofReal_pow hδ.le]
    have hle : volume B ≤ 2 * (ENNReal.ofReal δ ^ (d + 1) * volume (Metric.ball (0 : Space (d + 1)) 1)) := by
      calc volume B ≤ volume (Metric.ball x₁ δ) + volume (Metric.ball x₂ δ) := measure_union_le _ _
        _ = 2 * (ENNReal.ofReal δ ^ (d + 1) * volume (Metric.ball (0 : Space (d + 1)) 1)) := by
            rw [hball x₁, hball x₂, two_mul]
    have hfin_rhs : 2 * (ENNReal.ofReal δ ^ (d + 1) * volume (Metric.ball (0 : Space (d + 1)) 1)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_ball_lt_top.ne)
    calc (volume B).toReal
        ≤ (2 * (ENNReal.ofReal δ ^ (d + 1) * volume (Metric.ball (0 : Space (d + 1)) 1))).toReal :=
          ENNReal.toReal_mono hfin_rhs hle
      _ = 2 * δ ^ (d + 1) * V₁ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
            ENNReal.toReal_ofReal hδ.le]
          simp [V₁, mul_assoc]
  have hint_rhs : Integrable (B.indicator (fun _ => M)) volume :=
    (integrableOn_const hB_fin.ne).integrable_indicator hB_meas
  calc |mollifiedCutoff Ω ε R x₁ - mollifiedCutoff Ω ε R x₂|
      = ‖∫ y, (E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₁ - y) -
          E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₂ - y))‖ := by
        rw [mollifiedCutoff_apply, mollifiedCutoff_apply, ← integral_sub hint1 hint2, Real.norm_eq_abs]
    _ ≤ ∫ y, ‖E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₁ - y) -
          E.indicator (fun _ => (1 : ℝ)) y * scaledMollifier d δ (x₂ - y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, B.indicator (fun _ => M) y :=
        integral_mono (hint1.sub hint2).norm hint_rhs hpw
    _ = (volume B).toReal * M := by
        rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
    _ ≤ (2 * δ ^ (d + 1) * V₁) * M :=
        mul_le_mul_of_nonneg_right hB_vol hM_nonneg
    _ = (4 * V₁ * (Lρ : ℝ) / ε) * ‖x₁ - x₂‖ := by
        dsimp only [M, δ]
        field_simp [hε.ne']
        ring

/- Part 3: Dyadic shell bounds for radial integrals -/

lemma volume_ball_space {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Space (d + 1)) r) =
      ENNReal.ofReal (r ^ (d + 1)) * volume (Metric.ball (0 : Space (d + 1)) 1) := by
  have hfin : Module.finrank ℝ (Space (d + 1)) = d + 1 := by simp [Space]
  rw [Measure.addHaar_ball volume (0 : Space (d + 1)) hr, hfin, ENNReal.ofReal_pow hr]

lemma volume_closedBall_space {d : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Space (d + 1)) r) =
      ENNReal.ofReal (r ^ (d + 1)) * volume (Metric.ball (0 : Space (d + 1)) 1) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_space hr]

lemma lintegral_norm_rpow_ball_le {d : ℕ} {α : ℝ} (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε,
      ENNReal.ofReal (‖z‖ ^ (α - (d + 1 : ℕ))) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (d + 1) *
        (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal / (1 - (2 : ℝ) ^ (-α))) * ε ^ α) := by
  let n : ℕ := d + 1
  let V₁ : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₁_eq : volume (Metric.ball (0 : Space (d + 1)) 1) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let A : ℕ → Set (Space (d + 1)) := fun k =>
    {z | ε * ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ ε * ((2 : ℝ) ^ k)⁻¹}
  have hcov : Metric.ball (0 : Space (d + 1)) ε \ {(0 : Space (d + 1))} ⊆ ⋃ k : ℕ, A k := by
    intro z ⟨hzb, hz0⟩
    rw [Metric.mem_ball, dist_zero_right] at hzb
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hgt : 1 < ε / ‖z‖ := (one_lt_div hzn).2 hzb
    have hex : ∃ m : ℕ, ε / ‖z‖ < (2 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (ε / ‖z‖)
      refine ⟨m, hm.trans_le ?_⟩
      have h1 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
      exact h1.trans h2
    let k := Nat.find hex
    have hk_lt : ε / ‖z‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_le : (2 : ℝ) ^ k ≤ ε / ‖z‖ := by
      cases hk : k with
      | zero => simp [hgt.le]
      | succ m =>
        have hnot := Nat.find_min hex (m := m) (by change m < k; rw [hk]; exact Nat.lt_succ_self m)
        exact not_lt.1 hnot
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have h1 : ε < ‖z‖ * (2 : ℝ) ^ (k + 1) := by linarith [(div_lt_iff₀ hzn).1 hk_lt]
      rw [← div_eq_mul_inv, div_le_iff₀ h2pos]
      exact h1.le
    · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h1 : ‖z‖ * (2 : ℝ) ^ k ≤ ε := by
        have := (le_div_iff₀ hzn).1 hk_le
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ h2pos]
      exact h1
  have hdiff_eq :
      ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) =
      ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε \ {(0 : Space (d + 1))},
        ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) := by
    have hres : volume.restrict (Metric.ball (0 : Space (d + 1)) ε \ {(0 : Space (d + 1))}) =
        volume.restrict (Metric.ball (0 : Space (d + 1)) ε) := by
      refine Measure.restrict_congr_set (ae_eq_set.2 ⟨by simp, ?_⟩)
      refine measure_mono_null (fun x hx => ?_) (measure_singleton (0 : Space (d + 1)))
      simp only [Set.mem_diff, Set.mem_singleton_iff, not_and, not_not] at hx
      exact hx.2 hx.1
    rw [hres]
  have hr_lt_one : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.2 hr_lt_one
  have hterm : ∀ k : ℕ,
      ∫⁻ z in A k, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ α) * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ k := by
    intro k
    have hrk_pos : 0 < ε * ((2 : ℝ) ^ k)⁻¹ := by positivity
    have hrk1_pos : 0 < ε * ((2 : ℝ) ^ (k + 1))⁻¹ := by positivity
    let M : ℝ := (ε * ((2 : ℝ) ^ k)⁻¹) ^ α * (ε * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-(n : ℝ))
    have hM_nonneg : 0 ≤ M := by positivity
    have hpw : ∀ z ∈ A k, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) ≤ ENNReal.ofReal M := by
      intro z ⟨hz1, hz2⟩
      have hzn : 0 < ‖z‖ := lt_of_lt_of_le hrk1_pos hz1
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sub_eq_add_neg, Real.rpow_add hzn]
      have h1 : ‖z‖ ^ α ≤ (ε * ((2 : ℝ) ^ k)⁻¹) ^ α :=
        Real.rpow_le_rpow hzn.le hz2 hα.le
      have h2 : ‖z‖ ^ (-(n : ℝ)) ≤ (ε * ((2 : ℝ) ^ (k + 1))⁻¹) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg hzn.le, Real.rpow_neg hrk1_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hrk1_pos _)
          (Real.rpow_le_rpow hrk1_pos.le hz1 (Nat.cast_nonneg n))
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hzn.le _) (by positivity)
    have hAk_sub : A k ⊆ Metric.closedBall (0 : Space (d + 1)) (ε * ((2 : ℝ) ^ k)⁻¹) := by
      intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    have hvol : volume (A k) ≤ ENNReal.ofReal ((ε * ((2 : ℝ) ^ k)⁻¹) ^ n * V₁) := by
      calc volume (A k)
          ≤ volume (Metric.closedBall (0 : Space (d + 1)) (ε * ((2 : ℝ) ^ k)⁻¹)) :=
            measure_mono hAk_sub
        _ = ENNReal.ofReal ((ε * ((2 : ℝ) ^ k)⁻¹) ^ n) * ENNReal.ofReal V₁ := by
            rw [volume_closedBall_space hrk_pos.le, hV₁_eq]
        _ = ENNReal.ofReal ((ε * ((2 : ℝ) ^ k)⁻¹) ^ n * V₁) :=
            (ENNReal.ofReal_mul (pow_nonneg hrk_pos.le _)).symm
    have hval : M * ((ε * ((2 : ℝ) ^ k)⁻¹) ^ n * V₁) =
        ((2 : ℝ) ^ n * V₁ * ε ^ α) * ((2 : ℝ) ^ (-α)) ^ k := by
      dsimp only [M]
      rw [Real.mul_rpow hε.le (by positivity), Real.mul_rpow hε.le (by positivity),
        Real.rpow_neg hε.le, Real.rpow_neg (by positivity),
        Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_inv,
        mul_pow, inv_pow]
      have h2k : (((2 : ℝ) ^ k)⁻¹) ^ α = ((2 : ℝ) ^ (-α)) ^ k := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h2k, pow_succ (2 : ℝ) k, mul_pow]
      have hεn : ε ^ n ≠ 0 := pow_ne_zero _ hε.ne'
      have h2kn : ((2 : ℝ) ^ k) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
      field_simp [hεn, h2kn]
    calc ∫⁻ z in A k, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ)))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal M := setLIntegral_mono measurable_const hpw
      _ = ENNReal.ofReal M * volume (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((ε * ((2 : ℝ) ^ k)⁻¹) ^ n * V₁) := by gcongr
      _ = ENNReal.ofReal (M * ((ε * ((2 : ℝ) ^ k)⁻¹) ^ n * V₁)) :=
          (ENNReal.ofReal_mul hM_nonneg).symm
      _ = ENNReal.ofReal (((2 : ℝ) ^ n * V₁ * ε ^ α) * ((2 : ℝ) ^ (-α)) ^ k) := by rw [hval]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ α) * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ k := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_nonneg]
  calc ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ)))
      = ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε \ {(0 : Space (d + 1))},
          ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) := hdiff_eq
    _ ≤ ∫⁻ z in ⋃ k : ℕ, A k, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (‖z‖ ^ (α - (n : ℝ))) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ α) * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ k :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ α) * ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ k :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ α) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (((2 : ℝ) ^ n * V₁ / (1 - (2 : ℝ) ^ (-α))) * ε ^ α) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_nonneg,
          ← ENNReal.ofReal_inv_of_pos h1mr_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma lintegral_norm_rpow_ball_compl_le {d : ℕ} {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z in (Metric.ball (0 : Space (d + 1)) ε)ᶜ,
      ENNReal.ofReal (‖z‖ ^ (-((d + 1 : ℕ) + β))) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (d + 1) *
        (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal / (1 - (2 : ℝ) ^ (-β))) * ε ^ (-β)) := by
  let n : ℕ := d + 1
  let V₁ : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hV₁_eq : volume (Metric.ball (0 : Space (d + 1)) 1) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let B : ℕ → Set (Space (d + 1)) := fun k =>
    {z | ε * (2 : ℝ) ^ k ≤ ‖z‖ ∧ ‖z‖ ≤ ε * (2 : ℝ) ^ (k + 1)}
  have hcov : (Metric.ball (0 : Space (d + 1)) ε)ᶜ ⊆ ⋃ k : ℕ, B k := by
    intro z hz
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
    have hge : 1 ≤ ‖z‖ / ε := (one_le_div hε).2 hz
    have hex : ∃ m : ℕ, ‖z‖ / ε < (2 : ℝ) ^ (m + 1) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (‖z‖ / ε)
      refine ⟨m, hm.trans_le ?_⟩
      have h1 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
      exact h1.trans h2
    let k := Nat.find hex
    have hk_lt : ‖z‖ / ε < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_le : (2 : ℝ) ^ k ≤ ‖z‖ / ε := by
      cases hk : k with
      | zero => simp [hge]
      | succ m =>
        have hnot := Nat.find_min hex (m := m) (by change m < k; rw [hk]; exact Nat.lt_succ_self m)
        exact not_lt.1 hnot
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · have := (le_div_iff₀ hε).1 hk_le
      linarith
    · have := (div_lt_iff₀ hε).1 hk_lt
      linarith
  have hr_lt_one : (2 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hβ)
  have hr_nonneg : 0 ≤ (2 : ℝ) ^ (-β) := Real.rpow_nonneg (by norm_num) _
  have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-β) := sub_pos.2 hr_lt_one
  have hterm : ∀ k : ℕ,
      ∫⁻ z in B k, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + β))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * (ENNReal.ofReal ((2 : ℝ) ^ (-β))) ^ k := by
    intro k
    have hrk_pos : 0 < ε * (2 : ℝ) ^ k := by positivity
    have hrk1_pos : 0 < ε * (2 : ℝ) ^ (k + 1) := by positivity
    let M : ℝ := (ε * (2 : ℝ) ^ k) ^ (-((n : ℝ) + β))
    have hM_nonneg : 0 ≤ M := by positivity
    have hpw : ∀ z ∈ B k, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + β))) ≤ ENNReal.ofReal M := by
      intro z ⟨hz1, _⟩
      have hzn : 0 < ‖z‖ := lt_of_lt_of_le hrk_pos hz1
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [M]
      rw [Real.rpow_neg hzn.le, Real.rpow_neg hrk_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hrk_pos _)
        (Real.rpow_le_rpow hrk_pos.le hz1 (by positivity))
    have hBk_sub : B k ⊆ Metric.closedBall (0 : Space (d + 1)) (ε * (2 : ℝ) ^ (k + 1)) := by
      intro z hz
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    have hvol : volume (B k) ≤ ENNReal.ofReal ((ε * (2 : ℝ) ^ (k + 1)) ^ n * V₁) := by
      calc volume (B k)
          ≤ volume (Metric.closedBall (0 : Space (d + 1)) (ε * (2 : ℝ) ^ (k + 1))) :=
            measure_mono hBk_sub
        _ = ENNReal.ofReal ((ε * (2 : ℝ) ^ (k + 1)) ^ n) * ENNReal.ofReal V₁ := by
            rw [volume_closedBall_space hrk1_pos.le, hV₁_eq]
        _ = ENNReal.ofReal ((ε * (2 : ℝ) ^ (k + 1)) ^ n * V₁) :=
            (ENNReal.ofReal_mul (pow_nonneg hrk1_pos.le _)).symm
    have hval : M * ((ε * (2 : ℝ) ^ (k + 1)) ^ n * V₁) =
        ((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * ((2 : ℝ) ^ (-β)) ^ k := by
      dsimp only [M]
      rw [neg_add, Real.rpow_add hrk_pos, Real.mul_rpow hε.le (by positivity),
        Real.mul_rpow hε.le (by positivity), Real.rpow_neg hε.le,
        Real.rpow_neg (by positivity), Real.rpow_natCast, Real.rpow_natCast,
        mul_pow, pow_succ (2 : ℝ) k, mul_pow]
      have h2k : ((2 : ℝ) ^ k) ^ (-β) = ((2 : ℝ) ^ (-β)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [h2k]
      have hεn : ε ^ n ≠ 0 := pow_ne_zero _ hε.ne'
      have h2kn : ((2 : ℝ) ^ k) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by norm_num))
      field_simp [hεn, h2kn]
    calc ∫⁻ z in B k, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + β)))
        ≤ ∫⁻ _ in B k, ENNReal.ofReal M := setLIntegral_mono measurable_const hpw
      _ = ENNReal.ofReal M * volume (B k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal ((ε * (2 : ℝ) ^ (k + 1)) ^ n * V₁) := by gcongr
      _ = ENNReal.ofReal (M * ((ε * (2 : ℝ) ^ (k + 1)) ^ n * V₁)) :=
          (ENNReal.ofReal_mul hM_nonneg).symm
      _ = ENNReal.ofReal (((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * ((2 : ℝ) ^ (-β)) ^ k) := by rw [hval]
      _ = ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * (ENNReal.ofReal ((2 : ℝ) ^ (-β))) ^ k := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr_nonneg]
  calc ∫⁻ z in (Metric.ball (0 : Space (d + 1)) ε)ᶜ, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + β)))
      ≤ ∫⁻ z in ⋃ k : ℕ, B k, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + β))) :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ z in B k, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + β))) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * (ENNReal.ofReal ((2 : ℝ) ^ (-β))) ^ k :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ (-β))) ^ k :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * V₁ * ε ^ (-β)) * (1 - ENNReal.ofReal ((2 : ℝ) ^ (-β)))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (((2 : ℝ) ^ n * V₁ / (1 - (2 : ℝ) ^ (-β))) * ε ^ (-β)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_nonneg,
          ← ENNReal.ofReal_inv_of_pos h1mr_pos, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/- Part 4: Main theorem assembly -/

lemma main_univ {d : ℕ} (s p : ℝ) (hp : 1 ≤ p) (u : Space (d + 1) → ℝ)
    (hsu : HasCompactSupport u) :
    ∃ q : ℕ → Space (d + 1) → ℝ,
      (∀ j, ContDiff ℝ ∞ (q j) ∧ HasCompactSupport (q j) ∧
        tsupport (q j) ⊆ (Set.univ : Set (Space (d + 1))) ∧ ∀ x, 0 ≤ q j x ∧ q j x ≤ 1) ∧
      (∀ K : Set (Space (d + 1)), IsCompact K → K ⊆ Set.univ →
        ∀ᶠ j in atTop, ∀ x ∈ K, q j x = 1) ∧
      Tendsto (fun j => energy s p Set.univ (fun x => u x - q j x * u x))
        atTop (nhds 0) := by
  let bump : ℕ → ContDiffBump (0 : Space (d + 1)) := fun j =>
    { rIn := (j : ℝ) + 1
      rOut := (j : ℝ) + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨fun j => bump j, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(bump j).contDiff, (bump j).hasCompactSupport, Set.subset_univ _,
      fun x => ⟨(bump j).nonneg, (bump j).le_one⟩⟩
  · intro K hK _
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Space (d + 1))
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (max R 0), fun j hj x hx => ?_⟩
    apply (bump j).one_of_mem_closedBall
    have h1 : x ∈ Metric.closedBall (0 : Space (d + 1)) R := hR hx
    rw [Metric.mem_closedBall] at h1 ⊢
    have h2 : max R 0 ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hj)
    have h3 : R ≤ max R 0 := le_max_left _ _
    change dist x 0 ≤ (j : ℝ) + 1
    linarith
  · obtain ⟨R, hR⟩ := hsu.isBounded.subset_closedBall (0 : Space (d + 1))
    have hp0 : p ≠ 0 := by linarith
    have hev : ∀ᶠ j in atTop, energy s p Set.univ (fun x => u x - bump j x * u x) = 0 := by
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil (max R 0), fun j hj => ?_⟩
      have hzero : ∀ x : Space (d + 1), u x - bump j x * u x = 0 := by
        intro x
        by_cases hx : x ∈ tsupport u
        · have h1 : x ∈ Metric.closedBall (0 : Space (d + 1)) R := hR hx
          have h2 : max R 0 ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 hj)
          have h3 : R ≤ max R 0 := le_max_left _ _
          have hmem : x ∈ Metric.closedBall (0 : Space (d + 1)) (bump j).rIn := by
            rw [Metric.mem_closedBall] at h1 ⊢
            change dist x 0 ≤ (j : ℝ) + 1
            linarith
          rw [(bump j).one_of_mem_closedBall hmem, one_mul, sub_self]
        · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, sub_self]
      unfold energy
      simp_rw [hzero, abs_zero, Real.zero_rpow hp0, sub_self, abs_zero, Real.zero_rpow hp0,
        zero_div, ENNReal.ofReal_zero, lintegral_zero]
      split_ifs <;> simp
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

lemma inner_slobodeckij_bound {d : ℕ} {s p ε C_v M_u : ℝ}
    (hp : 1 ≤ p) (hs_pos : 0 < s) (hsp_lt : s * p < 1) (hε : 0 < ε)
    (hCv_nonneg : 0 ≤ C_v) (hMu_nonneg : 0 ≤ M_u)
    {v : Space (d + 1) → ℝ}
    (hv_abs : ∀ x, |v x| ≤ M_u)
    (hv_lip : ∀ x y, |v x - v y| ≤ (C_v / ε) * ‖x - y‖)
    (x : Space (d + 1)) :
    ∫⁻ y, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p)) ≤
      ENNReal.ofReal ((C_v ^ p * ((2 : ℝ) ^ (d + 1) *
          (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal / (1 - (2 : ℝ) ^ (-(p - s * p)))) +
        (2 * M_u) ^ p * ((2 : ℝ) ^ (d + 1) *
          (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal / (1 - (2 : ℝ) ^ (-(s * p))))) *
        ε ^ (-(s * p))) := by
  have hp_pos : 0 < p := by linarith
  have hp0 : p ≠ 0 := hp_pos.ne'
  have hsp_pos : 0 < s * p := mul_pos hs_pos hp_pos
  have hα_pos : 0 < p - s * p := by linarith
  let V₁ : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
  let C_in : ℝ := (2 : ℝ) ^ (d + 1) * V₁ / (1 - (2 : ℝ) ^ (-(p - s * p)))
  let C_out : ℝ := (2 : ℝ) ^ (d + 1) * V₁ / (1 - (2 : ℝ) ^ (-(s * p)))
  have hCin_nonneg : 0 ≤ C_in := by
    have h1 : (2 : ℝ) ^ (-(p - s * p)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα_pos)
    have h2 : 0 < 1 - (2 : ℝ) ^ (-(p - s * p)) := sub_pos.2 h1
    have hV : 0 ≤ V₁ := ENNReal.toReal_nonneg
    positivity
  have hCout_nonneg : 0 ≤ C_out := by
    have h1 : (2 : ℝ) ^ (-(s * p)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hsp_pos)
    have h2 : 0 < 1 - (2 : ℝ) ^ (-(s * p)) := sub_pos.2 h1
    have hV : 0 ≤ V₁ := ENNReal.toReal_nonneg
    positivity
  let f : Space (d + 1) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p))
  have hsplit : ∫⁻ y, f y =
      (∫⁻ y in Metric.ball x ε, f y) + (∫⁻ y in (Metric.ball x ε)ᶜ, f y) := by
    rw [← lintegral_add_compl f Metric.isOpen_ball.measurableSet]
  rw [hsplit]
  have hpart1 : ∫⁻ y in Metric.ball x ε, f y ≤
      ENNReal.ofReal (C_v ^ p * C_in * ε ^ (-(s * p))) := by
    have hpw : ∀ y ∈ Metric.ball x ε,
        f y ≤ ENNReal.ofReal ((C_v / ε) ^ p) *
          ENNReal.ofReal (‖x - y‖ ^ ((p - s * p) - (d + 1 : ℕ))) := by
      intro y _
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hCv_nonneg hε.le) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hxy : x = y
      · subst hxy
        simp only [sub_self, norm_zero, abs_zero, Real.zero_rpow hp0, zero_div]
        exact mul_nonneg (Real.rpow_nonneg (div_nonneg hCv_nonneg hε.le) _)
          (Real.rpow_nonneg le_rfl _)
      · have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        calc |v x - v y| ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p)
            ≤ ((C_v / ε) * ‖x - y‖) ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p) :=
              div_le_div_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg _) (hv_lip x y) hp_pos.le)
                (Real.rpow_nonneg hpos.le _)
          _ = (C_v / ε) ^ p * (‖x - y‖ ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p)) := by
              rw [Real.mul_rpow (div_nonneg hCv_nonneg hε.le) hpos.le, mul_div_assoc]
          _ = (C_v / ε) ^ p * ‖x - y‖ ^ ((p - s * p) - (d + 1 : ℕ)) := by
              rw [← Real.rpow_sub hpos]
              congr 2; ring
    have htrans : ∫⁻ y in Metric.ball x ε,
        ENNReal.ofReal (‖x - y‖ ^ ((p - s * p) - (d + 1 : ℕ))) =
        ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε,
          ENNReal.ofReal (‖z‖ ^ ((p - s * p) - (d + 1 : ℕ))) := by
      have hmp : MeasurePreserving (fun y : Space (d + 1) => x - y) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hpre : (fun y : Space (d + 1) => x - y) ⁻¹' Metric.ball (0 : Space (d + 1)) ε =
          Metric.ball x ε := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
        (fun z => ENNReal.ofReal (‖z‖ ^ ((p - s * p) - (d + 1 : ℕ)))) _
    calc ∫⁻ y in Metric.ball x ε, f y
        ≤ ∫⁻ y in Metric.ball x ε,
            ENNReal.ofReal ((C_v / ε) ^ p) *
              ENNReal.ofReal (‖x - y‖ ^ ((p - s * p) - (d + 1 : ℕ))) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hpw
      _ = ENNReal.ofReal ((C_v / ε) ^ p) *
            ∫⁻ y in Metric.ball x ε,
              ENNReal.ofReal (‖x - y‖ ^ ((p - s * p) - (d + 1 : ℕ))) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal ((C_v / ε) ^ p) *
            ∫⁻ z in Metric.ball (0 : Space (d + 1)) ε,
              ENNReal.ofReal (‖z‖ ^ ((p - s * p) - (d + 1 : ℕ))) := by rw [htrans]
      _ ≤ ENNReal.ofReal ((C_v / ε) ^ p) *
            ENNReal.ofReal (C_in * ε ^ (p - s * p)) := by
          have := lintegral_norm_rpow_ball_le (d := d) hα_pos hε
          gcongr
      _ = ENNReal.ofReal ((C_v / ε) ^ p * (C_in * ε ^ (p - s * p))) :=
          (ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hCv_nonneg hε.le) _)).symm
      _ = ENNReal.ofReal (C_v ^ p * C_in * ε ^ (-(s * p))) := by
          congr 1
          rw [Real.div_rpow hCv_nonneg hε.le, Real.rpow_sub hε]
          have hεp : ε ^ p ≠ 0 := (Real.rpow_pos_of_pos hε p).ne'
          rw [Real.rpow_neg hε.le]
          field_simp [hεp]
  have hpart2 : ∫⁻ y in (Metric.ball x ε)ᶜ, f y ≤
      ENNReal.ofReal ((2 * M_u) ^ p * C_out * ε ^ (-(s * p))) := by
    have hpw : ∀ y ∈ (Metric.ball x ε)ᶜ,
        f y ≤ ENNReal.ofReal ((2 * M_u) ^ p) *
          ENNReal.ofReal (‖x - y‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p))) := by
      intro y hy
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxy_ge : ε ≤ ‖x - y‖ := by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hy
        exact hy
      have hpos : 0 < ‖x - y‖ := lt_of_lt_of_le hε hxy_ge
      have hdiff : |v x - v y| ≤ 2 * M_u := by
        calc |v x - v y| ≤ |v x| + |v y| := abs_sub _ _
          _ ≤ M_u + M_u := add_le_add (hv_abs x) (hv_abs y)
          _ = 2 * M_u := by ring
      rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hdiff hp_pos.le)
        (Real.rpow_nonneg hpos.le _)
    have htrans : ∫⁻ y in (Metric.ball x ε)ᶜ,
        ENNReal.ofReal (‖x - y‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p))) =
        ∫⁻ z in (Metric.ball (0 : Space (d + 1)) ε)ᶜ,
          ENNReal.ofReal (‖z‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p))) := by
      have hmp : MeasurePreserving (fun y : Space (d + 1) => x - y) volume volume := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hpre : (fun y : Space (d + 1) => x - y) ⁻¹' (Metric.ball (0 : Space (d + 1)) ε)ᶜ =
          (Metric.ball x ε)ᶜ := by
        ext y; simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      rw [← hpre]
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subLeft x).measurableEmbedding
        (fun z => ENNReal.ofReal (‖z‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p)))) _
    calc ∫⁻ y in (Metric.ball x ε)ᶜ, f y
        ≤ ∫⁻ y in (Metric.ball x ε)ᶜ,
            ENNReal.ofReal ((2 * M_u) ^ p) *
              ENNReal.ofReal (‖x - y‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p))) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet.compl hpw
      _ = ENNReal.ofReal ((2 * M_u) ^ p) *
            ∫⁻ y in (Metric.ball x ε)ᶜ,
              ENNReal.ofReal (‖x - y‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p))) :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal ((2 * M_u) ^ p) *
            ∫⁻ z in (Metric.ball (0 : Space (d + 1)) ε)ᶜ,
              ENNReal.ofReal (‖z‖ ^ (-(((d + 1 : ℕ) : ℝ) + s * p))) := by rw [htrans]
      _ ≤ ENNReal.ofReal ((2 * M_u) ^ p) *
            ENNReal.ofReal (C_out * ε ^ (-(s * p))) := by
          have := lintegral_norm_rpow_ball_compl_le (d := d) hsp_pos hε
          gcongr
      _ = ENNReal.ofReal ((2 * M_u) ^ p * C_out * ε ^ (-(s * p))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), mul_assoc]
  calc (∫⁻ y in Metric.ball x ε, f y) + (∫⁻ y in (Metric.ball x ε)ᶜ, f y)
      ≤ ENNReal.ofReal (C_v ^ p * C_in * ε ^ (-(s * p))) +
          ENNReal.ofReal ((2 * M_u) ^ p * C_out * ε ^ (-(s * p))) :=
        add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((C_v ^ p * C_in + (2 * M_u) ^ p * C_out) * ε ^ (-(s * p))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma double_slobodeckij_bound {d : ℕ} {s p ε C_inner C_vol : ℝ}
    {Ω A : Set (Space (d + 1))} {v : Space (d + 1) → ℝ}
    (hp : 1 ≤ p) (hε : 0 < ε) (hCinner : 0 ≤ C_inner) (hCvol : 0 ≤ C_vol)
    (hΩ_meas : MeasurableSet Ω) (hA_meas : MeasurableSet A)
    (hv_cont : Continuous v)
    (hv_zero : ∀ x ∈ Ω, x ∉ A → v x = 0)
    (hinner : ∀ x : Space (d + 1),
      ∫⁻ y, ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p)) ≤
        ENNReal.ofReal (C_inner * ε ^ (-(s * p))))
    (hvol : volume A ≤ ENNReal.ofReal (C_vol * ε)) :
    (∫⁻ x in Ω, ∫⁻ y in Ω,
      ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p))) ≤
      ENNReal.ofReal (2 * C_inner * C_vol * ε ^ (1 - s * p)) := by
  have hp0 : p ≠ 0 := by linarith
  let g : Space (d + 1) → Space (d + 1) → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (|v x - v y| ^ p / ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p))
  have hg_symm : ∀ x y, g x y = g y x := by
    intro x y; dsimp only [g]; rw [abs_sub_comm, norm_sub_rev]
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp only [Function.uncurry, g]
    fun_prop
  have hg_meas_y : ∀ x, Measurable (fun y => g x y) := fun x => by
    dsimp only [g]
    fun_prop
  have hcov : ∀ x ∈ Ω, ∀ y ∈ Ω,
      g x y ≤ A.indicator (fun _ => g x y) x + A.indicator (fun _ => g x y) y := by
    intro x hxΩ y hyΩ
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA]; exact le_self_add
    · by_cases hyA : y ∈ A
      · rw [Set.indicator_of_mem hyA]; exact le_add_self
      · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hyA, add_zero]
        dsimp only [g]
        rw [hv_zero x hxΩ hxA, hv_zero y hyΩ hyA,
          sub_self, abs_zero, Real.zero_rpow hp0, zero_div, ENNReal.ofReal_zero]
  have h1 : (∫⁻ x in Ω, ∫⁻ y in Ω, g x y) ≤
      (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) +
      (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) y) := by
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, g x y
        ≤ ∫⁻ x in Ω, ∫⁻ y in Ω,
            (A.indicator (fun _ => g x y) x + A.indicator (fun _ => g x y) y) :=
          setLIntegral_mono' hΩ_meas fun x hxΩ =>
            setLIntegral_mono' hΩ_meas fun y hyΩ => hcov x hxΩ y hyΩ
      _ = ∫⁻ x in Ω, ((∫⁻ y in Ω, A.indicator (fun _ => g x y) x) +
            (∫⁻ y in Ω, A.indicator (fun _ => g x y) y)) := by
          refine lintegral_congr fun x => lintegral_add_left ?_ _
          by_cases hxA : x ∈ A
          · simp only [Set.indicator_of_mem hxA]
            exact hg_meas_y x
          · simp only [Set.indicator_of_notMem hxA]
            exact measurable_const
      _ = (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) +
          (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) y) := by
          refine lintegral_add_left ?_ _
          have hm1 : Measurable (fun p : Space (d + 1) × Space (d + 1) =>
              A.indicator (fun _ => g p.1 p.2) p.1) := by
            have heq : (fun p : Space (d + 1) × Space (d + 1) =>
                A.indicator (fun _ => g p.1 p.2) p.1) =
                (A ×ˢ Set.univ).indicator (Function.uncurry g) := by
              ext ⟨x, y⟩; by_cases hx : x ∈ A <;> simp [hx]
            rw [heq]
            exact hg_meas.indicator (hA_meas.prod MeasurableSet.univ)
          exact hm1.lintegral_prod_right'
  have hswap : (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) y) =
      (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) := by
    have hm2 : AEMeasurable (Function.uncurry fun x y =>
        A.indicator (fun _ => g x y) y) ((volume.restrict Ω).prod (volume.restrict Ω)) := by
      have heq : (Function.uncurry fun x y => A.indicator (fun _ => g x y) y) =
          (Set.univ ×ˢ A).indicator (Function.uncurry g) := by
        ext ⟨x, y⟩; by_cases hy : y ∈ A <;> simp [hy]
      rw [heq]
      exact (hg_meas.indicator (MeasurableSet.univ.prod hA_meas)).aemeasurable
    rw [lintegral_lintegral_swap hm2]
    refine lintegral_congr fun y => lintegral_congr fun x => ?_
    by_cases hy : y ∈ A <;> simp [hy, hg_symm]
  have hterm1 : (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) ≤
      ENNReal.ofReal (C_inner * C_vol * ε ^ (1 - s * p)) := by
    have hle1 : ∀ x, (∫⁻ y in Ω, A.indicator (fun _ => g x y) x) ≤
        A.indicator (fun _ => ENNReal.ofReal (C_inner * ε ^ (-(s * p)))) x := by
      intro x
      by_cases hxA : x ∈ A
      · simp only [Set.indicator_of_mem hxA]
        exact (setLIntegral_le_lintegral _ _).trans (hinner x)
      · simp [Set.indicator_of_notMem hxA]
    calc ∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x
        ≤ ∫⁻ x in Ω, A.indicator (fun _ => ENNReal.ofReal (C_inner * ε ^ (-(s * p)))) x :=
          lintegral_mono hle1
      _ ≤ ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal (C_inner * ε ^ (-(s * p)))) x :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (C_inner * ε ^ (-(s * p))) * volume A := by
          rw [lintegral_indicator hA_meas, setLIntegral_const]
      _ ≤ ENNReal.ofReal (C_inner * ε ^ (-(s * p))) * ENNReal.ofReal (C_vol * ε) := by gcongr
      _ = ENNReal.ofReal (C_inner * C_vol * ε ^ (1 - s * p)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_one]
          ring
  calc ∫⁻ x in Ω, ∫⁻ y in Ω, g x y
      ≤ (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) +
        (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) y) := h1
    _ = (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) +
        (∫⁻ x in Ω, ∫⁻ y in Ω, A.indicator (fun _ => g x y) x) := by rw [hswap]
    _ ≤ ENNReal.ofReal (C_inner * C_vol * ε ^ (1 - s * p)) +
        ENNReal.ofReal (C_inner * C_vol * ε ^ (1 - s * p)) :=
        add_le_add hterm1 hterm1
    _ = ENNReal.ofReal (2 * C_inner * C_vol * ε ^ (1 - s * p)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma main_nonempty_compl {d : ℕ} (s p : ℝ) (Ω : Set (Space (d + 1)))
    (hΩ : HasLipschitzBoundary Ω) (hΩc : Ωᶜ.Nonempty)
    (hp : 1 ≤ p) (hs0 : 0 ≤ s) (hsp : s < 1 / p)
    (u : Space (d + 1) → ℝ) (hu : ContDiff ℝ ∞ u) (hsu : HasCompactSupport u) :
    ∃ q : ℕ → Space (d + 1) → ℝ,
      (∀ j, ContDiff ℝ ∞ (q j) ∧ HasCompactSupport (q j) ∧
        tsupport (q j) ⊆ Ω ∧ ∀ x, 0 ≤ q j x ∧ q j x ≤ 1) ∧
      (∀ K : Set (Space (d + 1)), IsCompact K → K ⊆ Ω →
        ∀ᶠ j in atTop, ∀ x ∈ K, q j x = 1) ∧
      Tendsto (fun j => energy s p Ω (fun x => u x - q j x * u x))
        atTop (nhds 0) := by
  have hp_pos : 0 < p := by linarith
  have hp0 : p ≠ 0 := hp_pos.ne'
  obtain ⟨R_u0, hRu0⟩ := hsu.isBounded.subset_closedBall (0 : Space (d + 1))
  let R_u : ℝ := max R_u0 0
  have hRu : ∀ x ∈ tsupport u, ‖x‖ ≤ R_u := by
    intro x hx
    have h1 : x ∈ Metric.closedBall (0 : Space (d + 1)) R_u0 := hRu0 hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact h1.trans (le_max_left _ _)
  let ε : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let R : ℕ → ℝ := fun j => (j : ℝ) + 2 + R_u
  have hε_pos : ∀ j, 0 < ε j := fun j => by dsimp only [ε]; positivity
  have hε_le_one : ∀ j, ε j ≤ 1 := fun j => by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  have hε_tendsto : Tendsto ε atTop (nhds 0) := by
    simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let q : ℕ → Space (d + 1) → ℝ := fun j => mollifiedCutoff Ω (ε j) (R j)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro j
    exact ⟨mollifiedCutoff_contDiff Ω (hε_pos j) (R j),
      mollifiedCutoff_hasCompactSupport hΩ.1 hΩc (hε_pos j) (R j),
      mollifiedCutoff_tsupport_subset_open hΩ.1 hΩc (hε_pos j) (R j),
      fun x => ⟨mollifiedCutoff_nonneg Ω (hε_pos j) (R j) x,
        mollifiedCutoff_le_one Ω (hε_pos j) (R j) x⟩⟩
  · intro K hK hKΩ
    by_cases hKne : K.Nonempty
    · obtain ⟨M_K, hMK⟩ := hK.isBounded.subset_closedBall (0 : Space (d + 1))
      obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne
        (Metric.continuous_infDist_pt Ωᶜ).continuousOn
      have hm_pos : 0 < Metric.infDist x₀ Ωᶜ := infDist_compl_pos hΩ.1 hΩc (hKΩ hx₀)
      have hev1 : ∀ᶠ j in atTop, 3 * ε j ≤ Metric.infDist x₀ Ωᶜ := by
        have h3 : Tendsto (fun j => 3 * ε j) atTop (nhds 0) := by
          simpa using hε_tendsto.const_mul 3
        exact (h3.eventually (gt_mem_nhds hm_pos)).mono fun _ h => h.le
      have hev2 : ∀ᶠ j in atTop, M_K ≤ R j - ε j := by
        rw [Filter.eventually_atTop]
        refine ⟨Nat.ceil (max M_K 0), fun j hj => ?_⟩
        have h1 : M_K ≤ (j : ℝ) := (le_max_left _ _).trans ((Nat.le_ceil _).trans (Nat.cast_le.2 hj))
        have h2 : 0 ≤ R_u := le_max_right _ _
        have h3 : ε j ≤ 1 := hε_le_one j
        dsimp only [R]
        linarith
      filter_upwards [hev1, hev2] with j hj1 hj2 x hx
      refine mollifiedCutoff_eq_one Ω (hε_pos j) (R j) (hj1.trans (hmin hx)) ?_
      have hxnorm : ‖x‖ ≤ M_K := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hMK hx
      exact hxnorm.trans hj2
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact Filter.Eventually.of_forall fun _ _ hx => hx.elim
  · obtain ⟨C_vol, hCvol_nonneg, ε₀, hε₀_pos, hvol⟩ :=
      exists_volume_near_boundary hΩ hΩc hsu
    obtain ⟨C_q, hCq_nonneg, hqlip⟩ := exists_mollifiedCutoff_lipschitz_const d
    obtain ⟨L_u, hLu⟩ := exists_lipschitz_of_contDiff_hasCompactSupport hu hsu
    obtain ⟨M_u0, hMu0⟩ := hu.continuous.norm.bounded_above_of_compact_support hsu.norm
    let M_u : ℝ := max M_u0 0
    have hMu_nonneg : 0 ≤ M_u := le_max_right _ _
    have hMu : ∀ x, |u x| ≤ M_u := fun x => by
      have h1 : |u x| ≤ M_u0 := by simpa [Real.norm_eq_abs] using hMu0 x
      exact h1.trans (le_max_left _ _)
    let A : ℕ → Set (Space (d + 1)) := fun j =>
      {x : Space (d + 1) | x ∈ Ω ∧ x ∈ tsupport u ∧ Metric.infDist x Ωᶜ < 3 * ε j}
    have hA_meas : ∀ j, MeasurableSet (A j) := fun j =>
      hΩ.1.measurableSet.inter (hsu.isClosed.measurableSet.inter
        (isOpen_lt (Metric.continuous_infDist_pt Ωᶜ) continuous_const).measurableSet)
    let v : ℕ → Space (d + 1) → ℝ := fun j x => u x - q j x * u x
    have hv_zero_outside : ∀ j, ∀ x ∈ Ω, x ∉ A j → v j x = 0 := by
      intro j x hxΩ hxA
      dsimp only [v]
      by_cases hxu : x ∈ tsupport u
      · have hd : 3 * ε j ≤ Metric.infDist x Ωᶜ := by
          by_contra hlt
          push_neg at hlt
          exact hxA ⟨hxΩ, hxu, hlt⟩
        have hxR : ‖x‖ ≤ R j - ε j := by
          have h1 : ‖x‖ ≤ R_u := hRu x hxu
          have h2 : ε j ≤ 1 := hε_le_one j
          dsimp only [R]
          linarith
        dsimp only [q]
        rw [mollifiedCutoff_eq_one Ω (hε_pos j) (R j) hd hxR, one_mul, sub_self]
      · rw [image_eq_zero_of_notMem_tsupport hxu, mul_zero, sub_self]
    have hv_abs_le : ∀ j x, |v j x| ≤ M_u := by
      intro j x
      have heq : v j x = (1 - q j x) * u x := by dsimp only [v]; ring
      rw [heq, abs_mul]
      have hq0 : 0 ≤ q j x := mollifiedCutoff_nonneg Ω (hε_pos j) (R j) x
      have hq1 : q j x ≤ 1 := mollifiedCutoff_le_one Ω (hε_pos j) (R j) x
      have h1q : |1 - q j x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc |1 - q j x| * |u x| ≤ 1 * M_u := mul_le_mul h1q (hMu x) (abs_nonneg _) zero_le_one
        _ = M_u := one_mul M_u
    have hLp_tendsto :
        Tendsto (fun j => ∫⁻ x in Ω, ENNReal.ofReal (|v j x| ^ p)) atTop (nhds 0) := by
      have hbound : ∀ᶠ j in atTop,
          ∫⁻ x in Ω, ENNReal.ofReal (|v j x| ^ p) ≤ ENNReal.ofReal (M_u ^ p * C_vol * ε j) := by
        filter_upwards [hε_tendsto.eventually (gt_mem_nhds hε₀_pos)] with j hj
        have hmono : ∀ x ∈ Ω,
            ENNReal.ofReal (|v j x| ^ p) ≤ (A j).indicator (fun _ => ENNReal.ofReal (M_u ^ p)) x := by
          intro x hxΩ
          by_cases hxA : x ∈ A j
          · rw [Set.indicator_of_mem hxA]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hv_abs_le j x) hp_pos.le)
          · rw [Set.indicator_of_notMem hxA, hv_zero_outside j x hxΩ hxA, abs_zero,
              Real.zero_rpow hp0, ENNReal.ofReal_zero]
        calc ∫⁻ x in Ω, ENNReal.ofReal (|v j x| ^ p)
            ≤ ∫⁻ x in Ω, (A j).indicator (fun _ => ENNReal.ofReal (M_u ^ p)) x :=
              setLIntegral_mono' hΩ.1.measurableSet hmono
          _ ≤ ∫⁻ x, (A j).indicator (fun _ => ENNReal.ofReal (M_u ^ p)) x :=
              setLIntegral_le_lintegral _ _
          _ = ENNReal.ofReal (M_u ^ p) * volume (A j) := by
              rw [lintegral_indicator (hA_meas j), setLIntegral_const]
          _ ≤ ENNReal.ofReal (M_u ^ p) * ENNReal.ofReal (C_vol * ε j) := by
              have := hvol (ε j) (hε_pos j) hj
              gcongr
          _ = ENNReal.ofReal (M_u ^ p * C_vol * ε j) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hMu_nonneg _), mul_assoc]
      have hrhs : Tendsto (fun j => ENNReal.ofReal (M_u ^ p * C_vol * ε j)) atTop (nhds 0) := by
        have h1 : Tendsto (fun j => M_u ^ p * C_vol * ε j) atTop (nhds 0) := by
          simpa using hε_tendsto.const_mul (M_u ^ p * C_vol)
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ => zero_le') hbound
    by_cases hs : s = 0
    · unfold energy
      simp only [hs, ↓reduceIte, add_zero]
      exact hLp_tendsto
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have hsp_lt : s * p < 1 := (lt_div_iff₀ hp_pos).1 hsp
      have hsp_pos : 0 < s * p := mul_pos hs_pos hp_pos
      have hα_pos : 0 < p - s * p := by linarith
      have h1msp_pos : 0 < 1 - s * p := sub_pos.2 hsp_lt
      let C_v : ℝ := (L_u : ℝ) + M_u * C_q
      have hCv_nonneg : 0 ≤ C_v := by positivity
      have hv_lip : ∀ j x y, |v j x - v j y| ≤ (C_v / ε j) * ‖x - y‖ := by
        intro j x y
        have h1 : v j x - v j y = (1 - q j x) * (u x - u y) - (q j x - q j y) * u y := by
          dsimp only [v]; ring
        rw [h1]
        have hq0 : 0 ≤ q j x := mollifiedCutoff_nonneg Ω (hε_pos j) (R j) x
        have hq1 : q j x ≤ 1 := mollifiedCutoff_le_one Ω (hε_pos j) (R j) x
        have h1q : |1 - q j x| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
        have hu_lip : |u x - u y| ≤ (L_u : ℝ) * ‖x - y‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hLu.dist_le_mul x y
        have hq_lip : |q j x - q j y| ≤ (C_q / ε j) * ‖x - y‖ :=
          hqlip Ω (ε j) (R j) (hε_pos j) x y
        have hLu_div : (L_u : ℝ) ≤ (L_u : ℝ) / ε j :=
          le_div_self (NNReal.coe_nonneg _) (hε_pos j) (hε_le_one j)
        calc |(1 - q j x) * (u x - u y) - (q j x - q j y) * u y|
            ≤ |(1 - q j x) * (u x - u y)| + |(q j x - q j y) * u y| := abs_sub _ _
          _ = |1 - q j x| * |u x - u y| + |q j x - q j y| * |u y| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * ((L_u : ℝ) * ‖x - y‖) + ((C_q / ε j) * ‖x - y‖) * M_u :=
              add_le_add (mul_le_mul h1q hu_lip (abs_nonneg _) zero_le_one)
                (mul_le_mul hq_lip (hMu y) (abs_nonneg _) (by positivity))
          _ ≤ ((L_u : ℝ) / ε j) * ‖x - y‖ + ((C_q / ε j) * ‖x - y‖) * M_u := by
              rw [one_mul]
              exact add_le_add (mul_le_mul_of_nonneg_right hLu_div (norm_nonneg _)) le_rfl
          _ = (C_v / ε j) * ‖x - y‖ := by dsimp only [C_v]; ring
      let V₁ : ℝ := (volume (Metric.ball (0 : Space (d + 1)) 1)).toReal
      let C_inner : ℝ :=
        C_v ^ p * ((2 : ℝ) ^ (d + 1) * V₁ / (1 - (2 : ℝ) ^ (-(p - s * p)))) +
        (2 * M_u) ^ p * ((2 : ℝ) ^ (d + 1) * V₁ / (1 - (2 : ℝ) ^ (-(s * p))))
      have hCinner_nonneg : 0 ≤ C_inner := by
        have h1 : (2 : ℝ) ^ (-(p - s * p)) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα_pos)
        have h2 : (2 : ℝ) ^ (-(s * p)) < 1 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hsp_pos)
        have h1' : 0 < 1 - (2 : ℝ) ^ (-(p - s * p)) := sub_pos.2 h1
        have h2' : 0 < 1 - (2 : ℝ) ^ (-(s * p)) := sub_pos.2 h2
        have hV : 0 ≤ V₁ := ENNReal.toReal_nonneg
        have hp1 : 0 ≤ C_v ^ p := Real.rpow_nonneg hCv_nonneg _
        have hp2 : 0 ≤ (2 * M_u) ^ p := Real.rpow_nonneg (by positivity) _
        positivity
      have hdouble_tendsto :
          Tendsto (fun j => ∫⁻ x in Ω, ∫⁻ y in Ω,
              ENNReal.ofReal (|v j x - v j y| ^ p /
                ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p))) atTop (nhds 0) := by
        have hbound : ∀ᶠ j in atTop,
            (∫⁻ x in Ω, ∫⁻ y in Ω,
              ENNReal.ofReal (|v j x - v j y| ^ p /
                ‖x - y‖ ^ (((d + 1 : ℕ) : ℝ) + s * p))) ≤
            ENNReal.ofReal (2 * C_inner * C_vol * (ε j) ^ (1 - s * p)) := by
          filter_upwards [hε_tendsto.eventually (gt_mem_nhds hε₀_pos)] with j hj
          have hv_cont : Continuous (v j) :=
            hu.continuous.sub ((mollifiedCutoff_contDiff Ω (hε_pos j) (R j)).continuous.mul hu.continuous)
          exact double_slobodeckij_bound hp (hε_pos j) hCinner_nonneg hCvol_nonneg
            hΩ.1.measurableSet (hA_meas j) hv_cont (hv_zero_outside j)
            (inner_slobodeckij_bound hp hs_pos hsp_lt (hε_pos j) hCv_nonneg hMu_nonneg
              (hv_abs_le j) (hv_lip j))
            (hvol (ε j) (hε_pos j) hj)
        have hrhs : Tendsto (fun j => ENNReal.ofReal (2 * C_inner * C_vol * (ε j) ^ (1 - s * p)))
            atTop (nhds 0) := by
          have hpow : Tendsto (fun j => (ε j) ^ (1 - s * p)) atTop (nhds 0) := by
            have h0 : Tendsto (fun t : ℝ => t ^ (1 - s * p)) (nhds 0) (nhds ((0 : ℝ) ^ (1 - s * p))) :=
              (Real.continuous_rpow_const h1msp_pos.le).tendsto 0
            rw [Real.zero_rpow h1msp_pos.ne'] at h0
            exact h0.comp hε_tendsto
          have h1 : Tendsto (fun j => 2 * C_inner * C_vol * (ε j) ^ (1 - s * p)) atTop (nhds 0) := by
            simpa using hpow.const_mul (2 * C_inner * C_vol)
          simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
          (Filter.Eventually.of_forall fun _ => zero_le') hbound
      unfold energy
      simp only [hs, ↓reduceIte]
      simpa using hLp_tendsto.add hdouble_tendsto

end OMA.P_mo_337435

theorem OMA.solution : type_of% @OMA.S_mo_337435.main := by
  intro d s p Ω hΩ hp hs0 hsp u hu hsu
  by_cases hΩc : Ωᶜ.Nonempty
  · exact OMA.P_mo_337435.main_nonempty_compl s p Ω hΩ hΩc hp hs0 hsp u hu hsu
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hΩc
    subst hΩc
    exact OMA.P_mo_337435.main_univ s p hp u hsu

