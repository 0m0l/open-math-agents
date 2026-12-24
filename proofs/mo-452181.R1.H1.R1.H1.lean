import OMAReductions.R_mo_452181_R1_H1_R1

-- Credit: @ordinarybob
-- Proves backward conditional-expectation pairing along an antitone filtration via
-- L² orthogonal projections (`condExpL2`) and Hilbert-space completeness.

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace Mo452181H1Proof

section

variable {X : Type} [m₀ : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma inner_eq_integral_mul (u v : Lp ℝ 2 μ) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_indicatorConstLp_one {s : Set X} (hs : MeasurableSet s) (u : Lp ℝ 2 μ) :
    ⟪u, indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)⟫_ℝ = ∫ x in s, u x ∂μ := by
  rw [inner_eq_integral_mul]
  have h1 : (fun x => u x * (indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)) x)
      =ᵐ[μ] s.indicator (fun x => u x) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top μ s)
      (c := (1 : ℝ))] with x hx
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [Set.indicator, hxs]
  rw [integral_congr_ae h1, integral_indicator hs]

private lemma aestronglyMeasurable_indicator_of_symmDiff_zero {m : MeasurableSpace X}
    {s t : Set X} (hs : MeasurableSet[m₀] s) (ht : MeasurableSet[m] t)
    (hzero : μ (symmDiff s t) = 0) :
    AEStronglyMeasurable[m] ((indicatorConstLp (μ := μ) 2 hs (measure_ne_top μ s) (1 : ℝ) : Lp ℝ 2 μ) : X → ℝ) μ := by
  let : MeasurableSpace X := m₀
  have hst : s =ᵐ[μ] t := ae_eq_set.mpr
    ⟨measure_mono_null Set.subset_union_left hzero,
     measure_mono_null Set.subset_union_right hzero⟩
  have hind : s.indicator (fun _ : X => (1 : ℝ)) =ᵐ[μ] t.indicator (fun _ : X => (1 : ℝ)) := by
    filter_upwards [hst] with x hx
    have hiff : x ∈ s ↔ x ∈ t := eq_iff_iff.mp hx
    by_cases hxs : x ∈ s
    · simp [Set.indicator, hxs, hiff.mp hxs]
    · simp [Set.indicator, hxs, mt hiff.mpr hxs]
  have hmeas : StronglyMeasurable[m] (t.indicator (fun _ : X => (1 : ℝ))) :=
    (@stronglyMeasurable_const _ _ m _ _).indicator ht
  exact hmeas.aestronglyMeasurable.congr
    ((indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := measure_ne_top μ s)
      (c := (1 : ℝ))).trans hind).symm

private lemma norm_toLp_le_one {w : X → ℝ} (hwb : ∀ x, |w x| ≤ 1)
    (hwLp : MemLp w 2 μ) : ‖hwLp.toLp w‖ ≤ 1 := by
  rw [Lp.norm_def]
  have h1 : eLpNorm (hwLp.toLp w) 2 μ ≤ eLpNorm (fun _ : X => (1 : ℝ)) 2 μ := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [hwLp.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_one]
    exact hwb x
  have h2 : eLpNorm (fun _ : X => (1 : ℝ)) 2 μ = 1 := by
    rw [eLpNorm_const (1 : ℝ) (by norm_num) (NeZero.ne μ)]
    simp [measure_univ]
  have h3 : eLpNorm (hwLp.toLp w) 2 μ ≤ 1 := h1.trans_eq h2
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) ENNReal.one_ne_top).mpr h3 |>.trans_eq
    ENNReal.toReal_one

private lemma antitone_nonneg_cauchy {a : ℕ → ℝ} (hanti : Antitone a) (hnn : ∀ n, 0 ≤ a n) :
    CauchySeq a := by
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  exact (tendsto_atTop_ciInf hanti hbdd).cauchySeq

end

end Mo452181H1Proof

theorem OMA.solution : OMA.R_mo_452181_R1_H1_R1.H1 := by
  intro X m₀ μ _ m hm hanti f hf w hwm hwb mt hmt
  let : MeasurableSpace X := m₀
  let F : Lp ℝ 2 μ := hf.toLp f
  let g : ℕ → Lp ℝ 2 μ := fun n => (condExpL2 ℝ ℝ (hm n) F : Lp ℝ 2 μ)
  have hg_meas : ∀ n, AEStronglyMeasurable[m n] (g n) μ :=
    fun n => aestronglyMeasurable_condExpL2 (hm n) F
  -- Step 1: Pythagoras along the decreasing subspaces gives CauchySeq g in L²(μ).
  have hinner_nk : ∀ {n k}, n ≤ k → ⟪g n, g k⟫_ℝ = ‖g k‖ ^ 2 := by
    intro n k hnk
    have hgk_mn : AEStronglyMeasurable[m n] (g k) μ := (hg_meas k).mono (hanti hnk)
    have h1 : ⟪g n, g k⟫_ℝ = ⟪F, g k⟫_ℝ := inner_condExpL2_eq_inner_fun (hm n) F (g k) hgk_mn
    have h2 : ⟪g k, g k⟫_ℝ = ⟪F, g k⟫_ℝ := inner_condExpL2_eq_inner_fun (hm k) F (g k) (hg_meas k)
    rw [h1, ← h2, real_inner_self_eq_norm_sq]
  have hpyth : ∀ {n k}, n ≤ k → ‖g n - g k‖ ^ 2 = ‖g n‖ ^ 2 - ‖g k‖ ^ 2 := by
    intro n k hnk
    rw [norm_sub_sq_real, hinner_nk hnk]
    ring
  have ha_anti : Antitone (fun n => ‖g n‖ ^ 2) := by
    intro n k hnk
    have h := hpyth hnk
    have hnn : 0 ≤ ‖g n - g k‖ ^ 2 := sq_nonneg _
    linarith
  have ha_cauchy : CauchySeq (fun n => ‖g n‖ ^ 2) :=
    Mo452181H1Proof.antitone_nonneg_cauchy ha_anti (fun n => sq_nonneg _)
  have hg_cauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff] at ha_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn k hk => ?_⟩
    have hle : ∀ {p q}, N ≤ p → p ≤ q → dist (g p) (g q) < ε := by
      intro p q hp hpq
      have hdist := hN p hp q (hp.trans hpq)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (ha_anti hpq))] at hdist
      rw [dist_eq_norm]
      have hsq : ‖g p - g q‖ ^ 2 < ε ^ 2 := by rw [hpyth hpq]; exact hdist
      nlinarith [norm_nonneg (g p - g q)]
    rcases le_total n k with hnk | hkn
    · exact hle hn hnk
    · rw [dist_comm]; exact hle hk hkn
  obtain ⟨G, hG_lim⟩ := cauchySeq_tendsto_of_complete hg_cauchy
  -- Step 2: G ∈ lpMeas (m N) for every N, hence AEStronglyMeasurable[mt] G μ.
  have hG_mn : ∀ N, AEStronglyMeasurable[m N] G μ := by
    intro N
    have hclosed : IsClosed (lpMeas ℝ ℝ (m N) 2 μ : Set (Lp ℝ 2 μ)) := by
      have : Fact (m N ≤ _) := ⟨hm N⟩
      have hcomp : CompleteSpace (lpMeas ℝ ℝ (m N) 2 μ) := inferInstance
      exact (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
    have hmem : G ∈ (lpMeas ℝ ℝ (m N) 2 μ : Set (Lp ℝ 2 μ)) := by
      refine hclosed.mem_of_tendsto hG_lim ?_
      rw [eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      exact mem_lpMeas_iff_aestronglyMeasurable.mpr ((hg_meas n).mono (hanti hn))
    exact mem_lpMeas_iff_aestronglyMeasurable.mp hmem
  have hG_mt : AEStronglyMeasurable[mt] G μ := by
    have hG0 : AEStronglyMeasurable[m₀] G μ := Lp.aestronglyMeasurable G
    let h : X → ℝ := hG0.mk G
    have hh_meas0 : Measurable[m₀] h := hG0.stronglyMeasurable_mk.measurable
    have hh_ae : G =ᵐ[μ] h := hG0.ae_eq_mk
    have hh_meast : Measurable[mt] h := by
      intro B hB
      rw [hmt]
      refine ⟨hh_meas0 hB, fun n => ?_⟩
      let hn : X → ℝ := (hG_mn n).mk G
      have hhn_meas : Measurable[m n] hn := (hG_mn n).stronglyMeasurable_mk.measurable
      have hhn_ae : h =ᵐ[μ] hn := hh_ae.symm.trans (hG_mn n).ae_eq_mk
      refine ⟨hn ⁻¹' B, hhn_meas hB, ?_⟩
      apply (measureReal_eq_zero_iff (μ := μ)).mpr
      refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hhn_ae)
      change h x ≠ hn x
      intro heq
      simp only [Set.mem_symmDiff, Set.mem_preimage, heq] at hx
      exact hx.elim (fun h1 => h1.2 h1.1) (fun h2 => h2.2 h2.1)
    exact hh_meast.stronglyMeasurable.aestronglyMeasurable.congr hh_ae.symm
  -- Step 3: G =ᵐ[μ] μ[f | mt] by uniqueness of conditional expectation.
  have hmt_le : mt ≤ m₀ := fun s hs => ((hmt s).mp hs).1
  have hG_condExp : (G : X → ℝ) =ᵐ[μ] μ[f | mt] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hmt_le (hf.integrable one_le_two)
      (fun s _ _ => ((Lp.memLp G).integrable one_le_two).integrableOn) ?_ hG_mt
    intro s hs _
    have hs0 : MeasurableSet[m₀] s := hmt_le s hs
    let χ : Lp ℝ 2 μ := indicatorConstLp 2 hs0 (measure_ne_top μ s) (1 : ℝ)
    have hconst : ∀ n, ⟪g n, χ⟫_ℝ = ⟪F, χ⟫_ℝ := by
      intro n
      obtain ⟨t, ht, hzero⟩ := ((hmt s).mp hs).2 n
      have hzero' : μ (symmDiff s t) = 0 := (measureReal_eq_zero_iff (μ := μ)).mp hzero
      have hχm : AEStronglyMeasurable[m n] (χ : X → ℝ) μ :=
        Mo452181H1Proof.aestronglyMeasurable_indicator_of_symmDiff_zero μ hs0 ht hzero'
      exact inner_condExpL2_eq_inner_fun (hm n) F χ hχm
    have hlim_inner : Tendsto (fun n => ⟪g n, χ⟫_ℝ) atTop (𝓝 ⟪G, χ⟫_ℝ) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hG_lim
    have hlim_const : Tendsto (fun n => ⟪g n, χ⟫_ℝ) atTop (𝓝 ⟪F, χ⟫_ℝ) := by
      simp_rw [hconst]; exact tendsto_const_nhds
    have heq_inner : ⟪G, χ⟫_ℝ = ⟪F, χ⟫_ℝ := tendsto_nhds_unique hlim_inner hlim_const
    rw [Mo452181H1Proof.inner_indicatorConstLp_one μ hs0 G,
      Mo452181H1Proof.inner_indicatorConstLp_one μ hs0 F] at heq_inner
    rw [heq_inner]
    exact setIntegral_congr_ae hs0 (hf.coeFn_toLp.mono fun x hx _ => hx)
  -- Step 4: Pair (f - μ[f | mt]) with w n via orthogonality of (F - g n) to w n.
  have hnorm_lim : Tendsto (fun n => ‖g n - G‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hG_lim
  refine squeeze_zero_norm (fun n => ?_) hnorm_lim
  have hwm0 : Measurable[m₀] (w n) := (hwm n).mono (hm n) le_rfl
  have hwLp : MemLp (w n) 2 μ := MemLp.of_bound hwm0.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hwb n x)
  let W : Lp ℝ 2 μ := hwLp.toLp (w n)
  have hWm : AEStronglyMeasurable[m n] (W : X → ℝ) μ :=
    (hwm n).stronglyMeasurable.aestronglyMeasurable.congr hwLp.coeFn_toLp.symm
  have hW_norm : ‖W‖ ≤ 1 := Mo452181H1Proof.norm_toLp_le_one μ (hwb n) hwLp
  have hint_eq : (∫ x, (f x - μ[f | mt] x) * w n x ∂μ) = ⟪F - G, W⟫_ℝ := by
    rw [Mo452181H1Proof.inner_eq_integral_mul]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hG_condExp, hwLp.coeFn_toLp, Lp.coeFn_sub F G]
      with x hfx hGx hwx hsub
    rw [hsub, Pi.sub_apply, hfx, hGx, hwx]
  have horth : ⟪F - g n, W⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_condExpL2_eq_inner_fun (hm n) F W hWm, sub_self]
  have hsplit : ⟪F - G, W⟫_ℝ = ⟪g n - G, W⟫_ℝ := by
    have : F - G = (F - g n) + (g n - G) := by abel
    rw [this, inner_add_left, horth, zero_add]
  rw [hint_eq, hsplit, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (g n - G) W).trans
    (mul_le_of_le_one_right (norm_nonneg _) hW_norm)
