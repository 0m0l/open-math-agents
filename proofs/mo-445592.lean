import OMAStatements.S_mo_445592
open OMA.S_mo_445592
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
lemma dim_null (K : Set ℂ) (hk : IsCompact K) (hd : dimH K < 2) :
    Tendsto (fun r : ℝ => volume (cthickening r K)) (𝓝[>] 0) (𝓝 0) := by
  have hH : Measure.hausdorffMeasure (Module.finrank ℝ ℂ) K = 0 := by
    have h : dimH K < ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num at hd ⊢; exact hd
    simpa [Complex.finrank_real_complex] using hausdorffMeasure_of_dimH_lt h
  have hK : volume K = 0 :=
    Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure ℂ)
      (Measure.hausdorffMeasure (Module.finrank ℝ ℂ)) hH
  have ht := tendsto_measure_cthickening_of_isCompact (μ := volume) hk
  rw [hK] at ht
  exact ht.mono_left nhdsWithin_le_nhds

set_option maxHeartbeats 800000 in
lemma dim_same (K S : Set ℂ) (hs : S.Countable) (d : ℝ) (hd : 1 < d) :
    dimH (K ∪ S) = dimH K ∧
    Measure.hausdorffMeasure d S = 0 := by
  have hp : 0 < d := zero_lt_one.trans hd
  let b : ℝ≥0 := ⟨d, hp.le⟩
  have h : dimH S < (b : ℝ≥0∞) := by
    rw [dimH_countable hs, ENNReal.coe_pos]
    exact hp
  exact ⟨by simp [dimH_union, dimH_countable hs], hausdorffMeasure_of_dimH_lt (d := b) h⟩
open Set Filter Topology Metric MeasureTheory

lemma cloud_tail (F : ℕ → Set ℂ) (hf : ∀ n, (F n).Finite)
    (hs : ∀ n, F n ⊆ closedBall 0 ((n : ℝ) + 1)⁻¹)
    (r : ℝ) (hr : 0 < r) :
    ∃ T : Set ℂ, T.Finite ∧ insert (0 : ℂ) (⋃ n, F n) ⊆ T ∪ closedBall 0 r := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hr))
  refine ⟨⋃ i : Fin N, F i.val, Set.finite_iUnion (fun i => hf i.val), ?_⟩
  intro x hx
  rcases hx with rfl | hx
  · exact Or.inr (mem_closedBall_self hr.le)
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  rcases lt_or_ge n N with h | h
  · exact Or.inl (mem_iUnion.2 ⟨⟨n, h⟩, hn⟩)
  · exact Or.inr (closedBall_subset_closedBall (le_of_lt (hN n h)) (hs n hn))

lemma cloud_properties (F : ℕ → Set ℂ) (hf : ∀ n, (F n).Finite)
    (hs : ∀ n, F n ⊆ closedBall 0 ((n : ℝ) + 1)⁻¹) :
    IsCompact (insert (0 : ℂ) (⋃ n, F n)) ∧ (insert (0 : ℂ) (⋃ n, F n)).Countable := by
  classical
  refine ⟨?_, (Set.countable_iUnion (fun n => (hf n).countable)).insert 0⟩
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_insert (0 : ℂ) _))
  obtain ⟨r, hr, hri⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hU i).mem_nhds hi)
  obtain ⟨T, hT, ht⟩ := cloud_tail F hf hs r hr
  have hfin : (T ∩ insert (0 : ℂ) (⋃ n, F n)).Finite := hT.subset inter_subset_left
  obtain ⟨t, ht'⟩ := hfin.isCompact.elim_finite_subcover U hU (inter_subset_right.trans hcov)
  refine ⟨insert i t, ?_⟩
  intro x hx
  rcases ht hx with h | h
  · obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.1 (ht' ⟨h, hx⟩)
    exact mem_iUnion₂.2 ⟨j, Finset.mem_insert_of_mem hj, hjx⟩
  · exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_self _ _, hri h⟩

lemma weak_zero (μ : ℕ → Measure ℂ) [∀ n, IsProbabilityMeasure (μ n)]
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun n => μ n (ball 0 r)ᶜ) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℂ) (fun n => (⟨μ n, inferInstance⟩ : ProbabilityMeasure ℂ)) atTop
      (𝓝 (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℂ)) := by
  refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
  change limsup (fun n => μ n F) atTop ≤ Measure.dirac (0 : ℂ) F
  by_cases h0 : (0 : ℂ) ∈ F
  · rw [Measure.dirac_apply_of_mem h0]
    exact limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => prob_le_one)
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hF.isOpen_compl 0 h0
    have hsubset : F ⊆ (ball (0 : ℂ) r)ᶜ := fun _ hx hy => hsub hy hx
    exact (limsup_le_limsup (u := fun n => μ n F) (f := atTop)
      (v := fun n => μ n (ball 0 r)ᶜ)
      (Eventually.of_forall fun n => measure_mono hsubset)).trans
        ((h r hr).limsup_eq.trans_le bot_le)


private lemma pick_scale (K : Set ℂ) (hk : IsCompact K) (hd : dimH K < 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ e : ℝ, 0 < e ∧ e < a ∧
      volume (cthickening e K) + volume (closedBall (0 : ℂ) e) <
        volume (closedBall (0 : ℂ) a) * ENNReal.ofReal a ∧
      ∃ F : Set ℂ, F.Finite ∧ F ⊆ closedBall 0 a ∧ closedBall 0 a ⊆ cthickening e F := by
  have h0 := dim_null {0} isCompact_singleton (by simp)
  have ht := (dim_null K hk hd).add h0
  rw [add_zero] at ht
  have hp := ENNReal.mul_pos_iff.mpr ⟨(Metric.measure_closedBall_pos volume (0 : ℂ) ha),
     (ENNReal.ofReal_pos.mpr ha)⟩
  obtain ⟨e, he, hea, hev⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)).and
      (ht.eventually (gt_mem_nhds hp)))).exists
  change 0 < e at he
  simp only [cthickening_singleton _ he.le] at hev
  obtain ⟨F, hs, hf, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : ℂ) a) he
  refine ⟨e, he, hea, hev, F, hf, hs, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  exact mem_cthickening_of_dist_le x y e F hy (mem_ball.mp hxy).le

private lemma finite_small (ε : ℕ → ℝ) (he : ∀ n, 0 < ε n) (w : ℕ → ℝ≥0∞)
    (h : Tendsto (fun n => w n * volume (closedBall (0 : ℂ) (ε n))) atTop (𝓝 0))
    (T : Set ℂ) (hf : T.Finite) :
    Tendsto (fun n => w n * volume (cthickening (ε n) T)) atTop (𝓝 0) := by
  induction T, hf using Set.Finite.induction_on with
  | empty => simp [cthickening_empty]
  | @insert x T _ _ ih =>
    have ht := h.add ih
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
    simp only [← singleton_union, cthickening_union, cthickening_singleton _ (he n).le]
    rw [← mul_add, ← Measure.addHaar_closedBall_center volume x (ε n)]
    exact mul_le_mul_right (measure_union_le _ _) _

private lemma outside (K S T : Set ℂ) (r e : ℝ) (he : 0 < e)
    (her : e < r / 2) (hs : S ⊆ T ∪ closedBall 0 (r / 2)) :
    (ball (0 : ℂ) r)ᶜ ∩ cthickening e (K ∪ S) ⊆
      cthickening e K ∪ cthickening e T := by
  rintro x ⟨hx, h⟩
  rw [cthickening_union] at h
  rcases h with h | h
  · exact Or.inl h
  have hu := cthickening_subset_of_subset e hs h
  rw [cthickening_union, (isCompact_closedBall _ _).cthickening_eq_biUnion_closedBall he.le] at hu
  rcases hu with ht | ht
  · exact Or.inr ht
  obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp ht
  exact (hx (mem_ball.mpr (calc
    dist x 0 ≤ dist x y + dist y 0 := dist_triangle _ _ _
    _ < r := by linarith [mem_closedBall.mp hy, mem_closedBall.mp hyx]))).elim

set_option maxHeartbeats 800000 in
private theorem general_case : ∀ (K : Set ℂ) (d : ℝ), IsCompact K →
    dimH K = ENNReal.ofReal d → 1 < d → d < 2 →
    ∃ L : Set ℂ, IsCompact L ∧ K ⊆ L ∧ (L \ K).Countable ∧
      dimH L = dimH K ∧
      (Measure.hausdorffMeasure d).restrict L = (Measure.hausdorffMeasure d).restrict K ∧
      (Measure.dirac (0 : ℂ)).MutuallySingular ((Measure.hausdorffMeasure d).restrict L) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∃ h : ∀ n, IsProbabilityMeasure (tubeLaw L (ε n)),
          Tendsto (β := ProbabilityMeasure ℂ) (fun n => (⟨tubeLaw L (ε n), h n⟩ : ProbabilityMeasure ℂ)) atTop
            (𝓝 (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℂ)) := by
  intro K d hk hdim hd hd'
  have hlt : dimH K < 2 := by
    rw [hdim]
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2)).mpr hd'
  let a (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hal : Tendsto a atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose ε he hea hv F hf hs hc using fun n => pick_scale K hk hlt (a n) (ha n)
  have hel : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hal
      (fun n => (he n).le) (fun n => (hea n).le)
  let S := insert (0 : ℂ) (⋃ n, F n)
  let L := K ∪ S
  obtain ⟨hsc, hsn⟩ := cloud_properties F hf hs
  have hl : IsCompact L := hk.union hsc
  obtain ⟨hD, hz⟩ := dim_same K S hsn d hd
  let V (n : ℕ) := volume (cthickening (ε n) L)
  have hV (n : ℕ) : volume (closedBall (0 : ℂ) (a n)) ≤ V n := by
    have hi : F n ⊆ L := fun x hx => Or.inr (Or.inr (mem_iUnion.mpr ⟨n, hx⟩))
    exact measure_mono ((hc n).trans (cthickening_subset_of_subset _ hi))
  have hpos (n : ℕ) : V n ≠ 0 :=
    ((Metric.measure_closedBall_pos volume _ (ha n)).trans_le (hV n)).ne'
  have hfin (n : ℕ) : V n ≠ ∞ := hl.cthickening.measure_lt_top.ne
  have hprob (n : ℕ) : IsProbabilityMeasure (tubeLaw L (ε n)) := by
    constructor
    rw [tubeLaw, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel (hpos n) (hfin n)
  refine ⟨L, hl, subset_union_left, hsn.mono ?_, hD, ?_, ?_, ε,
    tendsto_nhdsWithin_iff.mpr ⟨hel, Eventually.of_forall he⟩, hprob, ?_⟩
  · exact fun x hx => hx.1.resolve_left hx.2
  · apply Measure.restrict_congr_set
    apply union_ae_eq_left_iff_ae_subset.mpr
    have ho : ∀ᵐ x ∂(Measure.hausdorffMeasure d : Measure ℂ), x ∉ S := by
      rw [ae_iff]
      simpa using hz
    filter_upwards [ho] with x hx
    exact fun h => (hx h).elim
  · refine Measure.MutuallySingular.mk (s := Sᶜ) (t := S) ?_ ?_ (by simp)
    · simp [Measure.dirac_apply' _ hsc.isClosed.measurableSet.compl, S]
    · rw [Measure.restrict_apply hsc.isClosed.measurableSet]
      exact measure_mono_null inter_subset_left hz
  · have : ∀ n, IsProbabilityMeasure (tubeLaw L (ε n)) := hprob
    apply weak_zero (fun n => tubeLaw L (ε n))
    intro r hr
    obtain ⟨T, ht, htail⟩ := cloud_tail F hf hs (r / 2) (half_pos hr)
    have small (B : ℕ → ℝ≥0∞) (hb : ∀ n, B n ≤
        volume (cthickening (ε n) K) + volume (closedBall (0 : ℂ) (ε n))) :
        Tendsto (fun n => (V n)⁻¹ * B n) atTop (𝓝 0) := by
      have ht' := ENNReal.tendsto_ofReal hal
      rw [ENNReal.ofReal_zero] at ht'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
        (fun _ => zero_le) fun n => (ENNReal.inv_mul_le_iff (hpos n) (hfin n)).mpr ?_
      exact (hb n).trans ((hv n).le.trans (mul_le_mul_left (hV n) _))
    have hK := small (fun n => volume (cthickening (ε n) K)) (fun _ => le_add_right le_rfl)
    have hB := small (fun n => volume (closedBall (0 : ℂ) (ε n))) (fun _ => le_add_left le_rfl)
    have hsum := hK.add (finite_small ε he (fun n => (V n)⁻¹) hB T ht)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hel.eventually (gt_mem_nhds (half_pos hr))] with n hn
    rw [tubeLaw, Measure.smul_apply, Measure.restrict_apply isOpen_ball.measurableSet.compl,
      ← mul_add]
    exact mul_le_mul_right ((measure_mono (outside K S T r (ε n) (he n) hn htail)).trans
      (measure_union_le _ _)) _
lemma julia_props (c : ℂ) : IsCompact (julia c) ∧ ∀ x : ℂ, -x ∈ julia c ↔ x ∈ julia c := by
  let p : ℂ → ℂ := fun w => w ^ 2 + c
  have growth (w : ℂ) (hw : ‖c‖ + 2 ≤ ‖w‖) : ‖w‖ + 1 ≤ ‖p w‖ := by
    refine le_trans ?_ (norm_sub_le_norm_add (w ^ 2) c)
    rw [norm_pow]
    nlinarith [norm_nonneg c, sq_nonneg (‖w‖ - 2)]
  have bound : filled c ⊆ closedBall 0 (‖c‖ + 2) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra! hout
    have hn (n : ℕ) : (n : ℝ) + ‖z‖ ≤ ‖p^[n] z‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', Nat.cast_succ]
        have h := growth (p^[n] z) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    exact hz (tendsto_atTop_mono hn
      (tendsto_atTop_add_const_right atTop ‖z‖ tendsto_natCast_atTop_atTop))
  refine ⟨(isCompact_closedBall (0 : ℂ) (‖c‖ + 2)).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_minimal bound isClosed_closedBall)), ?_⟩
  have hneg : (Homeomorph.neg ℂ) ⁻¹' filled c = filled c := by
    ext x
    change (¬ Tendsto (fun n : ℕ => ‖p^[n] (-x)‖) atTop atTop) ↔
      ¬ Tendsto (fun n : ℕ => ‖p^[n] x‖) atTop atTop
    apply not_congr
    apply tendsto_congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ n =>
      have hp : p (-x) = p x := by simp [p]
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hp]
  intro x
  change x ∈ (Homeomorph.neg ℂ) ⁻¹' frontier (filled c) ↔ x ∈ frontier (filled c)
  rw [Homeomorph.preimage_frontier, hneg]

private lemma sym_restrict (ν : Measure ℂ) (S : Set ℂ)
    (hν : Measure.map (fun x : ℂ => -x) ν = ν)
    (hS : (fun x : ℂ => -x) ⁻¹' S = S) :
    Measure.map (fun x : ℂ => -x) (ν.restrict S) = ν.restrict S := by
  have h := (show MeasurableEmbedding (fun x : ℂ => -x) from
    measurableEmbedding_neg).restrict_map ν S
  rw [hν, hS] at h
  exact h.symm

lemma sym_limit (K : Set ℂ) (hs : ∀ x, -x ∈ K ↔ x ∈ K) (d : ℝ)
    (ε : ℕ → ℝ) (h : ∀ n, IsProbabilityMeasure (tubeLaw K (ε n)))
    (μ : ProbabilityMeasure ℂ)
    (ht : Tendsto (β := ProbabilityMeasure ℂ) (fun n => (⟨tubeLaw K (ε n), h n⟩ : ProbabilityMeasure ℂ)) atTop (𝓝 μ)) :
    Measure.map (fun x : ℂ => -x) (μ : Measure ℂ) = (μ : Measure ℂ) ∧
    Measure.map (fun x : ℂ => -x) ((Measure.hausdorffMeasure d).restrict K) =
      (Measure.hausdorffMeasure d).restrict K := by
  have hi : Isometry (fun x : ℂ => -x) := isometry_neg
  constructor
  · have him : (fun x : ℂ => -x) '' K = K := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hs y).mpr hy
      · intro hx
        exact ⟨-x, (hs x).mpr hx, neg_neg x⟩
    have htube (r : ℝ) : (fun x : ℂ => -x) ⁻¹' cthickening r K = cthickening r K := by
      ext x
      have he := Metric.infEDist_image (x := x) (t := K) hi
      rw [him] at he
      rw [mem_preimage, mem_cthickening_iff, mem_cthickening_iff, he]
    let ν (n : ℕ) : ProbabilityMeasure ℂ := ⟨tubeLaw K (ε n), h n⟩
    have hn (n : ℕ) : (ν n).map hi.continuous.measurable.aemeasurable = ν n := by
      apply Subtype.ext
      change Measure.map (fun x : ℂ => -x) (tubeLaw K (ε n)) = tubeLaw K (ε n)
      rw [tubeLaw, Measure.map_smul, sym_restrict volume _ (Measure.map_neg_eq_self volume)
        (htube (ε n))]
    have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ ht hi.continuous
    simp only [hn] at hl
    exact congrArg (fun ρ : ProbabilityMeasure ℂ => (ρ : Measure ℂ))
      (tendsto_nhds_unique hl ht)
  · refine sym_restrict _ K ?_ (Set.ext hs)
    have hsur : Function.Surjective (fun x : ℂ => -x) := fun x => ⟨-x, neg_neg x⟩
    rw [hi.map_hausdorffMeasure (Or.inr hsur), hsur.range_eq, Measure.restrict_univ]

lemma halves (μ ν : Measure ℂ)
    (hμ : Measure.map (fun x : ℂ => -x) μ = μ)
    (hν : Measure.map (fun x : ℂ => -x) ν = ν)
    (A : Set ℂ) (ha : MeasurableSet A)
    (hd : Disjoint A ((fun x : ℂ => -x) ⁻¹' A)) :
    μ A * ν (A ∪ ((fun x : ℂ => -x) ⁻¹' A)) =
      ν A * μ (A ∪ ((fun x : ℂ => -x) ⁻¹' A)) := by
  have hm : Measurable (fun x : ℂ => -x) := measurable_neg
  have hu (ρ : Measure ℂ) (hρ : Measure.map (fun x : ℂ => -x) ρ = ρ) :
      ρ (A ∪ ((fun x : ℂ => -x) ⁻¹' A)) = ρ A + ρ A := by
    rw [measure_union hd (hm ha), ← Measure.map_apply hm ha, hρ]
  rw [hu μ hμ, hu ν hν, mul_add, mul_add, mul_comm (μ A) (ν A)]


lemma pack (A : Set ℂ) (ha : IsCompact A) (r : ℝ) (hr : 0 < r) :
    ∃ F : Finset ℂ, A ⊆ ⋃ x ∈ F, closedBall x (2*r) ∧
      (F.card : ℝ≥0∞) * volume (ball (0 : ℂ) r) ≤ volume (cthickening r A) := by
  classical
  let t : ℝ≥0 := ⟨r, hr.le⟩
  have ht : 0 < t := hr
  obtain ⟨N, _, hN, hc⟩ := Metric.exists_finite_isCover_of_isCompact ht.ne' ha
  have hp : packingNumber (2*t) A ≠ ⊤ :=
    ((packingNumber_two_mul_le_externalCoveringNumber t A).trans_lt
      (hc.externalCoveringNumber_le_encard.trans_lt hN.encard_lt_top)).ne
  have hf : (maximalSeparatedSet (2*t) A).Finite :=
    Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hp).trans_ne hp)
  let F := hf.toFinset
  have hF : (↑F : Set ℂ) = maximalSeparatedSet (2*t) A := hf.coe_toFinset
  have hrad : ((2*t : ℝ≥0) : ℝ) = 2*r := by rw [two_mul, two_mul]; rfl
  have hs : (↑F : Set ℂ) ⊆ A := by rw [hF]; exact maximalSeparatedSet_subset
  refine ⟨F, ?_, ?_⟩
  · have h := (isCover_maximalSeparatedSet hp).subset_iUnion_closedBall
    rw [← hF, hrad] at h
    exact h
  · have hd : (↑F : Set ℂ).PairwiseDisjoint (fun x => ball x r) := by
      rw [hF]
      intro x hx y hy hxy
      apply Set.disjoint_left.mpr
      intro z hzx hzy
      have hlt : dist x y < 2*r := by
        linarith [dist_triangle x z y, dist_comm x z, mem_ball.mp hzx, mem_ball.mp hzy]
      have he := edist_lt_ofReal.mpr hlt
      rw [← hrad, ENNReal.ofReal_coe_nnreal] at he
      exact he.not_ge (isSeparated_maximalSeparatedSet hx hy hxy).le
    have sub : (⋃ x ∈ F, ball x r) ⊆ cthickening r A := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
      exact mem_cthickening_of_dist_le z x r A (hs hx) (mem_ball.mp hzx).le
    have hv := measure_mono (μ := (volume : Measure ℂ)) sub
    rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball)] at hv
    simpa only [Measure.addHaar_ball_center volume, Finset.sum_const, nsmul_eq_mul] using hv


lemma shrinking (ν : ℕ → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ)
    (ht : Tendsto ν atTop (𝓝 μ)) (A : Set ℂ) (ha : IsCompact A)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) :
    limsup (fun n => (ν n : Measure ℂ) (cthickening (ε n) A)) atTop ≤ (μ : Measure ℂ) A := by
  apply ge_of_tendsto ((tendsto_measure_cthickening_of_isCompact (μ := (μ : Measure ℂ)) ha).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine le_trans ?_ (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht
    (isClosed_cthickening (δ := r) (E := A)))
  refine limsup_le_limsup ?_
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < r from hr))] with n hn
  exact measure_mono (cthickening_mono hn.le A)

set_option maxHeartbeats 800000 in
lemma covering_bound (A : Set ℂ) (ha : IsCompact A) (d : ℝ) (hd : 0 < d)
    (ε : ℕ → ℝ) (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) :
    Measure.hausdorffMeasure d A ≤ liminf (fun n => cost A d (ε n)) atTop := by
  classical
  choose F hc hv using fun n => pack A ha (ε n) (hp n)
  let R (n : ℕ) := ENNReal.ofReal (4 * ε n)
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R] using ENNReal.tendsto_ofReal (he.const_mul 4)
  let T (n : ℕ) (x : ↥(F n)) := closedBall (x : ℂ) (2 * ε n)
  have hT (n : ℕ) (i : ↥(F n)) : ediam (T n i) ≤ R n := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    linarith [dist_triangle_right x y (i : ℂ), mem_closedBall.mp hx, mem_closedBall.mp hy]
  have hcov (n : ℕ) : A ⊆ ⋃ i, T n i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc n hx)
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  refine (Measure.hausdorffMeasure_le_liminf_sum d A R hR T (Eventually.of_forall hT)
    (Eventually.of_forall hcov)).trans (liminf_le_liminf (Eventually.of_forall fun n => ?_))
  let V := volume (ball (0 : ℂ) (ε n))
  have h0 : V ≠ 0 := (Metric.measure_ball_pos volume _ (hp n)).ne'
  have hf : V ≠ ∞ := measure_ball_lt_top.ne
  calc
    _ ≤ ∑ _i : ↥(F n), (R n) ^ d :=
      Finset.sum_le_sum fun i _ => ENNReal.rpow_le_rpow (hT n i) hd.le
    _ = ((F n).card : ℝ≥0∞) * V * ((R n) ^ d / V) := by
      rw [mul_assoc, ENNReal.mul_div_cancel h0 hf]
      simp [nsmul_eq_mul]
    _ ≤ cost A d (ε n) := mul_le_mul_left (hv n) _

lemma tube_mass (K : Set ℂ) (r : ℝ) (h : IsProbabilityMeasure (tubeLaw K r)) :
    tubeLaw K r (cthickening r K) = 1 := by
  rw [← measure_univ (μ := tubeLaw K r)]
  simp only [tubeLaw, Measure.smul_apply, Measure.restrict_apply isClosed_cthickening.measurableSet,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, inter_self]

lemma cost_factor (K A : Set ℂ) (hs : A ⊆ K) (d r : ℝ)
    (h : IsProbabilityMeasure (tubeLaw K r)) :
    cost A d r = tubeLaw K r (cthickening r A) * cost K d r := by
  have hm := tube_mass K r h
  rw [tubeLaw, Measure.smul_apply, Measure.restrict_apply isClosed_cthickening.measurableSet,
    inter_self, smul_eq_mul] at hm
  rw [tubeLaw, Measure.smul_apply, Measure.restrict_apply isClosed_cthickening.measurableSet,
    inter_eq_left.mpr (cthickening_subset_of_subset r hs), smul_eq_mul]
  unfold cost
  conv_lhs => rw [← one_mul (volume _), ← hm]
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_445592.main := by
  refine ⟨general_case, ?_⟩
  intro c d _ _ hd _ ε hp he h μ ht
  obtain ⟨hk, hs⟩ := julia_props c
  obtain ⟨hm, hh⟩ := sym_limit (julia c) hs d ε h μ ht
  let ν (n : ℕ) : ProbabilityMeasure ℂ := ⟨tubeLaw (julia c) (ε n), h n⟩
  refine ⟨?_, halves _ _ hm hh, ?_⟩
  · refine le_antisymm prob_le_one ?_
    have hu := shrinking ν μ ht _ hk ε he
    simpa only [ν, ProbabilityMeasure.coe_mk, tube_mass _ _ (h _), limsup_const] using hu
  · intro hC
    let C := liminf (fun n => cost (julia c) d (ε n)) atTop
    have bound (A : Set ℂ) (ha : IsCompact A) (sub : A ⊆ julia c) :
        Measure.hausdorffMeasure d A ≤ (μ : Measure ℂ) A * C := by
      let u (n : ℕ) := (ν n : Measure ℂ) (cthickening (ε n) A)
      let v (n : ℕ) := cost (julia c) d (ε n)
      have hl : limsup u atTop ≤ (μ : Measure ℂ) A := shrinking ν μ ht A ha ε he
      have hf : limsup u atTop ≠ ∞ := (hl.trans_lt (measure_lt_top _ _)).ne
      have heq : (fun n => cost A d (ε n)) = u * v :=
        funext fun n => cost_factor _ _ sub d _ (h n)
      have hb := covering_bound A ha d (zero_lt_one.trans hd) ε hp he
      rw [heq] at hb
      exact hb.trans ((ENNReal.liminf_mul_le (Or.inr hC) (Or.inl hf)).trans
        (mul_le_mul_left hl _))
    let H := (Measure.hausdorffMeasure d).restrict (julia c)
    have : IsFiniteMeasure H := by
      constructor
      unfold H
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact (bound _ hk Subset.rfl).trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _)
        (lt_top_iff_ne_top.mpr hC))
    apply Measure.le_iff.mpr
    intro B hB
    change H B ≤ (C • (μ : Measure ℂ)) B
    rw [hB.measure_eq_iSup_isCompact H, Measure.smul_apply, smul_eq_mul, mul_comm C]
    refine iSup_le fun A => iSup_le fun hAB => iSup_le fun ha => ?_
    unfold H
    rw [Measure.restrict_apply ha.isClosed.measurableSet]
    exact (bound _ (ha.inter_right hk.isClosed) inter_subset_right).trans
      (mul_le_mul_left (measure_mono (inter_subset_left.trans hAB)) _)
