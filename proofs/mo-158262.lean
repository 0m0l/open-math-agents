import OMAStatements.S_mo_158262

open OMA.S_mo_158262
open Set MeasureTheory ProbabilityTheory TopologicalSpace

namespace OMA.P_mo_158262

variable {G : Type*} [MetricSpace G] [SecondCountableTopology G]
    [Group G] [IsTopologicalGroup G]

lemma sh_zero (w : Path G) : shift 0 w = w := by
  apply Subtype.ext
  ext s
  change w.val (s + 0) * (w.val 0)⁻¹ = w.val s
  simp [w.property]

lemma sh_add (s t : ℝ) (w : Path G) : shift s (shift t w) = shift (s+t) w := by
  apply Subtype.ext
  ext a
  change w.val (a+s+t) * (w.val t)⁻¹ * (w.val (s+t) * (w.val t)⁻¹)⁻¹ =
    w.val (a+(s+t)) * (w.val (s+t))⁻¹
  rw [add_assoc a s t, mul_inv_rev, inv_inv]
  group

lemma sh_inj (t : ℝ) : Function.Injective (shift t : Path G → Path G) := by
  intro x y h
  have := congrArg (shift (-t)) h
  simpa only [sh_add, neg_add_cancel, sh_zero] using this

lemma sh_cont (t : ℝ) : Continuous (shift t : Path G → Path G) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path G × ℝ => p.1.val (p.2+t) * (p.1.val t)⁻¹)
  fun_prop

lemma orbit_cont (w : Path G) : Continuous (fun t : ℝ => shift t w) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℝ × ℝ => w.val (p.2+p.1) * (w.val p.1)⁻¹)
  fun_prop

lemma full_of_nondirac (μ : Measure (Path G)) [IsProbabilityMeasure μ]
    (h : ErgodicShifts μ) (hn : ∀ w, μ {w} ≠ 1) : HasAll μ := by
  classical
  let F : Set (Path G) := {w | ∀ t : ℝ, 0 ≤ t → shift t w = w}
  have hFclosed : IsClosed F := by
    have he : F = ⋂ t ∈ Ici (0:ℝ), {w | shift t w = w} := by ext w; simp [F]
    rw [he]
    exact isClosed_biInter fun t _ => isClosed_eq (sh_cont t) continuous_id
  have hinv (t : ℝ) (ht : 0 ≤ t) : shift t ⁻¹' F = F := by
    ext w
    change (∀ s : ℝ, 0 ≤ s → shift s (shift t w) = shift t w) ↔
      (∀ s : ℝ, 0 ≤ s → shift s w = w)
    constructor
    · intro hw s hs
      apply sh_inj t
      rw [sh_add, add_comm t s, ← sh_add]
      exact hw s hs
    · intro hw s hs
      rw [hw t ht, hw s hs]
  have hF : μ F = 0 := by
    rcases h.trivial F hFclosed.measurableSet hinv with hz | hc
    · exact hz
    have hone (B : Set (Path G)) (hB : MeasurableSet B) : μ B = 0 ∨ μ Bᶜ = 0 := by
      have hInv : ∀ t : ℝ, 0 ≤ t → shift t ⁻¹' (B ∩ F) = B ∩ F := by
        intro t ht
        rw [preimage_inter, hinv t ht]
        ext w
        constructor <;> intro hw
        · exact ⟨by simpa only [mem_preimage, hw.2 t ht] using hw.1, hw.2⟩
        · exact ⟨by simpa only [mem_preimage, hw.2 t ht] using hw.1, hw.2⟩
      rcases h.trivial (B ∩ F) (hB.inter hFclosed.measurableSet) hInv with hb | hb
      · left
        rw [← measure_eq_measure_of_null_sdiff (μ := μ) (s := B ∩ F) (t := B)
          inter_subset_left (measure_mono_null (by intro w hw; exact fun hf => hw.2 ⟨hw.1,hf⟩) hc)]
        exact hb
      · exact Or.inr (measure_mono_null (compl_subset_compl.mpr inter_subset_left) hb)
    obtain ⟨x, hx⟩ := μ.nonempty_inter_support_of_pos (s := univ) (by simp)
    have hx' : x ∈ μ.support := hx.2
    have he : μ.support = {x} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hx', ?_⟩
      intro y hy
      by_contra hne
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := t2_separation (Ne.symm hne)
      have hpU := (μ.mem_support_iff_forall x).mp hx' U (hU.mem_nhds hxU)
      have hpV := (μ.mem_support_iff_forall y).mp hy V (hV.mem_nhds hyV)
      rcases hone U hU.measurableSet with hu | hu
      · exact (ne_of_gt hpU) hu
      · exact (ne_of_gt hpV) (measure_mono_null (fun v hv hu' => disjoint_left.mp hd hu' hv) hu)
    exfalso
    apply hn x
    apply (prob_compl_eq_zero_iff (measurableSet_singleton x)).mp
    rw [← he]
    exact μ.measure_compl_support
  obtain ⟨d, hd⟩ := exists_dense_seq G
  let f (j : ℕ × ℚ) (w : Path G) := dist (w.val (j.2 : ℝ)) (d j.1)
  have hf (j : ℕ × ℚ) : Continuous (f j) :=
    ((continuous_eval_const (j.2 : ℝ)).comp continuous_subtype_val).dist continuous_const
  have hsep : ∀ x y : Path G, x ≠ y → ∃ j, f j x < f j y := by
    intro x y hxy
    have hdiff : ∃ q : ℚ, x.val (q : ℝ) ≠ y.val (q : ℝ) := by
      by_contra! he
      apply hxy
      apply Subtype.ext
      ext t
      exact Rat.denseRange_cast.induction_on t
        (isClosed_eq x.val.continuous y.val.continuous) he
    obtain ⟨q, hq⟩ := hdiff
    have hp : 0 < dist (x.val (q:ℝ)) (y.val (q:ℝ)) := dist_pos.mpr hq
    obtain ⟨j, hj⟩ := hd.exists_dist_lt (x.val (q:ℝ))
      (show 0 < dist (x.val (q:ℝ)) (y.val (q:ℝ)) / 2 by positivity)
    refine ⟨(j,q), ?_⟩
    have ht := dist_triangle (x.val (q:ℝ)) (d j) (y.val (q:ℝ))
    rw [dist_comm (d j) (y.val (q:ℝ))] at ht
    change dist (x.val (q:ℝ)) (d j) < dist (y.val (q:ℝ)) (d j)
    linarith
  have hlevels (j : ℕ × ℚ) : ∃ C : Set ℝ, C.Countable ∧ Dense C ∧
      ∀ r ∈ C, μ {w | f j w = r} = 0 := by
    have hc := Measure.countable_meas_level_set_pos (μ := μ) (hf j).measurable
    obtain ⟨C, hsub, hC, hD⟩ := (hc.dense_compl ℝ).exists_countable_dense_subset
    exact ⟨C, hC, hD, fun r hr => le_antisymm (not_lt.mp (hsub hr)) bot_le⟩
  choose C hC hD hnull using hlevels
  let A := F ∪ ⋃ j, ⋃ r ∈ C j, {w | f j w = r}
  refine ⟨A, hFclosed.measurableSet.union (MeasurableSet.iUnion fun j =>
    MeasurableSet.biUnion (hC j) fun r _ => (isClosed_eq (hf j) continuous_const).measurableSet),
    measure_union_null hF ((measure_iUnion_null_iff).2 fun j =>
      (measure_biUnion_null_iff (hC j)).2 (hnull j)), ?_⟩
  apply eq_univ_of_forall
  intro w n
  by_cases hw : shift (n:ℝ) w ∈ F
  · exact ⟨n, le_rfl, Or.inl hw⟩
  · change ¬ (∀ t : ℝ, 0 ≤ t → shift t (shift (n:ℝ) w) = shift (n:ℝ) w) at hw
    push_neg at hw
    obtain ⟨u, hu, hne⟩ := hw
    obtain ⟨j, hj⟩ := hsep _ _ (Ne.symm hne)
    obtain ⟨r, hrI, hrC⟩ := (hD j).inter_open_nonempty _ isOpen_Ioo
      (nonempty_Ioo.mpr hj)
    have hcont : Continuous (fun t : ℝ => f j (shift t w)) := (hf j).comp (orbit_cont w)
    have hru : r ∈ Icc (f j (shift (n:ℝ) w)) (f j (shift ((n:ℝ)+u) w)) := by
      rw [add_comm (n:ℝ) u, ← sh_add]
      exact ⟨hrI.1.le, hrI.2.le⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (n:ℝ) ≤ (n:ℝ)+u by linarith)
      hcont.continuousOn hru
    refine ⟨t, ht.1, Or.inr ?_⟩
    exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hrC, he⟩⟩⟩

lemma positive_nondirac (μ : Measure (Path G)) [IsProbabilityMeasure μ]
    (h : ErgodicShifts μ) : HasPositive μ → ∀ w, μ {w} ≠ 1 := by
  rintro ⟨A, hA, hz, hp⟩ w hw
  have hc := (prob_compl_eq_zero_iff (measurableSet_singleton w)).mpr hw
  have hfix (t : ℝ) (ht : 0 ≤ t) : shift t w = w := by
    by_contra hn
    have he : μ (shift t ⁻¹' {w}) = 1 :=
      ((h.preserving t ht).measure_preimage (measurableSet_singleton w).nullMeasurableSet).trans hw
    have hz' := measure_mono_null (μ := μ) (s := shift t ⁻¹' {w}) (t := {w}ᶜ)
      (by intro z hz; simp only [mem_compl_iff, mem_singleton_iff]; rintro rfl; exact hn hz) hc
    simp_all
  have hnot : w ∉ A := by
    intro ha
    have := measure_mono (μ := μ) (singleton_subset_iff.mpr ha)
    simp_all
  apply hp
  apply measure_mono_null _ hc
  intro z hz'
  simp only [mem_compl_iff, mem_singleton_iff]
  rintro rfl
  obtain ⟨t, ht, hmem⟩ := hz' 0
  exact hnot (hfix t (by simpa using ht) ▸ hmem)

lemma all_full (μ : Measure (Path G)) : HasAll μ → HasFull μ := by
  rintro ⟨A, hA, hz, he⟩
  exact ⟨A, hA, hz, by simp [he]⟩

lemma full_positive (μ : Measure (Path G)) [IsProbabilityMeasure μ] :
    HasFull μ → HasPositive μ := by
  rintro ⟨A, hA, hz, hc⟩
  refine ⟨A, hA, hz, fun hh => ?_⟩
  have := measure_union_null hh hc
  simp at this

end OMA.P_mo_158262

open OMA.P_mo_158262

theorem OMA.solution : type_of% @OMA.S_mo_158262.main := by
  constructor
  · intro G _ _ _ _ _ μ _ h
    have ha := full_of_nondirac μ h
    have hp := positive_nondirac μ h
    have hf := all_full μ
    have hfp := full_positive μ
    exact ⟨⟨hp, hfp ∘ hf ∘ ha⟩, ⟨hp ∘ hfp, hf ∘ ha⟩, ⟨hp ∘ hfp ∘ hf, ha⟩⟩
  · intro μ _ h hb
    apply full_of_nondirac μ h
    intro w hw
    letI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have he := (hb.hasLaw_eval 1).measure_eq (p := fun x => x = Multiplicative.toAdd (w.val 1))
      (measurableSet_singleton _)
    have hzero : μ {z : Path (Multiplicative ℝ) | Multiplicative.toAdd (z.val 1) =
      Multiplicative.toAdd (w.val 1)} = 0 := he.trans (measure_singleton _)
    have hsub : {w} ⊆ {z : Path (Multiplicative ℝ) | Multiplicative.toAdd (z.val 1) =
        Multiplicative.toAdd (w.val 1)} := by
      intro z hz
      rw [mem_singleton_iff.mp hz]
      rfl
    exact (ne_of_gt (show (0:ENNReal) < 1 by simp)) (hw.symm.trans (measure_mono_null hsub hzero))
