import OMAStatements.S_mo_164345

open MeasureTheory Set Filter
open scoped ENNReal Topology

private lemma exists_sigmaCompact_subset_of_nullMeasurableSet
    {G : Type} [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    {S : Set G} (hS : NullMeasurableSet S μ) :
    ∃ K : ℕ → Set G, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) ⊆ S ∧ μ (S \ ⋃ n, K n) = 0 := by
  obtain ⟨s, hs, hSs⟩ := hS
  have hsS : μ (s \ S) = 0 := ae_le_set.mp hSs.symm.le
  have hSs_null : μ (S \ s) = 0 := ae_le_set.mp hSs.le
  let N := toMeasurable μ (s \ S)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ (s \ S)
  have hN_null : μ N = 0 := (measure_toMeasurable (s \ S)).trans hsS
  let s₁ := s \ N
  have hs₁_meas : MeasurableSet s₁ := hs.diff hN_meas
  have hs₁_sub : s₁ ⊆ S := fun x ⟨hx_s, hx_N⟩ =>
    by_contra fun hx_S => hx_N (subset_toMeasurable μ (s \ S) ⟨hx_s, hx_S⟩)
  have hSs₁_null : μ (S \ s₁) = 0 := by
    have hsub : S \ s₁ ⊆ (S \ s) ∪ N := by
      intro x ⟨hxS, hxs₁⟩
      by_cases hxs : x ∈ s
      · exact Or.inr (by_contra fun hxN => hxs₁ ⟨hxs, hxN⟩)
      · exact Or.inl ⟨hxS, hxs⟩
    exact measure_mono_null hsub (measure_union_null hSs_null hN_null)
  have hK : ∀ n : ℕ, ∃ K ⊆ s₁, IsCompact K ∧ μ (s₁ \ K) < ((n : ℝ≥0∞) + 1)⁻¹ :=
    fun n => hs₁_meas.exists_isCompact_sdiff_lt (measure_ne_top μ s₁) (by simp)
  choose K hK_sub hK_comp hK_lt using hK
  refine ⟨K, hK_comp, (iUnion_subset hK_sub).trans hs₁_sub, ?_⟩
  have hs₁_diff_null : μ (s₁ \ ⋃ n, K n) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have hle : ∀ n : ℕ, μ (s₁ \ ⋃ m, K m) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
      (measure_mono (diff_subset_diff_right (subset_iUnion K n))).trans (hK_lt n).le
    have htend : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_inv_iff.mpr (ENNReal.tendsto_nat_nhds_top.add_const 1)
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  have hsub : S \ ⋃ n, K n ⊆ (S \ s₁) ∪ (s₁ \ ⋃ n, K n) := by
    intro x ⟨hxS, hxU⟩
    by_cases hxs₁ : x ∈ s₁
    · exact Or.inr ⟨hxs₁, hxU⟩
    · exact Or.inl ⟨hxS, hxs₁⟩
  exact measure_mono_null hsub (measure_union_null hSs₁_null hs₁_diff_null)

private lemma isMulLeftInvariant_map_of_surjective
    {G Q : Type} [Group G] [MeasurableSpace G] [Group Q] [MeasurableSpace Q]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (q : G →* Q) (hq_meas : Measurable q) (hq_surj : Function.Surjective q)
    (h_mul_G : ∀ g : G, Measurable (g * ·)) (h_mul_Q : ∀ y : Q, Measurable (y * ·)) :
    Measure.IsMulLeftInvariant (Measure.map q μ) where
  map_mul_left_eq_self y := by
    obtain ⟨g, rfl⟩ := hq_surj y
    rw [Measure.map_map (h_mul_Q (q g)) hq_meas]
    have hcomp : (q g * ·) ∘ q = q ∘ (g * ·) := by ext x; simp [map_mul]
    rw [hcomp, ← Measure.map_map hq_meas (h_mul_G g), map_mul_left_eq_self]

theorem OMA.solution : type_of% @OMA.S_mo_164345.main := by
  intro G _ _ _ _ _ _ _ μ _ Q _ _ _ _ _ _ ν _ q hq_cont hq_surj _ E hE_meas hE_inv
  haveI : CompactSpace Q := hq_surj.compactSpace hq_cont
  haveI : IsFiniteMeasure μ := ⟨isCompact_univ.measure_lt_top⟩
  let μQ : Measure Q := Measure.map q μ
  have hq_meas : Measurable q := hq_cont.measurable
  haveI : IsFiniteMeasure μQ := ⟨by
    rw [Measure.map_apply hq_meas MeasurableSet.univ]
    exact measure_lt_top μ _⟩
  haveI : Measure.IsMulLeftInvariant μQ := isMulLeftInvariant_map_of_surjective μ q hq_meas hq_surj
    (fun g => (continuous_mul_left g).measurable) (fun y => (continuous_mul_left y).measurable)
  have hμQ_eq : μQ = Measure.haarScalarFactor μQ ν • ν :=
    Measure.isMulInvariant_eq_smul_of_compactSpace μQ ν
  have h_fac_ne : (Measure.haarScalarFactor μQ ν : ℝ≥0∞) ≠ 0 := by
    intro h0
    have h1 : μQ univ = 0 := by
      rw [hμQ_eq, Measure.coe_nnreal_smul_apply, h0, zero_mul]
    have h2 : μQ univ = μ univ := by
      rw [Measure.map_apply hq_meas MeasurableSet.univ, preimage_univ]
    rw [h2] at h1
    exact (IsOpen.measure_pos μ isOpen_univ univ_nonempty).ne' h1
  obtain ⟨K, hK_comp, hK_sub, hK_null⟩ :=
    exists_sigmaCompact_subset_of_nullMeasurableSet μ hE_meas
  obtain ⟨L, hL_comp, hL_sub, hL_null⟩ :=
    exists_sigmaCompact_subset_of_nullMeasurableSet μ hE_meas.compl
  let A : Set G := ⋃ n, K n
  let B_comp : Set G := ⋃ n, L n
  have hqA_meas : MeasurableSet (q '' A) := by
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun n => ((hK_comp n).image hq_cont).isClosed.measurableSet
  have hqB_meas : MeasurableSet (q '' B_comp) := by
    rw [image_iUnion]
    exact MeasurableSet.iUnion fun n => ((hL_comp n).image hq_cont).isClosed.measurableSet
  have hqA_sub : q '' A ⊆ q '' E := image_mono hK_sub
  have hqE_sub : q '' E ⊆ (q '' B_comp)ᶜ := by
    intro y hy hyB
    obtain ⟨x, hxB, rfl⟩ := hyB
    have hxEc : x ∈ Eᶜ := hL_sub hxB
    have hxE : x ∈ E := by rw [← hE_inv]; exact hy
    exact hxEc hxE
  let D : Set Q := (q '' B_comp)ᶜ \ (q '' A)
  have hD_meas : MeasurableSet D := hqB_meas.compl.diff hqA_meas
  have hD_pre : q ⁻¹' D ⊆ (E \ A) ∪ (Eᶜ \ B_comp) := by
    intro x ⟨hxB, hxA⟩
    by_cases hxE : x ∈ E
    · exact Or.inl ⟨hxE, fun h => hxA (mem_image_of_mem q h)⟩
    · exact Or.inr ⟨hxE, fun h => hxB (mem_image_of_mem q h)⟩
  have hμQ_D : μQ D = 0 := by
    rw [Measure.map_apply hq_meas hD_meas]
    exact measure_mono_null hD_pre (measure_union_null hK_null hL_null)
  have hν_D : ν D = 0 := by
    rw [hμQ_eq, Measure.coe_nnreal_smul_apply, mul_eq_zero] at hμQ_D
    exact hμQ_D.resolve_left h_fac_ne
  have hae : q '' E =ᵐ[ν] q '' A := by
    rw [ae_eq_set]
    constructor
    · exact measure_mono_null (diff_subset_diff_left hqE_sub) hν_D
    · rw [diff_eq_empty.mpr hqA_sub]
      exact measure_empty
  exact hqA_meas.nullMeasurableSet.congr hae.symm
