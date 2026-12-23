import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1

open OMA.S_burdzy_percolation_dimension_planar_brownian_trace
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace BurdzyH1Proof

private abbrev RT := Icc (0 : ℚ≥0) 1
private abbrev UnitI := Icc (0 : ℝ) 1
private abbrev PathSpace := C(UnitI, Plane)

private instance : CompleteSpace PathSpace := by
  have h := ContinuousMap.isUniformEmbedding_equivBoundedOfCompact UnitI Plane
  have hsurj : Function.Surjective (ContinuousMap.equivBoundedOfCompact UnitI Plane) :=
    (ContinuousMap.equivBoundedOfCompact UnitI Plane).surjective
  rw [completeSpace_iff_isComplete_univ]
  rw [← h.isComplete_iff]
  rw [Set.image_univ, hsurj.range_eq]
  exact isComplete_univ

private instance : PolishSpace PathSpace := inferInstance

/-- Universal measurability of analytic sets: every analytic set in a first-countable Hausdorff
space with opens-measurable σ-algebra is null-measurable for every finite measure. -/
private theorem analyticSet_nullMeasurableSet {Y : Type*} [TopologicalSpace Y]
    [FirstCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {A : Set Y} (hA : AnalyticSet A) :
    NullMeasurableSet A μ := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact MeasurableSet.empty.nullMeasurableSet
  have hcompact : ∀ a : ℝ≥0∞, a < μ (range f) →
      ∃ K ⊆ range f, IsCompact K ∧ a ≤ μ K := by
    intro a ha
    let cyl (l : List ℕ) : Set (ℕ → ℕ) :=
      {α | ∀ (i : ℕ) (hi : i < l.length), α i ≤ l[i]}
    have hstep : ∀ l : List ℕ, a < μ (f '' cyl l) →
        ∃ j : ℕ, a < μ (f '' cyl (l ++ [j])) := by
      intro l hl
      have hunion : f '' cyl l = ⋃ j : ℕ, f '' cyl (l ++ [j]) := by
        ext y
        simp only [mem_image, mem_iUnion]
        constructor
        · rintro ⟨α, hα, rfl⟩
          refine ⟨α l.length, α, ?_, rfl⟩
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < l.length
          · rw [List.getElem_append_left hlt]
            exact hα i hlt
          · have heq : i = l.length := by omega
            subst heq
            simp [List.getElem_append_right]
        · rintro ⟨j, α, hα, rfl⟩
          refine ⟨α, ?_, rfl⟩
          intro i hi
          have hi' : i < (l ++ [j]).length := by simp; omega
          have h := hα i hi'
          rwa [List.getElem_append_left hi] at h
      have hmono : Monotone (fun j : ℕ => f '' cyl (l ++ [j])) := by
        intro j₁ j₂ hj
        apply image_mono
        intro α hα i hi
        have hi' : i < (l ++ [j₁]).length := by
          simpa only [List.length_append, List.length_singleton] using hi
        have h := hα i hi'
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < l.length
        · rwa [List.getElem_append_left hlt] at h ⊢
        · have heq : i = l.length := by omega
          subst heq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at h ⊢
          exact h.trans hj
      rw [hunion, hmono.measure_iUnion] at hl
      exact lt_iSup_iff.mp hl
    let State (m : ℕ) := {l : List ℕ // l.length = m ∧ a < μ (f '' cyl l)}
    have hbase : a < μ (f '' cyl []) := by
      have : cyl [] = univ := by ext α; simp [cyl]
      rw [this, image_univ]
      exact ha
    let step : ∀ m, State m → State (m + 1) := fun _ prev =>
      ⟨prev.1 ++ [Classical.choose (hstep prev.1 prev.2.2)], by simp [prev.2.1],
       Classical.choose_spec (hstep prev.1 prev.2.2)⟩
    let build : (m : ℕ) → State m := fun m => Nat.rec ⟨[], rfl, hbase⟩ step m
    let k : ℕ → ℕ := fun m => Classical.choose (hstep (build m).1 (build m).2.2)
    have hbuild_get : ∀ (m i : ℕ) (hi : i < (build m).1.length), (build m).1[i] = k i := by
      intro m
      induction m with
      | zero =>
        intro i hi
        change i < ([] : List ℕ).length at hi
        simp at hi
      | succ m ih =>
        intro i hi
        have hi' : i < ((build m).1 ++ [k m]).length := hi
        change ((build m).1 ++ [k m])[i]'hi' = k i
        by_cases hlt : i < (build m).1.length
        · rw [List.getElem_append_left hlt]
          exact ih i hlt
        · have hlen := (build m).2.1
          have hi'' : i < (build m).1.length + 1 := by
            simpa only [List.length_append, List.length_singleton] using hi'
          have heq : i = (build m).1.length := by omega
          subst heq
          rw [List.getElem_append_right (le_refl _)]
          simp [hlen]
    let Tm (m : ℕ) : Set (ℕ → ℕ) := {α | ∀ i < m, α i ≤ k i}
    have hcyl_eq : ∀ m, cyl (build m).1 = Tm m := by
      intro m
      ext α
      simp only [cyl, Tm, mem_ofPred_eq]
      constructor
      · intro h i hi
        have hi' : i < (build m).1.length := by rw [(build m).2.1]; exact hi
        simpa [hbuild_get m i hi'] using h i hi'
      · intro h i hi
        rw [hbuild_get m i hi]
        exact h i ((build m).2.1 ▸ hi)
    have hTm_gt : ∀ m, a < μ (f '' Tm m) := fun m => by
      rw [← hcyl_eq m]; exact (build m).2.2
    let C : Set (ℕ → ℕ) := {α | ∀ i, α i ≤ k i}
    have hC_compact : IsCompact C := by
      have hC_eq : C = Set.pi univ (fun i => Iic (k i)) := by
        ext α; simp [C, Pi.le_def]
      rw [hC_eq]
      exact isCompact_univ_pi fun i => (Set.finite_Iic (k i)).isCompact
    let K : Set Y := f '' C
    have hK_eq : K = ⋂ m : ℕ, closure (f '' Tm m) := by
      apply Subset.antisymm
      · refine subset_iInter fun m => ?_
        have hsub : C ⊆ Tm m := fun α hα i _ => hα i
        exact (image_mono hsub).trans subset_closure
      · intro y hy
        obtain ⟨U, hU_basis, hU_anti⟩ := Filter.exists_antitone_basis (𝓝 y)
        have hex : ∀ m : ℕ, ∃ α ∈ Tm m, f α ∈ U m := by
          intro m
          have hcl : y ∈ closure (f '' Tm m) := mem_iInter.mp hy m
          have hUm : U m ∈ 𝓝 y := hU_basis.mem_of_mem (i := m) trivial
          obtain ⟨z, hzU, hz⟩ := mem_closure_iff_nhds.mp hcl (U m) hUm
          obtain ⟨α, hα, rfl⟩ := hz
          exact ⟨α, hα, hzU⟩
        choose α hα_mem hα_U using hex
        let M : ℕ → ℕ := fun i => max (k i) ((Finset.range (i + 1)).sup fun m => α m i)
        let S : Set (ℕ → ℕ) := Set.pi univ (fun i => Iic (M i))
        have hS_compact : IsCompact S :=
          isCompact_univ_pi fun i => (Set.finite_Iic (M i)).isCompact
        have hα_S : ∀ m, α m ∈ S := by
          intro m i _
          show α m i ≤ M i
          by_cases hmi : m ≤ i
          · exact le_trans (Finset.le_sup (f := fun m => α m i)
              (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
          · exact le_trans (hα_mem m i (by omega)) (le_max_left _ _)
        obtain ⟨α₀, _, φ, hφ_mono, hφ_lim⟩ := hS_compact.isSeqCompact hα_S
        have hα₀_C : α₀ ∈ C := by
          intro i
          have hcoord : Tendsto (fun j => α (φ j) i) atTop (𝓝 (α₀ i)) :=
            ((continuous_apply i).continuousAt.tendsto).comp hφ_lim
          rw [nhds_discrete, tendsto_pure] at hcoord
          obtain ⟨N, hN⟩ := eventually_atTop.mp hcoord
          let j := max N (i + 1)
          have hjN : N ≤ j := le_max_left _ _
          have hji : i < φ j :=
            lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right N (i + 1)))
              (hφ_mono.id_le j)
          rw [← hN j hjN]
          exact hα_mem (φ j) i hji
        have hf_lim1 : Tendsto (fun j => f (α (φ j))) atTop (𝓝 (f α₀)) :=
          (hf.continuousAt.tendsto).comp hφ_lim
        have hf_lim2 : Tendsto (fun j => f (α (φ j))) atTop (𝓝 y) := by
          rw [hU_basis.tendsto_right_iff]
          intro m _
          filter_upwards [eventually_ge_atTop m] with j hj
          exact hU_anti (hj.trans (hφ_mono.id_le j)) (hα_U (φ j))
        have hfy : f α₀ = y := tendsto_nhds_unique hf_lim1 hf_lim2
        exact ⟨α₀, hα₀_C, hfy⟩
    refine ⟨K, image_subset_range f C, hC_compact.image hf, ?_⟩
    have hanti : Antitone (fun m => closure (f '' Tm m)) := by
      intro m₁ m₂ hm
      exact closure_mono (image_mono fun α hα i hi => hα i (lt_of_lt_of_le hi hm))
    have hmeas : ∀ m, NullMeasurableSet (closure (f '' Tm m)) μ :=
      fun m => isClosed_closure.measurableSet.nullMeasurableSet
    rw [hK_eq, hanti.measure_iInter hmeas ⟨0, measure_ne_top μ _⟩]
    refine le_iInf fun m => ?_
    exact (hTm_gt m).le.trans (measure_mono subset_closure)
  by_cases hzero : μ (range f) = 0
  · exact NullMeasurableSet.of_null hzero
  · let r := μ (range f)
    have hr_pos : 0 < r := pos_iff_ne_zero.mpr hzero
    have hr_top : r ≠ ⊤ := measure_ne_top μ _
    let a : ℕ → ℝ≥0∞ := fun n => r * ((n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1))
    have ha_lt : ∀ n, a n < r := by
      intro n
      have hlt : (n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1) < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by finiteness))]
        simp only [one_mul]
        exact_mod_cast Nat.lt_succ_self n
      calc a n = r * ((n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)) := rfl
        _ < r * 1 := by simpa [mul_comm] using ENNReal.mul_lt_mul_left hzero hr_top hlt
        _ = r := mul_one r
    choose K hK_sub hK_comp hK_ge using fun n => hcompact (a n) (ha_lt n)
    let B := ⋃ n, K n
    have hB_sub : B ⊆ range f := iUnion_subset hK_sub
    have hB_meas : MeasurableSet B :=
      MeasurableSet.iUnion fun n => (hK_comp n).isClosed.measurableSet
    have hB_eq : μ B = r := by
      apply le_antisymm (measure_mono hB_sub)
      have htend : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1))) atTop (𝓝 1) := by
        have hreal : Tendsto (fun n : ℕ => ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
          rw [sub_zero] at h1
          refine h1.congr fun n => ?_
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hpos.ne']
          ring
        have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp hreal
        rw [ENNReal.ofReal_one] at h2
        refine h2.congr fun n => ?_
        change ENNReal.ofReal ((n : ℝ) / ((n : ℝ) + 1)) = (n : ℝ≥0∞) / ((n : ℝ≥0∞) + 1)
        rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        simp [ENNReal.ofReal_add]
      have ha_tend : Tendsto a atTop (𝓝 r) := by
        simpa [a, mul_one] using ENNReal.Tendsto.const_mul htend (Or.inr hr_top)
      exact le_of_tendsto ha_tend (Eventually.of_forall fun n =>
        (hK_ge n).trans (measure_mono (subset_iUnion K n)))
    have hdiff_zero : μ (range f \ B) = 0 := by
      have hsub_to : range f \ B ⊆ toMeasurable μ (range f) \ B :=
        sdiff_subset_sdiff_left (subset_toMeasurable μ (range f))
      refine measure_mono_null hsub_to ?_
      rw [measure_sdiff (hB_sub.trans (subset_toMeasurable μ (range f)))
        hB_meas.nullMeasurableSet (measure_ne_top μ _),
        measure_toMeasurable, hB_eq, tsub_self]
    have hae : range f =ᵐ[μ] B := by
      rw [ae_eq_set]
      exact ⟨hdiff_zero, by simp [Set.sdiff_eq_empty.mpr hB_sub]⟩
    exact hB_meas.nullMeasurableSet.congr hae.symm

private lemma isOpen_injective_sep (n : ℕ) :
    IsOpen {γ : PathSpace | ∀ s t : UnitI, (1 : ℝ) / (n + 1 : ℝ) ≤ dist s t → γ s ≠ γ t} := by
  rw [Metric.isOpen_iff]
  intro γ hγ
  let K : Set (UnitI × UnitI) := {q | (1 : ℝ) / (n + 1 : ℝ) ≤ dist q.1 q.2}
  have hK_closed : IsClosed K :=
    isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  have hK_compact : IsCompact K := hK_closed.isCompact
  by_cases hKe : K.Nonempty
  · have hcont : ContinuousOn (fun q : UnitI × UnitI => dist (γ q.1) (γ q.2)) K :=
      ((γ.continuous.comp continuous_fst).dist (γ.continuous.comp continuous_snd)).continuousOn
    obtain ⟨q₀, hq₀K, hq₀min⟩ := hK_compact.exists_isMinOn hKe hcont
    have hδ_pos : 0 < dist (γ q₀.1) (γ q₀.2) :=
      dist_pos.mpr (hγ q₀.1 q₀.2 hq₀K)
    refine ⟨dist (γ q₀.1) (γ q₀.2) / 2, by positivity, ?_⟩
    intro γ' hγ' s t hst
    have h1 : dist (γ' s) (γ s) < dist (γ q₀.1) (γ q₀.2) / 2 :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist s) (Metric.mem_ball.mp hγ')
    have h2 : dist (γ' t) (γ t) < dist (γ q₀.1) (γ q₀.2) / 2 :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) (Metric.mem_ball.mp hγ')
    have hmin : dist (γ q₀.1) (γ q₀.2) ≤ dist (γ s) (γ t) :=
      hq₀min (show (s, t) ∈ K from hst)
    have htri : dist (γ s) (γ t) ≤ dist (γ s) (γ' s) + dist (γ' s) (γ' t) + dist (γ' t) (γ t) := by
      linarith [dist_triangle (γ s) (γ' s) (γ t), dist_triangle (γ' s) (γ' t) (γ t)]
    rw [dist_comm (γ s) (γ' s)] at htri
    intro heq
    have h1' : dist (γ' t) (γ s) < dist (γ q₀.1) (γ q₀.2) / 2 := heq ▸ h1
    rw [heq, dist_self, add_zero] at htri
    linarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro γ' _ s t hst
    exact False.elim (hKe ⟨(s, t), hst⟩)

private lemma analyticSet_injective :
    AnalyticSet {p : (RT → Plane) × PathSpace | Function.Injective p.2} := by
  have heq : {p : (RT → Plane) × PathSpace | Function.Injective p.2} =
      ⋂ n : ℕ, {p : (RT → Plane) × PathSpace |
        ∀ s t : UnitI, (1 : ℝ) / (n + 1 : ℝ) ≤ dist s t → p.2 s ≠ p.2 t} := by
    ext ⟨w, γ⟩
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro hinj n s t hst h
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have := hinj h
      subst this
      rw [dist_self] at hst
      linarith
    · intro h s t hst
      by_contra hne
      have hpos : 0 < dist s t := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact h n s t hn.le hst
  rw [heq]
  refine AnalyticSet.iInter fun n => ?_
  have hopen : IsOpen {p : (RT → Plane) × PathSpace |
      ∀ s t : UnitI, (1 : ℝ) / (n + 1 : ℝ) ≤ dist s t → p.2 s ≠ p.2 t} :=
    (isOpen_injective_sep n).preimage continuous_snd
  simpa using hopen.analyticSet_image continuous_id

private def castRT (t : RT) : UnitI :=
  ⟨(t.1 : ℝ), ⟨by exact_mod_cast t.2.1, by exact_mod_cast t.2.2⟩⟩

private lemma dense_range_castRT : Dense (range castRT) := by
  rw [Metric.dense_iff]
  intro ⟨x, hx0, hx1⟩ r hr
  have hlt : max 0 (x - r / 2) < min 1 (x + r / 2) := by
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hq0 : (0 : ℚ) ≤ q := by
    have : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
    exact_mod_cast this.le
  have hqle1 : q ≤ 1 := by
    have : (q : ℝ) < 1 := lt_of_lt_of_le hq2 (min_le_left _ _)
    exact_mod_cast this.le
  let qnn : ℚ≥0 := ⟨q, hq0⟩
  let t : RT := ⟨qnn, ⟨zero_le, by exact_mod_cast hqle1⟩⟩
  refine ⟨castRT t, ?_, mem_range_self t⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have hq1' : x - r / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  have hq2' : (q : ℝ) < x + r / 2 := lt_of_lt_of_le hq2 (min_le_right _ _)
  change (q : ℝ) - x ∈ Ioo (-r) r
  exact ⟨by linarith, by linarith⟩

private lemma analyticSet_range_subset :
    AnalyticSet {p : (RT → Plane) × PathSpace | range p.2 ⊆ closure (range p.1)} := by
  have heq : {p : (RT → Plane) × PathSpace | range p.2 ⊆ closure (range p.1)} =
      ⋂ t : RT, ⋂ m : ℕ, ⋃ s : RT,
        {p : (RT → Plane) × PathSpace | dist (p.2 (castRT t)) (p.1 s) < 1 / (m + 1 : ℝ)} := by
    ext ⟨w, γ⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hsub t m
      have hcl : γ (castRT t) ∈ closure (range w) := hsub (mem_range_self _)
      obtain ⟨y, hy_range, hy_dist⟩ := Metric.mem_closure_iff.mp hcl (1 / (m + 1 : ℝ)) (by positivity)
      obtain ⟨s, rfl⟩ := hy_range
      exact ⟨s, hy_dist⟩
    · intro h
      have hd : ∀ t : RT, γ (castRT t) ∈ closure (range w) := by
        intro t
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        obtain ⟨s, hs⟩ := h t m
        exact ⟨w s, mem_range_self s, hs.trans hm⟩
      rintro _ ⟨x, rfl⟩
      have hx : x ∈ closure (range castRT) := dense_range_castRT x
      have hcont : Continuous γ := γ.continuous
      have hmem : γ x ∈ closure (γ '' range castRT) :=
        image_closure_subset_closure_image hcont (mem_image_of_mem γ hx)
      refine closure_minimal ?_ isClosed_closure hmem
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hd t
  rw [heq]
  refine AnalyticSet.iInter fun t => AnalyticSet.iInter fun m => ?_
  have hopen : IsOpen (⋃ s : RT,
      {p : (RT → Plane) × PathSpace | dist (p.2 (castRT t)) (p.1 s) < 1 / (m + 1 : ℝ)}) := by
    refine isOpen_iUnion fun s => ?_
    have hc1 : Continuous (fun p : (RT → Plane) × PathSpace => p.2 (castRT t)) := by
      have heval : Continuous (fun γ : PathSpace => γ (castRT t)) := by
        rw [Metric.continuous_iff]
        intro γ ε hε
        exact ⟨ε, hε, fun γ' hγ' => lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (castRT t)) hγ'⟩
      exact heval.comp continuous_snd
    have hc2 : Continuous (fun p : (RT → Plane) × PathSpace => p.1 s) :=
      (continuous_apply s).comp continuous_fst
    exact isOpen_lt (hc1.dist hc2) continuous_const
  simpa using hopen.analyticSet_image continuous_id

private def ratBall (b : ℚ × ℚ × ℚ) : Set Plane :=
  Metric.ball ((b.1 : ℝ), (b.2.1 : ℝ)) (b.2.2 : ℝ)

private lemma isOpen_range_subset_finset_balls (F : Finset (ℚ × ℚ × ℚ)) :
    IsOpen {γ : PathSpace | range γ ⊆ ⋃ b ∈ F, ratBall b} := by
  let U : Set Plane := ⋃ b ∈ F, ratBall b
  have hU_open : IsOpen U := isOpen_biUnion fun b _ => Metric.isOpen_ball
  rw [Metric.isOpen_iff]
  intro γ hγ
  have hK_comp : IsCompact (range γ) := isCompact_range γ.continuous
  have hUc_closed : IsClosed Uᶜ := hU_open.isClosed_compl
  have hdisj : Disjoint (range γ) Uᶜ := Set.disjoint_compl_right_iff_subset.mpr hγ
  by_cases hUce : Uᶜ.Nonempty
  · have hKe : (range γ).Nonempty := ⟨γ ⟨0, by norm_num⟩, mem_range_self _⟩
    obtain ⟨δ, hδ_pos, hδ_le⟩ :=
      hK_comp.exists_thickening_subset_open hU_open hγ
    refine ⟨δ, hδ_pos, ?_⟩
    intro γ' hγ' y hy
    rcases hy with ⟨x, rfl⟩
    apply hδ_le
    rw [Metric.mem_thickening_iff]
    refine ⟨γ x, mem_range_self x, ?_⟩
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) (Metric.mem_ball.mp hγ')
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUce
    refine ⟨1, zero_lt_one, ?_⟩
    intro γ' _ y _
    change y ∈ U
    rw [hUce]
    trivial

private lemma hausdorffMeasure_eq_zero_iff_ratCover {K : Set Plane} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    μH[r] K = 0 ↔
      ∀ m : ℕ, ∃ F : Finset (ℚ × ℚ × ℚ),
        (∀ b ∈ F, 0 < (b.2.2 : ℝ) ∧ 2 * (b.2.2 : ℝ) < 1 / (m + 1 : ℝ)) ∧
        (∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ r < 1 / (m + 1 : ℝ)) ∧
        K ⊆ ⋃ b ∈ F, ratBall b := by
  constructor
  · intro hμ m
    let M : ℝ := 1 / (m + 1 : ℝ)
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := M / (2 * ((3 : ℝ) ^ r + 1))
    have h3r_pos : 0 < (3 : ℝ) ^ r := by positivity
    have hε_pos : 0 < ε := by positivity
    have hε_bound : (3 : ℝ) ^ r * ε + ε < M := by
      have hdenom : 0 < (3 : ℝ) ^ r + 1 := by positivity
      calc (3 : ℝ) ^ r * ε + ε = ((3 : ℝ) ^ r + 1) * ε := by ring
        _ = ((3 : ℝ) ^ r + 1) * (M / (2 * ((3 : ℝ) ^ r + 1))) := rfl
        _ = M / 2 := by field_simp [hdenom.ne']
        _ < M := half_lt_self hM_pos
    let δ : ℝ := M / 3
    have hδ_pos : 0 < δ := by positivity
    have hinf_lt : (⨅ (t : ℕ → Set Plane) (_ : K ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal δ),
        ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ r) < ENNReal.ofReal ε := by
      have hle : (⨅ (t : ℕ → Set Plane) (_ : K ⊆ ⋃ i, t i)
          (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal δ),
          ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ r) ≤ μH[r] K := by
        rw [Measure.hausdorffMeasure_apply]
        exact le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos) le_rfl
      rw [hμ] at hle
      exact lt_of_le_of_lt hle (ENNReal.ofReal_pos.mpr hε_pos)
    simp only [iInf_lt_iff] at hinf_lt
    obtain ⟨t, hKt, htdiam, htsum⟩ := hinf_lt
    have hex_ball : ∀ i : {i : ℕ // (t i).Nonempty}, ∃ b : ℚ × ℚ × ℚ,
        0 < (b.2.2 : ℝ) ∧ 2 * (b.2.2 : ℝ) < M ∧
        t i.1 ⊆ ratBall b ∧
        (2 * (b.2.2 : ℝ)) ^ r ≤
          (3 : ℝ) ^ r * (Metric.ediam (t i.1)).toReal ^ r + ε / (2 : ℝ) ^ (i.1 + 1) := by
      rintro ⟨i, hi⟩
      obtain ⟨x, hx⟩ := hi
      let d : ℝ := (Metric.ediam (t i)).toReal
      have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
      have hd_ne_top : Metric.ediam (t i) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htdiam i)
      have hd_le_δ : d ≤ δ := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htdiam i)
        rwa [ENNReal.toReal_ofReal hδ_pos.le] at this
      have hη_ex : ∃ η : ℝ, 0 < η ∧ η < M / 12 ∧
          (2 * (d + 2 * η)) ^ r ≤ (3 : ℝ) ^ r * d ^ r + ε / (2 : ℝ) ^ (i + 1) := by
        by_cases hd0 : d = 0
        · let c : ℝ := (ε / (2 : ℝ) ^ (i + 1)) ^ (1 / r) / 4
          have hc_pos : 0 < c := by positivity
          refine ⟨min (M / 24) c, lt_min (by positivity) hc_pos,
            lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
          rw [hd0, zero_add, Real.zero_rpow hr.ne', mul_zero, zero_add]
          have hle : 2 * (2 * min (M / 24) c) ≤ 4 * c := by
            have := min_le_right (M / 24) c; linarith
          calc (2 * (2 * min (M / 24) c)) ^ r ≤ (4 * c) ^ r :=
                Real.rpow_le_rpow (by positivity) hle hr.le
            _ = ((ε / (2 : ℝ) ^ (i + 1)) ^ (1 / r)) ^ r := by
                dsimp [c]; congr 1; ring
            _ = ε / (2 : ℝ) ^ (i + 1) := by
                rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
        · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
          refine ⟨min (M / 24) (d / 4), lt_min (by positivity) (by positivity),
            lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
          have hle : 2 * (d + 2 * min (M / 24) (d / 4)) ≤ 3 * d := by
            have := min_le_right (M / 24) (d / 4); linarith
          calc (2 * (d + 2 * min (M / 24) (d / 4))) ^ r ≤ (3 * d) ^ r :=
                Real.rpow_le_rpow (by positivity) hle hr.le
            _ = (3 : ℝ) ^ r * d ^ r := Real.mul_rpow (by positivity) hd_nonneg
            _ ≤ (3 : ℝ) ^ r * d ^ r + ε / (2 : ℝ) ^ (i + 1) := by
                linarith [show (0 : ℝ) < ε / (2 : ℝ) ^ (i + 1) by positivity]
      obtain ⟨η, hη_pos, hη_small, hη_rpow⟩ := hη_ex
      obtain ⟨q1, hq1_lo, hq1_hi⟩ := exists_rat_btwn (show x.1 - η < x.1 + η by linarith)
      obtain ⟨q2, hq2_lo, hq2_hi⟩ := exists_rat_btwn (show x.2 - η < x.2 + η by linarith)
      obtain ⟨ρ, hρ_lo, hρ_hi⟩ := exists_rat_btwn (show d + η < d + 2 * η by linarith)
      refine ⟨(q1, q2, ρ), by linarith, by dsimp [δ] at hd_le_δ; linarith, ?_, ?_⟩
      · intro y hy
        change dist y ((q1 : ℝ), (q2 : ℝ)) < (ρ : ℝ)
        have hyx : dist y x ≤ d := by
          have hed : ENNReal.ofReal (dist y x) ≤ Metric.ediam (t i) := by
            rw [← edist_dist]
            exact Metric.edist_le_ediam_of_mem hy hx
          have hto := ENNReal.toReal_mono hd_ne_top hed
          rwa [ENNReal.toReal_ofReal dist_nonneg] at hto
        have hxq : dist x ((q1 : ℝ), (q2 : ℝ)) < η := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by rw [Real.dist_eq, abs_lt]; constructor <;> linarith,
                 by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
        calc dist y ((q1 : ℝ), (q2 : ℝ)) ≤ dist y x + dist x ((q1 : ℝ), (q2 : ℝ)) :=
              dist_triangle _ _ _
          _ < d + η := add_lt_add_of_le_of_lt hyx hxq
          _ < (ρ : ℝ) := hρ_lo
      · exact le_trans (Real.rpow_le_rpow (by linarith) (by linarith) hr.le) hη_rpow
    choose bf hbf_pos hbf_small hbf_sub hbf_pow using hex_ball
    have hK_cov : K ⊆ ⋃ i : {i : ℕ // (t i).Nonempty}, ratBall (bf i) := by
      intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hKt hx)
      exact mem_iUnion.mpr ⟨⟨i, ⟨x, hxi⟩⟩, hbf_sub ⟨i, ⟨x, hxi⟩⟩ hxi⟩
    obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun i => ratBall (bf i))
      (fun i => Metric.isOpen_ball) hK_cov
    classical
    let F := s.image bf
    refine ⟨F, ?_, ?_, ?_⟩
    · intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨hbf_pos i, hbf_small i⟩
    · have hsum_le : ∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ r ≤
          ∑ i ∈ s, (2 * ((bf i).2.2 : ℝ)) ^ r := by
        let g : ℚ × ℚ × ℚ → ℝ := fun b => (max 0 (2 * (b.2.2 : ℝ))) ^ r
        have hF_eq : ∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ r = ∑ b ∈ F, g b := by
          refine Finset.sum_congr rfl fun b hb => ?_
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
          dsimp [g]
          rw [max_eq_right (by have := hbf_pos i; linarith)]
        have hs_eq : ∑ i ∈ s, (2 * ((bf i).2.2 : ℝ)) ^ r = ∑ i ∈ s, g (bf i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [g]
          rw [max_eq_right (by have := hbf_pos i; linarith)]
        rw [hF_eq, hs_eq]
        exact Finset.sum_image_le_of_nonneg fun b _ => Real.rpow_nonneg (le_max_left _ _) _
      have hsum1 : ∑ i ∈ s, (2 * ((bf i).2.2 : ℝ)) ^ r ≤
          (3 : ℝ) ^ r * (∑ i ∈ s, (Metric.ediam (t i.1)).toReal ^ r) +
          ∑ i ∈ s, ε / (2 : ℝ) ^ (i.1 + 1) := by
        calc ∑ i ∈ s, (2 * ((bf i).2.2 : ℝ)) ^ r
            ≤ ∑ i ∈ s, ((3 : ℝ) ^ r * (Metric.ediam (t i.1)).toReal ^ r +
                ε / (2 : ℝ) ^ (i.1 + 1)) := Finset.sum_le_sum fun i _ => hbf_pow i
          _ = (3 : ℝ) ^ r * (∑ i ∈ s, (Metric.ediam (t i.1)).toReal ^ r) +
              ∑ i ∈ s, ε / (2 : ℝ) ^ (i.1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hS1 : ∑ i ∈ s, (Metric.ediam (t i.1)).toReal ^ r ≤ ε := by
        let s' : Finset ℕ := s.image Subtype.val
        have hs'_eq : ∑ i ∈ s, (Metric.ediam (t i.1)).toReal ^ r =
            ∑ n ∈ s', (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ r).toReal := by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hne : (t i.1).Nonempty := i.2
          rw [ciSup_pos hne, ENNReal.toReal_rpow]
        rw [hs'_eq]
        have hfin_le : ∑ n ∈ s', (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ r) ≤
            ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ r :=
          ENNReal.sum_le_tsum s'
        have hfin_lt : ∑ n ∈ s', (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ r) <
            ENNReal.ofReal ε := lt_of_le_of_lt hfin_le htsum
        have hterm_ne : ∀ n ∈ s', (⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ r) ≠ ⊤ :=
          fun n hn => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (le_trans (Finset.single_le_sum
              (f := fun k => ⨆ _ : (t k).Nonempty, Metric.ediam (t k) ^ r)
              (fun _ _ => bot_le) hn) hfin_lt.le)
        rw [← ENNReal.toReal_sum hterm_ne]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_lt.le
        rwa [ENNReal.toReal_ofReal hε_pos.le] at this
      have hS2 : ∑ i ∈ s, ε / (2 : ℝ) ^ (i.1 + 1) ≤ ε := by
        let s' : Finset ℕ := s.image Subtype.val
        have hs'_eq : ∑ i ∈ s, ε / (2 : ℝ) ^ (i.1 + 1) = ∑ n ∈ s', ε * ((1 / 2 : ℝ) ^ n / 2) := by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ, div_eq_mul_inv, mul_inv, one_div, inv_pow]
          ring
        rw [hs'_eq, ← Finset.mul_sum]
        have hgeo : ∑ n ∈ s', ((1 / 2 : ℝ) ^ n / 2) ≤ 1 := by
          have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n / 2) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).div_const 2
          calc ∑ n ∈ s', ((1 / 2 : ℝ) ^ n / 2) ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ n / 2) :=
                hsumm.sum_le_tsum s' (fun n _ => by positivity)
            _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) / 2 := tsum_div_const
            _ = (1 - (1 / 2 : ℝ))⁻¹ / 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            _ = 1 := by norm_num
        nlinarith
      calc ∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ r
          ≤ (3 : ℝ) ^ r * (∑ i ∈ s, (Metric.ediam (t i.1)).toReal ^ r) +
              ∑ i ∈ s, ε / (2 : ℝ) ^ (i.1 + 1) := hsum_le.trans hsum1
        _ ≤ (3 : ℝ) ^ r * ε + ε := by nlinarith
        _ < M := hε_bound
    · refine hs_cov.trans ?_
      intro x hx
      simp only [mem_iUnion, exists_prop] at hx ⊢
      obtain ⟨i, his, hxi⟩ := hx
      exact ⟨bf i, Finset.mem_image_of_mem bf his, hxi⟩
  · intro hcov
    choose F hF_pos hF_sum hF_cov using hcov
    rw [← nonpos_iff_eq_zero]
    have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / (m + 1 : ℝ))) atTop (𝓝 0) := by
      have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h0
    have hball_ediam : ∀ b : ℚ × ℚ × ℚ, 0 < (b.2.2 : ℝ) →
        Metric.ediam (ratBall b) ≤ ENNReal.ofReal (2 * (b.2.2 : ℝ)) := by
      intro b hb
      refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
      have hx' : dist x ((b.1 : ℝ), (b.2.1 : ℝ)) < (b.2.2 : ℝ) := hx
      have hy' : dist y ((b.1 : ℝ), (b.2.1 : ℝ)) < (b.2.2 : ℝ) := hy
      calc dist x y ≤ dist x ((b.1 : ℝ), (b.2.1 : ℝ)) + dist ((b.1 : ℝ), (b.2.1 : ℝ)) y :=
            dist_triangle _ _ _
        _ = dist x ((b.1 : ℝ), (b.2.1 : ℝ)) + dist y ((b.1 : ℝ), (b.2.1 : ℝ)) := by
            rw [dist_comm y]
        _ ≤ 2 * (b.2.2 : ℝ) := by linarith
    have hle := Measure.hausdorffMeasure_le_liminf_sum r K
      (fun m : ℕ => ENNReal.ofReal (1 / (m + 1 : ℝ))) hlim
      (fun m (b : F m) => ratBall b.1)
      (Eventually.of_forall fun m b =>
        (hball_ediam b.1 (hF_pos m b.1 b.2).1).trans
          (ENNReal.ofReal_le_ofReal (hF_pos m b.1 b.2).2.le))
      (Eventually.of_forall fun m => by
        refine (hF_cov m).trans ?_
        intro x hx
        simp only [mem_iUnion, exists_prop] at hx ⊢
        obtain ⟨b, hb, hxb⟩ := hx
        exact ⟨⟨b, hb⟩, hxb⟩)
    refine hle.trans ?_
    have hsum_le : ∀ m : ℕ, ∑ b : F m, Metric.ediam (ratBall b.1) ^ r ≤
        ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
      intro m
      calc ∑ b : F m, Metric.ediam (ratBall b.1) ^ r
          ≤ ∑ b : F m, ENNReal.ofReal ((2 * (b.1.2.2 : ℝ)) ^ r) := by
            refine Finset.sum_le_sum fun b _ => ?_
            calc Metric.ediam (ratBall b.1) ^ r
                ≤ (ENNReal.ofReal (2 * (b.1.2.2 : ℝ))) ^ r :=
                  ENNReal.rpow_le_rpow (hball_ediam b.1 (hF_pos m b.1 b.2).1) hr.le
              _ = ENNReal.ofReal ((2 * (b.1.2.2 : ℝ)) ^ r) := by
                  rw [ENNReal.ofReal_rpow_of_pos (by have := (hF_pos m b.1 b.2).1; linarith)]
        _ = ENNReal.ofReal (∑ b : F m, (2 * (b.1.2.2 : ℝ)) ^ r) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by
              have := (hF_pos m b.1 b.2).1; positivity]
        _ = ENNReal.ofReal (∑ b ∈ F m, (2 * (b.2.2 : ℝ)) ^ r) := by
            rw [Finset.sum_coe_sort (F m) (fun b => (2 * (b.2.2 : ℝ)) ^ r)]
        _ ≤ ENNReal.ofReal (1 / (m + 1 : ℝ)) := ENNReal.ofReal_le_ofReal (hF_sum m).le
    calc Filter.liminf (fun m => ∑ b : F m, Metric.ediam (ratBall b.1) ^ r) atTop
        ≤ Filter.liminf (fun m : ℕ => ENNReal.ofReal (1 / (m + 1 : ℝ))) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hsum_le)
      _ = 0 := hlim.liminf_eq

private lemma analyticSet_dimH_le (d₀ : ℝ≥0) :
    AnalyticSet {p : (RT → Plane) × PathSpace | dimH (range p.2) ≤ (d₀ : ℝ≥0∞)} := by
  let dk : ℕ → ℝ≥0 := fun k => d₀ + ⟨1 / (k + 1 : ℝ), by positivity⟩
  have hr_pos : ∀ k, (0 : ℝ) < (dk k : ℝ) := fun k => by
    change (0 : ℝ) < (d₀ : ℝ) + 1 / (k + 1 : ℝ)
    positivity
  have hdim_iff : ∀ γ : PathSpace,
      dimH (range γ) ≤ (d₀ : ℝ≥0∞) ↔ ∀ k : ℕ, μH[(dk k : ℝ)] (range γ) = 0 := by
    intro γ
    constructor
    · intro h k
      have hlt_nn : d₀ < dk k := by
        change (d₀ : ℝ) < (d₀ : ℝ) + 1 / (k + 1 : ℝ)
        linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
      have hlt : dimH (range γ) < ((dk k : ℝ≥0) : ℝ≥0∞) :=
        lt_of_le_of_lt h (ENNReal.coe_lt_coe.mpr hlt_nn)
      exact hausdorffMeasure_of_dimH_lt hlt
    · intro h
      refine dimH_le fun d' hd' => ?_
      by_contra hlt
      push Not at hlt
      have hlt' : (d₀ : ℝ) < (d' : ℝ) := by
        exact_mod_cast ENNReal.coe_lt_coe.mp hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt')
      have hrle : (dk k : ℝ) ≤ (d' : ℝ) := by
        change (d₀ : ℝ) + 1 / (k + 1 : ℝ) ≤ (d' : ℝ)
        linarith
      have hmono := Measure.hausdorffMeasure_mono hrle (range γ)
      rw [hd', h k] at hmono
      exact absurd (top_unique hmono) ENNReal.zero_ne_top
  let Good (k m : ℕ) : Set (Finset (ℚ × ℚ × ℚ)) :=
    {F | (∀ b ∈ F, 0 < (b.2.2 : ℝ) ∧ 2 * (b.2.2 : ℝ) < 1 / (m + 1 : ℝ)) ∧
         ∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ (dk k : ℝ) < 1 / (m + 1 : ℝ)}
  have heq : {p : (RT → Plane) × PathSpace | dimH (range p.2) ≤ (d₀ : ℝ≥0∞)} =
      ⋂ k : ℕ, ⋂ m : ℕ, ⋃ F : Good k m,
        {p : (RT → Plane) × PathSpace | range p.2 ⊆ ⋃ b ∈ F.1, ratBall b} := by
    ext ⟨w, γ⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, Subtype.exists]
    rw [hdim_iff γ]
    refine forall_congr' fun k => ?_
    rw [hausdorffMeasure_eq_zero_iff_ratCover (isCompact_range γ.continuous) (hr_pos k)]
    refine forall_congr' fun m => ?_
    constructor
    · rintro ⟨F, h1, h2, h3⟩; exact ⟨F, ⟨h1, h2⟩, h3⟩
    · rintro ⟨F, ⟨h1, h2⟩, h3⟩; exact ⟨F, h1, h2, h3⟩
  rw [heq]
  refine AnalyticSet.iInter fun k => AnalyticSet.iInter fun m => ?_
  have hopen : IsOpen (⋃ F : Good k m,
      {p : (RT → Plane) × PathSpace | range p.2 ⊆ ⋃ b ∈ F.1, ratBall b}) :=
    isOpen_iUnion fun F => (isOpen_range_subset_finset_balls F.1).preimage continuous_snd
  simpa using hopen.analyticSet_image continuous_id

private lemma analyticSet_arc (d₀ : ℝ≥0) :
    AnalyticSet {w : RT → Plane | ∃ γ : UnitI → Plane,
      IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ (d₀ : ℝ≥0∞)} := by
  let S : Fin 3 → Set ((RT → Plane) × PathSpace)
    | 0 => {p | Function.Injective p.2}
    | 1 => {p | range p.2 ⊆ closure (range p.1)}
    | 2 => {p | dimH (range p.2) ≤ (d₀ : ℝ≥0∞)}
  have hS : AnalyticSet (⋂ i : Fin 3, S i) := by
    refine AnalyticSet.iInter fun i => ?_
    fin_cases i
    · exact analyticSet_injective
    · exact analyticSet_range_subset
    · exact analyticSet_dimH_le d₀
  have himg : {w : RT → Plane | ∃ γ : UnitI → Plane,
      IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ (d₀ : ℝ≥0∞)} =
      Prod.fst '' (⋂ i : Fin 3, S i) := by
    ext w
    simp only [mem_ofPred_eq, mem_image, mem_iInter, Prod.exists]
    constructor
    · rintro ⟨γ, ⟨hcont, hinj, hsub⟩, hdim⟩
      refine ⟨w, ⟨γ, hcont⟩, fun i => ?_, rfl⟩
      fin_cases i
      · exact hinj
      · exact hsub
      · exact hdim
    · rintro ⟨w', γ, hall, rfl⟩
      exact ⟨γ, ⟨γ.continuous, hall 0, hall 1⟩, hall 2⟩
  rw [himg]
  exact hS.image_of_continuous continuous_fst

end BurdzyH1Proof

theorem OMA.solution : OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1.H1 := by
  intro μ _ n
  let d₀ : ℝ≥0 := 1 + (1 / 2 : ℝ≥0) ^ n
  have hd : (1 + (1 / 2 : ℝ≥0∞) ^ n) = (d₀ : ℝ≥0∞) := by
    dsimp [d₀]
    push_cast
    rfl
  change NullMeasurableSet {w : Set.Icc (0 : ℚ≥0) 1 → Plane |
    ∃ γ : Set.Icc (0 : ℝ) 1 → Plane,
      IsJordanArcIn (closure (Set.range w)) γ ∧ dimH (Set.range γ) ≤ 1 + (1 / 2 : ℝ≥0∞) ^ n} μ
  rw [hd]
  exact BurdzyH1Proof.analyticSet_nullMeasurableSet μ (BurdzyH1Proof.analyticSet_arc d₀)
