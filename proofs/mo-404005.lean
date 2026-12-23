import OMAStatements.S_mo_404005
import Mathlib

-- Problem: mo-404005
-- Upstream: https://mathoverflow.net/questions/404005
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_404005
open OMA.S_mo_404005 MeasureTheory Measure Set Metric
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]

omit [NormedSpace ℝ X] [BorelSpace X] in
lemma cover [TopologicalSpace.SeparableSpace X] (μ : Measure X) {U : Set X}
    (ho : IsOpen U) (hne : U.Nonempty)
    (h : ∀ x : X, μ ((fun y => y + x) ⁻¹' U) = 0) : μ = 0 := by
  let V := fun x : X => (fun y => y + x) ⁻¹' U
  obtain ⟨T, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable V
    (fun x => ho.preimage (continuous_id.add continuous_const))
  have hz : μ (⋃ x ∈ T, V x) = 0 := (measure_biUnion_null_iff ht).2 fun x _ => h x
  rw [he] at hz
  obtain ⟨u, hu⟩ := hne
  apply Measure.measure_univ_eq_zero.mp
  apply measure_mono_null _ hz
  intro y _
  exact mem_iUnion.mpr ⟨u - y, show y + (u - y) ∈ U by simpa using hu⟩

lemma obstruction [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hd : ¬ FiniteDimensional ℝ X) (μ : Measure X)
    (hi : ∀ (x : X) (s : Set X), μ ((fun y => y + x) ⁻¹' s) = μ s)
    (hf : ∃ r : ℝ, 0 < r ∧ μ (ball (0 : X) r) < ⊤) : μ = 0 := by
  obtain ⟨r, hr, hf⟩ := hf
  by_contra hn
  have hp : 0 < μ (ball (0 : X) r) := pos_iff_ne_zero.mpr fun hz =>
    hn (cover μ isOpen_ball ⟨0, mem_ball_self hr⟩ fun x => (hi x _).trans hz)
  have : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    refine ⟨(fun y => y + -x) ⁻¹' ball (0 : X) r, ?_, by rwa [hi]⟩
    exact (isOpen_ball.preimage (continuous_id.add continuous_const)).mem_nhds
      (show x + -x ∈ ball (0 : X) r by simpa using hr)
  obtain ⟨K, hsub, hk, hpos⟩ := isOpen_ball.measurableSet.exists_lt_isCompact_of_ne_top hf.ne hp
  obtain ⟨U, hku, hu, hsmall⟩ := K.exists_isOpen_lt_add
    (ne_top_of_le_ne_top hf.ne (measure_mono hsub)) hpos.ne'
  obtain ⟨δ, hδ, ht⟩ := hk.exists_thickening_subset_open hu hku
  apply hd
  apply FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hδ) (c := (0 : X))
  apply ((hk.prod hk).image (continuous_fst.sub continuous_snd)).of_isClosed_subset
    isClosed_closedBall
  intro x hx
  let L := (fun y => y + x) ⁻¹' K
  have hlu : L ⊆ U := by
    intro y hy
    apply ht
    refine mem_thickening_iff.mpr ⟨y + x, hy, ?_⟩
    rw [mem_closedBall, dist_zero_right] at hx
    simpa [dist_eq_norm] using hx.trans_lt (half_lt_self hδ)
  have hnd : ¬ Disjoint L K := by
    intro hdj
    have hh := measure_mono (μ := μ) (union_subset hlu hku)
    rw [measure_union hdj hk.measurableSet, show μ L = μ K from hi x K] at hh
    exact hsmall.not_ge hh
  obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.mp hnd
  exact ⟨(y + x, y), ⟨hy, hy'⟩, by simp⟩

omit [NormedSpace ℝ X] in
lemma haarUnion [TopologicalSpace.SeparableSpace X] {A B : Set X}
    (ha : IsHaarNull A) (hb : IsHaarNull B) : IsHaarNull (A ∪ B) := by
  obtain ⟨C, hc, hac, μ, hμ, h⟩ := ha
  obtain ⟨D, hd, hbd, ν, hν, k⟩ := hb
  let f : X × X → X := fun p => p.1 + p.2
  have hf : Measurable f := measurable_fst.add measurable_snd
  refine ⟨C ∪ D, hc.union hd, union_subset_union hac hbd, (μ.prod ν).map f,
    isProbabilityMeasure_map hf.aemeasurable, ?_⟩
  intro x
  have hm : Measurable (fun y : X => y + x) := by fun_prop
  rw [map_apply hf ((hc.union hd).preimage hm), preimage_union, preimage_union]
  apply measure_union_null
  · rw [prod_apply_symm ((hc.preimage hm).preimage hf)]
    simp only [preimage_preimage, f, add_assoc, h, lintegral_zero]
  · apply (measure_prod_null ((hd.preimage hm).preimage hf)).mpr
    filter_upwards with y
    change ν ((fun z => y + z + x) ⁻¹' D) = 0
    simp_rw [add_comm y, add_assoc, k]

lemma finiteCase (n : ℕ) (A : Set (Fin n → ℝ)) : IsHaarNull A ↔ volume A = 0 := by
  constructor
  · rintro ⟨B, hb, hab, μ, hμ, h⟩
    let S := (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) ⁻¹' B
    have hs : MeasurableSet S := hb.preimage (measurable_fst.add measurable_snd)
    have hz : (μ.prod volume) S = 0 := by
      rw [prod_apply_symm hs]
      change (∫⁻ y, μ ((fun x => x + y) ⁻¹' B)) = 0
      simp [h]
    rw [prod_apply hs] at hz
    change (∫⁻ x, volume ((fun y => x + y) ⁻¹' B) ∂μ) = 0 at hz
    simp only [measure_preimage_add, lintegral_const, measure_univ, mul_one] at hz
    exact measure_mono_null hab hz
  · intro h
    refine ⟨toMeasurable volume A, measurableSet_toMeasurable _ _, subset_toMeasurable _ _,
      volume.toFinite, inferInstance, fun x => toFinite_absolutelyContinuous _ ?_⟩
    rwa [measure_preimage_add_right, measure_toMeasurable]

lemma lineHaar {v : X} {A : Set X} (h : IsLineNull v A) : IsHaarNull A := by
  obtain ⟨_, B, hb, hab, h⟩ := h
  have hf : Measurable (fun t : ℝ => t • v) := by fun_prop
  refine ⟨B, hb, hab, (volume : Measure ℝ).toFinite.map _,
    isProbabilityMeasure_map hf.aemeasurable, fun x => ?_⟩
  have hm : Measurable (fun y : X => y + x) := (continuous_id.add continuous_const).measurable
  rw [map_apply hf (hb.preimage hm)]
  apply toFinite_absolutelyContinuous
  change volume {t : ℝ | t • v + x ∈ B} = 0
  simpa only [add_comm x] using h x

omit [BorelSpace X] in
lemma emptyLine {v : X} (hv : v ≠ 0) : IsLineNull v ∅ :=
  ⟨hv, ∅, MeasurableSet.empty, Subset.rfl, by simp⟩

lemma subLine {M : Submodule ℝ X} (hc : IsClosed (M : Set X)) {v : X} (hv : v ∉ M) :
    IsLineNull v (M : Set X) := by
  refine ⟨fun h => hv (h.symm ▸ M.zero_mem), M, hc.measurableSet, Subset.rfl, fun x => ?_⟩
  apply Set.Subsingleton.measure_zero
  intro t ht u hu
  by_contra h
  have hm : (t - u) • v ∈ M := by
    rw [sub_smul]
    simpa using M.sub_mem (show x + t • v ∈ M from ht) (show x + u • v ∈ M from hu)
  exact hv (by simpa [inv_smul_smul₀ (sub_ne_zero.mpr h)] using M.smul_mem (t-u)⁻¹ hm)

omit [BorelSpace X] in
lemma lineUnion {v : X} {A : ℕ → Set X} (h : ∀ i, IsLineNull v (A i)) :
    IsLineNull v (⋃ i, A i) := by
  choose B hb hs hz using fun i => (h i).2
  refine ⟨(h 0).1, ⋃ i, B i, MeasurableSet.iUnion hb, iUnion_mono hs, fun x => ?_⟩
  change volume ((fun t : ℝ => x + t • v) ⁻¹' ⋃ i, B i) = 0
  rw [preimage_iUnion]
  exact measure_iUnion_null fun i => hz i x

omit [BorelSpace X] in
lemma aronUnion (A : ℕ → Set X) (h : ∀ i, IsAronszajnNull (A i)) :
    IsAronszajnNull (⋃ i, A i) := by
  intro v hv hd
  choose S hs hl using fun i => h i v hv hd
  refine ⟨fun n => ⋃ i, S i n, ?_, fun n => lineUnion fun i => hl i n⟩
  rw [iUnion_comm (s := fun n i => S i n)]
  exact iUnion_mono hs

lemma subAron {M : Submodule ℝ X} (hc : IsClosed (M : Set X)) {w : X} (hw : w ∉ M) :
    IsAronszajnNull (M : Set X) := by
  classical
  intro v hv hd
  have hex : ∃ n, v n ∉ M := by
    by_contra! h
    have hs : Submodule.span ℝ (range v) ≤ M :=
      Submodule.span_le.mpr (range_subset_iff.mpr h)
    exact hw (closure_minimal (show (Submodule.span ℝ (range v) : Set X) ⊆ M from hs) hc (hd w))
  obtain ⟨i, hi⟩ := hex
  refine ⟨fun n => if v n ∈ M then ∅ else M, ?_, fun n => ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨i, by simpa [hi] using hx⟩
  · dsimp only
    split
    · exact emptyLine (hv n)
    · exact subLine hc (by assumption)

lemma coord (i : Fin 2) :
    IsHaarNull {p : Fin 2 → ℝ | p i = 0} ∧ IsAronszajnNull {p : Fin 2 → ℝ | p i = 0} := by
  let M := LinearMap.ker (LinearMap.proj i : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
  have hc : IsClosed (M : Set (Fin 2 → ℝ)) :=
    isClosed_eq (continuous_apply i) continuous_const
  have hw : (fun _ => (1 : ℝ)) ∉ M := one_ne_zero
  exact ⟨lineHaar (subLine hc hw), subAron hc hw⟩

omit [BorelSpace X] in
lemma aronPair {A B : Set X} (ha : IsAronszajnNull A) (hb : IsAronszajnNull B) :
    IsAronszajnNull (A ∪ B) := by
  let C := fun n : ℕ => if n = 0 then A else B
  have he : A ∪ B = ⋃ n, C n := by
    refine le_antisymm (union_subset ?_ ?_) (iUnion_subset fun n => ?_)
    · exact subset_iUnion C 0
    · exact subset_iUnion C 1
    · simp only [C]
      split
      · exact subset_union_left
      · exact subset_union_right
  rw [he]
  apply aronUnion
  intro i
  simp only [C]
  split <;> assumption

omit [BorelSpace X] in
lemma fullLine {v : X} {A : Set X} (h : ∀ t : ℝ, t • v ∈ A) : ¬ IsLineNull v A := by
  rintro ⟨_, B, _, hs, hz⟩
  have he : {t : ℝ | (0 : X) + t • v ∈ B} = univ :=
    eq_univ_of_forall fun t => by simpa using hs (h t)
  have hzero := hz 0
  rw [he] at hzero
  exact (measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure ℝ))) hzero

end OMA.Aux_mo_404005

open OMA.Aux_mo_404005 OMA.S_mo_404005 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_404005.main := by
  refine ⟨?_, ?_, finiteCase, ?_, ?_, ?_⟩
  · intro X _ _ _ _ _ _
    exact obstruction
  · intro X _ _ _ _ _ _
    refine ⟨⟨∅, MeasurableSet.empty, Subset.rfl, Measure.dirac 0, inferInstance, by simp⟩,
      ?_, ?_, fun _ _ => haarUnion, ?_⟩
    · rintro A B h ⟨C, hc, hs, hw⟩
      exact ⟨C, hc, h.trans hs, hw⟩
    · rintro A x ⟨B, hb, hs, μ, hμ, h⟩
      refine ⟨_, hb.preimage (show Measurable (fun y : X => y + x) by fun_prop),
        preimage_mono hs, μ, hμ, fun z => ?_⟩
      simp only [preimage_preimage, add_assoc, h]
    · rintro U hu hn ⟨B, _, hs, μ, hμ, h⟩
      exact IsProbabilityMeasure.ne_zero μ (cover μ hu hn fun x =>
        measure_mono_null (preimage_mono hs) (h x))
  · intro X _ _ _ _ _ _
    refine ⟨fun _ _ => lineHaar, fun M hc hn => ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, v ∉ M := by
      by_contra! h
      exact hn (top_unique fun x _ => h x)
    exact ⟨⟨v, subLine hc hv⟩, lineHaar (subLine hc hv)⟩
  · intro X _ _ _ _ _
    refine ⟨fun v hv _ => ⟨fun _ => ∅, empty_subset _, fun n => emptyLine (hv n)⟩,
      ?_, ?_, aronUnion⟩
    · intro A B hs h v hv hd
      obtain ⟨S, ht, hl⟩ := h v hv hd
      exact ⟨S, hs.trans ht, hl⟩
    · intro A x h v hv hd
      obtain ⟨S, ht, hl⟩ := h v hv hd
      refine ⟨fun n => (fun y => y + x) ⁻¹' S n, ?_, fun n => ?_⟩
      · rw [← preimage_iUnion]
        exact preimage_mono ht
      obtain ⟨hn, B, hb, hs, hz⟩ := hl n
      have hm : Measurable (fun y : X => y + x) :=
        (continuous_id.add continuous_const).measurable
      refine ⟨hn, _, hb.preimage hm, preimage_mono hs, fun z => ?_⟩
      simpa only [mem_preimage, add_right_comm z x] using hz (z + x)
  · exact ⟨haarUnion (coord 0).1 (coord 1).1, aronPair (coord 0).2 (coord 1).2,
      fullLine fun t => Or.inr (by simp), fullLine fun t => Or.inl (by simp)⟩
