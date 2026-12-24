import OMAStatements.S_mo_87204
open OMA.S_mo_87204
open Set MeasureTheory

lemma oma_null_iff {X : Type} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    NullMeasurableSet s μ ↔ ∃ t, MeasurableSet t ∧ μ (symmDiff s t) = 0 := by
  simp only [measure_symmDiff_eq_zero_iff]
  rfl

lemma oma_um_iff {X : Type} [TopologicalSpace X] (s : Set X) :
    s ∈ UM X ↔ ∀ (μ : @Measure X (Ba X)), IsProbabilityMeasure μ →
      @NullMeasurableSet X (Ba X) s μ := by
  constructor
  · intro hs μ hμ
    exact (@oma_null_iff X (Ba X) μ s).2 (hs μ hμ)
  · intro hs μ hμ
    exact (@oma_null_iff X (Ba X) μ s).1 (hs μ hμ)

lemma oma_continuous_measurable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : @Measurable X Y (Ba X) (Ba Y) f := by
  change Ba Y ≤ MeasurableSpace.map f (Ba X)
  apply MeasurableSpace.generateFrom_le
  intro t ht
  rcases ht with ⟨g, hg, rfl⟩
  change MeasurableSet[Ba X] {x | g (f x) = 0}
  exact MeasurableSpace.GenerateMeasurable.basic _ ⟨g ∘ f, hg.comp hf, rfl⟩

lemma oma_prob_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → Y} (hf : Measurable f) :
    IsProbabilityMeasure (Measure.map f μ) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

lemma oma_um_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {s : Set Y} (hs : s ∈ UM Y) :
    f ⁻¹' s ∈ UM X := by
  letI : MeasurableSpace X := Ba X
  letI : MeasurableSpace Y := Ba Y
  have hm : Measurable f := oma_continuous_measurable hf
  apply (oma_um_iff _).2
  intro μ hμ
  letI : IsProbabilityMeasure μ := hμ
  have h := (oma_um_iff s).1 hs (Measure.map f μ) (oma_prob_map hm)
  exact h.preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_87204.main := by
  constructor
  · intro X _ _
    letI : MeasurableSpace X := Ba X
    let m : {μ : Measure X // IsProbabilityMeasure μ} → MeasurableSpace X :=
      fun μ => (inferInstance : MeasurableSpace (NullMeasurableSpace X μ.val))
    refine ⟨⨅ μ, m μ, ?_⟩
    intro s
    rw [MeasurableSpace.measurableSet_iInf, oma_um_iff]
    exact ⟨fun h μ hμ => h ⟨μ, hμ⟩, fun h μ => h μ.val μ.property⟩
  · intro X Y _ _ _ _
    refine ⟨inferInstance, ?_⟩
    intro s hs t ht
    have hs' := oma_um_preimage (X := X × Y) continuous_fst hs
    have ht' := oma_um_preimage (X := X × Y) continuous_snd ht
    apply (oma_um_iff _).2
    intro μ hμ
    exact ((oma_um_iff _).1 hs' μ hμ).inter ((oma_um_iff _).1 ht' μ hμ)
