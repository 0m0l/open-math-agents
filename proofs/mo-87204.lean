import OMAStatements.S_mo_87204
import Mathlib

namespace OMA.P87204

open MeasureTheory OMA.S_mo_87204

theorem union_subset {X : Type} {ι : Type} (f T : ι → Set X) :
    symmDiff (⋃ i, f i) (⋃ i, T i) ⊆ ⋃ i, symmDiff (f i) (T i) := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
  rcases hx with ⟨⟨i, hi⟩, h⟩ | ⟨⟨i, hi⟩, h⟩
  · exact ⟨i, Or.inl ⟨hi, h i⟩⟩
  · exact ⟨i, Or.inr ⟨hi, h i⟩⟩

/-- The universally measurable sets form a sigma-algebra. -/
def mUM (X : Type) [TopologicalSpace X] : MeasurableSpace X where
  MeasurableSet' S := S ∈ UM X
  measurableSet_empty := fun μ _ => ⟨∅, @MeasurableSet.empty X (Ba X), by simp⟩
  measurableSet_compl S hS := fun μ hμ => by
    obtain ⟨T, hT, h⟩ := hS μ hμ
    refine ⟨Tᶜ, @MeasurableSet.compl X T (Ba X) hT, ?_⟩
    rw [compl_symmDiff_compl]
    exact h
  measurableSet_iUnion f hf := fun μ hμ => by
    choose T hT h using fun i => hf i μ hμ
    refine ⟨⋃ i, T i, @MeasurableSet.iUnion X ℕ (Ba X) _ T hT, ?_⟩
    letI : MeasurableSpace X := Ba X
    exact measure_mono_null (union_subset f T) (measure_iUnion_null h)

theorem measurable_fst' (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    @Measurable (X × Y) X (Ba (X × Y)) (Ba X) Prod.fst := by
  refine @measurable_generateFrom (X × Y) X (Ba (X × Y)) (Z X) Prod.fst ?_
  rintro _ ⟨f, hf, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨f ∘ Prod.fst, hf.comp continuous_fst, rfl⟩

theorem measurable_snd' (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    @Measurable (X × Y) Y (Ba (X × Y)) (Ba Y) Prod.snd := by
  refine @measurable_generateFrom (X × Y) Y (Ba (X × Y)) (Z Y) Prod.snd ?_
  rintro _ ⟨f, hf, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ⟨f ∘ Prod.snd, hf.comp continuous_snd, rfl⟩

end OMA.P87204

open MeasureTheory OMA.P87204 OMA.S_mo_87204 in
theorem OMA.solution : type_of% @OMA.S_mo_87204.main := by
  refine ⟨fun X _ _ => ⟨mUM X, fun S => Iff.rfl⟩, fun X Y _ _ _ _ => ⟨inferInstance, ?_⟩⟩
  intro S₀ h₀ S₁ h₁ μ hμ
  have hf := measurable_fst' X Y
  have hs := measurable_snd' X Y
  letI mX : MeasurableSpace X := Ba X
  letI mY : MeasurableSpace Y := Ba Y
  letI mXY : MeasurableSpace (X × Y) := Ba (X × Y)
  haveI := hμ
  obtain ⟨T₀, hT₀, h0⟩ := h₀ (μ.map Prod.fst) (Measure.isProbabilityMeasure_map hf.aemeasurable)
  obtain ⟨T₁, hT₁, h1⟩ := h₁ (μ.map Prod.snd) (Measure.isProbabilityMeasure_map hs.aemeasurable)
  have n0 : μ (Prod.fst ⁻¹' symmDiff S₀ T₀) = 0 :=
    le_antisymm ((Measure.le_map_apply hf.aemeasurable _).trans h0.le) (zero_le)
  have n1 : μ (Prod.snd ⁻¹' symmDiff S₁ T₁) = 0 :=
    le_antisymm ((Measure.le_map_apply hs.aemeasurable _).trans h1.le) (zero_le)
  refine ⟨T₀ ×ˢ T₁, ?_, ?_⟩
  · rw [Set.prod_eq]
    exact (hf hT₀).inter (hs hT₁)
  · refine measure_mono_null ?_ (measure_union_null n0 n1)
    rintro ⟨a, b⟩ h
    simp only [Set.mem_symmDiff, Set.mem_prod, Set.mem_union, Set.mem_preimage] at h ⊢
    tauto
