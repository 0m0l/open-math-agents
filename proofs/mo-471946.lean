import OMAStatements.S_mo_471946
import Mathlib

open MeasureTheory in
open OMA.S_mo_471946 in
theorem OMA.solution : type_of% @OMA.S_mo_471946.main := by
  letI : TopologicalSpace Bool := observationTopology
  letI : MeasurableSpace Bool := borel Bool
  have hT : MeasurableSet ({true} : Set Bool) :=
    MeasurableSpace.measurableSet_generateFrom (show false ∈ ({true} : Set Bool) → true ∈ ({true} : Set Bool) from fun _ => rfl)
  have hF : MeasurableSet ({false} : Set Bool) := by
    have : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [this]; exact hT.compl
  have hsing : ∀ b : Bool, MeasurableSet ({b} : Set Bool) := by
    intro b; cases b
    · exact hF
    · exact hT
  have hall : ∀ s : Set Bool, MeasurableSet s := by
    intro s
    have : s = ⋃ b ∈ s, ({b} : Set Bool) := by ext; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hsing b
  refine ⟨hall, ⟨⟨show false ∈ ({false} : Set Bool)ᶜ → true ∈ ({false} : Set Bool)ᶜ from fun h => absurd rfl h⟩, by simp, ?_⟩, ?_⟩
  · intro f hf
    by_contra hne
    have ho := hf.isOpen_preimage {r : ℝ | r ≠ f true} isOpen_ne
    have : true ∈ f ⁻¹' {r : ℝ | r ≠ f true} := ho hne
    exact this rfl
  · intro Ω _ P _ E _ hE X
    have hX : Measurable X := by
      apply measurable_to_countable'
      intro b
      cases b
      · have : X ⁻¹' {false} = Eᶜ := by ext ω; simp [X]
        rw [this]; exact hE.compl
      · have : X ⁻¹' {true} = E := by ext ω; simp [X]
        rw [this]; exact hE
    refine ⟨hX, MeasureTheory.Measure.isProbabilityMeasure_map hX.aemeasurable, ?_, ?_⟩
    · rw [MeasureTheory.Measure.map_apply hX (hsing true)]
      congr 1; ext ω; simp [X]
    · rw [MeasureTheory.Measure.map_apply hX (hsing false)]
      congr 1; ext ω; simp [X]
