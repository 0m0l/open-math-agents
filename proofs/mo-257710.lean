import OMAStatements.S_mo_257710
open MeasureTheory
open OMA.S_mo_257710
namespace OMAAux_S_mo_257710

theorem main_aux : ∀ {X Y : Type*} (m : MeasurableSpace Y) (f : X → Y),
    Function.Surjective f →
    letI : MeasurableSpace Y := m
    letI : MeasurableSpace X := m.comap f
    let q : X → Quotient (fiberRelation f) := Quotient.mk _
    letI : MeasurableSpace (Quotient (fiberRelation f)) :=
      (m.comap f).map q
    (∃ e : Quotient (fiberRelation f) ≃ᵐ Y,
      (⇑e : Quotient (fiberRelation f) → Y) = fiberMap f) ∧
    (∀ μ : Measure X, ∀ ν : Measure Y,
      Measure.map f μ = ν ↔ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) = ν s) ∧
    ∀ ν : Measure Y, ∃! μ : Measure X, Measure.map f μ = ν  := by
  intro X Y m f hf
  intro q
  letI mX : MeasurableSpace X := m.comap f
  letI mQ : MeasurableSpace (Quotient (fiberRelation f)) := (m.comap f).map q
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  have mf : Measurable f := comap_measurable f
  have mg : Measurable g := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    have : g ⁻¹' (f ⁻¹' t) = t := by
      ext y
      show f (g y) ∈ t ↔ y ∈ t
      rw [hg y]
    rw [this]
    exact ht
  have mq : Measurable q := fun s hs => hs
  have mfm : Measurable (fiberMap f) := fun s hs => mf hs
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{ toFun := fiberMap f, invFun := fun y => q (g y), left_inv := ?_, right_inv := fun y => hg y, measurable_toFun := mfm, measurable_invFun := mq.comp mg }, rfl⟩
    intro z
    induction z using Quotient.inductionOn with
    | h a =>
      apply Quotient.sound
      exact hg (f a)
  · intro μ ν
    constructor
    · rintro rfl s hs
      rw [Measure.map_apply mf hs]
    · intro h
      refine Measure.ext (fun s hs => ?_)
      rw [Measure.map_apply mf hs]
      exact h s hs
  · intro ν
    have back : Measure.map f (Measure.map g ν) = ν := by
      rw [Measure.map_map mf mg]
      have : f ∘ g = id := funext hg
      rw [this, Measure.map_id]
    refine ⟨Measure.map g ν, back, fun μ hμ => ?_⟩
    refine Measure.ext (fun s hs => ?_)
    obtain ⟨t, ht, rfl⟩ := hs
    rw [← Measure.map_apply mf ht, ← Measure.map_apply mf ht, hμ, back]
end OMAAux_S_mo_257710

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by exact @OMAAux_S_mo_257710.main_aux
