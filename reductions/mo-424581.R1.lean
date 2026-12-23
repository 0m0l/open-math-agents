import OMAStatements.S_mo_424581

-- Credit: @bigdegenenergy
namespace OMA.R_mo_424581_R1

open MeasureTheory TopologicalSpace
open OMA.S_mo_424581 (Bidual arensMul bidualStar IsUniversallyMeasurable)

/-- For uncountable compact metrizable spaces, the conclusion holds without
any hypothesis on the biduals. -/
def H1 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [MetrizableSpace Y],
    ¬ Countable X → ¬ Countable Y →
    ∃ φ : X ≃ Y, ∀ M : Set X,
      IsUniversallyMeasurable M ↔ IsUniversallyMeasurable (φ '' M)

/-- The remainder: at least one space is countable or nonmetrizable. -/
def H2 : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y],
    (Countable X ∨ Countable Y ∨ ¬ MetrizableSpace X ∨ ¬ MetrizableSpace Y) →
    (∃ T : Bidual X ≃ₗ[ℂ] Bidual Y,
      (∀ Φ Ψ : Bidual X, T (arensMul Φ Ψ) = arensMul (T Φ) (T Ψ)) ∧
      (∀ Φ : Bidual X, T (bidualStar Φ) = bidualStar (T Φ))) →
    ∃ φ : X ≃ Y, ∀ M : Set X,
      IsUniversallyMeasurable M ↔ IsUniversallyMeasurable (φ '' M)

section MetrizableCase

private theorem polish_of_compact_metrizable (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : PolishSpace X := by
  let := metrizableSpaceMetric X
  infer_instance

private theorem universal_preimage {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {f : Y → X} (hf : Measurable f)
    {M : Set X} (hM : IsUniversallyMeasurable M) : IsUniversallyMeasurable (f ⁻¹' M) := by
  intro μ hμ _
  have : IsFiniteMeasure μ := hμ
  have : IsFiniteMeasure (μ.map f) := μ.isFiniteMeasure_map f
  have hr : (μ.map f).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact (hM (μ.map f) inferInstance hr).preimage (hf.quasiMeasurePreserving μ)

/-- The Borel isomorphism and its inverse transport completed measurability
by pushing forward each finite measure into a space where it is regular. -/
theorem h1_holds : H1 := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ hX hY
  have : PolishSpace X := polish_of_compact_metrizable X
  have : PolishSpace Y := polish_of_compact_metrizable Y
  let e := PolishSpace.measurableEquivOfNotCountable hX hY
  refine ⟨e.toEquiv, fun M => ⟨?_, ?_⟩⟩
  · intro hM
    change IsUniversallyMeasurable (e '' M)
    rw [e.image_eq_preimage_symm]
    exact universal_preimage e.symm.measurable hM
  · intro hM
    have hp := universal_preimage e.measurable hM
    change IsUniversallyMeasurable (e.toEquiv ⁻¹' (e.toEquiv '' M)) at hp
    rwa [Set.preimage_image_eq _ e.toEquiv.injective] at hp

end MetrizableCase

theorem main : H1 → H2 → type_of% @OMA.S_mo_424581.main := by
  classical
  intro h1 h2 X Y _ _ _ _ _ _ _ _ _ _ hT
  by_cases hc : Countable X ∨ Countable Y ∨ ¬ MetrizableSpace X ∨ ¬ MetrizableSpace Y
  · exact h2 X Y hc hT
  · have hmX : MetrizableSpace X := by
      by_contra h
      exact hc (Or.inr (Or.inr (Or.inl h)))
    have hmY : MetrizableSpace Y := by
      by_contra h
      exact hc (Or.inr (Or.inr (Or.inr h)))
    exact h1 X Y (fun h => hc (Or.inl h)) (fun h => hc (Or.inr (Or.inl h)))

end OMA.R_mo_424581_R1
