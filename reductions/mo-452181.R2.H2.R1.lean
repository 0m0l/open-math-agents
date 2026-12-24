import OMAReductions.R_mo_452181_R2

open MeasureTheory Filter Topology
open OMA.S_mo_452181 (IsMixing)

namespace OMA.R_mo_452181_R2_H2_R1

/-- Invertible (bijective) mixing non-exact systems. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X), Function.Bijective T → Continuous T → MeasurePreserving T μ μ → IsMixing T μ →
    (¬ ∀ S : Set X, (∀ n : ℕ, ∃ D : Set X, MeasurableSet D ∧ S = T^[n] ⁻¹' D) →
      μ S = 0 ∨ μ S = 1) →
    ∀ ⦃A B C : Set X⦄, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      Tendsto (fun p : ℕ × ℕ => (μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' C)).toReal)
        atTop (nhds ((μ A).toReal * (μ B).toReal * (μ C).toReal))

/-- Non-bijective mixing non-exact systems. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X), ¬ Function.Bijective T → Continuous T → MeasurePreserving T μ μ → IsMixing T μ →
    (¬ ∀ S : Set X, (∀ n : ℕ, ∃ D : Set X, MeasurableSet D ∧ S = T^[n] ⁻¹' D) →
      μ S = 0 ∨ μ S = 1) →
    ∀ ⦃A B C : Set X⦄, MeasurableSet A → MeasurableSet B → MeasurableSet C →
      Tendsto (fun p : ℕ × ℕ => (μ (A ∩ T^[p.1] ⁻¹' B ∩ T^[p.1 + p.2] ⁻¹' C)).toReal)
        atTop (nhds ((μ A).toReal * (μ B).toReal * (μ C).toReal))

theorem main : H1 → H2 → OMA.R_mo_452181_R2.H2 := by
  intro h1 h2 X _ _ _ _ _ μ _ T hcont hmp hmix hne A B C hA hB hC
  by_cases hbij : Function.Bijective T
  · exact h1 X μ T hbij hcont hmp hmix hne hA hB hC
  · exact h2 X μ T hbij hcont hmp hmix hne hA hB hC

end OMA.R_mo_452181_R2_H2_R1
