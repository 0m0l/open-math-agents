import Mathlib

namespace OMA.S_mo_476708

theorem main :
    let Ext : Set ℂ → Prop := fun X =>
      ∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1 \ {0}) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, g z ∈ X) →
        ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, G z ∈ X) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, G z = g z);
    Nonempty (↥(Metric.ball (0 : ℂ) 1) ≃ₜ ↥(Set.univ : Set ℂ)) ∧
    Ext (Metric.ball (0 : ℂ) 1) ∧
    ¬ Ext (Set.univ : Set ℂ) := by
  sorry

end OMA.S_mo_476708
