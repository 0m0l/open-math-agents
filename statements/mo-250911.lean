import Mathlib

open MeasureTheory
open scoped ENNReal BigOperators

namespace OMA.S_mo_250911

abbrev Phase (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

abbrev Config (d N : ℕ) := Fin (N + 1) → Phase d

noncomputable def configMeasure (d N : ℕ) : Measure (Config d N) :=
  Measure.pi (fun _ : Fin (N + 1) => (volume : Measure (Phase d)))

noncomputable def empirical {d N : ℕ} (φ : Phase d → ℝ≥0∞) (ω : Config d N) : ℝ≥0∞ :=
  ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1), φ (ω i)

noncomputable def firstMarginal {d N : ℕ} (f : Config d N → ℝ≥0∞) (z : Phase d) : ℝ≥0∞ :=
  ∫⁻ rest : Fin N → Phase d,
    f (Fin.cons z rest) ∂(Measure.pi (fun _ : Fin N => (volume : Measure (Phase d))))

theorem main :
    ∀ {d N : ℕ} (f : Config d N → ℝ≥0∞) (φ : Phase d → ℝ≥0∞),
    Measurable f → Measurable φ →
    (∀ (σ : Equiv.Perm (Fin (N + 1))) (ω : Config d N), f (ω ∘ σ) = f ω) →
    (∫⁻ ω, f ω ∂(configMeasure d N) = 1) →
    ∫⁻ ω, empirical φ ω ∂((configMeasure d N).withDensity f)
      = ∫⁻ z, φ z * firstMarginal f z ∂(volume : Measure (Phase d)) := by
  sorry

end OMA.S_mo_250911
