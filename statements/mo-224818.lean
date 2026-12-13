import Mathlib

/-! Source: https://mathoverflow.net/questions/224818 -/

namespace OMA.S_mo_224818

open MeasureTheory
open scoped ENNReal

def HasSteinPair {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ) : Prop :=
  ∃ (ρ : Measure (Ω × Ω)) (rate : ℝ), 0 < rate ∧ rate < 1 ∧
    ρ.map Prod.fst = μ ∧ ρ.map Prod.swap = ρ ∧
    ∀ s : Set Ω, MeasurableSet s →
      (∫ z, s.indicator (fun _ => (1 : ℝ)) z.1 * g z.2 ∂ρ) =
        (1 - rate) * ∫ x in s, g x ∂μ

/-- An integrable statistic of an exchangeable vector admits a Stein pair exactly when centered, by mixing the diagonal law with independent resampling. -/
theorem main : ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin n → ℝ) → ℝ),
    (∀ σ : Equiv.Perm (Fin n), μ.map (fun x i => x (σ i)) = μ) →
    Measurable g → Integrable g μ →
    (HasSteinPair μ g ↔ (∫ x, g x ∂μ) = 0) := by sorry

end OMA.S_mo_224818
