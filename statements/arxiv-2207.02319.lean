import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Separation.Basic

open MeasureTheory Set

namespace OMA.S_arxiv_2207_02319

-- Lemma 2.9, equation (2.15), for fixed curves and a measure on the unit interval.
theorem main :
    ∀ {Y : Type*} [TopologicalSpace Y] [T2Space Y]
      (ν : Measure (Set.Icc (0 : ℝ) 1))
      (η₁ η₂ : Set.Icc (0 : ℝ) 1 → Y)
      (ψ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
    Continuous η₁ → Continuous η₂ → Measurable ψ →
    (∀ t, η₁ t = η₂ (ψ t)) →
    (Measure.map (fun t ↦ (t, ψ t)) ν).support ⊆ closure (range fun t ↦ (t, ψ t)) ∧
    closure (range fun t ↦ (t, ψ t)) ⊆ {p | η₁ p.1 = η₂ p.2} := by sorry

end OMA.S_arxiv_2207_02319
