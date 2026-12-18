import Mathlib

/-!
# Unitary equivalence of multiplication operators

Source: https://mathoverflow.net/questions/301068 (mathlover, first question)
Credit: @samuelkahessay

For a measurable complex symbol we use the maximal domain, so the graph
consists of the L² pairs (u,v) with v = f u almost everywhere. The proposed
complete invariant in a Hilbert basis is a table of real numbers. Each entry
is the distance from a pair of finite linear combinations to this graph,
using the maximum of the two L² distances. No boundedness, separability
or pure point spectrum assumption is made.
-/

open MeasureTheory

namespace OMA.S_mo_301068

def mulGraph {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℂ) :
    Set (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
  {p | ∀ᵐ x ∂μ, p.2 x = f x * p.1 x}

theorem main : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X → ℂ) (g : Y → ℂ),
    Measurable f → Measurable g →
    ((∃ U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν, ∀ u v,
      (u, v) ∈ mulGraph μ f ↔ (U u, U v) ∈ mulGraph ν g) ↔
    ∃ (ι : Type) (e : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)),
      ∀ (s : Finset ι) (a c : ι → ℂ),
        Metric.infDist (∑ i ∈ s, a i • e i, ∑ i ∈ s, c i • e i) (mulGraph μ f) =
        Metric.infDist (∑ i ∈ s, a i • b i, ∑ i ∈ s, c i • b i) (mulGraph ν g)) := by
  sorry

end OMA.S_mo_301068
