import Mathlib

/-!
# When is Radon-Nikodym derivative induced by a proper map of manifolds bounded?

Source: https://mathoverflow.net/questions/304453

Essential boundedness is equivalent to a uniform comparison of target
volumes with the volumes of preimages. It is invariant under changes of
the two volume measures by globally comparable positive densities.
On compact manifolds, any two smooth metric volumes are comparable in
both directions. On noncompact manifolds, the same test works whenever
the target and pushforward measures are sigma finite.
-/

namespace OMA.S_mo_304453

open MeasureTheory
open scoped ENNReal

def Dominated {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : Prop :=
  ∃ C : NNReal, μ ≤ (C : ℝ≥0∞) • ν

def BoundedDerivative {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : Prop :=
  ∃ C : NNReal, ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ (C : ℝ≥0∞)

theorem main :
    ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      (f : X → Y), Measurable f →
      ∀ (μ μ' : Measure X) (ν ν' : Measure Y),
      [SigmaFinite (μ.map f)] → [SigmaFinite (μ'.map f)] →
      [SigmaFinite ν] → [SigmaFinite ν'] →
      ν ≪ μ.map f → ν' ≪ μ'.map f →
      Dominated μ μ' → Dominated μ' μ → Dominated ν ν' → Dominated ν' ν →
      (BoundedDerivative ν (μ.map f) ↔ Dominated ν (μ.map f)) ∧
      (BoundedDerivative ν (μ.map f) ↔ BoundedDerivative ν' (μ'.map f)) := by
  sorry

end OMA.S_mo_304453
