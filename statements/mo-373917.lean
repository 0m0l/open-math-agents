import Mathlib

/-!
# Probability of a particle surviving forever
Source: https://mathoverflow.net/questions/373917

The post assumes a solution of the displayed equation and asks whether
positive survival follows. At initial position `1/256` and feedback coefficient
`1/2`, every solution has deterministic extinction time at most `1/256`.
Completing any such solution by zero from that test time onward preserves
its extinction time, its entire history on the interval where the equation
applies, and its stopped equation. The completed solution has zero probability
of survival forever, so positive survival does not follow.

The two stopping times use the post's two separate infimum formulas.
The log argument is required to be positive at active times, its mathematical
domain. The result assumes a solution, as in the post's clarification.
-/

namespace OMA.S_mo_373917

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def hitTime {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {u | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧ Y t ω ≤ 0}

noncomputable def extinctionTime {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  sInf {u | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧
    P {ω | sInf ((fun r ↦ Y r ω) '' Iic t) ≤ 0} = 1}

def StoppedEquation {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (W Y : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < extinctionTime P Y →
    0 < P {ω | (t : ℝ≥0∞) < hitTime Y ω} ∧
      ∀ᵐ ω ∂P, Y t ω = 1 / 256 + (t : ℝ) + W t ω +
        (1 / 2 : ℝ) * min 1 (max 0 (Y t ω + 1)) *
          Real.log (P {ω | (t : ℝ≥0∞) < hitTime Y ω}).toReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W Y : ℝ≥0 → Ω → ℝ),
    IsBrownianReal W P → Measurable (hitTime Y) → StoppedEquation P W Y →
    extinctionTime P Y ≤ ((1 / 256 : ℝ≥0) : ℝ≥0∞) ∧
      ∃ Z : ℝ≥0 → Ω → ℝ, Measurable (hitTime Z) ∧ StoppedEquation P W Z ∧
        extinctionTime P Z = extinctionTime P Y ∧
        (∀ t : ℝ≥0, (t : ℝ≥0∞) < extinctionTime P Y → Z t = Y t) ∧
        P {ω | hitTime Z ω = ⊤} = 0 ∧ P {ω | ∀ t : ℝ≥0, 0 < Z t ω} = 0 := by
  sorry

end OMA.S_mo_373917
