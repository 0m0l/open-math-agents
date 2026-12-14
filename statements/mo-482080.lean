import Mathlib

/-!
# Small Gaussian noise and conditional means for the Cantor law

Source: https://mathoverflow.net/questions/482080

The post asks about conditional means of standard Gaussian noise given
the sum of an independent signal and that noise scaled by the reciprocal
of an integer. The comments single out the middle-thirds Cantor law for
the signal. This states the samplewise nonconvergence conjecture for that
case, with limit inferior and limit superior taken in the extended reals.
The Cantor law is specified by independent fair ternary digits in {0, 2}.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_482080

open Filter MeasureTheory ProbabilityTheory

/-- The conditional mean at positive integer resolution n + 1. -/
noncomputable def conditionalMean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V W : Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  P[V | MeasurableSpace.comap (fun ω ↦ W ω + V ω / ((n : ℝ) + 1)) inferInstance]

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V W : Ω → ℝ) (digit : ℕ → Ω → Bool),
    Measurable V → Measurable W → (∀ j, Measurable (digit j)) →
    Measure.map V P = gaussianReal 0 1 → IndepFun V W P →
    iIndepFun digit P → (∀ j, P {ω | digit j ω = true} = 1 / 2) →
    (∀ᵐ ω ∂P, W ω = ∑' j : ℕ, (if digit j ω then 2 else 0) / (3 : ℝ) ^ (j + 1)) →
    ∀ᵐ ω ∂P,
      let a : ℕ → EReal := fun n ↦ (conditionalMean P V W n ω : EReal)
      liminf a atTop < limsup a atTop := by
  sorry

end OMA.S_mo_482080
