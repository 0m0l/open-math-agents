import Mathlib

/-!
LeftToSolve finance-default-contagion-initial-jumps
Source: https://arxiv.org/abs/2609.24297
Credit: @asieke
-/

namespace OMA.S_finance_default_contagion_initial_jumps

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- The position `X^x_t = x + B_t - Λ_t`. -/
def pos {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (Λ : ℝ≥0 → ℝ≥0) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + B t ω - Λ t

/-- The left limit `X^x_{t-} = x + B_t - Λ_{t-}` (Brownian paths are continuous). -/
noncomputable def posLeft {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (Λ : ℝ≥0 → ℝ≥0) (x : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ :=
  x + B t ω - Function.leftLim Λ t

/-- The default time `inf {t ≥ 0 : X^x_t ≤ 0}`, equal to `∞` when the set is empty. -/
noncomputable def tau {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (Λ : ℝ≥0 → ℝ≥0) (x : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : pos B Λ x t ω ≤ 0), (t : ℝ≥0∞)

/-- The candidate initial jump `inf {z > 0 : ∫_0^z g < z}`. -/
noncomputable def initialJump (g : ℝ → ℝ) : ℝ :=
  sInf {z : ℝ | 0 < z ∧ ∫⁻ x in Ioc 0 z, ENNReal.ofReal (g x) < ENNReal.ofReal z}

/-- The physical jump size at a positive time `t`. -/
noncomputable def physicalJump {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (Λ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ :=
  sInf {z : ℝ | 0 < z ∧
    ∫⁻ x in Ioi (0 : ℝ),
      P {ω | (t : ℝ≥0∞) ≤ tau B Λ x ω ∧ posLeft B Λ x t ω ∈ Ioc 0 z} * ENNReal.ofReal (g x)
      < ENNReal.ofReal z}

/-- Physical solutions for the datum `g`. -/
structure IsPhysicalSolution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (g : ℝ → ℝ) (Λ : ℝ≥0 → ℝ≥0) : Prop where
  monotone : Monotone Λ
  rightCts : ∀ t, ContinuousWithinAt Λ (Ici t) t
  loss : ∀ t : ℝ≥0, (Λ t : ℝ≥0∞) =
    ∫⁻ x in Ioi (0 : ℝ), P {ω | tau B Λ x ω ≤ t} * ENNReal.ofReal (g x)
  jump : ∀ t : ℝ≥0, 0 < t → (Λ t : ℝ) - Function.leftLim Λ t = physicalJump P B g Λ t
  initial : (Λ 0 : ℝ) = initialJump g

/-- For every standard Brownian motion and every nonnegative, bounded, Lebesgue measurable, integrable
datum on `(0, ∞)` whose initial jump is zero, there is at most one physical solution. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P →
      ∀ g : ℝ → ℝ,
        (∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x) →
        (∃ C : ℝ, ∀ x ∈ Ioi (0 : ℝ), g x ≤ C) →
        AEMeasurable g (volume.restrict (Ioi (0 : ℝ))) →
        IntegrableOn g (Ioi 0) →
        initialJump g = 0 →
        ∀ Λ₁ Λ₂ : ℝ≥0 → ℝ≥0,
          IsPhysicalSolution P B g Λ₁ → IsPhysicalSolution P B g Λ₂ → Λ₁ = Λ₂ := by
  sorry

end OMA.S_finance_default_contagion_initial_jumps
