import Mathlib

/-!
Source: https://mathoverflow.net/questions/391838/decay-rate-of-transition-density-of-a-sde-system

Scope: the question whether the transition density has a global heat-kernel-type
Gaussian upper bound with zero drift as its reference. The initial point is the
origin. A global centered Gaussian upper bound is expressed by domination of
the joint law by a fixed multiple of a product of centered Gaussian measures
with variance proportional to time. These two formulations agree by the Gaussian
density formula. The constants must be uniform for all positive times.

The drift (1+y²)^(-1/4) is smooth and has power decay of order 1/2. Joint
measurability is required for the Brownian versions used in the time integral.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_391838

noncomputable def drift (y : ℝ) : ℝ := (Real.sqrt (Real.sqrt (1 + y ^ 2)))⁻¹

noncomputable def horizontal {Ω : Type*} (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  W₁ t ω + ∫ s in Set.Icc (0 : ℝ) (t : ℝ), drift (W₂ s.toNNReal ω)

noncomputable def solutionAt {Ω : Type*} (W₁ W₂ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ × ℝ := (horizontal W₁ W₂ t ω, W₂ t ω)

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W₁ W₂ : ℝ≥0 → Ω → ℝ),
      IsBrownianReal W₁ P → IsBrownianReal W₂ P →
      Measurable (Function.uncurry W₁) → Measurable (Function.uncurry W₂) →
      IndepFun (fun ω t => W₁ t ω) (fun ω t => W₂ t ω) P →
      ¬ ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧ ∀ t : ℝ≥0, 0 < t →
        P.map (solutionAt W₁ W₂ t) ≤
          (C : ℝ≥0∞) • (gaussianReal 0 (D * t)).prod (gaussianReal 0 (D * t)) := by
  sorry

end OMA.S_mo_391838
