import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace OMA.S_mo_328550

/-- The least eigenvalue of the integrated Gram matrix, expressed
as the infimum of its Rayleigh quotient over unit vectors. -/
noncomputable def leastGramEigenvalue {Ω : Type*}
    (n : ℕ) (W : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  sInf { r | ∃ x : Fin (n + 1) → ℝ, (∑ i, x i ^ 2) = 1 ∧
    r = ∫ t in (0 : ℝ)..1, (∑ i, x i * W i.val t.toNNReal ω) ^ 2 }

/-- Does the least eigenvalue of the Brownian Gram matrix in growing
dimension admit a polynomial lower bound in probability, in the sense
that multiplying by a suitable positive power of the dimension yields
divergence to infinity in probability?
Source: https://mathoverflow.net/questions/328550 -/
theorem main :
    ∃ a : ℝ, 0 < a ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : ℕ → ℝ≥0 → Ω → ℝ),
        (∀ i, IsBrownianReal (W i) P) →
        iIndepFun (fun i ω t => W i t ω) P →
        ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ =>
            (P {ω | ε < ((n + 1 : ℕ) : ℝ) ^ a * leastGramEigenvalue n W ω}).toReal)
            atTop (𝓝 1) := by
  sorry

end OMA.S_mo_328550
