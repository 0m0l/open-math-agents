import Mathlib

namespace OMA.S_mo_232921

open MeasureTheory Set

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (U : ℝ → Ω → ℝ) (K : Ω → ℝ) (a ε m x : ℝ),
      0 ≤ x →
      μ {ω | U (K ω) ω < x * Real.sqrt (K ω)} ≤
        μ {ω | K ω ∉ Ioo ((1 - ε) * a) ((1 + ε) * a)} +
        μ {ω | U a ω < x * Real.sqrt ((1 + ε) * a) + m * Real.sqrt (ε * a)} +
        μ {ω | ∃ s ∈ Ioo ((1 - ε) * a) ((1 + ε) * a),
          |U s ω - U a ω| > m * Real.sqrt (ε * a)} := by
  sorry

end OMA.S_mo_232921
