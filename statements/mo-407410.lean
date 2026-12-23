import Mathlib

namespace OMA.S_mo_407410

theorem main :
    ∀ (v : ℂ → ℂ) (K : Set ℂ),
      IsCompact K →
      DifferentiableOn ℂ v (Metric.ball 0 1 \ {0}) →
      Set.MapsTo v (Metric.ball 0 1 \ {0}) K →
      ∃ w : ℂ → ℂ, DifferentiableOn ℂ w (Metric.ball 0 1) ∧
        Set.EqOn w v (Metric.ball 0 1 \ {0}) := by
  sorry

end OMA.S_mo_407410
