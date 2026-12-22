import Mathlib

namespace OMA.S_mo_492900

private noncomputable def normalTail (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1 (Set.Ioi z)).toReal

/-- MathOverflow 492900. The inverse values in the functional equation
are specified by their preimages under `g` and `x ↦ x - g x`. -/
theorem main :
    ∃ g : ℝ → ℝ,
      ContinuousOn g (Set.Ioi 0) ∧ StrictAntiOn g (Set.Ioi 0) ∧
      Set.BijOn g (Set.Ioi 0) (Set.Ioi 0) ∧
      ∀ t u v w : ℝ, 0 < t → 0 < u → 0 < v → 0 < w →
        g u = t → v - g v = -t → w - g w = t →
          normalTail u = normalTail v - normalTail w := by
  sorry

end OMA.S_mo_492900
