import Mathlib

namespace OMA.S_mo_321526

theorem main :
    ∀ (a b p : ℝ), 0 < a → a < b → 1 < p →
    ∀ (u u' : ℝ → ℝ),
      (∀ x ∈ Set.Icc a b, HasDerivAt u (u' x) x) →
      ContinuousOn u' (Set.Icc a b) →
      u a = 0 → u b = 0 →
      ∫ t in a..b, |u t| ^ (p + 1) ≤
        (b - a) * (Real.sqrt (b - a) / 2) ^ (p + 1) *
          (∫ t in a..b, |u' t| ^ 2) ^ ((p + 1) / 2) := by
  sorry

end OMA.S_mo_321526
