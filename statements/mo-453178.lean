import Mathlib

namespace OMA.S_mo_453178

def IsRealAlgebraic (G : Subgroup ℝˣ) : Prop :=
  ∃ p : Polynomial ℝ, ∀ x : ℝˣ, x ∈ G ↔ p.eval (x : ℝ) = 0

theorem main : ∀ G : Subgroup ℝˣ,
    (∃ H : Subgroup ℝˣ, IsRealAlgebraic H ∧ H ≤ G ∧
      CompactSpace (G ⧸ H.subgroupOf G)) →
    IsRealAlgebraic G := by
  sorry

end OMA.S_mo_453178
