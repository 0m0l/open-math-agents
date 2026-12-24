import OMAReductions.R_oeis_a201251_R1

-- Reduction oeis-a201251.R1.H2.R1 of step oeis-a201251.R1.H2
-- Credit: @EN1AK

/-!
# Separate the asymptotic gap estimate from the initial finite search

The second known septuplet starts at `88799`; below it the only start is `5639`.  Thus the gap
estimate has one genuinely asymptotic part and one finite classification part.  No small pair
`p < q` survives the classification, while the large-`q` hypothesis includes the first observed
gap from `5639` to `88799`.
-/

namespace OMA.R_oeis_a201251_R1_H2_R1

open OMA.S_oeis_a201251

/-- The gap estimate whenever the right-hand septuplet starts at `88799` or later. -/
def H1 : Prop :=
  ∀ p q : ℕ, IsSeptStart p → IsSeptStart q → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ IsSeptStart r) → 88799 ≤ q →
    50 * (q - p) < Nat.log 3 q ^ 8

/-- The exhaustive initial search: `5639` is the unique septuplet start below `88799`. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 88799 → IsSeptStart r → r = 5639

theorem main : H1 → H2 → OMA.R_oeis_a201251_R1.H2 := by
  intro h₁ h₂ p q hp hq hpq hconsecutive
  by_cases h : 88799 ≤ q
  · exact h₁ p q hp hq hpq hconsecutive h
  · have hq' := h₂ q (by omega) hq
    have hp' := h₂ p (by omega) hp
    omega

end OMA.R_oeis_a201251_R1_H2_R1
