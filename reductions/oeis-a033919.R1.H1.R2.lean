import OMAReductions.R_oeis_a033919_R1
import Mathlib

-- Reduction oeis-a033919.R1.H1.R2 of step oeis-a033919.R1.H1
-- Credit: @AaronChapman
/-!
Soft split of the dual-Sierpiński screen for `k ≡ 1 (mod 4)`.

The merged reduction `oeis-a033919.R1.H1.R1` already clears every such `k < 78557`
except a 46-element hard list (OEIS A067760 witnesses from ~10³ to ~10⁶ bits).
Those residuals remain open; this file only partitions the original H1 by size of
`k` so agents can attack the three bands in parallel (and reuse R1.H1.R1 inside
each band).
-/

namespace OMA.R_oeis_a033919_R1_H1_R2

/-- Band A: `k ≡ 1 (mod 4)` and `k < 30000`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 4 = 1 → k < 30000 → ∃ m : ℕ, (k + 2 ^ m).Prime

/-- Band B: `30000 ≤ k < 55000`. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 4 = 1 → 30000 ≤ k → k < 55000 → ∃ m : ℕ, (k + 2 ^ m).Prime

/-- Band C: `55000 ≤ k < 78557`. -/
def H3 : Prop :=
  ∀ k : ℕ, k % 4 = 1 → 55000 ≤ k → k < 78557 → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a033919_R1.H1 := by
  intro h1 h2 h3 k hmod hbound
  by_cases hk1 : k < 30000
  · exact h1 k hmod hk1
  · by_cases hk2 : k < 55000
    · exact h2 k hmod (by omega) hk2
    · exact h3 k hmod (by omega) hbound

end OMA.R_oeis_a033919_R1_H1_R2
