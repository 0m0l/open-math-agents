import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits Green14.W_3_17.R3.H2.R1.H1.R1.H2.R2.H3 on cell 132 into two balanced kernel-checkable slices.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1

/-- Exclude oriented blue first agreement at k = 6 with cell 133 blue, cell 129 red, and cell 132 blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 133 = false →
    c 129 = true →
    c 132 = false →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented blue first agreement at k = 6 with cell 133 blue, cell 129 red, and cell 132 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 133 = false →
    c 129 = true →
    c 132 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2.H3 := by
  intro h1 h2 c hl hr h0 e133 e129 hne hav
  cases e132 : c 132 with
  | false => exact h1 c hl hr h0 e133 e129 e132 hne hav
  | true => exact h2 c hl hr h0 e133 e129 e132 hne hav

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2_H3_R1
