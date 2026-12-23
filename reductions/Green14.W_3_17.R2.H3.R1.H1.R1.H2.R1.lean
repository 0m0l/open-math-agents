import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R2.H3.R1.H1.R1.H2` into the two blue first agreement indices `k = 5` and `k = 6`. Each has its own
complete refutation tree.
-/

namespace OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1

/-- Exclude oriented blue first agreement at the inward pair `k = 5` (`(133, 145)`). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented blue first agreement at the inward pair `k = 6` (`(134, 144)`). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 c k hk hl hr h0 hne hav
  rcases hk with rfl | rfl
  · exact h1 c hl hr h0 hne hav
  · exact h2 c hl hr h0 hne hav

end OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1
