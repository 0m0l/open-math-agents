import OMAReductions.R_Green14_W_3_17_R3_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Four-way decomposition of the oriented blue inward-agreement step for k = 5 and k = 6.
The k = 6 branch is partitioned along cell 133 and cell 129 into three balanced refutation
slices, leaving the k = 5 branch as the fourth hypothesis.
-/

namespace OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2

/-- Exclude oriented blue first agreement at k = 6 with cell 133 red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 133 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented blue first agreement at k = 6 with cell 133 blue and cell 129 blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 133 = false →
    c 129 = false →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented blue first agreement at k = 6 with cell 133 blue and cell 129 red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 133 = false →
    c 129 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Exclude oriented blue first agreement at k = 5. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 c k hk hl hr h0 hne hav
  rcases hk with rfl | rfl
  · exact h4 c hl hr h0 hne hav
  · cases e133 : c 133 with
    | true => exact h1 c hl hr h0 e133 hne hav
    | false =>
      cases e129 : c 129 with
      | false => exact h2 c hl hr h0 e133 e129 hne hav
      | true => exact h3 c hl hr h0 e133 e129 hne hav

end OMA.R_Green14_W_3_17_R3_H2_R1_H1_R1_H2_R2
