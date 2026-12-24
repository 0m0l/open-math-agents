import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-- Cell 137 blue and cell 178 red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 137 = false → c 178 = true →
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Cell 137 blue, cell 178 blue and cell 100 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 137 = false → c 178 = false → c 100 = true →
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Cell 137 blue, cell 178 blue and cell 100 blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 137 = false → c 178 = false → c 100 = false →
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Cell 137 red. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 137 = true →
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c hIn hC he ha
  cases e137 : c 137 with
  | true => exact h4 c e137 hIn hC he ha
  | false =>
    cases e178 : c 178 with
    | true => exact h1 c e137 e178 hIn hC he ha
    | false =>
      cases e100 : c 100 with
      | true => exact h2 c e137 e178 e100 hIn hC he ha
      | false => exact h3 c e137 e178 e100 hIn hC he ha

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
