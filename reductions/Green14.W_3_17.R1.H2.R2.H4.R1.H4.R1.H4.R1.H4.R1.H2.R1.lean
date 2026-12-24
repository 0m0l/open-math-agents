import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split by central index. At index three, use the colors of cells 128 and 130. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-- Central index four. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (c (128 + 3) = false ∧ c (150 - 3) = false ∧
        ∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 4) = c (139 + 4) ∧
      (∀ j : ℕ, j < 4 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 4) = true → 4 < 2) ∧
      (c (138 - 4) = false → 4 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 4) = false → 4 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Central index three with blue cells at 128 and 130. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c 128 = false →
    c 130 = false →
    (c (128 + 3) = false ∧ c (150 - 3) = false ∧
        ∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 3) = c (139 + 3) ∧
      (∀ j : ℕ, j < 3 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 3) = true → 3 < 2) ∧
      (c (138 - 3) = false → 3 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 3) = false → 3 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Central index three with cell 128 blue and cell 130 red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c 128 = false →
    c 130 = true →
    (c (128 + 3) = false ∧ c (150 - 3) = false ∧
        ∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 3) = c (139 + 3) ∧
      (∀ j : ℕ, j < 3 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 3) = true → 3 < 2) ∧
      (c (138 - 3) = false → 3 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 3) = false → 3 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Central index three with a red cell at 128. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c 128 = true →
    (c (128 + 3) = false ∧ c (150 - 3) = false ∧
        ∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 3) = c (139 + 3) ∧
      (∀ j : ℕ, j < 3 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 3) = true → 3 < 2) ∧
      (c (138 - 3) = false → 3 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 3) = false → 3 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c i hi hIn hCenter hEnd hAvoid
  rcases hi with rfl | rfl
  · cases e128 : c 128 with
    | false =>
      cases e130 : c 130 with
      | false => exact h2 c e128 e130 hIn hCenter hEnd hAvoid
      | true => exact h3 c e128 e130 hIn hCenter hEnd hAvoid
    | true => exact h4 c e128 hIn hCenter hEnd hAvoid
  · exact h1 c hIn hCenter hEnd hAvoid

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
