import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H2` by its first red cell (1, 2, 3, 4) and one branching cell per position.
`H4` collects the small slices and the position `4`.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-- First red cell `1`, cell `123` blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c 1 = true → c 0 = false → c 123 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- First red cell `2`, cell `120` blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c 2 = true → c 0 = false → c 1 = false → c 120 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- First red cell `3`, cell `135` blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c 3 = true → c 0 = false → c 1 = false → c 2 = false → c 135 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slices with a red branching cell, and first red cell `4`. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    ((c 1 = true ∧ c 0 = false ∧ c 123 = true) ∨
      (c 2 = true ∧ c 0 = false ∧ c 1 = false ∧ c 120 = true) ∨
      (c 3 = true ∧ c 0 = false ∧ c 1 = false ∧ c 2 = false ∧ c 135 = true) ∨
      (c 4 = true ∧ c 0 = false ∧ c 1 = false ∧ c 2 = false ∧ c 3 = false)) →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 c f hlo hhi hce hend hl hr h0 hne hav
  rcases (show f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 by omega) with rfl | rfl | rfl | rfl
  · cases hp : c 123 with
    | false => exact h1 c hce (hend 0 (by decide)) hp hl hr h0 hne hav
    | true => exact h4 c (Or.inl ⟨hce, (hend 0 (by decide)), hp⟩) hl hr h0 hne hav
  · cases hp : c 120 with
    | false => exact h2 c hce (hend 0 (by decide)) (hend 1 (by decide)) hp hl hr h0 hne hav
    | true => exact h4 c (Or.inr <| Or.inl ⟨hce, (hend 0 (by decide)), (hend 1 (by decide)), hp⟩) hl hr h0 hne hav
  · cases hp : c 135 with
    | false => exact h3 c hce (hend 0 (by decide)) (hend 1 (by decide)) (hend 2 (by decide)) hp hl hr h0 hne hav
    | true => exact h4 c (Or.inr <| Or.inr <| Or.inl ⟨hce, (hend 0 (by decide)), (hend 1 (by decide)), (hend 2 (by decide)), hp⟩) hl hr h0 hne hav
  · exact h4 c (Or.inr <| Or.inr <| Or.inr <| ⟨hce, (hend 0 (by decide)), (hend 1 (by decide)), (hend 2 (by decide)), (hend 3 (by decide))⟩) hl hr h0 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1
