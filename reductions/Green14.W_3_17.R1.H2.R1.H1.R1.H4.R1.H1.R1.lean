import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H1` by its last red cell (277, 276, 275, 274) and one branching cell per position.
`H4` collects the small slices and the position `274`.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1

/-- Last red cell `277`, cell `141` blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c 277 = true → c 278 = false → c 141 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Last red cell `276`, cell `120` blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c 276 = true → c 277 = false → c 278 = false → c 120 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Last red cell `275`, cell `141` blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c 275 = true → c 276 = false → c 277 = false → c 278 = false → c 141 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slices with a red branching cell, and last red cell `274`. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    ((c 277 = true ∧ c 278 = false ∧ c 141 = true) ∨
      (c 276 = true ∧ c 277 = false ∧ c 278 = false ∧ c 120 = true) ∨
      (c 275 = true ∧ c 276 = false ∧ c 277 = false ∧ c 278 = false ∧ c 141 = true) ∨
      (c 274 = true ∧ c 275 = false ∧ c 276 = false ∧ c 277 = false ∧ c 278 = false)) →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c e hlo hhi hce hend hl hr h0 hne hav
  rcases (show e = 277 ∨ e = 276 ∨ e = 275 ∨ e = 274 by omega) with rfl | rfl | rfl | rfl
  · cases hp : c 141 with
    | false => exact h1 c hce (hend 278 (by decide) (by decide)) hp hl hr h0 hne hav
    | true => exact h4 c (Or.inl ⟨hce, (hend 278 (by decide) (by decide)), hp⟩) hl hr h0 hne hav
  · cases hp : c 120 with
    | false => exact h2 c hce (hend 277 (by decide) (by decide)) (hend 278 (by decide) (by decide)) hp hl hr h0 hne hav
    | true => exact h4 c (Or.inr <| Or.inl ⟨hce, (hend 277 (by decide) (by decide)), (hend 278 (by decide) (by decide)), hp⟩) hl hr h0 hne hav
  · cases hp : c 141 with
    | false => exact h3 c hce (hend 276 (by decide) (by decide)) (hend 277 (by decide) (by decide)) (hend 278 (by decide) (by decide)) hp hl hr h0 hne hav
    | true => exact h4 c (Or.inr <| Or.inr <| Or.inl ⟨hce, (hend 276 (by decide) (by decide)), (hend 277 (by decide) (by decide)), (hend 278 (by decide) (by decide)), hp⟩) hl hr h0 hne hav
  · exact h4 c (Or.inr <| Or.inr <| Or.inr <| ⟨hce, (hend 275 (by decide) (by decide)), (hend 276 (by decide) (by decide)), (hend 277 (by decide) (by decide)), (hend 278 (by decide) (by decide))⟩) hl hr h0 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1
