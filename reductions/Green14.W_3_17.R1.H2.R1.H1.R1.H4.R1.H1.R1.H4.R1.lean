import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H1.R1.H4`: `H1` is the last red cell `274` with cell `120` blue, and `H2` collects the four small slices.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1

/-- Last red cell `274`, cell `120` blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c 274 = true → c 275 = false → c 276 = false → c 277 = false → c 278 = false → c 120 = false →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The four slices with a red branching cell. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    ((c 277 = true ∧ c 278 = false ∧ c 141 = true) ∨
      (c 276 = true ∧ c 277 = false ∧ c 278 = false ∧ c 120 = true) ∨
      (c 275 = true ∧ c 276 = false ∧ c 277 = false ∧ c 278 = false ∧ c 141 = true) ∨
      (c 274 = true ∧ c 275 = false ∧ c 276 = false ∧ c 277 = false ∧ c 278 = false ∧ c 120 = true)) →
    c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 c he hl hr h0 hne hav
  rcases he with he | he | he | ⟨e0, e1, e2, e3, e4⟩
  · exact h2 c (Or.inl he) hl hr h0 hne hav
  · exact h2 c (Or.inr <| Or.inl he) hl hr h0 hne hav
  · exact h2 c (Or.inr <| Or.inr <| Or.inl he) hl hr h0 hne hav
  · cases hp : c 120 with
    | false => exact h1 c e0 e1 e2 e3 e4 hp hl hr h0 hne hav
    | true => exact h2 c (Or.inr <| Or.inr <| Or.inr <| ⟨e0, e1, e2, e3, e4, hp⟩) hl hr h0 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
