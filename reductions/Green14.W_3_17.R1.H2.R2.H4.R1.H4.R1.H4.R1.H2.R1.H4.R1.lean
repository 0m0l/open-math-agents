import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H4` along the first branching cells of a complete refutation tree of the slice.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1

/-- The slice with `129` blue, `130` blue, `135` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = false → c 135 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` blue, `135` blue, `126` red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = false → c 135 = false → c 126 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` blue, `135` blue, `126` blue, `144` red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = false → c 135 = false → c 126 = false → c 144 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` blue, `135` blue, `126` blue, `144` blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = false → c 135 = false → c 126 = false → c 144 = false →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 e129 e130 hne hav
  cases e135 : c 135 with
  | true =>
    exact h1 c hl hr h0 e129 e130 e135 hne hav
  | false =>
    cases e126 : c 126 with
    | true =>
      exact h2 c hl hr h0 e129 e130 e135 e126 hne hav
    | false =>
      cases e144 : c 144 with
      | true =>
        exact h3 c hl hr h0 e129 e130 e135 e126 e144 hne hav
      | false =>
        exact h4 c hl hr h0 e129 e130 e135 e126 e144 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
