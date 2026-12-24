import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H3` along the first branching cells of a complete refutation tree. Each hypothesis is
one subtree, small enough for a single kernel-checked certificate file.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1

/-- The slice with `129` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = true →
    c (150 - 3) = true →
    c 128 = true →
    c 129 = true →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `157` red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = true →
    c (150 - 3) = true →
    c 128 = true →
    c 129 = false → c 157 = true →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `157` blue, `169` red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = true →
    c (150 - 3) = true →
    c 128 = true →
    c 129 = false → c 157 = false → c 169 = true →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `157` blue, `169` blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 3) = true →
    c (150 - 3) = true →
    c 128 = true →
    c 129 = false → c 157 = false → c 169 = false →
    (∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c hl hr h0 hne hav
  cases e129 : c 129 with
  | true =>
    exact h1 c hl hr h0 e129 hne hav
  | false =>
    cases e157 : c 157 with
    | true =>
      exact h2 c hl hr h0 e129 e157 hne hav
    | false =>
      cases e169 : c 169 with
      | true =>
        exact h3 c hl hr h0 e129 e157 e169 hne hav
      | false =>
        exact h4 c hl hr h0 e129 e157 e169 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H3_R1
