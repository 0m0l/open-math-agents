import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H1` along the first branching cells of a complete refutation tree. Each hypothesis is
one subtree, small enough for a single kernel-checked certificate file.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1

/-- The slice with `129` red, `131` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    c 129 = true → c 131 = true →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` red, `131` blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    c 129 = true → c 131 = false →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    c 129 = false → c 130 = true →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 5) = false →
    c (150 - 5) = false →
    c 128 = true →
    c 129 = false → c 130 = false →
    (∀ j : ℕ, j < 5 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c hl hr h0 hne hav
  cases e129 : c 129 with
  | true =>
    cases e131 : c 131 with
    | true =>
      exact h1 c hl hr h0 e129 e131 hne hav
    | false =>
      exact h2 c hl hr h0 e129 e131 hne hav
  | false =>
    cases e130 : c 130 with
    | true =>
      exact h3 c hl hr h0 e129 e130 hne hav
    | false =>
      exact h4 c hl hr h0 e129 e130 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1
