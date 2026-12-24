import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H2` along the first branching cells of a complete refutation tree of the slice.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

/-- The slice with `129` blue, `130` red, `131` red, `141` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = true → c 131 = true → c 141 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` red, `131` red, `141` blue, `144` red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = true → c 131 = true → c 141 = false → c 144 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` red, `131` red, `141` blue, `144` blue, `156` red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = true → c 131 = true → c 141 = false → c 144 = false → c 156 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue, `130` red, `131` red, `141` blue, `144` blue, `156` blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = false → c 130 = true → c 131 = true → c 141 = false → c 144 = false → c 156 = false →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c hl hr h0 e129 e130 e131 hne hav
  cases e141 : c 141 with
  | true =>
    exact h1 c hl hr h0 e129 e130 e131 e141 hne hav
  | false =>
    cases e144 : c 144 with
    | true =>
      exact h2 c hl hr h0 e129 e130 e131 e141 e144 hne hav
    | false =>
      cases e156 : c 156 with
      | true =>
        exact h3 c hl hr h0 e129 e130 e131 e141 e144 e156 hne hav
      | false =>
        exact h4 c hl hr h0 e129 e130 e131 e141 e144 e156 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
