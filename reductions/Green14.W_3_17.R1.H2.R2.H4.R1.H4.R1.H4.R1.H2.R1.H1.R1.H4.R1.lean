import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H4` along the first branching cells of a complete refutation tree of the slice.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1

/-- The slice with `129` red, `131` blue, `154` blue, `122` blue, `142` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = false → c 154 = false → c 122 = false → c 142 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` red, `131` blue, `154` blue, `122` blue, `142` blue, `134` red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = false → c 154 = false → c 122 = false → c 142 = false → c 134 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` red, `131` blue, `154` blue, `122` blue, `142` blue, `134` blue, `158` red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = false → c 154 = false → c 122 = false → c 142 = false → c 134 = false → c 158 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` red, `131` blue, `154` blue, `122` blue, `142` blue, `134` blue, `158` blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = false → c 154 = false → c 122 = false → c 142 = false → c 134 = false → c 158 = false →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 c hl hr h0 e129 e131 e154 e122 hne hav
  cases e142 : c 142 with
  | true =>
    exact h1 c hl hr h0 e129 e131 e154 e122 e142 hne hav
  | false =>
    cases e134 : c 134 with
    | true =>
      exact h2 c hl hr h0 e129 e131 e154 e122 e142 e134 hne hav
    | false =>
      cases e158 : c 158 with
      | true =>
        exact h3 c hl hr h0 e129 e131 e154 e122 e142 e134 e158 hne hav
      | false =>
        exact h4 c hl hr h0 e129 e131 e154 e122 e142 e134 e158 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
