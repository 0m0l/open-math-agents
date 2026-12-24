import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H4` along the first branching cells of a complete refutation tree of the slice.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1

/-- The slice with `129` red, `131` red, `162` blue, `142` blue, `126` blue, `122` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = true → c 162 = false → c 142 = false → c 126 = false → c 122 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` red, `131` red, `162` blue, `142` blue, `126` blue, `122` blue, `118` red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = true → c 162 = false → c 142 = false → c 126 = false → c 122 = false → c 118 = true →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` red, `131` red, `162` blue, `142` blue, `126` blue, `122` blue, `118` blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 4) = false →
    c (150 - 4) = false →
    c 128 = true →
    c 129 = true → c 131 = true → c 162 = false → c 142 = false → c 126 = false → c 122 = false → c 118 = false →
    (∀ j : ℕ, j < 4 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 c hl hr h0 e129 e131 e162 e142 e126 hne hav
  cases e122 : c 122 with
  | true =>
    exact h1 c hl hr h0 e129 e131 e162 e142 e126 e122 hne hav
  | false =>
    cases e118 : c 118 with
    | true =>
      exact h2 c hl hr h0 e129 e131 e162 e142 e126 e122 e118 hne hav
    | false =>
      exact h3 c hl hr h0 e129 e131 e162 e142 e126 e122 e118 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
