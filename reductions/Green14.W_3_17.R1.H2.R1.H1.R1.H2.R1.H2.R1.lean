import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H2` along the first branching cells of a complete refutation tree. Each hypothesis is
one subtree, small enough for a single kernel-checked certificate file.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- The slice with `129` red. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 129 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The slice with `129` blue. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c (128 + 6) = false →
    c (150 - 6) = false →
    c 128 = true →
    c 129 = false →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 c hl hr h0 hne hav
  cases e129 : c 129 with
  | true =>
    exact h1 c hl hr h0 e129 hne hav
  | false =>
    exact h2 c hl hr h0 e129 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1
