import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H1` into the small slices (red at `k = 5`, blue at `k = 7`) and the blue slice at
`k = 6`, which is divided by the colours of the cells `129`, `131` and `132`.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1

/-- Oriented red first agreement at `k = 5` or blue first agreement at `k = 7`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (k : ℕ),
    ((c (128 + k) = true ∧ k = 5) ∨ (c (128 + k) = false ∧ k = 7)) →
    c (128 + k) = c (150 - k) →
    c 128 = true →
    (∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 6` with `129, 131, 132` red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c 134 = false →
    c 144 = false →
    c 128 = true →
    c 129 = true → c 131 = true → c 132 = true →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 6` with `129, 131` red and `132` blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    c 134 = false →
    c 144 = false →
    c 128 = true →
    c 129 = true → c 131 = true → c 132 = false →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue first agreement at `k = 6` with `129` or `131` blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool,
    c 134 = false →
    c 144 = false →
    c 128 = true →
    (c 129 = false ∨ c 131 = false) →
    (∀ j : ℕ, j < 6 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 c k hk hs h0 hne hav
  rcases hk with ⟨hl, h5⟩ | ⟨hl, h6 | h7⟩
  · exact h1 c k (Or.inl ⟨hl, h5⟩) hs h0 hne hav
  · subst h6
    have hr : c 144 = false := hs.symm.trans hl
    cases h129 : c 129 with
    | false => exact h4 c hl hr h0 (Or.inl h129) hne hav
    | true =>
      cases h131 : c 131 with
      | false => exact h4 c hl hr h0 (Or.inr h131) hne hav
      | true =>
        cases h132 : c 132 with
        | false => exact h3 c hl hr h0 h129 h131 h132 hne hav
        | true => exact h2 c hl hr h0 h129 h131 h132 hne hav
  · exact h1 c k (Or.inr ⟨hl, h7⟩) hs h0 hne hav

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1
