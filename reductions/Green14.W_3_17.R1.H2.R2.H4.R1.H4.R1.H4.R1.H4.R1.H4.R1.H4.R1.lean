import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Red inward agreement at index one with central index two. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (c (128 + 1) = true ∧ c (150 - 1) = true ∧
        ∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red inward agreement at index zero with central index two. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 2) = c (139 + 2) ∧
      (∀ j : ℕ, j < 2 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 2) = true → 2 < 2) ∧
      (c (138 - 2) = false → 2 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 2) = false → 2 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Remaining inward agreements: red ones now need central index below two. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (i : Fin 5) (k : ℕ) (b : Bool),
    (if b then k < 2 else k < 4) →
    (c (128 + k) = b ∧ c (150 - k) = b ∧
        ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i.val) = c (139 + i.val) ∧
      (∀ j : ℕ, j < i.val → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i.val) = true → i.val < 2) ∧
      (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) ∧
      (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (b = true → i.val < 2) →
    (b = false → i.val = 4 → k < 1) →
    (b = false → i.val = 3 → k < 3) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    (∀ (b : Bool) (o : ℕ), o + 257 ≤ 279 →
        ∃ a d : ℕ, 0 < d ∧ 2 * a + (if b then 2 else 16) * d < 257 ∧
          ∀ t : ℕ, t ≤ (if b then 2 else 16) →
            c (o + (a + t * d)) = b ∨ c (o + (256 - (a + t * d))) = b) →
    (∀ n h o : ℕ, ((n = 257 ∧ h = 129) ∨ (n = 280 ∧ h = 140)) → o + h ≤ 279 →
        ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a < h ∧ h ≤ a + (if b then 2 else 16) * d ∧
          a + (if b then 2 else 16) * d < n ∧
          ∀ t : ℕ, t ≤ (if b then 2 else 16) →
            c (o + min (a + t * d) (n - 1 - (a + t * d))) = b) →
    False

theorem main : H1 → H2 → H3 →
    OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 c i k b hk hIn hCenter hend hRedEx hBlue4 hBlue3 ha hw hf
  cases b with
  | false =>
    exact h3 c i k false hk hIn hCenter hend (by simp) hBlue4 hBlue3 ha hw hf
  | true =>
    have hNo := hRedEx rfl
    by_cases hTwo : i.val = 2
    · have hAt2 := hCenter
      rw [hTwo] at hAt2
      simp only [↓reduceIte] at hk
      by_cases hk1 : k = 1
      · exact h1 c (hk1 ▸ hIn) hAt2 hend ha
      · have hk0 : k = 0 := by omega
        exact h2 c (hk0 ▸ hIn) hAt2 hend ha
    · exact h3 c i k true hk hIn hCenter hend (fun _ => by omega) hBlue4 hBlue3 ha hw hf

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
