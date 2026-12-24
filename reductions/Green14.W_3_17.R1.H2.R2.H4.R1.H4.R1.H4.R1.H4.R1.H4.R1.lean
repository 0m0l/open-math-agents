import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-- Blue inward agreement at index one with central index four and cell 128 blue. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    c 128 = false →
    (c (128 + 1) = false ∧ c (150 - 1) = false ∧
        ∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 4) = c (139 + 4) ∧
      (∀ j : ℕ, j < 4 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 4) = true → 4 < 2) ∧
      (c (138 - 4) = false → 4 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 4) = false → 4 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue inward agreement at index one with central index four and cell 128 red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    c 128 = true →
    (c (128 + 1) = false ∧ c (150 - 1) = false ∧
        ∀ j : ℕ, j < 1 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 4) = c (139 + 4) ∧
      (∀ j : ℕ, j < 4 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 4) = true → 4 < 2) ∧
      (c (138 - 4) = false → 4 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 4) = false → 4 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Red inward agreement at index zero with central index three. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (c (128 + 0) = true ∧ c (150 - 0) = true ∧
        ∀ j : ℕ, j < 0 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 3) = c (139 + 3) ∧
      (∀ j : ℕ, j < 3 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 3) = true → 3 < 2) ∧
      (c (138 - 3) = false → 3 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 3) = false → 3 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Remaining inward agreements equipped with the window and folded constraints. -/
def H4 : Prop :=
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
    (b = true → i.val < 3) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c i k b hk hIn hCenter hend hRedEx hBlue4 hBlue3 ha hw hf
  have hi5 : i.val < 5 := i.isLt
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    by_cases hCase1 : k = 1 ∧ i.val = 4
    · have hAt4 := hCenter
      rw [hCase1.2] at hAt4
      cases h128 : c 128 with
      | false => exact h1 c h128 (hCase1.1 ▸ hIn) hAt4 hend ha
      | true => exact h2 c h128 (hCase1.1 ▸ hIn) hAt4 hend ha
    · exact h4 c i k false (by simp [hk]) hIn hCenter hend
        (by simp)
        (fun _ hi4 => by have := hBlue4 rfl hi4; omega)
        hBlue3 ha hw hf
  | true =>
    simp only [↓reduceIte] at hk
    have hNo := hRedEx rfl
    by_cases hCase3 : k = 0 ∧ i.val = 3
    · have hAt3 := hCenter
      rw [hCase3.2] at hAt3
      exact h3 c (hCase3.1 ▸ hIn) hAt3 hend ha
    · exact h4 c i k true (by simp [hk]) hIn hCenter hend
        (fun _ => by omega)
        (by simp) (by simp) ha hw hf

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
