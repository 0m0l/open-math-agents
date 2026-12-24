import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1

/-- Red inward agreement with central index four, or with indices three and one. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (i k : ℕ), ((i = 4 ∧ k < 2) ∨ (i = 3 ∧ k = 1)) →
    (c (128 + k) = true ∧ c (150 - k) = true ∧
        ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i) = c (139 + i) ∧
      (∀ j : ℕ, j < i → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i) = true → i < 2) ∧
      (c (138 - i) = false → i = 3 → c 138 ≠ c 136) ∧
      (c (138 - i) = false → i = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue inward agreement at index three with central index three or four. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), (i = 3 ∨ i = 4) →
    (c (128 + 3) = false ∧ c (150 - 3) = false ∧
        ∀ j : ℕ, j < 3 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - i) = c (139 + i) ∧
      (∀ j : ℕ, j < i → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i) = true → i < 2) ∧
      (c (138 - i) = false → i = 3 → c 138 ≠ c 136) ∧
      (c (138 - i) = false → i = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Blue inward agreement at index two with central index four. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (c (128 + 2) = false ∧ c (150 - 2) = false ∧
        ∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (c (138 - 4) = c (139 + 4) ∧
      (∀ j : ℕ, j < 4 → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - 4) = true → 4 < 2) ∧
      (c (138 - 4) = false → 4 = 3 → c 138 ≠ c 136) ∧
      (c (138 - 4) = false → 4 = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) →
    c 278 = false →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
        ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The other inward agreements, with the window constraints. -/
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
    (b = true → ¬ ((i.val = 4 ∧ k < 2) ∨ (i.val = 3 ∧ k = 1))) →
    (b = false → i.val = 4 → k < 2) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c i k hk hs he hend hc hce hr hc3 hc4 ha hw hf
  have hCenter : (c (138 - i.val) = c (139 + i.val) ∧
      (∀ j : ℕ, j < i.val → c (138 - j) ≠ c (139 + j)) ∧
      (c (138 - i.val) = true → i.val < 2) ∧
      (c (138 - i.val) = false → i.val = 3 → c 138 ≠ c 136) ∧
      (c (138 - i.val) = false → i.val = 4 → c 138 = c 137 ∧ c 136 = c 135 ∧ c 138 ≠ c 136)) :=
    ⟨hc, hce, hr, hc3, hc4⟩
  rcases hk with ⟨hl, hk⟩ | ⟨hl, hk⟩
  · have hIn : (c (128 + k) = true ∧ c (150 - k) = true ∧
        ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) := ⟨hl, hs.symm.trans hl, he⟩
    by_cases hSlice : (i.val = 4 ∧ k < 2) ∨ (i.val = 3 ∧ k = 1)
    · exact h1 c i.val k hSlice hIn hCenter hend ha
    · exact h4 c i k true hk hIn hCenter hend (fun _ => hSlice) (by simp) (by simp) ha hw hf
  · have hIn : (c (128 + k) = false ∧ c (150 - k) = false ∧
        ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) := ⟨hl, hs.symm.trans hl, he⟩
    by_cases hThree : k = 3 ∧ (i.val = 3 ∨ i.val = 4)
    · exact h2 c i.val hThree.2 (hThree.1 ▸ hIn) hCenter hend ha
    by_cases hTwo : k = 2 ∧ i.val = 4
    · have hAtFour := hCenter
      rw [hTwo.2] at hAtFour
      exact h3 c (hTwo.1 ▸ hIn) hAtFour hend ha
    exact h4 c i k false hk hIn hCenter hend (by simp)
      (fun _ h => by omega) (fun _ h => by omega) ha hw hf

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
