import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the central words of the parent statement into 3 groups. -/

namespace OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1

/-- No avoiding board has its first central agreement (distance, earlier word,
colour) in this list. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(4, 9, false), (4, 13, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- No avoiding board has its first central agreement (distance, earlier word,
colour) in this list. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(4, 3, false), (4, 5, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- No avoiding board has its first central agreement (distance, earlier word,
colour) in this list. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(4, 11, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 c hr hb p hm hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact h2 c hr hb _ (by decide) hl hrt hp
  · exact h2 c hr hb _ (by decide) hl hrt hp
  · exact h1 c hr hb _ (by decide) hl hrt hp
  · exact h3 c hr hb _ (by decide) hl hrt hp
  · exact h1 c hr hb _ (by decide) hl hrt hp

end OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H1_R1
