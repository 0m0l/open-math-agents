import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split of the central words of the parent statement into 4 groups. -/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1

/-- No avoiding board with two red endpoints has its first central agreement (distance, earlier word,
colour) in this list. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(2, 1, false), (2, 3, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- No avoiding board with two red endpoints has its first central agreement (distance, earlier word,
colour) in this list. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(1, 1, false)] : List (ℕ × ℕ × Bool)),
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- No avoiding board with two red endpoints has its first central agreement (distance, earlier word,
colour) in this list. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(0, 0, true)] : List (ℕ × ℕ × Bool)),
      (p.1 = 0 → c 1 = true → c 236 = true) →
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

/-- No avoiding board with two red endpoints has its first central agreement (distance, earlier word,
colour) in this list. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 0 = true → c 237 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    ∀ p ∈ ([(0, 0, false)] : List (ℕ × ℕ × Bool)),
      (p.1 = 0 → c 1 = true → c 236 = true) →
      c (110 + p.1) = p.2.2 → c (127 - p.1) = p.2.2 →
      (∀ j < p.1, c (110 + j) = p.2.1.testBit j ∧ c (127 - j) = !(p.2.1.testBit j)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c c0 c1 hr hb p hm he hl hrt hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp
  · exact h1 c c0 c1 hr hb _ (by decide) hl hrt hp
  · exact h2 c c0 c1 hr hb _ (by decide) hl hrt hp
  · exact h3 c c0 c1 hr hb _ (by decide) he hl hrt hp
  · exact h4 c c0 c1 hr hb _ (by decide) he hl hrt hp

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1
