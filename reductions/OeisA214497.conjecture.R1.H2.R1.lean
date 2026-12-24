import OMAReductions.R_OeisA214497_conjecture_R1

-- Reduction OeisA214497.conjecture.R1.H2.R1 of step OeisA214497.conjecture.R1.H2
-- Credit: @csjune

namespace OMA.R_OeisA214497_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 11 < n → n ≤ 1152 → (OeisA214497.a n).isSome

def H2 : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ 3 ^ n →
    Nat.Prime (m * 2 ^ n - 1) → Nat.Prime (m * 2 ^ n + 1) →
    (OeisA214497.a n).isSome

def H3 : Prop :=
  ∀ n : ℕ, 1152 < n →
    ∃ m : ℕ, 0 < m ∧ m ≤ 3 ^ n ∧ Nat.Prime (m * 2 ^ n - 1) ∧ Nat.Prime (m * 2 ^ n + 1)

theorem main : H1 → H2 → H3 → OMA.R_OeisA214497_conjecture_R1.H2 := by
  intro h1 h2 h3 n hn11
  rcases le_or_gt n 1152 with hle | hgt
  · exact h1 n hn11 hle
  · obtain ⟨m, hm0, hm3, hp1, hp2⟩ := h3 n hgt
    exact h2 n m hm0 hm3 hp1 hp2

end OMA.R_OeisA214497_conjecture_R1_H2_R1
