import OMAReductions.R_oeis_a053695_R1

namespace OMA.R_oeis_a053695_R1_H1_R1

open OMA.S_oeis_a053695

/-- Initial record prime gap `a ≤ 1`: `gap 0 = 1` and `gap 1 = 2` force the next record gap to be `2 ≤ 2 * a`. -/
def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 1 → (∃ k, IsRecord k ∧ gap k = a) → (∃ k, IsRecord k ∧ gap k = b) → a < b →
    (∀ c : ℕ, (∃ k, IsRecord k ∧ gap k = c) → a < c → c < b → False) → b ≤ 2 * a

/-- Remaining record prime gaps `2 ≤ a`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → (∃ k, IsRecord k ∧ gap k = a) → (∃ k, IsRecord k ∧ gap k = b) → a < b →
    (∀ c : ℕ, (∃ k, IsRecord k ∧ gap k = c) → a < c → c < b → False) → b ≤ 2 * a

theorem main : H1 → H2 → OMA.R_oeis_a053695_R1.H1 := by
  intro h1 h2 a b ha hb hab hmid
  by_cases hle : a ≤ 1
  · exact h1 a b hle ha hb hab hmid
  · exact h2 a b (by omega) ha hb hab hmid

end OMA.R_oeis_a053695_R1_H1_R1
