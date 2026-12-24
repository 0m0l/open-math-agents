import OMAReductions.R_mse_3286093_R3

namespace OMA.R_mse_3286093_R3_H2_R1

open OMA.S_mse_3286093 (L)

/-- Diagonal case (`a = b`): `2 * a ^ a = m ^ n + n ^ m`. -/
def H1 : Prop :=
  ∀ a m n : ℕ, 2 ≤ a → 2 ≤ m → 2 ≤ n →
    2 ^ 30 ≤ L a a → L a a = L m n → a = m ∧ a = n

/-- Off-diagonal case (`a ≠ b`). -/
def H2 : Prop :=
  ∀ a b m n : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ m → 2 ≤ n → a ≠ b →
    2 ^ 30 ≤ L a b → L a b = L m n → (a = m ∧ b = n) ∨ (a = n ∧ b = m)

theorem main : H1 → H2 → OMA.R_mse_3286093_R3.H2 := by
  intro h1 h2 a b m n ha hb hm hn hs he
  by_cases hab : a = b
  · subst hab
    exact Or.inl (h1 a m n ha hm hn hs he)
  · exact h2 a b m n ha hb hm hn hab hs he

end OMA.R_mse_3286093_R3_H2_R1
