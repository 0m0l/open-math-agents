import OMAReductions.R_mse_3198101_R2

namespace OMA.R_mse_3198101_R2_H2_R1

open OMA.S_mse_3198101 (IsPalindrome10)

/-- Diagonal pairs `p.1 = p.2` (square palindromic products). -/
def H1 : Prop :=
  {p : ℕ × ℕ |
    p.1 = p.2 ∧
    p.1.Prime ∧ p.2.Prime ∧ IsPalindrome10 p.1 ∧ IsPalindrome10 p.2 ∧
    1 ∉ Nat.digits 10 p.1 ∧ 1 ∉ Nat.digits 10 p.2 ∧ IsPalindrome10 (p.1 * p.2) ∧
    Odd (Nat.digits 10 p.1).length ∧ Odd (Nat.digits 10 p.2).length ∧
    Odd (Nat.digits 10 (p.1 * p.2)).length}.Finite

/-- Off-diagonal pairs `p.1 ≠ p.2` (distinct primes). -/
def H2 : Prop :=
  {p : ℕ × ℕ |
    p.1 ≠ p.2 ∧
    p.1.Prime ∧ p.2.Prime ∧ IsPalindrome10 p.1 ∧ IsPalindrome10 p.2 ∧
    1 ∉ Nat.digits 10 p.1 ∧ 1 ∉ Nat.digits 10 p.2 ∧ IsPalindrome10 (p.1 * p.2) ∧
    Odd (Nat.digits 10 p.1).length ∧ Odd (Nat.digits 10 p.2).length ∧
    Odd (Nat.digits 10 (p.1 * p.2)).length}.Finite

theorem main : H1 → H2 → OMA.R_mse_3198101_R2.H2 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  intro p hp
  by_cases heq : p.1 = p.2
  · exact Or.inl ⟨heq, hp⟩
  · exact Or.inr ⟨heq, hp⟩

end OMA.R_mse_3198101_R2_H2_R1
