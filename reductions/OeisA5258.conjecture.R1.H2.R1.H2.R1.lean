import OMAReductions.R_OeisA5258_conjecture_R1_H2_R1

/-!
Split tail 1 ≤ n at n = 301.
-/

namespace OMA.R_OeisA5258_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → ¬ (n + 1).Prime →
    (¬ ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ n = p ^ r ∧
      (p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1)) →
    Irreducible (OeisA5258.aperyPoly n)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ¬ (n + 1).Prime →
    (¬ ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ n = p ^ r ∧
      (p = 2 ∨ ¬ Nat.ModEq (p ^ 2) (2 ^ (p - 1)) 1)) →
    Irreducible (OeisA5258.aperyPoly n)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA5258_conjecture_R1_H2_R1_H2_R1
