import OMAReductions.R_OeisA228425_conjecture_2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_OeisA228425_conjecture_2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k = 3 ∨ k = 39 ∨ k = 99) →
    ∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k = 3 ∨ k = 39 ∨ k = 99) →
    ∀ n : ℕ, 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA228425_conjecture_2_R1_H2_R1
