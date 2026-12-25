import OMAReductions.R_OeisA228425_conjecture_4_R1

/-!
Split tail 5 < m at m = 305.
-/

namespace OMA.R_OeisA228425_conjecture_4_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 5 < m → m ≤ 305 → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

def H2 : Prop :=
  ∀ m : ℕ, 305 < m → m ≡ 4 [MOD 6] →
    ∀ᶠ (n : ℕ) in Filter.atTop, ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      Nat.Prime (Nat.polygonalNumber 5 x + Nat.polygonalNumber m y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_4_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 305
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA228425_conjecture_4_R1_H2_R1
