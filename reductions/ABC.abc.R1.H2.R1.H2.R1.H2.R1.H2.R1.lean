import OMAReductions.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1

/-!
Split tail 1 ≤ m at m = 10.
-/

namespace OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 10 → m ≠ 1 → ∃ B : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) → (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → m ≠ 1 → ∃ B : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → B < ABC.radical (a * b * (a + b)) → (2 * (a ^ 2 + a * b + b ^ 2)) ^ m ≤ (ABC.radical (a * b * (a + b))) ^ (2 * m + 2)

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm hne
  by_cases hle : m ≤ 10
  · exact h1 m hm hle hne
  · exact h2 m (by omega) hne

end OMA.R_ABC_abc_R1_H2_R1_H2_R1_H2_R1_H2_R1
