import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1

/-!
Split tail 20000 < n at n = 21000.
-/

namespace OMA.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 21000 → ∃ k : ℕ, 0 < k ∧ (k - 3) ^ 2 < 9 * n ∧ (Nat.primeCounting (k * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 21000 < n → ∃ k : ℕ, 0 < k ∧ (k - 3) ^ 2 < 9 * n ∧ (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → OMA.R_OeisA237578_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 21000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA237578_conjecture_3_R1_H2_R1_H2_R1
