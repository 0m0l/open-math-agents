import OMAReductions.R_oeis_a238570_R1

/-!
Split tail 60 < n at n = 360.
-/

namespace OMA.R_oeis_a238570_R1_H2_R1

open OMA.S_oeis_a238570

def H1 : Prop :=
  ∀ n : ℕ, 60 < n → n ≤ 360 → (1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
    (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 360 < n → (1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
    (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a238570_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 360
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a238570_R1_H2_R1
