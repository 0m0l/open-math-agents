import OMAReductions.R_oeis_a237656_R1

/-!
Split tail 150 < n at n = 200.
-/

namespace OMA.R_oeis_a237656_R1_H2_R1

open OMA.S_oeis_a237656

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 200 → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k < 2 * Nat.nth Nat.Prime n - 2 ∧ Nat.primeCounting (k ^ 2) % n = r

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k < 2 * Nat.nth Nat.Prime n - 2 ∧ Nat.primeCounting (k ^ 2) % n = r

theorem main : H1 → H2 → OMA.R_oeis_a237656_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 200
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237656_R1_H2_R1
