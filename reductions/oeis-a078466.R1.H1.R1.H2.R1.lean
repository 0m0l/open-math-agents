import OMAReductions.R_oeis_a078466_R1_H1_R1

/-!
Split tail 1 ≤ n at n = 100.
-/

namespace OMA.R_oeis_a078466_R1_H1_R1_H2_R1

open OMA.S_oeis_a078466

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ s p : ℕ, 0 < p ∧ ∀ i ≥ s, (((x n (i+1) + x n (i+2)) % 2 = 0 ∧ x n (i+1) ≤ x n (i+2)) ↔ ((x n (i+p+1) + x n (i+p+2)) % 2 = 0 ∧ x n (i+p+1) ≤ x n (i+p+2)))

def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ s p : ℕ, 0 < p ∧ ∀ i ≥ s, (((x n (i+1) + x n (i+2)) % 2 = 0 ∧ x n (i+1) ≤ x n (i+2)) ↔ ((x n (i+p+1) + x n (i+p+2)) % 2 = 0 ∧ x n (i+p+1) ≤ x n (i+p+2)))

theorem main : H1 → H2 → OMA.R_oeis_a078466_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 100
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a078466_R1_H1_R1_H2_R1
