import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 151 < n at n = 451.
-/

namespace OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 451 → ∃ r : ℕ, r.Prime ∧ n * (n - 1) < r ∧ r < n * n

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → ∃ r : ℕ, r.Prime ∧ n * (n - 1) < r ∧ r < n * n

theorem main : H1 → H2 → OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 451
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
