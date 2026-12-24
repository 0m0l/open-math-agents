import OMAReductions.R_oeis_a387790_R1

/-!
Split tail 8000 < n at n = 8300.
-/

namespace OMA.R_oeis_a387790_R1_H2_R1

open OMA.S_oeis_a387790

def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 8300 → ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ S i + S j + 2 * S k = n

def H2 : Prop :=
  ∀ n : ℕ, 8300 < n → ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ S i + S j + 2 * S k = n

theorem main : H1 → H2 → OMA.R_oeis_a387790_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 8300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a387790_R1_H2_R1
