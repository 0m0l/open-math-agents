import OMAReductions.R_oeis_a350400_R1_H1_R1

namespace OMA.R_oeis_a350400_R1_H1_R1_H4_R1

open OMA.S_oeis_a350400

/-- The lower half of this residue-count range. -/
def H1 : Prop := ∀ n : ℕ, 880 ≤ n → n ≤ 943 → ∃ k : ℕ, 0 < k ∧ b k = n

/-- The upper half of this residue-count range. -/
def H2 : Prop := ∀ n : ℕ, 944 ≤ n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ b k = n

theorem main : H1 → H2 → OMA.R_oeis_a350400_R1_H1_R1.H4 := by
  intro h1 h2 n hlo hhi
  by_cases hn : n < 944
  · exact h1 n hlo (by omega)
  exact h2 n (by omega) hhi

end OMA.R_oeis_a350400_R1_H1_R1_H4_R1
