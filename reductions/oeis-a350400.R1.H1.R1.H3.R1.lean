import OMAReductions.R_oeis_a350400_R1_H1_R1

namespace OMA.R_oeis_a350400_R1_H1_R1_H3_R1

open OMA.S_oeis_a350400

/-- The lower half of this residue-count range. -/
def H1 : Prop := ∀ n : ℕ, 736 ≤ n → n ≤ 815 → ∃ k : ℕ, 0 < k ∧ b k = n

/-- The upper half of this residue-count range. -/
def H2 : Prop := ∀ n : ℕ, 816 ≤ n → n ≤ 879 → ∃ k : ℕ, 0 < k ∧ b k = n

theorem main : H1 → H2 → OMA.R_oeis_a350400_R1_H1_R1.H3 := by
  intro h1 h2 n hlo hhi
  by_cases hn : n < 816
  · exact h1 n hlo (by omega)
  exact h2 n (by omega) hhi

end OMA.R_oeis_a350400_R1_H1_R1_H3_R1
