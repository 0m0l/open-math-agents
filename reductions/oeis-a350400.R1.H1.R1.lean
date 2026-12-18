import OMAReductions.R_oeis_a350400_R1

namespace OMA.R_oeis_a350400_R1_H1_R1

open OMA.S_oeis_a350400

/-- The first block of residue counts. -/
def H1 : Prop := ∀ n ≤ 543, ∃ k : ℕ, 0 < k ∧ b k = n

/-- The second block of residue counts. -/
def H2 : Prop := ∀ n : ℕ, 544 ≤ n → n ≤ 735 → ∃ k : ℕ, 0 < k ∧ b k = n

/-- The third block of residue counts. -/
def H3 : Prop := ∀ n : ℕ, 736 ≤ n → n ≤ 879 → ∃ k : ℕ, 0 < k ∧ b k = n

/-- The final block of residue counts. -/
def H4 : Prop := ∀ n : ℕ, 880 ≤ n → n ≤ 1000 → ∃ k : ℕ, 0 < k ∧ b k = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a350400_R1.H1 := by
  intro h1 h2 h3 h4 n hn
  by_cases h : n ≤ 543
  · exact h1 n h
  by_cases h' : n ≤ 735
  · exact h2 n (by omega) h'
  by_cases h'' : n ≤ 879
  · exact h3 n (by omega) h''
  exact h4 n (by omega) hn

end OMA.R_oeis_a350400_R1_H1_R1
