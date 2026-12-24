import OMAReductions.R_oeis_a304943_R1_H2_R1

/-! Separate the verified interval from 451 through 100000. -/

namespace OMA.R_oeis_a304943_R1_H2_R1_H2_R1

open OMA.S_oeis_a304943

def H1 : Prop := ∀ n : ℕ, 451 ≤ n → n ≤ 100000 →
  ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k)

def H2 : Prop := ∀ n : ℕ, 100000 < n →
  ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k)

theorem main : H1 → H2 → OMA.R_oeis_a304943_R1_H2_R1.H2 := by
  intro finite tail n hn _
  rcases le_or_gt n 100000 with h | h
  · exact finite n (by omega) h
  · exact tail n h

end OMA.R_oeis_a304943_R1_H2_R1_H2_R1
