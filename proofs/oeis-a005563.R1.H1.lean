import OMAReductions.R_oeis_a005563_R1

theorem OMA.solution : OMA.R_oeis_a005563_R1.H1 := by
  intro n k hk h
  have h7 : Nat.factorial 7 = 5040 := by decide +kernel
  have hfk : k.factorial ≤ Nat.factorial 7 := Nat.factorial_le hk
  rw [h7] at hfk
  have hn : n < 72 := by
    by_contra hc
    have hc' : 72 ≤ n := Nat.le_of_not_lt hc
    have h2 : 72 * 72 ≤ n * n := Nat.mul_le_mul hc' hc'
    have h3 : n ^ 2 = n * n := sq n
    omega
  have hk' : k < 8 := by omega
  have key : ∀ k' : ℕ, k' < 8 → ∀ n' : ℕ, n' < 72 →
      (n' ^ 2 ≠ k'.factorial + 1 ∨
        (n' = 5 ∧ k' = 4 ∨ n' = 11 ∧ k' = 5 ∨ n' = 71 ∧ k' = 7)) := by
    decide +kernel
  rcases key k hk' n hn with h' | h'
  · exact absurd h h'
  · exact h'

