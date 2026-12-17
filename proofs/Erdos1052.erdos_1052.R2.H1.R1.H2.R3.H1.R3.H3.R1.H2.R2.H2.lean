import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H2_R2
import Mathlib

lemma oma_sol_big_primes : ∀ k : ℕ, ∃ p : ℕ, k < p ∧ p.Prime := by
  intro k
  obtain ⟨p, hpk, hp⟩ := Nat.exists_infinite_primes (k + 1)
  exact ⟨p, by omega, hp⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R3_H3_R1_H2_R2.H2 := by
  intro hnot
  exact False.elim (hnot oma_sol_big_primes)
