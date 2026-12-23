import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3_H2_R2
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1.H1.R3.H2.R2.H1
(at most two distinct prime divisors of 2^a + 1 can exceed its cube root).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3_H2_R2.H1 := by
  refine ⟨2, ?_⟩
  intro n _hn
  dsimp only
  intro _ha _hS4
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set a := n.factorization 2
  set A := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 ∧
    2 ^ a + 1 < p ^ 3)
  by_contra hgt
  have hge3 : 3 ≤ A.card := by omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdvd : ∏ p ∈ A, p ∣ 2 ^ a + 1 := by
    apply Finset.prod_primes_dvd (2 ^ a + 1)
    · intro p hp
      have hpR := (Finset.mem_filter.mp hp).1
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpR).1).prime
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.1
  have hprod_le : ∏ p ∈ A, p ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have hpow_le : (∏ p ∈ A, p) ^ 3 ≤ (2 ^ a + 1) ^ 3 := Nat.pow_le_pow_left hprod_le 3
  rw [← Finset.prod_pow] at hpow_le
  have hlt : ∏ _p ∈ A, (2 ^ a + 1) < ∏ p ∈ A, p ^ 3 := by
    apply Finset.prod_lt_prod_of_nonempty
    · intro _ _; exact Nat.succ_pos _
    · intro p hp; exact (Finset.mem_filter.mp hp).2.2.2.2
    · exact hne
  rw [Finset.prod_const] at hlt
  have hmono : (2 ^ a + 1) ^ 3 ≤ (2 ^ a + 1) ^ A.card :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hge3
  omega
