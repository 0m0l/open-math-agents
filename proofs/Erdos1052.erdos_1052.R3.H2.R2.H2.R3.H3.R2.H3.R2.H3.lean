import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2
import Mathlib

open scoped Classical

lemma oma_mod4_pow (p j : ℕ) (h3 : p % 4 = 3) : p ^ (2 * j + 1) % 4 = 3 := by
  induction j with
  | zero => simpa using h3
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [e, pow_succ, pow_succ, Nat.mul_mod, Nat.mul_mod (p ^ (2 * k + 1)), ih, h3] <;> norm_num

lemma oma_aux (p e : ℕ) [Decidable (p % 4 = 3 ∧ Odd e)] (hp : p.Prime) (h2 : p ≠ 2) :
    1 + (if (p % 4 = 3 ∧ Odd e) then 1 else 0) ≤ (1 + p ^ e).factorization 2 := by
  have hne : (1 + p ^ e) ≠ 0 := by positivity
  have hodd : p ^ e % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two h2).pow)
  split_ifs with h
  · obtain ⟨h3, j, hj⟩ := h
    have hmod : p ^ e % 4 = 3 := by
      rw [hj]
      exact oma_mod4_pow p j h3
    have h4 : 4 ∣ 1 + p ^ e := by omega
    have hd : 2 ^ 2 ∣ 1 + p ^ e := by
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      exact h4
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp hd
    omega
  · have hd : 2 ∣ 1 + p ^ e := by omega
    have := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp hd
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R2.H3 := by
  intro n _hn hsum
  rw [← hsum, Finset.card_filter, Finset.card_eq_sum_ones (n.primeFactors.erase 2),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_erase.mp hp
  exact oma_aux p (n.factorization p) (Nat.prime_of_mem_primeFactors hp'.2) hp'.1
