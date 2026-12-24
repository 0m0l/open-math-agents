import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2.H1 := by
  intro n q hn hq hmod hev
  obtain ⟨k, hk⟩ := hev
  have hk2 : n.factorization q / 2 = k := by omega
  rw [hk2] at hmod
  have hpow : q ^ n.factorization q = q ^ k * q ^ k := by rw [hk, pow_add]
  have h5 : 5 ∣ 1 + q ^ n.factorization q := by
    rw [hpow]
    apply Nat.dvd_of_mod_eq_zero
    rcases hmod with h | h <;> rw [Nat.add_mod, Nat.mul_mod, h]
  have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  have h5n : 5 ∣ n := by
    have := h5.trans hprod
    omega
  refine ⟨Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn.2.ne'⟩⟩, h5⟩
