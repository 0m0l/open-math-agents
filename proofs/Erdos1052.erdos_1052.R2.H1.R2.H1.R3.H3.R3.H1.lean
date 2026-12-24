import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3
import Mathlib
/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3.R3.H1
Split the 2-adic valuation balance over `R` and `S` and verify `4 ∣ 1 + q ^ (2k + 1)` when `q % 4 = 3`.
Credit: @DPS0340
-/
namespace ProofR2H1R2H1R3H3R3H1
private lemma prod_eq_2n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum
theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3.H1 := by
  intro n hn S R h4
  have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_2n hn)
  rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hv
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hgeR : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
      (n := n.factorization q)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hgeS : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hle := Finset.sum_le_sum_of_subset (f := fun p => (1 + p ^ n.factorization p).factorization 2)
    (Finset.erase_subset 2 n.primeFactors)
  rw [hodd_part, Finset.sum_union hdisj, hS_eq] at hle
  have h1 := Finset.card_nsmul_le_sum R _ 1 hgeR
  have h2 := Finset.card_nsmul_le_sum S _ 1 hgeS
  simp only [smul_eq_mul, mul_one] at h1 h2
  have h3 : 3 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [← Finset.add_sum_erase _ _ h2mem, hodd2, zero_add, hodd_part, Finset.sum_union hdisj, hS_eq] at hv
  have hR3 : ∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q _ hq4 ⟨k, hk⟩
    rw [hk]
    have hpow4 : q ^ (2 * k + 1) % 4 = 3 := by
      have hsq : (q * q) % 4 = 1 := by rw [Nat.mul_mod, hq4]
      try norm_num
      rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hq4]
      try norm_num
    have h4dvd : 2 ^ 2 ∣ 1 + q ^ (2 * k + 1) := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
  exact ⟨h3, by omega, hgeR, hgeS, hR3⟩
end ProofR2H1R2H1R3H3R3H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R3.H1 :=
  ProofR2H1R2H1R3H3R3H1.h1