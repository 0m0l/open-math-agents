import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3.R2.H1

Split the rational abundancy identity over `2`, `R`, `S` and use `3 ≤ a` (`1 + 2^(-a) ≤ 9 / 8`)
to get `(16 / 9 : ℚ) ≤ prod_R * prod_S`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R2H3R2H1

private lemma prod_eq_2n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

private lemma prod_pf_pow {n : ℕ} (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma odd_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp
    (by
      rw [← prod_eq_2n hn, ← Finset.prod_const]
      exact (Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
        obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
        exact (odd_one.add_odd ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow).two_dvd).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)) :
      2 ^ (n.primeFactors.erase 2).card ∣ 2 * n)
  rwa [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at h

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2.H1 := by
  intro n hn
  dsimp only
  intro h4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha3 : 3 ≤ n.factorization 2 := by
    have := odd_count_le hn
    have := Finset.card_le_card (s := S) (t := n.primeFactors.erase 2) fun p hp => by
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_erase.mpr ⟨hp2, hpf⟩
    omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_2n hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast prod_pf_pow hn0
  have hquot : ∀ p ∈ n.primeFactors, 1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisj, ← mul_assoc] at hratio
  have hS1 : ∏ p ∈ S, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS1] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 9 / 8 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 3)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha3)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hratio' : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      ((∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))) = 2 := by
    simpa [mul_assoc] using hratio
  exact ⟨ha3, hratio, by nlinarith only [hratio', h2le, hrest_nn]⟩

end ProofR2H1R2H1R2H3R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R2.H1 :=
  ProofR2H1R2H1R2H3R2H1.h1
