import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R3.H1

Divide the unitary product identity by `n` in `ℚ`, isolate `2 ^ a`, and use `4 ≤ a` to bound the
odd abundancy product below by `32 / 17`.

Credit: @DPS0340
-/

namespace ProofR2H1R1H1R2H1R3H1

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

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3.H1 := by
  intro n hn ha4
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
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
  rw [← Finset.mul_prod_erase _ _ h2mem] at hratio
  have h2le : (1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 17 / 16 := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 4)
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha4)
    norm_num at hinv
    linarith
  have hrest_nn : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun _ _ => by positivity
  exact ⟨hratio, by nlinarith only [hratio, h2le, hrest_nn]⟩

end ProofR2H1R1H1R2H1R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R3.H1 :=
  ProofR2H1R1H1R2H1R3H1.h1
