import OMAStatements.S_arxiv_1910_07739
import Mathlib

open OMA.S_arxiv_1910_07739

lemma OMA.P1910.pf1 : Nat.primeFactors 3247 = {17, 191} := by
  simp [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

lemma OMA.P1910.pf2 : Nat.primeFactors 2917 = {2917} := by
  simp [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

lemma OMA.P1910.pf3 : Nat.primeFactors 3855 = {3, 5, 257} := by
  simp [← Nat.toFinset_factors, Nat.primeFactorsList_ofNat]

lemma OMA.P1910.v (p a b : ℕ) (hp : p.Prime) (hb : ¬ p ∣ b) :
    padicValNat p (p ^ a * b) = a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by rintro rfl; simp at hb),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hb, add_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07739.main := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lambdaFormula, OMA.P1910.pf1]
    simp [Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert, aExp, angle, qOf, padicValInt]
    rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num, OMA.P1910.v 2 2 1 Nat.prime_two (by norm_num),
      show (48 : ℕ) = 2 ^ 4 * 3 by norm_num, OMA.P1910.v 2 4 3 Nat.prime_two (by norm_num)]
    norm_num
  · rw [lambdaFormula, OMA.P1910.pf2]
    simp [Finset.filter_singleton, aExp, angle, qOf, padicValInt]
    rw [show (972 : ℕ) = 3 ^ 5 * 4 by norm_num, OMA.P1910.v 3 5 4 Nat.prime_three (by norm_num)]
    norm_num
  · rw [lambdaFormula, OMA.P1910.pf3]
    simp [Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert, aExp, angle, qOf, padicValInt]
    rw [show (64 : ℕ) = 2 ^ 6 * 1 by norm_num, OMA.P1910.v 2 6 1 Nat.prime_two (by norm_num)]
    norm_num
