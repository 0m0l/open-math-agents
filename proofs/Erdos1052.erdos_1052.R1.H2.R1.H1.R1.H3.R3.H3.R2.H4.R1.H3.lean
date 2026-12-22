import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1
import Mathlib

/-!
The unitary-divisor product gives the normalized product over the odd primes and
the divisibility by each odd prime power after its own factor is removed.
The product formula `prod_eq_two_mul` is from `Erdos1052.erdos_1052.R1` (@adammcarter).
The split at `2` also appears in the proof of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R3.H1` (@weed1231).
-/

open scoped BigOperators

private theorem valuation_lower_bound (p e : ℕ) (hp : Odd p) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) + (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤
      (1 + p ^ e).factorization 2 := by
  have lowerBound {k : ℕ} (hk : 2 ^ k ∣ 1 + p ^ e) : k ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hk
  by_cases h8 : e = 1 ∧ p % 8 = 7
  · have hp8 := h8.2
    have h4 : e = 1 ∧ p % 4 = 3 := ⟨h8.1, by omega⟩
    simp only [if_pos h8, if_pos h4]
    apply lowerBound (k := 3)
    rw [h8.1, pow_one]
    change 8 ∣ 1 + p
    omega
  · by_cases h4 : e = 1 ∧ p % 4 = 3
    · have hp4 := h4.2
      simp only [if_neg h8, if_pos h4]
      apply lowerBound (k := 2)
      rw [h4.1, pow_one]
      change 4 ∣ 1 + p
      omega
    · simp only [if_neg h8, if_neg h4]
      exact lowerBound (k := 1) (odd_one.add_odd (hp.pow (n := e))).two_dvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R2_H4_R1.H3 := by
  intro n hn S hS hScard hlarge hprod h3 h10 hmod3 hsmall h4 hdvd4 hsum hnot3 hnot5 hmod8
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn.2.ne'⟩
  have hbalance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ htwo, Nat.factorization_def n Nat.prime_two] at hbalance
  refine ⟨?_, ?_, ?_⟩
  · have hfactor := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
    rw [← Finset.mul_prod_erase _ _ htwo, Nat.factorization_def n Nat.prime_two] at hfactor
    have hbalanceRat :
        (1 + (2 : ℚ) ^ padicValNat 2 n) *
          (∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
      exact_mod_cast hbalance
    have hfactorRat :
        (2 : ℚ) ^ padicValNat 2 n *
          (∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast hfactor
    have hpow_nonzero : ∀ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p ≠ 0 := by
      intro p hp
      have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).ne_zero
      exact pow_ne_zero _ (by exact_mod_cast hp0)
    calc
      _ = ∏ p ∈ n.primeFactors.erase 2,
          (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [add_div, div_self (hpow_nonzero p hp), add_comm]
      _ = _ := by
        rw [Finset.prod_div_distrib,
          div_eq_div_iff (Finset.prod_ne_zero_iff.mpr hpow_nonzero) (by positivity)]
        calc
          _ = 2 * (n : ℚ) := by simpa only [add_comm, mul_comm] using hbalanceRat
          _ = _ := by rw [← hfactorRat, mul_assoc]
  · intro q hq
    have hdiv : q ^ n.factorization q ∣ 2 * n := dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
    rw [← hbalance, ← Finset.mul_prod_erase _ _ hq, mul_left_comm] at hdiv
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
      Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left hdiv
  · rw [hsum, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp2, hpFactors⟩ := Finset.mem_erase.mp hp
    exact valuation_lower_bound p (n.factorization p)
      ((Nat.prime_of_mem_primeFactors hpFactors).odd_of_ne_two hp2)
