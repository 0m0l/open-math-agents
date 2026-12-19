import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1
/- References:
Left to Solve contributors, sibling H3 proof for the exponent congruent to four modulo eight, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R1.H2.R1.H3.lean
M. V. Subbarao and L. J. Warren, Unitary perfect numbers, 1966, https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf
Left to Solve contributors, Erdős 1052 reduction R1 (prod_eq_two_mul), 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean
Left to Solve contributors, prime-power coprime cancellation for Erdős 1052, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2.R1.H2.lean
-/

open scoped BigOperators

private lemma residue_weight_le_valuation {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) +
      (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤ padicValNat 2 (1 + p ^ e) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv (k : ℕ) (hd : 2 ^ k ∣ 1 + p ^ e) :
      k ≤ padicValNat 2 (1 + p ^ e) :=
    (padicValNat_dvd_iff_le (by positivity)).mp hd
  by_cases h8 : e = 1 ∧ p % 8 = 7
  · have h4 : e = 1 ∧ p % 4 = 3 := ⟨h8.1, by have := h8.2; omega⟩
    simpa only [if_pos h4, if_pos h8] using hv 3 (by
      rw [h8.1, pow_one, Nat.dvd_iff_mod_eq_zero]
      have := h8.2
      omega)
  · by_cases h4 : e = 1 ∧ p % 4 = 3
    · simpa only [if_pos h4, if_neg h8] using hv 2 (by
        rw [h4.1, pow_one, Nat.dvd_iff_mod_eq_zero]
        have := h4.2
        omega)
    · have hd : 2 ∣ 1 + p ^ e := by
        rw [add_comm, ← even_iff_two_dvd]
        exact ((hp.odd_of_ne_two hp2).pow : Odd (p ^ e)).add_one
      simpa only [if_neg h4, if_neg h8] using hv 1 (by simpa using hd)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H1_R1.H3 := by
  intro n hn _ _ _ _ ha _ _ _ _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := n.primeFactors.erase 2
  let a := padicValNat 2 n
  have ha_pos : 1 ≤ a := by
    obtain ⟨k, hk⟩ := ha
    dsimp [a]
    omega
  have h₂ : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha_pos, hn.2.ne'⟩
  have hbal : (1 + 2 ^ a) * ∏ p ∈ s, (1 + p ^ n.factorization p) = 2 * n := by
    simpa only [a, Nat.factorization_def _ Nat.prime_two] using
      (Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h₂).trans
        (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  have hsplit : 2 ^ a * ∏ p ∈ s, p ^ n.factorization p = n := by
    simpa only [a, Nat.factorization_def _ Nat.prime_two] using
      (Finset.mul_prod_erase _ (fun p => p ^ n.factorization p) h₂).trans
        (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  refine ⟨?_, ?_, ?_⟩
  · change (∏ p ∈ s, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) =
      2 * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)
    have hterm : ∀ p ∈ s, 1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
      intro p hp
      have hp_pos := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
      have hpow : (p : ℚ) ^ n.factorization p ≠ 0 := by positivity
      rw [add_div, div_self hpow, add_comm]
    have hden : (∏ p ∈ s, (p : ℚ) ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        have := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
        positivity
    have hbal_rat : (1 + (2 : ℚ) ^ a) * ∏ p ∈ s, (1 + (p : ℚ) ^ n.factorization p) =
        2 * (n : ℚ) := by exact_mod_cast hbal
    have hsplit_rat : (2 : ℚ) ^ a * ∏ p ∈ s, (p : ℚ) ^ n.factorization p =
        (n : ℚ) := by exact_mod_cast hsplit
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    apply (div_eq_div_iff hden (by positivity)).mpr
    rw [← hsplit_rat] at hbal_rat
    linear_combination hbal_rat
  · intro q hq
    change q ∈ s at hq
    change q ^ n.factorization q ∣ (1 + 2 ^ a) *
      ∏ r ∈ s.erase q, (1 + r ^ n.factorization r)
    have hd : q ^ n.factorization q ∣ 2 * n :=
      dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
    rw [← hbal, ← Finset.mul_prod_erase s _ hq, ← mul_left_comm] at hd
    have hc : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by
      rw [add_comm 1, Nat.coprime_self_add_right]
      exact Nat.coprime_one_right _
    exact hc.dvd_of_dvd_mul_left hd
  · have hodd : ¬ 2 ∣ 1 + 2 ^ a := by
      have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
      intro h
      have := (Nat.dvd_add_left hd).mp h
      norm_num at this
    have hsum : (∑ p ∈ s, padicValNat 2 (1 + p ^ n.factorization p)) = a + 1 := by
      have hval := congrArg (padicValNat 2) hbal
      have hprod : padicValNat 2 (∏ p ∈ s, (1 + p ^ n.factorization p)) =
          ∑ p ∈ s, padicValNat 2 (1 + p ^ n.factorization p) := by
        simp only [← Nat.factorization_def _ Nat.prime_two]
        rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
      rw [padicValNat.mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity),
        padicValNat.eq_zero_of_not_dvd hodd, zero_add, hprod,
        padicValNat.mul (by norm_num) hn.2.ne', padicValNat_self, add_comm] at hval
      exact hval
    rw [← hsum]
    calc
      _ = ∑ p ∈ s, (1 + (if n.factorization p = 1 ∧ p % 4 = 3 then 1 else 0) +
          (if n.factorization p = 1 ∧ p % 8 = 7 then 1 else 0)) := by
        simp [s, Finset.sum_add_distrib, Finset.sum_boole]
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        residue_weight_le_valuation
          (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1
