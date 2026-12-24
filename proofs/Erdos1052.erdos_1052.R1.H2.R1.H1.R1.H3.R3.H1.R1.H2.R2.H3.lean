import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H2.R2.H3
-- Credit: @para1lel

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

/-- Normalize the unitary divisor product one prime at a time. -/
private lemma abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
  apply mul_right_cancel₀ (show (n : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hn.2.ne')
  calc
    _ = (∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p)) *
        ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      congr 1
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.2.ne'
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have h := (Nat.prime_of_mem_primeFactors hp).pos
      rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity),add_comm]
    _ = _ := by exact_mod_cast prod_eq_two_mul hn

/-- Each odd prime contributes one unit, with extra units for single
prime factors that are -1 modulo 4 and modulo 8. -/
private lemma local_weight {p : ℕ} (hp : Odd p) (e : ℕ) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) + (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤
      (1 + p ^ e).factorization 2 := by
  rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)]
  by_cases h : e = 1
  · subst e
    rw [pow_one]
    have := Nat.odd_iff.mp hp
    split_ifs <;> norm_num <;> omega
  · simp only [h, false_and, if_false, add_zero, pow_one]
    have := Nat.odd_iff.mp (show Odd (p ^ e) from hp.pow)
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H2_R2.H3 := by
  intro n hn S _ _ _ ha _ hsum _ _ _ _ _ _ _
  have hv := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (hv.trans_ne (by omega)),hn.2.ne'⟩
  refine ⟨?_,?_,?_⟩
  · have h := abundance hn
    rw [← prod_erase_mul _ _ h2,hv,Nat.cast_ofNat] at h
    have hpow : (2 : ℚ) ^ padicValNat 2 n + 1 =
        (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * 2 ^ padicValNat 2 n := by
      rw [add_mul,one_mul,div_mul_cancel₀ _ (by positivity)]
    rw [eq_div_iff (by positivity),hpow,← mul_assoc,h]
  · intro q hq
    have hd := dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
    rw [← prod_eq_two_mul hn,← mul_prod_erase _ _ h2,← mul_prod_erase _ _ hq,
      mul_left_comm,hv] at hd
    apply Nat.Coprime.dvd_of_dvd_mul_left _ hd
    rw [Nat.add_comm 1,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  · rw [hsum]
    have h := sum_le_sum (s := n.primeFactors.erase 2) (fun p hp =>
      local_weight ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).odd_of_ne_two
        (mem_erase.mp hp).1) (n.factorization p))
    simpa only [sum_add_distrib,sum_boole,sum_const,smul_eq_mul,mul_one,Nat.cast_id] using h
