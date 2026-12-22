import OMAReductions.R_oeis_a242483_R2_H1_R1
-- Step oeis-a242483.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a242483.R2.H1.R1
-- Credit: @lennyRug


namespace OMA.P_oeis_a242483_R2_H1_R1_H2

open Finset

lemma geom_bound (p : ℕ) (hp : 3 ≤ p) : ∀ n : ℕ,
    2 * ∑ k ∈ Finset.range (n + 1), p ^ k < 3 * p ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 < p ^ n := pow_pos (by omega) n
    have h1 : 3 * p ^ n ≤ p ^ n * p := by nlinarith
    nlinarith

lemma sq_mod_four (p : ℕ) (hp : p % 2 = 1) : p ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h with h | h <;> rw [h]

lemma sum_mod_four (p : ℕ) (hp : p % 2 = 1) : ∀ j : ℕ,
    (∑ i ∈ range (2 * j + 2), p ^ i) % 4 = ((1 + p) * (j + 1)) % 4 := by
  intro j
  induction j with
  | zero => simp [Finset.sum_range_succ]
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ]
    have hA : p ^ (2 * j + 2) % 4 = 1 := by
      rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul, Nat.pow_mod, sq_mod_four p hp]
      simp
    have hB : p ^ (2 * j + 3) % 4 = p % 4 := by
      rw [show 2 * j + 3 = (2 * j + 2) + 1 by ring, pow_succ, Nat.mul_mod, hA]
      simp
    have e1 : (1 + p) * (j + 1) = 1 + p + j + p * j := by ring
    have e2 : (1 + p) * (j + 1 + 1) = 2 + 2 * p + j + p * j := by ring
    rw [e1] at ih
    rw [e2]
    generalize p * j = w at ih ⊢
    omega

lemma sum_cases (p e : ℕ) (hp : p % 2 = 1) (he : e % 2 = 1) :
    (∑ i ∈ range (e + 1), p ^ i) % 4 = 0 ∨
      ((∑ i ∈ range (e + 1), p ^ i) % 4 = 2 ∧ p % 4 = 1 ∧ e % 4 = 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, e = 2 * j + 1 := ⟨e / 2, by omega⟩
  rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring, sum_mod_four p hp j, Nat.mul_mod]
  have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h with h | h
  · have h2 : (1 + p) % 4 = 2 := by omega
    rw [h2]
    omega
  · have h2 : (1 + p) % 4 = 0 := by omega
    rw [h2]
    simp

lemma sq_of_even (k : ℕ) (hk : k ≠ 0) (h : ∀ q, Even (k.factorization q)) : IsSquare k := by
  refine ⟨∏ q ∈ k.factorization.support, q ^ (k.factorization q / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hk]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_add]
  congr 1
  obtain ⟨t, ht⟩ := h q
  omega

lemma even_fact_of_odd_sigma (k : ℕ) (hk : k ≠ 0) (hodd : Odd k)
    (hs : Odd (∑ d ∈ k.divisors, d)) : ∀ q, Even (k.factorization q) := by
  intro q
  rw [Finset.odd_sum_iff_odd_card_odd] at hs
  have hall : (k.divisors.filter fun d => Odd d) = k.divisors :=
    Finset.filter_true_of_mem (fun d hd => hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
  rw [hall, Nat.card_divisors hk] at hs
  by_cases hq : q ∈ k.primeFactors
  · have hdvd : k.factorization q + 1 ∣ ∏ x ∈ k.primeFactors, (k.factorization x + 1) :=
      Finset.dvd_prod_of_mem (fun x => k.factorization x + 1) hq
    have ho : Odd (k.factorization q + 1) := hs.of_dvd_nat hdvd
    obtain ⟨t, ht⟩ := ho
    exact ⟨t, by omega⟩
  · have : k.factorization q = 0 := by
      rw [← Nat.support_factorization] at hq
      exact Finsupp.notMem_support_iff.mp hq
    rw [this]
    exact ⟨0, rfl⟩

end OMA.P_oeis_a242483_R2_H1_R1_H2

open OMA.P_oeis_a242483_R2_H1_R1_H2 OMA.S_oeis_a242483 in
theorem OMA.solution : OMA.R_oeis_a242483_R2_H1_R1.H2 := by
  intro n hn hodd hns hσ
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hpodd⟩ : ∃ p, ¬ Even (n.factorization p) := by
    by_contra hcon
    push_neg at hcon
    exact hns (sq_of_even n hn0 hcon)
  have hp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime n hnp] at hpodd
    exact hpodd ⟨0, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = n.factorization p := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = n / p ^ n.factorization p := ⟨_, rfl⟩
  have hnk : p ^ e * k = n := by
    rw [he, hk]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime (p ^ e) k := by
    rw [hk]
    exact (Nat.coprime_ordCompl hp hn0).pow_left e
  have hpk : ¬ p ∣ k := by
    rw [hk]
    exact Nat.not_dvd_ordCompl hp hn0
  have he2 : e % 2 = 1 := by
    rw [← he] at hpodd
    exact Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hpodd)
  have hpn : p ∣ n := Dvd.dvd.trans (dvd_pow_self p (by omega)) ⟨k, hnk.symm⟩
  have hpo : Odd p := hodd.of_dvd_nat hpn
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpo
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hko : Odd k := hodd.of_dvd_nat ⟨p ^ e, by rw [mul_comm]; exact hnk.symm⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hnk
    omega
  have hmul : ArithmeticFunction.sigma 1 n =
      ArithmeticFunction.sigma 1 (p ^ e) * ArithmeticFunction.sigma 1 k := by
    rw [← hnk]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [ArithmeticFunction.sigma_one_apply n, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    ArithmeticFunction.sigma_one_apply k] at hmul
  have hσ' : ∑ d ∈ n.divisors, d = 2 * n := hσ
  rw [hσ'] at hmul
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range (e + 1), p ^ i := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ d ∈ k.divisors, d := ⟨_, rfl⟩
  rw [← hS, ← hT] at hmul
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hST : (S * T) % 4 = 2 := by
    rw [← hmul]
    omega
  rw [Nat.mul_mod] at hST
  have hcases := sum_cases p e hp2 he2
  rw [← hS] at hcases
  rcases hcases with h0 | ⟨hS2, hp4, he4⟩
  · rw [h0] at hST
    simp at hST
  rw [hS2] at hST
  have hTodd : Odd T := Nat.odd_iff.mpr (by omega)
  rw [hT] at hTodd
  obtain ⟨m, hm⟩ := sq_of_even k hk0 (even_fact_of_odd_sigma k hk0 hko hTodd)
  have hmo : Odd m := hko.of_dvd_nat ⟨m, hm⟩
  have hpm : ¬ p ∣ m := fun h => hpk (hm ▸ Dvd.dvd.mul_right h m)
  have hm1 : 1 < m := by
    by_contra hle
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hk0 (by simpa using hm)
    have hmeq : m = 1 := by omega
    subst hmeq
    have hk1 : k = 1 := by simpa using hm
    subst hk1
    have hT1 : T = 1 := by rw [hT]; simp
    rw [hT1] at hmul
    have hb := geom_bound p hp3 e
    rw [← hS] at hb
    have : n = p ^ e := by omega
    omega
  exact ⟨p, e, m, hp, hp4, he4, hmo, hm1, hpm, by rw [← hnk, hm, pow_two]⟩
