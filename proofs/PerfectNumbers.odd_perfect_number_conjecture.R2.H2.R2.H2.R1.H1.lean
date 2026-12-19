import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H2.R1.H1`

We prove Euler's odd perfect number factorization theorem in the `3 ∣ n`, `5`-avoiding branch:
1. `geom_sum_mod_two`: for odd `q`, `σ(q^a) ≡ a + 1 (mod 2)`, so `2 ∣ σ(q^a) ↔ Odd a`.
2. `geom_sum_odd_factor` and `four_dvd_geom_sum_of_not_one_mod_four`: for odd `q` and odd `a`,
   if `¬ (q % 4 = 1 ∧ a % 4 = 1)`, then `4 ∣ σ(q^a)`.
3. From `∏_{q ∈ n.primeFactors} σ(q^{v_q(n)}) = 2 * n` and `Odd n`, `2 ∣ 2 * n` and `4 ∤ 2 * n`,
   so a unique Euler prime `p ∈ n.primeFactors` has odd exponent `e`, with `p % 4 = 1` and
   `e % 4 = 1`, while all other `q ∈ n.primeFactors.erase p` have even exponents.
4. Setting `m = ∏_{q ∈ n.primeFactors.erase p} q ^ (v_q(n) / 2)` yields `n = p ^ e * m ^ 2`;
   since `3 ∣ n` and `p ≠ 3`, we get `3 ∣ m`, writing `m = 3 * k` with `Odd k`, `¬ p ∣ 3 * k`,
   `p ≠ 5`, and `¬ 5 ∣ k`.
-/

private lemma geom_sum_mod_two {q a : ℕ} (hq : Odd q) :
    (∑ i ∈ Finset.range (a + 1), q ^ i) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : q ^ (a + 1) % 2 = 1 := Nat.odd_iff.mp hq.pow
    omega

private lemma geom_sum_odd_factor (q m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1 + 1), q ^ i =
      (q + 1) * ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) := by
  induction m with
  | zero =>
    change ∑ i ∈ Finset.range 2, q ^ i = (q + 1) * ∑ j ∈ Finset.range 1, q ^ (2 * j)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_zero]
    ring
  | succ m ih =>
    have h1 : 2 * (m + 1) + 1 + 1 = (2 * m + 1 + 1) + 2 := by omega
    have he1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have he2 : 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [he2, he1, pow_succ]
    ring

private lemma geom_sum_even_pow_mod_two {q m : ℕ} (hq : Odd q) :
    (∑ j ∈ Finset.range (m + 1), q ^ (2 * j)) % 2 = (m + 1) % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : q ^ (2 * (m + 1)) % 2 = 1 := Nat.odd_iff.mp hq.pow
    omega

private lemma four_dvd_geom_sum_of_not_one_mod_four {q a : ℕ} (hq : Odd q) (ha : Odd a)
    (hnot : ¬ (q % 4 = 1 ∧ a % 4 = 1)) :
    4 ∣ ∑ i ∈ Finset.range (a + 1), q ^ i := by
  obtain ⟨m, rfl⟩ := ha
  rw [geom_sum_odd_factor]
  have hqmod : q % 2 = 1 := Nat.odd_iff.mp hq
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with hq1 | hq3
  · have hm_odd : m % 2 = 1 := by omega
    have h2a : 2 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h2b : 2 ∣ ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [geom_sum_even_pow_mod_two hq]
      omega
    have h4 : 2 * 2 ∣ (q + 1) * ∑ j ∈ Finset.range (m + 1), q ^ (2 * j) :=
      mul_dvd_mul h2a h2b
    simpa using h4
  · have h4a : 4 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    exact dvd_mul_of_dvd_left h4a _

private lemma odd_of_dvd_odd {d n : ℕ} (hd : d ∣ n) (hn : Odd n) : Odd d := by
  by_contra hnot
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
  have h2d : 2 ∣ d := ⟨t, by omega⟩
  exact hn.not_two_dvd_nat (dvd_trans h2d hd)

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro n hn hodd h3 h5
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.perfect_sigma_product n hn
  let S : ℕ → ℕ := fun q => ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i
  have hprodS : (∏ q ∈ n.primeFactors, S q) = 2 * n := hprod
  have hnot4 : ¬ 4 ∣ 2 * n := by
    intro h4
    obtain ⟨t, ht⟩ := h4
    have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have h2dvd : 2 ∣ ∏ q ∈ n.primeFactors, S q := by
    rw [hprodS]
    exact dvd_mul_right 2 n
  obtain ⟨p, hp_mem, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h2dvd
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hp_mem) hodd
  have he_odd : Odd (n.factorization p) := by
    have hmod0 : S p % 2 = 0 := Nat.mod_eq_zero_of_dvd h2p
    dsimp only [S] at hmod0
    rw [geom_sum_mod_two hp_odd] at hmod0
    exact Nat.odd_iff.mpr (by omega)
  have hp_e_mod4 : p % 4 = 1 ∧ n.factorization p % 4 = 1 := by
    by_contra hnot
    have h4p : 4 ∣ S p := four_dvd_geom_sum_of_not_one_mod_four hp_odd he_odd hnot
    have hSp_dvd : S p ∣ 2 * n := by
      rw [← hprodS]
      exact Finset.dvd_prod_of_mem S hp_mem
    exact hnot4 (dvd_trans h4p hSp_dvd)
  have heven_other : ∀ q ∈ n.primeFactors.erase p, Even (n.factorization q) := by
    intro q hq_er
    obtain ⟨hqp, hq_mem⟩ := Finset.mem_erase.mp hq_er
    have hq_odd : Odd q := odd_of_dvd_odd (Nat.dvd_of_mem_primeFactors hq_mem) hodd
    by_contra hnot_ev
    have hq_exp_odd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hnot_ev
    have h2q : 2 ∣ S q := by
      apply Nat.dvd_of_mod_eq_zero
      dsimp only [S]
      rw [geom_sum_mod_two hq_odd]
      have hmod := Nat.odd_iff.mp hq_exp_odd
      omega
    have hmul_dvd : S p * S q ∣ ∏ r ∈ n.primeFactors, S r := by
      rw [← Finset.mul_prod_erase n.primeFactors S hp_mem]
      rw [← Finset.mul_prod_erase (n.primeFactors.erase p) S hq_er, ← mul_assoc]
      exact dvd_mul_right _ _
    have h4_dvd : 4 ∣ 2 * n := by
      rw [← hprodS]
      exact dvd_trans (show 4 ∣ S p * S q by simpa using mul_dvd_mul h2p h2q) hmul_dvd
    exact hnot4 h4_dvd
  let e : ℕ := n.factorization p
  let m : ℕ := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  have hn_eq_m : n = p ^ e * m ^ 2 := by
    calc n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
          Nat.prod_primeFactors_pow_factorization hn0
      _ = p ^ e * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q :=
          (Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp_mem).symm
      _ = p ^ e * ∏ q ∈ n.primeFactors.erase p, (q ^ (n.factorization q / 2)) ^ 2 := by
          congr 1
          refine Finset.prod_congr rfl fun q hq => ?_
          rw [← pow_mul]
          congr 1
          obtain ⟨r, hr⟩ := heven_other q hq
          omega
      _ = p ^ e * m ^ 2 := by rw [Finset.prod_pow]
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have h3_ne_p : 3 ≠ p := by omega
  have h3_er : 3 ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨h3_ne_p, h3_mem⟩
  have h3_dvd_m : 3 ∣ m := by
    have h1 : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3
    obtain ⟨r, hr⟩ := heven_other 3 h3_er
    have hpos : n.factorization 3 / 2 ≠ 0 := by omega
    have h3_pow : 3 ∣ 3 ^ (n.factorization 3 / 2) := dvd_pow_self 3 hpos
    exact dvd_trans h3_pow (Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q / 2)) h3_er)
  obtain ⟨k, hk⟩ := h3_dvd_m
  have hn_eq : n = p ^ e * (3 * k) ^ 2 := by
    rw [hn_eq_m, hk]
  have hk_dvd_n : k ∣ n := by
    have h1 : k ∣ 3 * k := dvd_mul_left k 3
    have h2 : 3 * k ∣ (3 * k) ^ 2 := dvd_pow_self (3 * k) (by omega)
    have h3' : (3 * k) ^ 2 ∣ p ^ e * (3 * k) ^ 2 := dvd_mul_left _ _
    rw [hn_eq]
    exact dvd_trans h1 (dvd_trans h2 h3')
  have hk_odd : Odd k := odd_of_dvd_odd hk_dvd_n hodd
  have hp_not_dvd : ¬ p ∣ 3 * k := by
    rw [← hk]
    intro hpm
    obtain ⟨q, hq_er, hpq_pow⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpm
    have hq_ne_p : q ≠ p := (Finset.mem_erase.mp hq_er).1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_er).2
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hpq_pow
    have heq_pq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    exact hq_ne_p heq_pq.symm
  have hk_not5 : ¬ 5 ∣ k := by
    intro h5k
    have h5n : 5 ∣ n := dvd_trans h5k hk_dvd_n
    have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5n, hn0⟩
    exact (h5 5 h5_mem).1 rfl
  obtain ⟨hp5, hpe5⟩ := h5 p hp_mem
  exact ⟨p, e, k, hp, hp_e_mod4.1, hp5, hp_e_mod4.2, hk_odd, hp_not_dvd, hk_not5, hn_eq, hpe5⟩
