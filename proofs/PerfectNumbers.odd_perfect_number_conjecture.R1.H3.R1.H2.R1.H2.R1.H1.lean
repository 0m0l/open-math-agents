import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @Oceanswave

/-!
# Proof of `PerfectNumbers.odd_perfect_number_conjecture.R1.H3.R1.H2.R1.H2.R1.H1`

We prove Euler's 1747 structure theorem for odd perfect numbers:
1. For an odd perfect number `n`, `σ(n) = 2 * n` satisfies `2 ∣ σ(n)` and `¬ 4 ∣ σ(n)`.
2. Expanding `σ(n) = ∏_{q ∈ n.primeFactors} ∑_{i=0}^{v_q(n)} q ^ i` shows that exactly one
   prime factor `p` of `n` has an even divisor-sum factor `f p`, with `2 ∣ f p` and `¬ 4 ∣ f p`,
   while every other prime factor `q ≠ p` has `f q` odd.
3. For any odd `q`, `∑_{i=0}^k q ^ i ≡ k + 1 (mod 2)`, forcing `v_q(n)` to be even for all
   `q ≠ p` and `e = v_p(n)` to be odd.
4. Modulo `4`, if `p % 4 = 3` and `e` is odd then `4 ∣ ∑_{i=0}^e p ^ i`, contradicting `¬ 4 ∣ f p`;
   hence `p % 4 = 1`, which gives `∑_{i=0}^e p ^ i ≡ e + 1 (mod 4)`, forcing `e % 4 = 1`.
5. Taking `m = ∏_{q ∈ n.primeFactors.erase p} q ^ (v_q(n) / 2)` yields `n = p ^ e * m ^ 2` with
   `¬ p ∣ m` and `Odd m`.
-/

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact (hp.not_dvd_one h).elim
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

private lemma sum_pow_mod_two {q : ℕ} (hq : Odd q) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), q ^ i) % 2 = (k + 1) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : (q ^ (k + 1)) % 2 = 1 := Nat.odd_iff.mp (hq.pow)
    omega

private lemma sum_pow_mod_four_of_mod_four_three {q : ℕ} (hq : q % 4 = 3) (j : ℕ) :
    (∑ i ∈ Finset.range (2 * j + 2), q ^ i) % 4 = 0 := by
  induction j with
  | zero =>
    rw [show 2 * 0 + 2 = 0 + 1 + 1 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    omega
  | succ j ih =>
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : (q ^ (2 * j + 2) + q ^ (2 * j + 2 + 1)) % 4 = 0 := by
      have hfac : q ^ (2 * j + 2) + q ^ (2 * j + 2 + 1) = q ^ (2 * j + 2) * (1 + q) := by
        rw [pow_succ]
        ring
      rw [hfac, Nat.mul_mod]
      have h1q : (1 + q) % 4 = 0 := by omega
      rw [h1q, mul_zero, Nat.zero_mod]
    rw [add_assoc, Nat.add_mod, ih, hpair]

private lemma pow_mod_four_of_mod_four_one {q : ℕ} (hq : q % 4 = 1) (t : ℕ) :
    (q ^ t) % 4 = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih, hq]

private lemma sum_pow_mod_four_of_mod_four_one {q : ℕ} (hq : q % 4 = 1) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), q ^ i) % 4 = (k + 1) % 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow := pow_mod_four_of_mod_four_one hq (k + 1)
    omega

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n hperf hodd
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsigma : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [ArithmeticFunction.sigma_one_apply, ← Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos]
    exact hperf
  let f : ℕ → ℕ := fun q => ∑ i ∈ Finset.range (n.factorization q + 1), q ^ i
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n := by
    have h := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hn_ne
    rw [hsigma] at h
    rw [h]
    exact Finset.prod_congr rfl fun q _ =>
      Finset.sum_congr rfl fun i _ => by rw [mul_one]
  have hn_odd_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have h2_dvd : 2 ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [hprod]
    exact dvd_mul_right 2 n
  have h4_not_dvd : ¬ 4 ∣ ∏ q ∈ n.primeFactors, f q := by
    rw [hprod]
    intro h4
    have hmod : (2 * n) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4
    omega
  obtain ⟨p, hp_mem, hp_even⟩ := prime_dvd_finset_prod Nat.prime_two n.primeFactors f h2_dvd
  have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
  have hq_odd : ∀ q ∈ n.primeFactors, Odd q := by
    intro q hq
    have hdvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
    rw [Nat.odd_iff]
    by_contra hne
    have hq2 : 2 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hn2 : 2 ∣ n := dvd_trans hq2 hdvd
    have := Nat.dvd_iff_mod_eq_zero.mp hn2
    omega
  have hp_odd : Odd p := hq_odd p hp_mem
  have hp_not4 : ¬ 4 ∣ f p := fun h4 =>
    h4_not_dvd (dvd_trans h4 (Finset.dvd_prod_of_mem f hp_mem))
  let e : ℕ := n.factorization p
  have hfp_mod2 : (f p) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hp_even
  have he_odd : e % 2 = 1 := by
    have h := sum_pow_mod_two hp_odd e
    change (f p) % 2 = (e + 1) % 2 at h
    omega
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hp4 : p % 4 = 1 := by
    by_contra hne1
    have hp3 : p % 4 = 3 := by omega
    have he_eq : e + 1 = 2 * (e / 2) + 2 := by omega
    have h4 : (f p) % 4 = 0 := by
      change (∑ i ∈ Finset.range (e + 1), p ^ i) % 4 = 0
      rw [he_eq]
      exact sum_pow_mod_four_of_mod_four_three hp3 (e / 2)
    exact hp_not4 (Nat.dvd_iff_mod_eq_zero.mpr h4)
  have he4 : e % 4 = 1 := by
    have h4 := sum_pow_mod_four_of_mod_four_one hp4 e
    change (f p) % 4 = (e + 1) % 4 at h4
    have hfp_not4 : (f p) % 4 ≠ 0 := fun h0 => hp_not4 (Nat.dvd_iff_mod_eq_zero.mpr h0)
    omega
  have hother_even : ∀ q ∈ n.primeFactors.erase p, n.factorization q % 2 = 0 := by
    intro q hq
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hfq_not2 : ¬ 2 ∣ f q := by
      intro hq2
      have hsplit1 := Finset.mul_prod_erase n.primeFactors f hp_mem
      have hsplit2 := Finset.mul_prod_erase (n.primeFactors.erase p) f hq
      have hprod_dvd : f p * f q ∣ ∏ r ∈ n.primeFactors, f r := by
        rw [← hsplit1, ← hsplit2, ← mul_assoc]
        exact dvd_mul_right _ _
      have h4_pq : 4 ∣ f p * f q := by
        have hmul := mul_dvd_mul hp_even hq2
        exact hmul
      exact h4_not_dvd (dvd_trans h4_pq hprod_dvd)
    have hfq_mod2 : (f q) % 2 = 1 := by
      have hne0 : (f q) % 2 ≠ 0 := fun h0 => hfq_not2 (Nat.dvd_iff_mod_eq_zero.mpr h0)
      omega
    have h := sum_pow_mod_two (hq_odd q hq_mem) (n.factorization q)
    change (f q) % 2 = (n.factorization q + 1) % 2 at h
    omega
  let m : ℕ := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  have hn_eq : n = p ^ e * m ^ 2 := by
    have hfac : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors (fun q k => q ^ k)]
      exact Nat.prod_factorization_pow_eq_self hn_ne
    rw [← hfac, ← Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hp_mem]
    congr 1
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hev := hother_even q hq
    rw [← pow_mul, show n.factorization q / 2 * 2 = n.factorization q by omega]
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hdvd
    obtain ⟨q, hq, hpdvd⟩ := prime_dvd_finset_prod hp (n.primeFactors.erase p)
      (fun q => q ^ (n.factorization q / 2)) hdvd
    have hqp : p ∣ q := hp.dvd_of_dvd_pow hpdvd
    have hq_prime : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)).1
    rcases (Nat.dvd_prime hq_prime).mp hqp with hp1 | hpq
    · exact hp.ne_one hp1
    · exact (Finset.ne_of_mem_erase hq) hpq.symm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hne
    have hm2 : 2 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hn2 : 2 ∣ n := by
      rw [hn_eq, sq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hm2 m) (p ^ e)
    have := Nat.dvd_iff_mod_eq_zero.mp hn2
    omega
  exact ⟨p, e, m, hp, hp4, he4, hp_ndvd_m, hm_odd, hn_eq⟩
