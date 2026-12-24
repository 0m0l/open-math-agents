import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1

/-
# Euler's Decomposition of Odd Perfect Numbers (`PerfectNumbers.odd_perfect_number.lower_bound.R2.H2.R1.H1`)

Proves `OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1.H1`: every odd perfect
number `n` has the form `n = q ^ k * m ^ 2` with `q` prime, `q % 4 = 1`, `k % 4 = 1`, and
`¬ q ∣ m`.

## Proof Outline
1. From `Nat.Perfect n`, `σ(n) = 2 * n`. Since `n` is odd, `2 ∣ σ(n)` and `¬ 4 ∣ σ(n)`.
2. Multiplicativity of `σ = ArithmeticFunction.sigma 1` over the prime-power factorization
   `n = ∏_{p ∈ n.primeFactors} p ^ (n.factorization p)` gives
   `σ(n) = ∏_{p ∈ n.primeFactors} σ(p ^ (n.factorization p))`.
3. For any odd prime `p` and exponent `e`, `σ(p ^ e) = ∑_{j ≤ e} p ^ j` satisfies:
   - `σ(p ^ e) % 2 = (e + 1) % 2`, so `2 ∣ σ(p ^ e) ↔ Odd e`;
   - if `p % 4 = 3` and `Odd e`, then `4 ∣ σ(p ^ e)`;
   - if `p % 4 = 1`, then `σ(p ^ e) % 4 = (e + 1) % 4`.
4. Since `2 ∣ σ(n)` and `¬ 4 ∣ σ(n)`, exactly one prime factor `q` of `n` has odd exponent
   `k = n.factorization q`, which forces `q % 4 = 1`, `k % 4 = 1`, and even exponent for
   every other prime factor `p ≠ q`, yielding `n = q ^ k * m ^ 2` with `¬ q ∣ m`.
-/

namespace OMA.Proof_PerfectNumbers_R2_H2_R1_H1

open Nat Finset

private lemma sigma_one_eq_two_mul_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    ArithmeticFunction.sigma 1 n = 2 * n := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsum : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [hperf.1] at hsum
  omega

private lemma sigma_prime_pow_eq_sum {p e : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  simpa using ArithmeticFunction.sigma_apply_prime_pow hp (k := 1) (i := e)

private lemma sum_pow_mod_two {p : ℕ} (hp : Odd p) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), p ^ j) % 2 = (e + 1) % 2 := by
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp hp
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hp2, one_pow]
      rfl
    rw [hpow]
    omega

private lemma sum_pow_mod_four_of_mod_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), p ^ j) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 4 = 1 := by
      rw [Nat.pow_mod, hp, one_pow]
      rfl
    rw [hpow]
    omega

private lemma four_dvd_sum_pow_of_mod_three_odd {p : ℕ} (hp : p % 4 = 3) {e : ℕ} (he : Odd e) :
    4 ∣ ∑ j ∈ Finset.range (e + 1), p ^ j := by
  obtain ⟨t, rfl⟩ := he
  induction t with
  | zero =>
    change 4 ∣ ∑ j ∈ Finset.range 2, p ^ j
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]
    omega
  | succ t ih =>
    have h1 : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hfac : p ^ (2 * t + 1 + 1) + p ^ (2 * t + 1 + 1 + 1) = p ^ (2 * t + 2) * (1 + p) := by
      rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, pow_succ]
      ring
    rw [hfac]
    exact dvd_mul_of_dvd_right (by omega : 4 ∣ 1 + p) _

private lemma sigma_prod_prime_pow (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) :
    ArithmeticFunction.sigma 1 (∏ p ∈ s, p ^ f p) =
      ∏ p ∈ s, ArithmeticFunction.sigma 1 (p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop : Nat.Coprime (p ^ f p) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
      have hr_prime : r.Prime := hs r (Finset.mem_insert_of_mem hr)
      have hne : p ≠ r := fun h => hp (h ▸ hr)
      exact ((Nat.coprime_primes hp_prime hr_prime).mpr hne).pow (f p) (f r)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))]

theorem euler_odd_perfect :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1.H1 := by
  intro n hodd hperf
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsig : ArithmeticFunction.sigma 1 n = 2 * n := sigma_one_eq_two_mul_of_perfect hperf
  have h2_dvd : 2 ∣ ArithmeticFunction.sigma 1 n := ⟨n, hsig⟩
  have h4_ndvd : ¬ 4 ∣ ArithmeticFunction.sigma 1 n := by
    rw [hsig]
    have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
    omega
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self hn_ne
  have hsig_prod : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [← hprod_eq]
    exact sigma_prod_prime_pow n.primeFactors (fun p => n.factorization p)
      (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have h2_prod : 2 ∣ ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) :=
    hsig_prod ▸ h2_dvd
  obtain ⟨q, hq_mem, hq_dvd2⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h2_prod
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hodd.of_dvd_nat hq_dvd_n
  set k : ℕ := n.factorization q
  have hk_odd : Odd k := by
    rw [sigma_prime_pow_eq_sum hq_prime] at hq_dvd2
    have hmod := sum_pow_mod_two hq_odd k
    have h0 : (∑ j ∈ Finset.range (k + 1), q ^ j) % 2 = 0 := Nat.mod_eq_zero_of_dvd hq_dvd2
    rw [Nat.odd_iff]
    omega
  have hq_sig_dvd : ArithmeticFunction.sigma 1 (q ^ k) ∣ ArithmeticFunction.sigma 1 n := by
    rw [hsig_prod]
    exact Finset.dvd_prod_of_mem _ hq_mem
  have hq_ndvd4 : ¬ 4 ∣ ArithmeticFunction.sigma 1 (q ^ k) :=
    fun h4 => h4_ndvd (h4.trans hq_sig_dvd)
  have hq_mod4 : q % 4 = 1 := by
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    by_contra hne
    have hq3 : q % 4 = 3 := by omega
    apply hq_ndvd4
    rw [sigma_prime_pow_eq_sum hq_prime]
    exact four_dvd_sum_pow_of_mod_three_odd hq3 hk_odd
  have hk_mod4 : k % 4 = 1 := by
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hmod := sum_pow_mod_four_of_mod_one hq_mod4 k
    rw [← sigma_prime_pow_eq_sum hq_prime] at hmod
    have hne0 : ArithmeticFunction.sigma 1 (q ^ k) % 4 ≠ 0 :=
      fun h0 => hq_ndvd4 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hother_even : ∀ p ∈ n.primeFactors.erase q, Even (n.factorization p) := by
    intro p hp_er
    have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp_er
    have hp_ne : p ≠ q := Finset.ne_of_mem_erase hp_er
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp_mem)
    have hmul_dvd : ArithmeticFunction.sigma 1 (q ^ k) *
        ArithmeticFunction.sigma 1 (p ^ n.factorization p) ∣ ArithmeticFunction.sigma 1 n := by
      rw [hsig_prod, ← Finset.mul_prod_erase _ _ hq_mem]
      exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ hp_er)
    have hp_ndvd2 : ¬ 2 ∣ ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
      intro hp2
      have h4 : 4 ∣ ArithmeticFunction.sigma 1 (q ^ k) *
          ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
        simpa using mul_dvd_mul hq_dvd2 hp2
      exact h4_ndvd (h4.trans hmul_dvd)
    have hmod := sum_pow_mod_two hp_odd (n.factorization p)
    rw [← sigma_prime_pow_eq_sum hp_prime] at hmod
    have hne0 : ArithmeticFunction.sigma 1 (p ^ n.factorization p) % 2 ≠ 0 :=
      fun h0 => hp_ndvd2 (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.even_iff]
    omega
  let m : ℕ := ∏ p ∈ n.primeFactors.erase q, p ^ (n.factorization p / 2)
  have hm_sq : m ^ 2 = ∏ p ∈ n.primeFactors.erase q, p ^ n.factorization p := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    have hev : Even (n.factorization p) := hother_even p hp
    have heq : n.factorization p / 2 * 2 = n.factorization p := by
      obtain ⟨t, ht⟩ := hev
      omega
    rw [heq]
  have hn_eq : n = q ^ k * m ^ 2 := by
    rw [hm_sq]
    conv_lhs => rw [← hprod_eq]
    rw [← Finset.mul_prod_erase _ _ hq_mem]
  have hq_ndvd_m : ¬ q ∣ m := by
    intro hq_dvd
    obtain ⟨p, hp_er, hqp⟩ := Prime.exists_mem_finset_dvd hq_prime.prime hq_dvd
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_er)
    have hp_ne : p ≠ q := Finset.ne_of_mem_erase hp_er
    have hqp' : q ∣ p := hq_prime.dvd_of_dvd_pow hqp
    exact hp_ne (((Nat.dvd_prime hp_prime).mp hqp').resolve_left hq_prime.ne_one).symm
  exact ⟨q, k, m, hq_prime, hq_mod4, hk_mod4, hq_ndvd_m, hn_eq⟩

end OMA.Proof_PerfectNumbers_R2_H2_R1_H1

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R2_H2_R1.H1 :=
  OMA.Proof_PerfectNumbers_R2_H2_R1_H1.euler_odd_perfect
