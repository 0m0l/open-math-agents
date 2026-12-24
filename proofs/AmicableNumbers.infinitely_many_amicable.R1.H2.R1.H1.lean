import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1

/-!
# Proof of `AmicableNumbers.infinitely_many_amicable.R1.H2.R1.H1`

Exhibits the classical Thabit ibn Qurra amicable pair `(a, b) = (9363584, 9437056)`
(for `k = 7`, `p = 191`, `q = 383`, `r = 73727`), proved symbolically via multiplicativity
of `σ 1` on `2^k * p * q` and `2^k * r`, discharging all `N ≤ 1000000`.
-/

namespace OMA.AmicableR1H2R1H1Proof

open scoped ArithmeticFunction.sigma

private lemma sigma_one_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have hgeom : ∑ i ∈ Finset.range (k + 1), 2 ^ i = 2 ^ (k + 1) - 1 := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      omega
  exact hgeom

private lemma thabit_pair {k p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r) (hpq : p ≠ q)
    (h1 : (2 ^ (k + 1) - 1) * (p + 1) * (q + 1) = 2 ^ k * p * q + 2 ^ k * r)
    (h2 : (2 ^ (k + 1) - 1) * (r + 1) = 2 ^ k * p * q + 2 ^ k * r) :
    σ 1 (2 ^ k * p * q) = 2 ^ k * p * q + 2 ^ k * r ∧
    σ 1 (2 ^ k * r) = 2 ^ k * p * q + 2 ^ k * r := by
  have hc_2p : Nat.Coprime (2 ^ k) p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow_left k
  have hc_2q : Nat.Coprime (2 ^ k) q :=
    ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left k
  have hc_2r : Nat.Coprime (2 ^ k) r :=
    ((Nat.coprime_primes Nat.prime_two hr).mpr (by omega)).pow_left k
  have hc_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hc_2pq : Nat.Coprime (2 ^ k * p) q := hc_2q.mul_left hc_pq
  have hsp : σ 1 p = p + 1 := by
    simpa [pow_one, Finset.sum_range_succ, add_comm] using
      ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := 1) hp
  have hsq : σ 1 q = q + 1 := by
    simpa [pow_one, Finset.sum_range_succ, add_comm] using
      ArithmeticFunction.sigma_one_apply_prime_pow (p := q) (i := 1) hq
  have hsr : σ 1 r = r + 1 := by
    simpa [pow_one, Finset.sum_range_succ, add_comm] using
      ArithmeticFunction.sigma_one_apply_prime_pow (p := r) (i := 1) hr
  constructor
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc_2pq,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc_2p,
      sigma_one_two_pow, hsp, hsq, h1]
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc_2r,
      sigma_one_two_pow, hsr, h2]

private lemma prime_191 : Nat.Prime 191 := by norm_num
private lemma prime_383 : Nat.Prime 383 := by norm_num
private lemma prime_73727 : Nat.Prime 73727 := by norm_num

end OMA.AmicableR1H2R1H1Proof

theorem OMA.solution : OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1.H1 := by
  intro N _ hN
  have hpair := OMA.AmicableR1H2R1H1Proof.thabit_pair (k := 7) (p := 191) (q := 383) (r := 73727)
    OMA.AmicableR1H2R1H1Proof.prime_191 OMA.AmicableR1H2R1H1Proof.prime_383
    OMA.AmicableR1H2R1H1Proof.prime_73727 (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num)
  refine ⟨2 ^ 7 * 191 * 383, 2 ^ 7 * 73727, by omega, by norm_num, hpair.1, hpair.2⟩
