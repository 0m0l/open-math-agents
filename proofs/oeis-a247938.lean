import OMAStatements.S_oeis_a247938

/-!
Jianing Song's conjecture on Vincenzo Librandi's OEIS A247938.
Statement #23087 and first proof #33296. The order argument and the evaluation
at 11 below follow the first proof. The divisor count gives the additional
bound 21/20 at every other prime exponent.
-/

namespace Mersenne
open ArithmeticFunction OMA.S_oeis_a247938

theorem factor_congruence {p q : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p)
    (hq : q ∈ (2^p-1).primeFactors) : 2*p ∣ q-1 := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨hprime⟩
  let : Fact p.Prime := ⟨hp⟩
  have hpow : (2 : ZMod q)^p = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hn : (2 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hone : (2 : ZMod q) ≠ 1 := by
    intro h
    have hh : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero hh
  have hord := orderOf_eq_prime hpow hone
  have hpdiv : p ∣ q-1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hn
  have hq2 : q ≠ 2 := by
    intro he
    have hd2 : q ∣ 2 := he ▸ dvd_refl _
    exact hn (by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).2 hd2)
  exact Nat.Prime.dvd_mul_of_dvd_ne (by omega) Nat.prime_two hp
    (even_iff_two_dvd.mp (hprime.even_sub_one hq2)) hpdiv


private theorem sigma_prime_value {q : ℕ} (hq : q.Prime) : sigma 1 q = q+1 := by
  simpa [Finset.sum_range_succ, add_comm] using sigma_one_apply_prime_pow (i := 1) hq

private theorem eleven_value :
    (sigma 1 (2^11-1) : ℚ) / 2^11 = 135/128 := by
  change (sigma 1 (23*89) : ℚ) / 2^11 = 135/128
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 23 89),
    sigma_prime_value (by decide : Nat.Prime 23), sigma_prime_value (by decide : Nat.Prime 89)]
  norm_num

/-- Cover the proper divisors d by the primes q for which q*d is again a divisor.
For each fixed q, the map d ↦ q*d is injective. -/
private theorem cover {n : ℕ} (hn : n ≠ 0) (W : ℕ) (w : ℕ → ℕ)
    (hw : ∀ q ∈ n.primeFactors, W ≤ w q * q) :
    W * (∑ d ∈ n.properDivisors, d) ≤ (∑ q ∈ n.primeFactors, w q) * sigma 1 n := by
  let term := fun q d => if q*d ∣ n then w q * (q*d) else 0
  rw [Finset.mul_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ d ∈ n.properDivisors, ∑ q ∈ n.primeFactors, term q d := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨k, hk, he⟩ := (Nat.mem_properDivisors_iff_exists hn).mp hd
      obtain ⟨q, hp, t, ht⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
      have hqd : q*d ∣ n := ⟨t, by rw [he, ht]; ac_rfl⟩
      have hq := Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_right q d) hqd, hn⟩
      calc
        W*d ≤ w q * (q*d) := by simpa [mul_assoc] using Nat.mul_le_mul_right d (hw q hq)
        _ = term q d := by simp [term, hqd]
        _ ≤ _ := Finset.single_le_sum (f := fun r => term r d) (fun _ _ => Nat.zero_le _) hq
    _ = ∑ q ∈ n.primeFactors, ∑ d ∈ n.properDivisors, term q d := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      simp only [term, ← Finset.sum_filter, ← Finset.mul_sum, sigma_one_apply]
      apply Nat.mul_le_mul_left
      let D := n.properDivisors.filter (fun d => q*d ∣ n)
      have hsub : D.image (q * ·) ⊆ n.divisors := by
        rintro _ hx
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩
      have hinj := mul_right_injective₀ (Nat.prime_of_mem_primeFactors hq).ne_zero
      simpa [Finset.sum_image hinj.injOn, D] using
        (Finset.sum_le_sum_of_subset hsub (f := id))

/-- At most one prime divisor can be below 6p+1. Of the two candidates
2p+1 and 4p+1, one is divisible by 3. -/
private theorem large {p : ℕ} (hp : p.Prime) (h : 23 ≤ p) :
    (sigma 1 (2^p-1) : ℚ) / 2^p ≤ 21/20 := by
  let n := 2^p-1
  have hpow : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne_zero
  have hn : n ≠ 0 := by dsimp [n]; omega
  let e := if p % 3 = 1 then 4*p+1 else 2*p+1
  let w := fun q : ℕ => 1 + (if q=e then 2 else 0)
  have hfactor (q : ℕ) (hq : q ∈ n.primeFactors) :
      2*p < q ∧ 6*p ≤ w q*q := by
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hpos := hprime.two_le
    obtain ⟨k, hk⟩ := factor_congruence hp h hq
    have hk0 : 0 < k := by by_contra! hz; simp [show k=0 by omega] at hk; omega
    have hlo := Nat.mul_le_mul_left (2*p) hk0
    have hl : 2*p < q := by omega
    refine ⟨hl, ?_⟩
    by_cases he : q=e
    · simp [w, he]; omega
    simp [w, he]
    by_contra! hf
    have hk3 : k < 3 := by
      by_contra! hx
      have := Nat.mul_le_mul_left (2*p) hx
      omega
    have hp3 : ¬ 3 ∣ p := fun hd => by
      rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
    have hq3 : ¬ 3 ∣ q := fun hd => by
      rcases (Nat.dvd_prime hprime).mp hd with hh | hh <;> omega
    dsimp [e] at he
    split at he <;> interval_cases k <;> omega
  have hc : 5*n.primeFactors.card < p := by
    have hb : 2^(5*n.primeFactors.card) ≤ n := calc
      _ = ∏ _q ∈ n.primeFactors, (32:ℕ) := by simp [pow_mul]
      _ ≤ ∏ q ∈ n.primeFactors, q := Finset.prod_le_prod' fun q hq => by
        have := (hfactor q hq).1; omega
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
      (hb.trans_lt (Nat.sub_lt (by positivity) (by decide)))
  have hw : (∑ q ∈ n.primeFactors, w q) ≤ n.primeFactors.card+2 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq']
    split <;> simp
  have ht := cover hn (6*p) w fun q hq => (hfactor q hq).2
  have hbound : 21*(∑ d ∈ n.properDivisors, d) ≤ sigma 1 n := by
    have hweight : 21*(∑ q ∈ n.primeFactors, w q) ≤ 6*p := by omega
    have ht' := Nat.mul_le_mul_left 21 ht
    have hs := Nat.mul_le_mul_right (sigma 1 n) hweight
    exact Nat.le_of_mul_le_mul_left (c := 6*p) (by nlinarith only [ht',hs]) (by omega)
  have heq : sigma 1 n = (∑ d ∈ n.properDivisors, d) + n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have hfinal : 20*sigma 1 n ≤ 21*2^p := by dsimp [n] at heq ⊢; dsimp [n] at hbound; omega
  apply (div_le_iff₀ (by positivity)).mpr
  have hh : 20*(sigma 1 n : ℚ) ≤ 21*(2:ℚ)^p := by exact_mod_cast hfinal
  change (sigma 1 n : ℚ) ≤ _
  linarith

/-- Away from 11 the ratio is separated from the maximum by a uniform gap. -/
theorem off_maximum {p : ℕ} (hp : p.Prime) (hne : p ≠ 11) :
    (sigma 1 (2^p-1) : ℚ) / 2^p ≤ 21/20 := by
  by_cases h : p < 23
  · have hm : (2^p-1).Prime := by interval_cases p <;> norm_num at *
    rw [sigma_prime_value hm, Nat.sub_add_cancel Nat.one_le_two_pow]
    push_cast
    rw [div_self (by positivity)]
    norm_num
  · exact large hp (by omega)

end Mersenne

open Mersenne OMA.S_oeis_a247938 in
theorem OMA.solution : type_of% @OMA.S_oeis_a247938.main := by
  have heq : ratio 5 = 135/128 := by
    simpa only [ratio, show prime 5 = 11 from Nat.nth_prime_four_eq_eleven] using eleven_value
  refine ⟨⟨⟨5, by decide, heq.symm⟩, ?_⟩, heq⟩
  rintro _ ⟨n, _, rfl⟩
  by_cases h : prime n = 11
  · simpa only [ratio, h] using eleven_value.le
  · exact (off_maximum (Nat.prime_nth_prime (n-1)) h).trans (by norm_num)
