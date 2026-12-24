import OMAReductions.R_oeis_a247838_R1

/-!
# oeis-a247838.R1.H1: sigma(k) a power of 2 forces k to be a product of distinct Mersenne primes

Classical argument, prime by prime (`S` is the set of prime factors of `k`).

* Key lemma, by well-founded recursion on `m`: if `1 < p` and `1 + p + ... + p ^ (m + 1) = 2 ^ j`
  then `m = 0`. The sum exceeds `1`, so `j ≥ 1` and the sum is even. For even `p` the sum is odd.
  For odd `p` the sum has the parity of its number `m + 2` of terms, so `m + 2 = c + c` and the
  sum is `(1 + p + ... + p ^ (c - 1)) * (1 + p ^ c)`: both factors are powers of 2, the first has
  `2` terms by recursion, and then `1 + p ^ 2` is a power of 2, impossible as it is `2 mod 4` and
  larger than `2`.
* For a prime `p ∣ k`, write `k = p ^ a * m` with `p ∤ m` (so `a ≥ 1`); multiplicativity gives
  `sigma(p ^ a) * sigma(m) = 2 ^ e`, so `sigma(p ^ a)` is a power of 2 and the key lemma gives
  `a = 1` and `p + 1 = 2 ^ j`.
* So every prime factor appears once (`k` is squarefree, the product of its prime factors) and
  is a Mersenne prime.
-/

section

open ArithmeticFunction Finset

lemma A247838_split (x c : ℕ) :
    ∑ i ∈ range (c + c), x ^ i = (∑ i ∈ range c, x ^ i) * (1 + x ^ c) := by
  simp [sum_range_add, pow_add, mul_add, sum_mul, mul_comm]

lemma A247838_two {a b m : ℕ} (h : a * b = 2 ^ m) : ∃ j ≤ m, a = 2 ^ j :=
  (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h)

lemma A247838_key {p m j : ℕ} (hp : 1 < p) (h : ∑ i ∈ range (m + 2), p ^ i = 2 ^ j) :
    m = 0 := by
  cases j
  · simp [sum_range_succ'] at h
    omega
  have := congrArg (· % 2) h
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' p <;> simp [sum_nat_mod, Nat.pow_mod] at this
  · simp [sum_range_succ'] at this
  obtain ⟨_ | _ | c, hc⟩ : Even (m + 2) := Nat.even_iff.2 (by omega)
  · omega
  · omega
  rw [hc, A247838_split] at h
  obtain ⟨a, -, ha⟩ := A247838_two h
  rw [mul_comm] at h
  obtain ⟨b, -, hb⟩ := A247838_two h
  obtain rfl := A247838_key hp ha
  rcases b with _ | _ | b <;> ring_nf at hb <;> omega

theorem OMA.solution : OMA.R_oeis_a247838_R1.H1 := by
  intro k e hk h
  have H : ∀ p, p.Prime → p ∣ k → ¬p * p ∣ k ∧ ∃ j, p = 2 ^ j - 1 := by
    intro p hp hpk
    obtain ⟨_ | a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.ne_one
    · simp_all
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hm).symm,
      sigma_one_apply_prime_pow hp] at h
    obtain ⟨j, -, hj⟩ := A247838_two h
    obtain rfl := A247838_key hp.one_lt hj
    simp [sum_range_succ] at hj
    exact ⟨by simpa [Nat.mul_dvd_mul_iff_left hp.pos] using hm, j, by omega⟩
  exact ⟨k.primeFactors, fun p hp ↦ let ⟨hp, hpk, _⟩ := Nat.mem_primeFactors.1 hp; ⟨hp, (H p hp hpk).2⟩,
    (Nat.prod_primeFactors_of_squarefree (Nat.squarefree_iff_prime_squarefree.2 fun p hp hpp ↦
      (H p hp (dvd_of_mul_left_dvd hpp)).1 hpp)).symm⟩
end
