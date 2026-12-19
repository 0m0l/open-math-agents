import OMAStatements.S_oeis_a349500
import Mathlib

-- Reduction oeis-a349500.R1 of oeis-a349500
-- Credit: @chinwas

/-!
# Ore's conjecture: an odd harmonic number `n > 1` is neither a prime power nor squarefree

`n` is harmonic (Ore) when `σ(n) ∣ n·τ(n)`; Ore conjectured that `1` is the only odd harmonic
number. This reduction proves two classical cases unconditionally:

1. **Prime powers** (`not_dvd_prime_pow`): `σ(p^a) ∤ p^a·(a + 1)` for every prime `p` and `a ≥ 1`.
   `σ(p^a) = 1 + p(1 + p + ⋯ + p^(a-1))` is coprime to `p^a`, so it would have to divide `a + 1`,
   but `a + 1 < p^a + 1 ≤ σ(p^a)`.
2. **Odd squarefree numbers** (`not_dvd_squarefree`): let `p` be the least prime factor of `n` and
   `n = p·m`. Every prime `q ∣ m` is odd, so `τ(q) = 2 ∣ q + 1 = σ(q)` and hence `τ(m) ∣ σ(m)`
   (`sigma_zero_dvd_sigma_one`). Then `(p + 1)·σ(m) ∣ 2p·m·τ(m)` gives `(p + 1)/2 ∣ m`. But
   `1 < (p + 1)/2 < p`, so `(p + 1)/2` has a prime factor smaller than the least prime factor of `n`.

What remains is an odd harmonic `n` that is not squarefree, with exactly two (`H1`) or at least
three (`H2`) distinct prime factors. `H1` is covered by a known theorem (announced by Pomerance in
1973, proved by Callan in 1992: a harmonic number with exactly two distinct prime factors is an even
perfect number); `H2` is the open core of the conjecture, and it contains the odd perfect number
problem.
-/

namespace OMA.R_oeis_a349500_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- An odd harmonic number that is not squarefree does not have exactly two distinct prime
factors. -/
def H1 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a349500.IsHarmonic n → Odd n → ¬ Squarefree n → n.primeFactors.card ≠ 2

/-- An odd harmonic number that is not squarefree has at most two distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a349500.IsHarmonic n → Odd n → ¬ Squarefree n → n.primeFactors.card < 3

section Proof

/-- `a < p ^ a` for `p ≥ 2`. -/
theorem lt_pow_of_two_le {p : ℕ} (hp : 2 ≤ p) : ∀ a : ℕ, a < p ^ a
  | 0 => by simp
  | a + 1 => by
    have ih := lt_pow_of_two_le hp a
    rw [pow_succ]
    nlinarith

/-- A prime power `p ^ a` with `a ≥ 1` is not harmonic: `σ(p^a) ∤ p^a·τ(p^a)`. -/
theorem not_dvd_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    ¬ σ 1 (p ^ a) ∣ p ^ a * σ 0 (p ^ a) := by
  intro h
  rw [sigma_zero_apply_prime_pow hp] at h
  set S := ∑ k ∈ range a, p ^ k with hSdef
  have hs : σ 1 (p ^ a) = p * S + 1 := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', hSdef, Finset.mul_sum, pow_zero]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hndvd : ¬ p ∣ σ 1 (p ^ a) := by
    rw [hs]
    intro hd
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p S)).1 hd
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hcop : Nat.Coprime (σ 1 (p ^ a)) (p ^ a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd hp).2 hndvd).symm
  have hd : σ 1 (p ^ a) ∣ a + 1 := hcop.dvd_of_dvd_mul_left h
  have hle : σ 1 (p ^ a) ≤ a + 1 := Nat.le_of_dvd (by omega) hd
  have hS : p ^ (a - 1) ≤ S := by
    rw [hSdef]
    exact Finset.single_le_sum (f := fun k => p ^ k) (fun k _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hpa : p * p ^ (a - 1) = p ^ a := by
    rw [← pow_succ']
    congr 1
    omega
  have hlt : a < p ^ a := lt_pow_of_two_le hp.two_le a
  have hmul : p * p ^ (a - 1) ≤ p * S := Nat.mul_le_mul_left p hS
  omega

/-- For odd squarefree `m`, `τ(m) ∣ σ(m)`: at each prime `q ∣ m`, `τ(q) = 2 ∣ q + 1 = σ(q)`. -/
theorem sigma_zero_dvd_sigma_one {m : ℕ} (hm : Squarefree m) (hodd : Odd m) :
    σ 0 m ∣ σ 1 m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [IsMultiplicative.multiplicative_factorization (σ 0) isMultiplicative_sigma hm0,
    IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hm0]
  simp only [Finsupp.prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  rw [Nat.support_factorization] at hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hk : m.factorization q = 1 := by
    have h1 := hm.natFactorization_le_one q
    have h2 : m.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hq
    omega
  rw [hk, sigma_zero_apply_prime_pow hqp, sigma_one_apply_prime_pow hqp, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  obtain ⟨r, hr⟩ := hodd.of_dvd_nat hqm
  exact ⟨r + 1, by omega⟩

/-- An odd squarefree number `n > 1` is not harmonic. -/
theorem not_dvd_squarefree {n : ℕ} (hn : Squarefree n) (hodd : Odd n) (h1 : 1 < n) :
    ¬ σ 1 n ∣ n * σ 0 n := by
  intro h
  have hpp : n.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd n
  have hmin : ∀ q, 2 ≤ q → q ∣ n → n.minFac ≤ q := fun q hq hd => Nat.minFac_le_of_dvd hq hd
  set p := n.minFac with hpdef
  -- `p ∤ m`, since `n = p * m` is squarefree
  have hpm : ¬ p ∣ m := by
    rintro ⟨k, rfl⟩
    have hpp2 : p * p ∣ n := ⟨k, by rw [hm]; ring⟩
    exact hpp.one_lt.ne' (Nat.isUnit_iff.1 (hn p hpp2))
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpp).2 hpm
  have hmsq : Squarefree m := by
    rw [hm] at hn
    exact hn.of_mul_right
  have hmodd : Odd m := hodd.of_dvd_nat ⟨p, by rw [hm, mul_comm]⟩
  have hpodd : Odd p := hodd.of_dvd_nat ⟨m, hm⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm; omega)
  -- `σ` and `τ` of `n = p * m`
  have hσp : σ 1 p = p + 1 := by
    have h' := sigma_one_apply_prime_pow (i := 1) hpp
    rw [pow_one] at h'
    rw [h', Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hτp : σ 0 p = 2 := by
    have h' := sigma_zero_apply_prime_pow (i := 1) hpp
    rw [pow_one] at h'
    omega
  have hs1 : σ 1 n = (p + 1) * σ 1 m := by
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, hσp]
  have hs0 : σ 0 n = 2 * σ 0 m := by
    rw [hm, isMultiplicative_sigma.map_mul_of_coprime hcop, hτp]
  obtain ⟨t, ht⟩ := sigma_zero_dvd_sigma_one hmsq hmodd
  have hτ : 0 < σ 0 m := by
    rw [sigma_zero_apply]
    exact Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hm0.ne'⟩
  rw [hs1, hs0, ht] at h
  -- cancel `τ(m)`: `(p + 1) ∣ 2 * (p * m)`
  have h' : σ 0 m * ((p + 1) * t) ∣ σ 0 m * (2 * (p * m)) := by
    have e1 : (p + 1) * (σ 0 m * t) = σ 0 m * ((p + 1) * t) := by ring
    have e2 : n * (2 * σ 0 m) = σ 0 m * (2 * (p * m)) := by rw [hm]; ring
    rwa [e1, e2] at h
  have h2 : (p + 1) * t ∣ 2 * (p * m) := Nat.dvd_of_mul_dvd_mul_left hτ h'
  have h3 : p + 1 ∣ 2 * (p * m) := dvd_trans (dvd_mul_right _ _) h2
  obtain ⟨c, hc⟩ := hpodd
  have hp2 := hpp.two_le
  have h4 : c + 1 ∣ p * m := by
    have h22 : 2 * (c + 1) ∣ 2 * (p * m) := by
      rw [show 2 * (c + 1) = p + 1 by omega]
      exact h3
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h22
  -- `(p + 1)/2 = c + 1` is coprime to `p`, so it divides `m`
  have hnd : ¬ p ∣ c + 1 := fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hcop2 : Nat.Coprime (c + 1) p := ((Nat.Prime.coprime_iff_not_dvd hpp).2 hnd).symm
  have h5 : c + 1 ∣ m := hcop2.dvd_of_dvd_mul_left h4
  -- the least prime factor of `c + 1` divides `n` and is smaller than `p`
  have hr : (c + 1).minFac ∣ n := by
    rw [hm]
    exact (dvd_trans (Nat.minFac_dvd _) h5).mul_left p
  have hle1 : p ≤ (c + 1).minFac := hmin _ (Nat.minFac_prime (by omega)).two_le hr
  have hle2 : (c + 1).minFac ≤ c + 1 := Nat.minFac_le (by omega)
  omega

end Proof

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349500.main := by
  intro h1 h2 n hn hodd
  have hdvd : σ 1 n ∣ n * σ 0 n := by
    have h' := hn.2
    rwa [← sigma_one_apply, ← sigma_zero_apply] at h'
  by_contra hne
  have h1n : 1 < n := by
    have := hn.1
    omega
  by_cases hsq : Squarefree n
  · exact not_dvd_squarefree hsq hodd h1n hdvd
  have hc0 : 0 < n.primeFactors.card := Finset.card_pos.2 (Nat.nonempty_primeFactors.2 h1n)
  rcases (by omega : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨
      3 ≤ n.primeFactors.card) with hc | hc | hc
  · -- `n` is a prime power
    obtain ⟨p, hpf⟩ := Finset.card_eq_one.1 hc
    have hpp : p.Prime :=
      Nat.prime_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_singleton_self p)
    have hpow : n = p ^ n.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {d} hd hdn => by
        have hmem : d ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hd, hdn, by omega⟩
        rw [hpf] at hmem
        exact Finset.mem_singleton.1 hmem)
    set a := n.primeFactorsList.length with ha
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · rw [h0, pow_zero] at hpow
        omega
      · exact h0
    rw [hpow] at hdvd
    exact not_dvd_prime_pow hpp ha0 hdvd
  · exact h1 n hn hodd hsq hc
  · have := h2 n hn hodd hsq
    omega

end OMA.R_oeis_a349500_R1
