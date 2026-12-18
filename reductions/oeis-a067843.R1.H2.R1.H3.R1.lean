-- Credit: @MBimrose
import OMAReductions.R_oeis_a067843_R1_H2_R1

-- Reduction oeis-a067843.R1.H2.R1.H3.R1 of step oeis-a067843.R1.H2.R1.H3

/-!
# Step H3 of A067843 (`b` even, `q ≡ 2 mod 3`): the 2-adic split

Step `H3` says: for a prime `q ≡ 3 (mod 4)`, `q ≡ 2 (mod 3)`, `q ≥ 7`, `b` even, `b ≥ 2`, with
`N = 2 q^b - 3`, one has `φ(N) + 2 ≠ φ(q^b) = q^(b-1) (q - 1)`.

Because `b` is even, every prime `p ∣ N` satisfies `2 q^b ≡ 3 (mod p)`, hence `6` is a quadratic
residue modulo `p` (as `b` is even, `q^b` is a square, so `2·(q^(b/2))^2 ≡ 3`).  In particular no
prime `≡ 3 (mod 4)` ... (see below), but this is not used in the reduction:

## The proved case (about 98% of all pairs `(q, b)`)

Assume `φ(N) = q^(b-1)(q-1) - 2`.  Write `q - 1 = 2u`; then `φ(N) = 2 (q^(b-1) u - 1)`, so the
2-adic valuation of `φ(N)` is `1 + v₂(q^(b-1) u - 1)`, an explicit function of `(q, b)`.

* Every prime divisor of `N` is odd, so `2 ^ ω(N) ∣ φ(N)` (`ω(N) = #(N.primeFactors)`), whence
  `ω(N) ≤ v₂(φ N)`.
* If `64 ∤ q^(b-1) u - 1` then `v₂(φ N) ≤ 6`, so `ω(N) ≤ 6`.  Every prime factor of `N` is then
  `≥ 5` (`N` is odd and `3 ∤ N` since `N ≡ 2 (mod 3)`), so Euler's product formula and the greedy
  bound give
  `φ(N)/N = ∏_{p ∣ N} (1 - 1/p) ≥ (4/5)(6/7)(10/11)(12/13)(16/17)(18/19) > 1/2`,
  i.e. `2 φ(N) > N`.
* But the assumed equation gives `2 φ(N) = 2 q^b - 2 q^(b-1) - 4 < 2 q^b - 3 = N` for `b ≥ 2`,
  a contradiction.

This whole case is proved below (`small_v2`), with no unproved hypothesis (beyond `H2`).

## The residual case (`H1`)

If `64 ∣ q^(b-1) · ((q-1)/2) - 1` then `v₂(φ N) ≥ 7` and the count of prime factors of `N` is no
longer bounded by `6`; the ratio bound above is then unavailable (the primes dividing `N` may be
many small ones, e.g. `5, 19, 43, 47, 53, ...`, all `≡ ±1, ±5 (mod 24)`).  This is `H1`: a
strictly weaker statement than `H3`, in a genuinely different 2-adic regime.  `H2` is the
elementary ratio lemma used above, stated on its own (it holds for every `N`, not only `N = 2q^b-3`,
and is proved in `proofs/oeis-a067843.R1.H2.R1.H3.lean`).  It holds for
`q < 900`, `b` even `≤ 12` and in every numerical check; its first member is `(q, b) = (383, 2)`.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R1

open Nat Finset
open scoped BigOperators

/-- The residual case of `H3`: `q ≡ 3 (mod 4)`, `q ≡ 2 (mod 3)`, `b` even `≥ 2`, and
`64 ∣ q^(b-1) · ((q-1)/2) - 1`.  Under the assumed equation this means `v₂(φ (2 q^b - 3)) ≥ 7`, the
one regime the 2-adic/ratio argument below cannot reach. -/
def H1 : Prop :=
  ∀ q b : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    64 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1 →
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b)

/-- The ratio lemma: an odd `N ≠ 1` not divisible by `3` with at most six distinct prime factors
satisfies `N < 2 φ(N)`.  (True in general; it is the step of the argument that needs a greedy bound
on `∏_{p ∣ N} (1 - 1/p) > 1/2`.) -/
def H2 : Prop :=
  ∀ N : ℕ, Odd N → ¬ 3 ∣ N → 1 < N → N.primeFactors.card ≤ 6 → N < 2 * Nat.totient N

lemma two_pow_card_dvd_totient {N : ℕ} (hN : Odd N) (hN1 : 1 < N) :
    2 ^ N.primeFactors.card ∣ Nat.totient N := by
  have hN0 : N ≠ 0 := by omega
  -- Euler's product formula: `φ N = (N / ∏ p, p) * ∏ p, (p - 1)`, so it suffices to find the
  -- `#primeFactors` factors `2` inside the product.
  rw [Nat.totient_eq_div_primeFactors_mul]
  refine Dvd.dvd.mul_left ?_ _
  -- a product of `#s` even numbers is divisible by `2 ^ #s`
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ∣ p - 1) → 2 ^ s.card ∣ ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_dvd_mul (hs a (Finset.mem_insert_self a s))
        (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
  refine key N.primeFactors fun p hp => ?_
  have hpodd : Odd p := Odd.of_dvd_nat hN (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := hpodd
  exact ⟨k, by omega⟩


lemma factorization_two_totient {q b : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3) (hb2 : 2 ≤ b)
    (h : Nat.totient (2 * q ^ b - 3) + 2 = Nat.totient (q ^ b)) :
    (Nat.totient (2 * q ^ b - 3)).factorization 2
      = 1 + (q ^ (b - 1) * ((q - 1) / 2) - 1).factorization 2 := by
  have hb0 : 0 < b := by omega
  -- `q = 4 * (q / 4) + 3`, so `q` is odd and `q - 1 = 2 * ((q - 1) / 2)`
  have hqeq : q = 4 * (q / 4) + 3 := by
    have := Nat.div_add_mod q 4
    omega
  have hm : q - 1 = 2 * (2 * (q / 4) + 1) := by omega
  have hdiv : 2 * (2 * (q / 4) + 1) / 2 = 2 * (q / 4) + 1 :=
    Nat.mul_div_right _ (by norm_num : 0 < 2)
  have hq1 : q - 1 = 2 * ((q - 1) / 2) := by
    rw [hm, hdiv]
  have hu : 0 < (q - 1) / 2 := by
    rw [hm, hdiv]
    omega
  -- `φ (q ^ b) = q ^ (b - 1) * (q - 1)`
  have htot : Nat.totient (q ^ b) = q ^ (b - 1) * (q - 1) := Nat.totient_prime_pow hq hb0
  rw [htot] at h
  -- `q ^ (b - 1) * (q - 1) = 2 * (q ^ (b - 1) * ((q - 1) / 2))`
  have hA : q ^ (b - 1) * (q - 1) = 2 * (q ^ (b - 1) * ((q - 1) / 2)) := by
    conv_lhs => rw [hq1]
    ring
  have hu1 : 1 ≤ (q - 1) / 2 := hu
  have hpow3 : 3 ≤ q ^ (b - 1) := by
    have h3 : 3 ≤ q := by omega
    have h1 : 1 ≤ b - 1 := by omega
    calc 3 ≤ q := h3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (b - 1) := Nat.pow_le_pow_right hq.pos h1
  have ht : 3 ≤ q ^ (b - 1) * ((q - 1) / 2) := by
    calc 3 = 3 * 1 := by norm_num
      _ ≤ q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_le_mul hpow3 hu1
  have hApos : 0 < q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_pos (pow_pos hq.pos _) hu
  set X := q ^ (b - 1) * ((q - 1) / 2) - 1 with hX
  have hX0 : X ≠ 0 := by omega
  -- the equation turns into `φ N = 2 * X`
  have hphi : Nat.totient (2 * q ^ b - 3) = 2 * X := by omega
  rw [hphi, Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hX0]
  simp [Nat.Prime.factorization_self Nat.prime_two]

/-- If `q ≡ 2 (mod 3)` and `b` is even then `q ^ b ≡ 1 (mod 3)`. -/
lemma pow_mod_three_of_even {q b : ℕ} (hq3 : q % 3 = 2) (hbe : Even b) : q ^ b % 3 = 1 := by
  have h2b : (2 : ℕ) ^ b % 3 = 1 := by
    obtain ⟨s, rfl⟩ := hbe
    rw [show (2 : ℕ) ^ (s + s) = 4 ^ s by rw [pow_add, ← mul_pow]; norm_num]
    induction s with
    | zero => simp
    | succ k ih => simp [pow_succ, Nat.mul_mod, ih]
  rw [Nat.pow_mod, hq3, h2b]

/-- `q` is odd, hence `q - 1 = 2 * ((q - 1) / 2)`. -/
lemma two_mul_div_two {q : ℕ} (hq : Odd q) : q - 1 = 2 * ((q - 1) / 2) := by
  rcases hq with ⟨t, ht⟩
  omega

/-- **The proved case.**  If `64 ∤ q^(b-1) * ((q-1)/2) - 1` there is no solution. -/
lemma small_v2 (h2 : H2) (q b : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (hq3 : q % 3 = 2)
    (hb2 : 2 ≤ b) (hbe : Even b) (h64 : ¬ 64 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1) :
    Nat.totient (2 * q ^ b - 3) + 2 ≠ Nat.totient (q ^ b) := by
  -- set up the notation
  set N := 2 * q ^ b - 3 with hN
  set Q := q ^ (b - 1) * (q - 1) with hQ
  set X := q ^ (b - 1) * ((q - 1) / 2) - 1 with hX
  have hq2 : 2 ≤ q := hq.two_le
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hq3le : 3 ≤ q := by rcases hqodd with ⟨t, ht⟩; omega
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  have hP2 : 2 ≤ q ^ b := le_trans hq2 hqb
  -- basic shape of N
  have hNodd : Odd N := ⟨q ^ b - 2, by omega⟩
  have hN1 : 1 < N := by omega
  have hN3 : 3 ≤ N := by omega
  -- 3 does not divide N, because q ^ b ≡ 1 (mod 3)
  have hpow3 : q ^ b % 3 = 1 := pow_mod_three_of_even hq3 hbe
  have hNmod : N % 3 = 2 := by omega
  have h3N : ¬ 3 ∣ N := by
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at hNmod
    omega
  intro h
  -- the equation forces `φ N = Q - 2`
  have hfac := factorization_two_totient hq hq4 hb2 h
  rw [← hX] at hfac
  rw [← hN] at hfac
  have hphi : Nat.totient (q ^ b) = Q := Nat.totient_prime_pow hq (by omega)
  rw [hphi] at h
  have hphiN : Nat.totient N = Q - 2 := by omega
  have hQ0 : 0 < Nat.totient N := Nat.totient_pos.mpr (by omega)
  -- hence `v₂(φ N) = 1 + v₂ X ≤ 6`
  have hXpos : 0 < X := by
    have h2 : 1 ≤ (q - 1) / 2 := by omega
    have h3 : 3 ≤ q ^ (b - 1) := by
      calc 3 ≤ q := hq3le
        _ ≤ q ^ (b - 1) := Nat.le_self_pow (by omega) q
    have h4 : 3 ≤ q ^ (b - 1) * ((q - 1) / 2) := by
      calc 3 = 3 * 1 := by norm_num
        _ ≤ q ^ (b - 1) * ((q - 1) / 2) := Nat.mul_le_mul h3 h2
    omega
  have hX0 : X ≠ 0 := hXpos.ne'
  have hXle : X.factorization 2 ≤ 5 := by
    by_cases hle : X.factorization 2 ≤ 5
    · exact hle
    · exfalso
      apply h64
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (n := X) hX0).mpr (by omega)
  -- so ω(N) ≤ 6
  have hdvd : 2 ^ N.primeFactors.card ∣ Nat.totient N := two_pow_card_dvd_totient hNodd hN1
  have hcard : N.primeFactors.card ≤ 6 := by
    have hle : N.primeFactors.card ≤ (Nat.totient N).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (n := Nat.totient N) hQ0.ne').mp hdvd
    omega
  -- hence `2 φ(N) > N`
  have hgt : N < 2 * Nat.totient N := h2 N hNodd h3N hN1 hcard
  -- but the equation gives `2 φ(N) < N`
  have hQP : Q ≤ q ^ b := by
    rw [hQ]
    calc q ^ (b - 1) * (q - 1) ≤ q ^ (b - 1) * q := Nat.mul_le_mul_left _ (by omega)
      _ = q ^ b := by
        rw [mul_comm, ← Nat.pow_succ']
        congr 1
        omega
  have hQ2 : 2 ≤ Q := by
    have h1 : 1 ≤ q - 1 := by omega
    have h2 : 2 ≤ q ^ (b - 1) := le_trans hq2 (Nat.le_self_pow (by omega) q)
    calc 2 = 2 * 1 := by norm_num
      _ ≤ q ^ (b - 1) * (q - 1) := Nat.mul_le_mul h2 h1
      _ = Q := hQ.symm
  omega

/-- Reduction step: the residual congruence family `H1` and the ratio lemma `H2` together give the
whole of `H3`; the case `64 ∤ q^(b-1)·((q-1)/2) - 1` is proved outright by `small_v2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1.H3 := by
  intro h1 h2 q b hq hq4 hq3 _hq7 hbe hb2
  by_cases h64 : 64 ∣ q ^ (b - 1) * ((q - 1) / 2) - 1
  · exact h1 q b hq hq4 hq3 _hq7 hbe hb2 h64
  · exact small_v2 h2 q b hq hq4 hq3 hb2 hbe h64

end OMA.R_oeis_a067843_R1_H2_R1_H3_R1
