import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1
import Mathlib

-- Reduction Erdos891.erdos_891.variants.case_k_2.R1.H3.R1.H1.R1 of step Erdos891.erdos_891.variants.case_k_2.R1.H3.R1.H1
-- Credit: @poyih

/-!
# Erdős 891, `k = 2`: the window `[M - 3, M + 3)` for `M = 9 r ^ 4`, modulo `7`, `13` and almost every prime (2-adic lifting)

The step asks that, for large `M = 2 ^ a 3 ^ b` with `a ≡ 0` and `b ≡ 2 (mod 4)`, one of
`M - 3, ..., M + 2` has at least `3` distinct prime factors. Write `M = N ^ 2` with
`N = 2 ^ (a / 2) 3 ^ (b / 2)`, so `2 ∣ N` and `3 ∣ N`.

Key remark: `M / 2 - 1`, `M / 3 - 1` and `N - 1` are all `≡ 2 (mod 3)`, so none of them is a power
of a prime `p ≡ 1 (mod 3)`. Hence if such a `p` divides one of them, it has two prime factors
(`two_le_omega_of_mod_three`). We use `p = 7` and `p = 13`. Since `2 ^ 12 ≡ 3 ^ 12 ≡ 1` modulo both,
`M mod 7` and `M mod 13` only depend on `(a mod 12, b mod 12)`, one of `9` classes (`classes`):
* `M ≡ 2 (mod 7)` (classes `(0, 2), (4, 6), (8, 10)`): `M - 2 = 2 (M / 2 - 1)` and `7 ∣ M / 2 - 1`.
* `M ≡ 3 (mod 13)` (classes `(0, 10), (8, 2)`): `M - 3 = 3 (M / 3 - 1)` and `13 ∣ M / 3 - 1`.
* `M ≡ 1 (mod 7)` or `M ≡ 1 (mod 13)` (classes `(0, 6), (4, 2), (4, 10)`):
  `M - 1 = (N + 1) (N - 1)`, two odd coprime factors, and `p = 7` or `13` divides one of them.
  If `p ∣ N - 1` the remark applies. If `p ∣ N + 1`, then `N + 1` is not a power of `p`:
  `2 ^ x 3 ^ y + 1 = 7 ^ z` forces `y = 1` (modulo `9`, then `19`) and `x ≤ 4` (modulo `32`, then `5`),
  so `N ≤ 48` (`sunit_seven`); `2 ^ x 3 ^ y + 1 = 13 ^ z` forces `y = 1` (modulo `9`, then `61`)
  and `x ≤ 2` (modulo `8`, then `7`), so `N ≤ 12` (`sunit_thirteen`). Both are excluded by
  `M ≥ 2305 > 48 ^ 2`.

In the remaining class `a ≡ 8`, `b ≡ 6 (mod 12)` (where `M ≡ 4 (mod 7)`, `M ≡ 9 (mod 13)`) write
`K = M / 2 = 2 ^ (a - 1) 3 ^ b`, `L = M / 3 = 2 ^ a 3 ^ (b - 1)` and `N = 2 ^ (a / 2) 3 ^ (b / 2)`; here
`a ≥ 8`, `b ≥ 6`. For a prime `q ≥ 5`:
* `M ≡ 3 (mod q)`: `M - 3 = 3 (L - 1)` and `q ∣ L - 1`;
* `M ≡ 2 (mod q)`: `M - 2 = 2 (K - 1)` and `q ∣ K - 1`;
* `M ≡ -2 (mod q)`: `M + 2 = 2 (K + 1)` and `q ∣ K + 1`;
* `q ∣ N - 1` or `q ∣ N + 1`: `M - 1 = (N + 1) (N - 1)`;
and the chosen `m` has three prime factors as soon as the factor divisible by `q` is not a power of `q`.
That is decided by lifting the exponent at `2`, with a modulus that grows with `a`:
* `T - 1 = q ^ k` with `2 ^ e ∣ T` and `3 ∣ T` (`e = a, a - 1, a / 2` for `T = L, K, N`) forces
  `q ≡ 2 (mod 3)`, `k` odd and then `2 ^ e ∣ q + 1` (`ne_pow_minus_lte`);
* `T + 1 = q ^ k` with `T = 2 ^ x 3 ^ y` and `2 ^ e ∣ T` (`e = a - 1, a / 2` for `T = K, N`) forces
  `2 ^ e ∣ q ^ 2 - 1` (`ne_pow_plus_lte`: odd `k` or `k ≡ 2 (mod 4)` by the odd cofactor of `q - 1` resp.
  `q ^ 2 - 1`, and `4 ∣ k` is impossible because `q ^ 2 + 1 ≡ 2 (mod 4)` would divide `T`).
On the `+ 1` side every prime `q ≡ 1 (mod r)`, `r ≥ 5` prime, also works (`r ∤ T`), and `q = 17` dividing
`N + 1` by `p_seventeen`. So the only primes that escape are huge as soon as `a` grows (`q ≥ 2 ^ (a / 2) - 1`
on the `- 1` side, `q ≥ 2 ^ (a / 2 - 1) - 1` on the `+ 1` side). What is left open is the subclass where none
of these arguments applies (about `0.28 %` of the pairs `(a, b)` of the class, measured with `q < 3000`: no
prime `5 ≤ q < 3000` divides `L - 1`, `K - 1`, `K + 1`, `N - 1` or `N + 1` at all), split by `a` modulo `24`:
* `H1`: `a ≡ 8 (mod 24)` and `b ≡ 6 (mod 12)`.
* `H2`: `a ≡ 20 (mod 24)` and `b ≡ 6 (mod 12)`.
Each is the step restricted to a subclass, so no strength is lost.
-/

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1_H1_R1

open Finset Filter
open scoped ArithmeticFunction.omega

/-- The window `[M - 3, M + 3)` for `M = 2 ^ a 3 ^ b` with `a ≡ 8 (mod 24)`, `b ≡ 6 (mod 12)` and
`17 ∤ √M + 1`, such that no prime `q ≥ 5` has `M ≡ 3 (mod q)` (unless `2 ^ a ∣ q + 1` and `q ≡ 2 (mod 3)`),
`M ≡ 2 (mod q)` (unless `2 ^ (a - 1) ∣ q + 1` and `q ≡ 2 (mod 3)`), `q ∣ √M - 1` (unless `2 ^ (a / 2) ∣ q + 1`
and `q ≡ 2 (mod 3)`), `M ≡ -2 (mod q)` (unless `2 ^ (a - 1) ∣ q ^ 2 - 1`) or `q ∣ √M + 1` (unless
`2 ^ (a / 2) ∣ q ^ 2 - 1`), and no prime `q ≡ 1 (mod r)`, `r ≥ 5` prime, has `M ≡ -2 (mod q)` or divides
`√M + 1`. -/
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2 ^ a * 3 ^ b → a % 24 = 8 → b % 12 = 6 →
    ¬ 17 ∣ Nat.sqrt M + 1 →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ a ∣ q + 1 ∧ q % 3 = 2) → M % q ≠ 3) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ (a - 1) ∣ q + 1 ∧ q % 3 = 2) → M % q ≠ 2) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ (a / 2) ∣ q + 1 ∧ q % 3 = 2) → ¬ q ∣ Nat.sqrt M - 1) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ 2 ^ (a - 1) ∣ q ^ 2 - 1 → M % q + 2 ≠ q) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ 2 ^ (a / 2) ∣ q ^ 2 - 1 → ¬ q ∣ Nat.sqrt M + 1) →
    (∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ r → q % r = 1 → M % q + 2 ≠ q ∧ ¬ q ∣ Nat.sqrt M + 1) →
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m

/-- The window `[M - 3, M + 3)` for `M = 2 ^ a 3 ^ b` with `a ≡ 20 (mod 24)`, `b ≡ 6 (mod 12)` and
`17 ∤ √M + 1`, such that no prime `q ≥ 5` has `M ≡ 3 (mod q)` (unless `2 ^ a ∣ q + 1` and `q ≡ 2 (mod 3)`),
`M ≡ 2 (mod q)` (unless `2 ^ (a - 1) ∣ q + 1` and `q ≡ 2 (mod 3)`), `q ∣ √M - 1` (unless `2 ^ (a / 2) ∣ q + 1`
and `q ≡ 2 (mod 3)`), `M ≡ -2 (mod q)` (unless `2 ^ (a - 1) ∣ q ^ 2 - 1`) or `q ∣ √M + 1` (unless
`2 ^ (a / 2) ∣ q ^ 2 - 1`), and no prime `q ≡ 1 (mod r)`, `r ≥ 5` prime, has `M ≡ -2 (mod q)` or divides
`√M + 1`. -/
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2 ^ a * 3 ^ b → a % 24 = 20 → b % 12 = 6 →
    ¬ 17 ∣ Nat.sqrt M + 1 →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ a ∣ q + 1 ∧ q % 3 = 2) → M % q ≠ 3) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ (a - 1) ∣ q + 1 ∧ q % 3 = 2) → M % q ≠ 2) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ (a / 2) ∣ q + 1 ∧ q % 3 = 2) → ¬ q ∣ Nat.sqrt M - 1) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ 2 ^ (a - 1) ∣ q ^ 2 - 1 → M % q + 2 ≠ q) →
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ 2 ^ (a / 2) ∣ q ^ 2 - 1 → ¬ q ∣ Nat.sqrt M + 1) →
    (∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ r → q % r = 1 → M % q + 2 ≠ q ∧ ¬ q ∣ Nat.sqrt M + 1) →
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m

/-- `c ^ i` modulo `m` only depends on `i` modulo a period `k` of `c` modulo `m`. -/
lemma pow_mod_period {c i k m : ℕ} (hm : 2 ≤ m) (h : c ^ k % m = 1) :
    c ^ i % m = c ^ (i % k) % m := by
  have e : c ^ i = c ^ (i % k) * (c ^ k) ^ (i / k) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e, Nat.mul_mod, Nat.pow_mod (c ^ k), h, one_pow, Nat.mod_eq_of_lt (by omega : 1 < m),
    mul_one, Nat.mod_mod]

lemma one_le_omega {t : ℕ} (ht : 2 ≤ t) : 1 ≤ ω t := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [ArithmeticFunction.cardDistinctFactors_eq_zero] at h0
  omega

/-- A number divisible by the prime `p` that is not a power of `p` has two prime factors. -/
lemma two_le_omega_of_ne_pow {t p : ℕ} (hp : p.Prime) (ht : 2 ≤ t) (hpt : p ∣ t)
    (hnot : ∀ k, t ≠ p ^ k) : 2 ≤ ω t := by
  by_contra hlt
  have h1 : ω t = 1 := by have := one_le_omega ht; omega
  rw [ArithmeticFunction.cardDistinctFactors_eq_one_iff, isPrimePow_nat_iff] at h1
  obtain ⟨q, k, hq, _, hqk⟩ := h1
  have hpq : p = q := by
    have : p ∣ q := hp.dvd_of_dvd_pow (hqk ▸ hpt)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp this
  exact hnot k (by rw [← hqk, hpq])

/-- A number `≡ 2 (mod 3)` divisible by a prime `p ≡ 1 (mod 3)` has two prime factors. -/
lemma two_le_omega_of_mod_three {t p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (ht : t % 3 = 2)
    (hpt : p ∣ t) : 2 ≤ ω t := by
  refine two_le_omega_of_ne_pow hp (by omega) hpt fun k hk => ?_
  have : p ^ k % 3 = 1 := by
    rw [Nat.pow_mod, hp3]
    simp
  omega

/-- For even `s ≥ 4`, `s ^ 2 - 1 = (s + 1) (s - 1)` has three prime factors as soon as one of the
two (coprime) factors has two. -/
lemma three_le_omega_sq_sub_one {s : ℕ} (hs2 : 2 ∣ s) (hs : 4 ≤ s)
    (hω : 2 ≤ ω (s + 1) ∨ 2 ≤ ω (s - 1)) : 3 ≤ ω (s ^ 2 - 1) := by
  have hfac : s ^ 2 - 1 = (s + 1) * (s - 1) := by
    have := Nat.sq_sub_sq s 1
    rwa [one_pow] at this
  have hcop : Nat.Coprime (s + 1) (s - 1) := by
    rw [Nat.Coprime]
    have h1 := Nat.gcd_dvd_left (s + 1) (s - 1)
    have h2 := Nat.gcd_dvd_right (s + 1) (s - 1)
    have h3 : Nat.gcd (s + 1) (s - 1) ∣ 2 := by
      have := Nat.dvd_sub h1 h2
      rwa [show s + 1 - (s - 1) = 2 by omega] at this
    rcases (Nat.dvd_prime Nat.prime_two).mp h3 with h | h
    · exact h
    · exfalso
      rw [h] at h2
      omega
  rw [hfac, ArithmeticFunction.cardDistinctFactors_mul hcop]
  have hA := one_le_omega (show 2 ≤ s + 1 by omega)
  have hB := one_le_omega (show 2 ≤ s - 1 by omega)
  omega

set_option maxHeartbeats 4000000 in
/-- `2 ^ x * 3 ^ y + 1 = 7 ^ z` with `x, y ≥ 1` only for `6 + 1 = 7` and `48 + 1 = 49`. -/
lemma sunit_seven {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : 2 ^ x * 3 ^ y + 1 = 7 ^ z) :
    2 ^ x * 3 ^ y ≤ 48 := by
  have hy1 : y = 1 := by
    by_contra hne
    have e : 2 ^ x * 3 ^ y = 9 * (2 ^ x * 3 ^ (y - 2)) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, mul_left_comm, ← pow_add,
        show 2 + (y - 2) = y by omega]
    have h9 : 7 ^ z % 9 = 1 := by omega
    have hp9 := pow_mod_period (c := 7) (i := z) (k := 3) (m := 9) (by norm_num) (by norm_num)
    have hp19 := pow_mod_period (c := 7) (i := z) (k := 3) (m := 19) (by norm_num) (by norm_num)
    have hr : z % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h19 : 7 ^ z % 19 = 1 := by
      rw [hp9] at h9
      rw [hp19]
      interval_cases (z % 3) <;> simp_all
    have hd : 19 ∣ 2 ^ x * 3 ^ y := by omega
    have h19p : Nat.Prime 19 := by norm_num
    rcases (Nat.Prime.dvd_mul h19p).mp hd with h | h
    · have := Nat.Prime.dvd_of_dvd_pow h19p h
      norm_num at this
    · have := Nat.Prime.dvd_of_dvd_pow h19p h
      norm_num at this
  subst hy1
  have hx4 : x ≤ 4 := by
    by_contra hne
    have e : 2 ^ x * 3 ^ 1 = 32 * (2 ^ (x - 5) * 3) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, pow_one, ← mul_assoc, ← pow_add,
        show 5 + (x - 5) = x by omega]
    have h32 : 7 ^ z % 32 = 1 := by omega
    have hp32 := pow_mod_period (c := 7) (i := z) (k := 4) (m := 32) (by norm_num) (by norm_num)
    have hp5 := pow_mod_period (c := 7) (i := z) (k := 4) (m := 5) (by norm_num) (by norm_num)
    have hr : z % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h5 : 7 ^ z % 5 = 1 := by
      rw [hp32] at h32
      rw [hp5]
      interval_cases (z % 4) <;> simp_all
    have hd : 5 ∣ 2 ^ x * 3 ^ 1 := by omega
    rcases (Nat.Prime.dvd_mul Nat.prime_five).mp hd with h | h
    · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h
      norm_num at this
    · norm_num at h
  have h16 : 2 ^ x ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hx4
  rw [pow_one]
  omega

set_option maxHeartbeats 4000000 in
/-- `2 ^ x * 3 ^ y + 1 = 13 ^ z` with `x, y ≥ 1` only for `12 + 1 = 13`. -/
lemma sunit_thirteen {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : 2 ^ x * 3 ^ y + 1 = 13 ^ z) :
    2 ^ x * 3 ^ y ≤ 12 := by
  have hy1 : y = 1 := by
    by_contra hne
    have e : 2 ^ x * 3 ^ y = 9 * (2 ^ x * 3 ^ (y - 2)) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num, mul_left_comm, ← pow_add,
        show 2 + (y - 2) = y by omega]
    have h9 : 13 ^ z % 9 = 1 := by omega
    have hp9 := pow_mod_period (c := 13) (i := z) (k := 3) (m := 9) (by norm_num) (by norm_num)
    have hp61 := pow_mod_period (c := 13) (i := z) (k := 3) (m := 61) (by norm_num) (by norm_num)
    have hr : z % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h61 : 13 ^ z % 61 = 1 := by
      rw [hp9] at h9
      rw [hp61]
      interval_cases (z % 3) <;> simp_all
    have hd : 61 ∣ 2 ^ x * 3 ^ y := by omega
    have h61p : Nat.Prime 61 := by norm_num
    rcases (Nat.Prime.dvd_mul h61p).mp hd with h | h
    · have := Nat.Prime.dvd_of_dvd_pow h61p h
      norm_num at this
    · have := Nat.Prime.dvd_of_dvd_pow h61p h
      norm_num at this
  subst hy1
  have hx2 : x ≤ 2 := by
    by_contra hne
    have e : 2 ^ x * 3 ^ 1 = 8 * (2 ^ (x - 3) * 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, pow_one, ← mul_assoc, ← pow_add,
        show 3 + (x - 3) = x by omega]
    have h8 : 13 ^ z % 8 = 1 := by omega
    have hp8 := pow_mod_period (c := 13) (i := z) (k := 2) (m := 8) (by norm_num) (by norm_num)
    have hp7 := pow_mod_period (c := 13) (i := z) (k := 2) (m := 7) (by norm_num) (by norm_num)
    have hr : z % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h7 : 13 ^ z % 7 = 1 := by
      rw [hp8] at h8
      rw [hp7]
      interval_cases (z % 2) <;> simp_all
    have hd : 7 ∣ 2 ^ x * 3 ^ 1 := by omega
    have h7p : Nat.Prime 7 := by norm_num
    rcases (Nat.Prime.dvd_mul h7p).mp hd with h | h
    · have := Nat.Prime.dvd_of_dvd_pow h7p h
      norm_num at this
    · norm_num at h
  have h4 : 2 ^ x ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hx2
  rw [pow_one]
  omega

/-- `q * t` with `q` a prime not dividing `t`, and `t` with two prime factors, has three. -/
lemma three_le_omega_mul' {q t : ℕ} (hq : q.Prime) (hqt : ¬ q ∣ t) (ht : 2 ≤ ω t) :
    3 ≤ ω (q * t) := by
  rw [ArithmeticFunction.cardDistinctFactors_mul ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqt)]
  have h1 := one_le_omega hq.two_le
  omega

/-- A prime other than `2`, `3` does not divide `2 ^ x * 3 ^ y`. -/
lemma not_dvd_smooth {r x y : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) : ¬ r ∣ 2 ^ x * 3 ^ y := by
  intro h
  rcases (Nat.Prime.dvd_mul hr).mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h))

/-- If `q ≡ 1 (mod r)` and `T ≢ 1 (mod r)`, then `T` is not a power of `q`. -/
lemma ne_pow_of_mod_one {T q r k : ℕ} (hr : 2 ≤ r) (hq : q % r = 1) (hT : T % r ≠ 1) :
    T ≠ q ^ k := by
  intro h
  apply hT
  rw [h, Nat.pow_mod, hq, one_pow, Nat.mod_eq_of_lt (by omega : 1 < r)]

/-- `T + 1` with `27 ∣ T` and `7 ∤ T` is not a power of `17`: `17 ^ k ≡ 1 (mod 27)` forces `6 ∣ k`,
and then `17 ^ k ≡ 1 (mod 7)`. -/
lemma p_seventeen {T k : ℕ} (h27 : 27 ∣ T) (h7 : ¬ 7 ∣ T) (h : T + 1 = 17 ^ k) : False := by
  have hp27 := pow_mod_period (c := 17) (i := k) (k := 6) (m := 27) (by norm_num) (by norm_num)
  have hp7 := pow_mod_period (c := 17) (i := k) (k := 6) (m := 7) (by norm_num) (by norm_num)
  have e27 : 17 ^ (k % 6) % 27 = 1 := by
    rw [← hp27, ← h]
    omega
  have hfin : ∀ r < 6, 17 ^ r % 27 = 1 → 17 ^ r % 7 = 1 := by decide
  have e7 : 17 ^ k % 7 = 1 := by
    rw [hp7]
    exact hfin _ (Nat.mod_lt _ (by norm_num)) e27
  apply h7
  omega

/-- If `M = c T` and `M ≡ c (mod q)` for a prime `q ∤ c`, then `q ∣ T - 1`. -/
lemma dvd_sub_one_of_mod {M T c q : ℕ} (hq : q.Prime) (hqc : ¬ q ∣ c) (hM : M = c * T)
    (h : M % q = c) : q ∣ T - 1 := by
  have h1 : q ∣ M - M % q := Nat.dvd_sub_mod M
  rw [h, hM, ← Nat.mul_sub_one] at h1
  exact ((Nat.Prime.dvd_mul hq).mp h1).resolve_left hqc

/-- If `M = 2 K` and `M ≡ -2 (mod q)` for a prime `q ≠ 2`, then `q ∣ K + 1`. -/
lemma dvd_add_one_of_mod {M K q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hM : M = 2 * K)
    (h : M % q + 2 = q) : q ∣ K + 1 := by
  have h1 : q ∣ M - M % q := Nat.dvd_sub_mod M
  have hle : M % q ≤ M := Nat.mod_le M q
  have h2 : q ∣ M + 2 := by
    have e : M + 2 = (M - M % q) + q := by omega
    rw [e]
    exact Nat.dvd_add h1 (dvd_refl q)
  rw [hM, show 2 * K + 2 = 2 * (K + 1) by ring] at h2
  exact ((Nat.Prime.dvd_mul hq).mp h2).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

/-- `27 ∣ 2 ^ x 3 ^ y` once `y ≥ 3`. -/
lemma twentyseven_dvd {x y : ℕ} (hy : 3 ≤ y) : 27 ∣ 2 ^ x * 3 ^ y := by
  refine Dvd.dvd.mul_left ?_ _
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
  exact Nat.pow_dvd_pow 3 hy

/-- If `M = N ^ 2 ≡ 1 (mod q)` for a prime `q`, then `q` divides `N + 1` or `N - 1`. -/
lemma dvd_of_sq_mod {M N q : ℕ} (hq : q.Prime) (hsq : M = N ^ 2) (h : M % q = 1) :
    q ∣ N + 1 ∨ q ∣ N - 1 := by
  have h1 : q ∣ M - M % q := Nat.dvd_sub_mod M
  rw [h, hsq] at h1
  have hfac : N ^ 2 - 1 = (N + 1) * (N - 1) := by
    have := Nat.sq_sub_sq N 1
    rwa [one_pow] at this
  rw [hfac] at h1
  exact (Nat.Prime.dvd_mul hq).mp h1

/-- The window element `M - 2 = 2 (K - 1)`. -/
lemma win_sub_two {M K : ℕ} (hM : 2305 ≤ M) (hMK : M = 2 * K) (hK2 : 2 ∣ K)
    (hω : 2 ≤ ω (K - 1)) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine ⟨M - 2, by rw [mem_Ico]; omega, ?_⟩
  rw [show M - 2 = 2 * (K - 1) by omega]
  exact three_le_omega_mul' Nat.prime_two (by omega) hω

/-- The window element `M - 3 = 3 (L - 1)`. -/
lemma win_sub_three {M L : ℕ} (hM : 2305 ≤ M) (hML : M = 3 * L) (hL3 : 3 ∣ L)
    (hω : 2 ≤ ω (L - 1)) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine ⟨M - 3, by rw [mem_Ico]; omega, ?_⟩
  rw [show M - 3 = 3 * (L - 1) by omega]
  exact three_le_omega_mul' Nat.prime_three (by omega) hω

/-- The window element `M + 2 = 2 (K + 1)`. -/
lemma win_add_two {M K : ℕ} (hMK : M = 2 * K) (hK2 : 2 ∣ K)
    (hω : 2 ≤ ω (K + 1)) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine ⟨M + 2, by rw [mem_Ico]; omega, ?_⟩
  rw [show M + 2 = 2 * (K + 1) by omega]
  exact three_le_omega_mul' Nat.prime_two (by omega) hω

/-- The window element `M - 1 = (N + 1) (N - 1)`. -/
lemma win_sub_one {M N : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (hN2 : 2 ∣ N) (hN : 48 < N)
    (hω : 2 ≤ ω (N + 1) ∨ 2 ≤ ω (N - 1)) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine ⟨M - 1, by rw [mem_Ico]; omega, ?_⟩
  rw [hsq]
  exact three_le_omega_sq_sub_one hN2 (by omega) hω

/-- `M ≡ 3 (mod q)`: `q ∣ L - 1`, and `L - 1` is not a power of `q`. -/
lemma res_sub_three {M L q : ℕ} (hM : 2305 ≤ M) (hML : M = 3 * L) (hL3 : 3 ∣ L) (hq : q.Prime)
    (hq3 : ¬ q ∣ 3) (h : M % q = 3) (hnot : ∀ k, L - 1 ≠ q ^ k) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m :=
  win_sub_three hM hML hL3
    (two_le_omega_of_ne_pow hq (by omega) (dvd_sub_one_of_mod hq hq3 hML h) hnot)

/-- `M ≡ 2 (mod q)`: `q ∣ K - 1`, and `K - 1` is not a power of `q`. -/
lemma res_sub_two {M K q : ℕ} (hM : 2305 ≤ M) (hMK : M = 2 * K) (hK2 : 2 ∣ K) (hq : q.Prime)
    (hq2 : ¬ q ∣ 2) (h : M % q = 2) (hnot : ∀ k, K - 1 ≠ q ^ k) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m :=
  win_sub_two hM hMK hK2
    (two_le_omega_of_ne_pow hq (by omega) (dvd_sub_one_of_mod hq hq2 hMK h) hnot)

/-- `M ≡ -2 (mod q)`: `q ∣ K + 1`, and `K + 1` is not a power of `q`. -/
lemma res_add_two {M K q : ℕ} (hMK : M = 2 * K) (hK2 : 2 ∣ K) (hK : 1 ≤ K) (hq : q.Prime)
    (hq2 : q ≠ 2) (h : M % q + 2 = q) (hnot : ∀ k, K + 1 ≠ q ^ k) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m :=
  win_add_two hMK hK2
    (two_le_omega_of_ne_pow hq (by omega) (dvd_add_one_of_mod hq hq2 hMK h) hnot)

/-- `M ≡ 1 (mod q)`: `q` divides `N + 1` or `N - 1`, and neither is a power of `q`. -/
lemma res_sub_one {M N q : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (hN2 : 2 ∣ N) (hN : 48 < N)
    (hq : q.Prime) (h : M % q = 1) (hplus : ∀ k, N + 1 ≠ q ^ k) (hminus : ∀ k, N - 1 ≠ q ^ k) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine win_sub_one hM hsq hN2 hN ?_
  rcases dvd_of_sq_mod hq hsq h with h' | h'
  · exact Or.inl (two_le_omega_of_ne_pow hq (by omega) h' hplus)
  · exact Or.inr (two_le_omega_of_ne_pow hq (by omega) h' hminus)

/-- The nine classes of `(a, b)` modulo `12`: `M ≡ 2 (mod 7)`, `M ≡ 3 (mod 13)`, `M ≡ 1 (mod 7)` or
`M ≡ 1 (mod 13)`, except in the class `a ≡ 8`, `b ≡ 6 (mod 12)`. -/
lemma classes {M a b : ℕ} (hab : M = 2 ^ a * 3 ^ b) (hea : a % 4 = 0) (heb : b % 4 = 2) :
    M % 7 = 2 ∨ M % 13 = 3 ∨ M % 7 = 1 ∨ M % 13 = 1 ∨ (a % 12 = 8 ∧ b % 12 = 6) := by
  have h7 : M % 7 = 2 ^ (a % 12) % 7 * (3 ^ (b % 12) % 7) % 7 := by
    rw [hab, Nat.mul_mod, pow_mod_period (c := 2) (k := 12) (m := 7) (by norm_num) (by norm_num),
      pow_mod_period (c := 3) (k := 12) (m := 7) (by norm_num) (by norm_num)]
  have h13 : M % 13 = 2 ^ (a % 12) % 13 * (3 ^ (b % 12) % 13) % 13 := by
    rw [hab, Nat.mul_mod, pow_mod_period (c := 2) (k := 12) (m := 13) (by norm_num) (by norm_num),
      pow_mod_period (c := 3) (k := 12) (m := 13) (by norm_num) (by norm_num)]
  have ha12 : a % 12 = 0 ∨ a % 12 = 4 ∨ a % 12 = 8 := by omega
  have hb12 : b % 12 = 2 ∨ b % 12 = 6 ∨ b % 12 = 10 := by omega
  clear hab
  rcases ha12 with ha | ha | ha <;> rcases hb12 with hb | hb | hb <;>
    rw [ha, hb] at h7 h13 <;> norm_num at h7 h13 <;> omega

/-- `M ≡ 2 (mod 7)`: `M - 2 = 2 (K - 1)` with `7 ∣ K - 1 ≡ 2 (mod 3)`. -/
lemma case_C {M K : ℕ} (hM : 2305 ≤ M) (hMK : M = 2 * K) (hK2 : 2 ∣ K) (hK3 : 3 ∣ K)
    (hC : M % 7 = 2) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m :=
  win_sub_two hM hMK hK2 (two_le_omega_of_mod_three (by norm_num : Nat.Prime 7) (by norm_num)
    (by omega) (dvd_sub_one_of_mod (by norm_num) (by norm_num) hMK hC))

/-- `M ≡ 3 (mod 13)`: `M - 3 = 3 (L - 1)` with `13 ∣ L - 1 ≡ 2 (mod 3)`. -/
lemma case_B {M L : ℕ} (hM : 2305 ≤ M) (hML : M = 3 * L) (hL3 : 3 ∣ L) (hB : M % 13 = 3) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m :=
  win_sub_three hM hML hL3 (two_le_omega_of_mod_three (by norm_num : Nat.Prime 13) (by norm_num)
    (by omega) (dvd_sub_one_of_mod (by norm_num) (by norm_num) hML hB))

/-- `M ≡ 1 (mod 7)`: `N - 1 ≡ 2 (mod 3)` is not a power of `7`, and `N + 1` is not one by
`sunit_seven`. -/
lemma case_A7 {M N x y : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (hN : N = 2 ^ x * 3 ^ y)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hN2 : 2 ∣ N) (hN3 : 3 ∣ N) (hN48 : 48 < N) (hA : M % 7 = 1) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine res_sub_one hM hsq hN2 hN48 (by norm_num) hA (fun k hk => ?_)
    (fun k => ne_pow_of_mod_one (by norm_num) (by norm_num : 7 % 3 = 1) (by omega))
  have hk' : 2 ^ x * 3 ^ y + 1 = 7 ^ k := by
    rw [← hN]
    exact hk
  have := sunit_seven hx hy hk'
  omega

/-- `M ≡ 1 (mod 13)`: `N - 1 ≡ 2 (mod 3)` is not a power of `13`, and `N + 1` is not one by
`sunit_thirteen`. -/
lemma case_A13 {M N x y : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (hN : N = 2 ^ x * 3 ^ y)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hN2 : 2 ∣ N) (hN3 : 3 ∣ N) (hN48 : 48 < N) (hA : M % 13 = 1) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  refine res_sub_one hM hsq hN2 hN48 (by norm_num) hA (fun k hk => ?_)
    (fun k => ne_pow_of_mod_one (by norm_num) (by norm_num : 13 % 3 = 1) (by omega))
  have hk' : 2 ^ x * 3 ^ y + 1 = 13 ^ k := by
    rw [← hN]
    exact hk
  have := sunit_thirteen hx hy hk'
  omega

/-- `T + 1` with `27 ∣ T` and `7 ∤ T` is not a power of `17`. -/
lemma ne_pow_seventeen_plus {T : ℕ} (h27 : 27 ∣ T) (h7 : ¬ 7 ∣ T) (k : ℕ) : T + 1 ≠ 17 ^ k :=
  fun hk => p_seventeen h27 h7 hk

/-- `2 ^ x 3 ^ y + 1` is not a power of a prime `q ≡ 1 (mod r)` with `r ≥ 5` prime. -/
lemma ne_pow_plus_w {x y q r : ℕ} (hr : r.Prime) (hr5 : 5 ≤ r) (hqr : q % r = 1) (k : ℕ) :
    2 ^ x * 3 ^ y + 1 ≠ q ^ k := by
  refine ne_pow_of_mod_one hr.two_le hqr ?_
  intro h1
  have hd : r ∣ (2 ^ x * 3 ^ y + 1) - (2 ^ x * 3 ^ y + 1) % r := Nat.dvd_sub_mod _
  rw [h1, Nat.add_sub_cancel] at hd
  exact not_dvd_smooth hr (by omega) (by omega) hd

/-- `17 ∣ √M + 1`: `N + 1` is not a power of `17` (`p_seventeen`). -/
lemma case_17N {M N : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (hN2 : 2 ∣ N) (hN48 : 48 < N)
    (hN27 : 27 ∣ N) (hN7 : ¬ 7 ∣ N) (h : 17 ∣ Nat.sqrt M + 1) :
    ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  rw [hsq, Nat.sqrt_eq'] at h
  exact win_sub_one hM hsq hN2 hN48
    (Or.inl (two_le_omega_of_ne_pow (by norm_num) (by omega) h (ne_pow_seventeen_plus hN27 hN7)))

/-- Some prime `q ≡ 1 (mod r)`, `r ≥ 5` prime, has `M ≡ -2 (mod q)` or divides `√M + 1`. -/
lemma case_W2 {M K N q r u v x y : ℕ} (hM : 2305 ≤ M) (hMK : M = 2 * K) (hsq : M = N ^ 2)
    (hK : K = 2 ^ u * 3 ^ v) (hN : N = 2 ^ x * 3 ^ y) (hK2 : 2 ∣ K) (hK1 : 1 ≤ K) (hN2 : 2 ∣ N)
    (hN48 : 48 < N) (hq : q.Prime) (hr : r.Prime) (hr5 : 5 ≤ r) (hqr : q % r = 1)
    (hcase : M % q + 2 = q ∨ q ∣ Nat.sqrt M + 1) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  have hq2 : q ≠ 2 := by
    intro h
    rw [h, Nat.mod_eq_of_lt (by omega : 2 < r)] at hqr
    omega
  rcases hcase with h | h
  · refine res_add_two hMK hK2 hK1 hq hq2 h ?_
    intro k
    rw [hK]
    exact ne_pow_plus_w hr hr5 hqr k
  · rw [hsq, Nat.sqrt_eq'] at h
    refine win_sub_one hM hsq hN2 hN48 (Or.inl ?_)
    refine two_le_omega_of_ne_pow hq (by omega) h ?_
    intro k
    rw [hN]
    exact ne_pow_plus_w hr hr5 hqr k

/-- An odd `q` has `q ^ 2 ≡ 1 (mod 8)`. -/
lemma sq_mod_eight {q : ℕ} (hodd : q % 2 = 1) : q ^ 2 % 8 = 1 := by
  have hfin : ∀ s < 4, (2 * s + 1) ^ 2 % 8 = 1 := by decide
  obtain ⟨s, hs, hlt⟩ : ∃ s, q % 8 = 2 * s + 1 ∧ s < 4 := ⟨q % 8 / 2, by omega, by omega⟩
  rw [Nat.pow_mod, hs]
  exact hfin s hlt

/-- `2 ^ e ∣ s ^ m - 1` with `s` and `m` odd forces `2 ^ e ∣ s - 1`: the cofactor
`∑ i < m, s ^ i` of `s - 1` is odd (`not_dvd_geom_sum₂`). -/
lemma two_pow_dvd_sub_one_of_odd {s m e T : ℕ} (hs : s % 2 = 1) (hm : m % 2 = 1)
    (hT : s ^ m = T + 1) (h : 2 ^ e ∣ T) : 2 ^ e ∣ s - 1 := by
  have hnd := not_dvd_geom_sum₂ (n := m) Int.prime_two (x := (s : ℤ)) (y := 1)
    (by omega : (2 : ℤ) ∣ (s : ℤ) - 1) (by omega : ¬ (2 : ℤ) ∣ (s : ℤ)) (by omega : ¬ (2 : ℤ) ∣ (m : ℤ))
  have hgeom := geom_sum₂_mul (s : ℤ) 1 m
  have hT' : (s : ℤ) ^ m - 1 ^ m = (T : ℤ) := by
    have h1 : (s : ℤ) ^ m = (T : ℤ) + 1 := by exact_mod_cast hT
    rw [h1, one_pow]
    ring
  have hZ : (2 : ℤ) ^ e ∣ (T : ℤ) := by exact_mod_cast h
  rw [← hgeom.trans hT'] at hZ
  have h2 := (IsCoprime.pow_left (m := e)
    ((Prime.coprime_iff_not_dvd Int.prime_two).mpr hnd)).dvd_of_dvd_mul_left hZ
  have h3 : (2 : ℤ) ^ e ∣ ((s - 1 : ℕ) : ℤ) := by
    have e1 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
    rw [e1]
    exact h2
  exact_mod_cast h3

/-- `2 ^ e ∣ s ^ m + 1` with `s` and `m` odd forces `2 ^ e ∣ s + 1`: the cofactor
`∑ i < m, s ^ i (-1) ^ (m - 1 - i)` of `s + 1` is odd (`not_dvd_geom_sum₂`). -/
lemma two_pow_dvd_add_one_of_odd {s m e T : ℕ} (hs : s % 2 = 1) (hm : m % 2 = 1)
    (hT : s ^ m + 1 = T) (h : 2 ^ e ∣ T) : 2 ^ e ∣ s + 1 := by
  have hnd := not_dvd_geom_sum₂ (n := m) Int.prime_two (x := (s : ℤ)) (y := -1)
    (by omega : (2 : ℤ) ∣ (s : ℤ) - -1) (by omega : ¬ (2 : ℤ) ∣ (s : ℤ)) (by omega : ¬ (2 : ℤ) ∣ (m : ℤ))
  have hgeom := geom_sum₂_mul (s : ℤ) (-1) m
  have hT' : (s : ℤ) ^ m - (-1) ^ m = (T : ℤ) := by
    have h1 : (s : ℤ) ^ m + 1 = (T : ℤ) := by exact_mod_cast hT
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr hm), ← h1]
    ring
  have hZ : (2 : ℤ) ^ e ∣ (T : ℤ) := by exact_mod_cast h
  rw [← hgeom.trans hT'] at hZ
  have h2 := (IsCoprime.pow_left (m := e)
    ((Prime.coprime_iff_not_dvd Int.prime_two).mpr hnd)).dvd_of_dvd_mul_left hZ
  have h3 : (2 : ℤ) ^ e ∣ ((s + 1 : ℕ) : ℤ) := by
    have e1 : ((s + 1 : ℕ) : ℤ) = (s : ℤ) - -1 := by
      push_cast
      ring
    rw [e1]
    exact h2
  exact_mod_cast h3

/-- `T - 1` with `2 ^ e ∣ T` (`e ≥ 3`) and `3 ∣ T` is not a power of a prime `q ≥ 5` unless `2 ^ e ∣ q + 1`
and `q ≡ 2 (mod 3)`: `q ≡ 1 (mod 3)` gives `q ^ k ≡ 1 (mod 3)`; otherwise `q ^ k ≡ 7 (mod 8)` forces `k` odd,
and then `2 ^ e ∣ q ^ k + 1` gives `2 ^ e ∣ q + 1` (`two_pow_dvd_add_one_of_odd`). -/
lemma ne_pow_minus_lte {T q e : ℕ} (h2e : 2 ^ e ∣ T) (he : 3 ≤ e) (h3 : 3 ∣ T) (h1 : 1 ≤ T)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hc : ¬ (2 ^ e ∣ q + 1 ∧ q % 3 = 2)) (k : ℕ) : T - 1 ≠ q ^ k := by
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  by_cases h31 : q % 3 = 1
  · exact ne_pow_of_mod_one (by norm_num) h31 (by omega)
  · have h30 : q % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hnot : ¬ 2 ^ e ∣ q + 1 := fun h' => hc ⟨h', by omega⟩
    intro hk
    have h8 : 8 ∣ T := by
      refine Nat.dvd_trans ?_ h2e
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact Nat.pow_dvd_pow 2 he
    have hk2 : k % 2 = 1 := by
      have hp := pow_mod_period (c := q) (i := k) (k := 2) (m := 8) (by norm_num) (sq_mod_eight hodd)
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1'
      · rw [h0, pow_zero] at hp
        omega
      · exact h1'
    exact hnot (two_pow_dvd_add_one_of_odd hodd hk2 (by omega : q ^ k + 1 = T) h2e)

/-- `T + 1` with `T = 2 ^ x 3 ^ y` and `2 ^ e ∣ T` is not a power of a prime `q ≥ 5` unless
`2 ^ e ∣ q ^ 2 - 1`: for odd `k`, `2 ^ e ∣ q - 1`; for `k ≡ 2 (mod 4)`, `2 ^ e ∣ q ^ 2 - 1` (odd cofactors,
`two_pow_dvd_sub_one_of_odd`); for `4 ∣ k`, `q ^ 2 + 1` would divide `T`, but it is `≡ 2 (mod 4)`, prime to `3`
and larger than `2`. -/
lemma ne_pow_plus_lte {T x y e q : ℕ} (hT : T = 2 ^ x * 3 ^ y) (h2e : 2 ^ e ∣ T) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hc : ¬ 2 ^ e ∣ q ^ 2 - 1) (k : ℕ) : T + 1 ≠ q ^ k := by
  intro hk
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · omega
    · exact h
  have hsq8 : q ^ 2 % 8 = 1 := sq_mod_eight hodd
  have hsq2 : q ^ 2 % 2 = 1 := by omega
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have := Nat.sq_sub_sq q 1
    rwa [one_pow] at this
  rcases (by omega : k % 2 = 1 ∨ k % 4 = 2 ∨ k % 4 = 0) with hk1 | hk2 | hk0
  · apply hc
    refine Nat.dvd_trans (two_pow_dvd_sub_one_of_odd hodd hk1 hk.symm h2e) ?_
    rw [hfac]
    exact Dvd.dvd.mul_left (dvd_refl _) _
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [pow_mul] at hk
    exact hc (two_pow_dvd_sub_one_of_odd hsq2 (by omega) hk.symm h2e)
  · obtain ⟨m, rfl⟩ : ∃ m, k = 4 * m := ⟨k / 4, by omega⟩
    have hTZ : ((q : ℤ) ^ 4) ^ m - 1 = (T : ℤ) := by
      have h1 : (T : ℤ) + 1 = (q : ℤ) ^ (4 * m) := by exact_mod_cast hk
      rw [← pow_mul, ← h1]
      ring
    have hdvdZ : ((q : ℤ) ^ 2 + 1) ∣ (T : ℤ) := by
      rw [← hTZ]
      have h4 : ((q : ℤ) ^ 2 + 1) ∣ (q : ℤ) ^ 4 - 1 := ⟨(q : ℤ) ^ 2 - 1, by ring⟩
      have h5 := sub_dvd_pow_sub_pow ((q : ℤ) ^ 4) 1 m
      rw [one_pow] at h5
      exact h4.trans h5
    have hdvd : q ^ 2 + 1 ∣ T := by exact_mod_cast hdvdZ
    have h30 : q % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hsq3 : q ^ 2 % 3 = 1 := by
      rcases (by omega : q % 3 = 1 ∨ q % 3 = 2) with h | h
      · rw [Nat.pow_mod, h] <;> norm_num
      · rw [Nat.pow_mod, h] <;> norm_num
    have h3 : ¬ 3 ∣ q ^ 2 + 1 := by omega
    have hcop : Nat.Coprime (q ^ 2 + 1) (3 ^ y) :=
      Nat.Coprime.pow_right y (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
    rw [hT] at hdvd
    obtain ⟨i, _hi, hieq⟩ : ∃ i, i ≤ x ∧ q ^ 2 + 1 = 2 ^ i :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (hcop.dvd_of_dvd_mul_right hdvd)
    have hq25 : 25 ≤ q ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hq5 2)
    rcases (by omega : i ≤ 1 ∨ 2 ≤ i) with hi1 | hi2
    · have hle : 2 ^ i ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hi1
      omega
    · have h4 : 4 ∣ 2 ^ i := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
        exact Nat.pow_dvd_pow 2 hi2
      omega

/-- Some prime `q ≥ 5` with `M ≡ 3 (mod q)`, not both `2 ^ a ∣ q + 1` and `q ≡ 2 (mod 3)` (`2 ^ a ∣ L`). -/
lemma case_Lm {M L q a : ℕ} (hM : 2305 ≤ M) (hML : M = 3 * L) (h2e : 2 ^ a ∣ L) (ha : 3 ≤ a)
    (hL3 : 3 ∣ L) (hL1 : 1 ≤ L) (hq : q.Prime) (hq5 : 5 ≤ q) (hc : ¬ (2 ^ a ∣ q + 1 ∧ q % 3 = 2))
    (h : M % q = 3) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  have hq3 : ¬ q ∣ 3 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  exact res_sub_three hM hML hL3 hq hq3 h (ne_pow_minus_lte h2e ha hL3 hL1 hq hq5 hc)

/-- Some prime `q ≥ 5` with `M ≡ 2 (mod q)`, not both `2 ^ e ∣ q + 1` and `q ≡ 2 (mod 3)` (`2 ^ e ∣ K`). -/
lemma case_Km {M K q e : ℕ} (hM : 2305 ≤ M) (hMK : M = 2 * K) (h2e : 2 ^ e ∣ K) (he : 3 ≤ e)
    (hK3 : 3 ∣ K) (hK1 : 1 ≤ K) (hq : q.Prime) (hq5 : 5 ≤ q) (hc : ¬ (2 ^ e ∣ q + 1 ∧ q % 3 = 2))
    (h : M % q = 2) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  have hq2 : ¬ q ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hK2 : 2 ∣ K := Nat.dvd_trans (dvd_pow_self 2 (by omega)) h2e
  exact res_sub_two hM hMK hK2 hq hq2 h (ne_pow_minus_lte h2e he hK3 hK1 hq hq5 hc)

/-- Some prime `q ≥ 5` dividing `√M - 1`, not both `2 ^ e ∣ q + 1` and `q ≡ 2 (mod 3)` (`2 ^ e ∣ N`). -/
lemma case_Nm {M N q e : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (h2e : 2 ^ e ∣ N) (he : 3 ≤ e)
    (hN3 : 3 ∣ N) (hN : 48 < N) (hq : q.Prime) (hq5 : 5 ≤ q) (hc : ¬ (2 ^ e ∣ q + 1 ∧ q % 3 = 2))
    (h : q ∣ Nat.sqrt M - 1) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  rw [hsq, Nat.sqrt_eq'] at h
  have hN2 : 2 ∣ N := Nat.dvd_trans (dvd_pow_self 2 (by omega)) h2e
  refine win_sub_one hM hsq hN2 hN (Or.inr ?_)
  exact two_le_omega_of_ne_pow hq (by omega) h (ne_pow_minus_lte h2e he hN3 (by omega) hq hq5 hc)

/-- Some prime `q ≥ 5` with `M ≡ -2 (mod q)` and `2 ^ u ∤ q ^ 2 - 1`, where `K = 2 ^ u 3 ^ v`. -/
lemma case_Kp {M K q u v : ℕ} (hMK : M = 2 * K) (hK : K = 2 ^ u * 3 ^ v) (h2e : 2 ^ u ∣ K)
    (hK2 : 2 ∣ K) (hK1 : 1 ≤ K) (hq : q.Prime) (hq5 : 5 ≤ q) (hc : ¬ 2 ^ u ∣ q ^ 2 - 1)
    (h : M % q + 2 = q) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  have hq2 : q ≠ 2 := by omega
  exact res_add_two hMK hK2 hK1 hq hq2 h (ne_pow_plus_lte hK h2e hq hq5 hc)

/-- Some prime `q ≥ 5` dividing `√M + 1` with `2 ^ x ∤ q ^ 2 - 1`, where `N = 2 ^ x 3 ^ y`. -/
lemma case_Np {M N q x y : ℕ} (hM : 2305 ≤ M) (hsq : M = N ^ 2) (hN : N = 2 ^ x * 3 ^ y)
    (h2e : 2 ^ x ∣ N) (hN2 : 2 ∣ N) (hN48 : 48 < N) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : ¬ 2 ^ x ∣ q ^ 2 - 1) (h : q ∣ Nat.sqrt M + 1) : ∃ m ∈ Ico (M - 3) (M + 3), 3 ≤ ω m := by
  rw [hsq, Nat.sqrt_eq'] at h
  refine win_sub_one hM hsq hN2 hN48 (Or.inl ?_)
  exact two_le_omega_of_ne_pow hq (by omega) h (ne_pow_plus_lte hN h2e hq hq5 hc)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2, eventually_ge_atTop 2305] with M hM1 hM2 hM a b ha hb hab hea heb
  have e2 : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have e3 : 3 ^ b = 3 * 3 ^ (b - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ b)]
  -- `M = 2 K = 3 L = N ^ 2` with `N = 2 ^ x 3 ^ y`
  obtain ⟨K, hMK, hK⟩ : ∃ K, M = 2 * K ∧ K = 2 ^ (a - 1) * 3 ^ b :=
    ⟨2 ^ (a - 1) * 3 ^ b, by rw [hab, e2]; ring, rfl⟩
  obtain ⟨L, hML, hL⟩ : ∃ L, M = 3 * L ∧ L = 2 ^ a * 3 ^ (b - 1) :=
    ⟨2 ^ a * 3 ^ (b - 1), by rw [hab, e3]; ring, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, a = 2 * x := ⟨a / 2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, b = 2 * y := ⟨b / 2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ x * 3 ^ y := ⟨_, rfl⟩
  have hsq : M = N ^ 2 := by
    rw [hab, hx, hy, hN]
    ring
  have hK2 : 2 ∣ K := by
    rw [hK]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have hK3 : 3 ∣ K := by
    rw [hK]
    exact Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have hL3 : 3 ∣ L := by
    rw [hL]
    exact Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have hN2 : 2 ∣ N := by
    rw [hN]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
  have hN3 : 3 ∣ N := by
    rw [hN]
    exact Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _
  have hN48 : 48 < N := by
    by_contra hle
    rw [not_lt] at hle
    have := Nat.pow_le_pow_left hle 2
    rw [← hsq] at this
    omega
  have hx1 : 1 ≤ x := by omega
  have hy1 : 1 ≤ y := by omega
  -- the nine classes of `(a, b)` modulo `12`
  rcases classes hab hea heb with hC | hB | hA | hA | hres
  · exact case_C hM hMK hK2 hK3 hC
  · exact case_B hM hML hL3 hB
  · exact case_A7 hM hsq hN hx1 hy1 hN2 hN3 hN48 hA
  · exact case_A13 hM hsq hN hx1 hy1 hN2 hN3 hN48 hA
  -- the remaining class: `a ≡ 8`, `b ≡ 6 (mod 12)`
  have ha24 : a % 24 = 8 ∨ a % 24 = 20 := by omega
  have hN27 : 27 ∣ N := by
    rw [hN]
    exact twentyseven_dvd (by omega)
  have hN7 : ¬ 7 ∣ N := by
    rw [hN]
    exact not_dvd_smooth (by norm_num) (by norm_num) (by norm_num)
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := by omega
  have hL2a : 2 ^ a ∣ L := by
    rw [hL]
    exact dvd_mul_right _ _
  have hK2a : 2 ^ (a - 1) ∣ K := by
    rw [hK]
    exact dvd_mul_right _ _
  have hN2x : 2 ^ x ∣ N := by
    rw [hN]
    exact dvd_mul_right _ _
  have hax : a / 2 = x := by omega
  have ha3 : 3 ≤ a := by omega
  have ha3' : 3 ≤ a - 1 := by omega
  have hx3 : 3 ≤ x := by omega
  -- from here on no `omega`: every case is one of the lemmas above
  by_cases h17n : 17 ∣ Nat.sqrt M + 1
  · exact case_17N hM hsq hN2 hN48 hN27 hN7 h17n
  by_cases hEL : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ ¬ (2 ^ a ∣ q + 1 ∧ q % 3 = 2) ∧ M % q = 3
  · obtain ⟨q, hq, hq5, hc, h⟩ := hEL
    exact case_Lm hM hML hL2a ha3 hL3 hL1 hq hq5 hc h
  by_cases hEK : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ ¬ (2 ^ (a - 1) ∣ q + 1 ∧ q % 3 = 2) ∧ M % q = 2
  · obtain ⟨q, hq, hq5, hc, h⟩ := hEK
    exact case_Km hM hMK hK2a ha3' hK3 hK1 hq hq5 hc h
  by_cases hEN : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ ¬ (2 ^ (a / 2) ∣ q + 1 ∧ q % 3 = 2) ∧ q ∣ Nat.sqrt M - 1
  · obtain ⟨q, hq, hq5, hc, h⟩ := hEN
    rw [hax] at hc
    exact case_Nm hM hsq hN2x hx3 hN3 hN48 hq hq5 hc h
  by_cases hEKp : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ ¬ 2 ^ (a - 1) ∣ q ^ 2 - 1 ∧ M % q + 2 = q
  · obtain ⟨q, hq, hq5, hc, h⟩ := hEKp
    exact case_Kp hMK hK hK2a hK2 hK1 hq hq5 hc h
  by_cases hENp : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ ¬ 2 ^ (a / 2) ∣ q ^ 2 - 1 ∧ q ∣ Nat.sqrt M + 1
  · obtain ⟨q, hq, hq5, hc, h⟩ := hENp
    rw [hax] at hc
    exact case_Np hM hsq hN hN2x hN2 hN48 hq hq5 hc h
  by_cases hU2 : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 5 ≤ r ∧ q % r = 1 ∧
      (M % q + 2 = q ∨ q ∣ Nat.sqrt M + 1)
  · obtain ⟨q, r, hq, hr, hr5, hqr, hcase⟩ := hU2
    exact case_W2 hM hMK hsq hK hN hK2 hK1 hN2 hN48 hq hr hr5 hqr hcase
  have hEL' : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ a ∣ q + 1 ∧ q % 3 = 2) → M % q ≠ 3 :=
    fun q hq hq5 hc h => hEL ⟨q, hq, hq5, hc, h⟩
  have hEK' : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ (a - 1) ∣ q + 1 ∧ q % 3 = 2) → M % q ≠ 2 :=
    fun q hq hq5 hc h => hEK ⟨q, hq, hq5, hc, h⟩
  have hEN' : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ (2 ^ (a / 2) ∣ q + 1 ∧ q % 3 = 2) →
      ¬ q ∣ Nat.sqrt M - 1 :=
    fun q hq hq5 hc h => hEN ⟨q, hq, hq5, hc, h⟩
  have hEKp' : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ 2 ^ (a - 1) ∣ q ^ 2 - 1 → M % q + 2 ≠ q :=
    fun q hq hq5 hc h => hEKp ⟨q, hq, hq5, hc, h⟩
  have hENp' : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ 2 ^ (a / 2) ∣ q ^ 2 - 1 → ¬ q ∣ Nat.sqrt M + 1 :=
    fun q hq hq5 hc h => hENp ⟨q, hq, hq5, hc, h⟩
  have hU2' : ∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ r → q % r = 1 →
      M % q + 2 ≠ q ∧ ¬ q ∣ Nat.sqrt M + 1 := fun q r hq hr hr5 hqr =>
    ⟨fun h => hU2 ⟨q, r, hq, hr, hr5, hqr, Or.inl h⟩, fun h => hU2 ⟨q, r, hq, hr, hr5, hqr, Or.inr h⟩⟩
  rcases ha24 with h | h
  · exact hM1 a b ha hb hab h hres.2 h17n hEL' hEK' hEN' hEKp' hENp' hU2'
  · exact hM2 a b ha hb hab h hres.2 h17n hEL' hEK' hEN' hEKp' hENp' hU2'

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1_H1_R1
