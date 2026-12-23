import OMAReductions.R_oeis_a227908_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
For the 999357 integers from 644 through 1000000, we verify a list
of Goldbach pairs and the extra quadratic prime condition in blocks.

The calculations using Mathlib's eval% just supply natural-number
witnesses. A digit in base 16384 proposes q as an odd number above
a cutoff. Fermat tests to bases 2, 3 and 5 help choose the digits, but no
probable-prime test is used to establish primality.

The proof checks all digits in the kernel. Recover p by subtraction,
rejecting values below two. Form two products, one of p*q and the
other of (p-1)^2+q^2. Each is coprime to a sieving integer that
includes every possible least prime factor of a composite entry.
To cover (m,2m], use (2m choose m). We also check the sieving
integers themselves in the kernel.
-/

namespace GoldPairs

private def batch (f : ℕ → ℕ → ℕ) (low : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, w =>
      let q := low + 1 + 2 * (w % 16384)
      f (2*a - q) q
  | k+1, a, w =>
      let m := 2 ^ k
      let base := 16384 ^ m
      batch f low k a (w % base) * batch f low k (a+m) (w / base)

private def checkPQ (p q : ℕ) := if 1 < p then p*q else 2

private def quadratic (p q : ℕ) := (p-1)^2 + q^2

private def ok (s t lo k a w : ℕ) : Bool :=
  (Nat.gcd (batch checkPQ lo k a w) s == 1) &&
  (Nat.gcd (batch quadratic lo k a w) t == 1)

private def small (a : ℕ) : ℕ :=
  let t := a * (a + 15)
  (((t * (t + 14)) * ((t + 26) * (t + 36))) * (((t + 44) * (t + 50)) * ((t + 54) * (t + 56))))

private theorem small_eq (a : ℕ) : small a = a.ascFactorial 16 := by
  unfold small
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private def tree : ℕ → ℕ → ℕ
  | 0, a => small a
  | k+1, a => tree k a * tree k (a + 16 * 2^k)

private theorem tree_eq (k a : ℕ) : tree k a = a.ascFactorial (16 * 2^k) := by
  induction k generalizing a with
  | zero => simpa only [tree, pow_zero, mul_one] using small_eq a
  | succ k ih =>
    rw [tree, ih, ih, Nat.ascFactorial_mul_ascFactorial]
    congr 1
    ring

private def span (k a : ℕ) : ℕ :=
  if k < 4 then a.ascFactorial (2^k) else tree (k-4) a

private theorem span_eq (k a : ℕ) : span k a = a.ascFactorial (2^k) := by
  unfold span
  split
  · rfl
  · rename_i h
    rw [tree_eq]
    have hpow : 16 * 2^(k-4) = (2:ℕ)^k := by
      rw [show (16:ℕ) = 2^4 by decide, ← pow_add, show 4 + (k-4) = k by omega]
    rw [hpow]

/-- The product of the central binomial coefficients at powers of two below 2^k.
    The numerator and denominator for each factor are computed separately. -/
private def sieve : ℕ → ℕ
  | 0 => 1
  | k+1 => sieve k * (span k (2^k + 1) / span k 1)

private theorem step (k : ℕ) :
    sieve (k+1) = sieve k * ((2^k + 2^k).choose (2^k)) := by
  rw [sieve, span_eq, span_eq, Nat.one_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

private theorem covered {p : ℕ} (hp : p.Prime) (k : ℕ) (hle : p ≤ 2^k) :
    p ∣ sieve k := by
  induction k with
  | zero => have := hp.two_le; rw [pow_zero] at hle; omega
  | succ k ih =>
    rw [step]
    rw [pow_succ, Nat.mul_two] at hle
    by_cases h : p ≤ 2^k
    · exact dvd_mul_of_dvd_left (ih h) _
    · exact dvd_mul_of_dvd_right (hp.dvd_choose_add (lt_of_not_ge h) (lt_of_not_ge h) hle) _

private theorem prime_of_test {m x : ℕ} (hx : 2 ≤ x) (hs : x < (2^m)^2)
    (hc : x.Coprime (sieve m)) : x.Prime := by
  by_contra hn
  have hq := Nat.minFac_prime (show x ≠ 1 by omega)
  have hle : x.minFac ≤ 2^m := by
    by_contra! h
    exact (not_le_of_gt hs) (le_trans (Nat.pow_le_pow_left h.le 2)
      (Nat.minFac_sq_le_self (by omega) hn))
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (covered hq m hle)
  rw [hc.gcd_eq_one] at hd
  exact hq.ne_one (Nat.eq_one_of_dvd_one hd)

private def hit (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ (quadratic p q).Prime

private theorem one (i j a w : ℕ) (hi : 1 ≤ i)
    (hsmall : 2 * a ≤ (2^i)^2) (hbig : 2 * a ≤ 2^j)
    (hs : (batch checkPQ (2^i) 0 a w).Coprime (sieve i))
    (ht : (batch quadratic (2^i) 0 a w).Coprime (sieve j)) : hit a := by
  let q := 2^i + 1 + 2 * (w % 16384)
  let p := 2*a - q
  change (checkPQ p q).Coprime (sieve i) at hs
  change (quadratic p q).Coprime (sieve j) at ht
  have hi' : 2 ≤ (2:ℕ)^i := by simpa using Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hi
  have hq : 2 ≤ q := by unfold q; omega
  have hp : 1 < p := by
    by_contra h
    rw [checkPQ, if_neg h] at hs
    have hd := Nat.dvd_gcd (dvd_refl (2:ℕ)) (covered Nat.prime_two i hi')
    rw [hs.gcd_eq_one] at hd
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_one hd)
  rw [checkPQ, if_pos hp] at hs
  have heq : p+q = 2*a := by unfold p at *; omega
  refine ⟨p, q, prime_of_test hp (by omega) (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hs),
    prime_of_test hq (by omega) (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hs),
    heq, prime_of_test ?_ ?_ ht⟩
  · unfold quadratic; nlinarith
  · have ha : p+q ≤ 2^j := heq.trans_le hbig
    have hp' : (p-1)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left ha 2)
    unfold quadratic
    nlinarith

private theorem sound (i j k a w : ℕ) (hi : 1 ≤ i)
    (hsmall : 2 * (a + 2^k) ≤ (2^i)^2) (hbig : 2 * (a + 2^k) ≤ 2^j)
    (hs : (batch checkPQ (2^i) k a w).Coprime (sieve i))
    (ht : (batch quadratic (2^i) k a w).Coprime (sieve j)) :
    ∀ n, a ≤ n → n < a + 2^k → hit n := by
  induction k generalizing a w with
  | zero =>
    intro n hn hn'
    simp only [pow_zero] at hn' hsmall hbig
    have : n = a := by omega
    subst n
    exact one i j a w hi (by omega) (by omega) hs ht
  | succ k ih =>
    intro n hn hn'
    rw [pow_succ] at hn' hsmall hbig
    rw [batch] at hs ht
    by_cases he : n < a + 2^k
    · exact ih a (w % 16384^(2^k)) (by omega) (by omega)
        (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hs)
        (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) ht) n hn he
    · exact ih (a + 2^k) (w / 16384^(2^k)) (by omega) (by omega)
        (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hs)
        (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) ht) n (by omega) (by omega)

private theorem certify (i j s t : ℕ) (si : sieve i = s) (tj : sieve j = t)
    (k a w : ℕ) (hi : 1 ≤ i) (hsmall : 2 * (a + 2^k) ≤ (2^i)^2)
    (hbig : 2 * (a + 2^k) ≤ 2^j) (ho : ok s t (2^i) k a w = true) :
    ∀ n, a ≤ n → n < a + 2^k → hit n := by
  rw [← si, ← tj, ok, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ho
  exact sound i j k a w hi hsmall hbig (Nat.coprime_iff_gcd_eq_one.mpr ho.1)
    (Nat.coprime_iff_gcd_eq_one.mpr ho.2)


private theorem combine {a b c : ℕ}
    (left : ∀ n, a ≤ n → n < b → hit n) (right : ∀ n, b ≤ n → n < c → hit n) :
    ∀ n, a ≤ n → n < c → hit n := by
  intro n hn hn'
  by_cases h : n < b
  · exact left n hn h
  · exact right n (le_of_not_gt h) hn'
/- All of the following functions only propose numerical witnesses.
   Their output is checked by the two gcd tests in the proof. -/

private def modpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | k+1, x, e, y =>
    if e = 0 then y else
    modpow m k (x*x % m) (e/2) (if e % 2 = 0 then y else y*x % m)

private def trial (a s : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs =>
    let p := 2*a - q
    let r := quadratic p q
    if (1 < p) && (Nat.gcd (p*r) s == 1) && (modpow r 43 2 (r-1) 1 == 1) &&
        (modpow r 43 3 (r-1) 1 == 1) && (modpow r 43 5 (r-1) 1 == 1) then q
    else trial a s qs

private def candidates (b s : ℕ) : List ℕ :=
  ((List.range 16384).map (fun u => b+1+2*u)).filter (fun q => Nat.gcd q s == 1)

private def pack (b s : ℕ) (qs : List ℕ) : ℕ → ℕ → ℕ
  | 0, a => (trial a s qs - b - 1) / 2
  | k+1, a =>
      pack b s qs k a + (pack b s qs k (a+2^k) <<< (14 * 2^k))

private def proposals (i s k a : ℕ) : ℕ :=
  pack (2^i) s (candidates (2^i) s) k a


set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask8 : ℕ := eval% (sieve 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem tested8 : sieve 8 = mask8 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask15 : ℕ := eval% (sieve 15)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem tested15 : sieve 15 = mask15 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask11 : ℕ := eval% (sieve 11)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem tested11 : sieve 11 = mask11 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask21 : ℕ := eval% (sieve 21)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem tested21 : sieve 21 = mask21 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range644 : ∀ n, 644 ≤ n → n < 8836 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 13 644
    (eval% (proposals 8 mask8 13 644))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range8836 : ∀ n, 8836 ≤ n → n < 12932 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 12 8836
    (eval% (proposals 8 mask8 12 8836))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range12932 : ∀ n, 12932 ≤ n → n < 14980 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 11 12932
    (eval% (proposals 8 mask8 11 12932))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range14980 : ∀ n, 14980 ≤ n → n < 16004 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 10 14980
    (eval% (proposals 8 mask8 10 14980))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16004 : ∀ n, 16004 ≤ n → n < 16260 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 8 16004
    (eval% (proposals 8 mask8 8 16004))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16260 : ∀ n, 16260 ≤ n → n < 16324 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 6 16260
    (eval% (proposals 8 mask8 6 16260))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16324 : ∀ n, 16324 ≤ n → n < 16356 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 5 16324
    (eval% (proposals 8 mask8 5 16324))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16356 : ∀ n, 16356 ≤ n → n < 16372 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 4 16356
    (eval% (proposals 8 mask8 4 16356))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16372 : ∀ n, 16372 ≤ n → n < 16380 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 3 16372
    (eval% (proposals 8 mask8 3 16372))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16380 : ∀ n, 16380 ≤ n → n < 16384 → hit n :=
  certify 8 15 mask8 mask15 tested8 tested15 2 16380
    (eval% (proposals 8 mask8 2 16380))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range16384 : ∀ n, 16384 ≤ n → n < 32768 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 16384
    (eval% (proposals 11 mask11 14 16384))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range32768 : ∀ n, 32768 ≤ n → n < 49152 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 32768
    (eval% (proposals 11 mask11 14 32768))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range49152 : ∀ n, 49152 ≤ n → n < 65536 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 49152
    (eval% (proposals 11 mask11 14 49152))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range65536 : ∀ n, 65536 ≤ n → n < 81920 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 65536
    (eval% (proposals 11 mask11 14 65536))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range81920 : ∀ n, 81920 ≤ n → n < 98304 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 81920
    (eval% (proposals 11 mask11 14 81920))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range98304 : ∀ n, 98304 ≤ n → n < 114688 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 98304
    (eval% (proposals 11 mask11 14 98304))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range114688 : ∀ n, 114688 ≤ n → n < 131072 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 114688
    (eval% (proposals 11 mask11 14 114688))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range131072 : ∀ n, 131072 ≤ n → n < 147456 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 131072
    (eval% (proposals 11 mask11 14 131072))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range147456 : ∀ n, 147456 ≤ n → n < 163840 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 147456
    (eval% (proposals 11 mask11 14 147456))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range163840 : ∀ n, 163840 ≤ n → n < 180224 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 163840
    (eval% (proposals 11 mask11 14 163840))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range180224 : ∀ n, 180224 ≤ n → n < 196608 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 180224
    (eval% (proposals 11 mask11 14 180224))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range196608 : ∀ n, 196608 ≤ n → n < 212992 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 196608
    (eval% (proposals 11 mask11 14 196608))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range212992 : ∀ n, 212992 ≤ n → n < 229376 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 212992
    (eval% (proposals 11 mask11 14 212992))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range229376 : ∀ n, 229376 ≤ n → n < 245760 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 229376
    (eval% (proposals 11 mask11 14 229376))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range245760 : ∀ n, 245760 ≤ n → n < 262144 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 245760
    (eval% (proposals 11 mask11 14 245760))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range262144 : ∀ n, 262144 ≤ n → n < 278528 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 262144
    (eval% (proposals 11 mask11 14 262144))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range278528 : ∀ n, 278528 ≤ n → n < 294912 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 278528
    (eval% (proposals 11 mask11 14 278528))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range294912 : ∀ n, 294912 ≤ n → n < 311296 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 294912
    (eval% (proposals 11 mask11 14 294912))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range311296 : ∀ n, 311296 ≤ n → n < 327680 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 311296
    (eval% (proposals 11 mask11 14 311296))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range327680 : ∀ n, 327680 ≤ n → n < 344064 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 327680
    (eval% (proposals 11 mask11 14 327680))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range344064 : ∀ n, 344064 ≤ n → n < 360448 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 344064
    (eval% (proposals 11 mask11 14 344064))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range360448 : ∀ n, 360448 ≤ n → n < 376832 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 360448
    (eval% (proposals 11 mask11 14 360448))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range376832 : ∀ n, 376832 ≤ n → n < 393216 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 376832
    (eval% (proposals 11 mask11 14 376832))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range393216 : ∀ n, 393216 ≤ n → n < 409600 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 393216
    (eval% (proposals 11 mask11 14 393216))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range409600 : ∀ n, 409600 ≤ n → n < 425984 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 409600
    (eval% (proposals 11 mask11 14 409600))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range425984 : ∀ n, 425984 ≤ n → n < 442368 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 425984
    (eval% (proposals 11 mask11 14 425984))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range442368 : ∀ n, 442368 ≤ n → n < 458752 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 442368
    (eval% (proposals 11 mask11 14 442368))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range458752 : ∀ n, 458752 ≤ n → n < 475136 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 458752
    (eval% (proposals 11 mask11 14 458752))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range475136 : ∀ n, 475136 ≤ n → n < 491520 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 475136
    (eval% (proposals 11 mask11 14 475136))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range491520 : ∀ n, 491520 ≤ n → n < 507904 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 491520
    (eval% (proposals 11 mask11 14 491520))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range507904 : ∀ n, 507904 ≤ n → n < 524288 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 507904
    (eval% (proposals 11 mask11 14 507904))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range524288 : ∀ n, 524288 ≤ n → n < 540672 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 524288
    (eval% (proposals 11 mask11 14 524288))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range540672 : ∀ n, 540672 ≤ n → n < 557056 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 540672
    (eval% (proposals 11 mask11 14 540672))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range557056 : ∀ n, 557056 ≤ n → n < 573440 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 557056
    (eval% (proposals 11 mask11 14 557056))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range573440 : ∀ n, 573440 ≤ n → n < 589824 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 573440
    (eval% (proposals 11 mask11 14 573440))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range589824 : ∀ n, 589824 ≤ n → n < 606208 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 589824
    (eval% (proposals 11 mask11 14 589824))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range606208 : ∀ n, 606208 ≤ n → n < 622592 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 606208
    (eval% (proposals 11 mask11 14 606208))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range622592 : ∀ n, 622592 ≤ n → n < 638976 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 622592
    (eval% (proposals 11 mask11 14 622592))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range638976 : ∀ n, 638976 ≤ n → n < 655360 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 638976
    (eval% (proposals 11 mask11 14 638976))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range655360 : ∀ n, 655360 ≤ n → n < 671744 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 655360
    (eval% (proposals 11 mask11 14 655360))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range671744 : ∀ n, 671744 ≤ n → n < 688128 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 671744
    (eval% (proposals 11 mask11 14 671744))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range688128 : ∀ n, 688128 ≤ n → n < 704512 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 688128
    (eval% (proposals 11 mask11 14 688128))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range704512 : ∀ n, 704512 ≤ n → n < 720896 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 704512
    (eval% (proposals 11 mask11 14 704512))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range720896 : ∀ n, 720896 ≤ n → n < 737280 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 720896
    (eval% (proposals 11 mask11 14 720896))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range737280 : ∀ n, 737280 ≤ n → n < 753664 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 737280
    (eval% (proposals 11 mask11 14 737280))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range753664 : ∀ n, 753664 ≤ n → n < 770048 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 753664
    (eval% (proposals 11 mask11 14 753664))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range770048 : ∀ n, 770048 ≤ n → n < 786432 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 770048
    (eval% (proposals 11 mask11 14 770048))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range786432 : ∀ n, 786432 ≤ n → n < 802816 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 786432
    (eval% (proposals 11 mask11 14 786432))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range802816 : ∀ n, 802816 ≤ n → n < 819200 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 802816
    (eval% (proposals 11 mask11 14 802816))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range819200 : ∀ n, 819200 ≤ n → n < 835584 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 819200
    (eval% (proposals 11 mask11 14 819200))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range835584 : ∀ n, 835584 ≤ n → n < 851968 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 835584
    (eval% (proposals 11 mask11 14 835584))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range851968 : ∀ n, 851968 ≤ n → n < 868352 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 851968
    (eval% (proposals 11 mask11 14 851968))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range868352 : ∀ n, 868352 ≤ n → n < 884736 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 868352
    (eval% (proposals 11 mask11 14 868352))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range884736 : ∀ n, 884736 ≤ n → n < 901120 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 884736
    (eval% (proposals 11 mask11 14 884736))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range901120 : ∀ n, 901120 ≤ n → n < 917504 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 901120
    (eval% (proposals 11 mask11 14 901120))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range917504 : ∀ n, 917504 ≤ n → n < 933888 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 917504
    (eval% (proposals 11 mask11 14 917504))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range933888 : ∀ n, 933888 ≤ n → n < 950272 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 933888
    (eval% (proposals 11 mask11 14 933888))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range950272 : ∀ n, 950272 ≤ n → n < 966656 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 950272
    (eval% (proposals 11 mask11 14 950272))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range966656 : ∀ n, 966656 ≤ n → n < 983040 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 966656
    (eval% (proposals 11 mask11 14 966656))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range983040 : ∀ n, 983040 ≤ n → n < 999424 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 14 983040
    (eval% (proposals 11 mask11 14 983040))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range999424 : ∀ n, 999424 ≤ n → n < 999936 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 9 999424
    (eval% (proposals 11 mask11 9 999424))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range999936 : ∀ n, 999936 ≤ n → n < 1000000 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 6 999936
    (eval% (proposals 11 mask11 6 999936))
    (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1000000 : ∀ n, 1000000 ≤ n → n < 1000001 → hit n :=
  certify 11 21 mask11 mask21 tested11 tested21 0 1000000
    (eval% (proposals 11 mask11 0 1000000))
    (by decide) (by decide) (by decide) (by decide +kernel)

private theorem result : ∀ n, 644 ≤ n → n < 1000001 → hit n :=
  (combine (combine (combine (combine (combine (combine range644
    range8836)
    (combine range12932
    range14980))
    (combine (combine range16004
    range16260)
    (combine range16324
    (combine range16356
    range16372))))
    (combine (combine (combine range16380
    range16384)
    (combine range32768
    range49152))
    (combine (combine range65536
    range81920)
    (combine range98304
    (combine range114688
    range131072)))))
    (combine (combine (combine (combine range147456
    range163840)
    (combine range180224
    range196608))
    (combine (combine range212992
    range229376)
    (combine range245760
    (combine range262144
    range278528))))
    (combine (combine (combine range294912
    range311296)
    (combine range327680
    range344064))
    (combine (combine range360448
    range376832)
    (combine range393216
    (combine range409600
    range425984))))))
    (combine (combine (combine (combine (combine range442368
    range458752)
    (combine range475136
    range491520))
    (combine (combine range507904
    range524288)
    (combine range540672
    (combine range557056
    range573440))))
    (combine (combine (combine range589824
    range606208)
    (combine range622592
    range638976))
    (combine (combine range655360
    range671744)
    (combine range688128
    (combine range704512
    range720896)))))
    (combine (combine (combine (combine range737280
    range753664)
    (combine range770048
    range786432))
    (combine (combine range802816
    range819200)
    (combine range835584
    (combine range851968
    range868352))))
    (combine (combine (combine range884736
    range901120)
    (combine range917504
    (combine range933888
    range950272)))
    (combine (combine range966656
    range983040)
    (combine range999424
    (combine range999936
    range1000000)))))))

end GoldPairs

theorem OMA.solution : OMA.R_oeis_a227908_R1_H2_R1.H1 := by
  intro n _ _ hn hn'
  exact GoldPairs.result n hn (by omega)
