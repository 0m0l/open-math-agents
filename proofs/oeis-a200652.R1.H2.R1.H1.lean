import OMAReductions.R_oeis_a200652_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Twin primes for the finite range from 561 through 1000000 in A200652.
For related numerical evidence by maximal gaps see Kourbatov, Journal
of Integer Sequences 16 (2013), Article 13.5.2, Table 2, as pointed out
by @EHRobinson.

We check this range directly. Each digit proposes an offset for the
larger prime in [n(n+1), (n+1)(n+2)). A single gcd per block suffices
to certify both primes for every row. Mathlib's eval% supplies integers
only. The kernel checks the sieve and the coprimality of each product.
The preliminary Fermat tests only guide the witness search.
-/

namespace PronicTwins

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
  ∃ p : ℕ, n*(n+1) ≤ p+2 ∧ p+2 < (n+1)*(n+2) ∧ p.Prime ∧ (p+2).Prime

private def batch : ℕ → ℕ → ℕ → ℕ
  | 0, a, w =>
      let p := a*(a+1) + (w % 8192) % (2*a+2) - 2
      p * (p+2)
  | k+1, a, w =>
      let m := 2 ^ k
      let base := 8192 ^ m
      batch k a (w % base) * batch k (a+m) (w / base)

private theorem sound (i k a w : ℕ) (hc : (batch k a w).Coprime (sieve i)) :
    ∀ n, a ≤ n → n < a + 2^k → 561 ≤ n → n + 2 ≤ 2^i → hit n := by
  induction k generalizing a w with
  | zero =>
    intro n hn hn' hl hu
    simp only [pow_zero] at hn'
    have he : a = n := by omega
    subst a
    let p := n*(n+1) + (w % 8192) % (2*n+2) - 2
    have hw := Nat.mod_lt (w % 8192) (show 0 < 2*n+2 by omega)
    have hn0 : 4 ≤ n*(n+1) := by nlinarith
    have hp : 2 ≤ p := by unfold p; omega
    have hlow : n*(n+1) ≤ p+2 := by unfold p; omega
    have hhi : p+2 < (n+1)*(n+2) := by
      rw [show (n+1)*(n+2) = n*(n+1) + (2*n+2) by ring]
      unfold p
      omega
    have hsq : p+2 < (2^i)^2 := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_left hu 2)
      nlinarith
    change (p * (p+2)).Coprime (sieve i) at hc
    exact ⟨p, hlow, hhi,
      prime_of_test hp (by omega) (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hc),
      prime_of_test (by omega) hsq (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hc)⟩
  | succ k ih =>
    intro n hn hn' hl hu
    rw [pow_succ] at hn'
    rw [batch] at hc
    by_cases he : n < a + 2^k
    · exact ih a (w % 8192^(2^k)) (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hc)
        n hn he hl hu
    · exact ih (a + 2^k) (w / 8192^(2^k)) (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hc)
        n (by omega) (by omega) hl hu

private theorem certify (i s : ℕ) (hs : sieve i = s) (k a w : ℕ)
    (hl : 561 ≤ a) (hu : a + 2^k + 1 ≤ 2^i) (h : Nat.gcd (batch k a w) s = 1) :
    ∀ n, a ≤ n → n < a + 2^k → hit n := by
  rw [← hs] at h
  intro n hn hn'
  exact sound i k a w (Nat.coprime_iff_gcd_eq_one.mpr h) n hn hn' (by omega) (by omega)

private theorem combine {a b c : ℕ}
    (left : ∀ n, a ≤ n → n < b → hit n) (right : ∀ n, b ≤ n → n < c → hit n) :
    ∀ n, a ≤ n → n < c → hit n := by
  intro n hn hn'
  by_cases h : n < b
  · exact left n hn h
  · exact right n (le_of_not_gt h) hn'

/- All of the following functions only propose numerical witnesses.
   Their output is checked by the product gcd test in the proof. -/

private def modpow (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, y => y
  | k+1, x, e, y =>
    if e = 0 then y else
    modpow m k (x*x % m) (e/2) (if e % 2 = 0 then y else y*x % m)


private def screen (p : ℕ) : Bool :=
  (modpow p 42 2 (p-1) 1 == 1) && (modpow p 42 3 (p-1) 1 == 1) &&
  (modpow p 42 5 (p-1) 1 == 1)

private def trial (s b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, d =>
    let p := b + d - 2
    if (Nat.gcd (p*(p+2)) s == 1) && screen p && screen (p+2)
    then d
    else trial s b k (d+6)

private def pack (s : ℕ) : ℕ → ℕ → ℕ
  | 0, a =>
      let b := a*(a+1)
      trial s b 1365 ((7-b%6)%6)
  | k+1, a =>
      pack s k a + (pack s k (a+2^k) <<< (13 * 2^k))

private def proposals (k a : ℕ) := pack (sieve 10) k a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask12 : ℕ := eval% (sieve 12)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem tested12 : sieve 12 = mask12 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range561 : ∀ n, 561 ≤ n → n < 817 → hit n :=
  certify 12 mask12 tested12 8 561 (eval% (proposals 8 561))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range817 : ∀ n, 817 ≤ n → n < 945 → hit n :=
  certify 12 mask12 tested12 7 817 (eval% (proposals 7 817))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range945 : ∀ n, 945 ≤ n → n < 1009 → hit n :=
  certify 12 mask12 tested12 6 945 (eval% (proposals 6 945))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1009 : ∀ n, 1009 ≤ n → n < 1017 → hit n :=
  certify 12 mask12 tested12 3 1009 (eval% (proposals 3 1009))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1017 : ∀ n, 1017 ≤ n → n < 1021 → hit n :=
  certify 12 mask12 tested12 2 1017 (eval% (proposals 2 1017))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1021 : ∀ n, 1021 ≤ n → n < 1023 → hit n :=
  certify 12 mask12 tested12 1 1021 (eval% (proposals 1 1021))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1023 : ∀ n, 1023 ≤ n → n < 1024 → hit n :=
  certify 12 mask12 tested12 0 1023 (eval% (proposals 0 1023))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask20 : ℕ := eval% (sieve 20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem tested20 : sieve 20 = mask20 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1024 : ∀ n, 1024 ≤ n → n < 17408 → hit n :=
  certify 20 mask20 tested20 14 1024 (eval% (proposals 14 1024))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range17408 : ∀ n, 17408 ≤ n → n < 33792 → hit n :=
  certify 20 mask20 tested20 14 17408 (eval% (proposals 14 17408))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range33792 : ∀ n, 33792 ≤ n → n < 50176 → hit n :=
  certify 20 mask20 tested20 14 33792 (eval% (proposals 14 33792))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range50176 : ∀ n, 50176 ≤ n → n < 66560 → hit n :=
  certify 20 mask20 tested20 14 50176 (eval% (proposals 14 50176))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range66560 : ∀ n, 66560 ≤ n → n < 82944 → hit n :=
  certify 20 mask20 tested20 14 66560 (eval% (proposals 14 66560))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range82944 : ∀ n, 82944 ≤ n → n < 99328 → hit n :=
  certify 20 mask20 tested20 14 82944 (eval% (proposals 14 82944))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range99328 : ∀ n, 99328 ≤ n → n < 115712 → hit n :=
  certify 20 mask20 tested20 14 99328 (eval% (proposals 14 99328))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range115712 : ∀ n, 115712 ≤ n → n < 132096 → hit n :=
  certify 20 mask20 tested20 14 115712 (eval% (proposals 14 115712))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range132096 : ∀ n, 132096 ≤ n → n < 148480 → hit n :=
  certify 20 mask20 tested20 14 132096 (eval% (proposals 14 132096))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range148480 : ∀ n, 148480 ≤ n → n < 164864 → hit n :=
  certify 20 mask20 tested20 14 148480 (eval% (proposals 14 148480))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range164864 : ∀ n, 164864 ≤ n → n < 181248 → hit n :=
  certify 20 mask20 tested20 14 164864 (eval% (proposals 14 164864))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range181248 : ∀ n, 181248 ≤ n → n < 197632 → hit n :=
  certify 20 mask20 tested20 14 181248 (eval% (proposals 14 181248))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range197632 : ∀ n, 197632 ≤ n → n < 214016 → hit n :=
  certify 20 mask20 tested20 14 197632 (eval% (proposals 14 197632))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range214016 : ∀ n, 214016 ≤ n → n < 230400 → hit n :=
  certify 20 mask20 tested20 14 214016 (eval% (proposals 14 214016))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range230400 : ∀ n, 230400 ≤ n → n < 246784 → hit n :=
  certify 20 mask20 tested20 14 230400 (eval% (proposals 14 230400))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range246784 : ∀ n, 246784 ≤ n → n < 263168 → hit n :=
  certify 20 mask20 tested20 14 246784 (eval% (proposals 14 246784))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range263168 : ∀ n, 263168 ≤ n → n < 279552 → hit n :=
  certify 20 mask20 tested20 14 263168 (eval% (proposals 14 263168))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range279552 : ∀ n, 279552 ≤ n → n < 295936 → hit n :=
  certify 20 mask20 tested20 14 279552 (eval% (proposals 14 279552))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range295936 : ∀ n, 295936 ≤ n → n < 312320 → hit n :=
  certify 20 mask20 tested20 14 295936 (eval% (proposals 14 295936))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range312320 : ∀ n, 312320 ≤ n → n < 328704 → hit n :=
  certify 20 mask20 tested20 14 312320 (eval% (proposals 14 312320))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range328704 : ∀ n, 328704 ≤ n → n < 345088 → hit n :=
  certify 20 mask20 tested20 14 328704 (eval% (proposals 14 328704))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range345088 : ∀ n, 345088 ≤ n → n < 361472 → hit n :=
  certify 20 mask20 tested20 14 345088 (eval% (proposals 14 345088))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range361472 : ∀ n, 361472 ≤ n → n < 377856 → hit n :=
  certify 20 mask20 tested20 14 361472 (eval% (proposals 14 361472))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range377856 : ∀ n, 377856 ≤ n → n < 394240 → hit n :=
  certify 20 mask20 tested20 14 377856 (eval% (proposals 14 377856))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range394240 : ∀ n, 394240 ≤ n → n < 410624 → hit n :=
  certify 20 mask20 tested20 14 394240 (eval% (proposals 14 394240))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range410624 : ∀ n, 410624 ≤ n → n < 427008 → hit n :=
  certify 20 mask20 tested20 14 410624 (eval% (proposals 14 410624))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range427008 : ∀ n, 427008 ≤ n → n < 443392 → hit n :=
  certify 20 mask20 tested20 14 427008 (eval% (proposals 14 427008))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range443392 : ∀ n, 443392 ≤ n → n < 459776 → hit n :=
  certify 20 mask20 tested20 14 443392 (eval% (proposals 14 443392))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range459776 : ∀ n, 459776 ≤ n → n < 476160 → hit n :=
  certify 20 mask20 tested20 14 459776 (eval% (proposals 14 459776))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range476160 : ∀ n, 476160 ≤ n → n < 492544 → hit n :=
  certify 20 mask20 tested20 14 476160 (eval% (proposals 14 476160))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range492544 : ∀ n, 492544 ≤ n → n < 508928 → hit n :=
  certify 20 mask20 tested20 14 492544 (eval% (proposals 14 492544))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range508928 : ∀ n, 508928 ≤ n → n < 525312 → hit n :=
  certify 20 mask20 tested20 14 508928 (eval% (proposals 14 508928))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range525312 : ∀ n, 525312 ≤ n → n < 541696 → hit n :=
  certify 20 mask20 tested20 14 525312 (eval% (proposals 14 525312))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range541696 : ∀ n, 541696 ≤ n → n < 558080 → hit n :=
  certify 20 mask20 tested20 14 541696 (eval% (proposals 14 541696))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range558080 : ∀ n, 558080 ≤ n → n < 574464 → hit n :=
  certify 20 mask20 tested20 14 558080 (eval% (proposals 14 558080))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range574464 : ∀ n, 574464 ≤ n → n < 590848 → hit n :=
  certify 20 mask20 tested20 14 574464 (eval% (proposals 14 574464))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range590848 : ∀ n, 590848 ≤ n → n < 607232 → hit n :=
  certify 20 mask20 tested20 14 590848 (eval% (proposals 14 590848))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range607232 : ∀ n, 607232 ≤ n → n < 623616 → hit n :=
  certify 20 mask20 tested20 14 607232 (eval% (proposals 14 607232))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range623616 : ∀ n, 623616 ≤ n → n < 640000 → hit n :=
  certify 20 mask20 tested20 14 623616 (eval% (proposals 14 623616))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range640000 : ∀ n, 640000 ≤ n → n < 656384 → hit n :=
  certify 20 mask20 tested20 14 640000 (eval% (proposals 14 640000))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range656384 : ∀ n, 656384 ≤ n → n < 672768 → hit n :=
  certify 20 mask20 tested20 14 656384 (eval% (proposals 14 656384))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range672768 : ∀ n, 672768 ≤ n → n < 689152 → hit n :=
  certify 20 mask20 tested20 14 672768 (eval% (proposals 14 672768))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range689152 : ∀ n, 689152 ≤ n → n < 705536 → hit n :=
  certify 20 mask20 tested20 14 689152 (eval% (proposals 14 689152))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range705536 : ∀ n, 705536 ≤ n → n < 721920 → hit n :=
  certify 20 mask20 tested20 14 705536 (eval% (proposals 14 705536))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range721920 : ∀ n, 721920 ≤ n → n < 738304 → hit n :=
  certify 20 mask20 tested20 14 721920 (eval% (proposals 14 721920))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range738304 : ∀ n, 738304 ≤ n → n < 754688 → hit n :=
  certify 20 mask20 tested20 14 738304 (eval% (proposals 14 738304))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range754688 : ∀ n, 754688 ≤ n → n < 771072 → hit n :=
  certify 20 mask20 tested20 14 754688 (eval% (proposals 14 754688))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range771072 : ∀ n, 771072 ≤ n → n < 787456 → hit n :=
  certify 20 mask20 tested20 14 771072 (eval% (proposals 14 771072))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range787456 : ∀ n, 787456 ≤ n → n < 803840 → hit n :=
  certify 20 mask20 tested20 14 787456 (eval% (proposals 14 787456))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range803840 : ∀ n, 803840 ≤ n → n < 820224 → hit n :=
  certify 20 mask20 tested20 14 803840 (eval% (proposals 14 803840))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range820224 : ∀ n, 820224 ≤ n → n < 836608 → hit n :=
  certify 20 mask20 tested20 14 820224 (eval% (proposals 14 820224))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range836608 : ∀ n, 836608 ≤ n → n < 852992 → hit n :=
  certify 20 mask20 tested20 14 836608 (eval% (proposals 14 836608))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range852992 : ∀ n, 852992 ≤ n → n < 869376 → hit n :=
  certify 20 mask20 tested20 14 852992 (eval% (proposals 14 852992))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range869376 : ∀ n, 869376 ≤ n → n < 885760 → hit n :=
  certify 20 mask20 tested20 14 869376 (eval% (proposals 14 869376))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range885760 : ∀ n, 885760 ≤ n → n < 902144 → hit n :=
  certify 20 mask20 tested20 14 885760 (eval% (proposals 14 885760))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range902144 : ∀ n, 902144 ≤ n → n < 918528 → hit n :=
  certify 20 mask20 tested20 14 902144 (eval% (proposals 14 902144))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range918528 : ∀ n, 918528 ≤ n → n < 934912 → hit n :=
  certify 20 mask20 tested20 14 918528 (eval% (proposals 14 918528))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range934912 : ∀ n, 934912 ≤ n → n < 951296 → hit n :=
  certify 20 mask20 tested20 14 934912 (eval% (proposals 14 934912))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range951296 : ∀ n, 951296 ≤ n → n < 967680 → hit n :=
  certify 20 mask20 tested20 14 951296 (eval% (proposals 14 951296))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range967680 : ∀ n, 967680 ≤ n → n < 984064 → hit n :=
  certify 20 mask20 tested20 14 967680 (eval% (proposals 14 967680))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range984064 : ∀ n, 984064 ≤ n → n < 992256 → hit n :=
  certify 20 mask20 tested20 13 984064 (eval% (proposals 13 984064))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range992256 : ∀ n, 992256 ≤ n → n < 996352 → hit n :=
  certify 20 mask20 tested20 12 992256 (eval% (proposals 12 992256))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range996352 : ∀ n, 996352 ≤ n → n < 998400 → hit n :=
  certify 20 mask20 tested20 11 996352 (eval% (proposals 11 996352))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range998400 : ∀ n, 998400 ≤ n → n < 999424 → hit n :=
  certify 20 mask20 tested20 10 998400 (eval% (proposals 10 998400))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range999424 : ∀ n, 999424 ≤ n → n < 999936 → hit n :=
  certify 20 mask20 tested20 9 999424 (eval% (proposals 9 999424))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range999936 : ∀ n, 999936 ≤ n → n < 1000000 → hit n :=
  certify 20 mask20 tested20 6 999936 (eval% (proposals 6 999936))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1000000 : ∀ n, 1000000 ≤ n → n < 1000001 → hit n :=
  certify 20 mask20 tested20 0 1000000 (eval% (proposals 0 1000000))
    (by decide) (by decide) (by decide +kernel)

private theorem result : ∀ n, 561 ≤ n → n < 1000001 → hit n :=
  (combine (combine (combine (combine (combine (combine range561
    range817)
    (combine range945
    range1009))
    (combine (combine range1017
    range1021)
    (combine range1023
    (combine range1024
    range17408))))
    (combine (combine (combine range33792
    range50176)
    (combine range66560
    range82944))
    (combine (combine range99328
    range115712)
    (combine range132096
    (combine range148480
    range164864)))))
    (combine (combine (combine (combine range181248
    range197632)
    (combine range214016
    range230400))
    (combine (combine range246784
    range263168)
    (combine range279552
    (combine range295936
    range312320))))
    (combine (combine (combine range328704
    range345088)
    (combine range361472
    (combine range377856
    range394240)))
    (combine (combine range410624
    range427008)
    (combine range443392
    (combine range459776
    range476160))))))
    (combine (combine (combine (combine (combine range492544
    range508928)
    (combine range525312
    range541696))
    (combine (combine range558080
    range574464)
    (combine range590848
    (combine range607232
    range623616))))
    (combine (combine (combine range640000
    range656384)
    (combine range672768
    range689152))
    (combine (combine range705536
    range721920)
    (combine range738304
    (combine range754688
    range771072)))))
    (combine (combine (combine (combine range787456
    range803840)
    (combine range820224
    range836608))
    (combine (combine range852992
    range869376)
    (combine range885760
    (combine range902144
    range918528))))
    (combine (combine (combine range934912
    range951296)
    (combine range967680
    (combine range984064
    range992256)))
    (combine (combine range996352
    range998400)
    (combine range999424
    (combine range999936
    range1000000)))))))

end PronicTwins

theorem OMA.solution : OMA.R_oeis_a200652_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p, ha, hb, hp, hq⟩ := PronicTwins.result n hl (by omega)
  exact ⟨p, ha, hb, hp, hq⟩
