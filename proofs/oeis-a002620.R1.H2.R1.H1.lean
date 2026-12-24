import OMAReductions.R_oeis_a002620_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Finite Oppermann intervals (m*m+m, (m+1)*(m+1)), with m even.
Matt Visser, Strong version of Andrica's conjecture, section 3,
https://arxiv.org/abs/1812.02762, gives a wider numerical verification
using prime gaps (reference pointed out by @para1lel).

Here we certify this range directly. Each ten-bit digit gives a
positive offset from the lower endpoint. Mathlib's eval% supplies
numbers only. The kernel checks that every block product is coprime
to a number containing all primes up to 2^20, and verifies this
sieving number independently. The Fermat screens used to propose
witnesses are never assumed to prove primality.
-/

namespace IntervalSieve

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


private def row (n : ℕ) := 2*n + 0

private def lower (m : ℕ) := m*m+m

private def hit (n : ℕ) : Prop :=
  let m := row n
  ∃ p : ℕ, p.Prime ∧ m*m+m < p ∧ p < (m+1)*(m+1)

private def batch : ℕ → ℕ → ℕ → ℕ
  | 0, a, w => lower (row a) + 1 + (w % 1024)
  | k+1, a, w =>
      let m := 2 ^ k
      let base := 1024 ^ m
      batch k a (w % base) * batch k (a+m) (w / base)

private theorem sound (k a w : ℕ) (hc : (batch k a w).Coprime (sieve 20)) :
    ∀ n, a ≤ n → n < a + 2^k → 1000 ≤ n → n ≤ 500000 → hit n := by
  induction k generalizing a w with
  | zero =>
    intro n hn hn' hl hu
    simp only [pow_zero] at hn'
    have he : a = n := by omega
    subst a
    let m := row n
    have hm : 2000 ≤ m := by unfold m row; omega
    have hm' : m ≤ 1000001 := by unfold m row; omega
    have hw := Nat.mod_lt w (show 0 < 1024 by decide)
    let p := lower m + 1 + w % 1024
    have hlo : m*m+m < p := by unfold p lower; omega
    have hhi : p < (m+1)*(m+1) := by unfold p lower; nlinarith
    have hq : 2 ≤ p := by nlinarith
    have hb : p < ((2:ℕ)^20)^2 := by
      have hd := Nat.pow_le_pow_left hm' 2
      nlinarith
    exact ⟨p, prime_of_test hq hb hc, hlo, hhi⟩
  | succ k ih =>
    intro n hn hn' hl hu
    rw [pow_succ] at hn'
    rw [batch] at hc
    by_cases he : n < a + 2^k
    · exact ih a (w % 1024^(2^k)) (Nat.Coprime.of_dvd_left (dvd_mul_right _ _) hc)
        n hn he hl hu
    · exact ih (a + 2^k) (w / 1024^(2^k)) (Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hc)
        n (by omega) (by omega) hl hu

private theorem certify (s : ℕ) (hs : sieve 20 = s) (k a w : ℕ)
    (hl : 1000 ≤ a) (hu : a + 2^k ≤ 500001) (h : Nat.gcd (batch k a w) s = 1) :
    ∀ n, a ≤ n → n < a + 2^k → hit n := by
  rw [← hs] at h
  intro n hn hn'
  exact sound k a w (Nat.coprime_iff_gcd_eq_one.mpr h) n hn hn' (by omega) (by omega)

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


private def trial (s b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, d =>
    let p := b + 1 + d
    if (Nat.gcd p s == 1) && (modpow p 42 2 (p-1) 1 == 1) &&
        (modpow p 42 3 (p-1) 1 == 1) && (modpow p 42 5 (p-1) 1 == 1)
    then d
    else trial s b k (d+2)

private def pack (s : ℕ) : ℕ → ℕ → ℕ
  | 0, a =>
      let b := lower (row a)
      trial s b 512 (b % 2)
  | k+1, a =>
      pack s k a + (pack s k (a+2^k) <<< (10 * 2^k))

private def proposals (k a : ℕ) := pack (sieve 10) k a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private def mask : ℕ := eval% (sieve 20)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem checked : sieve 20 = mask := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range1001 : ∀ n, 1001 ≤ n → n < 17385 → hit n :=
  certify mask checked 14 1001 (eval% (proposals 14 1001))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range17385 : ∀ n, 17385 ≤ n → n < 33769 → hit n :=
  certify mask checked 14 17385 (eval% (proposals 14 17385))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range33769 : ∀ n, 33769 ≤ n → n < 50153 → hit n :=
  certify mask checked 14 33769 (eval% (proposals 14 33769))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range50153 : ∀ n, 50153 ≤ n → n < 66537 → hit n :=
  certify mask checked 14 50153 (eval% (proposals 14 50153))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range66537 : ∀ n, 66537 ≤ n → n < 82921 → hit n :=
  certify mask checked 14 66537 (eval% (proposals 14 66537))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range82921 : ∀ n, 82921 ≤ n → n < 99305 → hit n :=
  certify mask checked 14 82921 (eval% (proposals 14 82921))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range99305 : ∀ n, 99305 ≤ n → n < 115689 → hit n :=
  certify mask checked 14 99305 (eval% (proposals 14 99305))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range115689 : ∀ n, 115689 ≤ n → n < 132073 → hit n :=
  certify mask checked 14 115689 (eval% (proposals 14 115689))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range132073 : ∀ n, 132073 ≤ n → n < 148457 → hit n :=
  certify mask checked 14 132073 (eval% (proposals 14 132073))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range148457 : ∀ n, 148457 ≤ n → n < 164841 → hit n :=
  certify mask checked 14 148457 (eval% (proposals 14 148457))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range164841 : ∀ n, 164841 ≤ n → n < 181225 → hit n :=
  certify mask checked 14 164841 (eval% (proposals 14 164841))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range181225 : ∀ n, 181225 ≤ n → n < 197609 → hit n :=
  certify mask checked 14 181225 (eval% (proposals 14 181225))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range197609 : ∀ n, 197609 ≤ n → n < 213993 → hit n :=
  certify mask checked 14 197609 (eval% (proposals 14 197609))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range213993 : ∀ n, 213993 ≤ n → n < 230377 → hit n :=
  certify mask checked 14 213993 (eval% (proposals 14 213993))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range230377 : ∀ n, 230377 ≤ n → n < 246761 → hit n :=
  certify mask checked 14 230377 (eval% (proposals 14 230377))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range246761 : ∀ n, 246761 ≤ n → n < 263145 → hit n :=
  certify mask checked 14 246761 (eval% (proposals 14 246761))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range263145 : ∀ n, 263145 ≤ n → n < 279529 → hit n :=
  certify mask checked 14 263145 (eval% (proposals 14 263145))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range279529 : ∀ n, 279529 ≤ n → n < 295913 → hit n :=
  certify mask checked 14 279529 (eval% (proposals 14 279529))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range295913 : ∀ n, 295913 ≤ n → n < 312297 → hit n :=
  certify mask checked 14 295913 (eval% (proposals 14 295913))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range312297 : ∀ n, 312297 ≤ n → n < 328681 → hit n :=
  certify mask checked 14 312297 (eval% (proposals 14 312297))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range328681 : ∀ n, 328681 ≤ n → n < 345065 → hit n :=
  certify mask checked 14 328681 (eval% (proposals 14 328681))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range345065 : ∀ n, 345065 ≤ n → n < 361449 → hit n :=
  certify mask checked 14 345065 (eval% (proposals 14 345065))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range361449 : ∀ n, 361449 ≤ n → n < 377833 → hit n :=
  certify mask checked 14 361449 (eval% (proposals 14 361449))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range377833 : ∀ n, 377833 ≤ n → n < 394217 → hit n :=
  certify mask checked 14 377833 (eval% (proposals 14 377833))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range394217 : ∀ n, 394217 ≤ n → n < 410601 → hit n :=
  certify mask checked 14 394217 (eval% (proposals 14 394217))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range410601 : ∀ n, 410601 ≤ n → n < 426985 → hit n :=
  certify mask checked 14 410601 (eval% (proposals 14 410601))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range426985 : ∀ n, 426985 ≤ n → n < 443369 → hit n :=
  certify mask checked 14 426985 (eval% (proposals 14 426985))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range443369 : ∀ n, 443369 ≤ n → n < 459753 → hit n :=
  certify mask checked 14 443369 (eval% (proposals 14 443369))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range459753 : ∀ n, 459753 ≤ n → n < 476137 → hit n :=
  certify mask checked 14 459753 (eval% (proposals 14 459753))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range476137 : ∀ n, 476137 ≤ n → n < 492521 → hit n :=
  certify mask checked 14 476137 (eval% (proposals 14 476137))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range492521 : ∀ n, 492521 ≤ n → n < 496617 → hit n :=
  certify mask checked 12 492521 (eval% (proposals 12 492521))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range496617 : ∀ n, 496617 ≤ n → n < 498665 → hit n :=
  certify mask checked 11 496617 (eval% (proposals 11 496617))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range498665 : ∀ n, 498665 ≤ n → n < 499689 → hit n :=
  certify mask checked 10 498665 (eval% (proposals 10 498665))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499689 : ∀ n, 499689 ≤ n → n < 499945 → hit n :=
  certify mask checked 8 499689 (eval% (proposals 8 499689))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499945 : ∀ n, 499945 ≤ n → n < 499977 → hit n :=
  certify mask checked 5 499945 (eval% (proposals 5 499945))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499977 : ∀ n, 499977 ≤ n → n < 499993 → hit n :=
  certify mask checked 4 499977 (eval% (proposals 4 499977))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499993 : ∀ n, 499993 ≤ n → n < 500001 → hit n :=
  certify mask checked 3 499993 (eval% (proposals 3 499993))
    (by decide) (by decide) (by decide +kernel)

private theorem result : ∀ n, 1001 ≤ n → n < 500001 → hit n :=
  (combine (combine (combine (combine (combine range1001
    range17385)
    (combine range33769
    range50153))
    (combine (combine range66537
    range82921)
    (combine range99305
    (combine range115689
    range132073))))
    (combine (combine (combine range148457
    range164841)
    (combine range181225
    range197609))
    (combine (combine range213993
    range230377)
    (combine range246761
    (combine range263145
    range279529)))))
    (combine (combine (combine (combine range295913
    range312297)
    (combine range328681
    range345065))
    (combine (combine range361449
    range377833)
    (combine range394217
    (combine range410601
    range426985))))
    (combine (combine (combine range443369
    range459753)
    (combine range476137
    (combine range492521
    range496617)))
    (combine (combine range498665
    range499689)
    (combine range499945
    (combine range499977
    range499993))))))

end IntervalSieve

theorem OMA.solution : OMA.R_oeis_a002620_R1_H2_R1.H1 := by
  intro m hl hu hpar
  have he : IntervalSieve.row (m/2) = m := by unfold IntervalSieve.row; omega
  have h := IntervalSieve.result (m/2) (by omega) (by omega)
  unfold IntervalSieve.hit at h
  rw [he] at h
  exact h
