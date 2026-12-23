import OMAReductions.R_oeis_a002620_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Finite Oppermann intervals (m*m, m*m+m), with m odd.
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


private def row (n : ℕ) := 2*n + 1

private def lower (m : ℕ) := m*m

private def hit (n : ℕ) : Prop :=
  let m := row n
  ∃ p : ℕ, p.Prime ∧ m*m < p ∧ p < m*m+m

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
    have hlo : m*m < p := by unfold p lower; omega
    have hhi : p < m*m+m := by unfold p lower; nlinarith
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
private theorem range2501 : ∀ n, 2501 ≤ n → n < 18885 → hit n :=
  certify mask checked 14 2501 (eval% (proposals 14 2501))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range18885 : ∀ n, 18885 ≤ n → n < 35269 → hit n :=
  certify mask checked 14 18885 (eval% (proposals 14 18885))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range35269 : ∀ n, 35269 ≤ n → n < 51653 → hit n :=
  certify mask checked 14 35269 (eval% (proposals 14 35269))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range51653 : ∀ n, 51653 ≤ n → n < 68037 → hit n :=
  certify mask checked 14 51653 (eval% (proposals 14 51653))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range68037 : ∀ n, 68037 ≤ n → n < 84421 → hit n :=
  certify mask checked 14 68037 (eval% (proposals 14 68037))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range84421 : ∀ n, 84421 ≤ n → n < 100805 → hit n :=
  certify mask checked 14 84421 (eval% (proposals 14 84421))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range100805 : ∀ n, 100805 ≤ n → n < 117189 → hit n :=
  certify mask checked 14 100805 (eval% (proposals 14 100805))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range117189 : ∀ n, 117189 ≤ n → n < 133573 → hit n :=
  certify mask checked 14 117189 (eval% (proposals 14 117189))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range133573 : ∀ n, 133573 ≤ n → n < 149957 → hit n :=
  certify mask checked 14 133573 (eval% (proposals 14 133573))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range149957 : ∀ n, 149957 ≤ n → n < 166341 → hit n :=
  certify mask checked 14 149957 (eval% (proposals 14 149957))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range166341 : ∀ n, 166341 ≤ n → n < 182725 → hit n :=
  certify mask checked 14 166341 (eval% (proposals 14 166341))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range182725 : ∀ n, 182725 ≤ n → n < 199109 → hit n :=
  certify mask checked 14 182725 (eval% (proposals 14 182725))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range199109 : ∀ n, 199109 ≤ n → n < 215493 → hit n :=
  certify mask checked 14 199109 (eval% (proposals 14 199109))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range215493 : ∀ n, 215493 ≤ n → n < 231877 → hit n :=
  certify mask checked 14 215493 (eval% (proposals 14 215493))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range231877 : ∀ n, 231877 ≤ n → n < 248261 → hit n :=
  certify mask checked 14 231877 (eval% (proposals 14 231877))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range248261 : ∀ n, 248261 ≤ n → n < 264645 → hit n :=
  certify mask checked 14 248261 (eval% (proposals 14 248261))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range264645 : ∀ n, 264645 ≤ n → n < 281029 → hit n :=
  certify mask checked 14 264645 (eval% (proposals 14 264645))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range281029 : ∀ n, 281029 ≤ n → n < 297413 → hit n :=
  certify mask checked 14 281029 (eval% (proposals 14 281029))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range297413 : ∀ n, 297413 ≤ n → n < 313797 → hit n :=
  certify mask checked 14 297413 (eval% (proposals 14 297413))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range313797 : ∀ n, 313797 ≤ n → n < 330181 → hit n :=
  certify mask checked 14 313797 (eval% (proposals 14 313797))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range330181 : ∀ n, 330181 ≤ n → n < 346565 → hit n :=
  certify mask checked 14 330181 (eval% (proposals 14 330181))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range346565 : ∀ n, 346565 ≤ n → n < 362949 → hit n :=
  certify mask checked 14 346565 (eval% (proposals 14 346565))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range362949 : ∀ n, 362949 ≤ n → n < 379333 → hit n :=
  certify mask checked 14 362949 (eval% (proposals 14 362949))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range379333 : ∀ n, 379333 ≤ n → n < 395717 → hit n :=
  certify mask checked 14 379333 (eval% (proposals 14 379333))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range395717 : ∀ n, 395717 ≤ n → n < 412101 → hit n :=
  certify mask checked 14 395717 (eval% (proposals 14 395717))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range412101 : ∀ n, 412101 ≤ n → n < 428485 → hit n :=
  certify mask checked 14 412101 (eval% (proposals 14 412101))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range428485 : ∀ n, 428485 ≤ n → n < 444869 → hit n :=
  certify mask checked 14 428485 (eval% (proposals 14 428485))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range444869 : ∀ n, 444869 ≤ n → n < 461253 → hit n :=
  certify mask checked 14 444869 (eval% (proposals 14 444869))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range461253 : ∀ n, 461253 ≤ n → n < 477637 → hit n :=
  certify mask checked 14 461253 (eval% (proposals 14 461253))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range477637 : ∀ n, 477637 ≤ n → n < 494021 → hit n :=
  certify mask checked 14 477637 (eval% (proposals 14 477637))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range494021 : ∀ n, 494021 ≤ n → n < 498117 → hit n :=
  certify mask checked 12 494021 (eval% (proposals 12 494021))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range498117 : ∀ n, 498117 ≤ n → n < 499141 → hit n :=
  certify mask checked 10 498117 (eval% (proposals 10 498117))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499141 : ∀ n, 499141 ≤ n → n < 499653 → hit n :=
  certify mask checked 9 499141 (eval% (proposals 9 499141))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499653 : ∀ n, 499653 ≤ n → n < 499909 → hit n :=
  certify mask checked 8 499653 (eval% (proposals 8 499653))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499909 : ∀ n, 499909 ≤ n → n < 499973 → hit n :=
  certify mask checked 6 499909 (eval% (proposals 6 499909))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499973 : ∀ n, 499973 ≤ n → n < 499989 → hit n :=
  certify mask checked 4 499973 (eval% (proposals 4 499973))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499989 : ∀ n, 499989 ≤ n → n < 499997 → hit n :=
  certify mask checked 3 499989 (eval% (proposals 3 499989))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499997 : ∀ n, 499997 ≤ n → n < 499999 → hit n :=
  certify mask checked 1 499997 (eval% (proposals 1 499997))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499999 : ∀ n, 499999 ≤ n → n < 500000 → hit n :=
  certify mask checked 0 499999 (eval% (proposals 0 499999))
    (by decide) (by decide) (by decide +kernel)

private theorem result : ∀ n, 2501 ≤ n → n < 500000 → hit n :=
  (combine (combine (combine (combine (combine range2501
    range18885)
    (combine range35269
    range51653))
    (combine (combine range68037
    range84421)
    (combine range100805
    (combine range117189
    range133573))))
    (combine (combine (combine range149957
    range166341)
    (combine range182725
    (combine range199109
    range215493)))
    (combine (combine range231877
    range248261)
    (combine range264645
    (combine range281029
    range297413)))))
    (combine (combine (combine (combine range313797
    range330181)
    (combine range346565
    (combine range362949
    range379333)))
    (combine (combine range395717
    range412101)
    (combine range428485
    (combine range444869
    range461253))))
    (combine (combine (combine range477637
    range494021)
    (combine range498117
    (combine range499141
    range499653)))
    (combine (combine range499909
    range499973)
    (combine range499989
    (combine range499997
    range499999))))))

end IntervalSieve

theorem OMA.solution : OMA.R_oeis_a002620_R1_H1_R1.H2 := by
  intro m hl hu hpar
  obtain ⟨t, ht⟩ := hpar
  have he : IntervalSieve.row (m/2) = m := by unfold IntervalSieve.row; omega
  have h := IntervalSieve.result (m/2) (by omega) (by omega)
  unfold IntervalSieve.hit at h
  rw [he] at h
  exact h
