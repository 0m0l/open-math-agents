import OMAReductions.R_oeis_a002620_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Finite Oppermann intervals (m*m+m, (m+1)*(m+1)), with m odd.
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
private theorem range1000 : ∀ n, 1000 ≤ n → n < 17384 → hit n :=
  certify mask checked 14 1000 (eval% (proposals 14 1000))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range17384 : ∀ n, 17384 ≤ n → n < 33768 → hit n :=
  certify mask checked 14 17384 (eval% (proposals 14 17384))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range33768 : ∀ n, 33768 ≤ n → n < 50152 → hit n :=
  certify mask checked 14 33768 (eval% (proposals 14 33768))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range50152 : ∀ n, 50152 ≤ n → n < 66536 → hit n :=
  certify mask checked 14 50152 (eval% (proposals 14 50152))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range66536 : ∀ n, 66536 ≤ n → n < 82920 → hit n :=
  certify mask checked 14 66536 (eval% (proposals 14 66536))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range82920 : ∀ n, 82920 ≤ n → n < 99304 → hit n :=
  certify mask checked 14 82920 (eval% (proposals 14 82920))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range99304 : ∀ n, 99304 ≤ n → n < 115688 → hit n :=
  certify mask checked 14 99304 (eval% (proposals 14 99304))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range115688 : ∀ n, 115688 ≤ n → n < 132072 → hit n :=
  certify mask checked 14 115688 (eval% (proposals 14 115688))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range132072 : ∀ n, 132072 ≤ n → n < 148456 → hit n :=
  certify mask checked 14 132072 (eval% (proposals 14 132072))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range148456 : ∀ n, 148456 ≤ n → n < 164840 → hit n :=
  certify mask checked 14 148456 (eval% (proposals 14 148456))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range164840 : ∀ n, 164840 ≤ n → n < 181224 → hit n :=
  certify mask checked 14 164840 (eval% (proposals 14 164840))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range181224 : ∀ n, 181224 ≤ n → n < 197608 → hit n :=
  certify mask checked 14 181224 (eval% (proposals 14 181224))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range197608 : ∀ n, 197608 ≤ n → n < 213992 → hit n :=
  certify mask checked 14 197608 (eval% (proposals 14 197608))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range213992 : ∀ n, 213992 ≤ n → n < 230376 → hit n :=
  certify mask checked 14 213992 (eval% (proposals 14 213992))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range230376 : ∀ n, 230376 ≤ n → n < 246760 → hit n :=
  certify mask checked 14 230376 (eval% (proposals 14 230376))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range246760 : ∀ n, 246760 ≤ n → n < 263144 → hit n :=
  certify mask checked 14 246760 (eval% (proposals 14 246760))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range263144 : ∀ n, 263144 ≤ n → n < 279528 → hit n :=
  certify mask checked 14 263144 (eval% (proposals 14 263144))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range279528 : ∀ n, 279528 ≤ n → n < 295912 → hit n :=
  certify mask checked 14 279528 (eval% (proposals 14 279528))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range295912 : ∀ n, 295912 ≤ n → n < 312296 → hit n :=
  certify mask checked 14 295912 (eval% (proposals 14 295912))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range312296 : ∀ n, 312296 ≤ n → n < 328680 → hit n :=
  certify mask checked 14 312296 (eval% (proposals 14 312296))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range328680 : ∀ n, 328680 ≤ n → n < 345064 → hit n :=
  certify mask checked 14 328680 (eval% (proposals 14 328680))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range345064 : ∀ n, 345064 ≤ n → n < 361448 → hit n :=
  certify mask checked 14 345064 (eval% (proposals 14 345064))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range361448 : ∀ n, 361448 ≤ n → n < 377832 → hit n :=
  certify mask checked 14 361448 (eval% (proposals 14 361448))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range377832 : ∀ n, 377832 ≤ n → n < 394216 → hit n :=
  certify mask checked 14 377832 (eval% (proposals 14 377832))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range394216 : ∀ n, 394216 ≤ n → n < 410600 → hit n :=
  certify mask checked 14 394216 (eval% (proposals 14 394216))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range410600 : ∀ n, 410600 ≤ n → n < 426984 → hit n :=
  certify mask checked 14 410600 (eval% (proposals 14 410600))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range426984 : ∀ n, 426984 ≤ n → n < 443368 → hit n :=
  certify mask checked 14 426984 (eval% (proposals 14 426984))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range443368 : ∀ n, 443368 ≤ n → n < 459752 → hit n :=
  certify mask checked 14 443368 (eval% (proposals 14 443368))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range459752 : ∀ n, 459752 ≤ n → n < 476136 → hit n :=
  certify mask checked 14 459752 (eval% (proposals 14 459752))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range476136 : ∀ n, 476136 ≤ n → n < 492520 → hit n :=
  certify mask checked 14 476136 (eval% (proposals 14 476136))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range492520 : ∀ n, 492520 ≤ n → n < 496616 → hit n :=
  certify mask checked 12 492520 (eval% (proposals 12 492520))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range496616 : ∀ n, 496616 ≤ n → n < 498664 → hit n :=
  certify mask checked 11 496616 (eval% (proposals 11 496616))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range498664 : ∀ n, 498664 ≤ n → n < 499688 → hit n :=
  certify mask checked 10 498664 (eval% (proposals 10 498664))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499688 : ∀ n, 499688 ≤ n → n < 499944 → hit n :=
  certify mask checked 8 499688 (eval% (proposals 8 499688))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499944 : ∀ n, 499944 ≤ n → n < 499976 → hit n :=
  certify mask checked 5 499944 (eval% (proposals 5 499944))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499976 : ∀ n, 499976 ≤ n → n < 499992 → hit n :=
  certify mask checked 4 499976 (eval% (proposals 4 499976))
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
private theorem range499992 : ∀ n, 499992 ≤ n → n < 500000 → hit n :=
  certify mask checked 3 499992 (eval% (proposals 3 499992))
    (by decide) (by decide) (by decide +kernel)

private theorem result : ∀ n, 1000 ≤ n → n < 500000 → hit n :=
  (combine (combine (combine (combine (combine range1000
    range17384)
    (combine range33768
    range50152))
    (combine (combine range66536
    range82920)
    (combine range99304
    (combine range115688
    range132072))))
    (combine (combine (combine range148456
    range164840)
    (combine range181224
    range197608))
    (combine (combine range213992
    range230376)
    (combine range246760
    (combine range263144
    range279528)))))
    (combine (combine (combine (combine range295912
    range312296)
    (combine range328680
    range345064))
    (combine (combine range361448
    range377832)
    (combine range394216
    (combine range410600
    range426984))))
    (combine (combine (combine range443368
    range459752)
    (combine range476136
    (combine range492520
    range496616)))
    (combine (combine range498664
    range499688)
    (combine range499944
    (combine range499976
    range499992))))))

end IntervalSieve

theorem OMA.solution : OMA.R_oeis_a002620_R1_H2_R1.H2 := by
  intro m hl hu hpar
  have he : IntervalSieve.row (m/2) = m := by unfold IntervalSieve.row; omega
  have h := IntervalSieve.result (m/2) (by omega) (by omega)
  unfold IntervalSieve.hit at h
  rw [he] at h
  exact h
