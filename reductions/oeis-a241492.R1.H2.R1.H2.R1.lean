import OMAReductions.R_oeis_a241492_R1_H2_R1
import Mathlib

/-!
Sun's primitive roots among consecutive products, https://oeis.org/A241492
and https://arxiv.org/abs/1405.0290. This treats the parent step with at
least two distinct odd prime factors of p-1.

The finite table uses m = p-1. It suffices to check complementary divisors
up to 125. For large p suppose that only two odd primes q,s occur and no
prime divisor of p-1 kills both 2 and 3 in its exponent test.

If 2 is a nonsquare, three of 2,6,12,72 are nonsquares. Any two of those
three passing the same odd-prime equality test force both 2 and 3 to pass.
If 2 is a square then 3 is a nonsquare. The tests for 6 and 12 must split.
Order the odd primes so 6 passes the first equality and 12 the second.
Choose further nonsquare pronics by the signs of 5 and 7. In each case
the product identities below force a power of 2 into one of these kernels.
The exponent is coprime to its kernel index unless the two odd primes are
3 and one of 5,7,13. All identities are checked over natural numbers.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H2_R1

theorem combine {p t x y : ℕ} (a : (x : ZMod p)^t=1) (b : (y : ZMod p)^t=1) :
    ((↑(x*y) : ZMod p)^t)=1 := by
  rw [Nat.cast_mul,mul_pow,a,b,one_mul]

theorem repeatPow {p t x : ℕ} (n : ℕ) (a : (x : ZMod p)^t=1) :
    (↑(x^n) : ZMod p)^t=1 := by
  rw [Nat.cast_pow,← pow_mul,mul_comm n t,pow_mul,a,one_pow]

theorem removeFactor {p t x z : ℕ} (y : ℕ) (a : (x : ZMod p)^t=1)
    (b : (↑z : ZMod p)^t=1) (eq : x*y=z) : (y : ZMod p)^t=1 := by
  rw [← eq,Nat.cast_mul,mul_pow,a,one_mul] at b
  exact b


theorem case00 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 6^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 6^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v5 : (↑(30 : ℕ) : ZMod p)^a = 1 ∨ (↑(30 : ℕ) : ZMod p)^b = 1)
    (v15 : (↑(240 : ℕ) : ZMod p)^a = 1 ∨ (↑(240 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v5 with w5|w5
  · rcases v15 with w15|w15
    · exact noa 3 (by decide) (removeFactor (2^3)
        w5
        w15 (by decide))
    · rcases v24 with w24|w24
      · exact noa 2 (by decide) (removeFactor (2^2)
          (repeatPow 2 w5)
          (combine w24 w2) (by decide))
      · exact nob 3 (by decide) (removeFactor (2^3)
          (combine w24 w3)
          (repeatPow 2 w15) (by decide))
  · rcases v15 with w15|w15
    · rcases v24 with w24|w24
      · exact noa 4 (by decide) (removeFactor (2^4)
          (combine w24 w2)
          (repeatPow 2 w15) (by decide))
      · exact nob 3 (by decide) (removeFactor (2^3)
          (repeatPow 2 w5)
          (combine w24 w3) (by decide))
    · exact nob 3 (by decide) (removeFactor (2^3)
        w5
        w15 (by decide))

theorem case01 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 6^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 6^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v4 : (↑(20 : ℕ) : ZMod p)^a = 1 ∨ (↑(20 : ℕ) : ZMod p)^b = 1)
    (v9 : (↑(90 : ℕ) : ZMod p)^a = 1 ∨ (↑(90 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    (v80 : (↑(6480 : ℕ) : ZMod p)^a = 1 ∨ (↑(6480 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v4 with w4|w4
  · rcases v9 with w9|w9
    · exact noa 3 (by decide) (removeFactor (2^3)
        w9
        (combine w4 (repeatPow 2 w2)) (by decide))
    · rcases v80 with w80|w80
      · exact noa 2 (by decide) (removeFactor (2^2)
          w80
          (combine w4 (repeatPow 4 w2)) (by decide))
      · exact nob 1 (by decide) (removeFactor (2^1)
          w80
          (combine w9 (repeatPow 2 w3)) (by decide))
  · rcases v24 with w24|w24
    · rcases v80 with w80|w80
      · exact noa 2 (by decide) (removeFactor (2^2)
          (repeatPow 2 w80)
          (combine w24 (repeatPow 7 w2)) (by decide))
      · exact nob 6 (by decide) (removeFactor (2^6)
          w80
          (combine w4 (repeatPow 4 w3)) (by decide))
    · exact nob 3 (by decide) (removeFactor (2^3)
        w24
        (combine (repeatPow 2 w4) w3) (by decide))

theorem case100 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v5 : (↑(30 : ℕ) : ZMod p)^a = 1 ∨ (↑(30 : ℕ) : ZMod p)^b = 1)
    (v6 : (↑(42 : ℕ) : ZMod p)^a = 1 ∨ (↑(42 : ℕ) : ZMod p)^b = 1)
    (v14 : (↑(210 : ℕ) : ZMod p)^a = 1 ∨ (↑(210 : ℕ) : ZMod p)^b = 1)
    (v15 : (↑(240 : ℕ) : ZMod p)^a = 1 ∨ (↑(240 : ℕ) : ZMod p)^b = 1)
    (v20 : (↑(420 : ℕ) : ZMod p)^a = 1 ∨ (↑(420 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    (v27 : (↑(756 : ℕ) : ZMod p)^a = 1 ∨ (↑(756 : ℕ) : ZMod p)^b = 1)
    (v48 : (↑(2352 : ℕ) : ZMod p)^a = 1 ∨ (↑(2352 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v24 with w24|w24
  · rcases v5 with w5|w5
    · exact noa 2 (by decide) (removeFactor (2^2)
        (repeatPow 2 w5)
        (combine w24 w2) (by decide))
    · rcases v15 with w15|w15
      · exact noa 4 (by decide) (removeFactor (2^4)
          (combine w24 w2)
          (repeatPow 2 w15) (by decide))
      · exact nob 3 (by decide) (removeFactor (2^3)
          w5
          w15 (by decide))
  · rcases v27 with w27|w27
    · rcases v6 with w6|w6
      · exact noa 1 (by decide) (removeFactor (2^1)
          w27
          (combine w6 (repeatPow 2 w2)) (by decide))
      · rcases v48 with w48|w48
        · exact noa 5 (by decide) (removeFactor (2^5)
            (repeatPow 2 w27)
            (combine w48 (repeatPow 5 w2)) (by decide))
        · exact nob 4 (by decide) (removeFactor (2^4)
            (repeatPow 2 w6)
            (combine w48 w3) (by decide))
    · rcases v14 with w14|w14
      · rcases v20 with w20|w20
        · exact noa 1 (by decide) (removeFactor (2^1)
            w14
            w20 (by decide))
        · exact nob 7 (by decide) (removeFactor (2^7)
            (combine w24 (repeatPow 2 w27))
            (combine (repeatPow 2 w20) (repeatPow 5 w3)) (by decide))
      · exact nob 5 (by decide) (removeFactor (2^5)
          (combine w24 (repeatPow 2 w27))
          (combine (repeatPow 2 w14) (repeatPow 5 w3)) (by decide))

theorem case101 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v5 : (↑(30 : ℕ) : ZMod p)^a = 1 ∨ (↑(30 : ℕ) : ZMod p)^b = 1)
    (v7 : (↑(56 : ℕ) : ZMod p)^a = 1 ∨ (↑(56 : ℕ) : ZMod p)^b = 1)
    (v15 : (↑(240 : ℕ) : ZMod p)^a = 1 ∨ (↑(240 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    (v48 : (↑(2352 : ℕ) : ZMod p)^a = 1 ∨ (↑(2352 : ℕ) : ZMod p)^b = 1)
    (v63 : (↑(4032 : ℕ) : ZMod p)^a = 1 ∨ (↑(4032 : ℕ) : ZMod p)^b = 1)
    (v125 : (↑(15750 : ℕ) : ZMod p)^a = 1 ∨ (↑(15750 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v5 with w5|w5
  · rcases v7 with w7|w7
    · rcases v24 with w24|w24
      · exact noa 2 (by decide) (removeFactor (2^2)
          (repeatPow 2 w5)
          (combine w24 w2) (by decide))
      · rcases v63 with w63|w63
        · exact noa 1 (by decide) (removeFactor (2^1)
            (combine w7 (repeatPow 2 w2))
            w63 (by decide))
        · rcases v125 with w125|w125
          · exact noa 4 (by decide) (removeFactor (2^4)
              (combine w125 w2)
              (combine (repeatPow 3 w5) w7) (by decide))
          · exact nob 13 (by decide) (removeFactor (2^13)
              (combine (repeatPow 2 w125) (repeatPow 3 w3))
              (combine (repeatPow 3 w24) (repeatPow 2 w63)) (by decide))
    · rcases v48 with w48|w48
      · rcases v63 with w63|w63
        · exact noa 5 (by decide) (removeFactor (2^5)
            (combine w48 (repeatPow 3 w2))
            (repeatPow 2 w63) (by decide))
        · exact nob 1 (by decide) (removeFactor (2^1)
            w63
            (combine w7 (repeatPow 2 w3)) (by decide))
      · exact nob 4 (by decide) (removeFactor (2^4)
          w48
          (combine (repeatPow 2 w7) w3) (by decide))
  · rcases v15 with w15|w15
    · rcases v24 with w24|w24
      · exact noa 4 (by decide) (removeFactor (2^4)
          (combine w24 w2)
          (repeatPow 2 w15) (by decide))
      · exact nob 3 (by decide) (removeFactor (2^3)
          (repeatPow 2 w5)
          (combine w24 w3) (by decide))
    · exact nob 3 (by decide) (removeFactor (2^3)
        w5
        w15 (by decide))

theorem case110 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v4 : (↑(20 : ℕ) : ZMod p)^a = 1 ∨ (↑(20 : ℕ) : ZMod p)^b = 1)
    (v9 : (↑(90 : ℕ) : ZMod p)^a = 1 ∨ (↑(90 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    (v80 : (↑(6480 : ℕ) : ZMod p)^a = 1 ∨ (↑(6480 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v4 with w4|w4
  · rcases v24 with w24|w24
    · exact noa 2 (by decide) (removeFactor (2^2)
        w24
        (combine (repeatPow 2 w4) w2) (by decide))
    · rcases v80 with w80|w80
      · exact noa 2 (by decide) (removeFactor (2^2)
          w80
          (combine w4 (repeatPow 4 w2)) (by decide))
      · exact nob 9 (by decide) (removeFactor (2^9)
          (repeatPow 2 w80)
          (combine w24 (repeatPow 7 w3)) (by decide))
  · rcases v9 with w9|w9
    · rcases v24 with w24|w24
      · exact noa 4 (by decide) (removeFactor (2^4)
          (repeatPow 2 w9)
          (combine w24 (repeatPow 3 w2)) (by decide))
      · exact nob 3 (by decide) (removeFactor (2^3)
          w24
          (combine (repeatPow 2 w4) w3) (by decide))
    · exact nob 5 (by decide) (removeFactor (2^5)
        w9
        (combine w4 (repeatPow 2 w3)) (by decide))

theorem case111 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v4 : (↑(20 : ℕ) : ZMod p)^a = 1 ∨ (↑(20 : ℕ) : ZMod p)^b = 1)
    (v9 : (↑(90 : ℕ) : ZMod p)^a = 1 ∨ (↑(90 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    (v80 : (↑(6480 : ℕ) : ZMod p)^a = 1 ∨ (↑(6480 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v4 with w4|w4
  · rcases v24 with w24|w24
    · exact noa 2 (by decide) (removeFactor (2^2)
        w24
        (combine (repeatPow 2 w4) w2) (by decide))
    · rcases v80 with w80|w80
      · exact noa 2 (by decide) (removeFactor (2^2)
          w80
          (combine w4 (repeatPow 4 w2)) (by decide))
      · exact nob 9 (by decide) (removeFactor (2^9)
          (repeatPow 2 w80)
          (combine w24 (repeatPow 7 w3)) (by decide))
  · rcases v9 with w9|w9
    · rcases v24 with w24|w24
      · exact noa 4 (by decide) (removeFactor (2^4)
          (repeatPow 2 w9)
          (combine w24 (repeatPow 3 w2)) (by decide))
      · exact nob 3 (by decide) (removeFactor (2^3)
          w24
          (combine (repeatPow 2 w4) w3) (by decide))
    · exact nob 5 (by decide) (removeFactor (2^5)
        w9
        (combine w4 (repeatPow 2 w3)) (by decide))

theorem case200 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v5 : (↑(30 : ℕ) : ZMod p)^a = 1 ∨ (↑(30 : ℕ) : ZMod p)^b = 1)
    (v6 : (↑(42 : ℕ) : ZMod p)^a = 1 ∨ (↑(42 : ℕ) : ZMod p)^b = 1)
    (v14 : (↑(210 : ℕ) : ZMod p)^a = 1 ∨ (↑(210 : ℕ) : ZMod p)^b = 1)
    (v15 : (↑(240 : ℕ) : ZMod p)^a = 1 ∨ (↑(240 : ℕ) : ZMod p)^b = 1)
    (v20 : (↑(420 : ℕ) : ZMod p)^a = 1 ∨ (↑(420 : ℕ) : ZMod p)^b = 1)
    (v27 : (↑(756 : ℕ) : ZMod p)^a = 1 ∨ (↑(756 : ℕ) : ZMod p)^b = 1)
    (v48 : (↑(2352 : ℕ) : ZMod p)^a = 1 ∨ (↑(2352 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v6 with w6|w6
  · rcases v27 with w27|w27
    · exact noa 1 (by decide) (removeFactor (2^1)
        w27
        (combine w6 (repeatPow 2 w2)) (by decide))
    · rcases v48 with w48|w48
      · exact noa 3 (by decide) (removeFactor (2^3)
          (repeatPow 2 w6)
          (combine w48 w2) (by decide))
      · exact nob 10 (by decide) (removeFactor (2^10)
          (repeatPow 2 w27)
          (combine w48 (repeatPow 5 w3)) (by decide))
  · rcases v5 with w5|w5
    · rcases v14 with w14|w14
      · rcases v48 with w48|w48
        · exact noa 3 (by decide) (removeFactor (2^3)
            (combine (repeatPow 2 w14) w2)
            (combine (repeatPow 2 w5) w48) (by decide))
        · exact nob 4 (by decide) (removeFactor (2^4)
            (repeatPow 2 w6)
            (combine w48 w3) (by decide))
      · rcases v15 with w15|w15
        · exact noa 3 (by decide) (removeFactor (2^3)
            w5
            w15 (by decide))
        · exact nob 2 (by decide) (removeFactor (2^2)
            (combine w14 w3)
            (combine w6 w15) (by decide))
    · rcases v14 with w14|w14
      · rcases v20 with w20|w20
        · exact noa 1 (by decide) (removeFactor (2^1)
            w14
            w20 (by decide))
        · exact nob 2 (by decide) (removeFactor (2^2)
            (combine w5 w6)
            (combine w20 w3) (by decide))
      · exact nob 1 (by decide) (removeFactor (2^1)
          (combine w5 w6)
          (combine w14 w3) (by decide))

theorem case201 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v7 : (↑(56 : ℕ) : ZMod p)^a = 1 ∨ (↑(56 : ℕ) : ZMod p)^b = 1)
    (v48 : (↑(2352 : ℕ) : ZMod p)^a = 1 ∨ (↑(2352 : ℕ) : ZMod p)^b = 1)
    (v63 : (↑(4032 : ℕ) : ZMod p)^a = 1 ∨ (↑(4032 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v7 with w7|w7
  · rcases v48 with w48|w48
    · exact noa 3 (by decide) (removeFactor (2^3)
        w48
        (combine (repeatPow 2 w7) w2) (by decide))
    · rcases v63 with w63|w63
      · exact noa 1 (by decide) (removeFactor (2^1)
          (combine w7 (repeatPow 2 w2))
          w63 (by decide))
      · exact nob 2 (by decide) (removeFactor (2^2)
          (combine w48 (repeatPow 3 w3))
          (repeatPow 2 w63) (by decide))
  · rcases v48 with w48|w48
    · rcases v63 with w63|w63
      · exact noa 5 (by decide) (removeFactor (2^5)
          (combine w48 (repeatPow 3 w2))
          (repeatPow 2 w63) (by decide))
      · exact nob 1 (by decide) (removeFactor (2^1)
          w63
          (combine w7 (repeatPow 2 w3)) (by decide))
    · exact nob 4 (by decide) (removeFactor (2^4)
        w48
        (combine (repeatPow 2 w7) w3) (by decide))

theorem case210 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v4 : (↑(20 : ℕ) : ZMod p)^a = 1 ∨ (↑(20 : ℕ) : ZMod p)^b = 1)
    (v6 : (↑(42 : ℕ) : ZMod p)^a = 1 ∨ (↑(42 : ℕ) : ZMod p)^b = 1)
    (v9 : (↑(90 : ℕ) : ZMod p)^a = 1 ∨ (↑(90 : ℕ) : ZMod p)^b = 1)
    (v24 : (↑(600 : ℕ) : ZMod p)^a = 1 ∨ (↑(600 : ℕ) : ZMod p)^b = 1)
    (v27 : (↑(756 : ℕ) : ZMod p)^a = 1 ∨ (↑(756 : ℕ) : ZMod p)^b = 1)
    (v48 : (↑(2352 : ℕ) : ZMod p)^a = 1 ∨ (↑(2352 : ℕ) : ZMod p)^b = 1)
    (v125 : (↑(15750 : ℕ) : ZMod p)^a = 1 ∨ (↑(15750 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v4 with w4|w4
  · rcases v9 with w9|w9
    · exact noa 3 (by decide) (removeFactor (2^3)
        w9
        (combine w4 (repeatPow 2 w2)) (by decide))
    · rcases v24 with w24|w24
      · exact noa 2 (by decide) (removeFactor (2^2)
          w24
          (combine (repeatPow 2 w4) w2) (by decide))
      · exact nob 7 (by decide) (removeFactor (2^7)
          (repeatPow 2 w9)
          (combine w24 (repeatPow 3 w3)) (by decide))
  · rcases v6 with w6|w6
    · rcases v27 with w27|w27
      · exact noa 1 (by decide) (removeFactor (2^1)
          w27
          (combine w6 (repeatPow 2 w2)) (by decide))
      · rcases v48 with w48|w48
        · exact noa 3 (by decide) (removeFactor (2^3)
            (repeatPow 2 w6)
            (combine w48 w2) (by decide))
        · exact nob 10 (by decide) (removeFactor (2^10)
            (repeatPow 2 w27)
            (combine w48 (repeatPow 5 w3)) (by decide))
    · rcases v9 with w9|w9
      · rcases v48 with w48|w48
        · rcases v125 with w125|w125
          · exact noa 1 (by decide) (removeFactor (2^1)
              (combine (repeatPow 6 w9) w48)
              (combine (repeatPow 2 w125) (repeatPow 9 w2)) (by decide))
          · exact nob 8 (by decide) (removeFactor (2^8)
              w125
              (combine (combine (repeatPow 3 w4) w6) w3) (by decide))
        · exact nob 4 (by decide) (removeFactor (2^4)
            (repeatPow 2 w6)
            (combine w48 w3) (by decide))
      · exact nob 5 (by decide) (removeFactor (2^5)
          w9
          (combine w4 (repeatPow 2 w3)) (by decide))

theorem case211 {p a b : ℕ} (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (v7 : (↑(56 : ℕ) : ZMod p)^a = 1 ∨ (↑(56 : ℕ) : ZMod p)^b = 1)
    (v48 : (↑(2352 : ℕ) : ZMod p)^a = 1 ∨ (↑(2352 : ℕ) : ZMod p)^b = 1)
    (v63 : (↑(4032 : ℕ) : ZMod p)^a = 1 ∨ (↑(4032 : ℕ) : ZMod p)^b = 1)
    : False := by
  rcases v7 with w7|w7
  · rcases v48 with w48|w48
    · exact noa 3 (by decide) (removeFactor (2^3)
        w48
        (combine (repeatPow 2 w7) w2) (by decide))
    · rcases v63 with w63|w63
      · exact noa 1 (by decide) (removeFactor (2^1)
          (combine w7 (repeatPow 2 w2))
          w63 (by decide))
      · exact nob 2 (by decide) (removeFactor (2^2)
          (combine w48 (repeatPow 3 w3))
          (repeatPow 2 w63) (by decide))
  · rcases v48 with w48|w48
    · rcases v63 with w63|w63
      · exact noa 5 (by decide) (removeFactor (2^5)
          (combine w48 (repeatPow 3 w2))
          (repeatPow 2 w63) (by decide))
      · exact nob 1 (by decide) (removeFactor (2^1)
          w63
          (combine w7 (repeatPow 2 w3)) (by decide))
    · exact nob 4 (by decide) (removeFactor (2^4)
        w48
        (combine (repeatPow 2 w7) w3) (by decide))

theorem exclude0 {p h a b : ℕ} (neg : (-1 : ZMod p) ≠ 1)
    (h2 : (↑(2 : ℕ) : ZMod p)^h = 1) (h3 : (↑(3 : ℕ) : ZMod p)^h = -1)
    (s5 : (↑(5 : ℕ) : ZMod p)^h = 1 ∨ (↑(5 : ℕ) : ZMod p)^h = -1)
    (_s7 : (↑(7 : ℕ) : ZMod p)^h = 1 ∨ (↑(7 : ℕ) : ZMod p)^h = -1)
    (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 6^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 6^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (cover : ∀ k : ℕ, 0 < k → k ≤ 125 →
      (↑(k*(k+1)) : ZMod p)^h ≠ 1 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1) : False := by
  rcases s5 with h5|h5
  · apply case00 w2 w3 noa nob
    · apply cover 5 (by decide) (by decide)
      rw [show 5*(5+1) = 2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 15 (by decide) (by decide)
      rw [show 15*(15+1) = 2*2*2*2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case01 w2 w3 noa nob
    · apply cover 4 (by decide) (by decide)
      rw [show 4*(4+1) = 2*2*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 9 (by decide) (by decide)
      rw [show 9*(9+1) = 2*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 80 (by decide) (by decide)
      rw [show 80*(80+1) = 2*2*2*2*3*3*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg

theorem exclude1 {p h a b : ℕ} (neg : (-1 : ZMod p) ≠ 1)
    (h2 : (↑(2 : ℕ) : ZMod p)^h = 1) (h3 : (↑(3 : ℕ) : ZMod p)^h = -1)
    (s5 : (↑(5 : ℕ) : ZMod p)^h = 1 ∨ (↑(5 : ℕ) : ZMod p)^h = -1)
    (s7 : (↑(7 : ℕ) : ZMod p)^h = 1 ∨ (↑(7 : ℕ) : ZMod p)^h = -1)
    (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (cover : ∀ k : ℕ, 0 < k → k ≤ 125 →
      (↑(k*(k+1)) : ZMod p)^h ≠ 1 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1) : False := by
  rcases s5 with h5|h5 <;> rcases s7 with h7|h7
  · apply case100 w2 w3 noa nob
    · apply cover 5 (by decide) (by decide)
      rw [show 5*(5+1) = 2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 6 (by decide) (by decide)
      rw [show 6*(6+1) = 2*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 14 (by decide) (by decide)
      rw [show 14*(14+1) = 2*3*5*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 15 (by decide) (by decide)
      rw [show 15*(15+1) = 2*2*2*2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 20 (by decide) (by decide)
      rw [show 20*(20+1) = 2*2*3*5*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 27 (by decide) (by decide)
      rw [show 27*(27+1) = 2*2*3*3*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 48 (by decide) (by decide)
      rw [show 48*(48+1) = 2*2*2*2*3*7*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case101 w2 w3 noa nob
    · apply cover 5 (by decide) (by decide)
      rw [show 5*(5+1) = 2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 7 (by decide) (by decide)
      rw [show 7*(7+1) = 2*2*2*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 15 (by decide) (by decide)
      rw [show 15*(15+1) = 2*2*2*2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 48 (by decide) (by decide)
      rw [show 48*(48+1) = 2*2*2*2*3*7*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 63 (by decide) (by decide)
      rw [show 63*(63+1) = 2*2*2*2*2*2*3*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 125 (by decide) (by decide)
      rw [show 125*(125+1) = 2*3*3*5*5*5*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case110 w2 w3 noa nob
    · apply cover 4 (by decide) (by decide)
      rw [show 4*(4+1) = 2*2*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 9 (by decide) (by decide)
      rw [show 9*(9+1) = 2*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 80 (by decide) (by decide)
      rw [show 80*(80+1) = 2*2*2*2*3*3*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case111 w2 w3 noa nob
    · apply cover 4 (by decide) (by decide)
      rw [show 4*(4+1) = 2*2*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 9 (by decide) (by decide)
      rw [show 9*(9+1) = 2*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 80 (by decide) (by decide)
      rw [show 80*(80+1) = 2*2*2*2*3*3*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg

theorem exclude2 {p h a b : ℕ} (neg : (-1 : ZMod p) ≠ 1)
    (h2 : (↑(2 : ℕ) : ZMod p)^h = 1) (h3 : (↑(3 : ℕ) : ZMod p)^h = -1)
    (s5 : (↑(5 : ℕ) : ZMod p)^h = 1 ∨ (↑(5 : ℕ) : ZMod p)^h = -1)
    (s7 : (↑(7 : ℕ) : ZMod p)^h = 1 ∨ (↑(7 : ℕ) : ZMod p)^h = -1)
    (w2 : (↑(6 : ℕ) : ZMod p)^a = 1) (w3 : (↑(12 : ℕ) : ZMod p)^b = 1)
    (noa : ∀ n : ℕ, n ∣ 2730^2 → (↑(2^n : ℕ) : ZMod p)^a ≠ 1)
    (nob : ∀ n : ℕ, n ∣ 70^3 → (↑(2^n : ℕ) : ZMod p)^b ≠ 1)
    (cover : ∀ k : ℕ, 0 < k → k ≤ 125 →
      (↑(k*(k+1)) : ZMod p)^h ≠ 1 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1) : False := by
  rcases s5 with h5|h5 <;> rcases s7 with h7|h7
  · apply case200 w2 w3 noa nob
    · apply cover 5 (by decide) (by decide)
      rw [show 5*(5+1) = 2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 6 (by decide) (by decide)
      rw [show 6*(6+1) = 2*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 14 (by decide) (by decide)
      rw [show 14*(14+1) = 2*3*5*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 15 (by decide) (by decide)
      rw [show 15*(15+1) = 2*2*2*2*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 20 (by decide) (by decide)
      rw [show 20*(20+1) = 2*2*3*5*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 27 (by decide) (by decide)
      rw [show 27*(27+1) = 2*2*3*3*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 48 (by decide) (by decide)
      rw [show 48*(48+1) = 2*2*2*2*3*7*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case201 w2 w3 noa nob
    · apply cover 7 (by decide) (by decide)
      rw [show 7*(7+1) = 2*2*2*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 48 (by decide) (by decide)
      rw [show 48*(48+1) = 2*2*2*2*3*7*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 63 (by decide) (by decide)
      rw [show 63*(63+1) = 2*2*2*2*2*2*3*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case210 w2 w3 noa nob
    · apply cover 4 (by decide) (by decide)
      rw [show 4*(4+1) = 2*2*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 6 (by decide) (by decide)
      rw [show 6*(6+1) = 2*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 9 (by decide) (by decide)
      rw [show 9*(9+1) = 2*3*3*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 24 (by decide) (by decide)
      rw [show 24*(24+1) = 2*2*2*3*5*5 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 27 (by decide) (by decide)
      rw [show 27*(27+1) = 2*2*3*3*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 48 (by decide) (by decide)
      rw [show 48*(48+1) = 2*2*2*2*3*7*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 125 (by decide) (by decide)
      rw [show 125*(125+1) = 2*3*3*5*5*5*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h5,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
  · apply case211 w2 w3 noa nob
    · apply cover 7 (by decide) (by decide)
      rw [show 7*(7+1) = 2*2*2*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 48 (by decide) (by decide)
      rw [show 48*(48+1) = 2*2*2*2*3*7*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    · apply cover 63 (by decide) (by decide)
      rw [show 63*(63+1) = 2*2*2*2*2*2*3*3*7 by decide]
      simpa only [Nat.cast_mul,mul_pow,h2,h3,h7,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem tests :
    ∀ i : Fin 59, ∀ j : Fin 125, let m := 1000 + 2*(i.val*125+j.val)
    ∃ u : Fin 28, let x := (u.val+1)*(u.val+2)
    x^m % (m+1) ≠ 1 ∨ (x^(m/2) % (m+1) ≠ 1 ∧
      ∀ d : Fin 124, let a := d.val+2
      a ∣ m → x^(m/a) % (m+1) ≠ 1 ∧ x^a % (m+1) ≠ 1) := by
  intro i
  fin_cases i <;> decide +kernel

theorem small (p : ℕ) (hp : p.Prime) (big : 1000 < p) (lim : p ≤ 15750) :
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1 := by
  have odd := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at odd
  let z := (p-1001)/2
  have bound : z < 7375 := by dsimp [z];omega
  let i : Fin 59 := ⟨z/125,by omega⟩
  let j : Fin 125 := ⟨z%125,by omega⟩
  have eq : 1000 + 2*(i.val*125+j.val)=p-1 := by dsimp [i,j,z];omega
  have eqp : p-1+1=p := by omega
  have one : 1<p := by omega
  have tab := tests i j
  dsimp only at tab
  rw [eq,eqp] at tab
  obtain ⟨u,hu⟩ := tab
  let x := (u.val+1)*(u.val+2)
  have lt : x < p := by
    dsimp [x]
    have := u.isLt
    nlinarith
  refine ⟨u.val+1,by omega,lt,?_⟩
  intro r hr dv
  change (x : ZMod p)^((p-1)/r) ≠ 1
  intro bad
  have isOne (n : ℕ) (hn : (x : ZMod p)^n = 1) : x^n % p=1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ZMod _),ZMod.natCast_eq_natCast_iff] at hn
    unfold Nat.ModEq at hn
    exact hn.trans (Nat.mod_eq_of_lt one)
  rcases hu with easy | ⟨half,all⟩
  · apply easy
    apply isOne
    have hm := congrArg (fun v : ZMod p => v^r) bad
    simpa only [← pow_mul,Nat.div_mul_cancel dv,one_pow] using hm
  have k := isOne _ bad
  have rp := hr.two_le
  have rp' := hr.pos
  let s := (p-1)/r
  have prod : s*r=p-1 := Nat.div_mul_cancel dv
  by_cases rsmall : r ≤ 125
  · have z0 := all ⟨r-2,by omega⟩
    dsimp only at z0
    rw [Nat.sub_add_cancel rp] at z0
    exact (z0 dv).1 k
  have ssmall : s ≤ 125 := by
    by_contra! more
    nlinarith [show p-1 ≤ 15749 by omega]
  have spos : 2 ≤ s := by
    by_contra! small
    have sz : s ≠ 0 := by intro e;rw [e,zero_mul] at prod;omega
    rw [le_antisymm (Nat.le_of_lt_succ small) (Nat.one_le_iff_ne_zero.mpr sz),one_mul] at prod
    have even : 2 ∣ r := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp even
    omega
  have z0 := all ⟨s-2,by omega⟩
  dsimp only at z0
  rw [Nat.sub_add_cancel spos] at z0
  exact (z0 ⟨r,prod.symm⟩).2 k

theorem cancelExponent {p q d x M : ℕ} (base : (x:ZMod p)^(d*q)=1)
    (bad : (x:ZMod p)^d ≠ 1) (co : q.Coprime M) :
    ∀ n : ℕ, n ∣ M → (↑(x^n : ℕ) : ZMod p)^d ≠ 1 := by
  intro n div good
  rw [pow_mul] at base
  rw [Nat.cast_pow,← pow_mul,mul_comm n d,pow_mul] at good
  have g := pow_gcd_eq_one.mpr ⟨base,good⟩
  rw [(co.of_dvd_right div).gcd_eq_one,pow_one] at g
  exact bad g

theorem mixed {p a b : ℕ}
    (ha : ¬ ((↑(2:ℕ):ZMod p)^a=1 ∧ (↑(3:ℕ):ZMod p)^a=1))
    (hb : ¬ ((↑(2:ℕ):ZMod p)^b=1 ∧ (↑(3:ℕ):ZMod p)^b=1))
    (odd : (↑(3^2:ℕ):ZMod p)^a=1 → (↑(3:ℕ):ZMod p)^a=1)
    (hit : (↑(2:ℕ):ZMod p)^a=1)
    (v8 : (↑(72:ℕ):ZMod p)^a=1 ∨ (↑(72:ℕ):ZMod p)^b=1)
    (more : ((↑(6:ℕ):ZMod p)^a=1 ∨ (↑(6:ℕ):ZMod p)^b=1) ∨
      ((↑(12:ℕ):ZMod p)^a=1 ∨ (↑(12:ℕ):ZMod p)^b=1)) : False := by
  have w8 := v8.resolve_left fun v => ha ⟨hit,odd (removeFactor (3^2) (repeatPow 3 hit) v (by decide))⟩
  rcases more with (v|v)|(v|v)
  · exact ha ⟨hit,removeFactor 3 hit v (by decide)⟩
  · have two := removeFactor 2 (repeatPow 2 v) w8 (by decide)
    exact hb ⟨two,removeFactor 3 two v (by decide)⟩
  · exact ha ⟨hit,removeFactor 3 (repeatPow 2 hit) v (by decide)⟩
  · have two := removeFactor 2 w8 (repeatPow 2 v) (by decide)
    exact hb ⟨two,removeFactor 3 (repeatPow 2 two) v (by decide)⟩

theorem copSmall {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (n3 : q ≠ 3) : q.Coprime (6^2) := by
  apply Nat.Coprime.pow_right
  rw [hq.coprime_iff_not_dvd,show 6=2*3 by rfl,hq.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)]
  omega

theorem copLarge {q : ℕ} (hq : q.Prime) (hq2 : 2 < q) (n3 : q ≠ 3)
    (others : ¬ (q=5 ∨ q=7 ∨ q=13)) : q.Coprime (2730^2) := by
  apply Nat.Coprime.pow_right
  rw [hq.coprime_iff_not_dvd,show 2730=2*3*5*7*13 by rfl]
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13)]
  omega

theorem ordered {p h a b q s : ℕ} (hq : q.Prime) (hs : s.Prime)
    (qt : 2 < q) (st : 2 < s) (ne : q ≠ s)
    (qa : (↑(2:ℕ):ZMod p)^(a*q)=1) (sb : (↑(2:ℕ):ZMod p)^(b*s)=1)
    (ha : ¬ ((↑(2:ℕ):ZMod p)^a=1 ∧ (↑(3:ℕ):ZMod p)^a=1))
    (hb : ¬ ((↑(2:ℕ):ZMod p)^b=1 ∧ (↑(3:ℕ):ZMod p)^b=1))
    (neg : (-1 : ZMod p) ≠ 1)
    (h2 : (↑(2:ℕ):ZMod p)^h=1) (h3 : (↑(3:ℕ):ZMod p)^h= -1)
    (s5 : (↑(5:ℕ):ZMod p)^h=1 ∨ (↑(5:ℕ):ZMod p)^h= -1)
    (s7 : (↑(7:ℕ):ZMod p)^h=1 ∨ (↑(7:ℕ):ZMod p)^h= -1)
    (w2 : (↑(6:ℕ):ZMod p)^a=1) (w3 : (↑(12:ℕ):ZMod p)^b=1)
    (cover : ∀ k : ℕ, 0 < k → k ≤ 125 →
      (↑(k*(k+1)) : ZMod p)^h ≠ 1 →
      (↑(k*(k+1)) : ZMod p)^a=1 ∨ (↑(k*(k+1)) : ZMod p)^b=1) :
    (q=3 ∧ (s=5 ∨ s=7 ∨ s=13)) ∨ (s=3 ∧ (q=5 ∨ q=7 ∨ q=13)) := by
  have ba : (↑(2:ℕ):ZMod p)^a ≠ 1 :=
    fun z => ha ⟨z,removeFactor 3 z w2 (by decide)⟩
  have bb : (↑(2:ℕ):ZMod p)^b ≠ 1 :=
    fun z => hb ⟨z,removeFactor 3 (repeatPow 2 z) w3 (by decide)⟩
  by_cases q3 : q=3
  · refine Or.inl ⟨q3,?_⟩
    by_contra bad
    exact exclude1 neg h2 h3 s5 s7 w2 w3 (cancelExponent qa ba (by rw [q3];decide))
      (cancelExponent sb bb (copLarge hs st (by omega) bad)) cover
  by_cases s3 : s=3
  · refine Or.inr ⟨s3,?_⟩
    by_contra bad
    exact exclude2 neg h2 h3 s5 s7 w2 w3 (cancelExponent qa ba (copLarge hq qt q3 bad))
      (cancelExponent sb bb (by rw [s3];decide)) cover
  exact False.elim (exclude0 neg h2 h3 s5 s7 w2 w3 (cancelExponent qa ba (copSmall hq qt q3))
    (cancelExponent sb bb (copSmall hs st s3)) cover)

theorem classify {p q s : ℕ} (hp : p.Prime) (large : 15750 < p)
    (hq : q.Prime) (hs : s.Prime) (qt : 2 < q) (st : 2 < s) (ne : q ≠ s)
    (dq : q ∣ p-1) (ds : s ∣ p-1)
    (all : ∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q ∨ r=s)
    (free : ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ¬ ((↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1))
    (miss : ¬ ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1) :
    (q=3 ∧ (s=5 ∨ s=7 ∨ s=13)) ∨ (s=3 ∧ (q=5 ∨ q=7 ∨ q=13)) := by
  let : Fact p.Prime := ⟨hp⟩
  let h := (p-1)/2
  let a := (p-1)/q
  let b := (p-1)/s
  have odd := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at odd
  have dt : 2 ∣ p-1 := by omega
  have cover (k : ℕ) (pos : 0<k) (le : k ≤ 125)
      (ns : (↑(k*(k+1)):ZMod p)^h ≠ 1) :
      (↑(k*(k+1)):ZMod p)^a=1 ∨ (↑(k*(k+1)):ZMod p)^b=1 := by
    by_contra! both
    apply miss
    refine ⟨k,pos,by nlinarith,?_⟩
    intro r hr dr
    rcases all r hr dr with rfl|rfl|rfl
    · exact ns
    · exact both.1
    · exact both.2
  have nz (x : ℕ) (pos : 0<x) (le : x ≤ 7) : (x : ZMod p) ≠ 0 := by
    intro eq
    have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff x p).mp eq)
    omega
  have neg : (-1:ZMod p) ≠ 1 := by
    intro eq
    apply nz 2 (by decide) (by decide)
    push_cast
    linear_combination -eq
  have sign (x : ℕ) (pos : 0<x) (le : x ≤ 7) :
      (x:ZMod p)^h=1 ∨ (x:ZMod p)^h= -1 := by
    rw [← sq_eq_one_iff,← pow_mul,Nat.div_mul_cancel dt]
    exact ZMod.pow_card_sub_one_eq_one (nz x pos le)
  have qa (x : ℕ) (pos : 0<x) (le : x ≤ 7) : (x:ZMod p)^(a*q)=1 := by
    rw [Nat.div_mul_cancel dq]
    exact ZMod.pow_card_sub_one_eq_one (nz x pos le)
  have sb (x : ℕ) (pos : 0<x) (le : x ≤ 7) : (x:ZMod p)^(b*s)=1 := by
    rw [Nat.div_mul_cancel ds]
    exact ZMod.pow_card_sub_one_eq_one (nz x pos le)
  have ha := free q hq dq
  have hb := free s hs ds
  rcases sign 2 (by decide) (by decide) with h2|h2
  · have h3 := (sign 3 (by decide) (by decide)).resolve_left
      (fun yes => free 2 Nat.prime_two dt ⟨h2,yes⟩)
    have u := cover 2 (by decide) (by decide) (by
      rw [show 2*(2+1)=2*3 by rfl,Nat.cast_mul,mul_pow,h2,h3,one_mul];exact neg)
    have v := cover 3 (by decide) (by decide) (by
      rw [show 3*(3+1)=2*2*3 by rfl,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,h2,h3,one_mul,one_mul]
      exact neg)
    have s5 := sign 5 (by decide) (by decide)
    have s7 := sign 7 (by decide) (by decide)
    have ua := qa 2 (by decide) (by decide)
    have ub := sb 2 (by decide) (by decide)
    rcases u with u|u <;> rcases v with v|v
    · have t := removeFactor 2 u v (by decide)
      exact False.elim (ha ⟨t,removeFactor 3 t u (by decide)⟩)
    · exact ordered hq hs qt st ne ua ub ha hb neg h2 h3 s5 s7 u v cover
    · exact (ordered hs hq st qt ne.symm ub ua hb ha neg h2 h3 s5 s7 u v
        (fun i x y z => (cover i x y z).symm)).symm
    · have t := removeFactor 2 u v (by decide)
      exact False.elim (hb ⟨t,removeFactor 3 t u (by decide)⟩)
  · exfalso
    have v1 := cover 1 (by decide) (by decide) (by
      change (↑(2:ℕ):ZMod p)^h ≠ 1;rw [h2];exact neg)
    have v8 := cover 8 (by decide) (by decide) (by
      rw [show 8*(8+1) = 2*2*2*3*3 by rfl]
      rcases sign 3 (by decide) (by decide) with h3|h3 <;>
        simpa only [Nat.cast_mul,mul_pow,h2,h3,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg)
    have choices : ((↑(6:ℕ):ZMod p)^a=1 ∨ (↑(6:ℕ):ZMod p)^b=1) ∨
        ((↑(12:ℕ):ZMod p)^a=1 ∨ (↑(12:ℕ):ZMod p)^b=1) := by
      rcases sign 3 (by decide) (by decide) with h3|h3
      · left
        apply cover 2 (by decide) (by decide)
        rw [show 2*(2+1)=2*3 by rfl,Nat.cast_mul,mul_pow,h2,h3,mul_one]
        exact neg
      · right
        apply cover 3 (by decide) (by decide)
        rw [show 3*(3+1)=2*2*3 by rfl]
        simpa only [Nat.cast_mul,mul_pow,h2,h3,neg_mul,mul_neg,neg_neg,one_mul,mul_one] using neg
    rcases v1 with hit|hit
    · apply mixed ha hb _ hit v8 choices
      intro z
      by_contra bad
      exact cancelExponent (qa 3 (by decide) (by decide)) bad
        (Nat.coprime_two_right.mpr (hq.odd_of_ne_two (by omega))) 2 dvd_rfl z
    · apply mixed hb ha _ hit v8.symm (choices.imp Or.symm Or.symm)
      intro z
      by_contra bad
      exact cancelExponent (sb 3 (by decide) (by decide)) bad
        (Nat.coprime_two_right.mpr (hs.odd_of_ne_two (by omega))) 2 dvd_rfl z

/-- A common exponent obstruction for 2 and 3. -/
def H1 : Prop :=
  ∀ p q s : ℕ, 15750 < p → p.Prime → q.Prime → s.Prime →
    2 < q → 2 < s → q ≠ s → q ∣ p-1 → s ∣ p-1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ OMA.S_oeis_a241492.IsPrimitiveRootMod (i*(i+1)) p) →
    (∃ r : ℕ, r.Prime ∧ r ∣ p-1 ∧
      (↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1

/-- At least three distinct odd primes occur, with no common obstruction. -/
def H2 : Prop :=
  ∀ p q s : ℕ, 15750 < p → p.Prime → q.Prime → s.Prime →
    2 < q → 2 < s → q ≠ s → q ∣ p-1 → s ∣ p-1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ OMA.S_oeis_a241492.IsPrimitiveRootMod (i*(i+1)) p) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 →
      ¬ ((↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1)) →
    (∃ r : ℕ, r.Prime ∧ r ∣ p-1 ∧ 2<r ∧ r ≠ q ∧ r ≠ s) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1

/-- The exceptional pairs of odd prime factors. -/
def H3 : Prop :=
  ∀ p q s : ℕ, 15750 < p → p.Prime → q.Prime → s.Prime →
    2 < q → 2 < s → q ≠ s → q ∣ p-1 → s ∣ p-1 →
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ¬ OMA.S_oeis_a241492.IsPrimitiveRootMod (i*(i+1)) p) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 →
      ¬ ((↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1)) →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q ∨ r=s) →
    ((q=3 ∧ (s=5 ∨ s=7 ∨ s=13)) ∨ (s=3 ∧ (q=5 ∨ q=7 ∨ q=13))) →
    ∃ k : ℕ, 0 < k ∧ k*(k+1) < p ∧ ∀ r : ℕ, r.Prime → r ∣ p-1 →
      ((k*(k+1):ℕ):ZMod p)^((p-1)/r) ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241492_R1_H2_R1.H2 := by
  intro common many special p q s big hp hq hs qt st ne dq ds first
  by_cases low : p ≤ 15750
  · exact small p hp big low
  have large : 15750 < p := by omega
  by_contra miss
  have good (r : ℕ) (hr : r.Prime) (dr : r ∣ p-1) :
      ¬ ((↑(2:ℕ):ZMod p)^((p-1)/r)=1 ∧ (↑(3:ℕ):ZMod p)^((p-1)/r)=1) :=
    fun h => miss (common p q s large hp hq hs qt st ne dq ds first ⟨r,hr,dr,h⟩)
  have all (r : ℕ) (hr : r.Prime) (dr : r ∣ p-1) : r=2 ∨ r=q ∨ r=s := by
    by_contra! bad
    have := hr.two_le
    exact miss (many p q s large hp hq hs qt st ne dq ds first good
      ⟨r,hr,dr,by omega,bad.2⟩)
  exact miss (special p q s large hp hq hs qt st ne dq ds first good all
    (classify hp large hq hs qt st ne dq ds all good miss))

end OMA.R_oeis_a241492_R1_H2_R1_H2_R1
