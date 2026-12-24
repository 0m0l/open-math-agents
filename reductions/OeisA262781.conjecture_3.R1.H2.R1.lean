import OMAReductions.R_OeisA262781_conjecture_3_R1
import Mathlib

/-
  Every n with 404 < n ≤ 554 satisfies the leftover claim H2 of OeisA262781.conjecture_3.R1, by explicit witnesses.
  The leftover is every n > 554.
-/

namespace OMA.R_OeisA262781_conjecture_3_R1_H2_R1

private theorem exists_405 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 405 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_406 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 406 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 7, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_407 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 407 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 16, 38, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (38 ^ 2) = 684 := (by rw [show (38 ^ 2:ℕ) = 1444 by norm_num]; exact (by have e : (1444:ℕ) = 4 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_408 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 408 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_409 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 409 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 12, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_410 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 410 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_411 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 411 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_412 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 412 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_413 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 413 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_414 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 414 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 9, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_415 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 415 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 19, 27, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (19 ^ 2) = 342 := (by rw [show (19 ^ 2:ℕ) = 361 by norm_num]; exact (by rw [show (361:ℕ) = 19^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (27 ^ 2) = 486 := (by rw [show (27 ^ 2:ℕ) = 729 by norm_num]; exact (by rw [show (729:ℕ) = 3^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_416 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 416 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 16, 38, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (38 ^ 2) = 684 := (by rw [show (38 ^ 2:ℕ) = 1444 by norm_num]; exact (by have e : (1444:ℕ) = 4 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_417 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 417 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_418 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 418 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 12, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_419 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 419 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 25, 28, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (25 ^ 2) = 500 := (by rw [show (25 ^ 2:ℕ) = 625 by norm_num]; exact (by rw [show (625:ℕ) = 5^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (28 ^ 2) = 336 := (by rw [show (28 ^ 2:ℕ) = 784 by norm_num]; exact (by have e : (784:ℕ) = 16 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_420 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 420 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 20, 33, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (20 ^ 2) = 160 := (by rw [show (20 ^ 2:ℕ) = 400 by norm_num]; exact (by have e : (400:ℕ) = 16 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (33 ^ 2) = 660 := (by rw [show (33 ^ 2:ℕ) = 1089 by norm_num]; exact (by have e : (1089:ℕ) = 9 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_421 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 421 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 13, 38, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (13 ^ 2) = 156 := (by rw [show (13 ^ 2:ℕ) = 169 by norm_num]; exact (by rw [show (169:ℕ) = 13^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (38 ^ 2) = 684 := (by rw [show (38 ^ 2:ℕ) = 1444 by norm_num]; exact (by have e : (1444:ℕ) = 4 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_422 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 422 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_423 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 423 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 8, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_424 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 424 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_425 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 425 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_426 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 426 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 3, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_427 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 427 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_428 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 428 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 7, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_429 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 429 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 26, 34, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (26 ^ 2) = 312 := (by rw [show (26 ^ 2:ℕ) = 676 by norm_num]; exact (by have e : (676:ℕ) = 4 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (34 ^ 2) = 544 := (by rw [show (34 ^ 2:ℕ) = 1156 by norm_num]; exact (by have e : (1156:ℕ) = 4 * (289) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (289:ℕ) = 17^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_430 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 430 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 7, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_431 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 431 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_432 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 432 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 8, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_433 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 433 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 36, 36, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (36 ^ 2) = 432 := (by rw [show (36 ^ 2:ℕ) = 1296 by norm_num]; exact (by have e : (1296:ℕ) = 16 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (36 ^ 2) = 432 := (by rw [show (36 ^ 2:ℕ) = 1296 by norm_num]; exact (by have e : (1296:ℕ) = 16 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_434 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 434 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_435 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 435 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 36, 36, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (36 ^ 2) = 432 := (by rw [show (36 ^ 2:ℕ) = 1296 by norm_num]; exact (by have e : (1296:ℕ) = 16 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (36 ^ 2) = 432 := (by rw [show (36 ^ 2:ℕ) = 1296 by norm_num]; exact (by have e : (1296:ℕ) = 16 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_436 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 436 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 9, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_437 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 437 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 8, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_438 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 438 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 26, 34, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (26 ^ 2) = 312 := (by rw [show (26 ^ 2:ℕ) = 676 by norm_num]; exact (by have e : (676:ℕ) = 4 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (34 ^ 2) = 544 := (by rw [show (34 ^ 2:ℕ) = 1156 by norm_num]; exact (by have e : (1156:ℕ) = 4 * (289) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (289:ℕ) = 17^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_439 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 439 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 18, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (18 ^ 2) = 108 := (by rw [show (18 ^ 2:ℕ) = 324 by norm_num]; exact (by have e : (324:ℕ) = 4 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_440 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 440 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 11, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11 ^ 2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_441 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 441 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_442 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 442 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_443 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 443 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 10, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_444 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 444 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_445 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 445 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_446 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 446 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 3, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_447 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 447 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_448 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 448 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_449 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 449 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 14, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_450 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 450 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 9, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_451 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 451 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_452 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 452 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨11, 11, 38, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11 ^ 2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11 ^ 2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (38 ^ 2) = 684 := (by rw [show (38 ^ 2:ℕ) = 1444 by norm_num]; exact (by have e : (1444:ℕ) = 4 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_453 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 453 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 22, 38, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (22 ^ 2) = 220 := (by rw [show (22 ^ 2:ℕ) = 484 by norm_num]; exact (by have e : (484:ℕ) = 4 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (38 ^ 2) = 684 := (by rw [show (38 ^ 2:ℕ) = 1444 by norm_num]; exact (by have e : (1444:ℕ) = 4 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_454 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 454 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 12, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_455 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 455 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 22, 38, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (22 ^ 2) = 220 := (by rw [show (22 ^ 2:ℕ) = 484 by norm_num]; exact (by have e : (484:ℕ) = 4 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (38 ^ 2) = 684 := (by rw [show (38 ^ 2:ℕ) = 1444 by norm_num]; exact (by have e : (1444:ℕ) = 4 * (361) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (361:ℕ) = 19^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_456 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 456 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 6, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_457 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 457 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 8, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_458 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 458 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 14, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_459 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 459 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 8, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_460 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 460 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 27, 36, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (27 ^ 2) = 486 := (by rw [show (27 ^ 2:ℕ) = 729 by norm_num]; exact (by rw [show (729:ℕ) = 3^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (36 ^ 2) = 432 := (by rw [show (36 ^ 2:ℕ) = 1296 by norm_num]; exact (by have e : (1296:ℕ) = 16 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_461 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 461 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_462 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 462 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 7, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_463 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 463 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 13, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (13 ^ 2) = 156 := (by rw [show (13 ^ 2:ℕ) = 169 by norm_num]; exact (by rw [show (169:ℕ) = 13^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_464 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 464 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 7, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_465 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 465 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 12, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_466 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 466 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 8, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_467 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 467 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_468 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 468 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_469 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 469 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_470 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 470 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_471 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 471 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 16, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_472 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 472 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_473 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 473 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_474 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 474 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 3, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_475 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 475 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_476 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 476 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_477 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 477 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 26, 40, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (26 ^ 2) = 312 := (by rw [show (26 ^ 2:ℕ) = 676 by norm_num]; exact (by have e : (676:ℕ) = 4 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (40 ^ 2) = 640 := (by rw [show (40 ^ 2:ℕ) = 1600 by norm_num]; exact (by have e : (1600:ℕ) = 64 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (64:ℕ) = 2^6 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_478 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 478 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 5, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_479 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 479 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_480 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 480 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 16, 29, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (29 ^ 2) = 812 := (by rw [show (29 ^ 2:ℕ) = 841 by norm_num]; exact (by rw [show (841:ℕ) = 29^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_481 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 481 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 15, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (15 ^ 2) = 120 := (by rw [show (15 ^ 2:ℕ) = 225 by norm_num]; exact (by have e : (225:ℕ) = 9 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_482 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 482 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_483 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 483 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 14, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_484 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 484 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_485 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 485 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_486 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 486 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_487 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 487 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_488 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 488 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_489 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 489 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_490 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 490 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_491 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 491 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_492 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 492 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 19, 40, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (19 ^ 2) = 342 := (by rw [show (19 ^ 2:ℕ) = 361 by norm_num]; exact (by rw [show (361:ℕ) = 19^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (40 ^ 2) = 640 := (by rw [show (40 ^ 2:ℕ) = 1600 by norm_num]; exact (by have e : (1600:ℕ) = 64 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (64:ℕ) = 2^6 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_493 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 493 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_494 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 494 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 25, 27, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (25 ^ 2) = 500 := (by rw [show (25 ^ 2:ℕ) = 625 by norm_num]; exact (by rw [show (625:ℕ) = 5^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (27 ^ 2) = 486 := (by rw [show (27 ^ 2:ℕ) = 729 by norm_num]; exact (by rw [show (729:ℕ) = 3^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_495 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 495 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 18, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (18 ^ 2) = 108 := (by rw [show (18 ^ 2:ℕ) = 324 by norm_num]; exact (by have e : (324:ℕ) = 4 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_496 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 496 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_497 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 497 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_498 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 498 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 9, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_499 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 499 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 13, 35, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (13 ^ 2) = 156 := (by rw [show (13 ^ 2:ℕ) = 169 by norm_num]; exact (by rw [show (169:ℕ) = 13^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (35 ^ 2) = 840 := (by rw [show (35 ^ 2:ℕ) = 1225 by norm_num]; exact (by have e : (1225:ℕ) = 25 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (25:ℕ) = 5^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_500 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 500 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 27, 32, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (27 ^ 2) = 486 := (by rw [show (27 ^ 2:ℕ) = 729 by norm_num]; exact (by rw [show (729:ℕ) = 3^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (32 ^ 2) = 512 := (by rw [show (32 ^ 2:ℕ) = 1024 by norm_num]; exact (by rw [show (1024:ℕ) = 2^10 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_501 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 501 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_502 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 502 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_503 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 503 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 8, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_504 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 504 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_505 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 505 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_506 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 506 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 23, 42, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (23 ^ 2) = 506 := (by rw [show (23 ^ 2:ℕ) = 529 by norm_num]; exact (by rw [show (529:ℕ) = 23^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (42 ^ 2) = 504 := (by rw [show (42 ^ 2:ℕ) = 1764 by norm_num]; exact (by have e : (1764:ℕ) = 4 * (9 * (49)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_507 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 507 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_508 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 508 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_509 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 509 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 32, 42, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (32 ^ 2) = 512 := (by rw [show (32 ^ 2:ℕ) = 1024 by norm_num]; exact (by rw [show (1024:ℕ) = 2^10 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (42 ^ 2) = 504 := (by rw [show (42 ^ 2:ℕ) = 1764 by norm_num]; exact (by have e : (1764:ℕ) = 4 * (9 * (49)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_510 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 510 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_511 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 511 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_512 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 512 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 3, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_513 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 513 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_514 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 514 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_515 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 515 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 6, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_516 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 516 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 27, 34, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (27 ^ 2) = 486 := (by rw [show (27 ^ 2:ℕ) = 729 by norm_num]; exact (by rw [show (729:ℕ) = 3^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (34 ^ 2) = 544 := (by rw [show (34 ^ 2:ℕ) = 1156 by norm_num]; exact (by have e : (1156:ℕ) = 4 * (289) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (289:ℕ) = 17^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_517 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 517 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_518 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 518 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 27, 34, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (27 ^ 2) = 486 := (by rw [show (27 ^ 2:ℕ) = 729 by norm_num]; exact (by rw [show (729:ℕ) = 3^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (34 ^ 2) = 544 := (by rw [show (34 ^ 2:ℕ) = 1156 by norm_num]; exact (by have e : (1156:ℕ) = 4 * (289) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (289:ℕ) = 17^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_519 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 519 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 13, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (13 ^ 2) = 156 := (by rw [show (13 ^ 2:ℕ) = 169 by norm_num]; exact (by rw [show (169:ℕ) = 13^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_520 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 520 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 18, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (18 ^ 2) = 108 := (by rw [show (18 ^ 2:ℕ) = 324 by norm_num]; exact (by have e : (324:ℕ) = 4 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_521 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 521 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_522 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 522 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 7, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_523 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 523 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 8, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (8 ^ 2) = 32 := (by rw [show (8 ^ 2:ℕ) = 64 by norm_num]; exact (by rw [show (64:ℕ) = 2^6 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_524 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 524 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 11, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11 ^ 2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_525 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 525 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 12, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_526 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 526 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 15, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (15 ^ 2) = 120 := (by rw [show (15 ^ 2:ℕ) = 225 by norm_num]; exact (by have e : (225:ℕ) = 9 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_527 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 527 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 10, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (10 ^ 2) = 40 := (by rw [show (10 ^ 2:ℕ) = 100 by norm_num]; exact (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_528 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 528 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 7, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (7 ^ 2) = 42 := (by rw [show (7 ^ 2:ℕ) = 49 by norm_num]; exact (by rw [show (49:ℕ) = 7^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_529 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 529 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 14, 54, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (54 ^ 2) = 972 := (by rw [show (54 ^ 2:ℕ) = 2916 by norm_num]; exact (by have e : (2916:ℕ) = 4 * (729) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (729:ℕ) = 3^6 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_530 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 530 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 16, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_531 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 531 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 12, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_532 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 532 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 16, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_533 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 533 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 16, 39, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (39 ^ 2) = 936 := (by rw [show (39 ^ 2:ℕ) = 1521 by norm_num]; exact (by have e : (1521:ℕ) = 9 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_534 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 534 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 9, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (9 ^ 2) = 54 := (by rw [show (9 ^ 2:ℕ) = 81 by norm_num]; exact (by rw [show (81:ℕ) = 3^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_535 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 535 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 18, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (18 ^ 2) = 108 := (by rw [show (18 ^ 2:ℕ) = 324 by norm_num]; exact (by have e : (324:ℕ) = 4 * (81) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (81:ℕ) = 3^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_536 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 536 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 11, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11 ^ 2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_537 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 537 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 24, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (24 ^ 2) = 192 := (by rw [show (24 ^ 2:ℕ) = 576 by norm_num]; exact (by have e : (576:ℕ) = 64 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (64:ℕ) = 2^6 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_538 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 538 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 11, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (11 ^ 2) = 110 := (by rw [show (11 ^ 2:ℕ) = 121 by norm_num]; exact (by rw [show (121:ℕ) = 11^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_539 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 539 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 24, 44, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (24 ^ 2) = 192 := (by rw [show (24 ^ 2:ℕ) = 576 by norm_num]; exact (by have e : (576:ℕ) = 64 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (64:ℕ) = 2^6 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (44 ^ 2) = 880 := (by rw [show (44 ^ 2:ℕ) = 1936 by norm_num]; exact (by have e : (1936:ℕ) = 16 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_540 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 540 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 12, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (12 ^ 2) = 48 := (by rw [show (12 ^ 2:ℕ) = 144 by norm_num]; exact (by have e : (144:ℕ) = 16 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_541 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 541 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 15, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (15 ^ 2) = 120 := (by rw [show (15 ^ 2:ℕ) = 225 by norm_num]; exact (by have e : (225:ℕ) = 9 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_542 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 542 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 2, 45, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (45 ^ 2) = 1080 := (by rw [show (45 ^ 2:ℕ) = 2025 by norm_num]; exact (by have e : (2025:ℕ) = 81 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_543 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 543 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 14, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_544 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 544 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 3, 45, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (45 ^ 2) = 1080 := (by rw [show (45 ^ 2:ℕ) = 2025 by norm_num]; exact (by have e : (2025:ℕ) = 81 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_545 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 545 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 4, 45, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (4 ^ 2) = 8 := (by rw [show (4 ^ 2:ℕ) = 16 by norm_num]; exact (by rw [show (16:ℕ) = 2^4 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (45 ^ 2) = 1080 := (by rw [show (45 ^ 2:ℕ) = 2025 by norm_num]; exact (by have e : (2025:ℕ) = 81 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_546 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 546 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 20, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (20 ^ 2) = 160 := (by rw [show (20 ^ 2:ℕ) = 400 by norm_num]; exact (by have e : (400:ℕ) = 16 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_547 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 547 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 6, 45, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (6 ^ 2) = 12 := (by rw [show (6 ^ 2:ℕ) = 36 by norm_num]; exact (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (45 ^ 2) = 1080 := (by rw [show (45 ^ 2:ℕ) = 2025 by norm_num]; exact (by have e : (2025:ℕ) = 81 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_548 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 548 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨3, 20, 31, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (3 ^ 2) = 6 := (by rw [show (3 ^ 2:ℕ) = 9 by norm_num]; exact (by rw [show (9:ℕ) = 3^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (20 ^ 2) = 160 := (by rw [show (20 ^ 2:ℕ) = 400 by norm_num]; exact (by have e : (400:ℕ) = 16 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (31 ^ 2) = 930 := (by rw [show (31 ^ 2:ℕ) = 961 by norm_num]; exact (by rw [show (961:ℕ) = 31^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_549 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 549 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 14, 46, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (46 ^ 2) = 1012 := (by rw [show (46 ^ 2:ℕ) = 2116 by norm_num]; exact (by have e : (2116:ℕ) = 4 * (529) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (529:ℕ) = 23^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_550 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 550 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 15, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (15 ^ 2) = 120 := (by rw [show (15 ^ 2:ℕ) = 225 by norm_num]; exact (by have e : (225:ℕ) = 9 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_551 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 551 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 5, 45, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (45 ^ 2) = 1080 := (by rw [show (45 ^ 2:ℕ) = 2025 by norm_num]; exact (by have e : (2025:ℕ) = 81 * (25) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (81:ℕ) = 3^4 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_552 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 552 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 14, 50, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (14 ^ 2) = 84 := (by rw [show (14 ^ 2:ℕ) = 196 by norm_num]; exact (by have e : (196:ℕ) = 4 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (50 ^ 2) = 1000 := (by rw [show (50 ^ 2:ℕ) = 2500 by norm_num]; exact (by have e : (2500:ℕ) = 4 * (625) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (625:ℕ) = 5^4 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_553 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 553 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨2, 28, 48, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (2 ^ 2) = 2 := (by rw [show (2 ^ 2:ℕ) = 4 by norm_num]; exact (by rw [show (4:ℕ) = 2^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (28 ^ 2) = 336 := (by rw [show (28 ^ 2:ℕ) = 784 by norm_num]; exact (by have e : (784:ℕ) = 16 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (48 ^ 2) = 768 := (by rw [show (48 ^ 2:ℕ) = 2304 by norm_num]; exact (by have e : (2304:ℕ) = 256 * (9) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (256:ℕ) = 2^8 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_554 :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * 554 = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) :=
  ⟨5, 16, 60, by norm_num, by norm_num, by norm_num, by
    have t0 : Nat.totient (5 ^ 2) = 20 := (by rw [show (5 ^ 2:ℕ) = 25 by norm_num]; exact (by rw [show (25:ℕ) = 5^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t1 : Nat.totient (16 ^ 2) = 128 := (by rw [show (16 ^ 2:ℕ) = 256 by norm_num]; exact (by rw [show (256:ℕ) = 2^8 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    have t2 : Nat.totient (60 ^ 2) = 960 := (by rw [show (60 ^ 2:ℕ) = 3600 by norm_num]; exact (by have e : (3600:ℕ) = 16 * (9 * (25)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num))
    simp only [t0, t1, t2]⟩
private theorem exists_block_405_424 (n : ℕ) (hlo : 405 ≤ n) (hhi : n ≤ 424) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
private theorem exists_block_425_444 (n : ℕ) (hlo : 425 ≤ n) (hhi : n ≤ 444) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
private theorem exists_block_445_464 (n : ℕ) (hlo : 445 ≤ n) (hhi : n ≤ 464) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
private theorem exists_block_465_484 (n : ℕ) (hlo : 465 ≤ n) (hhi : n ≤ 484) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
private theorem exists_block_485_504 (n : ℕ) (hlo : 485 ≤ n) (hhi : n ≤ 504) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
private theorem exists_block_505_524 (n : ℕ) (hlo : 505 ≤ n) (hhi : n ≤ 524) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
private theorem exists_block_525_544 (n : ℕ) (hlo : 525 ≤ n) (hhi : n ≤ 544) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
private theorem exists_block_545_554 (n : ℕ) (hlo : 545 ≤ n) (hhi : n ≤ 554) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  interval_cases n
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554

private theorem exists_of_range (n : ℕ) (hn : 404 < n) (hN : n ≤ 554) :
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2) := by
  rcases Nat.lt_or_ge n 425 with h425 | h425
  · exact exists_block_405_424 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h425)
  rcases Nat.lt_or_ge n 445 with h445 | h445
  · exact exists_block_425_444 n h425 (Nat.lt_succ_iff.mp h445)
  rcases Nat.lt_or_ge n 465 with h465 | h465
  · exact exists_block_445_464 n h445 (Nat.lt_succ_iff.mp h465)
  rcases Nat.lt_or_ge n 485 with h485 | h485
  · exact exists_block_465_484 n h465 (Nat.lt_succ_iff.mp h485)
  rcases Nat.lt_or_ge n 505 with h505 | h505
  · exact exists_block_485_504 n h485 (Nat.lt_succ_iff.mp h505)
  rcases Nat.lt_or_ge n 525 with h525 | h525
  · exact exists_block_505_524 n h505 (Nat.lt_succ_iff.mp h525)
  rcases Nat.lt_or_ge n 545 with h545 | h545
  · exact exists_block_525_544 n h525 (Nat.lt_succ_iff.mp h545)
  exact exists_block_545_554 n h545 hN

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → 404 < n → n ≤ 554 →
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 4 < n → 554 < n →
    ∃ p x y : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ y ∧
      2 * n = Nat.totient (p ^ 2) + Nat.totient (x ^ 2) + Nat.totient (y ^ 2)

theorem H1_holds : H1 := by
  intro n h4 hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA262781_conjecture_3_R1.H2 := by
  intro h1 h2 n h4 hn
  rcases Nat.lt_or_ge 554 n with h | h
  · exact h2 n h4 h
  · exact h1 n h4 hn h

end OMA.R_OeisA262781_conjecture_3_R1_H2_R1
