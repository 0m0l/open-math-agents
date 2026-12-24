import OMAReductions.R_OeisA233544_conjecture_2_R1
import Mathlib

/-
  Every n with 401 < n ≤ 551 satisfies the leftover claim H2 of OeisA233544.conjecture_2.R1, by explicit witnesses.
  The leftover is every n > 551.
-/


namespace OMA.R_OeisA233544_conjecture_2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
private theorem exists_402 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 402 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 401, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 401 = 400 := (by rw [show (401:ℕ) = 401^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_403 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 403 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 401, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 401 = 400 := (by rw [show (401:ℕ) = 401^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_404 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 404 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨16, 388, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 16 = 31 := (by rw [show (16:ℕ) = 2^4 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 388 = 192 := (by have e : (388:ℕ) = 4 * (97) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (97:ℕ) = 97^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_405 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 405 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 401, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 401 = 400 := (by rw [show (401:ℕ) = 401^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_406 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 406 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 402, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 402 = 132 := (by have e : (402:ℕ) = 2 * (3 * (67)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (67:ℕ) = 67^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_407 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 407 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 403, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 403 = 360 := (by have e : (403:ℕ) = 13 * (31) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (13:ℕ) = 13^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_408 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 408 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨16, 392, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 16 = 31 := (by rw [show (16:ℕ) = 2^4 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 392 = 168 := (by have e : (392:ℕ) = 8 * (49) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_409 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 409 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨18, 391, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 18 = 39 := (by have e : (18:ℕ) = 2 * (9) := (by norm_num); rw [e]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 391 = 352 := (by have e : (391:ℕ) = 17 * (23) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (17:ℕ) = 17^1 by norm_num, show (23:ℕ) = 23^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_410 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 410 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 409, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 409 = 408 := (by rw [show (409:ℕ) = 409^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_411 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 411 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 407, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 407 = 360 := (by have e : (407:ℕ) = 11 * (37) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (37:ℕ) = 37^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_412 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 412 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨25, 387, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 25 = 31 := (by rw [show (25:ℕ) = 5^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 387 = 252 := (by have e : (387:ℕ) = 9 * (43) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_413 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 413 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 411, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 411 = 272 := (by have e : (411:ℕ) = 3 * (137) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (137:ℕ) = 137^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_414 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 414 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 413, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 413 = 348 := (by have e : (413:ℕ) = 7 * (59) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_415 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 415 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 406, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 406 = 168 := (by have e : (406:ℕ) = 2 * (7 * (29)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_416 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 416 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨8, 408, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 8 = 15 := (by rw [show (8:ℕ) = 2^3 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 408 = 128 := (by have e : (408:ℕ) = 8 * (3 * (17)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_417 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 417 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 416, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 416 = 192 := (by have e : (416:ℕ) = 32 * (13) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (32:ℕ) = 2^5 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_418 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 418 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 417, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 417 = 276 := (by have e : (417:ℕ) = 3 * (139) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (139:ℕ) = 139^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_419 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 419 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 418, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 418 = 180 := (by have e : (418:ℕ) = 2 * (11 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_420 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 420 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 419, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 419 = 418 := (by rw [show (419:ℕ) = 419^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_421 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 421 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 420, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 420 = 96 := (by have e : (420:ℕ) = 4 * (3 * (5 * (7))) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_422 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 422 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 421, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 421 = 420 := (by rw [show (421:ℕ) = 421^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_423 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 423 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 422, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 422 = 210 := (by have e : (422:ℕ) = 2 * (211) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (211:ℕ) = 211^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_424 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 424 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 423, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 423 = 276 := (by have e : (423:ℕ) = 9 * (47) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (47:ℕ) = 47^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_425 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 425 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨32, 393, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 32 = 63 := (by rw [show (32:ℕ) = 2^5 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 393 = 260 := (by have e : (393:ℕ) = 3 * (131) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (131:ℕ) = 131^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_426 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 426 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨25, 401, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 25 = 31 := (by rw [show (25:ℕ) = 5^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 401 = 400 := (by rw [show (401:ℕ) = 401^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_427 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 427 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨8, 419, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 8 = 15 := (by rw [show (8:ℕ) = 2^3 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 419 = 418 := (by rw [show (419:ℕ) = 419^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_428 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 428 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 426, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 426 = 140 := (by have e : (426:ℕ) = 2 * (3 * (71)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (71:ℕ) = 71^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_429 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 429 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨64, 365, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 64 = 127 := (by rw [show (64:ℕ) = 2^6 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 365 = 288 := (by have e : (365:ℕ) = 5 * (73) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (73:ℕ) = 73^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_430 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 430 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 429, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 429 = 240 := (by have e : (429:ℕ) = 3 * (11 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_431 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 431 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 427, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 427 = 360 := (by have e : (427:ℕ) = 7 * (61) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (61:ℕ) = 61^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_432 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 432 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 431, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 431 = 430 := (by rw [show (431:ℕ) = 431^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_433 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 433 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 431, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 431 = 430 := (by rw [show (431:ℕ) = 431^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_434 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 434 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 433, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 433 = 432 := (by rw [show (433:ℕ) = 433^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_435 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 435 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 434, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 434 = 180 := (by have e : (434:ℕ) = 2 * (7 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_436 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 436 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 432, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 432 = 144 := (by have e : (432:ℕ) = 16 * (27) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (27:ℕ) = 3^3 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_437 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 437 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 435, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 435 = 224 := (by have e : (435:ℕ) = 3 * (5 * (29)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_438 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 438 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 437, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 437 = 396 := (by have e : (437:ℕ) = 19 * (23) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (19:ℕ) = 19^1 by norm_num, show (23:ℕ) = 23^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_439 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 439 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 430, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 430 = 168 := (by have e : (430:ℕ) = 2 * (5 * (43)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_440 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 440 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 439, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 439 = 438 := (by rw [show (439:ℕ) = 439^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_441 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 441 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 432, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 432 = 144 := (by have e : (432:ℕ) = 16 * (27) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (27:ℕ) = 3^3 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_442 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 442 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 438, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 438 = 144 := (by have e : (438:ℕ) = 2 * (3 * (73)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (73:ℕ) = 73^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_443 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 443 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 442, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 442 = 192 := (by have e : (442:ℕ) = 2 * (13 * (17)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (13:ℕ) = 13^1 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_444 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 444 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 443, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 443 = 442 := (by rw [show (443:ℕ) = 443^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_445 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 445 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨16, 429, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 16 = 31 := (by rw [show (16:ℕ) = 2^4 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 429 = 240 := (by have e : (429:ℕ) = 3 * (11 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (11:ℕ) = 11^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_446 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 446 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 445, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 445 = 352 := (by have e : (445:ℕ) = 5 * (89) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (89:ℕ) = 89^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_447 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 447 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 446, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 446 = 222 := (by have e : (446:ℕ) = 2 * (223) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (223:ℕ) = 223^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_448 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 448 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 444, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 444 = 144 := (by have e : (444:ℕ) = 4 * (3 * (37)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (37:ℕ) = 37^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_449 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 449 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 448, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 448 = 192 := (by have e : (448:ℕ) = 64 * (7) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (64:ℕ) = 2^6 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_450 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 450 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 449, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 449 = 448 := (by rw [show (449:ℕ) = 449^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_451 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 451 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 449, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 449 = 448 := (by rw [show (449:ℕ) = 449^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_452 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 452 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 451, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 451 = 400 := (by have e : (451:ℕ) = 11 * (41) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_453 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 453 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 451, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 451 = 400 := (by have e : (451:ℕ) = 11 * (41) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (41:ℕ) = 41^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_454 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 454 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 452, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 452 = 224 := (by have e : (452:ℕ) = 4 * (113) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (113:ℕ) = 113^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_455 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 455 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 454, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 454 = 226 := (by have e : (454:ℕ) = 2 * (227) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (227:ℕ) = 227^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_456 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 456 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨32, 424, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 32 = 63 := (by rw [show (32:ℕ) = 2^5 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 424 = 208 := (by have e : (424:ℕ) = 8 * (53) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (53:ℕ) = 53^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_457 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 457 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 453, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 453 = 300 := (by have e : (453:ℕ) = 3 * (151) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (151:ℕ) = 151^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_458 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 458 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 457, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 457 = 456 := (by rw [show (457:ℕ) = 457^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_459 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 459 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 458, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 458 = 228 := (by have e : (458:ℕ) = 2 * (229) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (229:ℕ) = 229^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_460 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 460 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 456, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 456 = 144 := (by have e : (456:ℕ) = 8 * (3 * (19)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_461 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 461 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨100, 361, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 100 = 217 := (by have e : (100:ℕ) = 4 * (25) := (by norm_num); rw [e]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 361 = 342 := (by rw [show (361:ℕ) = 19^2 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_462 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 462 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 461, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 461 = 460 := (by rw [show (461:ℕ) = 461^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_463 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 463 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 459, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 459 = 288 := (by have e : (459:ℕ) = 27 * (17) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (27:ℕ) = 3^3 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_464 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 464 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 463, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 463 = 462 := (by rw [show (463:ℕ) = 463^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_465 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 465 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 461, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 461 = 460 := (by rw [show (461:ℕ) = 461^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_466 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 466 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 465, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 465 = 240 := (by have e : (465:ℕ) = 3 * (5 * (31)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_467 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 467 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 466, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 466 = 232 := (by have e : (466:ℕ) = 2 * (233) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (233:ℕ) = 233^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_468 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 468 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 467, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 467 = 466 := (by rw [show (467:ℕ) = 467^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_469 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 469 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨36, 433, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 36 = 91 := (by have e : (36:ℕ) = 4 * (9) := (by norm_num); rw [e]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 433 = 432 := (by rw [show (433:ℕ) = 433^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_470 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 470 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 469, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 469 = 396 := (by have e : (469:ℕ) = 7 * (67) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (67:ℕ) = 67^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_471 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 471 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨16, 455, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 16 = 31 := (by rw [show (16:ℕ) = 2^4 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 455 = 288 := (by have e : (455:ℕ) = 5 * (7 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_472 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 472 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 471, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 471 = 312 := (by have e : (471:ℕ) = 3 * (157) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (157:ℕ) = 157^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_473 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 473 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 472, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 472 = 232 := (by have e : (472:ℕ) = 8 * (59) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_474 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 474 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 473, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 473 = 420 := (by have e : (473:ℕ) = 11 * (43) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (43:ℕ) = 43^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_475 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 475 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 474, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 474 = 156 := (by have e : (474:ℕ) = 2 * (3 * (79)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (3:ℕ) = 3^1 by norm_num, show (79:ℕ) = 79^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_476 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 476 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 472, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 472 = 232 := (by have e : (472:ℕ) = 8 * (59) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_477 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 477 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 476, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 476 = 192 := (by have e : (476:ℕ) = 4 * (7 * (17)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (7:ℕ) = 7^1 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_478 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 478 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 477, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 477 = 312 := (by have e : (477:ℕ) = 9 * (53) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (53:ℕ) = 53^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_479 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 479 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 478, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 478 = 238 := (by have e : (478:ℕ) = 2 * (239) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (239:ℕ) = 239^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_480 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 480 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 479, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 479 = 478 := (by rw [show (479:ℕ) = 479^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_481 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 481 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 479, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 479 = 478 := (by rw [show (479:ℕ) = 479^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_482 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 482 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 481, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 481 = 432 := (by have e : (481:ℕ) = 13 * (37) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (13:ℕ) = 13^1 by norm_num, show (37:ℕ) = 37^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_483 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 483 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 482, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 482 = 240 := (by have e : (482:ℕ) = 2 * (241) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (241:ℕ) = 241^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_484 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 484 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨18, 466, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 18 = 39 := (by have e : (18:ℕ) = 2 * (9) := (by norm_num); rw [e]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 466 = 232 := (by have e : (466:ℕ) = 2 * (233) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (233:ℕ) = 233^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_485 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 485 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨18, 467, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 18 = 39 := (by have e : (18:ℕ) = 2 * (9) := (by norm_num); rw [e]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num]; rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 467 = 466 := (by rw [show (467:ℕ) = 467^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_486 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 486 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 484, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 484 = 220 := (by have e : (484:ℕ) = 4 * (121) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (121:ℕ) = 11^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_487 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 487 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 486, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 486 = 162 := (by have e : (486:ℕ) = 2 * (243) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (243:ℕ) = 3^5 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_488 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 488 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 487, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 487 = 486 := (by rw [show (487:ℕ) = 487^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_489 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 489 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 488, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 488 = 240 := (by have e : (488:ℕ) = 8 * (61) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (61:ℕ) = 61^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_490 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 490 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 486, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 486 = 162 := (by have e : (486:ℕ) = 2 * (243) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (243:ℕ) = 3^5 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_491 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 491 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 482, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 482 = 240 := (by have e : (482:ℕ) = 2 * (241) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (241:ℕ) = 241^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_492 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 492 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 491, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 491 = 490 := (by rw [show (491:ℕ) = 491^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_493 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 493 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 491, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 491 = 490 := (by rw [show (491:ℕ) = 491^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_494 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 494 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 493, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 493 = 448 := (by have e : (493:ℕ) = 17 * (29) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (17:ℕ) = 17^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_495 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 495 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 493, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 493 = 448 := (by have e : (493:ℕ) = 17 * (29) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (17:ℕ) = 17^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_496 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 496 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 495, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 495 = 240 := (by have e : (495:ℕ) = 9 * (5 * (11)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (11:ℕ) = 11^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_497 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 497 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 496, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 496 = 240 := (by have e : (496:ℕ) = 16 * (31) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_498 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 498 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 497, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 497 = 420 := (by have e : (497:ℕ) = 7 * (71) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (71:ℕ) = 71^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_499 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 499 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 490, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 490 = 168 := (by have e : (490:ℕ) = 2 * (5 * (49)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (49:ℕ) = 7^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_500 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 500 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 499, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 499 = 498 := (by rw [show (499:ℕ) = 499^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_501 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 501 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨8, 493, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 8 = 15 := (by rw [show (8:ℕ) = 2^3 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 493 = 448 := (by have e : (493:ℕ) = 17 * (29) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (17:ℕ) = 17^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_502 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 502 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 493, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 493 = 448 := (by have e : (493:ℕ) = 17 * (29) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (17:ℕ) = 17^1 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_503 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 503 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 502, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 502 = 250 := (by have e : (502:ℕ) = 2 * (251) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (251:ℕ) = 251^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_504 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 504 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 503, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 503 = 502 := (by rw [show (503:ℕ) = 503^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_505 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 505 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 496, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 496 = 240 := (by have e : (496:ℕ) = 16 * (31) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (16:ℕ) = 2^4 by norm_num, show (31:ℕ) = 31^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_506 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 506 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 505, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 505 = 400 := (by have e : (505:ℕ) = 5 * (101) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (101:ℕ) = 101^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_507 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 507 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 505, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 505 = 400 := (by have e : (505:ℕ) = 5 * (101) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (101:ℕ) = 101^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_508 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 508 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 507, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 507 = 312 := (by have e : (507:ℕ) = 3 * (169) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (169:ℕ) = 13^2 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_509 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 509 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 505, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 505 = 400 := (by have e : (505:ℕ) = 5 * (101) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (101:ℕ) = 101^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_510 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 510 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 509, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 509 = 508 := (by rw [show (509:ℕ) = 509^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_511 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 511 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨8, 503, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 8 = 15 := (by rw [show (8:ℕ) = 2^3 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 503 = 502 := (by rw [show (503:ℕ) = 503^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_512 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 512 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 511, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 511 = 432 := (by have e : (511:ℕ) = 7 * (73) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (73:ℕ) = 73^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_513 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 513 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 512, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 512 = 256 := (by rw [show (512:ℕ) = 2^9 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_514 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 514 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 505, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 505 = 400 := (by have e : (505:ℕ) = 5 * (101) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (101:ℕ) = 101^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_515 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 515 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 514, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 514 = 256 := (by have e : (514:ℕ) = 2 * (257) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (257:ℕ) = 257^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_516 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 516 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 515, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 515 = 408 := (by have e : (515:ℕ) = 5 * (103) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (103:ℕ) = 103^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_517 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 517 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 513, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 513 = 324 := (by have e : (513:ℕ) = 27 * (19) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (27:ℕ) = 3^3 by norm_num, show (19:ℕ) = 19^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_518 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 518 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 517, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 517 = 460 := (by have e : (517:ℕ) = 11 * (47) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (11:ℕ) = 11^1 by norm_num, show (47:ℕ) = 47^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_519 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 519 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 515, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 515 = 408 := (by have e : (515:ℕ) = 5 * (103) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (103:ℕ) = 103^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_520 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 520 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 511, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 511 = 432 := (by have e : (511:ℕ) = 7 * (73) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (7:ℕ) = 7^1 by norm_num, show (73:ℕ) = 73^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_521 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 521 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 520, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 520 = 192 := (by have e : (520:ℕ) = 8 * (5 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_522 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 522 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 521, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 521 = 520 := (by rw [show (521:ℕ) = 521^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_523 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 523 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨64, 459, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 64 = 127 := (by rw [show (64:ℕ) = 2^6 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 459 = 288 := (by have e : (459:ℕ) = 27 * (17) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (27:ℕ) = 3^3 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_524 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 524 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 523, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 523 = 522 := (by rw [show (523:ℕ) = 523^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_525 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 525 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 521, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 521 = 520 := (by rw [show (521:ℕ) = 521^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_526 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 526 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 525, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 525 = 240 := (by have e : (525:ℕ) = 3 * (25 * (7)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_527 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 527 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 526, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 526 = 262 := (by have e : (526:ℕ) = 2 * (263) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (263:ℕ) = 263^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_528 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 528 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 526, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 526 = 262 := (by have e : (526:ℕ) = 2 * (263) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (263:ℕ) = 263^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_529 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 529 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨50, 479, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 50 = 93 := (by have e : (50:ℕ) = 2 * (25) := (by norm_num); rw [e]; rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (25:ℕ) = 5^2 by norm_num]; rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 479 = 478 := (by rw [show (479:ℕ) = 479^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_530 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 530 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 526, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 526 = 262 := (by have e : (526:ℕ) = 2 * (263) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (263:ℕ) = 263^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_531 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 531 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 522, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 522 = 168 := (by have e : (522:ℕ) = 2 * (9 * (29)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (9:ℕ) = 3^2 by norm_num, show (29:ℕ) = 29^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_532 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 532 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 531, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 531 = 348 := (by have e : (531:ℕ) = 9 * (59) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_533 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 533 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨25, 508, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 25 = 31 := (by rw [show (25:ℕ) = 5^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 508 = 252 := (by have e : (508:ℕ) = 4 * (127) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (127:ℕ) = 127^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_534 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 534 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 530, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 530 = 208 := (by have e : (530:ℕ) = 2 * (5 * (53)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (53:ℕ) = 53^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_535 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 535 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 531, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 531 = 348 := (by have e : (531:ℕ) = 9 * (59) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (9:ℕ) = 3^2 by norm_num, show (59:ℕ) = 59^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_536 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 536 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨16, 520, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 16 = 31 := (by rw [show (16:ℕ) = 2^4 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 520 = 192 := (by have e : (520:ℕ) = 8 * (5 * (13)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (8:ℕ) = 2^3 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (13:ℕ) = 13^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_537 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 537 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 535, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 535 = 424 := (by have e : (535:ℕ) = 5 * (107) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (107:ℕ) = 107^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_538 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 538 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨8, 530, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 8 = 15 := (by rw [show (8:ℕ) = 2^3 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 530 = 208 := (by have e : (530:ℕ) = 2 * (5 * (53)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (5:ℕ) = 5^1 by norm_num, show (53:ℕ) = 53^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_539 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 539 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 538, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 538 = 268 := (by have e : (538:ℕ) = 2 * (269) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (269:ℕ) = 269^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_540 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 540 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 539, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 539 = 420 := (by have e : (539:ℕ) = 49 * (11) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (49:ℕ) = 7^2 by norm_num, show (11:ℕ) = 11^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_541 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 541 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨16, 525, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 16 = 31 := (by rw [show (16:ℕ) = 2^4 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 525 = 240 := (by have e : (525:ℕ) = 3 * (25 * (7)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (25:ℕ) = 5^2 by norm_num, show (7:ℕ) = 7^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_542 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 542 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 541, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 541 = 540 := (by rw [show (541:ℕ) = 541^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_543 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 543 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 542, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 542 = 270 := (by have e : (542:ℕ) = 2 * (271) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (271:ℕ) = 271^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_544 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 544 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 540, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 540 = 144 := (by have e : (540:ℕ) = 4 * (27 * (5)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (27:ℕ) = 3^3 by norm_num, show (5:ℕ) = 5^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_545 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 545 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 544, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 544 = 256 := (by have e : (544:ℕ) = 32 * (17) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (32:ℕ) = 2^5 by norm_num, show (17:ℕ) = 17^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_546 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 546 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 545, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 545 = 432 := (by have e : (545:ℕ) = 5 * (109) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (5:ℕ) = 5^1 by norm_num, show (109:ℕ) = 109^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_547 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 547 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨4, 543, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 4 = 7 := (by rw [show (4:ℕ) = 2^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 543 = 360 := (by have e : (543:ℕ) = 3 * (181) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (3:ℕ) = 3^1 by norm_num, show (181:ℕ) = 181^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_548 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 548 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨1, 547, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 1 = 1 := (by norm_num)
    have ht : Nat.totient 547 = 546 := (by rw [show (547:ℕ) = 547^1 by norm_num, Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_549 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 549 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 540, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 540 = 144 := (by have e : (540:ℕ) = 4 * (27 * (5)) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (27:ℕ) = 3^3 by norm_num, show (5:ℕ) = 5^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_550 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 550 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨2, 548, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 2 = 3 := (by rw [show (2:ℕ) = 2^1 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 548 = 272 := (by have e : (548:ℕ) = 4 * (137) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (4:ℕ) = 2^2 by norm_num, show (137:ℕ) = 137^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_551 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 551 = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) :=
  ⟨9, 542, by norm_num, by norm_num, by norm_num, by
    have hs : σ 1 9 = 13 := (by rw [show (9:ℕ) = 3^2 by norm_num, sigma_one_apply_prime_pow (by norm_num)]; norm_num)
    have ht : Nat.totient 542 = 270 := (by have e : (542:ℕ) = 2 * (271) := (by norm_num); rw [e]; rw [Nat.totient_mul (by decide)]; rw [show (2:ℕ) = 2^1 by norm_num, show (271:ℕ) = 271^1 by norm_num]; rw [Nat.totient_prime_pow (by norm_num) (by norm_num), Nat.totient_prime_pow (by norm_num) (by norm_num)]; norm_num)
    rw [hs, ht]; norm_num⟩
private theorem exists_block_402_421 (n : ℕ) (hlo : 402 ≤ n) (hhi : n ≤ 421) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_402
  · exact exists_403
  · exact exists_404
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
private theorem exists_block_422_441 (n : ℕ) (hlo : 422 ≤ n) (hhi : n ≤ 441) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_422
  · exact exists_423
  · exact exists_424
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
private theorem exists_block_442_461 (n : ℕ) (hlo : 442 ≤ n) (hhi : n ≤ 461) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_442
  · exact exists_443
  · exact exists_444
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
private theorem exists_block_462_481 (n : ℕ) (hlo : 462 ≤ n) (hhi : n ≤ 481) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_462
  · exact exists_463
  · exact exists_464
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
private theorem exists_block_482_501 (n : ℕ) (hlo : 482 ≤ n) (hhi : n ≤ 501) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_482
  · exact exists_483
  · exact exists_484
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
private theorem exists_block_502_521 (n : ℕ) (hlo : 502 ≤ n) (hhi : n ≤ 521) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_502
  · exact exists_503
  · exact exists_504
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
private theorem exists_block_522_541 (n : ℕ) (hlo : 522 ≤ n) (hhi : n ≤ 541) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_522
  · exact exists_523
  · exact exists_524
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
private theorem exists_block_542_551 (n : ℕ) (hlo : 542 ≤ n) (hhi : n ≤ 551) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  interval_cases n
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
  · exact exists_551

private theorem exists_of_range (n : ℕ) (hn : 401 < n) (hN : n ≤ 551) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient) := by
  rcases Nat.lt_or_ge n 422 with h422 | h422
  · exact exists_block_402_421 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h422)
  rcases Nat.lt_or_ge n 442 with h442 | h442
  · exact exists_block_422_441 n h422 (Nat.lt_succ_iff.mp h442)
  rcases Nat.lt_or_ge n 462 with h462 | h462
  · exact exists_block_442_461 n h442 (Nat.lt_succ_iff.mp h462)
  rcases Nat.lt_or_ge n 482 with h482 | h482
  · exact exists_block_462_481 n h462 (Nat.lt_succ_iff.mp h482)
  rcases Nat.lt_or_ge n 502 with h502 | h502
  · exact exists_block_482_501 n h482 (Nat.lt_succ_iff.mp h502)
  rcases Nat.lt_or_ge n 522 with h522 | h522
  · exact exists_block_502_521 n h502 (Nat.lt_succ_iff.mp h522)
  rcases Nat.lt_or_ge n 542 with h542 | h542
  · exact exists_block_522_541 n h522 (Nat.lt_succ_iff.mp h542)
  exact exists_block_542_551 n h542 hN

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 401 < n → n ≤ 551 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 551 < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k + m ∧ Nat.Prime (σ 1 k ^ 2 + m.totient)

theorem H1_holds : H1 := by
  intro n h1n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA233544_conjecture_2_R1.H2 := by
  intro h1 h2 n h1n hn
  rcases Nat.lt_or_ge 551 n with h | h
  · exact h2 n h1n h
  · exact h1 n h1n hn h

end OMA.R_OeisA233544_conjecture_2_R1_H2_R1
