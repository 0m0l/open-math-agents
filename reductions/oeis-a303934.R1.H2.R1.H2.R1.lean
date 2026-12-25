import OMAReductions.R_oeis_a303934_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303934.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a303934_R1_H2_R1_H2_R1

private theorem exists_451 (_h1 : 1 < 451) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 451 = p + 2 ^ k + 5 ^ m :=
  ⟨773, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_452 (_h1 : 1 < 452) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 452 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_453 (_h1 : 1 < 453) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 453 = p + 2 ^ k + 5 ^ m :=
  ⟨773, 7, 1, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 1 = 133 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩), by norm_num⟩
private theorem exists_454 (_h1 : 1 < 454) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 454 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_455 (_h1 : 1 < 455) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 455 = p + 2 ^ k + 5 ^ m :=
  ⟨907, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_456 (_h1 : 1 < 456) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 456 = p + 2 ^ k + 5 ^ m :=
  ⟨907, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_457 (_h1 : 1 < 457) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 457 = p + 2 ^ k + 5 ^ m :=
  ⟨911, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_458 (_h1 : 1 < 458) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 458 = p + 2 ^ k + 5 ^ m :=
  ⟨911, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_459 (_h1 : 1 < 459) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 459 = p + 2 ^ k + 5 ^ m :=
  ⟨853, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_460 (_h1 : 1 < 460) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 460 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_461 (_h1 : 1 < 461) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 461 = p + 2 ^ k + 5 ^ m :=
  ⟨919, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_462 (_h1 : 1 < 462) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 462 = p + 2 ^ k + 5 ^ m :=
  ⟨919, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_463 (_h1 : 1 < 463) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 463 = p + 2 ^ k + 5 ^ m :=
  ⟨797, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_464 (_h1 : 1 < 464) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 464 = p + 2 ^ k + 5 ^ m :=
  ⟨911, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_465 (_h1 : 1 < 465) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 465 = p + 2 ^ k + 5 ^ m :=
  ⟨673, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_466 (_h1 : 1 < 466) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 466 = p + 2 ^ k + 5 ^ m :=
  ⟨929, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_467 (_h1 : 1 < 467) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 467 = p + 2 ^ k + 5 ^ m :=
  ⟨929, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_468 (_h1 : 1 < 468) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 468 = p + 2 ^ k + 5 ^ m :=
  ⟨919, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_469 (_h1 : 1 < 469) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 469 = p + 2 ^ k + 5 ^ m :=
  ⟨809, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_470 (_h1 : 1 < 470) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 470 = p + 2 ^ k + 5 ^ m :=
  ⟨937, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_471 (_h1 : 1 < 471) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 471 = p + 2 ^ k + 5 ^ m :=
  ⟨937, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_472 (_h1 : 1 < 472) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 472 = p + 2 ^ k + 5 ^ m :=
  ⟨941, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_473 (_h1 : 1 < 473) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 473 = p + 2 ^ k + 5 ^ m :=
  ⟨941, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_474 (_h1 : 1 < 474) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 474 = p + 2 ^ k + 5 ^ m :=
  ⟨883, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_475 (_h1 : 1 < 475) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 475 = p + 2 ^ k + 5 ^ m :=
  ⟨947, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_476 (_h1 : 1 < 476) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 476 = p + 2 ^ k + 5 ^ m :=
  ⟨947, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_477 (_h1 : 1 < 477) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 477 = p + 2 ^ k + 5 ^ m :=
  ⟨937, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_478 (_h1 : 1 < 478) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 478 = p + 2 ^ k + 5 ^ m :=
  ⟨953, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_479 (_h1 : 1 < 479) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 479 = p + 2 ^ k + 5 ^ m :=
  ⟨953, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_480 (_h1 : 1 < 480) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 480 = p + 2 ^ k + 5 ^ m :=
  ⟨953, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_481 (_h1 : 1 < 481) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 481 = p + 2 ^ k + 5 ^ m :=
  ⟨929, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_482 (_h1 : 1 < 482) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 482 = p + 2 ^ k + 5 ^ m :=
  ⟨947, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_483 (_h1 : 1 < 483) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 483 = p + 2 ^ k + 5 ^ m :=
  ⟨709, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_484 (_h1 : 1 < 484) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 484 = p + 2 ^ k + 5 ^ m :=
  ⟨839, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_485 (_h1 : 1 < 485) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 485 = p + 2 ^ k + 5 ^ m :=
  ⟨967, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_486 (_h1 : 1 < 486) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 486 = p + 2 ^ k + 5 ^ m :=
  ⟨967, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_487 (_h1 : 1 < 487) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 487 = p + 2 ^ k + 5 ^ m :=
  ⟨971, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_488 (_h1 : 1 < 488) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 488 = p + 2 ^ k + 5 ^ m :=
  ⟨971, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_489 (_h1 : 1 < 489) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 489 = p + 2 ^ k + 5 ^ m :=
  ⟨971, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_490 (_h1 : 1 < 490) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 490 = p + 2 ^ k + 5 ^ m :=
  ⟨977, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_491 (_h1 : 1 < 491) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 491 = p + 2 ^ k + 5 ^ m :=
  ⟨977, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_492 (_h1 : 1 < 492) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 492 = p + 2 ^ k + 5 ^ m :=
  ⟨967, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_493 (_h1 : 1 < 493) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 493 = p + 2 ^ k + 5 ^ m :=
  ⟨983, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_494 (_h1 : 1 < 494) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 494 = p + 2 ^ k + 5 ^ m :=
  ⟨983, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_495 (_h1 : 1 < 495) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 495 = p + 2 ^ k + 5 ^ m :=
  ⟨733, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_496 (_h1 : 1 < 496) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 496 = p + 2 ^ k + 5 ^ m :=
  ⟨863, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_497 (_h1 : 1 < 497) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 497 = p + 2 ^ k + 5 ^ m :=
  ⟨991, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_498 (_h1 : 1 < 498) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 498 = p + 2 ^ k + 5 ^ m :=
  ⟨991, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_499 (_h1 : 1 < 499) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 499 = p + 2 ^ k + 5 ^ m :=
  ⟨991, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_500 (_h1 : 1 < 500) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 500 = p + 2 ^ k + 5 ^ m :=
  ⟨997, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_501 (_h1 : 1 < 501) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 501 = p + 2 ^ k + 5 ^ m :=
  ⟨997, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_502 (_h1 : 1 < 502) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 502 = p + 2 ^ k + 5 ^ m :=
  ⟨971, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_503 (_h1 : 1 < 503) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 503 = p + 2 ^ k + 5 ^ m :=
  ⟨941, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_504 (_h1 : 1 < 504) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 504 = p + 2 ^ k + 5 ^ m :=
  ⟨991, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_505 (_h1 : 1 < 505) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 505 = p + 2 ^ k + 5 ^ m :=
  ⟨977, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_506 (_h1 : 1 < 506) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 506 = p + 2 ^ k + 5 ^ m :=
  ⟨1009, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_507 (_h1 : 1 < 507) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 507 = p + 2 ^ k + 5 ^ m :=
  ⟨1009, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_508 (_h1 : 1 < 508) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 508 = p + 2 ^ k + 5 ^ m :=
  ⟨1013, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_509 (_h1 : 1 < 509) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 509 = p + 2 ^ k + 5 ^ m :=
  ⟨1013, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_510 (_h1 : 1 < 510) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 510 = p + 2 ^ k + 5 ^ m :=
  ⟨1013, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_511 (_h1 : 1 < 511) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 511 = p + 2 ^ k + 5 ^ m :=
  ⟨1019, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_512 (_h1 : 1 < 512) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 512 = p + 2 ^ k + 5 ^ m :=
  ⟨1021, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_513 (_h1 : 1 < 513) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 513 = p + 2 ^ k + 5 ^ m :=
  ⟨1021, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_514 (_h1 : 1 < 514) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 514 = p + 2 ^ k + 5 ^ m :=
  ⟨1021, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_515 (_h1 : 1 < 515) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 515 = p + 2 ^ k + 5 ^ m :=
  ⟨1013, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_516 (_h1 : 1 < 516) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 516 = p + 2 ^ k + 5 ^ m :=
  ⟨967, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_517 (_h1 : 1 < 517) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 517 = p + 2 ^ k + 5 ^ m :=
  ⟨1031, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_518 (_h1 : 1 < 518) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 518 = p + 2 ^ k + 5 ^ m :=
  ⟨1033, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_519 (_h1 : 1 < 519) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 519 = p + 2 ^ k + 5 ^ m :=
  ⟨1033, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_520 (_h1 : 1 < 520) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 520 = p + 2 ^ k + 5 ^ m :=
  ⟨911, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_521 (_h1 : 1 < 521) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 521 = p + 2 ^ k + 5 ^ m :=
  ⟨1039, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_522 (_h1 : 1 < 522) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 522 = p + 2 ^ k + 5 ^ m :=
  ⟨1039, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_523 (_h1 : 1 < 523) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 523 = p + 2 ^ k + 5 ^ m :=
  ⟨1013, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_524 (_h1 : 1 < 524) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 524 = p + 2 ^ k + 5 ^ m :=
  ⟨1031, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_525 (_h1 : 1 < 525) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 525 = p + 2 ^ k + 5 ^ m :=
  ⟨1033, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_526 (_h1 : 1 < 526) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 526 = p + 2 ^ k + 5 ^ m :=
  ⟨1049, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_527 (_h1 : 1 < 527) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 527 = p + 2 ^ k + 5 ^ m :=
  ⟨1051, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_528 (_h1 : 1 < 528) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 528 = p + 2 ^ k + 5 ^ m :=
  ⟨1051, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_529 (_h1 : 1 < 529) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 529 = p + 2 ^ k + 5 ^ m :=
  ⟨929, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_530 (_h1 : 1 < 530) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 530 = p + 2 ^ k + 5 ^ m :=
  ⟨1039, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_531 (_h1 : 1 < 531) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 531 = p + 2 ^ k + 5 ^ m :=
  ⟨997, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_532 (_h1 : 1 < 532) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 532 = p + 2 ^ k + 5 ^ m :=
  ⟨1061, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_533 (_h1 : 1 < 533) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 533 = p + 2 ^ k + 5 ^ m :=
  ⟨1063, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_534 (_h1 : 1 < 534) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 534 = p + 2 ^ k + 5 ^ m :=
  ⟨1063, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_535 (_h1 : 1 < 535) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 535 = p + 2 ^ k + 5 ^ m :=
  ⟨941, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_536 (_h1 : 1 < 536) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 536 = p + 2 ^ k + 5 ^ m :=
  ⟨1069, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_537 (_h1 : 1 < 537) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 537 = p + 2 ^ k + 5 ^ m :=
  ⟨1069, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_538 (_h1 : 1 < 538) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 538 = p + 2 ^ k + 5 ^ m :=
  ⟨947, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_539 (_h1 : 1 < 539) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 539 = p + 2 ^ k + 5 ^ m :=
  ⟨1061, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_540 (_h1 : 1 < 540) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 540 = p + 2 ^ k + 5 ^ m :=
  ⟨1063, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_541 (_h1 : 1 < 541) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 541 = p + 2 ^ k + 5 ^ m :=
  ⟨1049, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_542 (_h1 : 1 < 542) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 542 = p + 2 ^ k + 5 ^ m :=
  ⟨1051, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_543 (_h1 : 1 < 543) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 543 = p + 2 ^ k + 5 ^ m :=
  ⟨1069, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_544 (_h1 : 1 < 544) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 544 = p + 2 ^ k + 5 ^ m :=
  ⟨1051, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_545 (_h1 : 1 < 545) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 545 = p + 2 ^ k + 5 ^ m :=
  ⟨1087, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_546 (_h1 : 1 < 546) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 546 = p + 2 ^ k + 5 ^ m :=
  ⟨1087, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_547 (_h1 : 1 < 547) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 547 = p + 2 ^ k + 5 ^ m :=
  ⟨1091, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_548 (_h1 : 1 < 548) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 548 = p + 2 ^ k + 5 ^ m :=
  ⟨1093, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_549 (_h1 : 1 < 549) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 549 = p + 2 ^ k + 5 ^ m :=
  ⟨1093, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_550 (_h1 : 1 < 550) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 550 = p + 2 ^ k + 5 ^ m :=
  ⟨1097, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_551 (_h1 : 1 < 551) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 551 = p + 2 ^ k + 5 ^ m :=
  ⟨1097, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_552 (_h1 : 1 < 552) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 552 = p + 2 ^ k + 5 ^ m :=
  ⟨1087, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_553 (_h1 : 1 < 553) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 553 = p + 2 ^ k + 5 ^ m :=
  ⟨1103, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_554 (_h1 : 1 < 554) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 554 = p + 2 ^ k + 5 ^ m :=
  ⟨1103, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_555 (_h1 : 1 < 555) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 555 = p + 2 ^ k + 5 ^ m :=
  ⟨1093, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_556 (_h1 : 1 < 556) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 556 = p + 2 ^ k + 5 ^ m :=
  ⟨1109, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_557 (_h1 : 1 < 557) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 557 = p + 2 ^ k + 5 ^ m :=
  ⟨1109, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_558 (_h1 : 1 < 558) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 558 = p + 2 ^ k + 5 ^ m :=
  ⟨1051, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_559 (_h1 : 1 < 559) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 559 = p + 2 ^ k + 5 ^ m :=
  ⟨1097, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_560 (_h1 : 1 < 560) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 560 = p + 2 ^ k + 5 ^ m :=
  ⟨1117, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_561 (_h1 : 1 < 561) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 561 = p + 2 ^ k + 5 ^ m :=
  ⟨1117, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_562 (_h1 : 1 < 562) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 562 = p + 2 ^ k + 5 ^ m :=
  ⟨1091, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_563 (_h1 : 1 < 563) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 563 = p + 2 ^ k + 5 ^ m :=
  ⟨1123, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_564 (_h1 : 1 < 564) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 564 = p + 2 ^ k + 5 ^ m :=
  ⟨1123, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_565 (_h1 : 1 < 565) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 565 = p + 2 ^ k + 5 ^ m :=
  ⟨1097, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_566 (_h1 : 1 < 566) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 566 = p + 2 ^ k + 5 ^ m :=
  ⟨1129, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_567 (_h1 : 1 < 567) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 567 = p + 2 ^ k + 5 ^ m :=
  ⟨1129, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_568 (_h1 : 1 < 568) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 568 = p + 2 ^ k + 5 ^ m :=
  ⟨1103, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_569 (_h1 : 1 < 569) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 569 = p + 2 ^ k + 5 ^ m :=
  ⟨1009, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_570 (_h1 : 1 < 570) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 570 = p + 2 ^ k + 5 ^ m :=
  ⟨1123, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_571 (_h1 : 1 < 571) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 571 = p + 2 ^ k + 5 ^ m :=
  ⟨1109, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_572 (_h1 : 1 < 572) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 572 = p + 2 ^ k + 5 ^ m :=
  ⟨887, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_573 (_h1 : 1 < 573) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 573 = p + 2 ^ k + 5 ^ m :=
  ⟨1129, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_574 (_h1 : 1 < 574) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 574 = p + 2 ^ k + 5 ^ m :=
  ⟨1019, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_575 (_h1 : 1 < 575) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 575 = p + 2 ^ k + 5 ^ m :=
  ⟨1117, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_576 (_h1 : 1 < 576) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 576 = p + 2 ^ k + 5 ^ m :=
  ⟨1087, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_577 (_h1 : 1 < 577) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 577 = p + 2 ^ k + 5 ^ m :=
  ⟨1151, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_578 (_h1 : 1 < 578) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 578 = p + 2 ^ k + 5 ^ m :=
  ⟨1153, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_579 (_h1 : 1 < 579) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 579 = p + 2 ^ k + 5 ^ m :=
  ⟨1153, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_580 (_h1 : 1 < 580) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 580 = p + 2 ^ k + 5 ^ m :=
  ⟨1031, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_581 (_h1 : 1 < 581) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 581 = p + 2 ^ k + 5 ^ m :=
  ⟨1129, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_582 (_h1 : 1 < 582) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 582 = p + 2 ^ k + 5 ^ m :=
  ⟨907, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_583 (_h1 : 1 < 583) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 583 = p + 2 ^ k + 5 ^ m :=
  ⟨1163, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_584 (_h1 : 1 < 584) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 584 = p + 2 ^ k + 5 ^ m :=
  ⟨1163, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_585 (_h1 : 1 < 585) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 585 = p + 2 ^ k + 5 ^ m :=
  ⟨1153, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_586 (_h1 : 1 < 586) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 586 = p + 2 ^ k + 5 ^ m :=
  ⟨1151, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_587 (_h1 : 1 < 587) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 587 = p + 2 ^ k + 5 ^ m :=
  ⟨1171, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_588 (_h1 : 1 < 588) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 588 = p + 2 ^ k + 5 ^ m :=
  ⟨1171, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_589 (_h1 : 1 < 589) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 589 = p + 2 ^ k + 5 ^ m :=
  ⟨1049, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_590 (_h1 : 1 < 590) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 590 = p + 2 ^ k + 5 ^ m :=
  ⟨1163, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_591 (_h1 : 1 < 591) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 591 = p + 2 ^ k + 5 ^ m :=
  ⟨1117, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_592 (_h1 : 1 < 592) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 592 = p + 2 ^ k + 5 ^ m :=
  ⟨1181, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_593 (_h1 : 1 < 593) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 593 = p + 2 ^ k + 5 ^ m :=
  ⟨1181, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_594 (_h1 : 1 < 594) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 594 = p + 2 ^ k + 5 ^ m :=
  ⟨1171, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_595 (_h1 : 1 < 595) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 595 = p + 2 ^ k + 5 ^ m :=
  ⟨1187, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_596 (_h1 : 1 < 596) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 596 = p + 2 ^ k + 5 ^ m :=
  ⟨1187, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_597 (_h1 : 1 < 597) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 597 = p + 2 ^ k + 5 ^ m :=
  ⟨1129, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_598 (_h1 : 1 < 598) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 598 = p + 2 ^ k + 5 ^ m :=
  ⟨1193, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_599 (_h1 : 1 < 599) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 599 = p + 2 ^ k + 5 ^ m :=
  ⟨1193, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_600 (_h1 : 1 < 600) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 600 = p + 2 ^ k + 5 ^ m :=
  ⟨1193, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  exact block_576_600 n h576 hN h0

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

def H2 : Prop := ∀ n : ℕ, 600 < n → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303934_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303934_R1_H2_R1_H2_R1
