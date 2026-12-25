import OMAReductions.R_oeis_a255472_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a255472.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a255472_R1_H2_R1_H2_R1

open OMA.S_oeis_a255472

private theorem exists_451 :
    3 < 451 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 451 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨73, 829, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_452 :
    3 < 452 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 452 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_453 :
    3 < 453 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 453 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 883, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_454 :
    3 < 454 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 454 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 877, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_455 :
    3 < 455 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 455 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 887, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_456 :
    3 < 456 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 456 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_457 :
    3 < 457 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 457 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_458 :
    3 < 458 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 458 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 911, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_459 :
    3 < 459 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 459 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 911, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_460 :
    3 < 460 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 460 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_461 :
    3 < 461 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 461 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 911, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_462 :
    3 < 462 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 462 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_463 :
    3 < 463 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 463 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_464 :
    3 < 464 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 464 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 911, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_465 :
    3 < 465 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 465 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_466 :
    3 < 466 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 466 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_467 :
    3 < 467 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 467 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 929, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_468 :
    3 < 468 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 468 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 929, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_469 :
    3 < 469 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 469 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 907, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_470 :
    3 < 470 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 470 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 929, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_471 :
    3 < 471 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 471 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 937, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_472 :
    3 < 472 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 472 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 941, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_473 :
    3 < 473 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 473 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 941, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_474 :
    3 < 474 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 474 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 941, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_475 :
    3 < 475 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 475 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 947, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_476 :
    3 < 476 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 476 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 947, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_477 :
    3 < 477 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 477 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 947, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_478 :
    3 < 478 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 478 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_479 :
    3 < 479 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 479 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_480 :
    3 < 480 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 480 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_481 :
    3 < 481 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 481 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨103, 859, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_482 :
    3 < 482 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 482 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_483 :
    3 < 483 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 483 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_484 :
    3 < 484 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 484 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 937, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_485 :
    3 < 485 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 485 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 953, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_486 :
    3 < 486 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 486 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 967, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_487 :
    3 < 487 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 487 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_488 :
    3 < 488 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 488 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_489 :
    3 < 489 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 489 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_490 :
    3 < 490 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 490 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 977, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_491 :
    3 < 491 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 491 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 977, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_492 :
    3 < 492 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 492 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 977, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_493 :
    3 < 493 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 493 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨67, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_494 :
    3 < 494 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 494 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 983, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_495 :
    3 < 495 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 495 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 983, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_496 :
    3 < 496 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 496 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨73, 919, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_497 :
    3 < 497 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 497 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 991, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_498 :
    3 < 498 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 498 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 991, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_499 :
    3 < 499 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 499 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 991, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_500 :
    3 < 500 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 500 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 983, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_501 :
    3 < 501 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 501 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 997, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_502 :
    3 < 502 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 502 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 997, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_503 :
    3 < 503 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 503 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_504 :
    3 < 504 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 504 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 997, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_505 :
    3 < 505 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 505 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 997, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_506 :
    3 < 506 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 506 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 971, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_507 :
    3 < 507 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 507 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1009, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_508 :
    3 < 508 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 508 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1013, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_509 :
    3 < 509 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 509 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_510 :
    3 < 510 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 510 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1013, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_511 :
    3 < 511 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 511 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1009, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_512 :
    3 < 512 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 512 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1019, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_513 :
    3 < 513 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 513 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_514 :
    3 < 514 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 514 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1021, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_515 :
    3 < 515 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 515 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1019, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_516 :
    3 < 516 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 516 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1021, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_517 :
    3 < 517 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 517 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1021, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_518 :
    3 < 518 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 518 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1033, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_519 :
    3 < 519 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 519 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_520 :
    3 < 520 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 520 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1033, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_521 :
    3 < 521 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 521 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1031, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_522 :
    3 < 522 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 522 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_523 :
    3 < 523 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 523 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_524 :
    3 < 524 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 524 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1031, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_525 :
    3 < 525 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 525 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_526 :
    3 < 526 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 526 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1039, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_527 :
    3 < 527 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 527 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1049, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_528 :
    3 < 528 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 528 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1051, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_529 :
    3 < 529 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 529 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1051, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_530 :
    3 < 530 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 530 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1049, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_531 :
    3 < 531 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 531 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1051, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_532 :
    3 < 532 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 532 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1051, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_533 :
    3 < 533 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 533 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1063, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_534 :
    3 < 534 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 534 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1063, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_535 :
    3 < 535 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 535 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1063, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_536 :
    3 < 536 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 536 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1061, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_537 :
    3 < 537 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 537 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_538 :
    3 < 538 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 538 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_539 :
    3 < 539 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 539 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1061, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_540 :
    3 < 540 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 540 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_541 :
    3 < 541 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 541 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_542 :
    3 < 542 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 542 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1061, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_543 :
    3 < 543 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 543 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_544 :
    3 < 544 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 544 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 1051, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_545 :
    3 < 545 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 545 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1087, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_546 :
    3 < 546 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 546 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1087, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_547 :
    3 < 547 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 547 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_548 :
    3 < 548 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 548 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1091, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_549 :
    3 < 549 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 549 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1093, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_550 :
    3 < 550 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 550 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1097, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_551 :
    3 < 551 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 551 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1097, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_552 :
    3 < 552 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 552 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1097, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_553 :
    3 < 553 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 553 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_554 :
    3 < 554 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 554 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1103, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_555 :
    3 < 555 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 555 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1103, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_556 :
    3 < 556 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 556 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 1051, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_557 :
    3 < 557 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 557 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_558 :
    3 < 558 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 558 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_559 :
    3 < 559 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 559 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1087, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_560 :
    3 < 560 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 560 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1117, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_561 :
    3 < 561 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 561 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1117, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_562 :
    3 < 562 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 562 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1117, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_563 :
    3 < 563 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 563 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_564 :
    3 < 564 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 564 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1123, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_565 :
    3 < 565 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 565 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1123, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_566 :
    3 < 566 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 566 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_567 :
    3 < 567 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 567 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_568 :
    3 < 568 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 568 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_569 :
    3 < 569 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 569 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 1097, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_570 :
    3 < 570 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 570 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_571 :
    3 < 571 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 571 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_572 :
    3 < 572 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 572 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 1103, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_573 :
    3 < 573 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 573 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_574 :
    3 < 574 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 574 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1117, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_575 :
    3 < 575 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 575 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 1109, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_576 :
    3 < 576 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 576 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_577 :
    3 < 577 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 577 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 1123, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_578 :
    3 < 578 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 578 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1151, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_579 :
    3 < 579 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 579 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_580 :
    3 < 580 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 580 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_581 :
    3 < 581 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 581 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1151, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_582 :
    3 < 582 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 582 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_583 :
    3 < 583 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 583 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 1153, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_584 :
    3 < 584 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 584 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_585 :
    3 < 585 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 585 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_586 :
    3 < 586 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 586 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨103, 1069, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_587 :
    3 < 587 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 587 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_588 :
    3 < 588 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 588 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1171, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_589 :
    3 < 589 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 589 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1171, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_590 :
    3 < 590 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 590 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 1163, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_591 :
    3 < 591 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 591 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 1171, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_592 :
    3 < 592 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 592 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_593 :
    3 < 593 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 593 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_594 :
    3 < 594 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 594 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1181, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_595 :
    3 < 595 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 595 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 1187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_596 :
    3 < 596 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 596 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_597 :
    3 < 597 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 597 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1187, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_598 :
    3 < 598 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 598 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨67, 1129, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_599 :
    3 < 599 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 599 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 1193, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_600 :
    3 < 600 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 600 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 1193, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_501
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
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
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
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  interval_cases n
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 n h576 hN

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop := ∀ n : ℕ, 600 < n → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a255472_R1_H2_R1_H2_R1
