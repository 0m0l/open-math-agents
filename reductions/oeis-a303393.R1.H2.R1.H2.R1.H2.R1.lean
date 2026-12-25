import OMAReductions.R_oeis_a303393_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303393.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a303393

private theorem exists_451 (_h5 : ¬ 5 ∣ 4 * 451 + 1) :
    ∃ i j m : ℕ, 451 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_452 (_h5 : ¬ 5 ∣ 4 * 452 + 1) :
    ∃ i j m : ℕ, 452 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 450, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 35, by norm_num⟩
private theorem exists_453 (_h5 : ¬ 5 ∣ 4 * 453 + 1) :
    ∃ i j m : ℕ, 453 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 451, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 38, by norm_num⟩
private theorem exists_454 (_h5 : ¬ 5 ∣ 4 * 454 + 1) :
    ∃ i j m : ℕ, 454 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 328, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 32, by norm_num⟩
private theorem exists_455 (_h5 : ¬ 5 ∣ 4 * 455 + 1) :
    ∃ i j m : ℕ, 455 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 453, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 42, by norm_num⟩
private theorem exists_456 (_h5 : ¬ 5 ∣ 4 * 456 + 1) :
    ∃ i j m : ℕ, 456 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_457 (_h5 : ¬ 5 ∣ 4 * 457 + 1) :
    ∃ i j m : ℕ, 457 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 451, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 38, by norm_num⟩
private theorem exists_458 (_h5 : ¬ 5 ∣ 4 * 458 + 1) :
    ∃ i j m : ℕ, 458 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 456, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 41, by norm_num⟩
private theorem exists_459 (_h5 : ¬ 5 ∣ 4 * 459 + 1) :
    ∃ i j m : ℕ, 459 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 453, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 42, by norm_num⟩
private theorem exists_460 (_h5 : ¬ 5 ∣ 4 * 460 + 1) :
    ∃ i j m : ℕ, 460 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 434, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 36, by norm_num⟩
private theorem exists_461 (_h5 : ¬ 5 ∣ 4 * 461 + 1) :
    ∃ i j m : ℕ, 461 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_462 (_h5 : ¬ 5 ∣ 4 * 462 + 1) :
    ∃ i j m : ℕ, 462 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 456, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 41, by norm_num⟩
private theorem exists_463 (_h5 : ¬ 5 ∣ 4 * 463 + 1) :
    ∃ i j m : ℕ, 463 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 461, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 42, by norm_num⟩
private theorem exists_464 (_h5 : ¬ 5 ∣ 4 * 464 + 1) :
    ∃ i j m : ℕ, 464 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 462, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 43, by norm_num⟩
private theorem exists_465 (_h5 : ¬ 5 ∣ 4 * 465 + 1) :
    ∃ i j m : ℕ, 465 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 463, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 43, by norm_num⟩
private theorem exists_466 (_h5 : ¬ 5 ∣ 4 * 466 + 1) :
    ∃ i j m : ℕ, 466 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_467 (_h5 : ¬ 5 ∣ 4 * 467 + 1) :
    ∃ i j m : ℕ, 467 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 465, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 31, by norm_num⟩
private theorem exists_468 (_h5 : ¬ 5 ∣ 4 * 468 + 1) :
    ∃ i j m : ℕ, 468 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 466, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 43, by norm_num⟩
private theorem exists_469 (_h5 : ¬ 5 ∣ 4 * 469 + 1) :
    ∃ i j m : ℕ, 469 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 463, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 43, by norm_num⟩
private theorem exists_470 (_h5 : ¬ 5 ∣ 4 * 470 + 1) :
    ∃ i j m : ℕ, 470 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 468, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 33, by norm_num⟩
private theorem exists_471 (_h5 : ¬ 5 ∣ 4 * 471 + 1) :
    ∃ i j m : ℕ, 471 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_472 (_h5 : ¬ 5 ∣ 4 * 472 + 1) :
    ∃ i j m : ℕ, 472 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 466, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 43, by norm_num⟩
private theorem exists_473 (_h5 : ¬ 5 ∣ 4 * 473 + 1) :
    ∃ i j m : ℕ, 473 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 471, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 43, by norm_num⟩
private theorem exists_474 (_h5 : ¬ 5 ∣ 4 * 474 + 1) :
    ∃ i j m : ℕ, 474 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 472, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 40, by norm_num⟩
private theorem exists_475 (_h5 : ¬ 5 ∣ 4 * 475 + 1) :
    ∃ i j m : ℕ, 475 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 469, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 41, by norm_num⟩
private theorem exists_476 (_h5 : ¬ 5 ∣ 4 * 476 + 1) :
    ∃ i j m : ℕ, 476 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_477 (_h5 : ¬ 5 ∣ 4 * 477 + 1) :
    ∃ i j m : ℕ, 477 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 475, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 35, by norm_num⟩
private theorem exists_478 (_h5 : ¬ 5 ∣ 4 * 478 + 1) :
    ∃ i j m : ℕ, 478 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 472, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 40, by norm_num⟩
private theorem exists_479 (_h5 : ¬ 5 ∣ 4 * 479 + 1) :
    ∃ i j m : ℕ, 479 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 453, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 42, by norm_num⟩
private theorem exists_480 (_h5 : ¬ 5 ∣ 4 * 480 + 1) :
    ∃ i j m : ℕ, 480 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 478, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 43, by norm_num⟩
private theorem exists_481 (_h5 : ¬ 5 ∣ 4 * 481 + 1) :
    ∃ i j m : ℕ, 481 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_482 (_h5 : ¬ 5 ∣ 4 * 482 + 1) :
    ∃ i j m : ℕ, 482 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 480, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 39, by norm_num⟩
private theorem exists_483 (_h5 : ¬ 5 ∣ 4 * 483 + 1) :
    ∃ i j m : ℕ, 483 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 357, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 30, by norm_num⟩
private theorem exists_484 (_h5 : ¬ 5 ∣ 4 * 484 + 1) :
    ∃ i j m : ℕ, 484 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 478, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 43, by norm_num⟩
private theorem exists_485 (_h5 : ¬ 5 ∣ 4 * 485 + 1) :
    ∃ i j m : ℕ, 485 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 483, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 42, by norm_num⟩
private theorem exists_486 (_h5 : ¬ 5 ∣ 4 * 486 + 1) :
    ∃ i j m : ℕ, 486 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_487 (_h5 : ¬ 5 ∣ 4 * 487 + 1) :
    ∃ i j m : ℕ, 487 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 461, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 42, by norm_num⟩
private theorem exists_488 (_h5 : ¬ 5 ∣ 4 * 488 + 1) :
    ∃ i j m : ℕ, 488 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 486, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 44, by norm_num⟩
private theorem exists_489 (_h5 : ¬ 5 ∣ 4 * 489 + 1) :
    ∃ i j m : ℕ, 489 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 487, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 43, by norm_num⟩
private theorem exists_490 (_h5 : ¬ 5 ∣ 4 * 490 + 1) :
    ∃ i j m : ℕ, 490 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 484, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 44, by norm_num⟩
private theorem exists_491 (_h5 : ¬ 5 ∣ 4 * 491 + 1) :
    ∃ i j m : ℕ, 491 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_492 (_h5 : ¬ 5 ∣ 4 * 492 + 1) :
    ∃ i j m : ℕ, 492 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 490, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 44, by norm_num⟩
private theorem exists_493 (_h5 : ¬ 5 ∣ 4 * 493 + 1) :
    ∃ i j m : ℕ, 493 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 487, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 43, by norm_num⟩
private theorem exists_494 (_h5 : ¬ 5 ∣ 4 * 494 + 1) :
    ∃ i j m : ℕ, 494 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 468, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 33, by norm_num⟩
private theorem exists_495 (_h5 : ¬ 5 ∣ 4 * 495 + 1) :
    ∃ i j m : ℕ, 495 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 493, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 38, by norm_num⟩
private theorem exists_496 (_h5 : ¬ 5 ∣ 4 * 496 + 1) :
    ∃ i j m : ℕ, 496 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_497 (_h5 : ¬ 5 ∣ 4 * 497 + 1) :
    ∃ i j m : ℕ, 497 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 471, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 43, by norm_num⟩
private theorem exists_498 (_h5 : ¬ 5 ∣ 4 * 498 + 1) :
    ∃ i j m : ℕ, 498 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 496, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 44, by norm_num⟩
private theorem exists_499 (_h5 : ¬ 5 ∣ 4 * 499 + 1) :
    ∃ i j m : ℕ, 499 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 497, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 42, by norm_num⟩
private theorem exists_500 (_h5 : ¬ 5 ∣ 4 * 500 + 1) :
    ∃ i j m : ℕ, 500 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 498, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 43, by norm_num⟩
private theorem exists_501 (_h5 : ¬ 5 ∣ 4 * 501 + 1) :
    ∃ i j m : ℕ, 501 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_502 (_h5 : ¬ 5 ∣ 4 * 502 + 1) :
    ∃ i j m : ℕ, 502 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 496, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 44, by norm_num⟩
private theorem exists_503 (_h5 : ¬ 5 ∣ 4 * 503 + 1) :
    ∃ i j m : ℕ, 503 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 501, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 41, by norm_num⟩
private theorem exists_504 (_h5 : ¬ 5 ∣ 4 * 504 + 1) :
    ∃ i j m : ℕ, 504 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 502, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 35, by norm_num⟩
private theorem exists_505 (_h5 : ¬ 5 ∣ 4 * 505 + 1) :
    ∃ i j m : ℕ, 505 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 499, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 34, by norm_num⟩
private theorem exists_506 (_h5 : ¬ 5 ∣ 4 * 506 + 1) :
    ∃ i j m : ℕ, 506 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_507 (_h5 : ¬ 5 ∣ 4 * 507 + 1) :
    ∃ i j m : ℕ, 507 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 501, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 41, by norm_num⟩
private theorem exists_508 (_h5 : ¬ 5 ∣ 4 * 508 + 1) :
    ∃ i j m : ℕ, 508 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 506, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 45, by norm_num⟩
private theorem exists_509 (_h5 : ¬ 5 ∣ 4 * 509 + 1) :
    ∃ i j m : ℕ, 509 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 507, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 45, by norm_num⟩
private theorem exists_510 (_h5 : ¬ 5 ∣ 4 * 510 + 1) :
    ∃ i j m : ℕ, 510 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 504, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 44, by norm_num⟩
private theorem exists_511 (_h5 : ¬ 5 ∣ 4 * 511 + 1) :
    ∃ i j m : ℕ, 511 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_512 (_h5 : ¬ 5 ∣ 4 * 512 + 1) :
    ∃ i j m : ℕ, 512 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 510, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 45, by norm_num⟩
private theorem exists_513 (_h5 : ¬ 5 ∣ 4 * 513 + 1) :
    ∃ i j m : ℕ, 513 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 511, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 43, by norm_num⟩
private theorem exists_514 (_h5 : ¬ 5 ∣ 4 * 514 + 1) :
    ∃ i j m : ℕ, 514 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 388, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 32, by norm_num⟩
private theorem exists_515 (_h5 : ¬ 5 ∣ 4 * 515 + 1) :
    ∃ i j m : ℕ, 515 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 513, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 42, by norm_num⟩
private theorem exists_516 (_h5 : ¬ 5 ∣ 4 * 516 + 1) :
    ∃ i j m : ℕ, 516 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_517 (_h5 : ¬ 5 ∣ 4 * 517 + 1) :
    ∃ i j m : ℕ, 517 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 515, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 45, by norm_num⟩
private theorem exists_518 (_h5 : ¬ 5 ∣ 4 * 518 + 1) :
    ∃ i j m : ℕ, 518 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 3, 388, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 32, by norm_num⟩
private theorem exists_519 (_h5 : ¬ 5 ∣ 4 * 519 + 1) :
    ∃ i j m : ℕ, 519 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 517, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 38, by norm_num⟩
private theorem exists_520 (_h5 : ¬ 5 ∣ 4 * 520 + 1) :
    ∃ i j m : ℕ, 520 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 514, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 44, by norm_num⟩
private theorem exists_521 (_h5 : ¬ 5 ∣ 4 * 521 + 1) :
    ∃ i j m : ℕ, 521 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_522 (_h5 : ¬ 5 ∣ 4 * 522 + 1) :
    ∃ i j m : ℕ, 522 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 520, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 41, by norm_num⟩
private theorem exists_523 (_h5 : ¬ 5 ∣ 4 * 523 + 1) :
    ∃ i j m : ℕ, 523 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 517, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 38, by norm_num⟩
private theorem exists_524 (_h5 : ¬ 5 ∣ 4 * 524 + 1) :
    ∃ i j m : ℕ, 524 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 522, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 45, by norm_num⟩
private theorem exists_525 (_h5 : ¬ 5 ∣ 4 * 525 + 1) :
    ∃ i j m : ℕ, 525 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 499, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 34, by norm_num⟩
private theorem exists_526 (_h5 : ¬ 5 ∣ 4 * 526 + 1) :
    ∃ i j m : ℕ, 526 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_527 (_h5 : ¬ 5 ∣ 4 * 527 + 1) :
    ∃ i j m : ℕ, 527 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 501, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 41, by norm_num⟩
private theorem exists_528 (_h5 : ¬ 5 ∣ 4 * 528 + 1) :
    ∃ i j m : ℕ, 528 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 526, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 44, by norm_num⟩
private theorem exists_529 (_h5 : ¬ 5 ∣ 4 * 529 + 1) :
    ∃ i j m : ℕ, 529 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 403, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 38, by norm_num⟩
private theorem exists_530 (_h5 : ¬ 5 ∣ 4 * 530 + 1) :
    ∃ i j m : ℕ, 530 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 528, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 33, by norm_num⟩
private theorem exists_531 (_h5 : ¬ 5 ∣ 4 * 531 + 1) :
    ∃ i j m : ℕ, 531 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_532 (_h5 : ¬ 5 ∣ 4 * 532 + 1) :
    ∃ i j m : ℕ, 532 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 526, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 44, by norm_num⟩
private theorem exists_533 (_h5 : ¬ 5 ∣ 4 * 533 + 1) :
    ∃ i j m : ℕ, 533 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 531, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 46, by norm_num⟩
private theorem exists_534 (_h5 : ¬ 5 ∣ 4 * 534 + 1) :
    ∃ i j m : ℕ, 534 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 532, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 40, by norm_num⟩
private theorem exists_535 (_h5 : ¬ 5 ∣ 4 * 535 + 1) :
    ∃ i j m : ℕ, 535 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 529, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 46, by norm_num⟩
private theorem exists_536 (_h5 : ¬ 5 ∣ 4 * 536 + 1) :
    ∃ i j m : ℕ, 536 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_537 (_h5 : ¬ 5 ∣ 4 * 537 + 1) :
    ∃ i j m : ℕ, 537 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 535, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 46, by norm_num⟩
private theorem exists_538 (_h5 : ¬ 5 ∣ 4 * 538 + 1) :
    ∃ i j m : ℕ, 538 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 532, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 40, by norm_num⟩
private theorem exists_539 (_h5 : ¬ 5 ∣ 4 * 539 + 1) :
    ∃ i j m : ℕ, 539 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 513, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 42, by norm_num⟩
private theorem exists_540 (_h5 : ¬ 5 ∣ 4 * 540 + 1) :
    ∃ i j m : ℕ, 540 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 538, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 37, by norm_num⟩
private theorem exists_541 (_h5 : ¬ 5 ∣ 4 * 541 + 1) :
    ∃ i j m : ℕ, 541 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_542 (_h5 : ¬ 5 ∣ 4 * 542 + 1) :
    ∃ i j m : ℕ, 542 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 540, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 44, by norm_num⟩
private theorem exists_543 (_h5 : ¬ 5 ∣ 4 * 543 + 1) :
    ∃ i j m : ℕ, 543 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 541, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 46, by norm_num⟩
private theorem exists_544 (_h5 : ¬ 5 ∣ 4 * 544 + 1) :
    ∃ i j m : ℕ, 544 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 542, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 45, by norm_num⟩
private theorem exists_545 (_h5 : ¬ 5 ∣ 4 * 545 + 1) :
    ∃ i j m : ℕ, 545 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 543, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 43, by norm_num⟩
private theorem exists_546 (_h5 : ¬ 5 ∣ 4 * 546 + 1) :
    ∃ i j m : ℕ, 546 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_547 (_h5 : ¬ 5 ∣ 4 * 547 + 1) :
    ∃ i j m : ℕ, 547 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 541, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 46, by norm_num⟩
private theorem exists_548 (_h5 : ¬ 5 ∣ 4 * 548 + 1) :
    ∃ i j m : ℕ, 548 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 542, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 45, by norm_num⟩
private theorem exists_549 (_h5 : ¬ 5 ∣ 4 * 549 + 1) :
    ∃ i j m : ℕ, 549 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 543, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 43, by norm_num⟩
private theorem exists_550 (_h5 : ¬ 5 ∣ 4 * 550 + 1) :
    ∃ i j m : ℕ, 550 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 524, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 39, by norm_num⟩
private theorem exists_551 (_h5 : ¬ 5 ∣ 4 * 551 + 1) :
    ∃ i j m : ℕ, 551 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_552 (_h5 : ¬ 5 ∣ 4 * 552 + 1) :
    ∃ i j m : ℕ, 552 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 526, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 44, by norm_num⟩
private theorem exists_553 (_h5 : ¬ 5 ∣ 4 * 553 + 1) :
    ∃ i j m : ℕ, 553 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 551, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 42, by norm_num⟩
private theorem exists_554 (_h5 : ¬ 5 ∣ 4 * 554 + 1) :
    ∃ i j m : ℕ, 554 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 552, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 47, by norm_num⟩
private theorem exists_555 (_h5 : ¬ 5 ∣ 4 * 555 + 1) :
    ∃ i j m : ℕ, 555 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 553, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 47, by norm_num⟩
private theorem exists_556 (_h5 : ¬ 5 ∣ 4 * 556 + 1) :
    ∃ i j m : ℕ, 556 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_557 (_h5 : ¬ 5 ∣ 4 * 557 + 1) :
    ∃ i j m : ℕ, 557 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 555, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 45, by norm_num⟩
private theorem exists_558 (_h5 : ¬ 5 ∣ 4 * 558 + 1) :
    ∃ i j m : ℕ, 558 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 556, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 47, by norm_num⟩
private theorem exists_559 (_h5 : ¬ 5 ∣ 4 * 559 + 1) :
    ∃ i j m : ℕ, 559 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 553, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 47, by norm_num⟩
private theorem exists_560 (_h5 : ¬ 5 ∣ 4 * 560 + 1) :
    ∃ i j m : ℕ, 560 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 534, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 36, by norm_num⟩
private theorem exists_561 (_h5 : ¬ 5 ∣ 4 * 561 + 1) :
    ∃ i j m : ℕ, 561 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_562 (_h5 : ¬ 5 ∣ 4 * 562 + 1) :
    ∃ i j m : ℕ, 562 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 556, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 47, by norm_num⟩
private theorem exists_563 (_h5 : ¬ 5 ∣ 4 * 563 + 1) :
    ∃ i j m : ℕ, 563 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 561, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 47, by norm_num⟩
private theorem exists_564 (_h5 : ¬ 5 ∣ 4 * 564 + 1) :
    ∃ i j m : ℕ, 564 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 562, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 43, by norm_num⟩
private theorem exists_565 (_h5 : ¬ 5 ∣ 4 * 565 + 1) :
    ∃ i j m : ℕ, 565 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 559, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 46, by norm_num⟩
private theorem exists_566 (_h5 : ¬ 5 ∣ 4 * 566 + 1) :
    ∃ i j m : ℕ, 566 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_567 (_h5 : ¬ 5 ∣ 4 * 567 + 1) :
    ∃ i j m : ℕ, 567 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 561, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 47, by norm_num⟩
private theorem exists_568 (_h5 : ¬ 5 ∣ 4 * 568 + 1) :
    ∃ i j m : ℕ, 568 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 562, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 43, by norm_num⟩
private theorem exists_569 (_h5 : ¬ 5 ∣ 4 * 569 + 1) :
    ∃ i j m : ℕ, 569 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 567, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 37, by norm_num⟩
private theorem exists_570 (_h5 : ¬ 5 ∣ 4 * 570 + 1) :
    ∃ i j m : ℕ, 570 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 568, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 47, by norm_num⟩
private theorem exists_571 (_h5 : ¬ 5 ∣ 4 * 571 + 1) :
    ∃ i j m : ℕ, 571 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_572 (_h5 : ¬ 5 ∣ 4 * 572 + 1) :
    ∃ i j m : ℕ, 572 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 570, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 45, by norm_num⟩
private theorem exists_573 (_h5 : ¬ 5 ∣ 4 * 573 + 1) :
    ∃ i j m : ℕ, 573 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 571, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 46, by norm_num⟩
private theorem exists_574 (_h5 : ¬ 5 ∣ 4 * 574 + 1) :
    ∃ i j m : ℕ, 574 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 568, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 47, by norm_num⟩
private theorem exists_575 (_h5 : ¬ 5 ∣ 4 * 575 + 1) :
    ∃ i j m : ℕ, 575 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 573, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 42, by norm_num⟩
private theorem exists_576 (_h5 : ¬ 5 ∣ 4 * 576 + 1) :
    ∃ i j m : ℕ, 576 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_577 (_h5 : ¬ 5 ∣ 4 * 577 + 1) :
    ∃ i j m : ℕ, 577 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 571, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 46, by norm_num⟩
private theorem exists_578 (_h5 : ¬ 5 ∣ 4 * 578 + 1) :
    ∃ i j m : ℕ, 578 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 576, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 48, by norm_num⟩
private theorem exists_579 (_h5 : ¬ 5 ∣ 4 * 579 + 1) :
    ∃ i j m : ℕ, 579 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 577, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 47, by norm_num⟩
private theorem exists_580 (_h5 : ¬ 5 ∣ 4 * 580 + 1) :
    ∃ i j m : ℕ, 580 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 578, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 48, by norm_num⟩
private theorem exists_581 (_h5 : ¬ 5 ∣ 4 * 581 + 1) :
    ∃ i j m : ℕ, 581 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_582 (_h5 : ¬ 5 ∣ 4 * 582 + 1) :
    ∃ i j m : ℕ, 582 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 576, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 48, by norm_num⟩
private theorem exists_583 (_h5 : ¬ 5 ∣ 4 * 583 + 1) :
    ∃ i j m : ℕ, 583 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 577, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 47, by norm_num⟩
private theorem exists_584 (_h5 : ¬ 5 ∣ 4 * 584 + 1) :
    ∃ i j m : ℕ, 584 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 582, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 48, by norm_num⟩
private theorem exists_585 (_h5 : ¬ 5 ∣ 4 * 585 + 1) :
    ∃ i j m : ℕ, 585 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 583, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 43, by norm_num⟩
private theorem exists_586 (_h5 : ¬ 5 ∣ 4 * 586 + 1) :
    ∃ i j m : ℕ, 586 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_587 (_h5 : ¬ 5 ∣ 4 * 587 + 1) :
    ∃ i j m : ℕ, 587 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 585, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 46, by norm_num⟩
private theorem exists_588 (_h5 : ¬ 5 ∣ 4 * 588 + 1) :
    ∃ i j m : ℕ, 588 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 582, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 48, by norm_num⟩
private theorem exists_589 (_h5 : ¬ 5 ∣ 4 * 589 + 1) :
    ∃ i j m : ℕ, 589 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 587, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 45, by norm_num⟩
private theorem exists_590 (_h5 : ¬ 5 ∣ 4 * 590 + 1) :
    ∃ i j m : ℕ, 590 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 588, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 48, by norm_num⟩
private theorem exists_591 (_h5 : ¬ 5 ∣ 4 * 591 + 1) :
    ∃ i j m : ℕ, 591 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_592 (_h5 : ¬ 5 ∣ 4 * 592 + 1) :
    ∃ i j m : ℕ, 592 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 466, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 43, by norm_num⟩
private theorem exists_593 (_h5 : ¬ 5 ∣ 4 * 593 + 1) :
    ∃ i j m : ℕ, 593 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 587, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 45, by norm_num⟩
private theorem exists_594 (_h5 : ¬ 5 ∣ 4 * 594 + 1) :
    ∃ i j m : ℕ, 594 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 588, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 48, by norm_num⟩
private theorem exists_595 (_h5 : ¬ 5 ∣ 4 * 595 + 1) :
    ∃ i j m : ℕ, 595 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 589, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 41, by norm_num⟩
private theorem exists_596 (_h5 : ¬ 5 ∣ 4 * 596 + 1) :
    ∃ i j m : ℕ, 596 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_597 (_h5 : ¬ 5 ∣ 4 * 597 + 1) :
    ∃ i j m : ℕ, 597 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 595, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 35, by norm_num⟩
private theorem exists_598 (_h5 : ¬ 5 ∣ 4 * 598 + 1) :
    ∃ i j m : ℕ, 598 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 596, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 48, by norm_num⟩
private theorem exists_599 (_h5 : ¬ 5 ∣ 4 * 599 + 1) :
    ∃ i j m : ℕ, 599 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 597, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 42, by norm_num⟩
private theorem exists_600 (_h5 : ¬ 5 ∣ 4 * 600 + 1) :
    ∃ i j m : ℕ, 600 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 598, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 37, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop := ∀ n : ℕ, 600 < n → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1
