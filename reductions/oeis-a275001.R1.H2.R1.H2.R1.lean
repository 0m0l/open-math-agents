import OMAReductions.R_oeis_a275001_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 451 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_452 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 452 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_453 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 453 :=
  ⟨5, by norm_num, ![3, 3, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_454 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 454 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_455 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 455 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_456 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 456 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_457 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 457 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_458 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 458 :=
  ⟨2, by norm_num, ![13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_459 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 459 :=
  ⟨3, by norm_num, ![7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_460 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 460 :=
  ⟨4, by norm_num, ![5, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_461 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 461 :=
  ⟨5, by norm_num, ![5, 5, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_462 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 462 :=
  ⟨3, by norm_num, ![2, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_463 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 463 :=
  ⟨4, by norm_num, ![2, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_464 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 464 :=
  ⟨5, by norm_num, ![2, 5, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_465 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 465 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_466 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 466 :=
  ⟨4, by norm_num, ![2, 2, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_467 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 467 :=
  ⟨3, by norm_num, ![3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_468 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 468 :=
  ⟨4, by norm_num, ![3, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_469 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 469 :=
  ⟨5, by norm_num, ![3, 5, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_470 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 470 :=
  ⟨5, by norm_num, ![2, 2, 2, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_471 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 471 :=
  ⟨4, by norm_num, ![2, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_472 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 472 :=
  ⟨5, by norm_num, ![2, 3, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_473 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 473 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_474 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 474 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_475 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 475 :=
  ⟨5, by norm_num, ![2, 2, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_476 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 476 :=
  ⟨4, by norm_num, ![3, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_477 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 477 :=
  ⟨5, by norm_num, ![3, 3, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_478 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 478 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_479 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 479 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_480 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 480 :=
  ⟨5, by norm_num, ![2, 3, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_481 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 481 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_482 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 482 :=
  ⟨2, by norm_num, ![11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_483 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 483 :=
  ⟨3, by norm_num, ![5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_484 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 484 :=
  ⟨4, by norm_num, ![5, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_485 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 485 :=
  ⟨5, by norm_num, ![3, 3, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_486 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 486 :=
  ⟨3, by norm_num, ![2, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_487 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 487 :=
  ⟨4, by norm_num, ![2, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_488 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 488 :=
  ⟨5, by norm_num, ![2, 5, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_489 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 489 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_490 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 490 :=
  ⟨4, by norm_num, ![2, 2, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_491 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 491 :=
  ⟨3, by norm_num, ![3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_492 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 492 :=
  ⟨4, by norm_num, ![3, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_493 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 493 :=
  ⟨5, by norm_num, ![3, 5, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_494 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 494 :=
  ⟨5, by norm_num, ![2, 2, 2, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_495 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 495 :=
  ⟨4, by norm_num, ![2, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_496 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 496 :=
  ⟨5, by norm_num, ![2, 3, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_497 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 497 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_498 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 498 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_499 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 499 :=
  ⟨5, by norm_num, ![2, 2, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_500 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 500 :=
  ⟨4, by norm_num, ![3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_501 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 501 :=
  ⟨5, by norm_num, ![3, 3, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_502 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 502 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_503 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 503 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_504 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 504 :=
  ⟨5, by norm_num, ![2, 3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_505 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 505 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_506 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 506 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_507 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 507 :=
  ⟨3, by norm_num, ![5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_508 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 508 :=
  ⟨4, by norm_num, ![5, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_509 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 509 :=
  ⟨5, by norm_num, ![3, 3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_510 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 510 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_511 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 511 :=
  ⟨4, by norm_num, ![2, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_512 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 512 :=
  ⟨5, by norm_num, ![2, 5, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_513 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 513 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_514 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 514 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_515 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 515 :=
  ⟨5, by norm_num, ![2, 2, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_516 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 516 :=
  ⟨4, by norm_num, ![3, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_517 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 517 :=
  ⟨5, by norm_num, ![3, 5, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_518 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 518 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_519 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 519 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_520 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 520 :=
  ⟨5, by norm_num, ![2, 3, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_521 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 521 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_522 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 522 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_523 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 523 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_524 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 524 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_525 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 525 :=
  ⟨5, by norm_num, ![3, 3, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_526 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 526 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 13, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_527 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 527 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_528 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 528 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_529 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 529 :=
  ⟨1, by norm_num, ![23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_530 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 530 :=
  ⟨2, by norm_num, ![13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_531 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 531 :=
  ⟨3, by norm_num, ![7, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_532 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 532 :=
  ⟨4, by norm_num, ![5, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_533 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 533 :=
  ⟨2, by norm_num, ![2, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_534 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 534 :=
  ⟨3, by norm_num, ![2, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_535 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 535 :=
  ⟨4, by norm_num, ![2, 7, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_536 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 536 :=
  ⟨5, by norm_num, ![2, 5, 5, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_537 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 537 :=
  ⟨3, by norm_num, ![2, 2, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_538 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 538 :=
  ⟨2, by norm_num, ![3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_539 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 539 :=
  ⟨3, by norm_num, ![3, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_540 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 540 :=
  ⟨4, by norm_num, ![3, 7, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_541 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 541 :=
  ⟨4, by norm_num, ![2, 2, 2, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_542 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 542 :=
  ⟨3, by norm_num, ![2, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_543 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 543 :=
  ⟨4, by norm_num, ![2, 3, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_544 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 544 :=
  ⟨5, by norm_num, ![2, 3, 7, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_545 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 545 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_546 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 546 :=
  ⟨4, by norm_num, ![2, 2, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_547 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 547 :=
  ⟨3, by norm_num, ![3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_548 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 548 :=
  ⟨4, by norm_num, ![3, 3, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_549 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 549 :=
  ⟨5, by norm_num, ![3, 3, 7, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_550 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 550 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_551 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 551 :=
  ⟨4, by norm_num, ![2, 3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_552 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 552 :=
  ⟨5, by norm_num, ![2, 3, 3, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_553 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 553 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 11, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_554 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 554 :=
  ⟨2, by norm_num, ![5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_555 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 555 :=
  ⟨3, by norm_num, ![5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_556 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 556 :=
  ⟨4, by norm_num, ![3, 3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_557 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 557 :=
  ⟨5, by norm_num, ![3, 3, 3, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_558 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 558 :=
  ⟨3, by norm_num, ![2, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_559 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 559 :=
  ⟨4, by norm_num, ![2, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_560 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 560 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_561 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 561 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_562 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 562 :=
  ⟨4, by norm_num, ![2, 2, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_563 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 563 :=
  ⟨3, by norm_num, ![3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_564 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 564 :=
  ⟨4, by norm_num, ![3, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_565 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 565 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_566 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 566 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_567 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 567 :=
  ⟨4, by norm_num, ![2, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_568 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 568 :=
  ⟨5, by norm_num, ![2, 3, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_569 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 569 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_570 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 570 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_571 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 571 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_572 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 572 :=
  ⟨4, by norm_num, ![3, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_573 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 573 :=
  ⟨5, by norm_num, ![3, 3, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_574 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 574 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 3, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_575 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 575 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_576 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 576 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_577 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 577 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_578 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 578 :=
  ⟨2, by norm_num, ![7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_579 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 579 :=
  ⟨3, by norm_num, ![5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_580 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 580 :=
  ⟨4, by norm_num, ![5, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_581 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 581 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_582 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 582 :=
  ⟨3, by norm_num, ![2, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_583 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 583 :=
  ⟨4, by norm_num, ![2, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_584 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 584 :=
  ⟨5, by norm_num, ![2, 5, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_585 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 585 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_586 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 586 :=
  ⟨4, by norm_num, ![2, 2, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_587 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 587 :=
  ⟨3, by norm_num, ![3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_588 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 588 :=
  ⟨4, by norm_num, ![3, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_589 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 589 :=
  ⟨5, by norm_num, ![3, 5, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_590 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 590 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_591 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 591 :=
  ⟨4, by norm_num, ![2, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_592 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 592 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_593 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 593 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_594 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 594 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_595 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 595 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_596 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 596 :=
  ⟨4, by norm_num, ![3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_597 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 597 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_598 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 598 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_599 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 599 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_600 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 600 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 600 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1
