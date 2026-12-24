import OMAReductions.R_oeis_a154257_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a154257.R1.H2.R1.H2.R1.H2.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a154257_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 471 :=
  ⟨467, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_472 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 472 :=
  ⟨463, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_473 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 473 :=
  ⟨467, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_474 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 474 :=
  ⟨439, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_475 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 475 :=
  ⟨461, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_476 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 476 :=
  ⟨467, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_477 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 477 :=
  ⟨463, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_478 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 478 :=
  ⟨443, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_479 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 479 :=
  ⟨457, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_480 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 480 :=
  ⟨457, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_481 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 481 :=
  ⟨479, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_482 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 482 :=
  ⟨479, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_483 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 483 :=
  ⟨479, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_484 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 484 :=
  ⟨449, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_485 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 485 :=
  ⟨479, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_486 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 486 :=
  ⟨479, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_487 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 487 :=
  ⟨431, 2, 10, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_488 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 488 :=
  ⟨479, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_489 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 489 :=
  ⟨487, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_490 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 490 :=
  ⟨487, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_491 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 491 :=
  ⟨487, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_492 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 492 :=
  ⟨457, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_493 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 493 :=
  ⟨491, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_494 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 494 :=
  ⟨491, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_495 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 495 :=
  ⟨491, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_496 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 496 :=
  ⟨487, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_497 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 497 :=
  ⟨491, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_498 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 498 :=
  ⟨463, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_499 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 499 :=
  ⟨443, 2, 10, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_500 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 500 :=
  ⟨491, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_501 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 501 :=
  ⟨499, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_502 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 502 :=
  ⟨499, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_503 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 503 :=
  ⟨499, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_504 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 504 :=
  ⟨359, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_505 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 505 :=
  ⟨503, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_506 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 506 :=
  ⟨503, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_507 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 507 :=
  ⟨503, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_508 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 508 :=
  ⟨499, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_509 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 509 :=
  ⟨503, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_510 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 510 :=
  ⟨503, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_511 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 511 :=
  ⟨509, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_512 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 512 :=
  ⟨509, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_513 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 513 :=
  ⟨509, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_514 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 514 :=
  ⟨479, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_515 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 515 :=
  ⟨509, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_516 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 516 :=
  ⟨509, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_517 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 517 :=
  ⟨503, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_518 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 518 :=
  ⟨509, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_519 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 519 :=
  ⟨463, 2, 10, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_520 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 520 :=
  ⟨463, 3, 10, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_521 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 521 :=
  ⟨499, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_522 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 522 :=
  ⟨487, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_523 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 523 :=
  ⟨521, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_524 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 524 :=
  ⟨521, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_525 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 525 :=
  ⟨523, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_526 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 526 :=
  ⟨523, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_527 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 527 :=
  ⟨523, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_528 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 528 :=
  ⟨383, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_529 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 529 :=
  ⟨523, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_530 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 530 :=
  ⟨521, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_531 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 531 :=
  ⟨509, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_532 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 532 :=
  ⟨523, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_533 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 533 :=
  ⟨443, 2, 11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_534 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 534 :=
  ⟨499, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_535 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 535 :=
  ⟨521, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_536 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 536 :=
  ⟨521, 3, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_537 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 537 :=
  ⟨523, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_538 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 538 :=
  ⟨503, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_539 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 539 :=
  ⟨449, 2, 11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_540 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 540 :=
  ⟨449, 3, 11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_541 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 541 :=
  ⟨307, 2, 13, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_542 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 542 :=
  ⟨397, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_543 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 543 :=
  ⟨541, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_544 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 544 :=
  ⟨541, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_545 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 545 :=
  ⟨541, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_546 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 546 :=
  ⟨401, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_547 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 547 :=
  ⟨541, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_548 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 548 :=
  ⟨541, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_549 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 549 :=
  ⟨547, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_550 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 550 :=
  ⟨547, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_551 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 551 :=
  ⟨547, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_552 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 552 :=
  ⟨547, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_553 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 553 :=
  ⟨547, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_554 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 554 :=
  ⟨409, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_555 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 555 :=
  ⟨541, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_556 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 556 :=
  ⟨547, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_557 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 557 :=
  ⟨467, 2, 11, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_558 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 558 :=
  ⟨523, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_559 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 559 :=
  ⟨557, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_560 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 560 :=
  ⟨557, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_561 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 561 :=
  ⟨557, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_562 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 562 :=
  ⟨557, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_563 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 563 :=
  ⟨557, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_564 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 564 :=
  ⟨419, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_565 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 565 :=
  ⟨563, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_566 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 566 :=
  ⟨563, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_567 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 567 :=
  ⟨563, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_568 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 568 :=
  ⟨563, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_569 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 569 :=
  ⟨563, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_570 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 570 :=
  ⟨563, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_571 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 571 :=
  ⟨569, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_572 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 572 :=
  ⟨569, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_573 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 573 :=
  ⟨571, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_574 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 574 :=
  ⟨571, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_575 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 575 :=
  ⟨571, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_576 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 576 :=
  ⟨541, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_577 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 577 :=
  ⟨571, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_578 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 578 :=
  ⟨569, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_579 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 579 :=
  ⟨577, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_580 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 580 :=
  ⟨577, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_581 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 581 :=
  ⟨577, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_582 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 582 :=
  ⟨547, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_583 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 583 :=
  ⟨577, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_584 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 584 :=
  ⟨439, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_585 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 585 :=
  ⟨571, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_586 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 586 :=
  ⟨577, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_587 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 587 :=
  ⟨353, 2, 13, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_588 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 588 :=
  ⟨443, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_589 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 589 :=
  ⟨587, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_590 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 590 :=
  ⟨587, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_591 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 591 :=
  ⟨587, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_592 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 592 :=
  ⟨557, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_593 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 593 :=
  ⟨587, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_594 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 594 :=
  ⟨449, 2, 12, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_595 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 595 :=
  ⟨593, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_596 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 596 :=
  ⟨593, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_597 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 597 :=
  ⟨593, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_598 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 598 :=
  ⟨563, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_599 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 599 :=
  ⟨593, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_600 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 600 :=
  ⟨593, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_601 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 601 :=
  ⟨599, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_602 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 602 :=
  ⟨599, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_603 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 603 :=
  ⟨601, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_604 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 604 :=
  ⟨601, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_605 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 605 :=
  ⟨601, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_606 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 606 :=
  ⟨571, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_607 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 607 :=
  ⟨601, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_608 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 608 :=
  ⟨599, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_609 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 609 :=
  ⟨607, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_610 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 610 :=
  ⟨607, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_611 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 611 :=
  ⟨607, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_612 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 612 :=
  ⟨577, 2, 9, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_613 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 613 :=
  ⟨607, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_614 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 614 :=
  ⟨3, 2, 15, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_615 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 615 :=
  ⟨613, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_616 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 616 :=
  ⟨613, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_617 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 617 :=
  ⟨613, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_618 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 618 :=
  ⟨7, 2, 15, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_619 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 619 :=
  ⟨617, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_620 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = 620 :=
  ⟨617, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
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
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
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
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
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
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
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
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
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
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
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
private theorem exists_block_591_610 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 610) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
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
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
private theorem exists_block_611_620 (n : ℕ) (hlo : 611 ≤ n) (hhi : n ≤ 620) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  interval_cases n
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620

private theorem exists_of_range (n : ℕ) (hn : 470 < n) (hN : n ≤ 620) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n := by
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h491)
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511)
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591)
  rcases Nat.lt_or_ge n 611 with h611 | h611
  · exact exists_block_591_610 n h591 (Nat.lt_succ_iff.mp h611)
  exact exists_block_611_620 n h611 hN

def H1 : Prop :=
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t = n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a154257_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h5
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h5
  · exact h1 n hn h

end OMA.R_oeis_a154257_R1_H2_R1_H2_R1_H2_R1
