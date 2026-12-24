import OMAReductions.R_oeis_a154258_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a154258.R1.H2.R1.H2.R1.H2.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a154258_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 471 :=
  ⟨461, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_472 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 472 :=
  ⟨467, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_473 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 473 :=
  ⟨463, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_474 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 474 :=
  ⟨409, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_475 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 475 :=
  ⟨449, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_476 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 476 :=
  ⟨449, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_477 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 477 :=
  ⟨467, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_478 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 478 :=
  ⟨467, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_479 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 479 :=
  ⟨37, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_480 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 480 :=
  ⟨37, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_481 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 481 :=
  ⟨479, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_482 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 482 :=
  ⟨479, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_483 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 483 :=
  ⟨457, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_484 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 484 :=
  ⟨479, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_485 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 485 :=
  ⟨43, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_486 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 486 :=
  ⟨421, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_487 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 487 :=
  ⟨461, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_488 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 488 :=
  ⟨461, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_489 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 489 :=
  ⟨487, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_490 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 490 :=
  ⟨487, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_491 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 491 :=
  ⟨487, 4, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_492 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 492 :=
  ⟨487, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_493 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 493 :=
  ⟨491, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_494 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 494 :=
  ⟨491, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_495 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 495 :=
  ⟨53, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_496 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 496 :=
  ⟨491, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_497 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 497 :=
  ⟨487, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_498 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 498 :=
  ⟨433, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_499 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 499 :=
  ⟨487, 4, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_500 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 500 :=
  ⟨433, 4, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_501 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 501 :=
  ⟨499, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_502 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 502 :=
  ⟨499, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_503 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 503 :=
  ⟨61, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_504 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 504 :=
  ⟨499, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_505 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 505 :=
  ⟨503, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_506 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 506 :=
  ⟨503, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_507 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 507 :=
  ⟨337, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_508 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 508 :=
  ⟨503, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_509 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 509 :=
  ⟨499, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_510 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 510 :=
  ⟨499, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_511 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 511 :=
  ⟨509, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_512 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 512 :=
  ⟨509, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_513 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 513 :=
  ⟨503, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_514 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 514 :=
  ⟨509, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_515 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 515 :=
  ⟨73, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_516 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 516 :=
  ⟨73, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_517 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 517 :=
  ⟨491, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_518 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 518 :=
  ⟨491, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_519 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 519 :=
  ⟨509, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_520 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 520 :=
  ⟨509, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_521 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 521 :=
  ⟨79, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_522 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 522 :=
  ⟨457, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_523 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 523 :=
  ⟨521, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_524 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 524 :=
  ⟨521, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_525 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 525 :=
  ⟨523, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_526 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 526 :=
  ⟨521, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_527 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 527 :=
  ⟨523, 4, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_528 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 528 :=
  ⟨523, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_529 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 529 :=
  ⟨503, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_530 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 530 :=
  ⟨503, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_531 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 531 :=
  ⟨521, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_532 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 532 :=
  ⟨467, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_533 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 533 :=
  ⟨523, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_534 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 534 :=
  ⟨523, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_535 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 535 :=
  ⟨509, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_536 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 536 :=
  ⟨509, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_537 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 537 :=
  ⟨367, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_538 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 538 :=
  ⟨367, 3, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_539 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 539 :=
  ⟨97, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_540 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 540 :=
  ⟨97, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_541 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 541 :=
  ⟨97, 4, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_542 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 542 :=
  ⟨509, 6, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_543 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 543 :=
  ⟨541, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_544 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 544 :=
  ⟨479, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_545 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 545 :=
  ⟨103, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_546 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 546 :=
  ⟨541, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_547 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 547 :=
  ⟨521, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_548 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 548 :=
  ⟨521, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_549 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 549 :=
  ⟨547, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_550 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 550 :=
  ⟨547, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_551 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 551 :=
  ⟨541, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_552 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 552 :=
  ⟨547, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_553 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 553 :=
  ⟨383, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_554 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 554 :=
  ⟨383, 3, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_555 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 555 :=
  ⟨113, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_556 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 556 :=
  ⟨491, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_557 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 557 :=
  ⟨547, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_558 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 558 :=
  ⟨547, 3, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_559 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 559 :=
  ⟨557, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_560 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 560 :=
  ⟨557, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_561 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 561 :=
  ⟨557, 4, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_562 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 562 :=
  ⟨557, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_563 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 563 :=
  ⟨557, 5, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_564 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 564 :=
  ⟨499, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_565 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 565 :=
  ⟨563, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_566 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 566 :=
  ⟨563, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_567 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 567 :=
  ⟨557, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_568 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 568 :=
  ⟨563, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_569 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 569 :=
  ⟨127, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_570 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 570 :=
  ⟨127, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_571 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 571 :=
  ⟨569, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_572 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 572 :=
  ⟨569, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_573 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 573 :=
  ⟨571, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_574 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 574 :=
  ⟨569, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_575 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 575 :=
  ⟨571, 4, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_576 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 576 :=
  ⟨571, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_577 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 577 :=
  ⟨571, 5, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_578 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 578 :=
  ⟨571, 4, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_579 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 579 :=
  ⟨577, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_580 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 580 :=
  ⟨577, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_581 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 581 :=
  ⟨571, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_582 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 582 :=
  ⟨577, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_583 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 583 :=
  ⟨557, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_584 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 584 :=
  ⟨557, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_585 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 585 :=
  ⟨557, 4, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_586 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 586 :=
  ⟨521, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_587 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 587 :=
  ⟨577, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_588 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 588 :=
  ⟨523, 2, 6, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_589 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 589 :=
  ⟨587, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_590 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 590 :=
  ⟨587, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_591 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 591 :=
  ⟨421, 2, 7, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_592 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 592 :=
  ⟨587, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_593 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 593 :=
  ⟨151, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_594 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 594 :=
  ⟨151, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_595 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 595 :=
  ⟨593, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_596 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 596 :=
  ⟨593, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_597 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 597 :=
  ⟨587, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_598 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 598 :=
  ⟨593, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_599 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 599 :=
  ⟨157, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_600 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 600 :=
  ⟨157, 3, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_601 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 601 :=
  ⟨599, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_602 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 602 :=
  ⟨599, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_603 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 603 :=
  ⟨601, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_604 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 604 :=
  ⟨599, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_605 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 605 :=
  ⟨163, 2, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_606 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 606 :=
  ⟨601, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_607 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 607 :=
  ⟨163, 4, 8, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_608 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 608 :=
  ⟨601, 4, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_609 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 609 :=
  ⟨607, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_610 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 610 :=
  ⟨607, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_611 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 611 :=
  ⟨601, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_612 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 612 :=
  ⟨607, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_613 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 613 :=
  ⟨587, 2, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_614 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 614 :=
  ⟨587, 3, 5, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_615 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 615 :=
  ⟨613, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_616 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 616 :=
  ⟨613, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_617 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 617 :=
  ⟨607, 2, 4, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_618 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 618 :=
  ⟨613, 2, 3, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_619 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 619 :=
  ⟨617, 2, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_620 : ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = 620 :=
  ⟨617, 3, 2, by norm_num, by decide, by decide, by decide, by decide, by decide⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n := by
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
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ p + Nat.fib s + Nat.fib t ^ 2 = n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a154258_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h5
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h5
  · exact h1 n hn h

end OMA.R_oeis_a154258_R1_H2_R1_H2_R1_H2_R1
