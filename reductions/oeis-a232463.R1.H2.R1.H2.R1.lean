import OMAReductions.R_oeis_a232463_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232463.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a232463_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 451 ∧ q ≤ 451 ∧
      451 + Nat.primeCounting q = p + q :=
  ⟨449, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_452 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 452 ∧ q ≤ 452 ∧
      452 + Nat.primeCounting q = p + q :=
  ⟨449, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_453 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 453 ∧ q ≤ 453 ∧
      453 + Nat.primeCounting q = p + q :=
  ⟨443, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_454 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 454 ∧ q ≤ 454 ∧
      454 + Nat.primeCounting q = p + q :=
  ⟨443, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_455 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 455 ∧ q ≤ 455 ∧
      455 + Nat.primeCounting q = p + q :=
  ⟨449, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_456 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 456 ∧ q ≤ 456 ∧
      456 + Nat.primeCounting q = p + q :=
  ⟨449, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_457 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 457 ∧ q ≤ 457 ∧
      457 + Nat.primeCounting q = p + q :=
  ⟨443, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_458 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 458 ∧ q ≤ 458 ∧
      458 + Nat.primeCounting q = p + q :=
  ⟨457, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_459 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 459 ∧ q ≤ 459 ∧
      459 + Nat.primeCounting q = p + q :=
  ⟨457, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_460 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 460 ∧ q ≤ 460 ∧
      460 + Nat.primeCounting q = p + q :=
  ⟨457, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_461 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 461 ∧ q ≤ 461 ∧
      461 + Nat.primeCounting q = p + q :=
  ⟨433, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_462 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 462 ∧ q ≤ 462 ∧
      462 + Nat.primeCounting q = p + q :=
  ⟨461, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_463 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 463 ∧ q ≤ 463 ∧
      463 + Nat.primeCounting q = p + q :=
  ⟨461, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_464 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 464 ∧ q ≤ 464 ∧
      464 + Nat.primeCounting q = p + q :=
  ⟨463, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_465 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 465 ∧ q ≤ 465 ∧
      465 + Nat.primeCounting q = p + q :=
  ⟨463, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_466 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 466 ∧ q ≤ 466 ∧
      466 + Nat.primeCounting q = p + q :=
  ⟨463, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_467 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 467 ∧ q ≤ 467 ∧
      467 + Nat.primeCounting q = p + q :=
  ⟨461, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_468 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 468 ∧ q ≤ 468 ∧
      468 + Nat.primeCounting q = p + q :=
  ⟨467, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_469 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 469 ∧ q ≤ 469 ∧
      469 + Nat.primeCounting q = p + q :=
  ⟨467, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_470 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 470 ∧ q ≤ 470 ∧
      470 + Nat.primeCounting q = p + q :=
  ⟨467, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_471 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 471 ∧ q ≤ 471 ∧
      471 + Nat.primeCounting q = p + q :=
  ⟨461, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_472 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 472 ∧ q ≤ 472 ∧
      472 + Nat.primeCounting q = p + q :=
  ⟨461, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_473 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 473 ∧ q ≤ 473 ∧
      473 + Nat.primeCounting q = p + q :=
  ⟨467, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_474 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 474 ∧ q ≤ 474 ∧
      474 + Nat.primeCounting q = p + q :=
  ⟨467, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_475 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 475 ∧ q ≤ 475 ∧
      475 + Nat.primeCounting q = p + q :=
  ⟨461, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_476 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 476 ∧ q ≤ 476 ∧
      476 + Nat.primeCounting q = p + q :=
  ⟨457, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_477 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 477 ∧ q ≤ 477 ∧
      477 + Nat.primeCounting q = p + q :=
  ⟨467, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_478 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 478 ∧ q ≤ 478 ∧
      478 + Nat.primeCounting q = p + q :=
  ⟨467, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_479 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 479 ∧ q ≤ 479 ∧
      479 + Nat.primeCounting q = p + q :=
  ⟨431, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_480 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 480 ∧ q ≤ 480 ∧
      480 + Nat.primeCounting q = p + q :=
  ⟨479, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_481 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 481 ∧ q ≤ 481 ∧
      481 + Nat.primeCounting q = p + q :=
  ⟨479, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_482 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 482 ∧ q ≤ 482 ∧
      482 + Nat.primeCounting q = p + q :=
  ⟨479, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_483 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 483 ∧ q ≤ 483 ∧
      483 + Nat.primeCounting q = p + q :=
  ⟨463, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_484 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 484 ∧ q ≤ 484 ∧
      484 + Nat.primeCounting q = p + q :=
  ⟨433, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_485 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 485 ∧ q ≤ 485 ∧
      485 + Nat.primeCounting q = p + q :=
  ⟨479, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_486 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 486 ∧ q ≤ 486 ∧
      486 + Nat.primeCounting q = p + q :=
  ⟨479, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_487 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 487 ∧ q ≤ 487 ∧
      487 + Nat.primeCounting q = p + q :=
  ⟨467, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_488 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 488 ∧ q ≤ 488 ∧
      488 + Nat.primeCounting q = p + q :=
  ⟨487, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_489 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 489 ∧ q ≤ 489 ∧
      489 + Nat.primeCounting q = p + q :=
  ⟨487, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_490 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 490 ∧ q ≤ 490 ∧
      490 + Nat.primeCounting q = p + q :=
  ⟨487, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_491 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 491 ∧ q ≤ 491 ∧
      491 + Nat.primeCounting q = p + q :=
  ⟨463, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_492 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 492 ∧ q ≤ 492 ∧
      492 + Nat.primeCounting q = p + q :=
  ⟨491, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_493 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 493 ∧ q ≤ 493 ∧
      493 + Nat.primeCounting q = p + q :=
  ⟨491, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_494 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 494 ∧ q ≤ 494 ∧
      494 + Nat.primeCounting q = p + q :=
  ⟨491, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_495 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 495 ∧ q ≤ 495 ∧
      495 + Nat.primeCounting q = p + q :=
  ⟨467, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_496 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 496 ∧ q ≤ 496 ∧
      496 + Nat.primeCounting q = p + q :=
  ⟨467, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_497 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 497 ∧ q ≤ 497 ∧
      497 + Nat.primeCounting q = p + q :=
  ⟨491, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_498 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 498 ∧ q ≤ 498 ∧
      498 + Nat.primeCounting q = p + q :=
  ⟨491, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_499 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 499 ∧ q ≤ 499 ∧
      499 + Nat.primeCounting q = p + q :=
  ⟨479, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_500 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 500 ∧ q ≤ 500 ∧
      500 + Nat.primeCounting q = p + q :=
  ⟨499, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_501 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 501 ∧ q ≤ 501 ∧
      501 + Nat.primeCounting q = p + q :=
  ⟨499, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_502 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 502 ∧ q ≤ 502 ∧
      502 + Nat.primeCounting q = p + q :=
  ⟨499, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_503 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 503 ∧ q ≤ 503 ∧
      503 + Nat.primeCounting q = p + q :=
  ⟨461, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_504 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 504 ∧ q ≤ 504 ∧
      504 + Nat.primeCounting q = p + q :=
  ⟨503, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_505 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 505 ∧ q ≤ 505 ∧
      505 + Nat.primeCounting q = p + q :=
  ⟨503, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_506 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 506 ∧ q ≤ 506 ∧
      506 + Nat.primeCounting q = p + q :=
  ⟨503, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_507 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 507 ∧ q ≤ 507 ∧
      507 + Nat.primeCounting q = p + q :=
  ⟨487, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_508 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 508 ∧ q ≤ 508 ∧
      508 + Nat.primeCounting q = p + q :=
  ⟨479, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_509 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 509 ∧ q ≤ 509 ∧
      509 + Nat.primeCounting q = p + q :=
  ⟨503, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_510 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 510 ∧ q ≤ 510 ∧
      510 + Nat.primeCounting q = p + q :=
  ⟨509, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_511 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 511 ∧ q ≤ 511 ∧
      511 + Nat.primeCounting q = p + q :=
  ⟨509, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_512 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 512 ∧ q ≤ 512 ∧
      512 + Nat.primeCounting q = p + q :=
  ⟨509, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_513 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 513 ∧ q ≤ 513 ∧
      513 + Nat.primeCounting q = p + q :=
  ⟨503, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_514 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 514 ∧ q ≤ 514 ∧
      514 + Nat.primeCounting q = p + q :=
  ⟨503, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_515 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 515 ∧ q ≤ 515 ∧
      515 + Nat.primeCounting q = p + q :=
  ⟨509, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_516 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 516 ∧ q ≤ 516 ∧
      516 + Nat.primeCounting q = p + q :=
  ⟨509, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_517 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 517 ∧ q ≤ 517 ∧
      517 + Nat.primeCounting q = p + q :=
  ⟨503, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_518 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 518 ∧ q ≤ 518 ∧
      518 + Nat.primeCounting q = p + q :=
  ⟨499, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_519 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 519 ∧ q ≤ 519 ∧
      519 + Nat.primeCounting q = p + q :=
  ⟨509, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_520 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 520 ∧ q ≤ 520 ∧
      520 + Nat.primeCounting q = p + q :=
  ⟨509, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_521 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 521 ∧ q ≤ 521 ∧
      521 + Nat.primeCounting q = p + q :=
  ⟨479, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_522 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 522 ∧ q ≤ 522 ∧
      522 + Nat.primeCounting q = p + q :=
  ⟨521, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_523 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 523 ∧ q ≤ 523 ∧
      523 + Nat.primeCounting q = p + q :=
  ⟨521, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_524 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 524 ∧ q ≤ 524 ∧
      524 + Nat.primeCounting q = p + q :=
  ⟨523, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_525 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 525 ∧ q ≤ 525 ∧
      525 + Nat.primeCounting q = p + q :=
  ⟨523, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_526 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 526 ∧ q ≤ 526 ∧
      526 + Nat.primeCounting q = p + q :=
  ⟨523, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_527 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 527 ∧ q ≤ 527 ∧
      527 + Nat.primeCounting q = p + q :=
  ⟨521, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_528 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 528 ∧ q ≤ 528 ∧
      528 + Nat.primeCounting q = p + q :=
  ⟨521, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_529 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 529 ∧ q ≤ 529 ∧
      529 + Nat.primeCounting q = p + q :=
  ⟨523, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_530 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 530 ∧ q ≤ 530 ∧
      530 + Nat.primeCounting q = p + q :=
  ⟨523, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_531 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 531 ∧ q ≤ 531 ∧
      531 + Nat.primeCounting q = p + q :=
  ⟨521, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_532 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 532 ∧ q ≤ 532 ∧
      532 + Nat.primeCounting q = p + q :=
  ⟨521, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_533 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 533 ∧ q ≤ 533 ∧
      533 + Nat.primeCounting q = p + q :=
  ⟨523, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_534 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 534 ∧ q ≤ 534 ∧
      534 + Nat.primeCounting q = p + q :=
  ⟨523, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_535 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 535 ∧ q ≤ 535 ∧
      535 + Nat.primeCounting q = p + q :=
  ⟨521, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_536 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 536 ∧ q ≤ 536 ∧
      536 + Nat.primeCounting q = p + q :=
  ⟨499, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 53 = 16 by decide +kernel]⟩
private theorem exists_537 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 537 ∧ q ≤ 537 ∧
      537 + Nat.primeCounting q = p + q :=
  ⟨523, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_538 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 538 ∧ q ≤ 538 ∧
      538 + Nat.primeCounting q = p + q :=
  ⟨509, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_539 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 539 ∧ q ≤ 539 ∧
      539 + Nat.primeCounting q = p + q :=
  ⟨491, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_540 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 540 ∧ q ≤ 540 ∧
      540 + Nat.primeCounting q = p + q :=
  ⟨521, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_541 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 541 ∧ q ≤ 541 ∧
      541 + Nat.primeCounting q = p + q :=
  ⟨521, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_542 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 542 ∧ q ≤ 542 ∧
      542 + Nat.primeCounting q = p + q :=
  ⟨541, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_543 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 543 ∧ q ≤ 543 ∧
      543 + Nat.primeCounting q = p + q :=
  ⟨541, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_544 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 544 ∧ q ≤ 544 ∧
      544 + Nat.primeCounting q = p + q :=
  ⟨541, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_545 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 545 ∧ q ≤ 545 ∧
      545 + Nat.primeCounting q = p + q :=
  ⟨503, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_546 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 546 ∧ q ≤ 546 ∧
      546 + Nat.primeCounting q = p + q :=
  ⟨521, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_547 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 547 ∧ q ≤ 547 ∧
      547 + Nat.primeCounting q = p + q :=
  ⟨541, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_548 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 548 ∧ q ≤ 548 ∧
      548 + Nat.primeCounting q = p + q :=
  ⟨547, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_549 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 549 ∧ q ≤ 549 ∧
      549 + Nat.primeCounting q = p + q :=
  ⟨547, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_550 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 550 ∧ q ≤ 550 ∧
      550 + Nat.primeCounting q = p + q :=
  ⟨547, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_551 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 551 ∧ q ≤ 551 ∧
      551 + Nat.primeCounting q = p + q :=
  ⟨541, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_552 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 552 ∧ q ≤ 552 ∧
      552 + Nat.primeCounting q = p + q :=
  ⟨541, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_553 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 553 ∧ q ≤ 553 ∧
      553 + Nat.primeCounting q = p + q :=
  ⟨547, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_554 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 554 ∧ q ≤ 554 ∧
      554 + Nat.primeCounting q = p + q :=
  ⟨547, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_555 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 555 ∧ q ≤ 555 ∧
      555 + Nat.primeCounting q = p + q :=
  ⟨541, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_556 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 556 ∧ q ≤ 556 ∧
      556 + Nat.primeCounting q = p + q :=
  ⟨499, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_557 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 557 ∧ q ≤ 557 ∧
      557 + Nat.primeCounting q = p + q :=
  ⟨547, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_558 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 558 ∧ q ≤ 558 ∧
      558 + Nat.primeCounting q = p + q :=
  ⟨557, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_559 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 559 ∧ q ≤ 559 ∧
      559 + Nat.primeCounting q = p + q :=
  ⟨557, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_560 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 560 ∧ q ≤ 560 ∧
      560 + Nat.primeCounting q = p + q :=
  ⟨557, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_561 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 561 ∧ q ≤ 561 ∧
      561 + Nat.primeCounting q = p + q :=
  ⟨547, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_562 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 562 ∧ q ≤ 562 ∧
      562 + Nat.primeCounting q = p + q :=
  ⟨487, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 101 = 26 by decide +kernel]⟩
private theorem exists_563 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 563 ∧ q ≤ 563 ∧
      563 + Nat.primeCounting q = p + q :=
  ⟨557, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_564 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 564 ∧ q ≤ 564 ∧
      564 + Nat.primeCounting q = p + q :=
  ⟨563, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_565 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 565 ∧ q ≤ 565 ∧
      565 + Nat.primeCounting q = p + q :=
  ⟨563, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_566 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 566 ∧ q ≤ 566 ∧
      566 + Nat.primeCounting q = p + q :=
  ⟨563, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_567 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 567 ∧ q ≤ 567 ∧
      567 + Nat.primeCounting q = p + q :=
  ⟨557, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_568 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 568 ∧ q ≤ 568 ∧
      568 + Nat.primeCounting q = p + q :=
  ⟨557, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_569 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 569 ∧ q ≤ 569 ∧
      569 + Nat.primeCounting q = p + q :=
  ⟨563, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_570 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 570 ∧ q ≤ 570 ∧
      570 + Nat.primeCounting q = p + q :=
  ⟨569, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_571 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 571 ∧ q ≤ 571 ∧
      571 + Nat.primeCounting q = p + q :=
  ⟨569, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_572 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 572 ∧ q ≤ 572 ∧
      572 + Nat.primeCounting q = p + q :=
  ⟨571, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_573 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 573 ∧ q ≤ 573 ∧
      573 + Nat.primeCounting q = p + q :=
  ⟨571, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_574 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 574 ∧ q ≤ 574 ∧
      574 + Nat.primeCounting q = p + q :=
  ⟨571, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_575 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 575 ∧ q ≤ 575 ∧
      575 + Nat.primeCounting q = p + q :=
  ⟨569, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_576 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 576 ∧ q ≤ 576 ∧
      576 + Nat.primeCounting q = p + q :=
  ⟨569, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_577 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 577 ∧ q ≤ 577 ∧
      577 + Nat.primeCounting q = p + q :=
  ⟨571, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_578 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 578 ∧ q ≤ 578 ∧
      578 + Nat.primeCounting q = p + q :=
  ⟨577, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_579 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 579 ∧ q ≤ 579 ∧
      579 + Nat.primeCounting q = p + q :=
  ⟨577, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_580 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 580 ∧ q ≤ 580 ∧
      580 + Nat.primeCounting q = p + q :=
  ⟨577, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_581 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 581 ∧ q ≤ 581 ∧
      581 + Nat.primeCounting q = p + q :=
  ⟨571, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_582 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 582 ∧ q ≤ 582 ∧
      582 + Nat.primeCounting q = p + q :=
  ⟨571, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_583 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 583 ∧ q ≤ 583 ∧
      583 + Nat.primeCounting q = p + q :=
  ⟨577, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_584 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 584 ∧ q ≤ 584 ∧
      584 + Nat.primeCounting q = p + q :=
  ⟨577, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_585 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 585 ∧ q ≤ 585 ∧
      585 + Nat.primeCounting q = p + q :=
  ⟨571, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_586 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 586 ∧ q ≤ 586 ∧
      586 + Nat.primeCounting q = p + q :=
  ⟨557, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_587 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 587 ∧ q ≤ 587 ∧
      587 + Nat.primeCounting q = p + q :=
  ⟨577, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_588 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 588 ∧ q ≤ 588 ∧
      588 + Nat.primeCounting q = p + q :=
  ⟨587, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_589 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 589 ∧ q ≤ 589 ∧
      589 + Nat.primeCounting q = p + q :=
  ⟨587, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_590 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 590 ∧ q ≤ 590 ∧
      590 + Nat.primeCounting q = p + q :=
  ⟨587, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_591 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 591 ∧ q ≤ 591 ∧
      591 + Nat.primeCounting q = p + q :=
  ⟨577, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_592 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 592 ∧ q ≤ 592 ∧
      592 + Nat.primeCounting q = p + q :=
  ⟨563, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_593 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 593 ∧ q ≤ 593 ∧
      593 + Nat.primeCounting q = p + q :=
  ⟨587, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_594 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 594 ∧ q ≤ 594 ∧
      594 + Nat.primeCounting q = p + q :=
  ⟨593, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_595 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 595 ∧ q ≤ 595 ∧
      595 + Nat.primeCounting q = p + q :=
  ⟨593, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_596 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 596 ∧ q ≤ 596 ∧
      596 + Nat.primeCounting q = p + q :=
  ⟨593, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_597 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 597 ∧ q ≤ 597 ∧
      597 + Nat.primeCounting q = p + q :=
  ⟨587, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_598 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 598 ∧ q ≤ 598 ∧
      598 + Nat.primeCounting q = p + q :=
  ⟨587, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_599 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 599 ∧ q ≤ 599 ∧
      599 + Nat.primeCounting q = p + q :=
  ⟨593, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_600 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 600 ∧ q ≤ 600 ∧
      600 + Nat.primeCounting q = p + q :=
  ⟨599, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

def H2 : Prop := ∀ n : ℕ, 600 < n → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232463_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a232463_R1_H2_R1_H2_R1
