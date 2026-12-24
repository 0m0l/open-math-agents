import OMAReductions.R_oeis_a266231_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for the range 512 < n ≤ 800 of H1 of oeis-a266231.R1.H2.R1; cases excluded by a side hypothesis are discharged by contradiction.
  The leftover is the same statement for n > 800.
-/

namespace OMA.R_oeis_a266231_R1_H2_R1_H1_R1

private theorem exists_513 (hp1 : 513 % 2 = 0) (hp2 : 513 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 513)) (hp4 : (¬ ∃ t : ℕ, 513 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 513 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_514 (hp1 : 514 % 2 = 0) (hp2 : 514 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 514)) (hp4 : (¬ ∃ t : ℕ, 514 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 514 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨37, 15, 1, by decide, by decide, by decide⟩
private theorem exists_515 (hp1 : 515 % 2 = 0) (hp2 : 515 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 515)) (hp4 : (¬ ∃ t : ℕ, 515 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 515 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_516 (hp1 : 516 % 2 = 0) (hp2 : 516 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 516)) (hp4 : (¬ ∃ t : ℕ, 516 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 516 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨322, 64, 28, by decide, by decide, by decide⟩
private theorem exists_517 (hp1 : 517 % 2 = 0) (hp2 : 517 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 517)) (hp4 : (¬ ∃ t : ℕ, 517 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 517 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_518 (hp1 : 518 % 2 = 0) (hp2 : 518 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 518)) (hp4 : (¬ ∃ t : ℕ, 518 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 518 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨283, 47, 39, by decide, by decide, by decide⟩
private theorem exists_519 (hp1 : 519 % 2 = 0) (hp2 : 519 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 519)) (hp4 : (¬ ∃ t : ℕ, 519 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 519 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_520 (hp1 : 520 % 2 = 0) (hp2 : 520 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 520)) (hp4 : (¬ ∃ t : ℕ, 520 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 520 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨23, 3, 1, by decide, by decide, by decide⟩
private theorem exists_521 (hp1 : 521 % 2 = 0) (hp2 : 521 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 521)) (hp4 : (¬ ∃ t : ℕ, 521 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 521 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_522 (hp1 : 522 % 2 = 0) (hp2 : 522 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 522)) (hp4 : (¬ ∃ t : ℕ, 522 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 522 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨24, 6, 0, by decide, by decide, by decide⟩
private theorem exists_523 (hp1 : 523 % 2 = 0) (hp2 : 523 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 523)) (hp4 : (¬ ∃ t : ℕ, 523 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 523 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_524 (hp1 : 524 % 2 = 0) (hp2 : 524 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 524)) (hp4 : (¬ ∃ t : ℕ, 524 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 524 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 8, 2, by decide, by decide, by decide⟩
private theorem exists_525 (hp1 : 525 % 2 = 0) (hp2 : 525 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 525)) (hp4 : (¬ ∃ t : ℕ, 525 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 525 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_526 (hp1 : 526 % 2 = 0) (hp2 : 526 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 526)) (hp4 : (¬ ∃ t : ℕ, 526 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 526 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨799, 135, 15, by decide, by decide, by decide⟩
private theorem exists_527 (hp1 : 527 % 2 = 0) (hp2 : 527 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 527)) (hp4 : (¬ ∃ t : ℕ, 527 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 527 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_528 (hp1 : 528 % 2 = 0) (hp2 : 528 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 528)) (hp4 : (¬ ∃ t : ℕ, 528 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 528 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨40, 16, 2, by decide, by decide, by decide⟩
private theorem exists_529 (hp1 : 529 % 2 = 0) (hp2 : 529 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 529)) (hp4 : (¬ ∃ t : ℕ, 529 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 529 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_530 (hp1 : 530 % 2 = 0) (hp2 : 530 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 530)) (hp4 : (¬ ∃ t : ℕ, 530 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 530 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 10, 4, by decide, by decide, by decide⟩
private theorem exists_531 (hp1 : 531 % 2 = 0) (hp2 : 531 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 531)) (hp4 : (¬ ∃ t : ℕ, 531 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 531 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_532 (hp1 : 532 % 2 = 0) (hp2 : 532 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 532)) (hp4 : (¬ ∃ t : ℕ, 532 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 532 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨99, 23, 19, by decide, by decide, by decide⟩
private theorem exists_533 (hp1 : 533 % 2 = 0) (hp2 : 533 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 533)) (hp4 : (¬ ∃ t : ℕ, 533 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 533 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_534 (hp1 : 534 % 2 = 0) (hp2 : 534 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 534)) (hp4 : (¬ ∃ t : ℕ, 534 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 534 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 7, 1, by decide, by decide, by decide⟩
private theorem exists_535 (hp1 : 535 % 2 = 0) (hp2 : 535 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 535)) (hp4 : (¬ ∃ t : ℕ, 535 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 535 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_536 (hp1 : 536 % 2 = 0) (hp2 : 536 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 536)) (hp4 : (¬ ∃ t : ℕ, 536 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 536 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨40, 14, 6, by decide, by decide, by decide⟩
private theorem exists_537 (hp1 : 537 % 2 = 0) (hp2 : 537 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 537)) (hp4 : (¬ ∃ t : ℕ, 537 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 537 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_538 (hp1 : 538 % 2 = 0) (hp2 : 538 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 538)) (hp4 : (¬ ∃ t : ℕ, 538 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 538 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨113, 27, 19, by decide, by decide, by decide⟩
private theorem exists_539 (hp1 : 539 % 2 = 0) (hp2 : 539 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 539)) (hp4 : (¬ ∃ t : ℕ, 539 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 539 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_540 (hp1 : 540 % 2 = 0) (hp2 : 540 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 540)) (hp4 : (¬ ∃ t : ℕ, 540 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 540 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 9, 1, by decide, by decide, by decide⟩
private theorem exists_541 (hp1 : 541 % 2 = 0) (hp2 : 541 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 541)) (hp4 : (¬ ∃ t : ℕ, 541 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 541 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_542 (hp1 : 542 % 2 = 0) (hp2 : 542 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 542)) (hp4 : (¬ ∃ t : ℕ, 542 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 542 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨88, 26, 12, by decide, by decide, by decide⟩
private theorem exists_543 (hp1 : 543 % 2 = 0) (hp2 : 543 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 543)) (hp4 : (¬ ∃ t : ℕ, 543 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 543 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_544 (hp1 : 544 % 2 = 0) (hp2 : 544 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 544)) (hp4 : (¬ ∃ t : ℕ, 544 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 544 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨637, 75, 73, by decide, by decide, by decide⟩
private theorem exists_545 (hp1 : 545 % 2 = 0) (hp2 : 545 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 545)) (hp4 : (¬ ∃ t : ℕ, 545 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 545 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_546 (hp1 : 546 % 2 = 0) (hp2 : 546 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 546)) (hp4 : (¬ ∃ t : ℕ, 546 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 546 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨115, 31, 15, by decide, by decide, by decide⟩
private theorem exists_547 (hp1 : 547 % 2 = 0) (hp2 : 547 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 547)) (hp4 : (¬ ∃ t : ℕ, 547 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 547 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_548 (hp1 : 548 % 2 = 0) (hp2 : 548 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 548)) (hp4 : (¬ ∃ t : ℕ, 548 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 548 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨24, 4, 2, by decide, by decide, by decide⟩
private theorem exists_549 (hp1 : 549 % 2 = 0) (hp2 : 549 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 549)) (hp4 : (¬ ∃ t : ℕ, 549 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 549 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_550 (hp1 : 550 % 2 = 0) (hp2 : 550 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 550)) (hp4 : (¬ ∃ t : ℕ, 550 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 550 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 6, 4, by decide, by decide, by decide⟩
private theorem exists_551 (hp1 : 551 % 2 = 0) (hp2 : 551 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 551)) (hp4 : (¬ ∃ t : ℕ, 551 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 551 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_552 (hp1 : 552 % 2 = 0) (hp2 : 552 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 552)) (hp4 : (¬ ∃ t : ℕ, 552 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 552 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨124, 34, 14, by decide, by decide, by decide⟩
private theorem exists_553 (hp1 : 553 % 2 = 0) (hp2 : 553 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 553)) (hp4 : (¬ ∃ t : ℕ, 553 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 553 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_554 (hp1 : 554 % 2 = 0) (hp2 : 554 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 554)) (hp4 : (¬ ∃ t : ℕ, 554 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 554 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 11, 3, by decide, by decide, by decide⟩
private theorem exists_555 (hp1 : 555 % 2 = 0) (hp2 : 555 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 555)) (hp4 : (¬ ∃ t : ℕ, 555 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 555 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_556 (hp1 : 556 % 2 = 0) (hp2 : 556 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 556)) (hp4 : (¬ ∃ t : ℕ, 556 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 556 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 8, 6, by decide, by decide, by decide⟩
private theorem exists_557 (hp1 : 557 % 2 = 0) (hp2 : 557 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 557)) (hp4 : (¬ ∃ t : ℕ, 557 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 557 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_558 (hp1 : 558 % 2 = 0) (hp2 : 558 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 558)) (hp4 : (¬ ∃ t : ℕ, 558 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 558 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨49, 19, 3, by decide, by decide, by decide⟩
private theorem exists_559 (hp1 : 559 % 2 = 0) (hp2 : 559 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 559)) (hp4 : (¬ ∃ t : ℕ, 559 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 559 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_560 (hp1 : 560 % 2 = 0) (hp2 : 560 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 560)) (hp4 : (¬ ∃ t : ℕ, 560 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 560 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨24, 4, 0, by decide, by decide, by decide⟩
private theorem exists_561 (hp1 : 561 % 2 = 0) (hp2 : 561 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 561)) (hp4 : (¬ ∃ t : ℕ, 561 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 561 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_562 (hp1 : 562 % 2 = 0) (hp2 : 562 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 562)) (hp4 : (¬ ∃ t : ℕ, 562 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 562 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨74, 18, 16, by decide, by decide, by decide⟩
private theorem exists_563 (hp1 : 563 % 2 = 0) (hp2 : 563 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 563)) (hp4 : (¬ ∃ t : ℕ, 563 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 563 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_564 (hp1 : 564 % 2 = 0) (hp2 : 564 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 564)) (hp4 : (¬ ∃ t : ℕ, 564 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 564 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨67, 25, 1, by decide, by decide, by decide⟩
private theorem exists_565 (hp1 : 565 % 2 = 0) (hp2 : 565 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 565)) (hp4 : (¬ ∃ t : ℕ, 565 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 565 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_566 (hp1 : 566 % 2 = 0) (hp2 : 566 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 566)) (hp4 : (¬ ∃ t : ℕ, 566 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 566 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨36, 10, 8, by decide, by decide, by decide⟩
private theorem exists_567 (hp1 : 567 % 2 = 0) (hp2 : 567 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 567)) (hp4 : (¬ ∃ t : ℕ, 567 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 567 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_568 (hp1 : 568 % 2 = 0) (hp2 : 568 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 568)) (hp4 : (¬ ∃ t : ℕ, 568 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 568 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨36, 14, 2, by decide, by decide, by decide⟩
private theorem exists_569 (hp1 : 569 % 2 = 0) (hp2 : 569 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 569)) (hp4 : (¬ ∃ t : ℕ, 569 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 569 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_570 (hp1 : 570 % 2 = 0) (hp2 : 570 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 570)) (hp4 : (¬ ∃ t : ℕ, 570 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 570 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨1711, 157, 129, by decide, by decide, by decide⟩
private theorem exists_571 (hp1 : 571 % 2 = 0) (hp2 : 571 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 571)) (hp4 : (¬ ∃ t : ℕ, 571 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 571 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_572 (hp1 : 572 % 2 = 0) (hp2 : 572 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 572)) (hp4 : (¬ ∃ t : ℕ, 572 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 572 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨1202, 146, 78, by decide, by decide, by decide⟩
private theorem exists_573 (hp1 : 573 % 2 = 0) (hp2 : 573 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 573)) (hp4 : (¬ ∃ t : ℕ, 573 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 573 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_574 (hp1 : 574 % 2 = 0) (hp2 : 574 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 574)) (hp4 : (¬ ∃ t : ℕ, 574 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 574 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨24, 2, 0, by decide, by decide, by decide⟩
private theorem exists_575 (hp1 : 575 % 2 = 0) (hp2 : 575 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 575)) (hp4 : (¬ ∃ t : ℕ, 575 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 575 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_576 (hp1 : 576 % 2 = 0) (hp2 : 576 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 576)) (hp4 : (¬ ∃ t : ℕ, 576 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 576 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_577 (hp1 : 577 % 2 = 0) (hp2 : 577 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 577)) (hp4 : (¬ ∃ t : ℕ, 577 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 577 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_578 (hp1 : 578 % 2 = 0) (hp2 : 578 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 578)) (hp4 : (¬ ∃ t : ℕ, 578 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 578 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨44, 14, 8, by decide, by decide, by decide⟩
private theorem exists_579 (hp1 : 579 % 2 = 0) (hp2 : 579 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 579)) (hp4 : (¬ ∃ t : ℕ, 579 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 579 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_580 (hp1 : 580 % 2 = 0) (hp2 : 580 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 580)) (hp4 : (¬ ∃ t : ℕ, 580 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 580 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 12, 4, by decide, by decide, by decide⟩
private theorem exists_581 (hp1 : 581 % 2 = 0) (hp2 : 581 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 581)) (hp4 : (¬ ∃ t : ℕ, 581 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 581 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_582 (hp1 : 582 % 2 = 0) (hp2 : 582 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 582)) (hp4 : (¬ ∃ t : ℕ, 582 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 582 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨104, 34, 4, by decide, by decide, by decide⟩
private theorem exists_583 (hp1 : 583 % 2 = 0) (hp2 : 583 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 583)) (hp4 : (¬ ∃ t : ℕ, 583 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 583 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_584 (hp1 : 584 % 2 = 0) (hp2 : 584 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 584)) (hp4 : (¬ ∃ t : ℕ, 584 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 584 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨85, 29, 5, by decide, by decide, by decide⟩
private theorem exists_585 (hp1 : 585 % 2 = 0) (hp2 : 585 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 585)) (hp4 : (¬ ∃ t : ℕ, 585 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 585 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_586 (hp1 : 586 % 2 = 0) (hp2 : 586 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 586)) (hp4 : (¬ ∃ t : ℕ, 586 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 586 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨63, 17, 13, by decide, by decide, by decide⟩
private theorem exists_587 (hp1 : 587 % 2 = 0) (hp2 : 587 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 587)) (hp4 : (¬ ∃ t : ℕ, 587 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 587 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_588 (hp1 : 588 % 2 = 0) (hp2 : 588 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 588)) (hp4 : (¬ ∃ t : ℕ, 588 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 588 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨35, 13, 3, by decide, by decide, by decide⟩
private theorem exists_589 (hp1 : 589 % 2 = 0) (hp2 : 589 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 589)) (hp4 : (¬ ∃ t : ℕ, 589 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 589 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_590 (hp1 : 590 % 2 = 0) (hp2 : 590 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 590)) (hp4 : (¬ ∃ t : ℕ, 590 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 590 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 5, 1, by decide, by decide, by decide⟩
private theorem exists_591 (hp1 : 591 % 2 = 0) (hp2 : 591 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 591)) (hp4 : (¬ ∃ t : ℕ, 591 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 591 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_592 (hp1 : 592 % 2 = 0) (hp2 : 592 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 592)) (hp4 : (¬ ∃ t : ℕ, 592 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 592 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨32, 12, 0, by decide, by decide, by decide⟩
private theorem exists_593 (hp1 : 593 % 2 = 0) (hp2 : 593 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 593)) (hp4 : (¬ ∃ t : ℕ, 593 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 593 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_594 (hp1 : 594 % 2 = 0) (hp2 : 594 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 594)) (hp4 : (¬ ∃ t : ℕ, 594 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 594 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨54, 18, 8, by decide, by decide, by decide⟩
private theorem exists_595 (hp1 : 595 % 2 = 0) (hp2 : 595 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 595)) (hp4 : (¬ ∃ t : ℕ, 595 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 595 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_596 (hp1 : 596 % 2 = 0) (hp2 : 596 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 596)) (hp4 : (¬ ∃ t : ℕ, 596 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 596 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 7, 3, by decide, by decide, by decide⟩
private theorem exists_597 (hp1 : 597 % 2 = 0) (hp2 : 597 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 597)) (hp4 : (¬ ∃ t : ℕ, 597 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 597 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_598 (hp1 : 598 % 2 = 0) (hp2 : 598 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 598)) (hp4 : (¬ ∃ t : ℕ, 598 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 598 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 9, 3, by decide, by decide, by decide⟩
private theorem exists_599 (hp1 : 599 % 2 = 0) (hp2 : 599 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 599)) (hp4 : (¬ ∃ t : ℕ, 599 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 599 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_600 (hp1 : 600 % 2 = 0) (hp2 : 600 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 600)) (hp4 : (¬ ∃ t : ℕ, 600 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 600 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨140, 40, 10, by decide, by decide, by decide⟩
private theorem exists_601 (hp1 : 601 % 2 = 0) (hp2 : 601 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 601)) (hp4 : (¬ ∃ t : ℕ, 601 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 601 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_602 (hp1 : 602 % 2 = 0) (hp2 : 602 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 602)) (hp4 : (¬ ∃ t : ℕ, 602 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 602 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨67, 23, 7, by decide, by decide, by decide⟩
private theorem exists_603 (hp1 : 603 % 2 = 0) (hp2 : 603 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 603)) (hp4 : (¬ ∃ t : ℕ, 603 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 603 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_604 (hp1 : 604 % 2 = 0) (hp2 : 604 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 604)) (hp4 : (¬ ∃ t : ℕ, 604 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 604 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 6, 2, by decide, by decide, by decide⟩
private theorem exists_605 (hp1 : 605 % 2 = 0) (hp2 : 605 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 605)) (hp4 : (¬ ∃ t : ℕ, 605 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 605 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_606 (hp1 : 606 % 2 = 0) (hp2 : 606 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 606)) (hp4 : (¬ ∃ t : ℕ, 606 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 606 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨215, 49, 21, by decide, by decide, by decide⟩
private theorem exists_607 (hp1 : 607 % 2 = 0) (hp2 : 607 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 607)) (hp4 : (¬ ∃ t : ℕ, 607 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 607 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_608 (hp1 : 608 % 2 = 0) (hp2 : 608 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 608)) (hp4 : (¬ ∃ t : ℕ, 608 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 608 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨43, 17, 1, by decide, by decide, by decide⟩
private theorem exists_609 (hp1 : 609 % 2 = 0) (hp2 : 609 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 609)) (hp4 : (¬ ∃ t : ℕ, 609 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 609 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_610 (hp1 : 610 % 2 = 0) (hp2 : 610 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 610)) (hp4 : (¬ ∃ t : ℕ, 610 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 610 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 9, 5, by decide, by decide, by decide⟩
private theorem exists_611 (hp1 : 611 % 2 = 0) (hp2 : 611 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 611)) (hp4 : (¬ ∃ t : ℕ, 611 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 611 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_612 (hp1 : 612 % 2 = 0) (hp2 : 612 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 612)) (hp4 : (¬ ∃ t : ℕ, 612 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 612 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨58, 16, 12, by decide, by decide, by decide⟩
private theorem exists_613 (hp1 : 613 % 2 = 0) (hp2 : 613 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 613)) (hp4 : (¬ ∃ t : ℕ, 613 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 613 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_614 (hp1 : 614 % 2 = 0) (hp2 : 614 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 614)) (hp4 : (¬ ∃ t : ℕ, 614 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 614 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨100, 26, 16, by decide, by decide, by decide⟩
private theorem exists_615 (hp1 : 615 % 2 = 0) (hp2 : 615 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 615)) (hp4 : (¬ ∃ t : ℕ, 615 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 615 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_616 (hp1 : 616 % 2 = 0) (hp2 : 616 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 616)) (hp4 : (¬ ∃ t : ℕ, 616 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 616 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 3, 1, by decide, by decide, by decide⟩
private theorem exists_617 (hp1 : 617 % 2 = 0) (hp2 : 617 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 617)) (hp4 : (¬ ∃ t : ℕ, 617 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 617 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_618 (hp1 : 618 % 2 = 0) (hp2 : 618 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 618)) (hp4 : (¬ ∃ t : ℕ, 618 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 618 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨121, 37, 7, by decide, by decide, by decide⟩
private theorem exists_619 (hp1 : 619 % 2 = 0) (hp2 : 619 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 619)) (hp4 : (¬ ∃ t : ℕ, 619 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 619 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_620 (hp1 : 620 % 2 = 0) (hp2 : 620 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 620)) (hp4 : (¬ ∃ t : ℕ, 620 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 620 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 10, 2, by decide, by decide, by decide⟩
private theorem exists_621 (hp1 : 621 % 2 = 0) (hp2 : 621 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 621)) (hp4 : (¬ ∃ t : ℕ, 621 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 621 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_622 (hp1 : 622 % 2 = 0) (hp2 : 622 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 622)) (hp4 : (¬ ∃ t : ℕ, 622 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 622 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 6, 0, by decide, by decide, by decide⟩
private theorem exists_623 (hp1 : 623 % 2 = 0) (hp2 : 623 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 623)) (hp4 : (¬ ∃ t : ℕ, 623 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 623 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_624 (hp1 : 624 % 2 = 0) (hp2 : 624 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 624)) (hp4 : (¬ ∃ t : ℕ, 624 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 624 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 7, 5, by decide, by decide, by decide⟩
private theorem exists_625 (hp1 : 625 % 2 = 0) (hp2 : 625 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 625)) (hp4 : (¬ ∃ t : ℕ, 625 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 625 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_626 (hp1 : 626 % 2 = 0) (hp2 : 626 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 626)) (hp4 : (¬ ∃ t : ℕ, 626 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 626 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨502, 74, 52, by decide, by decide, by decide⟩
private theorem exists_627 (hp1 : 627 % 2 = 0) (hp2 : 627 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 627)) (hp4 : (¬ ∃ t : ℕ, 627 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 627 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_628 (hp1 : 628 % 2 = 0) (hp2 : 628 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 628)) (hp4 : (¬ ∃ t : ℕ, 628 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 628 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨635, 111, 27, by decide, by decide, by decide⟩
private theorem exists_629 (hp1 : 629 % 2 = 0) (hp2 : 629 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 629)) (hp4 : (¬ ∃ t : ℕ, 629 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 629 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_630 (hp1 : 630 % 2 = 0) (hp2 : 630 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 630)) (hp4 : (¬ ∃ t : ℕ, 630 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 630 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨45, 15, 7, by decide, by decide, by decide⟩
private theorem exists_631 (hp1 : 631 % 2 = 0) (hp2 : 631 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 631)) (hp4 : (¬ ∃ t : ℕ, 631 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 631 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_632 (hp1 : 632 % 2 = 0) (hp2 : 632 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 632)) (hp4 : (¬ ∃ t : ℕ, 632 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 632 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 8, 2, by decide, by decide, by decide⟩
private theorem exists_633 (hp1 : 633 % 2 = 0) (hp2 : 633 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 633)) (hp4 : (¬ ∃ t : ℕ, 633 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 633 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_634 (hp1 : 634 % 2 = 0) (hp2 : 634 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 634)) (hp4 : (¬ ∃ t : ℕ, 634 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 634 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨61, 21, 7, by decide, by decide, by decide⟩
private theorem exists_635 (hp1 : 635 % 2 = 0) (hp2 : 635 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 635)) (hp4 : (¬ ∃ t : ℕ, 635 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 635 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_636 (hp1 : 636 % 2 = 0) (hp2 : 636 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 636)) (hp4 : (¬ ∃ t : ℕ, 636 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 636 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 10, 6, by decide, by decide, by decide⟩
private theorem exists_637 (hp1 : 637 % 2 = 0) (hp2 : 637 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 637)) (hp4 : (¬ ∃ t : ℕ, 637 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 637 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_638 (hp1 : 638 % 2 = 0) (hp2 : 638 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 638)) (hp4 : (¬ ∃ t : ℕ, 638 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 638 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 7, 1, by decide, by decide, by decide⟩
private theorem exists_639 (hp1 : 639 % 2 = 0) (hp2 : 639 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 639)) (hp4 : (¬ ∃ t : ℕ, 639 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 639 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_640 (hp1 : 640 % 2 = 0) (hp2 : 640 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 640)) (hp4 : (¬ ∃ t : ℕ, 640 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 640 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (show 2 ^ 6 ∣ 640 by decide) (hp3 2 (by decide))
private theorem exists_641 (hp1 : 641 % 2 = 0) (hp2 : 641 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 641)) (hp4 : (¬ ∃ t : ℕ, 641 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 641 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_642 (hp1 : 642 % 2 = 0) (hp2 : 642 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 642)) (hp4 : (¬ ∃ t : ℕ, 642 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 642 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨110, 34, 8, by decide, by decide, by decide⟩
private theorem exists_643 (hp1 : 643 % 2 = 0) (hp2 : 643 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 643)) (hp4 : (¬ ∃ t : ℕ, 643 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 643 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_644 (hp1 : 644 % 2 = 0) (hp2 : 644 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 644)) (hp4 : (¬ ∃ t : ℕ, 644 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 644 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨52, 20, 2, by decide, by decide, by decide⟩
private theorem exists_645 (hp1 : 645 % 2 = 0) (hp2 : 645 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 645)) (hp4 : (¬ ∃ t : ℕ, 645 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 645 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_646 (hp1 : 646 % 2 = 0) (hp2 : 646 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 646)) (hp4 : (¬ ∃ t : ℕ, 646 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 646 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨49, 15, 9, by decide, by decide, by decide⟩
private theorem exists_647 (hp1 : 647 % 2 = 0) (hp2 : 647 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 647)) (hp4 : (¬ ∃ t : ℕ, 647 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 647 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_648 (hp1 : 648 % 2 = 0) (hp2 : 648 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 648)) (hp4 : (¬ ∃ t : ℕ, 648 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 648 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_649 (hp1 : 649 % 2 = 0) (hp2 : 649 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 649)) (hp4 : (¬ ∃ t : ℕ, 649 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 649 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_650 (hp1 : 650 % 2 = 0) (hp2 : 650 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 650)) (hp4 : (¬ ∃ t : ℕ, 650 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 650 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 10, 0, by decide, by decide, by decide⟩
private theorem exists_651 (hp1 : 651 % 2 = 0) (hp2 : 651 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 651)) (hp4 : (¬ ∃ t : ℕ, 651 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 651 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_652 (hp1 : 652 % 2 = 0) (hp2 : 652 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 652)) (hp4 : (¬ ∃ t : ℕ, 652 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 652 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 9, 1, by decide, by decide, by decide⟩
private theorem exists_653 (hp1 : 653 % 2 = 0) (hp2 : 653 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 653)) (hp4 : (¬ ∃ t : ℕ, 653 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 653 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_654 (hp1 : 654 % 2 = 0) (hp2 : 654 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 654)) (hp4 : (¬ ∃ t : ℕ, 654 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 654 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨32, 10, 4, by decide, by decide, by decide⟩
private theorem exists_655 (hp1 : 655 % 2 = 0) (hp2 : 655 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 655)) (hp4 : (¬ ∃ t : ℕ, 655 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 655 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_656 (hp1 : 656 % 2 = 0) (hp2 : 656 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 656)) (hp4 : (¬ ∃ t : ℕ, 656 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 656 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd ⟨1, by decide⟩ hp4
private theorem exists_657 (hp1 : 657 % 2 = 0) (hp2 : 657 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 657)) (hp4 : (¬ ∃ t : ℕ, 657 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 657 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_658 (hp1 : 658 % 2 = 0) (hp2 : 658 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 658)) (hp4 : (¬ ∃ t : ℕ, 658 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 658 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 6, 4, by decide, by decide, by decide⟩
private theorem exists_659 (hp1 : 659 % 2 = 0) (hp2 : 659 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 659)) (hp4 : (¬ ∃ t : ℕ, 659 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 659 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_660 (hp1 : 660 % 2 = 0) (hp2 : 660 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 660)) (hp4 : (¬ ∃ t : ℕ, 660 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 660 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 4, 0, by decide, by decide, by decide⟩
private theorem exists_661 (hp1 : 661 % 2 = 0) (hp2 : 661 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 661)) (hp4 : (¬ ∃ t : ℕ, 661 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 661 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_662 (hp1 : 662 % 2 = 0) (hp2 : 662 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 662)) (hp4 : (¬ ∃ t : ℕ, 662 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 662 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨47, 17, 5, by decide, by decide, by decide⟩
private theorem exists_663 (hp1 : 663 % 2 = 0) (hp2 : 663 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 663)) (hp4 : (¬ ∃ t : ℕ, 663 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 663 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_664 (hp1 : 664 % 2 = 0) (hp2 : 664 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 664)) (hp4 : (¬ ∃ t : ℕ, 664 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 664 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 5, 3, by decide, by decide, by decide⟩
private theorem exists_665 (hp1 : 665 % 2 = 0) (hp2 : 665 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 665)) (hp4 : (¬ ∃ t : ℕ, 665 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 665 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_666 (hp1 : 666 % 2 = 0) (hp2 : 666 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 666)) (hp4 : (¬ ∃ t : ℕ, 666 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 666 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨35, 13, 1, by decide, by decide, by decide⟩
private theorem exists_667 (hp1 : 667 % 2 = 0) (hp2 : 667 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 667)) (hp4 : (¬ ∃ t : ℕ, 667 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 667 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_668 (hp1 : 668 % 2 = 0) (hp2 : 668 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 668)) (hp4 : (¬ ∃ t : ℕ, 668 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 668 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨162, 46, 6, by decide, by decide, by decide⟩
private theorem exists_669 (hp1 : 669 % 2 = 0) (hp2 : 669 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 669)) (hp4 : (¬ ∃ t : ℕ, 669 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 669 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_670 (hp1 : 670 % 2 = 0) (hp2 : 670 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 670)) (hp4 : (¬ ∃ t : ℕ, 670 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 670 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨520, 90, 36, by decide, by decide, by decide⟩
private theorem exists_671 (hp1 : 671 % 2 = 0) (hp2 : 671 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 671)) (hp4 : (¬ ∃ t : ℕ, 671 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 671 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_672 (hp1 : 672 % 2 = 0) (hp2 : 672 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 672)) (hp4 : (¬ ∃ t : ℕ, 672 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 672 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨49, 13, 11, by decide, by decide, by decide⟩
private theorem exists_673 (hp1 : 673 % 2 = 0) (hp2 : 673 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 673)) (hp4 : (¬ ∃ t : ℕ, 673 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 673 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_674 (hp1 : 674 % 2 = 0) (hp2 : 674 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 674)) (hp4 : (¬ ∃ t : ℕ, 674 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 674 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 2, 0, by decide, by decide, by decide⟩
private theorem exists_675 (hp1 : 675 % 2 = 0) (hp2 : 675 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 675)) (hp4 : (¬ ∃ t : ℕ, 675 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 675 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_676 (hp1 : 676 % 2 = 0) (hp2 : 676 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 676)) (hp4 : (¬ ∃ t : ℕ, 676 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 676 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 8, 4, by decide, by decide, by decide⟩
private theorem exists_677 (hp1 : 677 % 2 = 0) (hp2 : 677 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 677)) (hp4 : (¬ ∃ t : ℕ, 677 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 677 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_678 (hp1 : 678 % 2 = 0) (hp2 : 678 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 678)) (hp4 : (¬ ∃ t : ℕ, 678 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 678 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨2395, 181, 177, by decide, by decide, by decide⟩
private theorem exists_679 (hp1 : 679 % 2 = 0) (hp2 : 679 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 679)) (hp4 : (¬ ∃ t : ℕ, 679 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 679 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_680 (hp1 : 680 % 2 = 0) (hp2 : 680 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 680)) (hp4 : (¬ ∃ t : ℕ, 680 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 680 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨32, 8, 6, by decide, by decide, by decide⟩
private theorem exists_681 (hp1 : 681 % 2 = 0) (hp2 : 681 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 681)) (hp4 : (¬ ∃ t : ℕ, 681 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 681 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_682 (hp1 : 682 % 2 = 0) (hp2 : 682 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 682)) (hp4 : (¬ ∃ t : ℕ, 682 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 682 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨33, 11, 3, by decide, by decide, by decide⟩
private theorem exists_683 (hp1 : 683 % 2 = 0) (hp2 : 683 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 683)) (hp4 : (¬ ∃ t : ℕ, 683 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 683 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_684 (hp1 : 684 % 2 = 0) (hp2 : 684 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 684)) (hp4 : (¬ ∃ t : ℕ, 684 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 684 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨75, 27, 1, by decide, by decide, by decide⟩
private theorem exists_685 (hp1 : 685 % 2 = 0) (hp2 : 685 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 685)) (hp4 : (¬ ∃ t : ℕ, 685 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 685 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_686 (hp1 : 686 % 2 = 0) (hp2 : 686 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 686)) (hp4 : (¬ ∃ t : ℕ, 686 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 686 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨35, 11, 5, by decide, by decide, by decide⟩
private theorem exists_687 (hp1 : 687 % 2 = 0) (hp2 : 687 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 687)) (hp4 : (¬ ∃ t : ℕ, 687 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 687 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_688 (hp1 : 688 % 2 = 0) (hp2 : 688 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 688)) (hp4 : (¬ ∃ t : ℕ, 688 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 688 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 12, 2, by decide, by decide, by decide⟩
private theorem exists_689 (hp1 : 689 % 2 = 0) (hp2 : 689 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 689)) (hp4 : (¬ ∃ t : ℕ, 689 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 689 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_690 (hp1 : 690 % 2 = 0) (hp2 : 690 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 690)) (hp4 : (¬ ∃ t : ℕ, 690 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 690 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨184, 46, 16, by decide, by decide, by decide⟩
private theorem exists_691 (hp1 : 691 % 2 = 0) (hp2 : 691 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 691)) (hp4 : (¬ ∃ t : ℕ, 691 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 691 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_692 (hp1 : 692 % 2 = 0) (hp2 : 692 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 692)) (hp4 : (¬ ∃ t : ℕ, 692 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 692 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨42, 16, 2, by decide, by decide, by decide⟩
private theorem exists_693 (hp1 : 693 % 2 = 0) (hp2 : 693 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 693)) (hp4 : (¬ ∃ t : ℕ, 693 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 693 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_694 (hp1 : 694 % 2 = 0) (hp2 : 694 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 694)) (hp4 : (¬ ∃ t : ℕ, 694 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 694 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 5, 1, by decide, by decide, by decide⟩
private theorem exists_695 (hp1 : 695 % 2 = 0) (hp2 : 695 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 695)) (hp4 : (¬ ∃ t : ℕ, 695 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 695 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_696 (hp1 : 696 % 2 = 0) (hp2 : 696 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 696)) (hp4 : (¬ ∃ t : ℕ, 696 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 696 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨269, 55, 27, by decide, by decide, by decide⟩
private theorem exists_697 (hp1 : 697 % 2 = 0) (hp2 : 697 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 697)) (hp4 : (¬ ∃ t : ℕ, 697 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 697 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_698 (hp1 : 698 % 2 = 0) (hp2 : 698 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 698)) (hp4 : (¬ ∃ t : ℕ, 698 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 698 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨245, 41, 37, by decide, by decide, by decide⟩
private theorem exists_699 (hp1 : 699 % 2 = 0) (hp2 : 699 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 699)) (hp4 : (¬ ∃ t : ℕ, 699 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 699 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_700 (hp1 : 700 % 2 = 0) (hp2 : 700 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 700)) (hp4 : (¬ ∃ t : ℕ, 700 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 700 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨42, 14, 6, by decide, by decide, by decide⟩
private theorem exists_701 (hp1 : 701 % 2 = 0) (hp2 : 701 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 701)) (hp4 : (¬ ∃ t : ℕ, 701 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 701 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_702 (hp1 : 702 % 2 = 0) (hp2 : 702 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 702)) (hp4 : (¬ ∃ t : ℕ, 702 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 702 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨81, 21, 15, by decide, by decide, by decide⟩
private theorem exists_703 (hp1 : 703 % 2 = 0) (hp2 : 703 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 703)) (hp4 : (¬ ∃ t : ℕ, 703 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 703 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_704 (hp1 : 704 % 2 = 0) (hp2 : 704 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 704)) (hp4 : (¬ ∃ t : ℕ, 704 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 704 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (show 2 ^ 6 ∣ 704 by decide) (hp3 2 (by decide))
private theorem exists_705 (hp1 : 705 % 2 = 0) (hp2 : 705 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 705)) (hp4 : (¬ ∃ t : ℕ, 705 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 705 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_706 (hp1 : 706 % 2 = 0) (hp2 : 706 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 706)) (hp4 : (¬ ∃ t : ℕ, 706 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 706 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨268, 54, 28, by decide, by decide, by decide⟩
private theorem exists_707 (hp1 : 707 % 2 = 0) (hp2 : 707 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 707)) (hp4 : (¬ ∃ t : ℕ, 707 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 707 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_708 (hp1 : 708 % 2 = 0) (hp2 : 708 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 708)) (hp4 : (¬ ∃ t : ℕ, 708 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 708 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 7, 3, by decide, by decide, by decide⟩
private theorem exists_709 (hp1 : 709 % 2 = 0) (hp2 : 709 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 709)) (hp4 : (¬ ∃ t : ℕ, 709 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 709 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_710 (hp1 : 710 % 2 = 0) (hp2 : 710 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 710)) (hp4 : (¬ ∃ t : ℕ, 710 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 710 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨59, 17, 11, by decide, by decide, by decide⟩
private theorem exists_711 (hp1 : 711 % 2 = 0) (hp2 : 711 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 711)) (hp4 : (¬ ∃ t : ℕ, 711 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 711 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_712 (hp1 : 712 % 2 = 0) (hp2 : 712 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 712)) (hp4 : (¬ ∃ t : ℕ, 712 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 712 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 6, 2, by decide, by decide, by decide⟩
private theorem exists_713 (hp1 : 713 % 2 = 0) (hp2 : 713 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 713)) (hp4 : (¬ ∃ t : ℕ, 713 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 713 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_714 (hp1 : 714 % 2 = 0) (hp2 : 714 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 714)) (hp4 : (¬ ∃ t : ℕ, 714 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 714 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨38, 10, 8, by decide, by decide, by decide⟩
private theorem exists_715 (hp1 : 715 % 2 = 0) (hp2 : 715 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 715)) (hp4 : (¬ ∃ t : ℕ, 715 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 715 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_716 (hp1 : 716 % 2 = 0) (hp2 : 716 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 716)) (hp4 : (¬ ∃ t : ℕ, 716 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 716 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨38, 14, 2, by decide, by decide, by decide⟩
private theorem exists_717 (hp1 : 717 % 2 = 0) (hp2 : 717 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 717)) (hp4 : (¬ ∃ t : ℕ, 717 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 717 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_718 (hp1 : 718 % 2 = 0) (hp2 : 718 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 718)) (hp4 : (¬ ∃ t : ℕ, 718 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 718 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 9, 3, by decide, by decide, by decide⟩
private theorem exists_719 (hp1 : 719 % 2 = 0) (hp2 : 719 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 719)) (hp4 : (¬ ∃ t : ℕ, 719 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 719 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_720 (hp1 : 720 % 2 = 0) (hp2 : 720 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 720)) (hp4 : (¬ ∃ t : ℕ, 720 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 720 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_721 (hp1 : 721 % 2 = 0) (hp2 : 721 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 721)) (hp4 : (¬ ∃ t : ℕ, 721 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 721 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_722 (hp1 : 722 % 2 = 0) (hp2 : 722 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 722)) (hp4 : (¬ ∃ t : ℕ, 722 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 722 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨475, 89, 27, by decide, by decide, by decide⟩
private theorem exists_723 (hp1 : 723 % 2 = 0) (hp2 : 723 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 723)) (hp4 : (¬ ∃ t : ℕ, 723 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 723 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_724 (hp1 : 724 % 2 = 0) (hp2 : 724 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 724)) (hp4 : (¬ ∃ t : ℕ, 724 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 724 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 12, 0, by decide, by decide, by decide⟩
private theorem exists_725 (hp1 : 725 % 2 = 0) (hp2 : 725 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 725)) (hp4 : (¬ ∃ t : ℕ, 725 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 725 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_726 (hp1 : 726 % 2 = 0) (hp2 : 726 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 726)) (hp4 : (¬ ∃ t : ℕ, 726 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 726 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨457, 73, 45, by decide, by decide, by decide⟩
private theorem exists_727 (hp1 : 727 % 2 = 0) (hp2 : 727 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 727)) (hp4 : (¬ ∃ t : ℕ, 727 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 727 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_728 (hp1 : 728 % 2 = 0) (hp2 : 728 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 728)) (hp4 : (¬ ∃ t : ℕ, 728 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 728 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨39, 13, 5, by decide, by decide, by decide⟩
private theorem exists_729 (hp1 : 729 % 2 = 0) (hp2 : 729 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 729)) (hp4 : (¬ ∃ t : ℕ, 729 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 729 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_730 (hp1 : 730 % 2 = 0) (hp2 : 730 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 730)) (hp4 : (¬ ∃ t : ℕ, 730 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 730 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 6, 0, by decide, by decide, by decide⟩
private theorem exists_731 (hp1 : 731 % 2 = 0) (hp2 : 731 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 731)) (hp4 : (¬ ∃ t : ℕ, 731 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 731 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_732 (hp1 : 732 % 2 = 0) (hp2 : 732 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 732)) (hp4 : (¬ ∃ t : ℕ, 732 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 732 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨37, 13, 3, by decide, by decide, by decide⟩
private theorem exists_733 (hp1 : 733 % 2 = 0) (hp2 : 733 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 733)) (hp4 : (¬ ∃ t : ℕ, 733 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 733 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_734 (hp1 : 734 % 2 = 0) (hp2 : 734 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 734)) (hp4 : (¬ ∃ t : ℕ, 734 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 734 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨691, 113, 37, by decide, by decide, by decide⟩
private theorem exists_735 (hp1 : 735 % 2 = 0) (hp2 : 735 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 735)) (hp4 : (¬ ∃ t : ℕ, 735 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 735 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_736 (hp1 : 736 % 2 = 0) (hp2 : 736 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 736)) (hp4 : (¬ ∃ t : ℕ, 736 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 736 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨41, 15, 3, by decide, by decide, by decide⟩
private theorem exists_737 (hp1 : 737 % 2 = 0) (hp2 : 737 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 737)) (hp4 : (¬ ∃ t : ℕ, 737 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 737 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_738 (hp1 : 738 % 2 = 0) (hp2 : 738 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 738)) (hp4 : (¬ ∃ t : ℕ, 738 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 738 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨33, 9, 5, by decide, by decide, by decide⟩
private theorem exists_739 (hp1 : 739 % 2 = 0) (hp2 : 739 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 739)) (hp4 : (¬ ∃ t : ℕ, 739 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 739 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_740 (hp1 : 740 % 2 = 0) (hp2 : 740 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 740)) (hp4 : (¬ ∃ t : ℕ, 740 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 740 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨42, 16, 0, by decide, by decide, by decide⟩
private theorem exists_741 (hp1 : 741 % 2 = 0) (hp2 : 741 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 741)) (hp4 : (¬ ∃ t : ℕ, 741 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 741 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_742 (hp1 : 742 % 2 = 0) (hp2 : 742 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 742)) (hp4 : (¬ ∃ t : ℕ, 742 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 742 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨155, 39, 17, by decide, by decide, by decide⟩
private theorem exists_743 (hp1 : 743 % 2 = 0) (hp2 : 743 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 743)) (hp4 : (¬ ∃ t : ℕ, 743 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 743 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_744 (hp1 : 744 % 2 = 0) (hp2 : 744 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 744)) (hp4 : (¬ ∃ t : ℕ, 744 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 744 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 7, 5, by decide, by decide, by decide⟩
private theorem exists_745 (hp1 : 745 % 2 = 0) (hp2 : 745 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 745)) (hp4 : (¬ ∃ t : ℕ, 745 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 745 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_746 (hp1 : 746 % 2 = 0) (hp2 : 746 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 746)) (hp4 : (¬ ∃ t : ℕ, 746 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 746 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨40, 14, 4, by decide, by decide, by decide⟩
private theorem exists_747 (hp1 : 747 % 2 = 0) (hp2 : 747 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 747)) (hp4 : (¬ ∃ t : ℕ, 747 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 747 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_748 (hp1 : 748 % 2 = 0) (hp2 : 748 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 748)) (hp4 : (¬ ∃ t : ℕ, 748 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 748 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 8, 2, by decide, by decide, by decide⟩
private theorem exists_749 (hp1 : 749 % 2 = 0) (hp2 : 749 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 749)) (hp4 : (¬ ∃ t : ℕ, 749 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 749 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_750 (hp1 : 750 % 2 = 0) (hp2 : 750 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 750)) (hp4 : (¬ ∃ t : ℕ, 750 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 750 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 7, 1, by decide, by decide, by decide⟩
private theorem exists_751 (hp1 : 751 % 2 = 0) (hp2 : 751 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 751)) (hp4 : (¬ ∃ t : ℕ, 751 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 751 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_752 (hp1 : 752 % 2 = 0) (hp2 : 752 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 752)) (hp4 : (¬ ∃ t : ℕ, 752 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 752 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨65, 23, 5, by decide, by decide, by decide⟩
private theorem exists_753 (hp1 : 753 % 2 = 0) (hp2 : 753 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 753)) (hp4 : (¬ ∃ t : ℕ, 753 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 753 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_754 (hp1 : 754 % 2 = 0) (hp2 : 754 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 754)) (hp4 : (¬ ∃ t : ℕ, 754 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 754 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨201, 41, 27, by decide, by decide, by decide⟩
private theorem exists_755 (hp1 : 755 % 2 = 0) (hp2 : 755 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 755)) (hp4 : (¬ ∃ t : ℕ, 755 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 755 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_756 (hp1 : 756 % 2 = 0) (hp2 : 756 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 756)) (hp4 : (¬ ∃ t : ℕ, 756 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 756 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 4, 2, by decide, by decide, by decide⟩
private theorem exists_757 (hp1 : 757 % 2 = 0) (hp2 : 757 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 757)) (hp4 : (¬ ∃ t : ℕ, 757 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 757 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_758 (hp1 : 758 % 2 = 0) (hp2 : 758 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 758)) (hp4 : (¬ ∃ t : ℕ, 758 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 758 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨38, 14, 0, by decide, by decide, by decide⟩
private theorem exists_759 (hp1 : 759 % 2 = 0) (hp2 : 759 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 759)) (hp4 : (¬ ∃ t : ℕ, 759 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 759 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_760 (hp1 : 760 % 2 = 0) (hp2 : 760 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 760)) (hp4 : (¬ ∃ t : ℕ, 760 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 760 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨52, 18, 6, by decide, by decide, by decide⟩
private theorem exists_761 (hp1 : 761 % 2 = 0) (hp2 : 761 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 761)) (hp4 : (¬ ∃ t : ℕ, 761 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 761 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_762 (hp1 : 762 % 2 = 0) (hp2 : 762 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 762)) (hp4 : (¬ ∃ t : ℕ, 762 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 762 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨527, 103, 7, by decide, by decide, by decide⟩
private theorem exists_763 (hp1 : 763 % 2 = 0) (hp2 : 763 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 763)) (hp4 : (¬ ∃ t : ℕ, 763 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 763 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_764 (hp1 : 764 % 2 = 0) (hp2 : 764 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 764)) (hp4 : (¬ ∃ t : ℕ, 764 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 764 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨50, 14, 10, by decide, by decide, by decide⟩
private theorem exists_765 (hp1 : 765 % 2 = 0) (hp2 : 765 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 765)) (hp4 : (¬ ∃ t : ℕ, 765 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 765 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_766 (hp1 : 766 % 2 = 0) (hp2 : 766 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 766)) (hp4 : (¬ ∃ t : ℕ, 766 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 766 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨125, 39, 1, by decide, by decide, by decide⟩
private theorem exists_767 (hp1 : 767 % 2 = 0) (hp2 : 767 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 767)) (hp4 : (¬ ∃ t : ℕ, 767 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 767 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_768 (hp1 : 768 % 2 = 0) (hp2 : 768 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 768)) (hp4 : (¬ ∃ t : ℕ, 768 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 768 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (show 2 ^ 6 ∣ 768 by decide) (hp3 2 (by decide))
private theorem exists_769 (hp1 : 769 % 2 = 0) (hp2 : 769 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 769)) (hp4 : (¬ ∃ t : ℕ, 769 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 769 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_770 (hp1 : 770 % 2 = 0) (hp2 : 770 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 770)) (hp4 : (¬ ∃ t : ℕ, 770 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 770 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨74, 26, 4, by decide, by decide, by decide⟩
private theorem exists_771 (hp1 : 771 % 2 = 0) (hp2 : 771 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 771)) (hp4 : (¬ ∃ t : ℕ, 771 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 771 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_772 (hp1 : 772 % 2 = 0) (hp2 : 772 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 772)) (hp4 : (¬ ∃ t : ℕ, 772 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 772 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 8, 0, by decide, by decide, by decide⟩
private theorem exists_773 (hp1 : 773 % 2 = 0) (hp2 : 773 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 773)) (hp4 : (¬ ∃ t : ℕ, 773 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 773 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_774 (hp1 : 774 % 2 = 0) (hp2 : 774 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 774)) (hp4 : (¬ ∃ t : ℕ, 774 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 774 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 6, 4, by decide, by decide, by decide⟩
private theorem exists_775 (hp1 : 775 % 2 = 0) (hp2 : 775 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 775)) (hp4 : (¬ ∃ t : ℕ, 775 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 775 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_776 (hp1 : 776 % 2 = 0) (hp2 : 776 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 776)) (hp4 : (¬ ∃ t : ℕ, 776 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 776 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 5, 3, by decide, by decide, by decide⟩
private theorem exists_777 (hp1 : 777 % 2 = 0) (hp2 : 777 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 777)) (hp4 : (¬ ∃ t : ℕ, 777 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 777 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_778 (hp1 : 778 % 2 = 0) (hp2 : 778 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 778)) (hp4 : (¬ ∃ t : ℕ, 778 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 778 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨146, 42, 8, by decide, by decide, by decide⟩
private theorem exists_779 (hp1 : 779 % 2 = 0) (hp2 : 779 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 779)) (hp4 : (¬ ∃ t : ℕ, 779 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 779 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_780 (hp1 : 780 % 2 = 0) (hp2 : 780 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 780)) (hp4 : (¬ ∃ t : ℕ, 780 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 780 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨130, 40, 2, by decide, by decide, by decide⟩
private theorem exists_781 (hp1 : 781 % 2 = 0) (hp2 : 781 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 781)) (hp4 : (¬ ∃ t : ℕ, 781 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 781 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_782 (hp1 : 782 % 2 = 0) (hp2 : 782 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 782)) (hp4 : (¬ ∃ t : ℕ, 782 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 782 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 2, 0, by decide, by decide, by decide⟩
private theorem exists_783 (hp1 : 783 % 2 = 0) (hp2 : 783 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 783)) (hp4 : (¬ ∃ t : ℕ, 783 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 783 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_784 (hp1 : 784 % 2 = 0) (hp2 : 784 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 784)) (hp4 : (¬ ∃ t : ℕ, 784 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 784 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨39, 11, 7, by decide, by decide, by decide⟩
private theorem exists_785 (hp1 : 785 % 2 = 0) (hp2 : 785 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 785)) (hp4 : (¬ ∃ t : ℕ, 785 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 785 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_786 (hp1 : 786 % 2 = 0) (hp2 : 786 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 786)) (hp4 : (¬ ∃ t : ℕ, 786 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 786 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 10, 4, by decide, by decide, by decide⟩
private theorem exists_787 (hp1 : 787 % 2 = 0) (hp2 : 787 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 787)) (hp4 : (¬ ∃ t : ℕ, 787 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 787 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_788 (hp1 : 788 % 2 = 0) (hp2 : 788 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 788)) (hp4 : (¬ ∃ t : ℕ, 788 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 788 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨229, 47, 27, by decide, by decide, by decide⟩
private theorem exists_789 (hp1 : 789 % 2 = 0) (hp2 : 789 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 789)) (hp4 : (¬ ∃ t : ℕ, 789 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 789 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_790 (hp1 : 790 % 2 = 0) (hp2 : 790 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 790)) (hp4 : (¬ ∃ t : ℕ, 790 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 790 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨72, 26, 0, by decide, by decide, by decide⟩
private theorem exists_791 (hp1 : 791 % 2 = 0) (hp2 : 791 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 791)) (hp4 : (¬ ∃ t : ℕ, 791 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 791 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_792 (hp1 : 792 % 2 = 0) (hp2 : 792 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 792)) (hp4 : (¬ ∃ t : ℕ, 792 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 792 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_793 (hp1 : 793 % 2 = 0) (hp2 : 793 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 793)) (hp4 : (¬ ∃ t : ℕ, 793 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 793 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_794 (hp1 : 794 % 2 = 0) (hp2 : 794 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 794)) (hp4 : (¬ ∃ t : ℕ, 794 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 794 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨443, 65, 51, by decide, by decide, by decide⟩
private theorem exists_795 (hp1 : 795 % 2 = 0) (hp2 : 795 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 795)) (hp4 : (¬ ∃ t : ℕ, 795 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 795 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_796 (hp1 : 796 % 2 = 0) (hp2 : 796 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 796)) (hp4 : (¬ ∃ t : ℕ, 796 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 796 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨70, 18, 14, by decide, by decide, by decide⟩
private theorem exists_797 (hp1 : 797 % 2 = 0) (hp2 : 797 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 797)) (hp4 : (¬ ∃ t : ℕ, 797 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 797 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_798 (hp1 : 798 % 2 = 0) (hp2 : 798 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 798)) (hp4 : (¬ ∃ t : ℕ, 798 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 798 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨209, 37, 33, by decide, by decide, by decide⟩
private theorem exists_799 (hp1 : 799 % 2 = 0) (hp2 : 799 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 799)) (hp4 : (¬ ∃ t : ℕ, 799 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 799 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_800 (hp1 : 800 % 2 = 0) (hp2 : 800 % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 800)) (hp4 : (¬ ∃ t : ℕ, 800 = 192 * t + 464)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 800 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨32, 8, 4, by decide, by decide, by decide⟩
private theorem exists_block_513_532 (n : ℕ) (hlo : 513 ≤ n) (hhi : n ≤ 532) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_513 hp1 hp2 hp3 hp4
  · exact exists_514 hp1 hp2 hp3 hp4
  · exact exists_515 hp1 hp2 hp3 hp4
  · exact exists_516 hp1 hp2 hp3 hp4
  · exact exists_517 hp1 hp2 hp3 hp4
  · exact exists_518 hp1 hp2 hp3 hp4
  · exact exists_519 hp1 hp2 hp3 hp4
  · exact exists_520 hp1 hp2 hp3 hp4
  · exact exists_521 hp1 hp2 hp3 hp4
  · exact exists_522 hp1 hp2 hp3 hp4
  · exact exists_523 hp1 hp2 hp3 hp4
  · exact exists_524 hp1 hp2 hp3 hp4
  · exact exists_525 hp1 hp2 hp3 hp4
  · exact exists_526 hp1 hp2 hp3 hp4
  · exact exists_527 hp1 hp2 hp3 hp4
  · exact exists_528 hp1 hp2 hp3 hp4
  · exact exists_529 hp1 hp2 hp3 hp4
  · exact exists_530 hp1 hp2 hp3 hp4
  · exact exists_531 hp1 hp2 hp3 hp4
  · exact exists_532 hp1 hp2 hp3 hp4
private theorem exists_block_533_552 (n : ℕ) (hlo : 533 ≤ n) (hhi : n ≤ 552) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_533 hp1 hp2 hp3 hp4
  · exact exists_534 hp1 hp2 hp3 hp4
  · exact exists_535 hp1 hp2 hp3 hp4
  · exact exists_536 hp1 hp2 hp3 hp4
  · exact exists_537 hp1 hp2 hp3 hp4
  · exact exists_538 hp1 hp2 hp3 hp4
  · exact exists_539 hp1 hp2 hp3 hp4
  · exact exists_540 hp1 hp2 hp3 hp4
  · exact exists_541 hp1 hp2 hp3 hp4
  · exact exists_542 hp1 hp2 hp3 hp4
  · exact exists_543 hp1 hp2 hp3 hp4
  · exact exists_544 hp1 hp2 hp3 hp4
  · exact exists_545 hp1 hp2 hp3 hp4
  · exact exists_546 hp1 hp2 hp3 hp4
  · exact exists_547 hp1 hp2 hp3 hp4
  · exact exists_548 hp1 hp2 hp3 hp4
  · exact exists_549 hp1 hp2 hp3 hp4
  · exact exists_550 hp1 hp2 hp3 hp4
  · exact exists_551 hp1 hp2 hp3 hp4
  · exact exists_552 hp1 hp2 hp3 hp4
private theorem exists_block_553_572 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 572) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_553 hp1 hp2 hp3 hp4
  · exact exists_554 hp1 hp2 hp3 hp4
  · exact exists_555 hp1 hp2 hp3 hp4
  · exact exists_556 hp1 hp2 hp3 hp4
  · exact exists_557 hp1 hp2 hp3 hp4
  · exact exists_558 hp1 hp2 hp3 hp4
  · exact exists_559 hp1 hp2 hp3 hp4
  · exact exists_560 hp1 hp2 hp3 hp4
  · exact exists_561 hp1 hp2 hp3 hp4
  · exact exists_562 hp1 hp2 hp3 hp4
  · exact exists_563 hp1 hp2 hp3 hp4
  · exact exists_564 hp1 hp2 hp3 hp4
  · exact exists_565 hp1 hp2 hp3 hp4
  · exact exists_566 hp1 hp2 hp3 hp4
  · exact exists_567 hp1 hp2 hp3 hp4
  · exact exists_568 hp1 hp2 hp3 hp4
  · exact exists_569 hp1 hp2 hp3 hp4
  · exact exists_570 hp1 hp2 hp3 hp4
  · exact exists_571 hp1 hp2 hp3 hp4
  · exact exists_572 hp1 hp2 hp3 hp4
private theorem exists_block_573_592 (n : ℕ) (hlo : 573 ≤ n) (hhi : n ≤ 592) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_573 hp1 hp2 hp3 hp4
  · exact exists_574 hp1 hp2 hp3 hp4
  · exact exists_575 hp1 hp2 hp3 hp4
  · exact exists_576 hp1 hp2 hp3 hp4
  · exact exists_577 hp1 hp2 hp3 hp4
  · exact exists_578 hp1 hp2 hp3 hp4
  · exact exists_579 hp1 hp2 hp3 hp4
  · exact exists_580 hp1 hp2 hp3 hp4
  · exact exists_581 hp1 hp2 hp3 hp4
  · exact exists_582 hp1 hp2 hp3 hp4
  · exact exists_583 hp1 hp2 hp3 hp4
  · exact exists_584 hp1 hp2 hp3 hp4
  · exact exists_585 hp1 hp2 hp3 hp4
  · exact exists_586 hp1 hp2 hp3 hp4
  · exact exists_587 hp1 hp2 hp3 hp4
  · exact exists_588 hp1 hp2 hp3 hp4
  · exact exists_589 hp1 hp2 hp3 hp4
  · exact exists_590 hp1 hp2 hp3 hp4
  · exact exists_591 hp1 hp2 hp3 hp4
  · exact exists_592 hp1 hp2 hp3 hp4
private theorem exists_block_593_612 (n : ℕ) (hlo : 593 ≤ n) (hhi : n ≤ 612) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_593 hp1 hp2 hp3 hp4
  · exact exists_594 hp1 hp2 hp3 hp4
  · exact exists_595 hp1 hp2 hp3 hp4
  · exact exists_596 hp1 hp2 hp3 hp4
  · exact exists_597 hp1 hp2 hp3 hp4
  · exact exists_598 hp1 hp2 hp3 hp4
  · exact exists_599 hp1 hp2 hp3 hp4
  · exact exists_600 hp1 hp2 hp3 hp4
  · exact exists_601 hp1 hp2 hp3 hp4
  · exact exists_602 hp1 hp2 hp3 hp4
  · exact exists_603 hp1 hp2 hp3 hp4
  · exact exists_604 hp1 hp2 hp3 hp4
  · exact exists_605 hp1 hp2 hp3 hp4
  · exact exists_606 hp1 hp2 hp3 hp4
  · exact exists_607 hp1 hp2 hp3 hp4
  · exact exists_608 hp1 hp2 hp3 hp4
  · exact exists_609 hp1 hp2 hp3 hp4
  · exact exists_610 hp1 hp2 hp3 hp4
  · exact exists_611 hp1 hp2 hp3 hp4
  · exact exists_612 hp1 hp2 hp3 hp4
private theorem exists_block_613_632 (n : ℕ) (hlo : 613 ≤ n) (hhi : n ≤ 632) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_613 hp1 hp2 hp3 hp4
  · exact exists_614 hp1 hp2 hp3 hp4
  · exact exists_615 hp1 hp2 hp3 hp4
  · exact exists_616 hp1 hp2 hp3 hp4
  · exact exists_617 hp1 hp2 hp3 hp4
  · exact exists_618 hp1 hp2 hp3 hp4
  · exact exists_619 hp1 hp2 hp3 hp4
  · exact exists_620 hp1 hp2 hp3 hp4
  · exact exists_621 hp1 hp2 hp3 hp4
  · exact exists_622 hp1 hp2 hp3 hp4
  · exact exists_623 hp1 hp2 hp3 hp4
  · exact exists_624 hp1 hp2 hp3 hp4
  · exact exists_625 hp1 hp2 hp3 hp4
  · exact exists_626 hp1 hp2 hp3 hp4
  · exact exists_627 hp1 hp2 hp3 hp4
  · exact exists_628 hp1 hp2 hp3 hp4
  · exact exists_629 hp1 hp2 hp3 hp4
  · exact exists_630 hp1 hp2 hp3 hp4
  · exact exists_631 hp1 hp2 hp3 hp4
  · exact exists_632 hp1 hp2 hp3 hp4
private theorem exists_block_633_652 (n : ℕ) (hlo : 633 ≤ n) (hhi : n ≤ 652) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_633 hp1 hp2 hp3 hp4
  · exact exists_634 hp1 hp2 hp3 hp4
  · exact exists_635 hp1 hp2 hp3 hp4
  · exact exists_636 hp1 hp2 hp3 hp4
  · exact exists_637 hp1 hp2 hp3 hp4
  · exact exists_638 hp1 hp2 hp3 hp4
  · exact exists_639 hp1 hp2 hp3 hp4
  · exact exists_640 hp1 hp2 hp3 hp4
  · exact exists_641 hp1 hp2 hp3 hp4
  · exact exists_642 hp1 hp2 hp3 hp4
  · exact exists_643 hp1 hp2 hp3 hp4
  · exact exists_644 hp1 hp2 hp3 hp4
  · exact exists_645 hp1 hp2 hp3 hp4
  · exact exists_646 hp1 hp2 hp3 hp4
  · exact exists_647 hp1 hp2 hp3 hp4
  · exact exists_648 hp1 hp2 hp3 hp4
  · exact exists_649 hp1 hp2 hp3 hp4
  · exact exists_650 hp1 hp2 hp3 hp4
  · exact exists_651 hp1 hp2 hp3 hp4
  · exact exists_652 hp1 hp2 hp3 hp4
private theorem exists_block_653_672 (n : ℕ) (hlo : 653 ≤ n) (hhi : n ≤ 672) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_653 hp1 hp2 hp3 hp4
  · exact exists_654 hp1 hp2 hp3 hp4
  · exact exists_655 hp1 hp2 hp3 hp4
  · exact exists_656 hp1 hp2 hp3 hp4
  · exact exists_657 hp1 hp2 hp3 hp4
  · exact exists_658 hp1 hp2 hp3 hp4
  · exact exists_659 hp1 hp2 hp3 hp4
  · exact exists_660 hp1 hp2 hp3 hp4
  · exact exists_661 hp1 hp2 hp3 hp4
  · exact exists_662 hp1 hp2 hp3 hp4
  · exact exists_663 hp1 hp2 hp3 hp4
  · exact exists_664 hp1 hp2 hp3 hp4
  · exact exists_665 hp1 hp2 hp3 hp4
  · exact exists_666 hp1 hp2 hp3 hp4
  · exact exists_667 hp1 hp2 hp3 hp4
  · exact exists_668 hp1 hp2 hp3 hp4
  · exact exists_669 hp1 hp2 hp3 hp4
  · exact exists_670 hp1 hp2 hp3 hp4
  · exact exists_671 hp1 hp2 hp3 hp4
  · exact exists_672 hp1 hp2 hp3 hp4
private theorem exists_block_673_692 (n : ℕ) (hlo : 673 ≤ n) (hhi : n ≤ 692) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_673 hp1 hp2 hp3 hp4
  · exact exists_674 hp1 hp2 hp3 hp4
  · exact exists_675 hp1 hp2 hp3 hp4
  · exact exists_676 hp1 hp2 hp3 hp4
  · exact exists_677 hp1 hp2 hp3 hp4
  · exact exists_678 hp1 hp2 hp3 hp4
  · exact exists_679 hp1 hp2 hp3 hp4
  · exact exists_680 hp1 hp2 hp3 hp4
  · exact exists_681 hp1 hp2 hp3 hp4
  · exact exists_682 hp1 hp2 hp3 hp4
  · exact exists_683 hp1 hp2 hp3 hp4
  · exact exists_684 hp1 hp2 hp3 hp4
  · exact exists_685 hp1 hp2 hp3 hp4
  · exact exists_686 hp1 hp2 hp3 hp4
  · exact exists_687 hp1 hp2 hp3 hp4
  · exact exists_688 hp1 hp2 hp3 hp4
  · exact exists_689 hp1 hp2 hp3 hp4
  · exact exists_690 hp1 hp2 hp3 hp4
  · exact exists_691 hp1 hp2 hp3 hp4
  · exact exists_692 hp1 hp2 hp3 hp4
private theorem exists_block_693_712 (n : ℕ) (hlo : 693 ≤ n) (hhi : n ≤ 712) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_693 hp1 hp2 hp3 hp4
  · exact exists_694 hp1 hp2 hp3 hp4
  · exact exists_695 hp1 hp2 hp3 hp4
  · exact exists_696 hp1 hp2 hp3 hp4
  · exact exists_697 hp1 hp2 hp3 hp4
  · exact exists_698 hp1 hp2 hp3 hp4
  · exact exists_699 hp1 hp2 hp3 hp4
  · exact exists_700 hp1 hp2 hp3 hp4
  · exact exists_701 hp1 hp2 hp3 hp4
  · exact exists_702 hp1 hp2 hp3 hp4
  · exact exists_703 hp1 hp2 hp3 hp4
  · exact exists_704 hp1 hp2 hp3 hp4
  · exact exists_705 hp1 hp2 hp3 hp4
  · exact exists_706 hp1 hp2 hp3 hp4
  · exact exists_707 hp1 hp2 hp3 hp4
  · exact exists_708 hp1 hp2 hp3 hp4
  · exact exists_709 hp1 hp2 hp3 hp4
  · exact exists_710 hp1 hp2 hp3 hp4
  · exact exists_711 hp1 hp2 hp3 hp4
  · exact exists_712 hp1 hp2 hp3 hp4
private theorem exists_block_713_732 (n : ℕ) (hlo : 713 ≤ n) (hhi : n ≤ 732) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_713 hp1 hp2 hp3 hp4
  · exact exists_714 hp1 hp2 hp3 hp4
  · exact exists_715 hp1 hp2 hp3 hp4
  · exact exists_716 hp1 hp2 hp3 hp4
  · exact exists_717 hp1 hp2 hp3 hp4
  · exact exists_718 hp1 hp2 hp3 hp4
  · exact exists_719 hp1 hp2 hp3 hp4
  · exact exists_720 hp1 hp2 hp3 hp4
  · exact exists_721 hp1 hp2 hp3 hp4
  · exact exists_722 hp1 hp2 hp3 hp4
  · exact exists_723 hp1 hp2 hp3 hp4
  · exact exists_724 hp1 hp2 hp3 hp4
  · exact exists_725 hp1 hp2 hp3 hp4
  · exact exists_726 hp1 hp2 hp3 hp4
  · exact exists_727 hp1 hp2 hp3 hp4
  · exact exists_728 hp1 hp2 hp3 hp4
  · exact exists_729 hp1 hp2 hp3 hp4
  · exact exists_730 hp1 hp2 hp3 hp4
  · exact exists_731 hp1 hp2 hp3 hp4
  · exact exists_732 hp1 hp2 hp3 hp4
private theorem exists_block_733_752 (n : ℕ) (hlo : 733 ≤ n) (hhi : n ≤ 752) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_733 hp1 hp2 hp3 hp4
  · exact exists_734 hp1 hp2 hp3 hp4
  · exact exists_735 hp1 hp2 hp3 hp4
  · exact exists_736 hp1 hp2 hp3 hp4
  · exact exists_737 hp1 hp2 hp3 hp4
  · exact exists_738 hp1 hp2 hp3 hp4
  · exact exists_739 hp1 hp2 hp3 hp4
  · exact exists_740 hp1 hp2 hp3 hp4
  · exact exists_741 hp1 hp2 hp3 hp4
  · exact exists_742 hp1 hp2 hp3 hp4
  · exact exists_743 hp1 hp2 hp3 hp4
  · exact exists_744 hp1 hp2 hp3 hp4
  · exact exists_745 hp1 hp2 hp3 hp4
  · exact exists_746 hp1 hp2 hp3 hp4
  · exact exists_747 hp1 hp2 hp3 hp4
  · exact exists_748 hp1 hp2 hp3 hp4
  · exact exists_749 hp1 hp2 hp3 hp4
  · exact exists_750 hp1 hp2 hp3 hp4
  · exact exists_751 hp1 hp2 hp3 hp4
  · exact exists_752 hp1 hp2 hp3 hp4
private theorem exists_block_753_772 (n : ℕ) (hlo : 753 ≤ n) (hhi : n ≤ 772) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_753 hp1 hp2 hp3 hp4
  · exact exists_754 hp1 hp2 hp3 hp4
  · exact exists_755 hp1 hp2 hp3 hp4
  · exact exists_756 hp1 hp2 hp3 hp4
  · exact exists_757 hp1 hp2 hp3 hp4
  · exact exists_758 hp1 hp2 hp3 hp4
  · exact exists_759 hp1 hp2 hp3 hp4
  · exact exists_760 hp1 hp2 hp3 hp4
  · exact exists_761 hp1 hp2 hp3 hp4
  · exact exists_762 hp1 hp2 hp3 hp4
  · exact exists_763 hp1 hp2 hp3 hp4
  · exact exists_764 hp1 hp2 hp3 hp4
  · exact exists_765 hp1 hp2 hp3 hp4
  · exact exists_766 hp1 hp2 hp3 hp4
  · exact exists_767 hp1 hp2 hp3 hp4
  · exact exists_768 hp1 hp2 hp3 hp4
  · exact exists_769 hp1 hp2 hp3 hp4
  · exact exists_770 hp1 hp2 hp3 hp4
  · exact exists_771 hp1 hp2 hp3 hp4
  · exact exists_772 hp1 hp2 hp3 hp4
private theorem exists_block_773_792 (n : ℕ) (hlo : 773 ≤ n) (hhi : n ≤ 792) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_773 hp1 hp2 hp3 hp4
  · exact exists_774 hp1 hp2 hp3 hp4
  · exact exists_775 hp1 hp2 hp3 hp4
  · exact exists_776 hp1 hp2 hp3 hp4
  · exact exists_777 hp1 hp2 hp3 hp4
  · exact exists_778 hp1 hp2 hp3 hp4
  · exact exists_779 hp1 hp2 hp3 hp4
  · exact exists_780 hp1 hp2 hp3 hp4
  · exact exists_781 hp1 hp2 hp3 hp4
  · exact exists_782 hp1 hp2 hp3 hp4
  · exact exists_783 hp1 hp2 hp3 hp4
  · exact exists_784 hp1 hp2 hp3 hp4
  · exact exists_785 hp1 hp2 hp3 hp4
  · exact exists_786 hp1 hp2 hp3 hp4
  · exact exists_787 hp1 hp2 hp3 hp4
  · exact exists_788 hp1 hp2 hp3 hp4
  · exact exists_789 hp1 hp2 hp3 hp4
  · exact exists_790 hp1 hp2 hp3 hp4
  · exact exists_791 hp1 hp2 hp3 hp4
  · exact exists_792 hp1 hp2 hp3 hp4
private theorem exists_block_793_800 (n : ℕ) (hlo : 793 ≤ n) (hhi : n ≤ 800) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_793 hp1 hp2 hp3 hp4
  · exact exists_794 hp1 hp2 hp3 hp4
  · exact exists_795 hp1 hp2 hp3 hp4
  · exact exists_796 hp1 hp2 hp3 hp4
  · exact exists_797 hp1 hp2 hp3 hp4
  · exact exists_798 hp1 hp2 hp3 hp4
  · exact exists_799 hp1 hp2 hp3 hp4
  · exact exists_800 hp1 hp2 hp3 hp4

private theorem exists_of_range (n : ℕ) (hn : 512 < n) (hN : n ≤ 800) (hp1 : n % 2 = 0) (hp2 : n % 72 ≠ 0) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) (hp4 : (¬ ∃ t : ℕ, n = 192 * t + 464)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  rcases Nat.lt_or_ge n 533 with h533 | h533
  · exact exists_block_513_532 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h533) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 553 with h553 | h553
  · exact exists_block_533_552 n h533 (Nat.lt_succ_iff.mp h553) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 573 with h573 | h573
  · exact exists_block_553_572 n h553 (Nat.lt_succ_iff.mp h573) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 593 with h593 | h593
  · exact exists_block_573_592 n h573 (Nat.lt_succ_iff.mp h593) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 613 with h613 | h613
  · exact exists_block_593_612 n h593 (Nat.lt_succ_iff.mp h613) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 633 with h633 | h633
  · exact exists_block_613_632 n h613 (Nat.lt_succ_iff.mp h633) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 653 with h653 | h653
  · exact exists_block_633_652 n h633 (Nat.lt_succ_iff.mp h653) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 673 with h673 | h673
  · exact exists_block_653_672 n h653 (Nat.lt_succ_iff.mp h673) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 693 with h693 | h693
  · exact exists_block_673_692 n h673 (Nat.lt_succ_iff.mp h693) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 713 with h713 | h713
  · exact exists_block_693_712 n h693 (Nat.lt_succ_iff.mp h713) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 733 with h733 | h733
  · exact exists_block_713_732 n h713 (Nat.lt_succ_iff.mp h733) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 753 with h753 | h753
  · exact exists_block_733_752 n h733 (Nat.lt_succ_iff.mp h753) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 773 with h773 | h773
  · exact exists_block_753_772 n h753 (Nat.lt_succ_iff.mp h773) hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge n 793 with h793 | h793
  · exact exists_block_773_792 n h773 (Nat.lt_succ_iff.mp h793) hp1 hp2 hp3 hp4
  exact exists_block_793_800 n h793 hN hp1 hp2 hp3 hp4

def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n ≤ 800 → n % 2 = 0 → n % 72 ≠ 0 → (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) → (¬ ∃ t : ℕ, n = 192 * t + 464) → ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → n % 2 = 0 → n % 72 ≠ 0 → (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) → (¬ ∃ t : ℕ, n = 192 * t + 464) → ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2 hp3 hp4
  exact exists_of_range n hn hN hp1 hp2 hp3 hp4

theorem main : H1 → H2 → OMA.R_oeis_a266231_R1_H2_R1.H1 := by
  intro h1 h2 n hn hp1 hp2 hp3 hp4
  rcases Nat.lt_or_ge 800 n with h | h
  · exact h2 n h hp1 hp2 hp3 hp4
  · exact h1 n hn h hp1 hp2 hp3 hp4

end OMA.R_oeis_a266231_R1_H2_R1_H1_R1
