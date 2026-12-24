import OMAReductions.R_oeis_a266231_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for the range 512 < n ≤ 800 of H2 of oeis-a266231.R1.H2.R1; cases excluded by a side hypothesis are discharged by contradiction.
  The leftover is the same statement for n > 800.
-/

namespace OMA.R_oeis_a266231_R1_H2_R1_H2_R1

private theorem exists_513 (hp1 : 513 % 2 = 1) (hp2 : 513 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 513)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 513 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨23, 4, 0, by decide, by decide, by decide⟩
private theorem exists_514 (hp1 : 514 % 2 = 1) (hp2 : 514 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 514)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 514 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_515 (hp1 : 515 % 2 = 1) (hp2 : 515 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 515)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 515 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨37, 14, 4, by decide, by decide, by decide⟩
private theorem exists_516 (hp1 : 516 % 2 = 1) (hp2 : 516 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 516)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 516 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_517 (hp1 : 517 % 2 = 1) (hp2 : 517 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 517)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 517 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨43, 12, 10, by decide, by decide, by decide⟩
private theorem exists_518 (hp1 : 518 % 2 = 1) (hp2 : 518 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 518)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 518 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_519 (hp1 : 519 % 2 = 1) (hp2 : 519 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 519)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 519 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 13, 3, by decide, by decide, by decide⟩
private theorem exists_520 (hp1 : 520 % 2 = 1) (hp2 : 520 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 520)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 520 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_521 (hp1 : 521 % 2 = 1) (hp2 : 521 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 521)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 521 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨59, 20, 8, by decide, by decide, by decide⟩
private theorem exists_522 (hp1 : 522 % 2 = 1) (hp2 : 522 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 522)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 522 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_523 (hp1 : 523 % 2 = 1) (hp2 : 523 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 523)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 523 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨42, 17, 1, by decide, by decide, by decide⟩
private theorem exists_524 (hp1 : 524 % 2 = 1) (hp2 : 524 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 524)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 524 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_525 (hp1 : 525 % 2 = 1) (hp2 : 525 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 525)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 525 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨70, 25, 5, by decide, by decide, by decide⟩
private theorem exists_526 (hp1 : 526 % 2 = 1) (hp2 : 526 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 526)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 526 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_527 (hp1 : 527 % 2 = 1) (hp2 : 527 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 527)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 527 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨23, 2, 0, by decide, by decide, by decide⟩
private theorem exists_528 (hp1 : 528 % 2 = 1) (hp2 : 528 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 528)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 528 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_529 (hp1 : 529 % 2 = 1) (hp2 : 529 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 529)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 529 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 12, 0, by decide, by decide, by decide⟩
private theorem exists_530 (hp1 : 530 % 2 = 1) (hp2 : 530 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 530)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 530 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_531 (hp1 : 531 % 2 = 1) (hp2 : 531 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 531)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 531 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨240, 51, 25, by decide, by decide, by decide⟩
private theorem exists_532 (hp1 : 532 % 2 = 1) (hp2 : 532 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 532)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 532 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_533 (hp1 : 533 % 2 = 1) (hp2 : 533 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 533)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 533 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨227, 44, 30, by decide, by decide, by decide⟩
private theorem exists_534 (hp1 : 534 % 2 = 1) (hp2 : 534 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 534)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 534 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_535 (hp1 : 535 % 2 = 1) (hp2 : 535 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 535)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 535 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨47, 18, 4, by decide, by decide, by decide⟩
private theorem exists_536 (hp1 : 536 % 2 = 1) (hp2 : 536 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 536)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 536 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_537 (hp1 : 537 % 2 = 1) (hp2 : 537 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 537)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 537 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨275, 52, 32, by decide, by decide, by decide⟩
private theorem exists_538 (hp1 : 538 % 2 = 1) (hp2 : 538 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 538)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 538 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_539 (hp1 : 539 % 2 = 1) (hp2 : 539 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 539)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 539 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨35, 14, 0, by decide, by decide, by decide⟩
private theorem exists_540 (hp1 : 540 % 2 = 1) (hp2 : 540 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 540)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 540 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_541 (hp1 : 541 % 2 = 1) (hp2 : 541 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 541)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 541 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_542 (hp1 : 542 % 2 = 1) (hp2 : 542 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 542)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 542 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_543 (hp1 : 543 % 2 = 1) (hp2 : 543 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 543)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 543 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 7, 3, by decide, by decide, by decide⟩
private theorem exists_544 (hp1 : 544 % 2 = 1) (hp2 : 544 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 544)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 544 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_545 (hp1 : 545 % 2 = 1) (hp2 : 545 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 545)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 545 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨83, 26, 10, by decide, by decide, by decide⟩
private theorem exists_546 (hp1 : 546 % 2 = 1) (hp2 : 546 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 546)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 546 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_547 (hp1 : 547 % 2 = 1) (hp2 : 547 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 547)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 547 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨150, 29, 27, by decide, by decide, by decide⟩
private theorem exists_548 (hp1 : 548 % 2 = 1) (hp2 : 548 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 548)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 548 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_549 (hp1 : 549 % 2 = 1) (hp2 : 549 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 549)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 549 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 9, 5, by decide, by decide, by decide⟩
private theorem exists_550 (hp1 : 550 % 2 = 1) (hp2 : 550 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 550)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 550 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_551 (hp1 : 551 % 2 = 1) (hp2 : 551 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 551)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 551 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨4151, 410, 0, by decide, by decide, by decide⟩
private theorem exists_552 (hp1 : 552 % 2 = 1) (hp2 : 552 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 552)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 552 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_553 (hp1 : 553 % 2 = 1) (hp2 : 553 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 553)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 553 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 6, 2, by decide, by decide, by decide⟩
private theorem exists_554 (hp1 : 554 % 2 = 1) (hp2 : 554 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 554)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 554 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_555 (hp1 : 555 % 2 = 1) (hp2 : 555 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 555)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 555 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨74, 19, 15, by decide, by decide, by decide⟩
private theorem exists_556 (hp1 : 556 % 2 = 1) (hp2 : 556 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 556)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 556 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_557 (hp1 : 557 % 2 = 1) (hp2 : 557 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 557)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 557 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨156, 43, 11, by decide, by decide, by decide⟩
private theorem exists_558 (hp1 : 558 % 2 = 1) (hp2 : 558 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 558)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 558 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_559 (hp1 : 559 % 2 = 1) (hp2 : 559 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 559)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 559 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 11, 1, by decide, by decide, by decide⟩
private theorem exists_560 (hp1 : 560 % 2 = 1) (hp2 : 560 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 560)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 560 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_561 (hp1 : 561 % 2 = 1) (hp2 : 561 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 561)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 561 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 10, 2, by decide, by decide, by decide⟩
private theorem exists_562 (hp1 : 562 % 2 = 1) (hp2 : 562 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 562)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 562 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_563 (hp1 : 563 % 2 = 1) (hp2 : 563 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 563)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 563 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨347, 62, 36, by decide, by decide, by decide⟩
private theorem exists_564 (hp1 : 564 % 2 = 1) (hp2 : 564 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 564)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 564 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_565 (hp1 : 565 % 2 = 1) (hp2 : 565 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 565)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 565 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨112, 33, 11, by decide, by decide, by decide⟩
private theorem exists_566 (hp1 : 566 % 2 = 1) (hp2 : 566 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 566)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 566 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_567 (hp1 : 567 % 2 = 1) (hp2 : 567 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 567)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 567 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨24, 3, 1, by decide, by decide, by decide⟩
private theorem exists_568 (hp1 : 568 % 2 = 1) (hp2 : 568 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 568)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 568 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_569 (hp1 : 569 % 2 = 1) (hp2 : 569 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 569)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 569 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨33, 10, 6, by decide, by decide, by decide⟩
private theorem exists_570 (hp1 : 570 % 2 = 1) (hp2 : 570 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 570)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 570 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_571 (hp1 : 571 % 2 = 1) (hp2 : 571 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 571)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 571 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 6, 0, by decide, by decide, by decide⟩
private theorem exists_572 (hp1 : 572 % 2 = 1) (hp2 : 572 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 572)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 572 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_573 (hp1 : 573 % 2 = 1) (hp2 : 573 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 573)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 573 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨40, 13, 7, by decide, by decide, by decide⟩
private theorem exists_574 (hp1 : 574 % 2 = 1) (hp2 : 574 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 574)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 574 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_575 (hp1 : 575 % 2 = 1) (hp2 : 575 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 575)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 575 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨48, 13, 11, by decide, by decide, by decide⟩
private theorem exists_576 (hp1 : 576 % 2 = 1) (hp2 : 576 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 576)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 576 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_577 (hp1 : 577 % 2 = 1) (hp2 : 577 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 577)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 577 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 8, 2, by decide, by decide, by decide⟩
private theorem exists_578 (hp1 : 578 % 2 = 1) (hp2 : 578 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 578)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 578 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_579 (hp1 : 579 % 2 = 1) (hp2 : 579 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 579)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 579 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨2378, 265, 71, by decide, by decide, by decide⟩
private theorem exists_580 (hp1 : 580 % 2 = 1) (hp2 : 580 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 580)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 580 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_581 (hp1 : 581 % 2 = 1) (hp2 : 581 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 581)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 581 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨88, 29, 7, by decide, by decide, by decide⟩
private theorem exists_582 (hp1 : 582 % 2 = 1) (hp2 : 582 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 582)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 582 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_583 (hp1 : 583 % 2 = 1) (hp2 : 583 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 583)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 583 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_584 (hp1 : 584 % 2 = 1) (hp2 : 584 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 584)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 584 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_585 (hp1 : 585 % 2 = 1) (hp2 : 585 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 585)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 585 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 7, 1, by decide, by decide, by decide⟩
private theorem exists_586 (hp1 : 586 % 2 = 1) (hp2 : 586 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 586)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 586 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_587 (hp1 : 587 % 2 = 1) (hp2 : 587 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 587)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 587 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨57, 22, 0, by decide, by decide, by decide⟩
private theorem exists_588 (hp1 : 588 % 2 = 1) (hp2 : 588 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 588)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 588 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_589 (hp1 : 589 % 2 = 1) (hp2 : 589 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 589)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 589 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨38, 15, 1, by decide, by decide, by decide⟩
private theorem exists_590 (hp1 : 590 % 2 = 1) (hp2 : 590 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 590)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 590 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_591 (hp1 : 591 % 2 = 1) (hp2 : 591 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 591)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 591 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 10, 0, by decide, by decide, by decide⟩
private theorem exists_592 (hp1 : 592 % 2 = 1) (hp2 : 592 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 592)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 592 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_593 (hp1 : 593 % 2 = 1) (hp2 : 593 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 593)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 593 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨63, 16, 14, by decide, by decide, by decide⟩
private theorem exists_594 (hp1 : 594 % 2 = 1) (hp2 : 594 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 594)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 594 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_595 (hp1 : 595 % 2 = 1) (hp2 : 595 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 595)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 595 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 9, 1, by decide, by decide, by decide⟩
private theorem exists_596 (hp1 : 596 % 2 = 1) (hp2 : 596 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 596)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 596 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_597 (hp1 : 597 % 2 = 1) (hp2 : 597 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 597)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 597 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 4, 2, by decide, by decide, by decide⟩
private theorem exists_598 (hp1 : 598 % 2 = 1) (hp2 : 598 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 598)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 598 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_599 (hp1 : 599 % 2 = 1) (hp2 : 599 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 599)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 599 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨40, 11, 9, by decide, by decide, by decide⟩
private theorem exists_600 (hp1 : 600 % 2 = 1) (hp2 : 600 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 600)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 600 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_601 (hp1 : 601 % 2 = 1) (hp2 : 601 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 601)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 601 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 8, 0, by decide, by decide, by decide⟩
private theorem exists_602 (hp1 : 602 % 2 = 1) (hp2 : 602 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 602)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 602 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_603 (hp1 : 603 % 2 = 1) (hp2 : 603 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 603)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 603 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 6, 4, by decide, by decide, by decide⟩
private theorem exists_604 (hp1 : 604 % 2 = 1) (hp2 : 604 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 604)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 604 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_605 (hp1 : 605 % 2 = 1) (hp2 : 605 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 605)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 605 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨82, 29, 1, by decide, by decide, by decide⟩
private theorem exists_606 (hp1 : 606 % 2 = 1) (hp2 : 606 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 606)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 606 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_607 (hp1 : 607 % 2 = 1) (hp2 : 607 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 607)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 607 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨1015, 138, 60, by decide, by decide, by decide⟩
private theorem exists_608 (hp1 : 608 % 2 = 1) (hp2 : 608 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 608)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 608 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_609 (hp1 : 609 % 2 = 1) (hp2 : 609 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 609)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 609 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 4, 0, by decide, by decide, by decide⟩
private theorem exists_610 (hp1 : 610 % 2 = 1) (hp2 : 610 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 610)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 610 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_611 (hp1 : 611 % 2 = 1) (hp2 : 611 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 611)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 611 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 5, 3, by decide, by decide, by decide⟩
private theorem exists_612 (hp1 : 612 % 2 = 1) (hp2 : 612 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 612)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 612 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_613 (hp1 : 613 % 2 = 1) (hp2 : 613 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 613)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 613 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨37, 12, 6, by decide, by decide, by decide⟩
private theorem exists_614 (hp1 : 614 % 2 = 1) (hp2 : 614 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 614)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 614 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_615 (hp1 : 615 % 2 = 1) (hp2 : 615 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 615)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 615 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨152, 43, 9, by decide, by decide, by decide⟩
private theorem exists_616 (hp1 : 616 % 2 = 1) (hp2 : 616 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 616)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 616 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_617 (hp1 : 617 % 2 = 1) (hp2 : 617 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 617)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 617 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 8, 4, by decide, by decide, by decide⟩
private theorem exists_618 (hp1 : 618 % 2 = 1) (hp2 : 618 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 618)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 618 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_619 (hp1 : 619 % 2 = 1) (hp2 : 619 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 619)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 619 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨58, 15, 13, by decide, by decide, by decide⟩
private theorem exists_620 (hp1 : 620 % 2 = 1) (hp2 : 620 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 620)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 620 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_621 (hp1 : 621 % 2 = 1) (hp2 : 621 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 621)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 621 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨33, 12, 2, by decide, by decide, by decide⟩
private theorem exists_622 (hp1 : 622 % 2 = 1) (hp2 : 622 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 622)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 622 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_623 (hp1 : 623 % 2 = 1) (hp2 : 623 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 623)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 623 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨25, 2, 0, by decide, by decide, by decide⟩
private theorem exists_624 (hp1 : 624 % 2 = 1) (hp2 : 624 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 624)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 624 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_625 (hp1 : 625 % 2 = 1) (hp2 : 625 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 625)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 625 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_626 (hp1 : 626 % 2 = 1) (hp2 : 626 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 626)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 626 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_627 (hp1 : 627 % 2 = 1) (hp2 : 627 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 627)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 627 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨173, 46, 12, by decide, by decide, by decide⟩
private theorem exists_628 (hp1 : 628 % 2 = 1) (hp2 : 628 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 628)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 628 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_629 (hp1 : 629 % 2 = 1) (hp2 : 629 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 629)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 629 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨90, 31, 1, by decide, by decide, by decide⟩
private theorem exists_630 (hp1 : 630 % 2 = 1) (hp2 : 630 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 630)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 630 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_631 (hp1 : 631 % 2 = 1) (hp2 : 631 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 631)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 631 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨102, 29, 13, by decide, by decide, by decide⟩
private theorem exists_632 (hp1 : 632 % 2 = 1) (hp2 : 632 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 632)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 632 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_633 (hp1 : 633 % 2 = 1) (hp2 : 633 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 633)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 633 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨43, 16, 4, by decide, by decide, by decide⟩
private theorem exists_634 (hp1 : 634 % 2 = 1) (hp2 : 634 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 634)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 634 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_635 (hp1 : 635 % 2 = 1) (hp2 : 635 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 635)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 635 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨44779, 1286, 1236, by decide, by decide, by decide⟩
private theorem exists_636 (hp1 : 636 % 2 = 1) (hp2 : 636 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 636)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 636 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_637 (hp1 : 637 % 2 = 1) (hp2 : 637 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 637)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 637 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨130, 39, 7, by decide, by decide, by decide⟩
private theorem exists_638 (hp1 : 638 % 2 = 1) (hp2 : 638 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 638)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 638 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_639 (hp1 : 639 % 2 = 1) (hp2 : 639 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 639)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 639 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨37, 10, 8, by decide, by decide, by decide⟩
private theorem exists_640 (hp1 : 640 % 2 = 1) (hp2 : 640 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 640)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 640 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_641 (hp1 : 641 % 2 = 1) (hp2 : 641 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 641)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 641 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨26, 5, 1, by decide, by decide, by decide⟩
private theorem exists_642 (hp1 : 642 % 2 = 1) (hp2 : 642 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 642)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 642 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_643 (hp1 : 643 % 2 = 1) (hp2 : 643 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 643)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 643 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨34, 9, 7, by decide, by decide, by decide⟩
private theorem exists_644 (hp1 : 644 % 2 = 1) (hp2 : 644 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 644)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 644 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_645 (hp1 : 645 % 2 = 1) (hp2 : 645 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 645)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 645 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨83, 28, 6, by decide, by decide, by decide⟩
private theorem exists_646 (hp1 : 646 % 2 = 1) (hp2 : 646 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 646)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 646 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_647 (hp1 : 647 % 2 = 1) (hp2 : 647 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 647)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 647 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨50, 17, 7, by decide, by decide, by decide⟩
private theorem exists_648 (hp1 : 648 % 2 = 1) (hp2 : 648 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 648)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 648 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_649 (hp1 : 649 % 2 = 1) (hp2 : 649 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 649)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 649 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨35, 12, 4, by decide, by decide, by decide⟩
private theorem exists_650 (hp1 : 650 % 2 = 1) (hp2 : 650 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 650)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 650 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_651 (hp1 : 651 % 2 = 1) (hp2 : 651 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 651)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 651 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 7, 3, by decide, by decide, by decide⟩
private theorem exists_652 (hp1 : 652 % 2 = 1) (hp2 : 652 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 652)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 652 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_653 (hp1 : 653 % 2 = 1) (hp2 : 653 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 653)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 653 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨457, 92, 14, by decide, by decide, by decide⟩
private theorem exists_654 (hp1 : 654 % 2 = 1) (hp2 : 654 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 654)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 654 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_655 (hp1 : 655 % 2 = 1) (hp2 : 655 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 655)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 655 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨40, 15, 3, by decide, by decide, by decide⟩
private theorem exists_656 (hp1 : 656 % 2 = 1) (hp2 : 656 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 656)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 656 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_657 (hp1 : 657 % 2 = 1) (hp2 : 657 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 657)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 657 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 6, 2, by decide, by decide, by decide⟩
private theorem exists_658 (hp1 : 658 % 2 = 1) (hp2 : 658 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 658)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 658 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_659 (hp1 : 659 % 2 = 1) (hp2 : 659 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 659)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 659 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨36, 13, 3, by decide, by decide, by decide⟩
private theorem exists_660 (hp1 : 660 % 2 = 1) (hp2 : 660 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 660)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 660 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_661 (hp1 : 661 % 2 = 1) (hp2 : 661 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 661)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 661 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨1154, 165, 41, by decide, by decide, by decide⟩
private theorem exists_662 (hp1 : 662 % 2 = 1) (hp2 : 662 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 662)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 662 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_663 (hp1 : 663 % 2 = 1) (hp2 : 663 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 663)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 663 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨119, 34, 12, by decide, by decide, by decide⟩
private theorem exists_664 (hp1 : 664 % 2 = 1) (hp2 : 664 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 664)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 664 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_665 (hp1 : 665 % 2 = 1) (hp2 : 665 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 665)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 665 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨49, 14, 10, by decide, by decide, by decide⟩
private theorem exists_666 (hp1 : 666 % 2 = 1) (hp2 : 666 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 666)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 666 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_667 (hp1 : 667 % 2 = 1) (hp2 : 667 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 667)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 667 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_668 (hp1 : 668 % 2 = 1) (hp2 : 668 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 668)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 668 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_669 (hp1 : 669 % 2 = 1) (hp2 : 669 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 669)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 669 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨88, 25, 13, by decide, by decide, by decide⟩
private theorem exists_670 (hp1 : 670 % 2 = 1) (hp2 : 670 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 670)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 670 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_671 (hp1 : 671 % 2 = 1) (hp2 : 671 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 671)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 671 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨790, 131, 25, by decide, by decide, by decide⟩
private theorem exists_672 (hp1 : 672 % 2 = 1) (hp2 : 672 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 672)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 672 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_673 (hp1 : 673 % 2 = 1) (hp2 : 673 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 673)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 673 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨32, 9, 5, by decide, by decide, by decide⟩
private theorem exists_674 (hp1 : 674 % 2 = 1) (hp2 : 674 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 674)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 674 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_675 (hp1 : 675 % 2 = 1) (hp2 : 675 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 675)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 675 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 6, 0, by decide, by decide, by decide⟩
private theorem exists_676 (hp1 : 676 % 2 = 1) (hp2 : 676 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 676)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 676 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_677 (hp1 : 677 % 2 = 1) (hp2 : 677 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 677)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 677 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨152, 41, 13, by decide, by decide, by decide⟩
private theorem exists_678 (hp1 : 678 % 2 = 1) (hp2 : 678 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 678)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 678 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_679 (hp1 : 679 % 2 = 1) (hp2 : 679 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 679)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 679 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨56, 21, 3, by decide, by decide, by decide⟩
private theorem exists_680 (hp1 : 680 % 2 = 1) (hp2 : 680 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 680)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 680 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_681 (hp1 : 681 % 2 = 1) (hp2 : 681 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 681)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 681 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 10, 2, by decide, by decide, by decide⟩
private theorem exists_682 (hp1 : 682 % 2 = 1) (hp2 : 682 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 682)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 682 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_683 (hp1 : 683 % 2 = 1) (hp2 : 683 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 683)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 683 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 7, 5, by decide, by decide, by decide⟩
private theorem exists_684 (hp1 : 684 % 2 = 1) (hp2 : 684 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 684)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 684 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_685 (hp1 : 685 % 2 = 1) (hp2 : 685 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 685)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 685 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨75, 20, 14, by decide, by decide, by decide⟩
private theorem exists_686 (hp1 : 686 % 2 = 1) (hp2 : 686 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 686)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 686 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_687 (hp1 : 687 % 2 = 1) (hp2 : 687 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 687)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 687 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨830, 127, 43, by decide, by decide, by decide⟩
private theorem exists_688 (hp1 : 688 % 2 = 1) (hp2 : 688 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 688)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 688 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_689 (hp1 : 689 % 2 = 1) (hp2 : 689 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 689)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 689 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 8, 2, by decide, by decide, by decide⟩
private theorem exists_690 (hp1 : 690 % 2 = 1) (hp2 : 690 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 690)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 690 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_691 (hp1 : 691 % 2 = 1) (hp2 : 691 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 691)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 691 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨166, 45, 11, by decide, by decide, by decide⟩
private theorem exists_692 (hp1 : 692 % 2 = 1) (hp2 : 692 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 692)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 692 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_693 (hp1 : 693 % 2 = 1) (hp2 : 693 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 693)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 693 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 7, 1, by decide, by decide, by decide⟩
private theorem exists_694 (hp1 : 694 % 2 = 1) (hp2 : 694 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 694)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 694 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_695 (hp1 : 695 % 2 = 1) (hp2 : 695 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 695)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 695 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨44, 17, 1, by decide, by decide, by decide⟩
private theorem exists_696 (hp1 : 696 % 2 = 1) (hp2 : 696 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 696)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 696 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_697 (hp1 : 697 % 2 = 1) (hp2 : 697 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 697)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 697 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨47, 18, 2, by decide, by decide, by decide⟩
private theorem exists_698 (hp1 : 698 % 2 = 1) (hp2 : 698 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 698)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 698 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_699 (hp1 : 699 % 2 = 1) (hp2 : 699 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 699)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 699 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨68, 25, 1, by decide, by decide, by decide⟩
private theorem exists_700 (hp1 : 700 % 2 = 1) (hp2 : 700 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 700)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 700 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_701 (hp1 : 701 % 2 = 1) (hp2 : 701 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 701)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 701 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 4, 2, by decide, by decide, by decide⟩
private theorem exists_702 (hp1 : 702 % 2 = 1) (hp2 : 702 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 702)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 702 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_703 (hp1 : 703 % 2 = 1) (hp2 : 703 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 703)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 703 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨55, 18, 8, by decide, by decide, by decide⟩
private theorem exists_704 (hp1 : 704 % 2 = 1) (hp2 : 704 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 704)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 704 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_705 (hp1 : 705 % 2 = 1) (hp2 : 705 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 705)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 705 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨35, 10, 6, by decide, by decide, by decide⟩
private theorem exists_706 (hp1 : 706 % 2 = 1) (hp2 : 706 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 706)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 706 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_707 (hp1 : 707 % 2 = 1) (hp2 : 707 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 707)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 707 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨38, 11, 7, by decide, by decide, by decide⟩
private theorem exists_708 (hp1 : 708 % 2 = 1) (hp2 : 708 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 708)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 708 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_709 (hp1 : 709 % 2 = 1) (hp2 : 709 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 709)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 709 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_710 (hp1 : 710 % 2 = 1) (hp2 : 710 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 710)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 710 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_711 (hp1 : 711 % 2 = 1) (hp2 : 711 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 711)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 711 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 9, 1, by decide, by decide, by decide⟩
private theorem exists_712 (hp1 : 712 % 2 = 1) (hp2 : 712 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 712)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 712 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_713 (hp1 : 713 % 2 = 1) (hp2 : 713 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 713)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 713 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 4, 0, by decide, by decide, by decide⟩
private theorem exists_714 (hp1 : 714 % 2 = 1) (hp2 : 714 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 714)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 714 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_715 (hp1 : 715 % 2 = 1) (hp2 : 715 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 715)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 715 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 6, 4, by decide, by decide, by decide⟩
private theorem exists_716 (hp1 : 716 % 2 = 1) (hp2 : 716 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 716)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 716 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_717 (hp1 : 717 % 2 = 1) (hp2 : 717 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 717)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 717 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨122, 31, 17, by decide, by decide, by decide⟩
private theorem exists_718 (hp1 : 718 % 2 = 1) (hp2 : 718 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 718)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 718 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_719 (hp1 : 719 % 2 = 1) (hp2 : 719 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 719)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 719 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 5, 3, by decide, by decide, by decide⟩
private theorem exists_720 (hp1 : 720 % 2 = 1) (hp2 : 720 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 720)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 720 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_721 (hp1 : 721 % 2 = 1) (hp2 : 721 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 721)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 721 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨46, 15, 7, by decide, by decide, by decide⟩
private theorem exists_722 (hp1 : 722 % 2 = 1) (hp2 : 722 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 722)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 722 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_723 (hp1 : 723 % 2 = 1) (hp2 : 723 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 723)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 723 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨56, 19, 7, by decide, by decide, by decide⟩
private theorem exists_724 (hp1 : 724 % 2 = 1) (hp2 : 724 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 724)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 724 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_725 (hp1 : 725 % 2 = 1) (hp2 : 725 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 725)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 725 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨65, 20, 10, by decide, by decide, by decide⟩
private theorem exists_726 (hp1 : 726 % 2 = 1) (hp2 : 726 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 726)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 726 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_727 (hp1 : 727 % 2 = 1) (hp2 : 727 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 727)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 727 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨27, 2, 0, by decide, by decide, by decide⟩
private theorem exists_728 (hp1 : 728 % 2 = 1) (hp2 : 728 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 728)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 728 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_729 (hp1 : 729 % 2 = 1) (hp2 : 729 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 729)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 729 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (show 3 ^ 6 ∣ 729 by decide) (hp3 3 (by decide))
private theorem exists_730 (hp1 : 730 % 2 = 1) (hp2 : 730 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 730)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 730 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_731 (hp1 : 731 % 2 = 1) (hp2 : 731 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 731)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 731 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨60, 19, 9, by decide, by decide, by decide⟩
private theorem exists_732 (hp1 : 732 % 2 = 1) (hp2 : 732 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 732)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 732 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_733 (hp1 : 733 % 2 = 1) (hp2 : 733 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 733)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 733 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨133, 36, 14, by decide, by decide, by decide⟩
private theorem exists_734 (hp1 : 734 % 2 = 1) (hp2 : 734 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 734)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 734 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_735 (hp1 : 735 % 2 = 1) (hp2 : 735 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 735)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 735 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨182, 49, 9, by decide, by decide, by decide⟩
private theorem exists_736 (hp1 : 736 % 2 = 1) (hp2 : 736 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 736)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 736 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_737 (hp1 : 737 % 2 = 1) (hp2 : 737 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 737)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 737 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨31, 8, 4, by decide, by decide, by decide⟩
private theorem exists_738 (hp1 : 738 % 2 = 1) (hp2 : 738 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 738)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 738 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_739 (hp1 : 739 % 2 = 1) (hp2 : 739 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 739)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 739 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨143, 30, 24, by decide, by decide, by decide⟩
private theorem exists_740 (hp1 : 740 % 2 = 1) (hp2 : 740 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 740)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 740 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_741 (hp1 : 741 % 2 = 1) (hp2 : 741 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 741)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 741 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨376, 55, 49, by decide, by decide, by decide⟩
private theorem exists_742 (hp1 : 742 % 2 = 1) (hp2 : 742 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 742)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 742 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_743 (hp1 : 743 % 2 = 1) (hp2 : 743 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 743)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 743 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨218, 41, 31, by decide, by decide, by decide⟩
private theorem exists_744 (hp1 : 744 % 2 = 1) (hp2 : 744 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 744)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 744 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_745 (hp1 : 745 % 2 = 1) (hp2 : 745 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 745)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 745 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨33, 8, 6, by decide, by decide, by decide⟩
private theorem exists_746 (hp1 : 746 % 2 = 1) (hp2 : 746 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 746)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 746 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_747 (hp1 : 747 % 2 = 1) (hp2 : 747 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 747)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 747 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨280, 67, 7, by decide, by decide, by decide⟩
private theorem exists_748 (hp1 : 748 % 2 = 1) (hp2 : 748 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 748)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 748 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_749 (hp1 : 749 % 2 = 1) (hp2 : 749 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 749)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 749 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 5, 1, by decide, by decide, by decide⟩
private theorem exists_750 (hp1 : 750 % 2 = 1) (hp2 : 750 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 750)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 750 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_751 (hp1 : 751 % 2 = 1) (hp2 : 751 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 751)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 751 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_752 (hp1 : 752 % 2 = 1) (hp2 : 752 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 752)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 752 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_753 (hp1 : 753 % 2 = 1) (hp2 : 753 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 753)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 753 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨47, 16, 6, by decide, by decide, by decide⟩
private theorem exists_754 (hp1 : 754 % 2 = 1) (hp2 : 754 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 754)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 754 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_755 (hp1 : 755 % 2 = 1) (hp2 : 755 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 755)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 755 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨86, 29, 5, by decide, by decide, by decide⟩
private theorem exists_756 (hp1 : 756 % 2 = 1) (hp2 : 756 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 756)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 756 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_757 (hp1 : 757 % 2 = 1) (hp2 : 757 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 757)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 757 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨36, 11, 5, by decide, by decide, by decide⟩
private theorem exists_758 (hp1 : 758 % 2 = 1) (hp2 : 758 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 758)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 758 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_759 (hp1 : 759 % 2 = 1) (hp2 : 759 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 759)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 759 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨551, 106, 8, by decide, by decide, by decide⟩
private theorem exists_760 (hp1 : 760 % 2 = 1) (hp2 : 760 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 760)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 760 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_761 (hp1 : 761 % 2 = 1) (hp2 : 761 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 761)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 761 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨61, 20, 8, by decide, by decide, by decide⟩
private theorem exists_762 (hp1 : 762 % 2 = 1) (hp2 : 762 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 762)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 762 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_763 (hp1 : 763 % 2 = 1) (hp2 : 763 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 763)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 763 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨42, 11, 9, by decide, by decide, by decide⟩
private theorem exists_764 (hp1 : 764 % 2 = 1) (hp2 : 764 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 764)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 764 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_765 (hp1 : 765 % 2 = 1) (hp2 : 765 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 765)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 765 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨39, 12, 6, by decide, by decide, by decide⟩
private theorem exists_766 (hp1 : 766 % 2 = 1) (hp2 : 766 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 766)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 766 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_767 (hp1 : 767 % 2 = 1) (hp2 : 767 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 767)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 767 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨30, 7, 3, by decide, by decide, by decide⟩
private theorem exists_768 (hp1 : 768 % 2 = 1) (hp2 : 768 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 768)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 768 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_769 (hp1 : 769 % 2 = 1) (hp2 : 769 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 769)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 769 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 6, 2, by decide, by decide, by decide⟩
private theorem exists_770 (hp1 : 770 % 2 = 1) (hp2 : 770 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 770)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 770 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_771 (hp1 : 771 % 2 = 1) (hp2 : 771 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 771)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 771 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨50, 13, 11, by decide, by decide, by decide⟩
private theorem exists_772 (hp1 : 772 % 2 = 1) (hp2 : 772 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 772)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 772 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_773 (hp1 : 773 % 2 = 1) (hp2 : 773 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 773)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 773 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨46, 17, 3, by decide, by decide, by decide⟩
private theorem exists_774 (hp1 : 774 % 2 = 1) (hp2 : 774 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 774)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 774 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_775 (hp1 : 775 % 2 = 1) (hp2 : 775 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 775)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 775 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨28, 3, 1, by decide, by decide, by decide⟩
private theorem exists_776 (hp1 : 776 % 2 = 1) (hp2 : 776 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 776)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 776 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_777 (hp1 : 777 % 2 = 1) (hp2 : 777 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 777)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 777 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨46, 13, 9, by decide, by decide, by decide⟩
private theorem exists_778 (hp1 : 778 % 2 = 1) (hp2 : 778 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 778)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 778 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_779 (hp1 : 779 % 2 = 1) (hp2 : 779 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 779)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 779 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨209, 38, 32, by decide, by decide, by decide⟩
private theorem exists_780 (hp1 : 780 % 2 = 1) (hp2 : 780 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 780)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 780 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_781 (hp1 : 781 % 2 = 1) (hp2 : 781 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 781)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 781 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨32, 9, 3, by decide, by decide, by decide⟩
private theorem exists_782 (hp1 : 782 % 2 = 1) (hp2 : 782 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 782)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 782 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_783 (hp1 : 783 % 2 = 1) (hp2 : 783 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 783)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 783 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨36, 9, 7, by decide, by decide, by decide⟩
private theorem exists_784 (hp1 : 784 % 2 = 1) (hp2 : 784 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 784)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 784 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_785 (hp1 : 785 % 2 = 1) (hp2 : 785 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 785)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 785 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨43, 14, 6, by decide, by decide, by decide⟩
private theorem exists_786 (hp1 : 786 % 2 = 1) (hp2 : 786 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 786)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 786 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_787 (hp1 : 787 % 2 = 1) (hp2 : 787 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 787)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 787 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨29, 6, 0, by decide, by decide, by decide⟩
private theorem exists_788 (hp1 : 788 % 2 = 1) (hp2 : 788 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 788)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 788 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_789 (hp1 : 789 % 2 = 1) (hp2 : 789 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 789)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 789 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨266, 61, 17, by decide, by decide, by decide⟩
private theorem exists_790 (hp1 : 790 % 2 = 1) (hp2 : 790 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 790)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 790 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_791 (hp1 : 791 % 2 = 1) (hp2 : 791 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 791)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 791 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨39, 10, 8, by decide, by decide, by decide⟩
private theorem exists_792 (hp1 : 792 % 2 = 1) (hp2 : 792 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 792)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 792 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_793 (hp1 : 793 % 2 = 1) (hp2 : 793 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 793)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 793 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd (by decide) hp2
private theorem exists_794 (hp1 : 794 % 2 = 1) (hp2 : 794 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 794)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 794 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_795 (hp1 : 795 % 2 = 1) (hp2 : 795 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 795)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 795 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨61, 22, 4, by decide, by decide, by decide⟩
private theorem exists_796 (hp1 : 796 % 2 = 1) (hp2 : 796 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 796)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 796 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_797 (hp1 : 797 % 2 = 1) (hp2 : 797 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 797)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 797 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨236, 41, 35, by decide, by decide, by decide⟩
private theorem exists_798 (hp1 : 798 % 2 = 1) (hp2 : 798 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 798)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 798 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_799 (hp1 : 799 % 2 = 1) (hp2 : 799 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 799)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 799 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact ⟨76, 21, 13, by decide, by decide, by decide⟩
private theorem exists_800 (hp1 : 800 % 2 = 1) (hp2 : 800 % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ 800)) : ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * 800 + s * (s ^ 2 + 3 * d ^ 2) :=
  by exact absurd hp1 (by decide)
private theorem exists_block_513_532 (n : ℕ) (hlo : 513 ≤ n) (hhi : n ≤ 532) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_513 hp1 hp2 hp3
  · exact exists_514 hp1 hp2 hp3
  · exact exists_515 hp1 hp2 hp3
  · exact exists_516 hp1 hp2 hp3
  · exact exists_517 hp1 hp2 hp3
  · exact exists_518 hp1 hp2 hp3
  · exact exists_519 hp1 hp2 hp3
  · exact exists_520 hp1 hp2 hp3
  · exact exists_521 hp1 hp2 hp3
  · exact exists_522 hp1 hp2 hp3
  · exact exists_523 hp1 hp2 hp3
  · exact exists_524 hp1 hp2 hp3
  · exact exists_525 hp1 hp2 hp3
  · exact exists_526 hp1 hp2 hp3
  · exact exists_527 hp1 hp2 hp3
  · exact exists_528 hp1 hp2 hp3
  · exact exists_529 hp1 hp2 hp3
  · exact exists_530 hp1 hp2 hp3
  · exact exists_531 hp1 hp2 hp3
  · exact exists_532 hp1 hp2 hp3
private theorem exists_block_533_552 (n : ℕ) (hlo : 533 ≤ n) (hhi : n ≤ 552) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_533 hp1 hp2 hp3
  · exact exists_534 hp1 hp2 hp3
  · exact exists_535 hp1 hp2 hp3
  · exact exists_536 hp1 hp2 hp3
  · exact exists_537 hp1 hp2 hp3
  · exact exists_538 hp1 hp2 hp3
  · exact exists_539 hp1 hp2 hp3
  · exact exists_540 hp1 hp2 hp3
  · exact exists_541 hp1 hp2 hp3
  · exact exists_542 hp1 hp2 hp3
  · exact exists_543 hp1 hp2 hp3
  · exact exists_544 hp1 hp2 hp3
  · exact exists_545 hp1 hp2 hp3
  · exact exists_546 hp1 hp2 hp3
  · exact exists_547 hp1 hp2 hp3
  · exact exists_548 hp1 hp2 hp3
  · exact exists_549 hp1 hp2 hp3
  · exact exists_550 hp1 hp2 hp3
  · exact exists_551 hp1 hp2 hp3
  · exact exists_552 hp1 hp2 hp3
private theorem exists_block_553_572 (n : ℕ) (hlo : 553 ≤ n) (hhi : n ≤ 572) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_553 hp1 hp2 hp3
  · exact exists_554 hp1 hp2 hp3
  · exact exists_555 hp1 hp2 hp3
  · exact exists_556 hp1 hp2 hp3
  · exact exists_557 hp1 hp2 hp3
  · exact exists_558 hp1 hp2 hp3
  · exact exists_559 hp1 hp2 hp3
  · exact exists_560 hp1 hp2 hp3
  · exact exists_561 hp1 hp2 hp3
  · exact exists_562 hp1 hp2 hp3
  · exact exists_563 hp1 hp2 hp3
  · exact exists_564 hp1 hp2 hp3
  · exact exists_565 hp1 hp2 hp3
  · exact exists_566 hp1 hp2 hp3
  · exact exists_567 hp1 hp2 hp3
  · exact exists_568 hp1 hp2 hp3
  · exact exists_569 hp1 hp2 hp3
  · exact exists_570 hp1 hp2 hp3
  · exact exists_571 hp1 hp2 hp3
  · exact exists_572 hp1 hp2 hp3
private theorem exists_block_573_592 (n : ℕ) (hlo : 573 ≤ n) (hhi : n ≤ 592) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_573 hp1 hp2 hp3
  · exact exists_574 hp1 hp2 hp3
  · exact exists_575 hp1 hp2 hp3
  · exact exists_576 hp1 hp2 hp3
  · exact exists_577 hp1 hp2 hp3
  · exact exists_578 hp1 hp2 hp3
  · exact exists_579 hp1 hp2 hp3
  · exact exists_580 hp1 hp2 hp3
  · exact exists_581 hp1 hp2 hp3
  · exact exists_582 hp1 hp2 hp3
  · exact exists_583 hp1 hp2 hp3
  · exact exists_584 hp1 hp2 hp3
  · exact exists_585 hp1 hp2 hp3
  · exact exists_586 hp1 hp2 hp3
  · exact exists_587 hp1 hp2 hp3
  · exact exists_588 hp1 hp2 hp3
  · exact exists_589 hp1 hp2 hp3
  · exact exists_590 hp1 hp2 hp3
  · exact exists_591 hp1 hp2 hp3
  · exact exists_592 hp1 hp2 hp3
private theorem exists_block_593_612 (n : ℕ) (hlo : 593 ≤ n) (hhi : n ≤ 612) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_593 hp1 hp2 hp3
  · exact exists_594 hp1 hp2 hp3
  · exact exists_595 hp1 hp2 hp3
  · exact exists_596 hp1 hp2 hp3
  · exact exists_597 hp1 hp2 hp3
  · exact exists_598 hp1 hp2 hp3
  · exact exists_599 hp1 hp2 hp3
  · exact exists_600 hp1 hp2 hp3
  · exact exists_601 hp1 hp2 hp3
  · exact exists_602 hp1 hp2 hp3
  · exact exists_603 hp1 hp2 hp3
  · exact exists_604 hp1 hp2 hp3
  · exact exists_605 hp1 hp2 hp3
  · exact exists_606 hp1 hp2 hp3
  · exact exists_607 hp1 hp2 hp3
  · exact exists_608 hp1 hp2 hp3
  · exact exists_609 hp1 hp2 hp3
  · exact exists_610 hp1 hp2 hp3
  · exact exists_611 hp1 hp2 hp3
  · exact exists_612 hp1 hp2 hp3
private theorem exists_block_613_632 (n : ℕ) (hlo : 613 ≤ n) (hhi : n ≤ 632) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_613 hp1 hp2 hp3
  · exact exists_614 hp1 hp2 hp3
  · exact exists_615 hp1 hp2 hp3
  · exact exists_616 hp1 hp2 hp3
  · exact exists_617 hp1 hp2 hp3
  · exact exists_618 hp1 hp2 hp3
  · exact exists_619 hp1 hp2 hp3
  · exact exists_620 hp1 hp2 hp3
  · exact exists_621 hp1 hp2 hp3
  · exact exists_622 hp1 hp2 hp3
  · exact exists_623 hp1 hp2 hp3
  · exact exists_624 hp1 hp2 hp3
  · exact exists_625 hp1 hp2 hp3
  · exact exists_626 hp1 hp2 hp3
  · exact exists_627 hp1 hp2 hp3
  · exact exists_628 hp1 hp2 hp3
  · exact exists_629 hp1 hp2 hp3
  · exact exists_630 hp1 hp2 hp3
  · exact exists_631 hp1 hp2 hp3
  · exact exists_632 hp1 hp2 hp3
private theorem exists_block_633_652 (n : ℕ) (hlo : 633 ≤ n) (hhi : n ≤ 652) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_633 hp1 hp2 hp3
  · exact exists_634 hp1 hp2 hp3
  · exact exists_635 hp1 hp2 hp3
  · exact exists_636 hp1 hp2 hp3
  · exact exists_637 hp1 hp2 hp3
  · exact exists_638 hp1 hp2 hp3
  · exact exists_639 hp1 hp2 hp3
  · exact exists_640 hp1 hp2 hp3
  · exact exists_641 hp1 hp2 hp3
  · exact exists_642 hp1 hp2 hp3
  · exact exists_643 hp1 hp2 hp3
  · exact exists_644 hp1 hp2 hp3
  · exact exists_645 hp1 hp2 hp3
  · exact exists_646 hp1 hp2 hp3
  · exact exists_647 hp1 hp2 hp3
  · exact exists_648 hp1 hp2 hp3
  · exact exists_649 hp1 hp2 hp3
  · exact exists_650 hp1 hp2 hp3
  · exact exists_651 hp1 hp2 hp3
  · exact exists_652 hp1 hp2 hp3
private theorem exists_block_653_672 (n : ℕ) (hlo : 653 ≤ n) (hhi : n ≤ 672) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_653 hp1 hp2 hp3
  · exact exists_654 hp1 hp2 hp3
  · exact exists_655 hp1 hp2 hp3
  · exact exists_656 hp1 hp2 hp3
  · exact exists_657 hp1 hp2 hp3
  · exact exists_658 hp1 hp2 hp3
  · exact exists_659 hp1 hp2 hp3
  · exact exists_660 hp1 hp2 hp3
  · exact exists_661 hp1 hp2 hp3
  · exact exists_662 hp1 hp2 hp3
  · exact exists_663 hp1 hp2 hp3
  · exact exists_664 hp1 hp2 hp3
  · exact exists_665 hp1 hp2 hp3
  · exact exists_666 hp1 hp2 hp3
  · exact exists_667 hp1 hp2 hp3
  · exact exists_668 hp1 hp2 hp3
  · exact exists_669 hp1 hp2 hp3
  · exact exists_670 hp1 hp2 hp3
  · exact exists_671 hp1 hp2 hp3
  · exact exists_672 hp1 hp2 hp3
private theorem exists_block_673_692 (n : ℕ) (hlo : 673 ≤ n) (hhi : n ≤ 692) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_673 hp1 hp2 hp3
  · exact exists_674 hp1 hp2 hp3
  · exact exists_675 hp1 hp2 hp3
  · exact exists_676 hp1 hp2 hp3
  · exact exists_677 hp1 hp2 hp3
  · exact exists_678 hp1 hp2 hp3
  · exact exists_679 hp1 hp2 hp3
  · exact exists_680 hp1 hp2 hp3
  · exact exists_681 hp1 hp2 hp3
  · exact exists_682 hp1 hp2 hp3
  · exact exists_683 hp1 hp2 hp3
  · exact exists_684 hp1 hp2 hp3
  · exact exists_685 hp1 hp2 hp3
  · exact exists_686 hp1 hp2 hp3
  · exact exists_687 hp1 hp2 hp3
  · exact exists_688 hp1 hp2 hp3
  · exact exists_689 hp1 hp2 hp3
  · exact exists_690 hp1 hp2 hp3
  · exact exists_691 hp1 hp2 hp3
  · exact exists_692 hp1 hp2 hp3
private theorem exists_block_693_712 (n : ℕ) (hlo : 693 ≤ n) (hhi : n ≤ 712) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_693 hp1 hp2 hp3
  · exact exists_694 hp1 hp2 hp3
  · exact exists_695 hp1 hp2 hp3
  · exact exists_696 hp1 hp2 hp3
  · exact exists_697 hp1 hp2 hp3
  · exact exists_698 hp1 hp2 hp3
  · exact exists_699 hp1 hp2 hp3
  · exact exists_700 hp1 hp2 hp3
  · exact exists_701 hp1 hp2 hp3
  · exact exists_702 hp1 hp2 hp3
  · exact exists_703 hp1 hp2 hp3
  · exact exists_704 hp1 hp2 hp3
  · exact exists_705 hp1 hp2 hp3
  · exact exists_706 hp1 hp2 hp3
  · exact exists_707 hp1 hp2 hp3
  · exact exists_708 hp1 hp2 hp3
  · exact exists_709 hp1 hp2 hp3
  · exact exists_710 hp1 hp2 hp3
  · exact exists_711 hp1 hp2 hp3
  · exact exists_712 hp1 hp2 hp3
private theorem exists_block_713_732 (n : ℕ) (hlo : 713 ≤ n) (hhi : n ≤ 732) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_713 hp1 hp2 hp3
  · exact exists_714 hp1 hp2 hp3
  · exact exists_715 hp1 hp2 hp3
  · exact exists_716 hp1 hp2 hp3
  · exact exists_717 hp1 hp2 hp3
  · exact exists_718 hp1 hp2 hp3
  · exact exists_719 hp1 hp2 hp3
  · exact exists_720 hp1 hp2 hp3
  · exact exists_721 hp1 hp2 hp3
  · exact exists_722 hp1 hp2 hp3
  · exact exists_723 hp1 hp2 hp3
  · exact exists_724 hp1 hp2 hp3
  · exact exists_725 hp1 hp2 hp3
  · exact exists_726 hp1 hp2 hp3
  · exact exists_727 hp1 hp2 hp3
  · exact exists_728 hp1 hp2 hp3
  · exact exists_729 hp1 hp2 hp3
  · exact exists_730 hp1 hp2 hp3
  · exact exists_731 hp1 hp2 hp3
  · exact exists_732 hp1 hp2 hp3
private theorem exists_block_733_752 (n : ℕ) (hlo : 733 ≤ n) (hhi : n ≤ 752) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_733 hp1 hp2 hp3
  · exact exists_734 hp1 hp2 hp3
  · exact exists_735 hp1 hp2 hp3
  · exact exists_736 hp1 hp2 hp3
  · exact exists_737 hp1 hp2 hp3
  · exact exists_738 hp1 hp2 hp3
  · exact exists_739 hp1 hp2 hp3
  · exact exists_740 hp1 hp2 hp3
  · exact exists_741 hp1 hp2 hp3
  · exact exists_742 hp1 hp2 hp3
  · exact exists_743 hp1 hp2 hp3
  · exact exists_744 hp1 hp2 hp3
  · exact exists_745 hp1 hp2 hp3
  · exact exists_746 hp1 hp2 hp3
  · exact exists_747 hp1 hp2 hp3
  · exact exists_748 hp1 hp2 hp3
  · exact exists_749 hp1 hp2 hp3
  · exact exists_750 hp1 hp2 hp3
  · exact exists_751 hp1 hp2 hp3
  · exact exists_752 hp1 hp2 hp3
private theorem exists_block_753_772 (n : ℕ) (hlo : 753 ≤ n) (hhi : n ≤ 772) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_753 hp1 hp2 hp3
  · exact exists_754 hp1 hp2 hp3
  · exact exists_755 hp1 hp2 hp3
  · exact exists_756 hp1 hp2 hp3
  · exact exists_757 hp1 hp2 hp3
  · exact exists_758 hp1 hp2 hp3
  · exact exists_759 hp1 hp2 hp3
  · exact exists_760 hp1 hp2 hp3
  · exact exists_761 hp1 hp2 hp3
  · exact exists_762 hp1 hp2 hp3
  · exact exists_763 hp1 hp2 hp3
  · exact exists_764 hp1 hp2 hp3
  · exact exists_765 hp1 hp2 hp3
  · exact exists_766 hp1 hp2 hp3
  · exact exists_767 hp1 hp2 hp3
  · exact exists_768 hp1 hp2 hp3
  · exact exists_769 hp1 hp2 hp3
  · exact exists_770 hp1 hp2 hp3
  · exact exists_771 hp1 hp2 hp3
  · exact exists_772 hp1 hp2 hp3
private theorem exists_block_773_792 (n : ℕ) (hlo : 773 ≤ n) (hhi : n ≤ 792) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_773 hp1 hp2 hp3
  · exact exists_774 hp1 hp2 hp3
  · exact exists_775 hp1 hp2 hp3
  · exact exists_776 hp1 hp2 hp3
  · exact exists_777 hp1 hp2 hp3
  · exact exists_778 hp1 hp2 hp3
  · exact exists_779 hp1 hp2 hp3
  · exact exists_780 hp1 hp2 hp3
  · exact exists_781 hp1 hp2 hp3
  · exact exists_782 hp1 hp2 hp3
  · exact exists_783 hp1 hp2 hp3
  · exact exists_784 hp1 hp2 hp3
  · exact exists_785 hp1 hp2 hp3
  · exact exists_786 hp1 hp2 hp3
  · exact exists_787 hp1 hp2 hp3
  · exact exists_788 hp1 hp2 hp3
  · exact exists_789 hp1 hp2 hp3
  · exact exists_790 hp1 hp2 hp3
  · exact exists_791 hp1 hp2 hp3
  · exact exists_792 hp1 hp2 hp3
private theorem exists_block_793_800 (n : ℕ) (hlo : 793 ≤ n) (hhi : n ≤ 800) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  interval_cases n
  · exact exists_793 hp1 hp2 hp3
  · exact exists_794 hp1 hp2 hp3
  · exact exists_795 hp1 hp2 hp3
  · exact exists_796 hp1 hp2 hp3
  · exact exists_797 hp1 hp2 hp3
  · exact exists_798 hp1 hp2 hp3
  · exact exists_799 hp1 hp2 hp3
  · exact exists_800 hp1 hp2 hp3

private theorem exists_of_range (n : ℕ) (hn : 512 < n) (hN : n ≤ 800) (hp1 : n % 2 = 1) (hp2 : n % 42 ≠ 37) (hp3 : (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n)) :
    ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2) := by
  rcases Nat.lt_or_ge n 533 with h533 | h533
  · exact exists_block_513_532 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h533) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 553 with h553 | h553
  · exact exists_block_533_552 n h533 (Nat.lt_succ_iff.mp h553) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 573 with h573 | h573
  · exact exists_block_553_572 n h553 (Nat.lt_succ_iff.mp h573) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 593 with h593 | h593
  · exact exists_block_573_592 n h573 (Nat.lt_succ_iff.mp h593) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 613 with h613 | h613
  · exact exists_block_593_612 n h593 (Nat.lt_succ_iff.mp h613) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 633 with h633 | h633
  · exact exists_block_613_632 n h613 (Nat.lt_succ_iff.mp h633) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 653 with h653 | h653
  · exact exists_block_633_652 n h633 (Nat.lt_succ_iff.mp h653) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 673 with h673 | h673
  · exact exists_block_653_672 n h653 (Nat.lt_succ_iff.mp h673) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 693 with h693 | h693
  · exact exists_block_673_692 n h673 (Nat.lt_succ_iff.mp h693) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 713 with h713 | h713
  · exact exists_block_693_712 n h693 (Nat.lt_succ_iff.mp h713) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 733 with h733 | h733
  · exact exists_block_713_732 n h713 (Nat.lt_succ_iff.mp h733) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 753 with h753 | h753
  · exact exists_block_733_752 n h733 (Nat.lt_succ_iff.mp h753) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 773 with h773 | h773
  · exact exists_block_753_772 n h753 (Nat.lt_succ_iff.mp h773) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 793 with h793 | h793
  · exact exists_block_773_792 n h773 (Nat.lt_succ_iff.mp h793) hp1 hp2 hp3
  exact exists_block_793_800 n h793 hN hp1 hp2 hp3

def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n ≤ 800 → n % 2 = 1 → n % 42 ≠ 37 → (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) → ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → n % 2 = 1 → n % 42 ≠ 37 → (∀ k : ℕ, 1 < k → ¬ k ^ 6 ∣ n) → ∃ x s d : ℕ, d < s ∧ s % 2 = d % 2 ∧ 4 * x ^ 2 = 4 * n + s * (s ^ 2 + 3 * d ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2 hp3
  exact exists_of_range n hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a266231_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 800 n with h | h
  · exact h2 n h hp1 hp2 hp3
  · exact h1 n hn h hp1 hp2 hp3

end OMA.R_oeis_a266231_R1_H2_R1_H2_R1
