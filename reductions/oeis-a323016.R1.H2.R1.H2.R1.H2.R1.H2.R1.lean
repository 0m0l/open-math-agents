import OMAReductions.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a323016.R1.H2.R1.H2.R1.H2.R1 at n = 670 (cases in [521, 670]). -/

namespace OMA.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_521 (_h4 : 4 ≤ 521) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 521 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 43, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (_h4 : 4 ≤ 522) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 522 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 79, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (_h4 : 4 ≤ 523) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 523 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 79, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (_h4 : 4 ≤ 524) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 524 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 79, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (_h4 : 4 ≤ 525) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 525 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 43, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (_h4 : 4 ≤ 526) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 526 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 79, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (_h4 : 4 ≤ 527) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 527 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 43, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (_h4 : 4 ≤ 528) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 528 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 79, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (_h4 : 4 ≤ 529) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 529 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 13, 79, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (_h4 : 4 ≤ 530) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 530 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 17, 23, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (_h4 : 4 ≤ 531) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 531 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 41, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (_h4 : 4 ≤ 532) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 532 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 29, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (_h4 : 4 ≤ 533) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 533 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 29, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (_h4 : 4 ≤ 534) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 534 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 29, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (_h4 : 4 ≤ 535) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 535 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 5, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (_h4 : 4 ≤ 536) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 536 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 7, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (_h4 : 4 ≤ 537) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 537 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 31, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (_h4 : 4 ≤ 538) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 538 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 31, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (_h4 : 4 ≤ 539) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 539 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (_h4 : 4 ≤ 540) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 540 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 11, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (_h4 : 4 ≤ 541) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 541 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 13, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (_h4 : 4 ≤ 542) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 542 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 71, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (_h4 : 4 ≤ 543) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 543 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 71, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (_h4 : 4 ≤ 544) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 544 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (_h4 : 4 ≤ 545) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 545 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 53, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (_h4 : 4 ≤ 546) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 546 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 17, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (_h4 : 4 ≤ 547) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 547 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 17, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (_h4 : 4 ≤ 548) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 548 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 53, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (_h4 : 4 ≤ 549) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 549 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 19, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (_h4 : 4 ≤ 550) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 550 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 19, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (_h4 : 4 ≤ 551) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 551 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 31, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (_h4 : 4 ≤ 552) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 552 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 17, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (_h4 : 4 ≤ 553) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 553 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 19, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (_h4 : 4 ≤ 554) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 554 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 37, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (_h4 : 4 ≤ 555) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 555 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 37, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (_h4 : 4 ≤ 556) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 556 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 23, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (_h4 : 4 ≤ 557) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 557 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 23, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (_h4 : 4 ≤ 558) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 558 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 37, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (_h4 : 4 ≤ 559) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 559 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 37, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (_h4 : 4 ≤ 560) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 560 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 23, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (_h4 : 4 ≤ 561) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 561 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (_h4 : 4 ≤ 562) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 562 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 53, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (_h4 : 4 ≤ 563) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 563 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 19, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (_h4 : 4 ≤ 564) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 564 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 19, 19, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (_h4 : 4 ≤ 565) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 565 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 53, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (_h4 : 4 ≤ 566) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 566 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 29, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (_h4 : 4 ≤ 567) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 567 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 41, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (_h4 : 4 ≤ 568) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 568 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 41, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (_h4 : 4 ≤ 569) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 569 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 29, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (_h4 : 4 ≤ 570) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 570 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 29, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (_h4 : 4 ≤ 571) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 571 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 47, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (_h4 : 4 ≤ 572) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 572 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 59, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (_h4 : 4 ≤ 573) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 573 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 59, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (_h4 : 4 ≤ 574) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 574 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 31, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (_h4 : 4 ≤ 575) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 575 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 31, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (_h4 : 4 ≤ 576) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 576 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 83, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (_h4 : 4 ≤ 577) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 577 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 83, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (_h4 : 4 ≤ 578) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 578 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 31, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (_h4 : 4 ≤ 579) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 579 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 31, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (_h4 : 4 ≤ 580) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 580 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 83, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (_h4 : 4 ≤ 581) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 581 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 67, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (_h4 : 4 ≤ 582) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 582 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 61, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (_h4 : 4 ≤ 583) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 583 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 61, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (_h4 : 4 ≤ 584) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 584 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 61, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (_h4 : 4 ≤ 585) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 585 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 67, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (_h4 : 4 ≤ 586) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 586 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 61, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (_h4 : 4 ≤ 587) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 587 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 67, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (_h4 : 4 ≤ 588) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 588 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 61, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (_h4 : 4 ≤ 589) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 589 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 47, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (_h4 : 4 ≤ 590) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 590 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 47, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (_h4 : 4 ≤ 591) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 591 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 37, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (_h4 : 4 ≤ 592) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 592 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 79, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (_h4 : 4 ≤ 593) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 593 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 79, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (_h4 : 4 ≤ 594) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 594 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 79, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (_h4 : 4 ≤ 595) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 595 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 37, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (_h4 : 4 ≤ 596) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 596 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (_h4 : 4 ≤ 597) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 597 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 53, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (_h4 : 4 ≤ 598) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 598 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 79, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (_h4 : 4 ≤ 599) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 599 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 61, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (_h4 : 4 ≤ 600) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 600 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 61, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (_h4 : 4 ≤ 601) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 601 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 29, 41, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (_h4 : 4 ≤ 602) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 602 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 53, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (_h4 : 4 ≤ 603) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 603 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 61, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (_h4 : 4 ≤ 604) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 604 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 41, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (_h4 : 4 ≤ 605) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 605 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 41, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (_h4 : 4 ≤ 606) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 606 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 79, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (_h4 : 4 ≤ 607) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 607 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 17, 53, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (_h4 : 4 ≤ 608) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 608 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 41, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (_h4 : 4 ≤ 609) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 609 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 41, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (_h4 : 4 ≤ 610) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 610 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 41, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (_h4 : 4 ≤ 611) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 611 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 43, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (_h4 : 4 ≤ 612) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 612 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 43, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (_h4 : 4 ≤ 613) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 613 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 61, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (_h4 : 4 ≤ 614) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 614 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (_h4 : 4 ≤ 615) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 615 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 53, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (_h4 : 4 ≤ 616) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 616 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (_h4 : 4 ≤ 617) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 617 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (_h4 : 4 ≤ 618) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 618 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 53, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (_h4 : 4 ≤ 619) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 619 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 83, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (_h4 : 4 ≤ 620) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 620 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 83, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (_h4 : 4 ≤ 621) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 621 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 31, 61, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (_h4 : 4 ≤ 622) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 622 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 73, 97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (_h4 : 4 ≤ 623) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 623 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 83, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (_h4 : 4 ≤ 624) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 624 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 59, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (_h4 : 4 ≤ 625) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 625 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 59, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (_h4 : 4 ≤ 626) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 626 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (_h4 : 4 ≤ 627) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 627 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (_h4 : 4 ≤ 628) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 628 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 59, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (_h4 : 4 ≤ 629) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 629 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 59, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (_h4 : 4 ≤ 630) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 630 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (_h4 : 4 ≤ 631) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 631 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (_h4 : 4 ≤ 632) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 632 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 67, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (_h4 : 4 ≤ 633) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 633 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 19, 83, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (_h4 : 4 ≤ 634) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 634 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 61, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (_h4 : 4 ≤ 635) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 635 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 61, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (_h4 : 4 ≤ 636) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 636 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 41, 41, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (_h4 : 4 ≤ 637) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 637 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (_h4 : 4 ≤ 638) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 638 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (_h4 : 4 ≤ 639) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 639 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (_h4 : 4 ≤ 640) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 640 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 61, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (_h4 : 4 ≤ 641) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 641 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 71, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (_h4 : 4 ≤ 642) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 642 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (_h4 : 4 ≤ 643) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 643 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (_h4 : 4 ≤ 644) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 644 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (_h4 : 4 ≤ 645) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 645 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 17, 61, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (_h4 : 4 ≤ 646) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 646 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (_h4 : 4 ≤ 647) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 647 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 23, 47, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (_h4 : 4 ≤ 648) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 648 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 59, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (_h4 : 4 ≤ 649) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 649 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 73, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (_h4 : 4 ≤ 650) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 650 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 73, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (_h4 : 4 ≤ 651) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 651 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 53, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (_h4 : 4 ≤ 652) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 652 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 61, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (_h4 : 4 ≤ 653) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 653 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 61, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (_h4 : 4 ≤ 654) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 654 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 71, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (_h4 : 4 ≤ 655) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 655 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 71, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (_h4 : 4 ≤ 656) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 656 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 61, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (_h4 : 4 ≤ 657) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 657 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 53, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (_h4 : 4 ≤ 658) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 658 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 71, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (_h4 : 4 ≤ 659) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 659 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 11, 71, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (_h4 : 4 ≤ 660) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 660 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 71, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (_h4 : 4 ≤ 661) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 661 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 41, 79, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (_h4 : 4 ≤ 662) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 662 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 89, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (_h4 : 4 ≤ 663) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 663 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 89, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (_h4 : 4 ≤ 664) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 664 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 7, 89, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (_h4 : 4 ≤ 665) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 665 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 17, 71, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (_h4 : 4 ≤ 666) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 666 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 5, 67, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (_h4 : 4 ≤ 667) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 667 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 7, 67, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (_h4 : 4 ≤ 668) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 668 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 13, 89, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (_h4 : 4 ≤ 669) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 669 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨7, 13, 89, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (_h4 : 4 ≤ 670) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * 670 + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 :=
  ⟨5, 11, 67, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_521_545 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 545) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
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
private theorem block_546_570 (n : ℕ) (hlo : 546 ≤ n) (hhi : n ≤ 570) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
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
private theorem block_571_595 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 595) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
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
private theorem block_596_620 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 620) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  interval_cases n
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0

private theorem of_range (n : ℕ) (hlo : 521 ≤ n) (hN : n ≤ 670) (h0 : 4 ≤ n) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 := by
  rcases Nat.lt_or_ge n 546 with h546 | h546
  · exact block_521_545 n hlo (Nat.lt_succ_iff.mp h546) h0
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact block_546_570 n h546 (Nat.lt_succ_iff.mp h571) h0
  rcases Nat.lt_or_ge n 596 with h596 | h596
  · exact block_571_595 n h571 (Nat.lt_succ_iff.mp h596) h0
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact block_596_620 n h596 (Nat.lt_succ_iff.mp h621) h0
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n h621 (Nat.lt_succ_iff.mp h646) h0
  exact block_646_670 n h646 hN h0

def H1 : Prop := ∀ n : ℕ, 520 < n → n ≤ 670 → 4 ≤ n → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

def H2 : Prop := ∀ n : ℕ, 670 < n → 4 ≤ n → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ 5 ≤ p ∧ 5 ≤ q ∧ 5 ≤ r ∧ 5 ≤ s ∧ 24 * n + 4 = p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 521 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 670
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a323016_R1_H2_R1_H2_R1_H2_R1_H2_R1
