import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (h0 : 0 < 501) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 501 :=
  ⟨0, 0, 4, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (h0 : 0 < 502) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 502 :=
  ⟨0, 1, 4, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (h0 : 0 < 503) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 503 :=
  ⟨0, 3, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (h0 : 0 < 504) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 504 :=
  ⟨1, 0, 2, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (h0 : 0 < 505) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 505 :=
  ⟨0, 2, 4, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (h0 : 0 < 506) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 506 :=
  ⟨0, 0, 8, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (h0 : 0 < 507) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 507 :=
  ⟨0, 1, 8, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (h0 : 0 < 508) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 508 :=
  ⟨0, 5, 11, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (h0 : 0 < 509) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 509 :=
  ⟨1, 0, 4, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (h0 : 0 < 510) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 510 :=
  ⟨0, 0, 5, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (h0 : 0 < 511) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 511 :=
  ⟨0, 1, 5, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (h0 : 0 < 512) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 512 :=
  ⟨4, 0, 0, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (h0 : 0 < 513) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 513 :=
  ⟨0, 0, 16, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (h0 : 0 < 514) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 514 :=
  ⟨0, 1, 16, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (h0 : 0 < 515) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 515 :=
  ⟨0, 0, 15, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (h0 : 0 < 516) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 516 :=
  ⟨0, 1, 15, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (h0 : 0 < 517) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 517 :=
  ⟨0, 2, 16, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (h0 : 0 < 518) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 518 :=
  ⟨0, 6, 9, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (h0 : 0 < 519) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 519 :=
  ⟨0, 2, 15, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (h0 : 0 < 520) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 520 :=
  ⟨1, 1, 8, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (h0 : 0 < 521) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 521 :=
  ⟨0, 0, 6, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (h0 : 0 < 522) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 522 :=
  ⟨0, 0, 11, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (h0 : 0 < 523) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 523 :=
  ⟨0, 0, 9, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (h0 : 0 < 524) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 524 :=
  ⟨0, 1, 9, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (h0 : 0 < 525) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 525 :=
  ⟨0, 2, 6, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (h0 : 0 < 526) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 526 :=
  ⟨0, 2, 11, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (h0 : 0 < 527) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 527 :=
  ⟨0, 2, 9, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (h0 : 0 < 528) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 528 :=
  ⟨1, 1, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (h0 : 0 < 529) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 529 :=
  ⟨0, 4, 16, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (h0 : 0 < 530) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 530 :=
  ⟨0, 0, 0, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (h0 : 0 < 531) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 531 :=
  ⟨0, 0, 1, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (h0 : 0 < 532) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 532 :=
  ⟨0, 1, 1, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (h0 : 0 < 533) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 533 :=
  ⟨0, 8, 12, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (h0 : 0 < 534) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 534 :=
  ⟨0, 0, 2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (h0 : 0 < 535) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 535 :=
  ⟨0, 1, 2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (h0 : 0 < 536) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 536 :=
  ⟨1, 4, 6, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (h0 : 0 < 537) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 537 :=
  ⟨0, 4, 6, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (h0 : 0 < 538) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 538 :=
  ⟨0, 2, 2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (h0 : 0 < 539) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 539 :=
  ⟨0, 0, 3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (h0 : 0 < 540) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 540 :=
  ⟨0, 1, 3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (h0 : 0 < 541) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 541 :=
  ⟨1, 1, 1, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (h0 : 0 < 542) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 542 :=
  ⟨0, 0, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (h0 : 0 < 543) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 543 :=
  ⟨0, 1, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (h0 : 0 < 544) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 544 :=
  ⟨2, 1, 4, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (h0 : 0 < 545) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 545 :=
  ⟨0, 0, 12, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (h0 : 0 < 546) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 546 :=
  ⟨0, 0, 4, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (h0 : 0 < 547) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 547 :=
  ⟨0, 1, 4, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (h0 : 0 < 548) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 548 :=
  ⟨0, 3, 3, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (h0 : 0 < 549) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 549 :=
  ⟨0, 0, 8, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (h0 : 0 < 550) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 550 :=
  ⟨0, 0, 15, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (h0 : 0 < 551) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 551 :=
  ⟨0, 1, 15, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (h0 : 0 < 552) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 552 :=
  ⟨1, 0, 4, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (h0 : 0 < 553) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 553 :=
  ⟨0, 2, 8, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (h0 : 0 < 554) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 554 :=
  ⟨0, 2, 15, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (h0 : 0 < 555) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 555 :=
  ⟨0, 0, 5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (h0 : 0 < 556) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 556 :=
  ⟨0, 1, 5, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (h0 : 0 < 557) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 557 :=
  ⟨0, 6, 6, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (h0 : 0 < 558) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 558 :=
  ⟨0, 0, 14, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (h0 : 0 < 559) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 559 :=
  ⟨0, 1, 14, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (h0 : 0 < 560) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 560 :=
  ⟨1, 3, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (h0 : 0 < 561) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 561 :=
  ⟨0, 4, 12, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (h0 : 0 < 562) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 562 :=
  ⟨0, 2, 14, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (h0 : 0 < 563) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 563 :=
  ⟨0, 0, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (h0 : 0 < 564) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 564 :=
  ⟨0, 1, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (h0 : 0 < 565) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 565 :=
  ⟨0, 4, 8, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (h0 : 0 < 566) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 566 :=
  ⟨0, 0, 6, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (h0 : 0 < 567) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 567 :=
  ⟨0, 1, 6, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (h0 : 0 < 568) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 568 :=
  ⟨1, 2, 4, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (h0 : 0 < 569) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 569 :=
  ⟨0, 10, 12, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (h0 : 0 < 570) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 570 :=
  ⟨0, 0, 13, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (h0 : 0 < 571) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 571 :=
  ⟨0, 1, 13, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (h0 : 0 < 572) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 572 :=
  ⟨0, 3, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (h0 : 0 < 573) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 573 :=
  ⟨1, 0, 10, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (h0 : 0 < 574) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 574 :=
  ⟨0, 2, 13, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (h0 : 0 < 575) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 575 :=
  ⟨0, 3, 6, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (h0 : 0 < 576) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 576 :=
  ⟨2, 1, 3, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (h0 : 0 < 577) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 577 :=
  ⟨0, 0, 0, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (h0 : 0 < 578) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 578 :=
  ⟨0, 0, 1, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (h0 : 0 < 579) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 579 :=
  ⟨0, 0, 7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (h0 : 0 < 580) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 580 :=
  ⟨0, 1, 7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (h0 : 0 < 581) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 581 :=
  ⟨0, 0, 2, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (h0 : 0 < 582) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 582 :=
  ⟨0, 1, 2, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (h0 : 0 < 583) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 583 :=
  ⟨0, 2, 7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (h0 : 0 < 584) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 584 :=
  ⟨1, 0, 1, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (h0 : 0 < 585) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 585 :=
  ⟨0, 0, 10, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (h0 : 0 < 586) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 586 :=
  ⟨0, 0, 3, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (h0 : 0 < 587) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 587 :=
  ⟨0, 0, 15, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (h0 : 0 < 588) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 588 :=
  ⟨0, 1, 15, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (h0 : 0 < 589) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 589 :=
  ⟨0, 2, 10, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (h0 : 0 < 590) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 590 :=
  ⟨0, 2, 3, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (h0 : 0 < 591) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 591 :=
  ⟨0, 2, 15, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (h0 : 0 < 592) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 592 :=
  ⟨1, 1, 5, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (h0 : 0 < 593) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 593 :=
  ⟨0, 0, 4, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (h0 : 0 < 594) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 594 :=
  ⟨0, 0, 8, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (h0 : 0 < 595) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 595 :=
  ⟨0, 1, 8, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (h0 : 0 < 596) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 596 :=
  ⟨0, 3, 15, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (h0 : 0 < 597) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 597 :=
  ⟨0, 0, 14, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (h0 : 0 < 598) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 598 :=
  ⟨0, 1, 14, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (h0 : 0 < 599) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 599 :=
  ⟨0, 6, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (h0 : 0 < 600) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 600 :=
  ⟨1, 0, 7, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (h0 : 0 < 601) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 601 :=
  ⟨0, 2, 14, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (h0 : 0 < 602) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 602 :=
  ⟨0, 0, 5, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (h0 : 0 < 603) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 603 :=
  ⟨0, 1, 5, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (h0 : 0 < 604) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 604 :=
  ⟨0, 5, 7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (h0 : 0 < 605) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 605 :=
  ⟨1, 2, 6, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (h0 : 0 < 606) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 606 :=
  ⟨0, 0, 11, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (h0 : 0 < 607) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 607 :=
  ⟨0, 1, 11, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (h0 : 0 < 608) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 608 :=
  ⟨2, 0, 1, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (h0 : 0 < 609) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 609 :=
  ⟨0, 4, 4, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (h0 : 0 < 610) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 610 :=
  ⟨0, 2, 11, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (h0 : 0 < 611) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 611 :=
  ⟨0, 0, 9, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (h0 : 0 < 612) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 612 :=
  ⟨0, 1, 9, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (h0 : 0 < 613) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 613 :=
  ⟨0, 0, 6, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (h0 : 0 < 614) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 614 :=
  ⟨0, 0, 17, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (h0 : 0 < 615) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 615 :=
  ⟨0, 1, 17, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (h0 : 0 < 616) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 616 :=
  ⟨1, 0, 3, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (h0 : 0 < 617) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 617 :=
  ⟨0, 2, 6, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (h0 : 0 < 618) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 618 :=
  ⟨0, 0, 16, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (h0 : 0 < 619) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 619 :=
  ⟨0, 1, 16, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (h0 : 0 < 620) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 620 :=
  ⟨0, 3, 9, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (h0 : 0 < 621) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 621 :=
  ⟨0, 6, 10, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (h0 : 0 < 622) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 622 :=
  ⟨0, 2, 16, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (h0 : 0 < 623) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 623 :=
  ⟨0, 3, 17, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (h0 : 0 < 624) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 624 :=
  ⟨1, 3, 5, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (h0 : 0 < 625) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 625 :=
  ⟨1, 1, 8, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (h0 : 0 < 626) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 626 :=
  ⟨0, 0, 0, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (h0 : 0 < 627) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 627 :=
  ⟨0, 0, 1, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (h0 : 0 < 628) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 628 :=
  ⟨0, 1, 1, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (h0 : 0 < 629) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 629 :=
  ⟨0, 0, 12, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (h0 : 0 < 630) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 630 :=
  ⟨0, 0, 2, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (h0 : 0 < 631) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 631 :=
  ⟨0, 1, 2, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (h0 : 0 < 632) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 632 :=
  ⟨1, 0, 6, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (h0 : 0 < 633) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 633 :=
  ⟨0, 2, 12, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (h0 : 0 < 634) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 634 :=
  ⟨0, 2, 2, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (h0 : 0 < 635) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 635 :=
  ⟨0, 0, 3, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (h0 : 0 < 636) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 636 :=
  ⟨0, 1, 3, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (h0 : 0 < 637) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 637 :=
  ⟨1, 1, 1, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (h0 : 0 < 638) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 638 :=
  ⟨0, 0, 14, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (h0 : 0 < 639) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 639 :=
  ⟨0, 1, 14, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (h0 : 0 < 640) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 640 :=
  ⟨3, 0, 0, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (h0 : 0 < 641) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 641 :=
  ⟨0, 0, 8, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (h0 : 0 < 642) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 642 :=
  ⟨0, 0, 4, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (h0 : 0 < 643) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 643 :=
  ⟨0, 1, 4, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (h0 : 0 < 644) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 644 :=
  ⟨0, 3, 3, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (h0 : 0 < 645) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 645 :=
  ⟨0, 2, 8, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (h0 : 0 < 646) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 646 :=
  ⟨0, 2, 4, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (h0 : 0 < 647) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 647 :=
  ⟨0, 3, 14, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (h0 : 0 < 648) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 648 :=
  ⟨1, 1, 4, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (h0 : 0 < 649) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 649 :=
  ⟨0, 0, 18, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (h0 : 0 < 650) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 650 :=
  ⟨0, 1, 18, 18, by norm_num, by norm_num, by norm_num⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 n h626 hN h0

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 650 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1
