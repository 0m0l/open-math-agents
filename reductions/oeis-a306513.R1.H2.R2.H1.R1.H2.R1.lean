import OMAReductions.R_oeis_a306513_R1_H2_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H1.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1

private theorem exists_501 (ho : Odd 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 501 + 2 :=
  ⟨7, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (ho : Odd 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 502 + 2 :=
  absurd ho (by decide)
private theorem exists_503 (ho : Odd 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 503 + 2 :=
  ⟨11, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (ho : Odd 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 504 + 2 :=
  absurd ho (by decide)
private theorem exists_505 (ho : Odd 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 505 + 2 :=
  ⟨3, 1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (ho : Odd 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 506 + 2 :=
  absurd ho (by decide)
private theorem exists_507 (ho : Odd 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 507 + 2 :=
  ⟨3, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (ho : Odd 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 508 + 2 :=
  absurd ho (by decide)
private theorem exists_509 (ho : Odd 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 509 + 2 :=
  ⟨7, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (ho : Odd 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 510 + 2 :=
  absurd ho (by decide)
private theorem exists_511 (ho : Odd 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 511 + 2 :=
  ⟨3, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (ho : Odd 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 512 + 2 :=
  absurd ho (by decide)
private theorem exists_513 (ho : Odd 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 513 + 2 :=
  ⟨7, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (ho : Odd 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 514 + 2 :=
  absurd ho (by decide)
private theorem exists_515 (ho : Odd 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 515 + 2 :=
  ⟨11, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (ho : Odd 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 516 + 2 :=
  absurd ho (by decide)
private theorem exists_517 (ho : Odd 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 517 + 2 :=
  ⟨3, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (ho : Odd 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 518 + 2 :=
  absurd ho (by decide)
private theorem exists_519 (ho : Odd 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 519 + 2 :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (ho : Odd 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 520 + 2 :=
  absurd ho (by decide)
private theorem exists_521 (ho : Odd 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 521 + 2 :=
  ⟨5, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (ho : Odd 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 522 + 2 :=
  absurd ho (by decide)
private theorem exists_523 (ho : Odd 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 523 + 2 :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (ho : Odd 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 524 + 2 :=
  absurd ho (by decide)
private theorem exists_525 (ho : Odd 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 525 + 2 :=
  ⟨3, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (ho : Odd 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 526 + 2 :=
  absurd ho (by decide)
private theorem exists_527 (ho : Odd 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 527 + 2 :=
  ⟨5, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (ho : Odd 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 528 + 2 :=
  absurd ho (by decide)
private theorem exists_529 (ho : Odd 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 529 + 2 :=
  ⟨11, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (ho : Odd 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 530 + 2 :=
  absurd ho (by decide)
private theorem exists_531 (ho : Odd 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 531 + 2 :=
  ⟨3, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (ho : Odd 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 532 + 2 :=
  absurd ho (by decide)
private theorem exists_533 (ho : Odd 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 533 + 2 :=
  ⟨5, 1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (ho : Odd 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 534 + 2 :=
  absurd ho (by decide)
private theorem exists_535 (ho : Odd 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 535 + 2 :=
  ⟨3, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (ho : Odd 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 536 + 2 :=
  absurd ho (by decide)
private theorem exists_537 (ho : Odd 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 537 + 2 :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (ho : Odd 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 538 + 2 :=
  absurd ho (by decide)
private theorem exists_539 (ho : Odd 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 539 + 2 :=
  ⟨11, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (ho : Odd 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 540 + 2 :=
  absurd ho (by decide)
private theorem exists_541 (ho : Odd 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 541 + 2 :=
  ⟨23, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (ho : Odd 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 542 + 2 :=
  absurd ho (by decide)
private theorem exists_543 (ho : Odd 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 543 + 2 :=
  ⟨19, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (ho : Odd 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 544 + 2 :=
  absurd ho (by decide)
private theorem exists_545 (ho : Odd 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 545 + 2 :=
  ⟨5, 1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (ho : Odd 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 546 + 2 :=
  absurd ho (by decide)
private theorem exists_547 (ho : Odd 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 547 + 2 :=
  ⟨3, 1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (ho : Odd 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 548 + 2 :=
  absurd ho (by decide)
private theorem exists_549 (ho : Odd 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 549 + 2 :=
  ⟨3, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (ho : Odd 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 550 + 2 :=
  absurd ho (by decide)
private theorem exists_551 (ho : Odd 551) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 551 + 2 :=
  ⟨7, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (ho : Odd 552) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 552 + 2 :=
  absurd ho (by decide)
private theorem exists_553 (ho : Odd 553) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 553 + 2 :=
  ⟨5, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (ho : Odd 554) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 554 + 2 :=
  absurd ho (by decide)
private theorem exists_555 (ho : Odd 555) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 555 + 2 :=
  ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (ho : Odd 556) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 556 + 2 :=
  absurd ho (by decide)
private theorem exists_557 (ho : Odd 557) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 557 + 2 :=
  ⟨7, 1109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (ho : Odd 558) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 558 + 2 :=
  absurd ho (by decide)
private theorem exists_559 (ho : Odd 559) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 559 + 2 :=
  ⟨3, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (ho : Odd 560) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 560 + 2 :=
  absurd ho (by decide)
private theorem exists_561 (ho : Odd 561) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 561 + 2 :=
  ⟨7, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (ho : Odd 562) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 562 + 2 :=
  absurd ho (by decide)
private theorem exists_563 (ho : Odd 563) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 563 + 2 :=
  ⟨5, 1123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (ho : Odd 564) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 564 + 2 :=
  absurd ho (by decide)
private theorem exists_565 (ho : Odd 565) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 565 + 2 :=
  ⟨3, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (ho : Odd 566) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 566 + 2 :=
  absurd ho (by decide)
private theorem exists_567 (ho : Odd 567) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 567 + 2 :=
  ⟨7, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (ho : Odd 568) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 568 + 2 :=
  absurd ho (by decide)
private theorem exists_569 (ho : Odd 569) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 569 + 2 :=
  ⟨11, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (ho : Odd 570) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 570 + 2 :=
  absurd ho (by decide)
private theorem exists_571 (ho : Odd 571) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 571 + 2 :=
  ⟨41, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (ho : Odd 572) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 572 + 2 :=
  absurd ho (by decide)
private theorem exists_573 (ho : Odd 573) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 573 + 2 :=
  ⟨19, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (ho : Odd 574) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 574 + 2 :=
  absurd ho (by decide)
private theorem exists_575 (ho : Odd 575) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 575 + 2 :=
  ⟨23, 1129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (ho : Odd 576) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 576 + 2 :=
  absurd ho (by decide)
private theorem exists_577 (ho : Odd 577) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 577 + 2 :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (ho : Odd 578) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 578 + 2 :=
  absurd ho (by decide)
private theorem exists_579 (ho : Odd 579) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 579 + 2 :=
  ⟨7, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (ho : Odd 580) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 580 + 2 :=
  absurd ho (by decide)
private theorem exists_581 (ho : Odd 581) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 581 + 2 :=
  ⟨11, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (ho : Odd 582) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 582 + 2 :=
  absurd ho (by decide)
private theorem exists_583 (ho : Odd 583) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 583 + 2 :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (ho : Odd 584) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 584 + 2 :=
  absurd ho (by decide)
private theorem exists_585 (ho : Odd 585) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 585 + 2 :=
  ⟨19, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (ho : Odd 586) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 586 + 2 :=
  absurd ho (by decide)
private theorem exists_587 (ho : Odd 587) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 587 + 2 :=
  ⟨5, 1171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (ho : Odd 588) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 588 + 2 :=
  absurd ho (by decide)
private theorem exists_589 (ho : Odd 589) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 589 + 2 :=
  ⟨17, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (ho : Odd 590) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 590 + 2 :=
  absurd ho (by decide)
private theorem exists_591 (ho : Odd 591) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 591 + 2 :=
  ⟨3, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (ho : Odd 592) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 592 + 2 :=
  absurd ho (by decide)
private theorem exists_593 (ho : Odd 593) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 593 + 2 :=
  ⟨7, 1181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (ho : Odd 594) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 594 + 2 :=
  absurd ho (by decide)
private theorem exists_595 (ho : Odd 595) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 595 + 2 :=
  ⟨5, 1187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (ho : Odd 596) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 596 + 2 :=
  absurd ho (by decide)
private theorem exists_597 (ho : Odd 597) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 597 + 2 :=
  ⟨3, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (ho : Odd 598) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 598 + 2 :=
  absurd ho (by decide)
private theorem exists_599 (ho : Odd 599) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 599 + 2 :=
  ⟨7, 1193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (ho : Odd 600) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 600 + 2 :=
  absurd ho (by decide)
private theorem exists_601 (ho : Odd 601) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 601 + 2 :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (ho : Odd 602) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 602 + 2 :=
  absurd ho (by decide)
private theorem exists_603 (ho : Odd 603) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 603 + 2 :=
  ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (ho : Odd 604) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 604 + 2 :=
  absurd ho (by decide)
private theorem exists_605 (ho : Odd 605) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 605 + 2 :=
  ⟨11, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (ho : Odd 606) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 606 + 2 :=
  absurd ho (by decide)
private theorem exists_607 (ho : Odd 607) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 607 + 2 :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (ho : Odd 608) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 608 + 2 :=
  absurd ho (by decide)
private theorem exists_609 (ho : Odd 609) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 609 + 2 :=
  ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (ho : Odd 610) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 610 + 2 :=
  absurd ho (by decide)
private theorem exists_611 (ho : Odd 611) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 611 + 2 :=
  ⟨7, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (ho : Odd 612) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 612 + 2 :=
  absurd ho (by decide)
private theorem exists_613 (ho : Odd 613) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 613 + 2 :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (ho : Odd 614) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 614 + 2 :=
  absurd ho (by decide)
private theorem exists_615 (ho : Odd 615) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 615 + 2 :=
  ⟨3, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (ho : Odd 616) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 616 + 2 :=
  absurd ho (by decide)
private theorem exists_617 (ho : Odd 617) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 617 + 2 :=
  ⟨5, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (ho : Odd 618) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 618 + 2 :=
  absurd ho (by decide)
private theorem exists_619 (ho : Odd 619) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 619 + 2 :=
  ⟨3, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (ho : Odd 620) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 620 + 2 :=
  absurd ho (by decide)
private theorem exists_621 (ho : Odd 621) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 621 + 2 :=
  ⟨7, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (ho : Odd 622) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 622 + 2 :=
  absurd ho (by decide)
private theorem exists_623 (ho : Odd 623) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 623 + 2 :=
  ⟨11, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (ho : Odd 624) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 624 + 2 :=
  absurd ho (by decide)
private theorem exists_625 (ho : Odd 625) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 625 + 2 :=
  ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (ho : Odd 626) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 626 + 2 :=
  absurd ho (by decide)
private theorem exists_627 (ho : Odd 627) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 627 + 2 :=
  ⟨7, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (ho : Odd 628) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 628 + 2 :=
  absurd ho (by decide)
private theorem exists_629 (ho : Odd 629) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 629 + 2 :=
  ⟨11, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (ho : Odd 630) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 630 + 2 :=
  absurd ho (by decide)
private theorem exists_631 (ho : Odd 631) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 631 + 2 :=
  ⟨5, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (ho : Odd 632) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 632 + 2 :=
  absurd ho (by decide)
private theorem exists_633 (ho : Odd 633) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 633 + 2 :=
  ⟨19, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (ho : Odd 634) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 634 + 2 :=
  absurd ho (by decide)
private theorem exists_635 (ho : Odd 635) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 635 + 2 :=
  ⟨13, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (ho : Odd 636) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 636 + 2 :=
  absurd ho (by decide)
private theorem exists_637 (ho : Odd 637) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 637 + 2 :=
  ⟨17, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (ho : Odd 638) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 638 + 2 :=
  absurd ho (by decide)
private theorem exists_639 (ho : Odd 639) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 639 + 2 :=
  ⟨3, 1277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (ho : Odd 640) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 640 + 2 :=
  absurd ho (by decide)
private theorem exists_641 (ho : Odd 641) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 641 + 2 :=
  ⟨5, 1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (ho : Odd 642) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 642 + 2 :=
  absurd ho (by decide)
private theorem exists_643 (ho : Odd 643) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 643 + 2 :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (ho : Odd 644) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 644 + 2 :=
  absurd ho (by decide)
private theorem exists_645 (ho : Odd 645) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 645 + 2 :=
  ⟨3, 1289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (ho : Odd 646) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 646 + 2 :=
  absurd ho (by decide)
private theorem exists_647 (ho : Odd 647) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 647 + 2 :=
  ⟨5, 1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (ho : Odd 648) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 648 + 2 :=
  absurd ho (by decide)
private theorem exists_649 (ho : Odd 649) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 649 + 2 :=
  ⟨3, 1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (ho : Odd 650) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 650 + 2 :=
  absurd ho (by decide)

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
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

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop := ∀ n : ℕ, 650 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1_H2_R1
