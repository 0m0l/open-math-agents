import OMAReductions.R_mo_331984_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of mo-331984.R1.H1.R1.H2.R1 at s = 650 (cases in [501, 650]). -/

namespace OMA.R_mo_331984_R1_H1_R1_H2_R1_H2_R1

private theorem exists_501 (he : Even 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 501 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_502 (he : Even 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 502 = p + q :=
  ⟨3, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : Even 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 503 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_504 (he : Even 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 504 = p + q :=
  ⟨5, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : Even 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 505 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_506 (he : Even 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 506 = p + q :=
  ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : Even 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 507 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_508 (he : Even 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 508 = p + q :=
  ⟨5, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : Even 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 509 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_510 (he : Even 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 510 = p + q :=
  ⟨7, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (he : Even 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 511 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_512 (he : Even 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 512 = p + q :=
  ⟨3, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : Even 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 513 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_514 (he : Even 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 514 = p + q :=
  ⟨5, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 515 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_516 (he : Even 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 516 = p + q :=
  ⟨7, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (he : Even 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 517 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_518 (he : Even 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 518 = p + q :=
  ⟨19, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 519 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_520 (he : Even 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 520 = p + q :=
  ⟨11, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (he : Even 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 521 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_522 (he : Even 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 522 = p + q :=
  ⟨13, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 523 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_524 (he : Even 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 524 = p + q :=
  ⟨3, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 525 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_526 (he : Even 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 526 = p + q :=
  ⟨3, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : Even 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 527 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_528 (he : Even 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 528 = p + q :=
  ⟨5, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 529 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_530 (he : Even 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 530 = p + q :=
  ⟨7, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 531 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_532 (he : Even 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 532 = p + q :=
  ⟨11, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (he : Even 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 533 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_534 (he : Even 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 534 = p + q :=
  ⟨11, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 535 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_536 (he : Even 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 536 = p + q :=
  ⟨13, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 537 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_538 (he : Even 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 538 = p + q :=
  ⟨17, 521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 539 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_540 (he : Even 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 540 = p + q :=
  ⟨17, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 541 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_542 (he : Even 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 542 = p + q :=
  ⟨19, 523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 543 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_544 (he : Even 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 544 = p + q :=
  ⟨3, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : Even 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 545 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_546 (he : Even 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 546 = p + q :=
  ⟨5, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (he : Even 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 547 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_548 (he : Even 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 548 = p + q :=
  ⟨7, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 549 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_550 (he : Even 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 550 = p + q :=
  ⟨3, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 551 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_552 (he : Even 552) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 552 = p + q :=
  ⟨5, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : Even 553) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 553 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_554 (he : Even 554) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 554 = p + q :=
  ⟨7, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 555 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_556 (he : Even 556) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 556 = p + q :=
  ⟨47, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 557 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_558 (he : Even 558) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 558 = p + q :=
  ⟨11, 547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 559 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_560 (he : Even 560) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 560 = p + q :=
  ⟨3, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 561 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_562 (he : Even 562) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 562 = p + q :=
  ⟨5, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : Even 563) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 563 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_564 (he : Even 564) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 564 = p + q :=
  ⟨7, 557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 565 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_566 (he : Even 566) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 566 = p + q :=
  ⟨3, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 567 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_568 (he : Even 568) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 568 = p + q :=
  ⟨5, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 569 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_570 (he : Even 570) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 570 = p + q :=
  ⟨7, 563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 571 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_572 (he : Even 572) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 572 = p + q :=
  ⟨3, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 573 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_574 (he : Even 574) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 574 = p + q :=
  ⟨3, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 575 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_576 (he : Even 576) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 576 = p + q :=
  ⟨5, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (he : Even 577) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 577 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_578 (he : Even 578) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 578 = p + q :=
  ⟨7, 571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 579 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_580 (he : Even 580) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 580 = p + q :=
  ⟨3, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 581 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_582 (he : Even 582) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 582 = p + q :=
  ⟨5, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (he : Even 583) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 583 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_584 (he : Even 584) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 584 = p + q :=
  ⟨7, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 585 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_586 (he : Even 586) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 586 = p + q :=
  ⟨17, 569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (he : Even 587) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 587 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_588 (he : Even 588) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 588 = p + q :=
  ⟨11, 577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 589 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_590 (he : Even 590) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 590 = p + q :=
  ⟨3, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 591 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_592 (he : Even 592) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 592 = p + q :=
  ⟨5, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 593 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_594 (he : Even 594) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 594 = p + q :=
  ⟨7, 587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (he : Even 595) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 595 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_596 (he : Even 596) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 596 = p + q :=
  ⟨3, 593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 597 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_598 (he : Even 598) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 598 = p + q :=
  ⟨5, 593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 599 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_600 (he : Even 600) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 600 = p + q :=
  ⟨7, 593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (he : Even 601) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 601 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_602 (he : Even 602) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 602 = p + q :=
  ⟨3, 599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 603 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_604 (he : Even 604) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 604 = p + q :=
  ⟨3, 601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 605 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_606 (he : Even 606) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 606 = p + q :=
  ⟨5, 601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 607 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_608 (he : Even 608) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 608 = p + q :=
  ⟨7, 601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 609 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_610 (he : Even 610) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 610 = p + q :=
  ⟨3, 607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 611 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_612 (he : Even 612) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 612 = p + q :=
  ⟨5, 607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (he : Even 613) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 613 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_614 (he : Even 614) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 614 = p + q :=
  ⟨7, 607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 615 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_616 (he : Even 616) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 616 = p + q :=
  ⟨3, 613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (he : Even 617) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 617 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_618 (he : Even 618) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 618 = p + q :=
  ⟨5, 613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 619 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_620 (he : Even 620) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 620 = p + q :=
  ⟨3, 617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 621 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_622 (he : Even 622) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 622 = p + q :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 623 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_624 (he : Even 624) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 624 = p + q :=
  ⟨5, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 625 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_626 (he : Even 626) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 626 = p + q :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 627 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_628 (he : Even 628) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 628 = p + q :=
  ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 629 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_630 (he : Even 630) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 630 = p + q :=
  ⟨11, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (he : Even 631) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 631 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_632 (he : Even 632) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 632 = p + q :=
  ⟨13, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 633 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_634 (he : Even 634) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 634 = p + q :=
  ⟨3, 631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 635 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_636 (he : Even 636) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 636 = p + q :=
  ⟨5, 631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 637 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_638 (he : Even 638) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 638 = p + q :=
  ⟨7, 631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 639 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_640 (he : Even 640) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 640 = p + q :=
  ⟨23, 617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (he : Even 641) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 641 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_642 (he : Even 642) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 642 = p + q :=
  ⟨11, 631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (he : Even 643) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 643 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_644 (he : Even 644) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 644 = p + q :=
  ⟨3, 641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 645 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_646 (he : Even 646) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 646 = p + q :=
  ⟨3, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (he : Even 647) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 647 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_648 (he : Even 648) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 648 = p + q :=
  ⟨5, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 649 = p + q :=
  by rcases he with ⟨k, hk⟩; omega
private theorem exists_650 (he : Even 650) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 650 = p + q :=
  ⟨3, 647, by norm_num, by norm_num, by norm_num⟩

private theorem block_501_525 (s : ℕ) (hlo : 501 ≤ s) (hhi : s ≤ 525) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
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
private theorem block_526_550 (s : ℕ) (hlo : 526 ≤ s) (hhi : s ≤ 550) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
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
private theorem block_551_575 (s : ℕ) (hlo : 551 ≤ s) (hhi : s ≤ 575) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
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
private theorem block_576_600 (s : ℕ) (hlo : 576 ≤ s) (hhi : s ≤ 600) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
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
private theorem block_601_625 (s : ℕ) (hlo : 601 ≤ s) (hhi : s ≤ 625) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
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
private theorem block_626_650 (s : ℕ) (hlo : 626 ≤ s) (hhi : s ≤ 650) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  interval_cases s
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

private theorem of_range (s : ℕ) (hlo : 501 ≤ s) (hN : s ≤ 650) (h0 : Even s) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q := by
  rcases Nat.lt_or_ge s 526 with h526 | h526
  · exact block_501_525 s hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge s 551 with h551 | h551
  · exact block_526_550 s h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge s 576 with h576 | h576
  · exact block_551_575 s h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge s 601 with h601 | h601
  · exact block_576_600 s h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge s 626 with h626 | h626
  · exact block_601_625 s h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 s h626 hN h0

def H1 : Prop := ∀ s : ℕ, 500 < s → s ≤ 650 → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q

def H2 : Prop := ∀ s : ℕ, 650 < s → Even s → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s = p + q

theorem H1_holds : H1 := by
  intro s hlo hhi h0
  have hl : 501 ≤ s := by omega
  exact of_range s hl hhi h0

theorem main : H1 → H2 → OMA.R_mo_331984_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 s hlo a0
  by_cases hle : s ≤ 650
  · exact h1 s hlo hle a0
  · exact h2 s (by omega) a0

end OMA.R_mo_331984_R1_H1_R1_H2_R1_H2_R1
