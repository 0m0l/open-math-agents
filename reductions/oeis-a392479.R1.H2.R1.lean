import OMAReductions.R_oeis_a392479_R1
import Mathlib

/-
  Every r with 501 ≤ r ≤ 650: if r is prime, r = p^3 - 2q with p, q prime.
  The leftover is every r > 650.
-/

namespace OMA.R_oeis_a392479_R1_H2_R1

private theorem exists_501 (hp : Nat.Prime 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (501 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (502 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (503 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨109, 647263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (504 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (505 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (506 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (507 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (508 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (509 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨43, 39499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (510 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (511 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (512 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (513 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (514 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (515 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (516 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (517 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (518 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (519 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (520 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (521 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨19, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (522 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (523 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨29, 11933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (524 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (525 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (526 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (527 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (528 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (529 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (530 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (531 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (532 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (533 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (534 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (535 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (536 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (537 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (538 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (539 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (540 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (541 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨23, 5813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (542 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (543 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (544 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (545 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (546 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (547 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨797, 253130513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (548 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (549 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (550 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (551 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (552 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (553 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (554 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (555 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (556 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (557 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨79, 246241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (558 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (559 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (560 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (561 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (562 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (563 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨61, 113209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (564 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (565 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (566 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (567 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (568 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (569 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨67, 150097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (570 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (571 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨29, 11909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (572 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (573 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (574 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (575 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (576 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (577 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨347, 20890673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (578 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (579 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (580 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (581 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (582 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (583 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (584 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (585 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (586 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (587 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨37, 25033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (588 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (589 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (590 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (591 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (592 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (593 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨79, 246223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (594 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (595 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (596 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (597 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (598 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (599 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨97, 456037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (600 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime 601) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (601 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨23, 5783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (602 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (603 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (604 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (605 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (606 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (607 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨17, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (608 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (609 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (610 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (611 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (612 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (613 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨11, 359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (614 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (615 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (616 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (617 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨19, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (618 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (619 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨101, 514841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (620 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (621 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (622 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (623 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (624 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (625 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (626 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (627 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (628 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (629 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (630 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (631 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨17, 2141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (632 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (633 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (634 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (635 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (636 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (637 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (638 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (639 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (640 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (641 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨19, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (642 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (643 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨233, 6324347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (644 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (645 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (646 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (647 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  ⟨61, 113167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (648 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (649 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (650 : ℤ) = (p : ℤ) ^ 3 - 2 * q :=
  absurd hp (by norm_num)
private theorem exists_block_501_520 (r : ℕ) (hlo : 501 ≤ r) (hhi : r ≤ 520) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
private theorem exists_block_521_540 (r : ℕ) (hlo : 521 ≤ r) (hhi : r ≤ 540) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
private theorem exists_block_541_560 (r : ℕ) (hlo : 541 ≤ r) (hhi : r ≤ 560) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp
  · exact exists_551 hp
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
private theorem exists_block_561_580 (r : ℕ) (hlo : 561 ≤ r) (hhi : r ≤ 580) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
  · exact exists_571 hp
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
private theorem exists_block_581_600 (r : ℕ) (hlo : 581 ≤ r) (hhi : r ≤ 600) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
  · exact exists_591 hp
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp
private theorem exists_block_601_620 (r : ℕ) (hlo : 601 ≤ r) (hhi : r ≤ 620) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_601 hp
  · exact exists_602 hp
  · exact exists_603 hp
  · exact exists_604 hp
  · exact exists_605 hp
  · exact exists_606 hp
  · exact exists_607 hp
  · exact exists_608 hp
  · exact exists_609 hp
  · exact exists_610 hp
  · exact exists_611 hp
  · exact exists_612 hp
  · exact exists_613 hp
  · exact exists_614 hp
  · exact exists_615 hp
  · exact exists_616 hp
  · exact exists_617 hp
  · exact exists_618 hp
  · exact exists_619 hp
  · exact exists_620 hp
private theorem exists_block_621_640 (r : ℕ) (hlo : 621 ≤ r) (hhi : r ≤ 640) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_621 hp
  · exact exists_622 hp
  · exact exists_623 hp
  · exact exists_624 hp
  · exact exists_625 hp
  · exact exists_626 hp
  · exact exists_627 hp
  · exact exists_628 hp
  · exact exists_629 hp
  · exact exists_630 hp
  · exact exists_631 hp
  · exact exists_632 hp
  · exact exists_633 hp
  · exact exists_634 hp
  · exact exists_635 hp
  · exact exists_636 hp
  · exact exists_637 hp
  · exact exists_638 hp
  · exact exists_639 hp
  · exact exists_640 hp
private theorem exists_block_641_650 (r : ℕ) (hlo : 641 ≤ r) (hhi : r ≤ 650) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  interval_cases r
  · exact exists_641 hp
  · exact exists_642 hp
  · exact exists_643 hp
  · exact exists_644 hp
  · exact exists_645 hp
  · exact exists_646 hp
  · exact exists_647 hp
  · exact exists_648 hp
  · exact exists_649 hp
  · exact exists_650 hp

private theorem exists_of_range (r : ℕ) (hn : 500 < r) (hN : r ≤ 650) (hp : r.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q := by
  rcases Nat.lt_or_ge r 521 with h521 | h521
  · exact exists_block_501_520 r (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h521) hp
  rcases Nat.lt_or_ge r 541 with h541 | h541
  · exact exists_block_521_540 r h521 (Nat.lt_succ_iff.mp h541) hp
  rcases Nat.lt_or_ge r 561 with h561 | h561
  · exact exists_block_541_560 r h541 (Nat.lt_succ_iff.mp h561) hp
  rcases Nat.lt_or_ge r 581 with h581 | h581
  · exact exists_block_561_580 r h561 (Nat.lt_succ_iff.mp h581) hp
  rcases Nat.lt_or_ge r 601 with h601 | h601
  · exact exists_block_581_600 r h581 (Nat.lt_succ_iff.mp h601) hp
  rcases Nat.lt_or_ge r 621 with h621 | h621
  · exact exists_block_601_620 r h601 (Nat.lt_succ_iff.mp h621) hp
  rcases Nat.lt_or_ge r 641 with h641 | h641
  · exact exists_block_621_640 r h621 (Nat.lt_succ_iff.mp h641) hp
  exact exists_block_641_650 r h641 hN hp

def H1 : Prop :=
  ∀ r : ℕ, 500 < r → r ≤ 650 → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q

def H2 : Prop :=
  ∀ r : ℕ, 650 < r → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q

theorem H1_holds : H1 := by
  intro r hn hN hp
  exact exists_of_range r hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a392479_R1.H2 := by
  intro h1 h2 r hl hp
  rcases Nat.lt_or_ge 650 r with h | h
  · exact h2 r h hp
  · exact h1 r hl h hp

end OMA.R_oeis_a392479_R1_H2_R1
