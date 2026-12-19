import OMAReductions.R_oeis_a077767_R1
import Mathlib

/-
  Every n with 500 < n ≤ 650 has a prime strictly between n^2 and (n+1)^2.
  The leftover is every n > 650.
-/

namespace OMA.R_oeis_a077767_R1_H2_R1

private theorem exists_501 : ∃ p : ℕ, p.Prime ∧ 501 ^ 2 < p ∧ p < (501 + 1) ^ 2 :=
  ⟨251003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, p.Prime ∧ 502 ^ 2 < p ∧ p < (502 + 1) ^ 2 :=
  ⟨252013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, p.Prime ∧ 503 ^ 2 < p ∧ p < (503 + 1) ^ 2 :=
  ⟨253013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, p.Prime ∧ 504 ^ 2 < p ∧ p < (504 + 1) ^ 2 :=
  ⟨254021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, p.Prime ∧ 505 ^ 2 < p ∧ p < (505 + 1) ^ 2 :=
  ⟨255043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, p.Prime ∧ 506 ^ 2 < p ∧ p < (506 + 1) ^ 2 :=
  ⟨256049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, p.Prime ∧ 507 ^ 2 < p ∧ p < (507 + 1) ^ 2 :=
  ⟨257053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, p.Prime ∧ 508 ^ 2 < p ∧ p < (508 + 1) ^ 2 :=
  ⟨258067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, p.Prime ∧ 509 ^ 2 < p ∧ p < (509 + 1) ^ 2 :=
  ⟨259099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, p.Prime ∧ 510 ^ 2 < p ∧ p < (510 + 1) ^ 2 :=
  ⟨260111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, p.Prime ∧ 511 ^ 2 < p ∧ p < (511 + 1) ^ 2 :=
  ⟨261127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, p.Prime ∧ 512 ^ 2 < p ∧ p < (512 + 1) ^ 2 :=
  ⟨262147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, p.Prime ∧ 513 ^ 2 < p ∧ p < (513 + 1) ^ 2 :=
  ⟨263171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, p.Prime ∧ 514 ^ 2 < p ∧ p < (514 + 1) ^ 2 :=
  ⟨264211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, p.Prime ∧ 515 ^ 2 < p ∧ p < (515 + 1) ^ 2 :=
  ⟨265231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, p.Prime ∧ 516 ^ 2 < p ∧ p < (516 + 1) ^ 2 :=
  ⟨266261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, p.Prime ∧ 517 ^ 2 < p ∧ p < (517 + 1) ^ 2 :=
  ⟨267299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, p.Prime ∧ 518 ^ 2 < p ∧ p < (518 + 1) ^ 2 :=
  ⟨268343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, p.Prime ∧ 519 ^ 2 < p ∧ p < (519 + 1) ^ 2 :=
  ⟨269377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, p.Prime ∧ 520 ^ 2 < p ∧ p < (520 + 1) ^ 2 :=
  ⟨270407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p : ℕ, p.Prime ∧ 521 ^ 2 < p ∧ p < (521 + 1) ^ 2 :=
  ⟨271451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p : ℕ, p.Prime ∧ 522 ^ 2 < p ∧ p < (522 + 1) ^ 2 :=
  ⟨272507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p : ℕ, p.Prime ∧ 523 ^ 2 < p ∧ p < (523 + 1) ^ 2 :=
  ⟨273551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p : ℕ, p.Prime ∧ 524 ^ 2 < p ∧ p < (524 + 1) ^ 2 :=
  ⟨274579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p : ℕ, p.Prime ∧ 525 ^ 2 < p ∧ p < (525 + 1) ^ 2 :=
  ⟨275641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p : ℕ, p.Prime ∧ 526 ^ 2 < p ∧ p < (526 + 1) ^ 2 :=
  ⟨276707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p : ℕ, p.Prime ∧ 527 ^ 2 < p ∧ p < (527 + 1) ^ 2 :=
  ⟨277741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p : ℕ, p.Prime ∧ 528 ^ 2 < p ∧ p < (528 + 1) ^ 2 :=
  ⟨278801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p : ℕ, p.Prime ∧ 529 ^ 2 < p ∧ p < (529 + 1) ^ 2 :=
  ⟨279847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p : ℕ, p.Prime ∧ 530 ^ 2 < p ∧ p < (530 + 1) ^ 2 :=
  ⟨280909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p : ℕ, p.Prime ∧ 531 ^ 2 < p ∧ p < (531 + 1) ^ 2 :=
  ⟨281971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p : ℕ, p.Prime ∧ 532 ^ 2 < p ∧ p < (532 + 1) ^ 2 :=
  ⟨283027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p : ℕ, p.Prime ∧ 533 ^ 2 < p ∧ p < (533 + 1) ^ 2 :=
  ⟨284093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p : ℕ, p.Prime ∧ 534 ^ 2 < p ∧ p < (534 + 1) ^ 2 :=
  ⟨285161, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p : ℕ, p.Prime ∧ 535 ^ 2 < p ∧ p < (535 + 1) ^ 2 :=
  ⟨286243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p : ℕ, p.Prime ∧ 536 ^ 2 < p ∧ p < (536 + 1) ^ 2 :=
  ⟨287297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p : ℕ, p.Prime ∧ 537 ^ 2 < p ∧ p < (537 + 1) ^ 2 :=
  ⟨288383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p : ℕ, p.Prime ∧ 538 ^ 2 < p ∧ p < (538 + 1) ^ 2 :=
  ⟨289453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p : ℕ, p.Prime ∧ 539 ^ 2 < p ∧ p < (539 + 1) ^ 2 :=
  ⟨290527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p : ℕ, p.Prime ∧ 540 ^ 2 < p ∧ p < (540 + 1) ^ 2 :=
  ⟨291619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p : ℕ, p.Prime ∧ 541 ^ 2 < p ∧ p < (541 + 1) ^ 2 :=
  ⟨292693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p : ℕ, p.Prime ∧ 542 ^ 2 < p ∧ p < (542 + 1) ^ 2 :=
  ⟨293767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p : ℕ, p.Prime ∧ 543 ^ 2 < p ∧ p < (543 + 1) ^ 2 :=
  ⟨294859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p : ℕ, p.Prime ∧ 544 ^ 2 < p ∧ p < (544 + 1) ^ 2 :=
  ⟨295937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p : ℕ, p.Prime ∧ 545 ^ 2 < p ∧ p < (545 + 1) ^ 2 :=
  ⟨297049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p : ℕ, p.Prime ∧ 546 ^ 2 < p ∧ p < (546 + 1) ^ 2 :=
  ⟨298153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p : ℕ, p.Prime ∧ 547 ^ 2 < p ∧ p < (547 + 1) ^ 2 :=
  ⟨299213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p : ℕ, p.Prime ∧ 548 ^ 2 < p ∧ p < (548 + 1) ^ 2 :=
  ⟨300317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p : ℕ, p.Prime ∧ 549 ^ 2 < p ∧ p < (549 + 1) ^ 2 :=
  ⟨301403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p : ℕ, p.Prime ∧ 550 ^ 2 < p ∧ p < (550 + 1) ^ 2 :=
  ⟨302507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p : ℕ, p.Prime ∧ 551 ^ 2 < p ∧ p < (551 + 1) ^ 2 :=
  ⟨303613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p : ℕ, p.Prime ∧ 552 ^ 2 < p ∧ p < (552 + 1) ^ 2 :=
  ⟨304709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p : ℕ, p.Prime ∧ 553 ^ 2 < p ∧ p < (553 + 1) ^ 2 :=
  ⟨305821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p : ℕ, p.Prime ∧ 554 ^ 2 < p ∧ p < (554 + 1) ^ 2 :=
  ⟨306919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p : ℕ, p.Prime ∧ 555 ^ 2 < p ∧ p < (555 + 1) ^ 2 :=
  ⟨308027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p : ℕ, p.Prime ∧ 556 ^ 2 < p ∧ p < (556 + 1) ^ 2 :=
  ⟨309137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p : ℕ, p.Prime ∧ 557 ^ 2 < p ∧ p < (557 + 1) ^ 2 :=
  ⟨310273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p : ℕ, p.Prime ∧ 558 ^ 2 < p ∧ p < (558 + 1) ^ 2 :=
  ⟨311371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p : ℕ, p.Prime ∧ 559 ^ 2 < p ∧ p < (559 + 1) ^ 2 :=
  ⟨312509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p : ℕ, p.Prime ∧ 560 ^ 2 < p ∧ p < (560 + 1) ^ 2 :=
  ⟨313603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p : ℕ, p.Prime ∧ 561 ^ 2 < p ∧ p < (561 + 1) ^ 2 :=
  ⟨314723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p : ℕ, p.Prime ∧ 562 ^ 2 < p ∧ p < (562 + 1) ^ 2 :=
  ⟨315851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p : ℕ, p.Prime ∧ 563 ^ 2 < p ∧ p < (563 + 1) ^ 2 :=
  ⟨316991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p : ℕ, p.Prime ∧ 564 ^ 2 < p ∧ p < (564 + 1) ^ 2 :=
  ⟨318103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p : ℕ, p.Prime ∧ 565 ^ 2 < p ∧ p < (565 + 1) ^ 2 :=
  ⟨319237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p : ℕ, p.Prime ∧ 566 ^ 2 < p ∧ p < (566 + 1) ^ 2 :=
  ⟨320377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p : ℕ, p.Prime ∧ 567 ^ 2 < p ∧ p < (567 + 1) ^ 2 :=
  ⟨321509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p : ℕ, p.Prime ∧ 568 ^ 2 < p ∧ p < (568 + 1) ^ 2 :=
  ⟨322627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p : ℕ, p.Prime ∧ 569 ^ 2 < p ∧ p < (569 + 1) ^ 2 :=
  ⟨323767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p : ℕ, p.Prime ∧ 570 ^ 2 < p ∧ p < (570 + 1) ^ 2 :=
  ⟨324901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p : ℕ, p.Prime ∧ 571 ^ 2 < p ∧ p < (571 + 1) ^ 2 :=
  ⟨326057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p : ℕ, p.Prime ∧ 572 ^ 2 < p ∧ p < (572 + 1) ^ 2 :=
  ⟨327193, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p : ℕ, p.Prime ∧ 573 ^ 2 < p ∧ p < (573 + 1) ^ 2 :=
  ⟨328331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p : ℕ, p.Prime ∧ 574 ^ 2 < p ∧ p < (574 + 1) ^ 2 :=
  ⟨329489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p : ℕ, p.Prime ∧ 575 ^ 2 < p ∧ p < (575 + 1) ^ 2 :=
  ⟨330641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p : ℕ, p.Prime ∧ 576 ^ 2 < p ∧ p < (576 + 1) ^ 2 :=
  ⟨331777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p : ℕ, p.Prime ∧ 577 ^ 2 < p ∧ p < (577 + 1) ^ 2 :=
  ⟨332933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p : ℕ, p.Prime ∧ 578 ^ 2 < p ∧ p < (578 + 1) ^ 2 :=
  ⟨334093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p : ℕ, p.Prime ∧ 579 ^ 2 < p ∧ p < (579 + 1) ^ 2 :=
  ⟨335249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p : ℕ, p.Prime ∧ 580 ^ 2 < p ∧ p < (580 + 1) ^ 2 :=
  ⟨336403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p : ℕ, p.Prime ∧ 581 ^ 2 < p ∧ p < (581 + 1) ^ 2 :=
  ⟨337583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p : ℕ, p.Prime ∧ 582 ^ 2 < p ∧ p < (582 + 1) ^ 2 :=
  ⟨338731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p : ℕ, p.Prime ∧ 583 ^ 2 < p ∧ p < (583 + 1) ^ 2 :=
  ⟨339907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p : ℕ, p.Prime ∧ 584 ^ 2 < p ∧ p < (584 + 1) ^ 2 :=
  ⟨341057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p : ℕ, p.Prime ∧ 585 ^ 2 < p ∧ p < (585 + 1) ^ 2 :=
  ⟨342233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p : ℕ, p.Prime ∧ 586 ^ 2 < p ∧ p < (586 + 1) ^ 2 :=
  ⟨343411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p : ℕ, p.Prime ∧ 587 ^ 2 < p ∧ p < (587 + 1) ^ 2 :=
  ⟨344587, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p : ℕ, p.Prime ∧ 588 ^ 2 < p ∧ p < (588 + 1) ^ 2 :=
  ⟨345749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p : ℕ, p.Prime ∧ 589 ^ 2 < p ∧ p < (589 + 1) ^ 2 :=
  ⟨346933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p : ℕ, p.Prime ∧ 590 ^ 2 < p ∧ p < (590 + 1) ^ 2 :=
  ⟨348149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p : ℕ, p.Prime ∧ 591 ^ 2 < p ∧ p < (591 + 1) ^ 2 :=
  ⟨349291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p : ℕ, p.Prime ∧ 592 ^ 2 < p ∧ p < (592 + 1) ^ 2 :=
  ⟨350503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p : ℕ, p.Prime ∧ 593 ^ 2 < p ∧ p < (593 + 1) ^ 2 :=
  ⟨351653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p : ℕ, p.Prime ∧ 594 ^ 2 < p ∧ p < (594 + 1) ^ 2 :=
  ⟨352837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p : ℕ, p.Prime ∧ 595 ^ 2 < p ∧ p < (595 + 1) ^ 2 :=
  ⟨354031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p : ℕ, p.Prime ∧ 596 ^ 2 < p ∧ p < (596 + 1) ^ 2 :=
  ⟨355261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p : ℕ, p.Prime ∧ 597 ^ 2 < p ∧ p < (597 + 1) ^ 2 :=
  ⟨356441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p : ℕ, p.Prime ∧ 598 ^ 2 < p ∧ p < (598 + 1) ^ 2 :=
  ⟨357611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p : ℕ, p.Prime ∧ 599 ^ 2 < p ∧ p < (599 + 1) ^ 2 :=
  ⟨358811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p : ℕ, p.Prime ∧ 600 ^ 2 < p ∧ p < (600 + 1) ^ 2 :=
  ⟨360007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ p : ℕ, p.Prime ∧ 601 ^ 2 < p ∧ p < (601 + 1) ^ 2 :=
  ⟨361211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ p : ℕ, p.Prime ∧ 602 ^ 2 < p ∧ p < (602 + 1) ^ 2 :=
  ⟨362407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ p : ℕ, p.Prime ∧ 603 ^ 2 < p ∧ p < (603 + 1) ^ 2 :=
  ⟨363611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ p : ℕ, p.Prime ∧ 604 ^ 2 < p ∧ p < (604 + 1) ^ 2 :=
  ⟨364829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ p : ℕ, p.Prime ∧ 605 ^ 2 < p ∧ p < (605 + 1) ^ 2 :=
  ⟨366029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ p : ℕ, p.Prime ∧ 606 ^ 2 < p ∧ p < (606 + 1) ^ 2 :=
  ⟨367243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ p : ℕ, p.Prime ∧ 607 ^ 2 < p ∧ p < (607 + 1) ^ 2 :=
  ⟨368453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ p : ℕ, p.Prime ∧ 608 ^ 2 < p ∧ p < (608 + 1) ^ 2 :=
  ⟨369673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ p : ℕ, p.Prime ∧ 609 ^ 2 < p ∧ p < (609 + 1) ^ 2 :=
  ⟨370883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ p : ℕ, p.Prime ∧ 610 ^ 2 < p ∧ p < (610 + 1) ^ 2 :=
  ⟨372107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ p : ℕ, p.Prime ∧ 611 ^ 2 < p ∧ p < (611 + 1) ^ 2 :=
  ⟨373327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ p : ℕ, p.Prime ∧ 612 ^ 2 < p ∧ p < (612 + 1) ^ 2 :=
  ⟨374557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ p : ℕ, p.Prime ∧ 613 ^ 2 < p ∧ p < (613 + 1) ^ 2 :=
  ⟨375773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ p : ℕ, p.Prime ∧ 614 ^ 2 < p ∧ p < (614 + 1) ^ 2 :=
  ⟨377011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ p : ℕ, p.Prime ∧ 615 ^ 2 < p ∧ p < (615 + 1) ^ 2 :=
  ⟨378229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ p : ℕ, p.Prime ∧ 616 ^ 2 < p ∧ p < (616 + 1) ^ 2 :=
  ⟨379459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ p : ℕ, p.Prime ∧ 617 ^ 2 < p ∧ p < (617 + 1) ^ 2 :=
  ⟨380707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ p : ℕ, p.Prime ∧ 618 ^ 2 < p ∧ p < (618 + 1) ^ 2 :=
  ⟨381937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ p : ℕ, p.Prime ∧ 619 ^ 2 < p ∧ p < (619 + 1) ^ 2 :=
  ⟨383171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ p : ℕ, p.Prime ∧ 620 ^ 2 < p ∧ p < (620 + 1) ^ 2 :=
  ⟨384403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ p : ℕ, p.Prime ∧ 621 ^ 2 < p ∧ p < (621 + 1) ^ 2 :=
  ⟨385657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ p : ℕ, p.Prime ∧ 622 ^ 2 < p ∧ p < (622 + 1) ^ 2 :=
  ⟨386887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ p : ℕ, p.Prime ∧ 623 ^ 2 < p ∧ p < (623 + 1) ^ 2 :=
  ⟨388133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ p : ℕ, p.Prime ∧ 624 ^ 2 < p ∧ p < (624 + 1) ^ 2 :=
  ⟨389381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ p : ℕ, p.Prime ∧ 625 ^ 2 < p ∧ p < (625 + 1) ^ 2 :=
  ⟨390647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ p : ℕ, p.Prime ∧ 626 ^ 2 < p ∧ p < (626 + 1) ^ 2 :=
  ⟨391879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ p : ℕ, p.Prime ∧ 627 ^ 2 < p ∧ p < (627 + 1) ^ 2 :=
  ⟨393137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ p : ℕ, p.Prime ∧ 628 ^ 2 < p ∧ p < (628 + 1) ^ 2 :=
  ⟨394393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ p : ℕ, p.Prime ∧ 629 ^ 2 < p ∧ p < (629 + 1) ^ 2 :=
  ⟨395657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ p : ℕ, p.Prime ∧ 630 ^ 2 < p ∧ p < (630 + 1) ^ 2 :=
  ⟨396919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ p : ℕ, p.Prime ∧ 631 ^ 2 < p ∧ p < (631 + 1) ^ 2 :=
  ⟨398171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ p : ℕ, p.Prime ∧ 632 ^ 2 < p ∧ p < (632 + 1) ^ 2 :=
  ⟨399433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ p : ℕ, p.Prime ∧ 633 ^ 2 < p ∧ p < (633 + 1) ^ 2 :=
  ⟨400703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ p : ℕ, p.Prime ∧ 634 ^ 2 < p ∧ p < (634 + 1) ^ 2 :=
  ⟨401957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ p : ℕ, p.Prime ∧ 635 ^ 2 < p ∧ p < (635 + 1) ^ 2 :=
  ⟨403241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ p : ℕ, p.Prime ∧ 636 ^ 2 < p ∧ p < (636 + 1) ^ 2 :=
  ⟨404497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ p : ℕ, p.Prime ∧ 637 ^ 2 < p ∧ p < (637 + 1) ^ 2 :=
  ⟨405781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ p : ℕ, p.Prime ∧ 638 ^ 2 < p ∧ p < (638 + 1) ^ 2 :=
  ⟨407047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ p : ℕ, p.Prime ∧ 639 ^ 2 < p ∧ p < (639 + 1) ^ 2 :=
  ⟨408337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ p : ℕ, p.Prime ∧ 640 ^ 2 < p ∧ p < (640 + 1) ^ 2 :=
  ⟨409609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ p : ℕ, p.Prime ∧ 641 ^ 2 < p ∧ p < (641 + 1) ^ 2 :=
  ⟨410899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ p : ℕ, p.Prime ∧ 642 ^ 2 < p ∧ p < (642 + 1) ^ 2 :=
  ⟨412171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ p : ℕ, p.Prime ∧ 643 ^ 2 < p ∧ p < (643 + 1) ^ 2 :=
  ⟨413461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ p : ℕ, p.Prime ∧ 644 ^ 2 < p ∧ p < (644 + 1) ^ 2 :=
  ⟨414737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ p : ℕ, p.Prime ∧ 645 ^ 2 < p ∧ p < (645 + 1) ^ 2 :=
  ⟨416071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ p : ℕ, p.Prime ∧ 646 ^ 2 < p ∧ p < (646 + 1) ^ 2 :=
  ⟨417317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ p : ℕ, p.Prime ∧ 647 ^ 2 < p ∧ p < (647 + 1) ^ 2 :=
  ⟨418631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ p : ℕ, p.Prime ∧ 648 ^ 2 < p ∧ p < (648 + 1) ^ 2 :=
  ⟨419921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ p : ℕ, p.Prime ∧ 649 ^ 2 < p ∧ p < (649 + 1) ^ 2 :=
  ⟨421207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ p : ℕ, p.Prime ∧ 650 ^ 2 < p ∧ p < (650 + 1) ^ 2 :=
  ⟨422537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
private theorem exists_block_641_650 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 650) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650

private theorem exists_of_range (n : ℕ) (hn : 500 < n) (hN : n ≤ 650) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541)
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561)
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_581_600 n h581 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n h601 (Nat.lt_succ_iff.mp h621)
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641)
  exact exists_block_641_650 n h641 hN

def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 650 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 650 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a077767_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 650 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a077767_R1_H2_R1
