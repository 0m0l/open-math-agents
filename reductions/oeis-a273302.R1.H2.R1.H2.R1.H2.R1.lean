import OMAReductions.R_oeis_a273302_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273302.R1.H2.R1.H2.R1 at n = 700 (cases in [551, 700]). -/

namespace OMA.R_oeis_a273302_R1_H2_R1_H2_R1_H2_R1

private theorem exists_551 : ∃ x y z w : ℕ, 551 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 15, 15, 10, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_552 : ∃ x y z w : ℕ, 552 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 10, 14, 16, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_553 : ∃ x y z w : ℕ, 553 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_554 : ∃ x y z w : ℕ, 554 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 23, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_555 : ∃ x y z w : ℕ, 555 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 5, 19, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_556 : ∃ x y z w : ℕ, 556 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 13, 19, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_557 : ∃ x y z w : ℕ, 557 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 22, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_558 : ∃ x y z w : ℕ, 558 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 5, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_559 : ∃ x y z w : ℕ, 559 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 18, 15, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_560 : ∃ x y z w : ℕ, 560 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 0, 12, 20, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_561 : ∃ x y z w : ℕ, 561 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 20, 4, 12, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_562 : ∃ x y z w : ℕ, 562 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 10, 19, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_563 : ∃ x y z w : ℕ, 563 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 21, 0, 11, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_564 : ∃ x y z w : ℕ, 564 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 20, 8, 10, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_565 : ∃ x y z w : ℕ, 565 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 9, 18, 12, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_566 : ∃ x y z w : ℕ, 566 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 14, 9, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_567 : ∃ x y z w : ℕ, 567 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 9, 22, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_568 : ∃ x y z w : ℕ, 568 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨6, 18, 8, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_569 : ∃ x y z w : ℕ, 569 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_570 : ∃ x y z w : ℕ, 570 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 16, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_571 : ∃ x y z w : ℕ, 571 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 21, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_572 : ∃ x y z w : ℕ, 572 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 3, 21, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_573 : ∃ x y z w : ℕ, 573 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 5, 22, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_574 : ∃ x y z w : ℕ, 574 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 3, 9, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_575 : ∃ x y z w : ℕ, 575 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 18, 9, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_576 : ∃ x y z w : ℕ, 576 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 24, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_577 : ∃ x y z w : ℕ, 577 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 12, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_578 : ∃ x y z w : ℕ, 578 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 24, 1, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_579 : ∃ x y z w : ℕ, 579 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 7, 23, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_580 : ∃ x y z w : ℕ, 580 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 21, 3, 11, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_581 : ∃ x y z w : ℕ, 581 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 16, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_582 : ∃ x y z w : ℕ, 582 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 7, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_583 : ∃ x y z w : ℕ, 583 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 11, 13, 17, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_584 : ∃ x y z w : ℕ, 584 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 24, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_585 : ∃ x y z w : ℕ, 585 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 24, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_586 : ∃ x y z w : ℕ, 586 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 9, 19, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_587 : ∃ x y z w : ℕ, 587 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 3, 23, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_588 : ∃ x y z w : ℕ, 588 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 11, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_589 : ∃ x y z w : ℕ, 589 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 8, 11, 20, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_590 : ∃ x y z w : ℕ, 590 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 19, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_591 : ∃ x y z w : ℕ, 591 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 23, 6, 5, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_592 : ∃ x y z w : ℕ, 592 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 0, 0, 24, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_593 : ∃ x y z w : ℕ, 593 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 12, 20, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_594 : ∃ x y z w : ℕ, 594 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 5, 20, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_595 : ∃ x y z w : ℕ, 595 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 3, 24, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_596 : ∃ x y z w : ℕ, 596 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 14, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_597 : ∃ x y z w : ℕ, 597 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 8, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_598 : ∃ x y z w : ℕ, 598 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 4, 7, 23, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_599 : ∃ x y z w : ℕ, 599 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 6, 21, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_600 : ∃ x y z w : ℕ, 600 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 14, 20, 0, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_601 : ∃ x y z w : ℕ, 601 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 24, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_602 : ∃ x y z w : ℕ, 602 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 23, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_603 : ∃ x y z w : ℕ, 603 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 17, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_604 : ∃ x y z w : ℕ, 604 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 4, 10, 22, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_605 : ∃ x y z w : ℕ, 605 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 2, 24, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_606 : ∃ x y z w : ℕ, 606 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 14, 11, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_607 : ∃ x y z w : ℕ, 607 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 22, 1, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_608 : ∃ x y z w : ℕ, 608 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 20, 8, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_609 : ∃ x y z w : ℕ, 609 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 11, 2, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_610 : ∃ x y z w : ℕ, 610 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 0, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_611 : ∃ x y z w : ℕ, 611 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 1, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_612 : ∃ x y z w : ℕ, 612 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 22, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_613 : ∃ x y z w : ℕ, 613 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 24, 6, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_614 : ∃ x y z w : ℕ, 614 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 9, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_615 : ∃ x y z w : ℕ, 615 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 3, 22, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_616 : ∃ x y z w : ℕ, 616 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 24, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_617 : ∃ x y z w : ℕ, 617 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 2, 17, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_618 : ∃ x y z w : ℕ, 618 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 13, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_619 : ∃ x y z w : ℕ, 619 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 3, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_620 : ∃ x y z w : ℕ, 620 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 10, 14, 18, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_621 : ∃ x y z w : ℕ, 621 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 11, 4, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_622 : ∃ x y z w : ℕ, 622 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 22, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_623 : ∃ x y z w : ℕ, 623 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 18, 17, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_624 : ∃ x y z w : ℕ, 624 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 4, 4, 24, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_625 : ∃ x y z w : ℕ, 625 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 25, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_626 : ∃ x y z w : ℕ, 626 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_627 : ∃ x y z w : ℕ, 627 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 0, 25, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_628 : ∃ x y z w : ℕ, 628 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 22, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_629 : ∃ x y z w : ℕ, 629 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 20, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_630 : ∃ x y z w : ℕ, 630 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 11, 5, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_631 : ∃ x y z w : ℕ, 631 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 1, 23, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_632 : ∃ x y z w : ℕ, 632 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨6, 16, 18, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_633 : ∃ x y z w : ℕ, 633 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 25, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_634 : ∃ x y z w : ℕ, 634 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 25, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_635 : ∃ x y z w : ℕ, 635 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 5, 21, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_636 : ∃ x y z w : ℕ, 636 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 13, 21, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_637 : ∃ x y z w : ℕ, 637 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 3, 12, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_638 : ∃ x y z w : ℕ, 638 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 18, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_639 : ∃ x y z w : ℕ, 639 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 3, 1, 25, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_640 : ∃ x y z w : ℕ, 640 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 24, 0, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_641 : ∃ x y z w : ℕ, 641 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 24, 1, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_642 : ∃ x y z w : ℕ, 642 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 10, 21, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_643 : ∃ x y z w : ℕ, 643 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 16, 19, 5, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_644 : ∃ x y z w : ℕ, 644 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 24, 2, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_645 : ∃ x y z w : ℕ, 645 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 14, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_646 : ∃ x y z w : ℕ, 646 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 6, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_647 : ∃ x y z w : ℕ, 647 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 9, 23, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_648 : ∃ x y z w : ℕ, 648 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 0, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_649 : ∃ x y z w : ℕ, 649 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 24, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_650 : ∃ x y z w : ℕ, 650 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 25, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_651 : ∃ x y z w : ℕ, 651 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 25, 5, 1, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_652 : ∃ x y z w : ℕ, 652 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 2, 18, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_653 : ∃ x y z w : ℕ, 653 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 2, 8, 24, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_654 : ∃ x y z w : ℕ, 654 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 11, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_655 : ∃ x y z w : ℕ, 655 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 22, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_656 : ∃ x y z w : ℕ, 656 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 16, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_657 : ∃ x y z w : ℕ, 657 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 23, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_658 : ∃ x y z w : ℕ, 658 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 15, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_659 : ∃ x y z w : ℕ, 659 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 23, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_660 : ∃ x y z w : ℕ, 660 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 20, 8, 14, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_661 : ∃ x y z w : ℕ, 661 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 14, 7, 20, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_662 : ∃ x y z w : ℕ, 662 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 3, 13, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_663 : ∃ x y z w : ℕ, 663 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 14, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_664 : ∃ x y z w : ℕ, 664 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_665 : ∃ x y z w : ℕ, 665 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 25, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_666 : ∃ x y z w : ℕ, 666 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 9, 21, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_667 : ∃ x y z w : ℕ, 667 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 4, 25, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_668 : ∃ x y z w : ℕ, 668 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 2, 18, 18, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_669 : ∃ x y z w : ℕ, 669 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 11, 8, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_670 : ∃ x y z w : ℕ, 670 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 21, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_671 : ∃ x y z w : ℕ, 671 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 25, 3, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_672 : ∃ x y z w : ℕ, 672 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 20, 0, 16, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_673 : ∃ x y z w : ℕ, 673 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 23, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_674 : ∃ x y z w : ℕ, 674 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 15, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_675 : ∃ x y z w : ℕ, 675 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 19, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_676 : ∃ x y z w : ℕ, 676 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 26, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_677 : ∃ x y z w : ℕ, 677 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 12, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_678 : ∃ x y z w : ℕ, 678 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 5, 22, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_679 : ∃ x y z w : ℕ, 679 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 1, 26, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_680 : ∃ x y z w : ℕ, 680 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 22, 6, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_681 : ∃ x y z w : ℕ, 681 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 14, 14, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_682 : ∃ x y z w : ℕ, 682 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 16, 19, 8, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_683 : ∃ x y z w : ℕ, 683 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 3, 25, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_684 : ∃ x y z w : ℕ, 684 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 26, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_685 : ∃ x y z w : ℕ, 685 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 26, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_686 : ∃ x y z w : ℕ, 686 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 19, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_687 : ∃ x y z w : ℕ, 687 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 25, 5, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_688 : ∃ x y z w : ℕ, 688 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 20, 16, 4, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_689 : ∃ x y z w : ℕ, 689 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 17, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_690 : ∃ x y z w : ℕ, 690 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 8, 0, 25, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_691 : ∃ x y z w : ℕ, 691 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 21, 9, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_692 : ∃ x y z w : ℕ, 692 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 15, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_693 : ∃ x y z w : ℕ, 693 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 3, 14, 22, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_694 : ∃ x y z w : ℕ, 694 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 9, 24, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_695 : ∃ x y z w : ℕ, 695 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 3, 26, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_696 : ∃ x y z w : ℕ, 696 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 10, 14, 20, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_697 : ∃ x y z w : ℕ, 697 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 18, 7, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_698 : ∃ x y z w : ℕ, 698 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 25, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_699 : ∃ x y z w : ℕ, 699 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 25, 5, 7, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_700 : ∃ x y z w : ℕ, 700 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 4, 26, 2, by norm_num, ⟨12, by norm_num⟩⟩

private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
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
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700

private theorem of_range (n : ℕ) (hlo : 551 ≤ n) (hN : n ≤ 700) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n hlo (Nat.lt_succ_iff.mp h576)
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  exact block_676_700 n h676 hN

def H1 : Prop := ∀ n : ℕ, 550 < n → n ≤ 700 → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

def H2 : Prop := ∀ n : ℕ, 700 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 551 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a273302_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 700
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273302_R1_H2_R1_H2_R1_H2_R1
