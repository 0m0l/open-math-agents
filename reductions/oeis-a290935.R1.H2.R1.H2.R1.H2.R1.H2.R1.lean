import OMAReductions.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a290935.R1.H2.R1.H2.R1.H2.R1 at n = 720 (cases in [571, 720]). -/

namespace OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_571 : ∃ x y z w : ℕ, 2 * 571 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 23, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ x y z w : ℕ, 2 * 572 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 19, 0, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ x y z w : ℕ, 2 * 573 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 28, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ x y z w : ℕ, 2 * 574 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 0, 28, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ x y z w : ℕ, 2 * 575 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 6, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ x y z w : ℕ, 2 * 576 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 2, 19, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ x y z w : ℕ, 2 * 577 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 25, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ x y z w : ℕ, 2 * 578 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 26, 9, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ x y z w : ℕ, 2 * 579 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 25, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ x y z w : ℕ, 2 * 580 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 30, 14, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ x y z w : ℕ, 2 * 581 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 12, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ x y z w : ℕ, 2 * 582 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 27, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ x y z w : ℕ, 2 * 583 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 7, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ x y z w : ℕ, 2 * 584 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 19, 18, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ x y z w : ℕ, 2 * 585 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 21, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ x y z w : ℕ, 2 * 586 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 8, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ x y z w : ℕ, 2 * 587 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 6, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ x y z w : ℕ, 2 * 588 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 28, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ x y z w : ℕ, 2 * 589 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 27, 7, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ x y z w : ℕ, 2 * 590 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 8, 21, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ x y z w : ℕ, 2 * 591 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 5, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ x y z w : ℕ, 2 * 592 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 20, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ x y z w : ℕ, 2 * 593 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 27, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ x y z w : ℕ, 2 * 594 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 18, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ x y z w : ℕ, 2 * 595 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 23, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ x y z w : ℕ, 2 * 596 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 16, 30, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ x y z w : ℕ, 2 * 597 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 3, 15, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ x y z w : ℕ, 2 * 598 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 2, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ x y z w : ℕ, 2 * 599 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 3, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ x y z w : ℕ, 2 * 600 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 24, 15, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ x y z w : ℕ, 2 * 601 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 23, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ x y z w : ℕ, 2 * 602 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 4, 30, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ x y z w : ℕ, 2 * 603 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 5, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ x y z w : ℕ, 2 * 604 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 10, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ x y z w : ℕ, 2 * 605 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 31, 15, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ x y z w : ℕ, 2 * 606 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 8, 19, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ x y z w : ℕ, 2 * 607 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 29, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ x y z w : ℕ, 2 * 608 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 26, 21, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ x y z w : ℕ, 2 * 609 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 33, 3, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ x y z w : ℕ, 2 * 610 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 28, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ x y z w : ℕ, 2 * 611 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 31, 6, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ x y z w : ℕ, 2 * 612 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 18, 15, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ x y z w : ℕ, 2 * 613 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 35, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ x y z w : ℕ, 2 * 614 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 2, 30, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ x y z w : ℕ, 2 * 615 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ x y z w : ℕ, 2 * 616 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 20, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ x y z w : ℕ, 2 * 617 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 8, 9, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ x y z w : ℕ, 2 * 618 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 28, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ x y z w : ℕ, 2 * 619 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 14, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ x y z w : ℕ, 2 * 620 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 25, 6, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ x y z w : ℕ, 2 * 621 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ x y z w : ℕ, 2 * 622 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 23, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ x y z w : ℕ, 2 * 623 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 17, 27, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ x y z w : ℕ, 2 * 624 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 0, 15, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ x y z w : ℕ, 2 * 625 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 31, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ x y z w : ℕ, 2 * 626 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 24, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ x y z w : ℕ, 2 * 627 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 34, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ x y z w : ℕ, 2 * 628 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 22, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ x y z w : ℕ, 2 * 629 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 27, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ x y z w : ℕ, 2 * 630 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 1, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ x y z w : ℕ, 2 * 631 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 34, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ x y z w : ℕ, 2 * 632 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 14, 30, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ x y z w : ℕ, 2 * 633 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 17, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ x y z w : ℕ, 2 * 634 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 28, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ x y z w : ℕ, 2 * 635 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 35, 6, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ x y z w : ℕ, 2 * 636 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 22, 2, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ x y z w : ℕ, 2 * 637 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 7, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ x y z w : ℕ, 2 * 638 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 29, 6, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ x y z w : ℕ, 2 * 639 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 35, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ x y z w : ℕ, 2 * 640 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 18, 13, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ x y z w : ℕ, 2 * 641 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 5, 33, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ x y z w : ℕ, 2 * 642 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 33, 0, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ x y z w : ℕ, 2 * 643 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 22, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ x y z w : ℕ, 2 * 644 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 33, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ x y z w : ℕ, 2 * 645 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 33, 9, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ x y z w : ℕ, 2 * 646 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 22, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ x y z w : ℕ, 2 * 647 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 22, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ x y z w : ℕ, 2 * 648 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 6, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ x y z w : ℕ, 2 * 649 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 7, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ x y z w : ℕ, 2 * 650 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 7, 24, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ x y z w : ℕ, 2 * 651 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 26, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ x y z w : ℕ, 2 * 652 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 30, 2, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ x y z w : ℕ, 2 * 653 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 35, 0, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ x y z w : ℕ, 2 * 654 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 3, 12, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ x y z w : ℕ, 2 * 655 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 2, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ x y z w : ℕ, 2 * 656 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 10, 27, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ x y z w : ℕ, 2 * 657 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 3, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ x y z w : ℕ, 2 * 658 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ x y z w : ℕ, 2 * 659 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 2, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ x y z w : ℕ, 2 * 660 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 18, 6, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ x y z w : ℕ, 2 * 661 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 31, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ x y z w : ℕ, 2 * 662 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 13, 0, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ x y z w : ℕ, 2 * 663 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 35, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ x y z w : ℕ, 2 * 664 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 0, 35, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ x y z w : ℕ, 2 * 665 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 5, 36, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ x y z w : ℕ, 2 * 666 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 12, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ x y z w : ℕ, 2 * 667 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 29, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ x y z w : ℕ, 2 * 668 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 4, 36, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ x y z w : ℕ, 2 * 669 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 27, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ x y z w : ℕ, 2 * 670 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 9, 10, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ x y z w : ℕ, 2 * 671 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 30, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ x y z w : ℕ, 2 * 672 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 21, 30, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ x y z w : ℕ, 2 * 673 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 28, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ x y z w : ℕ, 2 * 674 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 8, 18, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ x y z w : ℕ, 2 * 675 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 13, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ x y z w : ℕ, 2 * 676 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 10, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ x y z w : ℕ, 2 * 677 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 17, 15, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ x y z w : ℕ, 2 * 678 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 36, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ x y z w : ℕ, 2 * 679 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 34, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ x y z w : ℕ, 2 * 680 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 4, 36, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ x y z w : ℕ, 2 * 681 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 23, 28, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ x y z w : ℕ, 2 * 682 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 34, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ x y z w : ℕ, 2 * 683 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 13, 33, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ x y z w : ℕ, 2 * 684 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 26, 26, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ x y z w : ℕ, 2 * 685 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 1, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ x y z w : ℕ, 2 * 686 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 5, 18, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ x y z w : ℕ, 2 * 687 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 13, 26, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ x y z w : ℕ, 2 * 688 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 18, 32, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ x y z w : ℕ, 2 * 689 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 3, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ x y z w : ℕ, 2 * 690 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 32, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ x y z w : ℕ, 2 * 691 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ x y z w : ℕ, 2 * 692 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 4, 0, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ x y z w : ℕ, 2 * 693 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 37, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ x y z w : ℕ, 2 * 694 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 26, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ x y z w : ℕ, 2 * 695 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 17, 3, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ x y z w : ℕ, 2 * 696 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 3, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ x y z w : ℕ, 2 * 697 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 13, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ x y z w : ℕ, 2 * 698 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 36, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ x y z w : ℕ, 2 * 699 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 2, 5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ x y z w : ℕ, 2 * 700 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 30, 22, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ x y z w : ℕ, 2 * 701 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 13, 33, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ x y z w : ℕ, 2 * 702 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 12, 30, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ x y z w : ℕ, 2 * 703 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 37, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ x y z w : ℕ, 2 * 704 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 27, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ x y z w : ℕ, 2 * 705 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 1, 13, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ x y z w : ℕ, 2 * 706 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 15, 4, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ x y z w : ℕ, 2 * 707 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 15, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ x y z w : ℕ, 2 * 708 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 8, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ x y z w : ℕ, 2 * 709 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 3, 13, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ x y z w : ℕ, 2 * 710 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 11, 36, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ x y z w : ℕ, 2 * 711 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 25, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ x y z w : ℕ, 2 * 712 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 32, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ x y z w : ℕ, 2 * 713 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 11, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ x y z w : ℕ, 2 * 714 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 16, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ x y z w : ℕ, 2 * 715 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 37, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ x y z w : ℕ, 2 * 716 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 23, 30, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ x y z w : ℕ, 2 * 717 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 25, 5, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ x y z w : ℕ, 2 * 718 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 32, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ x y z w : ℕ, 2 * 719 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 25, 27, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ x y z w : ℕ, 2 * 720 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 36, 12, by norm_num, by norm_num, by norm_num⟩

private theorem block_571_595 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 595) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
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
private theorem block_596_620 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 620) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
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
private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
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
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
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
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720

private theorem of_range (n : ℕ) (hlo : 571 ≤ n) (hN : n ≤ 720) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  rcases Nat.lt_or_ge n 596 with h596 | h596
  · exact block_571_595 n hlo (Nat.lt_succ_iff.mp h596)
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact block_596_620 n h596 (Nat.lt_succ_iff.mp h621)
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n h621 (Nat.lt_succ_iff.mp h646)
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671)
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696)
  exact block_696_720 n h696 hN

def H1 : Prop := ∀ n : ℕ, 570 < n → n ≤ 720 → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

def H2 : Prop := ∀ n : ℕ, 720 < n → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 571 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 720
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1
