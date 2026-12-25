import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_601 (h1 : 1 < 601) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 601 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 592 = 17147821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_602 (h1 : 1 < 602) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 602 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨46, 556, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 46 + polygonal 100 556 = 15221417 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_603 (h1 : 1 < 603) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 603 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 574, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 574 = 16156183 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_604 (h1 : 1 < 604) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 604 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 594, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 594 = 17264827 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_605 (h1 : 1 < 605) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 605 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 577, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 577 = 16322519 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_606 (h1 : 1 < 606) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 606 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 604, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 604 = 17847091 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_607 (h1 : 1 < 607) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 607 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 606, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 606 = 17965477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_608 (h1 : 1 < 608) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 608 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 605, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 605 = 17906479 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_609 (h1 : 1 < 609) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 609 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 593, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 593 = 17213993 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_610 (h1 : 1 < 610) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 610 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 607, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 607 = 18025159 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_611 (h1 : 1 < 611) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 611 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 610, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 610 = 18203621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_612 (h1 : 1 < 612) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 612 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 598, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 598 = 17502733 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_613 (h1 : 1 < 613) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 613 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 612, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 612 = 18323281 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_614 (h1 : 1 < 614) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 614 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 607, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 607 = 18026909 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_615 (h1 : 1 < 615) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 615 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 599, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 599 = 17564153 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_616 (h1 : 1 < 616) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 616 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 613, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 613 = 18383551 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_617 (h1 : 1 < 617) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 617 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 616, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 616 = 18563777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_618 (h1 : 1 < 618) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 618 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 587, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 587 = 16900841 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_619 (h1 : 1 < 619) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 619 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 582, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 582 = 16634179 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_620 (h1 : 1 < 620) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 620 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨63, 557, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 63 + polygonal 100 557 = 15364969 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_621 (h1 : 1 < 621) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 621 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 605, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 605 = 17917841 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_622 (h1 : 1 < 622) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 622 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 620, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 620 = 18805939 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_623 (h1 : 1 < 623) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 623 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 619, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 619 = 18745763 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_624 (h1 : 1 < 624) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 624 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 617, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 617 = 18626189 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_625 (h1 : 1 < 625) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 625 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 612, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 612 = 18330859 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_626 (h1 : 1 < 626) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 626 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 619, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 619 = 18747221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_627 (h1 : 1 < 627) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 627 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 599, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 599 = 17589191 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_628 (h1 : 1 < 628) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 628 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 625, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 625 = 19110919 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_629 (h1 : 1 < 629) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 629 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 628, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 628 = 19294673 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_630 (h1 : 1 < 630) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 630 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 611, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 611 = 18280007 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_631 (h1 : 1 < 631) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 631 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 627, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 627 = 19233811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_632 (h1 : 1 < 632) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 632 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 629, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 629 = 19356511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_633 (h1 : 1 < 633) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 633 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 632, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 632 = 19541441 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_634 (h1 : 1 < 634) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 634 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 628, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 628 = 19296133 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_635 (h1 : 1 < 635) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 635 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 598, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 598 = 17558531 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_636 (h1 : 1 < 636) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 636 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 634, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 634 = 19665511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_637 (h1 : 1 < 637) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 637 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 621, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 621 = 18878257 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_638 (h1 : 1 < 638) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 638 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 635, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 635 = 19727839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_639 (h1 : 1 < 639) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 639 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 623, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 623 = 19000073 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_640 (h1 : 1 < 640) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 640 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 618, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 618 = 18707041 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_641 (h1 : 1 < 641) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 641 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 620, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 620 = 18826231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_642 (h1 : 1 < 642) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 642 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 623, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 623 = 19005023 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_643 (h1 : 1 < 643) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 643 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 615, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 615 = 18540199 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_644 (h1 : 1 < 644) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 644 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 625, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 625 = 19127231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_645 (h1 : 1 < 645) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 645 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 616, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 616 = 18603187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_646 (h1 : 1 < 646) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 646 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 639, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 639 = 19979101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_647 (h1 : 1 < 647) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 647 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 643, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 643 = 20228723 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_648 (h1 : 1 < 648) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 648 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 625, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 625 = 19135189 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_649 (h1 : 1 < 649) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 649 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 648, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 648 = 20544193 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_650 (h1 : 1 < 650) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 650 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 647, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 647 = 20481079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_651 (h1 : 1 < 651) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 651 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 634, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 634 = 19678621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_652 (h1 : 1 < 652) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 652 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 649, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 649 = 20607991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_653 (h1 : 1 < 653) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 653 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 644, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 644 = 20294653 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_654 (h1 : 1 < 654) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 654 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 640, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 640 = 20048521 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_655 (h1 : 1 < 655) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 655 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 651, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 651 = 20735587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_656 (h1 : 1 < 656) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 656 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 641, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 641 = 20112601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_657 (h1 : 1 < 657) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 657 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 640, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 640 = 20052889 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_658 (h1 : 1 < 658) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 658 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 647, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 647 = 20486131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_659 (h1 : 1 < 659) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 659 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 638, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 638 = 19934923 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_660 (h1 : 1 < 660) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 660 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 646, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 646 = 20426317 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_661 (h1 : 1 < 661) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 661 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 660, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 660 = 21312721 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_662 (h1 : 1 < 662) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 662 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 659, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 659 = 21248431 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_663 (h1 : 1 < 663) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 663 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 647, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 647 = 20492441 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_664 (h1 : 1 < 664) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 664 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 658, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 658 = 21185113 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_665 (h1 : 1 < 665) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 665 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 649, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 649 = 20619353 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_666 (h1 : 1 < 666) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 666 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 647, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 647 = 20497391 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_667 (h1 : 1 < 667) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 667 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 666, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 666 = 21702277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_668 (h1 : 1 < 668) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 668 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨30, 638, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 30 + polygonal 100 638 = 19956757 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_669 (h1 : 1 < 669) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 669 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 644, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 644 = 20320277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_670 (h1 : 1 < 670) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 670 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 667, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 667 = 21767839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_671 (h1 : 1 < 671) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 671 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 650, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 650 = 20691691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_672 (h1 : 1 < 672) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 672 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 661, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 661 = 21382747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_673 (h1 : 1 < 673) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 673 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 668, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 668 = 21833887 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_674 (h1 : 1 < 674) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 674 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 664, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 664 = 21576407 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_675 (h1 : 1 < 675) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 675 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 667, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 667 = 21770269 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_676 (h1 : 1 < 676) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 676 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 669, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 669 = 21900421 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_677 (h1 : 1 < 677) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 677 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 673, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 673 = 22161803 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_678 (h1 : 1 < 678) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 678 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 664, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 664 = 21580873 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_679 (h1 : 1 < 679) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 679 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 675, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 675 = 22293811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_680 (h1 : 1 < 680) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 680 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 673, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 673 = 22163261 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_681 (h1 : 1 < 681) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 681 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 677, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 677 = 22426211 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_682 (h1 : 1 < 682) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 682 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 680, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 680 = 22625059 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_683 (h1 : 1 < 683) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 683 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 659, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 659 = 21274933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_684 (h1 : 1 < 684) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 684 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 658, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 658 = 21215203 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_685 (h1 : 1 < 685) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 685 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 677, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 677 = 22428349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_686 (h1 : 1 < 686) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 686 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 683, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 683 = 22825471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_687 (h1 : 1 < 687) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 687 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 679, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 679 = 22561141 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_688 (h1 : 1 < 688) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 688 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 685, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 685 = 22959439 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_689 (h1 : 1 < 689) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 689 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨57, 632, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 57 + polygonal 100 632 = 19696309 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_690 (h1 : 1 < 690) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 690 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 671, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 671 = 22046207 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_691 (h1 : 1 < 691) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 691 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 690, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 690 = 23295781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_692 (h1 : 1 < 692) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 692 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 670, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 670 = 21986369 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_693 (h1 : 1 < 693) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 693 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨73, 620, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 73 + polygonal 100 620 = 19060829 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_694 (h1 : 1 < 694) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 694 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 687, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 687 = 23095549 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_695 (h1 : 1 < 695) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 695 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 667, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 667 = 21804239 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_696 (h1 : 1 < 696) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 696 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 694, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 694 = 23566951 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_697 (h1 : 1 < 697) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 697 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 689, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 689 = 23230981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_698 (h1 : 1 < 698) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 698 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 695, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 695 = 23635159 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_699 (h1 : 1 < 699) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 699 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨41, 658, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 41 + polygonal 100 658 = 21263233 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_700 (h1 : 1 < 700) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 700 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 698, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 698 = 23839591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_701 (h1 : 1 < 701) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 701 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 700, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 700 = 23976401 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_702 (h1 : 1 < 702) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 702 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 691, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 691 = 23368747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_703 (h1 : 1 < 703) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 703 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 699, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 699 = 23908483 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_704 (h1 : 1 < 704) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 704 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 697, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 697 = 23773229 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_705 (h1 : 1 < 705) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 705 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨44, 661, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 44 + polygonal 100 661 = 21469207 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_706 (h1 : 1 < 706) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 706 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 700, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 700 = 23977861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_707 (h1 : 1 < 707) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 707 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 695, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 695 = 23641279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_708 (h1 : 1 < 708) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 708 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 697, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 697 = 23776531 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_709 (h1 : 1 < 709) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 709 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 705, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 705 = 24320971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_710 (h1 : 1 < 710) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 710 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 683, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 683 = 22859251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_711 (h1 : 1 < 711) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 711 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 706, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 706 = 24390451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_712 (h1 : 1 < 712) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 712 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 698, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 698 = 23848333 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_713 (h1 : 1 < 713) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 713 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 712, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 712 = 24806081 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_714 (h1 : 1 < 714) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 714 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 683, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 683 = 22870313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_715 (h1 : 1 < 715) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 715 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 707, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 707 = 24461389 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_716 (h1 : 1 < 716) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 716 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 709, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 709 = 24599381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_717 (h1 : 1 < 717) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 717 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 713, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 713 = 24876443 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_718 (h1 : 1 < 718) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 718 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 715, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 715 = 25015999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_719 (h1 : 1 < 719) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 719 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 707, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 707 = 24465079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_720 (h1 : 1 < 720) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 720 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 698, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 698 = 23861921 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_721 (h1 : 1 < 721) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 721 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 704, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 704 = 24264601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_722 (h1 : 1 < 722) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 722 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 719, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 719 = 25296871 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_723 (h1 : 1 < 723) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 723 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 719, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 719 = 25297163 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_724 (h1 : 1 < 724) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 724 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 702, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 702 = 24136129 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_725 (h1 : 1 < 725) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 725 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 724, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 724 = 25649873 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_726 (h1 : 1 < 726) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 726 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 712, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 712 = 24814921 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_727 (h1 : 1 < 727) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 727 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 726, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 726 = 25791877 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_728 (h1 : 1 < 728) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 728 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 722, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 722 = 25509721 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_729 (h1 : 1 < 729) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 729 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 700, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 700 = 24015811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_730 (h1 : 1 < 730) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 730 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 728, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 728 = 25934371 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_731 (h1 : 1 < 731) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 731 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨48, 683, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 48 + polygonal 100 683 = 22934641 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_732 (h1 : 1 < 732) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 732 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 718, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 718 = 25235053 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_733 (h1 : 1 < 733) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 733 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 732, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 732 = 26220241 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_734 (h1 : 1 < 734) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 734 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 724, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 724 = 25654247 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_735 (h1 : 1 < 735) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 735 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨44, 691, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 44 + polygonal 100 691 = 23455207 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_736 (h1 : 1 < 736) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 736 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 729, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 729 = 26007661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_737 (h1 : 1 < 737) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 737 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 728, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 728 = 25937773 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_738 (h1 : 1 < 738) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 738 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 727, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 727 = 25868371 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_739 (h1 : 1 < 739) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 739 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 738, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 738 = 26652133 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_740 (h1 : 1 < 740) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 740 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 722, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 722 = 25523119 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_741 (h1 : 1 < 741) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 741 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 740, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 740 = 26796881 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_742 (h1 : 1 < 742) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 742 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 739, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 739 = 26724751 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_743 (h1 : 1 < 743) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 743 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 742, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 742 = 26942021 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_744 (h1 : 1 < 744) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 744 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 737, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 737 = 26581949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_745 (h1 : 1 < 745) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 745 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨32, 713, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 32 + polygonal 100 713 = 24924001 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_746 (h1 : 1 < 746) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 746 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 743, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 743 = 27015031 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_747 (h1 : 1 < 747) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 747 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 718, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 718 = 25265623 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_748 (h1 : 1 < 748) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 748 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 745, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 745 = 27160759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_749 (h1 : 1 < 749) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 749 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨45, 704, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 45 + polygonal 100 704 = 24347467 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_750 (h1 : 1 < 750) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 750 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 739, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 739 = 26729803 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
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
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 750 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1
