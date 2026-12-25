import OMAReductions.R_oeis_a318202_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a318202.R1.H2.R1 at p = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a318202_R1_H2_R1_H2_R1

private theorem exists_601 (hp : Nat.Prime 601) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 601 = a + b + c :=
  by exact ⟨3, 29, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 602 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_603 (hp : Nat.Prime 603) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 603 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_604 (hp : Nat.Prime 604) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 604 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_605 (hp : Nat.Prime 605) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 605 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_606 (hp : Nat.Prime 606) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 606 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_607 (hp : Nat.Prime 607) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 607 = a + b + c :=
  by exact ⟨3, 3, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 608 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_609 (hp : Nat.Prime 609) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 609 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_610 (hp : Nat.Prime 610) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 610 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_611 (hp : Nat.Prime 611) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 611 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_612 (hp : Nat.Prime 612) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 612 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_613 (hp : Nat.Prime 613) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 613 = a + b + c :=
  by exact ⟨3, 11, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 614 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_615 (hp : Nat.Prime 615) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 615 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_616 (hp : Nat.Prime 616) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 616 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_617 (hp : Nat.Prime 617) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 617 = a + b + c :=
  by exact ⟨3, 13, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 618 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_619 (hp : Nat.Prime 619) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 619 = a + b + c :=
  by exact ⟨3, 17, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 620 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_621 (hp : Nat.Prime 621) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 621 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_622 (hp : Nat.Prime 622) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 622 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_623 (hp : Nat.Prime 623) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 623 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_624 (hp : Nat.Prime 624) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 624 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_625 (hp : Nat.Prime 625) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 625 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_626 (hp : Nat.Prime 626) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 626 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_627 (hp : Nat.Prime 627) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 627 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_628 (hp : Nat.Prime 628) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 628 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_629 (hp : Nat.Prime 629) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 629 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_630 (hp : Nat.Prime 630) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 630 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_631 (hp : Nat.Prime 631) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 631 = a + b + c :=
  by exact ⟨3, 11, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 632 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_633 (hp : Nat.Prime 633) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 633 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_634 (hp : Nat.Prime 634) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 634 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_635 (hp : Nat.Prime 635) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 635 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_636 (hp : Nat.Prime 636) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 636 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_637 (hp : Nat.Prime 637) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 637 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_638 (hp : Nat.Prime 638) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 638 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_639 (hp : Nat.Prime 639) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 639 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_640 (hp : Nat.Prime 640) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 640 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_641 (hp : Nat.Prime 641) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 641 = a + b + c :=
  by exact ⟨3, 19, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 642 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_643 (hp : Nat.Prime 643) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 643 = a + b + c :=
  by exact ⟨3, 41, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 644 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_645 (hp : Nat.Prime 645) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 645 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_646 (hp : Nat.Prime 646) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 646 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_647 (hp : Nat.Prime 647) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 647 = a + b + c :=
  by exact ⟨3, 3, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 648 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_649 (hp : Nat.Prime 649) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 649 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_650 (hp : Nat.Prime 650) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 650 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_651 (hp : Nat.Prime 651) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 651 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_652 (hp : Nat.Prime 652) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 652 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_653 (hp : Nat.Prime 653) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 653 = a + b + c :=
  by exact ⟨3, 7, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_654 (hp : Nat.Prime 654) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 654 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_655 (hp : Nat.Prime 655) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 655 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_656 (hp : Nat.Prime 656) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 656 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_657 (hp : Nat.Prime 657) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 657 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_658 (hp : Nat.Prime 658) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 658 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_659 (hp : Nat.Prime 659) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 659 = a + b + c :=
  by exact ⟨3, 13, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_660 (hp : Nat.Prime 660) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 660 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_661 (hp : Nat.Prime 661) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 661 = a + b + c :=
  by exact ⟨3, 17, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_662 (hp : Nat.Prime 662) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 662 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_663 (hp : Nat.Prime 663) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 663 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_664 (hp : Nat.Prime 664) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 664 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_665 (hp : Nat.Prime 665) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 665 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_666 (hp : Nat.Prime 666) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 666 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_667 (hp : Nat.Prime 667) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 667 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_668 (hp : Nat.Prime 668) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 668 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_669 (hp : Nat.Prime 669) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 669 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_670 (hp : Nat.Prime 670) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 670 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_671 (hp : Nat.Prime 671) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 671 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_672 (hp : Nat.Prime 672) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 672 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_673 (hp : Nat.Prime 673) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 673 = a + b + c :=
  by exact ⟨3, 11, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_674 (hp : Nat.Prime 674) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 674 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_675 (hp : Nat.Prime 675) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 675 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_676 (hp : Nat.Prime 676) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 676 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_677 (hp : Nat.Prime 677) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 677 = a + b + c :=
  by exact ⟨3, 13, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_678 (hp : Nat.Prime 678) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 678 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_679 (hp : Nat.Prime 679) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 679 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_680 (hp : Nat.Prime 680) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 680 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_681 (hp : Nat.Prime 681) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 681 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_682 (hp : Nat.Prime 682) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 682 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_683 (hp : Nat.Prime 683) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 683 = a + b + c :=
  by exact ⟨3, 19, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_684 (hp : Nat.Prime 684) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 684 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_685 (hp : Nat.Prime 685) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 685 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_686 (hp : Nat.Prime 686) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 686 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_687 (hp : Nat.Prime 687) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 687 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_688 (hp : Nat.Prime 688) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 688 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_689 (hp : Nat.Prime 689) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 689 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_690 (hp : Nat.Prime 690) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 690 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_691 (hp : Nat.Prime 691) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 691 = a + b + c :=
  by exact ⟨3, 29, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_692 (hp : Nat.Prime 692) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 692 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_693 (hp : Nat.Prime 693) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 693 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_694 (hp : Nat.Prime 694) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 694 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_695 (hp : Nat.Prime 695) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 695 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_696 (hp : Nat.Prime 696) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 696 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_697 (hp : Nat.Prime 697) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 697 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_698 (hp : Nat.Prime 698) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 698 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_699 (hp : Nat.Prime 699) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 699 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_700 (hp : Nat.Prime 700) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 700 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_701 (hp : Nat.Prime 701) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 701 = a + b + c :=
  by exact ⟨3, 349, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 702 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_703 (hp : Nat.Prime 703) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 703 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_704 (hp : Nat.Prime 704) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 704 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_705 (hp : Nat.Prime 705) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 705 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_706 (hp : Nat.Prime 706) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 706 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_707 (hp : Nat.Prime 707) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 707 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_708 (hp : Nat.Prime 708) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 708 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_709 (hp : Nat.Prime 709) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 709 = a + b + c :=
  by exact ⟨3, 107, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_710 (hp : Nat.Prime 710) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 710 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_711 (hp : Nat.Prime 711) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 711 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_712 (hp : Nat.Prime 712) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 712 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_713 (hp : Nat.Prime 713) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 713 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_714 (hp : Nat.Prime 714) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 714 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_715 (hp : Nat.Prime 715) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 715 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_716 (hp : Nat.Prime 716) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 716 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_717 (hp : Nat.Prime 717) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 717 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_718 (hp : Nat.Prime 718) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 718 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_719 (hp : Nat.Prime 719) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 719 = a + b + c :=
  by exact ⟨3, 73, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 720 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_721 (hp : Nat.Prime 721) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 721 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_722 (hp : Nat.Prime 722) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 722 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_723 (hp : Nat.Prime 723) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 723 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_724 (hp : Nat.Prime 724) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 724 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_725 (hp : Nat.Prime 725) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 725 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_726 (hp : Nat.Prime 726) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 726 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_727 (hp : Nat.Prime 727) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 727 = a + b + c :=
  by exact ⟨3, 107, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_728 (hp : Nat.Prime 728) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 728 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_729 (hp : Nat.Prime 729) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 729 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_730 (hp : Nat.Prime 730) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 730 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_731 (hp : Nat.Prime 731) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 731 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_732 (hp : Nat.Prime 732) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 732 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_733 (hp : Nat.Prime 733) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 733 = a + b + c :=
  by exact ⟨3, 71, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_734 (hp : Nat.Prime 734) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 734 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_735 (hp : Nat.Prime 735) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 735 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_736 (hp : Nat.Prime 736) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 736 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_737 (hp : Nat.Prime 737) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 737 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_738 (hp : Nat.Prime 738) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 738 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_739 (hp : Nat.Prime 739) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 739 = a + b + c :=
  by exact ⟨3, 137, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_740 (hp : Nat.Prime 740) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 740 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_741 (hp : Nat.Prime 741) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 741 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_742 (hp : Nat.Prime 742) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 742 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_743 (hp : Nat.Prime 743) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 743 = a + b + c :=
  by exact ⟨3, 139, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 744 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_745 (hp : Nat.Prime 745) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 745 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_746 (hp : Nat.Prime 746) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 746 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_747 (hp : Nat.Prime 747) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 747 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_748 (hp : Nat.Prime 748) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 748 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_749 (hp : Nat.Prime 749) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 749 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_750 (hp : Nat.Prime 750) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 750 = a + b + c :=
  by exfalso; revert hp; norm_num

private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem block_651_675 (p : ℕ) (hlo : 651 ≤ p) (hhi : p ≤ 675) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem block_676_700 (p : ℕ) (hlo : 676 ≤ p) (hhi : p ≤ 700) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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

private theorem of_range (p : ℕ) (hlo : 601 ≤ p) (hN : p ≤ 750) (h0 : p.Prime) (h1 : 11 ≤ p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  rcases Nat.lt_or_ge p 626 with h626 | h626
  · exact block_601_625 p hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge p 651 with h651 | h651
  · exact block_626_650 p h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge p 676 with h676 | h676
  · exact block_651_675 p h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge p 701 with h701 | h701
  · exact block_676_700 p h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge p 726 with h726 | h726
  · exact block_701_725 p h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 p h726 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 600 < p → p ≤ 750 → p.Prime → 11 ≤ p → ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c

def H2 : Prop := ∀ p : ℕ, 750 < p → p.Prime → 11 ≤ p → ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 601 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a318202_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0 a1
  by_cases hle : p ≤ 750
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a318202_R1_H2_R1_H2_R1
