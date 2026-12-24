import OMAReductions.R_oeis_a066674_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a066674.R1.H2.R1 at p = 800 (cases in [601, 800]). -/

namespace OMA.R_oeis_a066674_R1_H2_R1_H2_R1

private theorem exists_601 (hp : Nat.Prime 601) (h3 : 601 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 601 = 1 ∧ q < 601 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_602 (hp : Nat.Prime 602) (h3 : 602 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 602 = 1 ∧ q < 602 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) (h3 : 603 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 603 = 1 ∧ q < 603 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) (h3 : 604 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 604 = 1 ∧ q < 604 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) (h3 : 605 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 605 = 1 ∧ q < 605 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) (h3 : 606 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 606 = 1 ∧ q < 606 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) (h3 : 607 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 607 = 1 ∧ q < 607 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_608 (hp : Nat.Prime 608) (h3 : 608 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 608 = 1 ∧ q < 608 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) (h3 : 609 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 609 = 1 ∧ q < 609 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) (h3 : 610 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 610 = 1 ∧ q < 610 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) (h3 : 611 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 611 = 1 ∧ q < 611 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) (h3 : 612 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 612 = 1 ∧ q < 612 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) (h3 : 613 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 613 = 1 ∧ q < 613 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_614 (hp : Nat.Prime 614) (h3 : 614 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 614 = 1 ∧ q < 614 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) (h3 : 615 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 615 = 1 ∧ q < 615 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) (h3 : 616 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 616 = 1 ∧ q < 616 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) (h3 : 617 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 617 = 1 ∧ q < 617 ^ 2 :=
  ⟨4937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) (h3 : 618 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 618 = 1 ∧ q < 618 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) (h3 : 619 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 619 = 1 ∧ q < 619 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_620 (hp : Nat.Prime 620) (h3 : 620 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 620 = 1 ∧ q < 620 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) (h3 : 621 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 621 = 1 ∧ q < 621 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) (h3 : 622 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 622 = 1 ∧ q < 622 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) (h3 : 623 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 623 = 1 ∧ q < 623 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) (h3 : 624 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 624 = 1 ∧ q < 624 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) (h3 : 625 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 625 = 1 ∧ q < 625 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) (h3 : 626 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 626 = 1 ∧ q < 626 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) (h3 : 627 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 627 = 1 ∧ q < 627 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) (h3 : 628 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 628 = 1 ∧ q < 628 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) (h3 : 629 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 629 = 1 ∧ q < 629 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) (h3 : 630 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 630 = 1 ∧ q < 630 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) (h3 : 631 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 631 = 1 ∧ q < 631 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_632 (hp : Nat.Prime 632) (h3 : 632 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 632 = 1 ∧ q < 632 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) (h3 : 633 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 633 = 1 ∧ q < 633 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) (h3 : 634 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 634 = 1 ∧ q < 634 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) (h3 : 635 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 635 = 1 ∧ q < 635 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) (h3 : 636 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 636 = 1 ∧ q < 636 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) (h3 : 637 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 637 = 1 ∧ q < 637 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) (h3 : 638 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 638 = 1 ∧ q < 638 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) (h3 : 639 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 639 = 1 ∧ q < 639 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) (h3 : 640 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 640 = 1 ∧ q < 640 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) (h3 : 641 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 641 = 1 ∧ q < 641 ^ 2 :=
  ⟨1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) (h3 : 642 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 642 = 1 ∧ q < 642 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) (h3 : 643 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 643 = 1 ∧ q < 643 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_644 (hp : Nat.Prime 644) (h3 : 644 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 644 = 1 ∧ q < 644 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) (h3 : 645 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 645 = 1 ∧ q < 645 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) (h3 : 646 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 646 = 1 ∧ q < 646 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) (h3 : 647 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 647 = 1 ∧ q < 647 ^ 2 :=
  ⟨9059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) (h3 : 648 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 648 = 1 ∧ q < 648 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) (h3 : 649 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 649 = 1 ∧ q < 649 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) (h3 : 650 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 650 = 1 ∧ q < 650 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) (h3 : 651 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 651 = 1 ∧ q < 651 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) (h3 : 652 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 652 = 1 ∧ q < 652 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime 653) (h3 : 653 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 653 = 1 ∧ q < 653 ^ 2 :=
  ⟨1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hp : Nat.Prime 654) (h3 : 654 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 654 = 1 ∧ q < 654 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) (h3 : 655 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 655 = 1 ∧ q < 655 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) (h3 : 656 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 656 = 1 ∧ q < 656 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) (h3 : 657 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 657 = 1 ∧ q < 657 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) (h3 : 658 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 658 = 1 ∧ q < 658 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime 659) (h3 : 659 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 659 = 1 ∧ q < 659 ^ 2 :=
  ⟨1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hp : Nat.Prime 660) (h3 : 660 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 660 = 1 ∧ q < 660 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime 661) (h3 : 661 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 661 = 1 ∧ q < 661 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_662 (hp : Nat.Prime 662) (h3 : 662 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 662 = 1 ∧ q < 662 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) (h3 : 663 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 663 = 1 ∧ q < 663 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) (h3 : 664 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 664 = 1 ∧ q < 664 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) (h3 : 665 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 665 = 1 ∧ q < 665 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) (h3 : 666 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 666 = 1 ∧ q < 666 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) (h3 : 667 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 667 = 1 ∧ q < 667 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) (h3 : 668 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 668 = 1 ∧ q < 668 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) (h3 : 669 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 669 = 1 ∧ q < 669 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) (h3 : 670 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 670 = 1 ∧ q < 670 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) (h3 : 671 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 671 = 1 ∧ q < 671 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) (h3 : 672 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 672 = 1 ∧ q < 672 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime 673) (h3 : 673 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 673 = 1 ∧ q < 673 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_674 (hp : Nat.Prime 674) (h3 : 674 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 674 = 1 ∧ q < 674 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) (h3 : 675 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 675 = 1 ∧ q < 675 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) (h3 : 676 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 676 = 1 ∧ q < 676 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_677 (hp : Nat.Prime 677) (h3 : 677 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 677 = 1 ∧ q < 677 ^ 2 :=
  ⟨5417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hp : Nat.Prime 678) (h3 : 678 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 678 = 1 ∧ q < 678 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) (h3 : 679 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 679 = 1 ∧ q < 679 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) (h3 : 680 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 680 = 1 ∧ q < 680 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) (h3 : 681 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 681 = 1 ∧ q < 681 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) (h3 : 682 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 682 = 1 ∧ q < 682 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_683 (hp : Nat.Prime 683) (h3 : 683 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 683 = 1 ∧ q < 683 ^ 2 :=
  ⟨1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hp : Nat.Prime 684) (h3 : 684 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 684 = 1 ∧ q < 684 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) (h3 : 685 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 685 = 1 ∧ q < 685 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) (h3 : 686 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 686 = 1 ∧ q < 686 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) (h3 : 687 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 687 = 1 ∧ q < 687 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) (h3 : 688 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 688 = 1 ∧ q < 688 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) (h3 : 689 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 689 = 1 ∧ q < 689 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) (h3 : 690 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 690 = 1 ∧ q < 690 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_691 (hp : Nat.Prime 691) (h3 : 691 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 691 = 1 ∧ q < 691 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_692 (hp : Nat.Prime 692) (h3 : 692 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 692 = 1 ∧ q < 692 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) (h3 : 693 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 693 = 1 ∧ q < 693 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) (h3 : 694 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 694 = 1 ∧ q < 694 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) (h3 : 695 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 695 = 1 ∧ q < 695 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) (h3 : 696 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 696 = 1 ∧ q < 696 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) (h3 : 697 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 697 = 1 ∧ q < 697 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) (h3 : 698 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 698 = 1 ∧ q < 698 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) (h3 : 699 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 699 = 1 ∧ q < 699 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) (h3 : 700 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 700 = 1 ∧ q < 700 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_701 (hp : Nat.Prime 701) (h3 : 701 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 701 = 1 ∧ q < 701 ^ 2 :=
  ⟨12619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) (h3 : 702 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 702 = 1 ∧ q < 702 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) (h3 : 703 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 703 = 1 ∧ q < 703 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) (h3 : 704 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 704 = 1 ∧ q < 704 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) (h3 : 705 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 705 = 1 ∧ q < 705 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) (h3 : 706 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 706 = 1 ∧ q < 706 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) (h3 : 707 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 707 = 1 ∧ q < 707 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) (h3 : 708 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 708 = 1 ∧ q < 708 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) (h3 : 709 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 709 = 1 ∧ q < 709 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_710 (hp : Nat.Prime 710) (h3 : 710 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 710 = 1 ∧ q < 710 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) (h3 : 711 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 711 = 1 ∧ q < 711 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) (h3 : 712 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 712 = 1 ∧ q < 712 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) (h3 : 713 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 713 = 1 ∧ q < 713 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) (h3 : 714 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 714 = 1 ∧ q < 714 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) (h3 : 715 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 715 = 1 ∧ q < 715 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) (h3 : 716 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 716 = 1 ∧ q < 716 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) (h3 : 717 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 717 = 1 ∧ q < 717 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) (h3 : 718 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 718 = 1 ∧ q < 718 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) (h3 : 719 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 719 = 1 ∧ q < 719 ^ 2 :=
  ⟨1439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) (h3 : 720 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 720 = 1 ∧ q < 720 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) (h3 : 721 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 721 = 1 ∧ q < 721 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) (h3 : 722 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 722 = 1 ∧ q < 722 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) (h3 : 723 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 723 = 1 ∧ q < 723 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) (h3 : 724 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 724 = 1 ∧ q < 724 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) (h3 : 725 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 725 = 1 ∧ q < 725 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) (h3 : 726 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 726 = 1 ∧ q < 726 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) (h3 : 727 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 727 = 1 ∧ q < 727 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_728 (hp : Nat.Prime 728) (h3 : 728 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 728 = 1 ∧ q < 728 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) (h3 : 729 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 729 = 1 ∧ q < 729 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) (h3 : 730 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 730 = 1 ∧ q < 730 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) (h3 : 731 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 731 = 1 ∧ q < 731 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) (h3 : 732 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 732 = 1 ∧ q < 732 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) (h3 : 733 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 733 = 1 ∧ q < 733 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_734 (hp : Nat.Prime 734) (h3 : 734 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 734 = 1 ∧ q < 734 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) (h3 : 735 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 735 = 1 ∧ q < 735 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) (h3 : 736 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 736 = 1 ∧ q < 736 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) (h3 : 737 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 737 = 1 ∧ q < 737 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) (h3 : 738 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 738 = 1 ∧ q < 738 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) (h3 : 739 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 739 = 1 ∧ q < 739 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_740 (hp : Nat.Prime 740) (h3 : 740 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 740 = 1 ∧ q < 740 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) (h3 : 741 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 741 = 1 ∧ q < 741 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) (h3 : 742 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 742 = 1 ∧ q < 742 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) (h3 : 743 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 743 = 1 ∧ q < 743 ^ 2 :=
  ⟨1487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) (h3 : 744 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 744 = 1 ∧ q < 744 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) (h3 : 745 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 745 = 1 ∧ q < 745 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) (h3 : 746 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 746 = 1 ∧ q < 746 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) (h3 : 747 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 747 = 1 ∧ q < 747 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) (h3 : 748 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 748 = 1 ∧ q < 748 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) (h3 : 749 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 749 = 1 ∧ q < 749 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) (h3 : 750 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 750 = 1 ∧ q < 750 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) (h3 : 751 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 751 = 1 ∧ q < 751 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_752 (hp : Nat.Prime 752) (h3 : 752 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 752 = 1 ∧ q < 752 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) (h3 : 753 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 753 = 1 ∧ q < 753 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) (h3 : 754 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 754 = 1 ∧ q < 754 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime 755) (h3 : 755 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 755 = 1 ∧ q < 755 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) (h3 : 756 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 756 = 1 ∧ q < 756 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime 757) (h3 : 757 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 757 = 1 ∧ q < 757 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_758 (hp : Nat.Prime 758) (h3 : 758 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 758 = 1 ∧ q < 758 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) (h3 : 759 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 759 = 1 ∧ q < 759 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) (h3 : 760 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 760 = 1 ∧ q < 760 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_761 (hp : Nat.Prime 761) (h3 : 761 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 761 = 1 ∧ q < 761 ^ 2 :=
  ⟨1523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hp : Nat.Prime 762) (h3 : 762 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 762 = 1 ∧ q < 762 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) (h3 : 763 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 763 = 1 ∧ q < 763 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) (h3 : 764 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 764 = 1 ∧ q < 764 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) (h3 : 765 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 765 = 1 ∧ q < 765 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) (h3 : 766 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 766 = 1 ∧ q < 766 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) (h3 : 767 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 767 = 1 ∧ q < 767 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) (h3 : 768 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 768 = 1 ∧ q < 768 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime 769) (h3 : 769 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 769 = 1 ∧ q < 769 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_770 (hp : Nat.Prime 770) (h3 : 770 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 770 = 1 ∧ q < 770 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) (h3 : 771 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 771 = 1 ∧ q < 771 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) (h3 : 772 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 772 = 1 ∧ q < 772 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime 773) (h3 : 773 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 773 = 1 ∧ q < 773 ^ 2 :=
  ⟨4639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hp : Nat.Prime 774) (h3 : 774 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 774 = 1 ∧ q < 774 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) (h3 : 775 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 775 = 1 ∧ q < 775 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) (h3 : 776 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 776 = 1 ∧ q < 776 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) (h3 : 777 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 777 = 1 ∧ q < 777 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) (h3 : 778 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 778 = 1 ∧ q < 778 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) (h3 : 779 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 779 = 1 ∧ q < 779 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) (h3 : 780 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 780 = 1 ∧ q < 780 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) (h3 : 781 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 781 = 1 ∧ q < 781 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) (h3 : 782 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 782 = 1 ∧ q < 782 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) (h3 : 783 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 783 = 1 ∧ q < 783 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) (h3 : 784 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 784 = 1 ∧ q < 784 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) (h3 : 785 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 785 = 1 ∧ q < 785 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) (h3 : 786 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 786 = 1 ∧ q < 786 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime 787) (h3 : 787 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 787 = 1 ∧ q < 787 ^ 2 :=
  by exact absurd h3 (by norm_num)
private theorem exists_788 (hp : Nat.Prime 788) (h3 : 788 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 788 = 1 ∧ q < 788 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) (h3 : 789 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 789 = 1 ∧ q < 789 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) (h3 : 790 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 790 = 1 ∧ q < 790 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) (h3 : 791 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 791 = 1 ∧ q < 791 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) (h3 : 792 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 792 = 1 ∧ q < 792 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) (h3 : 793 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 793 = 1 ∧ q < 793 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) (h3 : 794 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 794 = 1 ∧ q < 794 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) (h3 : 795 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 795 = 1 ∧ q < 795 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) (h3 : 796 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 796 = 1 ∧ q < 796 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime 797) (h3 : 797 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 797 = 1 ∧ q < 797 ^ 2 :=
  ⟨4783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hp : Nat.Prime 798) (h3 : 798 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 798 = 1 ∧ q < 798 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) (h3 : 799 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 799 = 1 ∧ q < 799 ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) (h3 : 800 % 3 = 2) : ∃ q : ℕ, q.Prime ∧ q % 800 = 1 ∧ q < 800 ^ 2 :=
  by exact absurd hp (by norm_num)

private theorem block_601_625 (p : ℕ) (hlo : 601 ≤ p) (hhi : p ≤ 625) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (p : ℕ) (hlo : 626 ≤ p) (hhi : p ≤ 650) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
private theorem block_651_675 (p : ℕ) (hlo : 651 ≤ p) (hhi : p ≤ 675) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (p : ℕ) (hlo : 676 ≤ p) (hhi : p ≤ 700) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
private theorem block_751_775 (p : ℕ) (hlo : 751 ≤ p) (hhi : p ≤ 775) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_751 h0 h1
  · exact exists_752 h0 h1
  · exact exists_753 h0 h1
  · exact exists_754 h0 h1
  · exact exists_755 h0 h1
  · exact exists_756 h0 h1
  · exact exists_757 h0 h1
  · exact exists_758 h0 h1
  · exact exists_759 h0 h1
  · exact exists_760 h0 h1
  · exact exists_761 h0 h1
  · exact exists_762 h0 h1
  · exact exists_763 h0 h1
  · exact exists_764 h0 h1
  · exact exists_765 h0 h1
  · exact exists_766 h0 h1
  · exact exists_767 h0 h1
  · exact exists_768 h0 h1
  · exact exists_769 h0 h1
  · exact exists_770 h0 h1
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
private theorem block_776_800 (p : ℕ) (hlo : 776 ≤ p) (hhi : p ≤ 800) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
  interval_cases p
  · exact exists_776 h0 h1
  · exact exists_777 h0 h1
  · exact exists_778 h0 h1
  · exact exists_779 h0 h1
  · exact exists_780 h0 h1
  · exact exists_781 h0 h1
  · exact exists_782 h0 h1
  · exact exists_783 h0 h1
  · exact exists_784 h0 h1
  · exact exists_785 h0 h1
  · exact exists_786 h0 h1
  · exact exists_787 h0 h1
  · exact exists_788 h0 h1
  · exact exists_789 h0 h1
  · exact exists_790 h0 h1
  · exact exists_791 h0 h1
  · exact exists_792 h0 h1
  · exact exists_793 h0 h1
  · exact exists_794 h0 h1
  · exact exists_795 h0 h1
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1

private theorem of_range (p : ℕ) (hlo : 601 ≤ p) (hN : p ≤ 800) (h0 : p.Prime) (h1 : p % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2 := by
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
  rcases Nat.lt_or_ge p 751 with h751 | h751
  · exact block_726_750 p h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge p 776 with h776 | h776
  · exact block_751_775 p h751 (Nat.lt_succ_iff.mp h776) h0 h1
  exact block_776_800 p h776 hN h0 h1

def H1 : Prop := ∀ p : ℕ, 600 < p → p ≤ 800 → p.Prime → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

def H2 : Prop := ∀ p : ℕ, 800 < p → p.Prime → p % 3 = 2 → ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1
  have hl : 601 ≤ p := by omega
  exact of_range p hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a066674_R1_H2_R1.H2 := by
  intro h1 h2 p a0 hlo a1
  by_cases hle : p ≤ 800
  · exact h1 p hlo hle a0 a1
  · exact h2 p (by omega) a0 a1

end OMA.R_oeis_a066674_R1_H2_R1_H2_R1
