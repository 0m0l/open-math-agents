import OMAReductions.R_oeis_a243374_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a243374.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a243374

private theorem exists_651 (hd : 651 % 10 = 1 ∨ 651 % 10 = 3 ∨ 651 % 10 = 7 ∨ 651 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 651 k).Prime ∧ (cat k 651).Prime :=
  ⟨41, by norm_num, by rw [show cat 651 41 = 65141 by decide]; norm_num, by rw [show cat 41 651 = 41651 by decide]; norm_num⟩
private theorem exists_652 (hd : 652 % 10 = 1 ∨ 652 % 10 = 3 ∨ 652 % 10 = 7 ∨ 652 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 652 k).Prime ∧ (cat k 652).Prime :=
  by omega
private theorem exists_653 (hd : 653 % 10 = 1 ∨ 653 % 10 = 3 ∨ 653 % 10 = 7 ∨ 653 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 653 k).Prime ∧ (cat k 653).Prime :=
  ⟨27, by norm_num, by rw [show cat 653 27 = 65327 by decide]; norm_num, by rw [show cat 27 653 = 27653 by decide]; norm_num⟩
private theorem exists_654 (hd : 654 % 10 = 1 ∨ 654 % 10 = 3 ∨ 654 % 10 = 7 ∨ 654 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 654 k).Prime ∧ (cat k 654).Prime :=
  by omega
private theorem exists_655 (hd : 655 % 10 = 1 ∨ 655 % 10 = 3 ∨ 655 % 10 = 7 ∨ 655 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 655 k).Prime ∧ (cat k 655).Prime :=
  by omega
private theorem exists_656 (hd : 656 % 10 = 1 ∨ 656 % 10 = 3 ∨ 656 % 10 = 7 ∨ 656 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 656 k).Prime ∧ (cat k 656).Prime :=
  by omega
private theorem exists_657 (hd : 657 % 10 = 1 ∨ 657 % 10 = 3 ∨ 657 % 10 = 7 ∨ 657 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 657 k).Prime ∧ (cat k 657).Prime :=
  ⟨1, by norm_num, by rw [show cat 657 1 = 6571 by decide]; norm_num, by rw [show cat 1 657 = 1657 by decide]; norm_num⟩
private theorem exists_658 (hd : 658 % 10 = 1 ∨ 658 % 10 = 3 ∨ 658 % 10 = 7 ∨ 658 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 658 k).Prime ∧ (cat k 658).Prime :=
  by omega
private theorem exists_659 (hd : 659 % 10 = 1 ∨ 659 % 10 = 3 ∨ 659 % 10 = 7 ∨ 659 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 659 k).Prime ∧ (cat k 659).Prime :=
  ⟨51, by norm_num, by rw [show cat 659 51 = 65951 by decide]; norm_num, by rw [show cat 51 659 = 51659 by decide]; norm_num⟩
private theorem exists_660 (hd : 660 % 10 = 1 ∨ 660 % 10 = 3 ∨ 660 % 10 = 7 ∨ 660 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 660 k).Prime ∧ (cat k 660).Prime :=
  by omega
private theorem exists_661 (hd : 661 % 10 = 1 ∨ 661 % 10 = 3 ∨ 661 % 10 = 7 ∨ 661 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 661 k).Prime ∧ (cat k 661).Prime :=
  ⟨9, by norm_num, by rw [show cat 661 9 = 6619 by decide]; norm_num, by rw [show cat 9 661 = 9661 by decide]; norm_num⟩
private theorem exists_662 (hd : 662 % 10 = 1 ∨ 662 % 10 = 3 ∨ 662 % 10 = 7 ∨ 662 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 662 k).Prime ∧ (cat k 662).Prime :=
  by omega
private theorem exists_663 (hd : 663 % 10 = 1 ∨ 663 % 10 = 3 ∨ 663 % 10 = 7 ∨ 663 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 663 k).Prime ∧ (cat k 663).Prime :=
  ⟨37, by norm_num, by rw [show cat 663 37 = 66337 by decide]; norm_num, by rw [show cat 37 663 = 37663 by decide]; norm_num⟩
private theorem exists_664 (hd : 664 % 10 = 1 ∨ 664 % 10 = 3 ∨ 664 % 10 = 7 ∨ 664 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 664 k).Prime ∧ (cat k 664).Prime :=
  by omega
private theorem exists_665 (hd : 665 % 10 = 1 ∨ 665 % 10 = 3 ∨ 665 % 10 = 7 ∨ 665 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 665 k).Prime ∧ (cat k 665).Prime :=
  by omega
private theorem exists_666 (hd : 666 % 10 = 1 ∨ 666 % 10 = 3 ∨ 666 % 10 = 7 ∨ 666 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 666 k).Prime ∧ (cat k 666).Prime :=
  by omega
private theorem exists_667 (hd : 667 % 10 = 1 ∨ 667 % 10 = 3 ∨ 667 % 10 = 7 ∨ 667 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 667 k).Prime ∧ (cat k 667).Prime :=
  ⟨39, by norm_num, by rw [show cat 667 39 = 66739 by decide]; norm_num, by rw [show cat 39 667 = 39667 by decide]; norm_num⟩
private theorem exists_668 (hd : 668 % 10 = 1 ∨ 668 % 10 = 3 ∨ 668 % 10 = 7 ∨ 668 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 668 k).Prime ∧ (cat k 668).Prime :=
  by omega
private theorem exists_669 (hd : 669 % 10 = 1 ∨ 669 % 10 = 3 ∨ 669 % 10 = 7 ∨ 669 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 669 k).Prime ∧ (cat k 669).Prime :=
  ⟨1, by norm_num, by rw [show cat 669 1 = 6691 by decide]; norm_num, by rw [show cat 1 669 = 1669 by decide]; norm_num⟩
private theorem exists_670 (hd : 670 % 10 = 1 ∨ 670 % 10 = 3 ∨ 670 % 10 = 7 ∨ 670 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 670 k).Prime ∧ (cat k 670).Prime :=
  by omega
private theorem exists_671 (hd : 671 % 10 = 1 ∨ 671 % 10 = 3 ∨ 671 % 10 = 7 ∨ 671 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 671 k).Prime ∧ (cat k 671).Prime :=
  ⟨29, by norm_num, by rw [show cat 671 29 = 67129 by decide]; norm_num, by rw [show cat 29 671 = 29671 by decide]; norm_num⟩
private theorem exists_672 (hd : 672 % 10 = 1 ∨ 672 % 10 = 3 ∨ 672 % 10 = 7 ∨ 672 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 672 k).Prime ∧ (cat k 672).Prime :=
  by omega
private theorem exists_673 (hd : 673 % 10 = 1 ∨ 673 % 10 = 3 ∨ 673 % 10 = 7 ∨ 673 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 673 k).Prime ∧ (cat k 673).Prime :=
  ⟨3, by norm_num, by rw [show cat 673 3 = 6733 by decide]; norm_num, by rw [show cat 3 673 = 3673 by decide]; norm_num⟩
private theorem exists_674 (hd : 674 % 10 = 1 ∨ 674 % 10 = 3 ∨ 674 % 10 = 7 ∨ 674 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 674 k).Prime ∧ (cat k 674).Prime :=
  by omega
private theorem exists_675 (hd : 675 % 10 = 1 ∨ 675 % 10 = 3 ∨ 675 % 10 = 7 ∨ 675 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 675 k).Prime ∧ (cat k 675).Prime :=
  by omega
private theorem exists_676 (hd : 676 % 10 = 1 ∨ 676 % 10 = 3 ∨ 676 % 10 = 7 ∨ 676 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 676 k).Prime ∧ (cat k 676).Prime :=
  by omega
private theorem exists_677 (hd : 677 % 10 = 1 ∨ 677 % 10 = 3 ∨ 677 % 10 = 7 ∨ 677 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 677 k).Prime ∧ (cat k 677).Prime :=
  ⟨9, by norm_num, by rw [show cat 677 9 = 6779 by decide]; norm_num, by rw [show cat 9 677 = 9677 by decide]; norm_num⟩
private theorem exists_678 (hd : 678 % 10 = 1 ∨ 678 % 10 = 3 ∨ 678 % 10 = 7 ∨ 678 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 678 k).Prime ∧ (cat k 678).Prime :=
  by omega
private theorem exists_679 (hd : 679 % 10 = 1 ∨ 679 % 10 = 3 ∨ 679 % 10 = 7 ∨ 679 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 679 k).Prime ∧ (cat k 679).Prime :=
  ⟨33, by norm_num, by rw [show cat 679 33 = 67933 by decide]; norm_num, by rw [show cat 33 679 = 33679 by decide]; norm_num⟩
private theorem exists_680 (hd : 680 % 10 = 1 ∨ 680 % 10 = 3 ∨ 680 % 10 = 7 ∨ 680 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 680 k).Prime ∧ (cat k 680).Prime :=
  by omega
private theorem exists_681 (hd : 681 % 10 = 1 ∨ 681 % 10 = 3 ∨ 681 % 10 = 7 ∨ 681 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 681 k).Prime ∧ (cat k 681).Prime :=
  ⟨11, by norm_num, by rw [show cat 681 11 = 68111 by decide]; norm_num, by rw [show cat 11 681 = 11681 by decide]; norm_num⟩
private theorem exists_682 (hd : 682 % 10 = 1 ∨ 682 % 10 = 3 ∨ 682 % 10 = 7 ∨ 682 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 682 k).Prime ∧ (cat k 682).Prime :=
  by omega
private theorem exists_683 (hd : 683 % 10 = 1 ∨ 683 % 10 = 3 ∨ 683 % 10 = 7 ∨ 683 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 683 k).Prime ∧ (cat k 683).Prime :=
  ⟨29, by norm_num, by rw [show cat 683 29 = 68329 by decide]; norm_num, by rw [show cat 29 683 = 29683 by decide]; norm_num⟩
private theorem exists_684 (hd : 684 % 10 = 1 ∨ 684 % 10 = 3 ∨ 684 % 10 = 7 ∨ 684 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 684 k).Prime ∧ (cat k 684).Prime :=
  by omega
private theorem exists_685 (hd : 685 % 10 = 1 ∨ 685 % 10 = 3 ∨ 685 % 10 = 7 ∨ 685 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 685 k).Prime ∧ (cat k 685).Prime :=
  by omega
private theorem exists_686 (hd : 686 % 10 = 1 ∨ 686 % 10 = 3 ∨ 686 % 10 = 7 ∨ 686 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 686 k).Prime ∧ (cat k 686).Prime :=
  by omega
private theorem exists_687 (hd : 687 % 10 = 1 ∨ 687 % 10 = 3 ∨ 687 % 10 = 7 ∨ 687 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 687 k).Prime ∧ (cat k 687).Prime :=
  ⟨13, by norm_num, by rw [show cat 687 13 = 68713 by decide]; norm_num, by rw [show cat 13 687 = 13687 by decide]; norm_num⟩
private theorem exists_688 (hd : 688 % 10 = 1 ∨ 688 % 10 = 3 ∨ 688 % 10 = 7 ∨ 688 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 688 k).Prime ∧ (cat k 688).Prime :=
  by omega
private theorem exists_689 (hd : 689 % 10 = 1 ∨ 689 % 10 = 3 ∨ 689 % 10 = 7 ∨ 689 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 689 k).Prime ∧ (cat k 689).Prime :=
  ⟨9, by norm_num, by rw [show cat 689 9 = 6899 by decide]; norm_num, by rw [show cat 9 689 = 9689 by decide]; norm_num⟩
private theorem exists_690 (hd : 690 % 10 = 1 ∨ 690 % 10 = 3 ∨ 690 % 10 = 7 ∨ 690 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 690 k).Prime ∧ (cat k 690).Prime :=
  by omega
private theorem exists_691 (hd : 691 % 10 = 1 ∨ 691 % 10 = 3 ∨ 691 % 10 = 7 ∨ 691 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 691 k).Prime ∧ (cat k 691).Prime :=
  ⟨7, by norm_num, by rw [show cat 691 7 = 6917 by decide]; norm_num, by rw [show cat 7 691 = 7691 by decide]; norm_num⟩
private theorem exists_692 (hd : 692 % 10 = 1 ∨ 692 % 10 = 3 ∨ 692 % 10 = 7 ∨ 692 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 692 k).Prime ∧ (cat k 692).Prime :=
  by omega
private theorem exists_693 (hd : 693 % 10 = 1 ∨ 693 % 10 = 3 ∨ 693 % 10 = 7 ∨ 693 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 693 k).Prime ∧ (cat k 693).Prime :=
  ⟨13, by norm_num, by rw [show cat 693 13 = 69313 by decide]; norm_num, by rw [show cat 13 693 = 13693 by decide]; norm_num⟩
private theorem exists_694 (hd : 694 % 10 = 1 ∨ 694 % 10 = 3 ∨ 694 % 10 = 7 ∨ 694 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 694 k).Prime ∧ (cat k 694).Prime :=
  by omega
private theorem exists_695 (hd : 695 % 10 = 1 ∨ 695 % 10 = 3 ∨ 695 % 10 = 7 ∨ 695 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 695 k).Prime ∧ (cat k 695).Prime :=
  by omega
private theorem exists_696 (hd : 696 % 10 = 1 ∨ 696 % 10 = 3 ∨ 696 % 10 = 7 ∨ 696 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 696 k).Prime ∧ (cat k 696).Prime :=
  by omega
private theorem exists_697 (hd : 697 % 10 = 1 ∨ 697 % 10 = 3 ∨ 697 % 10 = 7 ∨ 697 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 697 k).Prime ∧ (cat k 697).Prime :=
  ⟨1, by norm_num, by rw [show cat 697 1 = 6971 by decide]; norm_num, by rw [show cat 1 697 = 1697 by decide]; norm_num⟩
private theorem exists_698 (hd : 698 % 10 = 1 ∨ 698 % 10 = 3 ∨ 698 % 10 = 7 ∨ 698 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 698 k).Prime ∧ (cat k 698).Prime :=
  by omega
private theorem exists_699 (hd : 699 % 10 = 1 ∨ 699 % 10 = 3 ∨ 699 % 10 = 7 ∨ 699 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 699 k).Prime ∧ (cat k 699).Prime :=
  ⟨1, by norm_num, by rw [show cat 699 1 = 6991 by decide]; norm_num, by rw [show cat 1 699 = 1699 by decide]; norm_num⟩
private theorem exists_700 (hd : 700 % 10 = 1 ∨ 700 % 10 = 3 ∨ 700 % 10 = 7 ∨ 700 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 700 k).Prime ∧ (cat k 700).Prime :=
  by omega
private theorem exists_701 (hd : 701 % 10 = 1 ∨ 701 % 10 = 3 ∨ 701 % 10 = 7 ∨ 701 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 701 k).Prime ∧ (cat k 701).Prime :=
  ⟨3, by norm_num, by rw [show cat 701 3 = 7013 by decide]; norm_num, by rw [show cat 3 701 = 3701 by decide]; norm_num⟩
private theorem exists_702 (hd : 702 % 10 = 1 ∨ 702 % 10 = 3 ∨ 702 % 10 = 7 ∨ 702 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 702 k).Prime ∧ (cat k 702).Prime :=
  by omega
private theorem exists_703 (hd : 703 % 10 = 1 ∨ 703 % 10 = 3 ∨ 703 % 10 = 7 ∨ 703 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 703 k).Prime ∧ (cat k 703).Prime :=
  ⟨81, by norm_num, by rw [show cat 703 81 = 70381 by decide]; norm_num, by rw [show cat 81 703 = 81703 by decide]; norm_num⟩
private theorem exists_704 (hd : 704 % 10 = 1 ∨ 704 % 10 = 3 ∨ 704 % 10 = 7 ∨ 704 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 704 k).Prime ∧ (cat k 704).Prime :=
  by omega
private theorem exists_705 (hd : 705 % 10 = 1 ∨ 705 % 10 = 3 ∨ 705 % 10 = 7 ∨ 705 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 705 k).Prime ∧ (cat k 705).Prime :=
  by omega
private theorem exists_706 (hd : 706 % 10 = 1 ∨ 706 % 10 = 3 ∨ 706 % 10 = 7 ∨ 706 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 706 k).Prime ∧ (cat k 706).Prime :=
  by omega
private theorem exists_707 (hd : 707 % 10 = 1 ∨ 707 % 10 = 3 ∨ 707 % 10 = 7 ∨ 707 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 707 k).Prime ∧ (cat k 707).Prime :=
  ⟨17, by norm_num, by rw [show cat 707 17 = 70717 by decide]; norm_num, by rw [show cat 17 707 = 17707 by decide]; norm_num⟩
private theorem exists_708 (hd : 708 % 10 = 1 ∨ 708 % 10 = 3 ∨ 708 % 10 = 7 ∨ 708 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 708 k).Prime ∧ (cat k 708).Prime :=
  by omega
private theorem exists_709 (hd : 709 % 10 = 1 ∨ 709 % 10 = 3 ∨ 709 % 10 = 7 ∨ 709 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 709 k).Prime ∧ (cat k 709).Prime :=
  ⟨13, by norm_num, by rw [show cat 709 13 = 70913 by decide]; norm_num, by rw [show cat 13 709 = 13709 by decide]; norm_num⟩
private theorem exists_710 (hd : 710 % 10 = 1 ∨ 710 % 10 = 3 ∨ 710 % 10 = 7 ∨ 710 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 710 k).Prime ∧ (cat k 710).Prime :=
  by omega
private theorem exists_711 (hd : 711 % 10 = 1 ∨ 711 % 10 = 3 ∨ 711 % 10 = 7 ∨ 711 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 711 k).Prime ∧ (cat k 711).Prime :=
  ⟨43, by norm_num, by rw [show cat 711 43 = 71143 by decide]; norm_num, by rw [show cat 43 711 = 43711 by decide]; norm_num⟩
private theorem exists_712 (hd : 712 % 10 = 1 ∨ 712 % 10 = 3 ∨ 712 % 10 = 7 ∨ 712 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 712 k).Prime ∧ (cat k 712).Prime :=
  by omega
private theorem exists_713 (hd : 713 % 10 = 1 ∨ 713 % 10 = 3 ∨ 713 % 10 = 7 ∨ 713 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 713 k).Prime ∧ (cat k 713).Prime :=
  ⟨17, by norm_num, by rw [show cat 713 17 = 71317 by decide]; norm_num, by rw [show cat 17 713 = 17713 by decide]; norm_num⟩
private theorem exists_714 (hd : 714 % 10 = 1 ∨ 714 % 10 = 3 ∨ 714 % 10 = 7 ∨ 714 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 714 k).Prime ∧ (cat k 714).Prime :=
  by omega
private theorem exists_715 (hd : 715 % 10 = 1 ∨ 715 % 10 = 3 ∨ 715 % 10 = 7 ∨ 715 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 715 k).Prime ∧ (cat k 715).Prime :=
  by omega
private theorem exists_716 (hd : 716 % 10 = 1 ∨ 716 % 10 = 3 ∨ 716 % 10 = 7 ∨ 716 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 716 k).Prime ∧ (cat k 716).Prime :=
  by omega
private theorem exists_717 (hd : 717 % 10 = 1 ∨ 717 % 10 = 3 ∨ 717 % 10 = 7 ∨ 717 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 717 k).Prime ∧ (cat k 717).Prime :=
  ⟨7, by norm_num, by rw [show cat 717 7 = 7177 by decide]; norm_num, by rw [show cat 7 717 = 7717 by decide]; norm_num⟩
private theorem exists_718 (hd : 718 % 10 = 1 ∨ 718 % 10 = 3 ∨ 718 % 10 = 7 ∨ 718 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 718 k).Prime ∧ (cat k 718).Prime :=
  by omega
private theorem exists_719 (hd : 719 % 10 = 1 ∨ 719 % 10 = 3 ∨ 719 % 10 = 7 ∨ 719 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 719 k).Prime ∧ (cat k 719).Prime :=
  ⟨3, by norm_num, by rw [show cat 719 3 = 7193 by decide]; norm_num, by rw [show cat 3 719 = 3719 by decide]; norm_num⟩
private theorem exists_720 (hd : 720 % 10 = 1 ∨ 720 % 10 = 3 ∨ 720 % 10 = 7 ∨ 720 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 720 k).Prime ∧ (cat k 720).Prime :=
  by omega
private theorem exists_721 (hd : 721 % 10 = 1 ∨ 721 % 10 = 3 ∨ 721 % 10 = 7 ∨ 721 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 721 k).Prime ∧ (cat k 721).Prime :=
  ⟨1, by norm_num, by rw [show cat 721 1 = 7211 by decide]; norm_num, by rw [show cat 1 721 = 1721 by decide]; norm_num⟩
private theorem exists_722 (hd : 722 % 10 = 1 ∨ 722 % 10 = 3 ∨ 722 % 10 = 7 ∨ 722 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 722 k).Prime ∧ (cat k 722).Prime :=
  by omega
private theorem exists_723 (hd : 723 % 10 = 1 ∨ 723 % 10 = 3 ∨ 723 % 10 = 7 ∨ 723 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 723 k).Prime ∧ (cat k 723).Prime :=
  ⟨7, by norm_num, by rw [show cat 723 7 = 7237 by decide]; norm_num, by rw [show cat 7 723 = 7723 by decide]; norm_num⟩
private theorem exists_724 (hd : 724 % 10 = 1 ∨ 724 % 10 = 3 ∨ 724 % 10 = 7 ∨ 724 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 724 k).Prime ∧ (cat k 724).Prime :=
  by omega
private theorem exists_725 (hd : 725 % 10 = 1 ∨ 725 % 10 = 3 ∨ 725 % 10 = 7 ∨ 725 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 725 k).Prime ∧ (cat k 725).Prime :=
  by omega
private theorem exists_726 (hd : 726 % 10 = 1 ∨ 726 % 10 = 3 ∨ 726 % 10 = 7 ∨ 726 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 726 k).Prime ∧ (cat k 726).Prime :=
  by omega
private theorem exists_727 (hd : 727 % 10 = 1 ∨ 727 % 10 = 3 ∨ 727 % 10 = 7 ∨ 727 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 727 k).Prime ∧ (cat k 727).Prime :=
  ⟨19, by norm_num, by rw [show cat 727 19 = 72719 by decide]; norm_num, by rw [show cat 19 727 = 19727 by decide]; norm_num⟩
private theorem exists_728 (hd : 728 % 10 = 1 ∨ 728 % 10 = 3 ∨ 728 % 10 = 7 ∨ 728 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 728 k).Prime ∧ (cat k 728).Prime :=
  by omega
private theorem exists_729 (hd : 729 % 10 = 1 ∨ 729 % 10 = 3 ∨ 729 % 10 = 7 ∨ 729 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 729 k).Prime ∧ (cat k 729).Prime :=
  ⟨31, by norm_num, by rw [show cat 729 31 = 72931 by decide]; norm_num, by rw [show cat 31 729 = 31729 by decide]; norm_num⟩
private theorem exists_730 (hd : 730 % 10 = 1 ∨ 730 % 10 = 3 ∨ 730 % 10 = 7 ∨ 730 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 730 k).Prime ∧ (cat k 730).Prime :=
  by omega
private theorem exists_731 (hd : 731 % 10 = 1 ∨ 731 % 10 = 3 ∨ 731 % 10 = 7 ∨ 731 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 731 k).Prime ∧ (cat k 731).Prime :=
  ⟨113, by norm_num, by rw [show cat 731 113 = 731113 by decide]; norm_num, by rw [show cat 113 731 = 113731 by decide]; norm_num⟩
private theorem exists_732 (hd : 732 % 10 = 1 ∨ 732 % 10 = 3 ∨ 732 % 10 = 7 ∨ 732 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 732 k).Prime ∧ (cat k 732).Prime :=
  by omega
private theorem exists_733 (hd : 733 % 10 = 1 ∨ 733 % 10 = 3 ∨ 733 % 10 = 7 ∨ 733 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 733 k).Prime ∧ (cat k 733).Prime :=
  ⟨1, by norm_num, by rw [show cat 733 1 = 7331 by decide]; norm_num, by rw [show cat 1 733 = 1733 by decide]; norm_num⟩
private theorem exists_734 (hd : 734 % 10 = 1 ∨ 734 % 10 = 3 ∨ 734 % 10 = 7 ∨ 734 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 734 k).Prime ∧ (cat k 734).Prime :=
  by omega
private theorem exists_735 (hd : 735 % 10 = 1 ∨ 735 % 10 = 3 ∨ 735 % 10 = 7 ∨ 735 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 735 k).Prime ∧ (cat k 735).Prime :=
  by omega
private theorem exists_736 (hd : 736 % 10 = 1 ∨ 736 % 10 = 3 ∨ 736 % 10 = 7 ∨ 736 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 736 k).Prime ∧ (cat k 736).Prime :=
  by omega
private theorem exists_737 (hd : 737 % 10 = 1 ∨ 737 % 10 = 3 ∨ 737 % 10 = 7 ∨ 737 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 737 k).Prime ∧ (cat k 737).Prime :=
  ⟨21, by norm_num, by rw [show cat 737 21 = 73721 by decide]; norm_num, by rw [show cat 21 737 = 21737 by decide]; norm_num⟩
private theorem exists_738 (hd : 738 % 10 = 1 ∨ 738 % 10 = 3 ∨ 738 % 10 = 7 ∨ 738 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 738 k).Prime ∧ (cat k 738).Prime :=
  by omega
private theorem exists_739 (hd : 739 % 10 = 1 ∨ 739 % 10 = 3 ∨ 739 % 10 = 7 ∨ 739 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 739 k).Prime ∧ (cat k 739).Prime :=
  ⟨3, by norm_num, by rw [show cat 739 3 = 7393 by decide]; norm_num, by rw [show cat 3 739 = 3739 by decide]; norm_num⟩
private theorem exists_740 (hd : 740 % 10 = 1 ∨ 740 % 10 = 3 ∨ 740 % 10 = 7 ∨ 740 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 740 k).Prime ∧ (cat k 740).Prime :=
  by omega
private theorem exists_741 (hd : 741 % 10 = 1 ∨ 741 % 10 = 3 ∨ 741 % 10 = 7 ∨ 741 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 741 k).Prime ∧ (cat k 741).Prime :=
  ⟨1, by norm_num, by rw [show cat 741 1 = 7411 by decide]; norm_num, by rw [show cat 1 741 = 1741 by decide]; norm_num⟩
private theorem exists_742 (hd : 742 % 10 = 1 ∨ 742 % 10 = 3 ∨ 742 % 10 = 7 ∨ 742 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 742 k).Prime ∧ (cat k 742).Prime :=
  by omega
private theorem exists_743 (hd : 743 % 10 = 1 ∨ 743 % 10 = 3 ∨ 743 % 10 = 7 ∨ 743 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 743 k).Prime ∧ (cat k 743).Prime :=
  ⟨11, by norm_num, by rw [show cat 743 11 = 74311 by decide]; norm_num, by rw [show cat 11 743 = 11743 by decide]; norm_num⟩
private theorem exists_744 (hd : 744 % 10 = 1 ∨ 744 % 10 = 3 ∨ 744 % 10 = 7 ∨ 744 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 744 k).Prime ∧ (cat k 744).Prime :=
  by omega
private theorem exists_745 (hd : 745 % 10 = 1 ∨ 745 % 10 = 3 ∨ 745 % 10 = 7 ∨ 745 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 745 k).Prime ∧ (cat k 745).Prime :=
  by omega
private theorem exists_746 (hd : 746 % 10 = 1 ∨ 746 % 10 = 3 ∨ 746 % 10 = 7 ∨ 746 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 746 k).Prime ∧ (cat k 746).Prime :=
  by omega
private theorem exists_747 (hd : 747 % 10 = 1 ∨ 747 % 10 = 3 ∨ 747 % 10 = 7 ∨ 747 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 747 k).Prime ∧ (cat k 747).Prime :=
  ⟨17, by norm_num, by rw [show cat 747 17 = 74717 by decide]; norm_num, by rw [show cat 17 747 = 17747 by decide]; norm_num⟩
private theorem exists_748 (hd : 748 % 10 = 1 ∨ 748 % 10 = 3 ∨ 748 % 10 = 7 ∨ 748 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 748 k).Prime ∧ (cat k 748).Prime :=
  by omega
private theorem exists_749 (hd : 749 % 10 = 1 ∨ 749 % 10 = 3 ∨ 749 % 10 = 7 ∨ 749 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 749 k).Prime ∧ (cat k 749).Prime :=
  ⟨9, by norm_num, by rw [show cat 749 9 = 7499 by decide]; norm_num, by rw [show cat 9 749 = 9749 by decide]; norm_num⟩
private theorem exists_750 (hd : 750 % 10 = 1 ∨ 750 % 10 = 3 ∨ 750 % 10 = 7 ∨ 750 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 750 k).Prime ∧ (cat k 750).Prime :=
  by omega
private theorem exists_751 (hd : 751 % 10 = 1 ∨ 751 % 10 = 3 ∨ 751 % 10 = 7 ∨ 751 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 751 k).Prime ∧ (cat k 751).Prime :=
  ⟨33, by norm_num, by rw [show cat 751 33 = 75133 by decide]; norm_num, by rw [show cat 33 751 = 33751 by decide]; norm_num⟩
private theorem exists_752 (hd : 752 % 10 = 1 ∨ 752 % 10 = 3 ∨ 752 % 10 = 7 ∨ 752 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 752 k).Prime ∧ (cat k 752).Prime :=
  by omega
private theorem exists_753 (hd : 753 % 10 = 1 ∨ 753 % 10 = 3 ∨ 753 % 10 = 7 ∨ 753 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 753 k).Prime ∧ (cat k 753).Prime :=
  ⟨7, by norm_num, by rw [show cat 753 7 = 7537 by decide]; norm_num, by rw [show cat 7 753 = 7753 by decide]; norm_num⟩
private theorem exists_754 (hd : 754 % 10 = 1 ∨ 754 % 10 = 3 ∨ 754 % 10 = 7 ∨ 754 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 754 k).Prime ∧ (cat k 754).Prime :=
  by omega
private theorem exists_755 (hd : 755 % 10 = 1 ∨ 755 % 10 = 3 ∨ 755 % 10 = 7 ∨ 755 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 755 k).Prime ∧ (cat k 755).Prime :=
  by omega
private theorem exists_756 (hd : 756 % 10 = 1 ∨ 756 % 10 = 3 ∨ 756 % 10 = 7 ∨ 756 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 756 k).Prime ∧ (cat k 756).Prime :=
  by omega
private theorem exists_757 (hd : 757 % 10 = 1 ∨ 757 % 10 = 3 ∨ 757 % 10 = 7 ∨ 757 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 757 k).Prime ∧ (cat k 757).Prime :=
  ⟨7, by norm_num, by rw [show cat 757 7 = 7577 by decide]; norm_num, by rw [show cat 7 757 = 7757 by decide]; norm_num⟩
private theorem exists_758 (hd : 758 % 10 = 1 ∨ 758 % 10 = 3 ∨ 758 % 10 = 7 ∨ 758 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 758 k).Prime ∧ (cat k 758).Prime :=
  by omega
private theorem exists_759 (hd : 759 % 10 = 1 ∨ 759 % 10 = 3 ∨ 759 % 10 = 7 ∨ 759 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 759 k).Prime ∧ (cat k 759).Prime :=
  ⟨1, by norm_num, by rw [show cat 759 1 = 7591 by decide]; norm_num, by rw [show cat 1 759 = 1759 by decide]; norm_num⟩
private theorem exists_760 (hd : 760 % 10 = 1 ∨ 760 % 10 = 3 ∨ 760 % 10 = 7 ∨ 760 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 760 k).Prime ∧ (cat k 760).Prime :=
  by omega
private theorem exists_761 (hd : 761 % 10 = 1 ∨ 761 % 10 = 3 ∨ 761 % 10 = 7 ∨ 761 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 761 k).Prime ∧ (cat k 761).Prime :=
  ⟨23, by norm_num, by rw [show cat 761 23 = 76123 by decide]; norm_num, by rw [show cat 23 761 = 23761 by decide]; norm_num⟩
private theorem exists_762 (hd : 762 % 10 = 1 ∨ 762 % 10 = 3 ∨ 762 % 10 = 7 ∨ 762 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 762 k).Prime ∧ (cat k 762).Prime :=
  by omega
private theorem exists_763 (hd : 763 % 10 = 1 ∨ 763 % 10 = 3 ∨ 763 % 10 = 7 ∨ 763 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 763 k).Prime ∧ (cat k 763).Prime :=
  ⟨67, by norm_num, by rw [show cat 763 67 = 76367 by decide]; norm_num, by rw [show cat 67 763 = 67763 by decide]; norm_num⟩
private theorem exists_764 (hd : 764 % 10 = 1 ∨ 764 % 10 = 3 ∨ 764 % 10 = 7 ∨ 764 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 764 k).Prime ∧ (cat k 764).Prime :=
  by omega
private theorem exists_765 (hd : 765 % 10 = 1 ∨ 765 % 10 = 3 ∨ 765 % 10 = 7 ∨ 765 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 765 k).Prime ∧ (cat k 765).Prime :=
  by omega
private theorem exists_766 (hd : 766 % 10 = 1 ∨ 766 % 10 = 3 ∨ 766 % 10 = 7 ∨ 766 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 766 k).Prime ∧ (cat k 766).Prime :=
  by omega
private theorem exists_767 (hd : 767 % 10 = 1 ∨ 767 % 10 = 3 ∨ 767 % 10 = 7 ∨ 767 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 767 k).Prime ∧ (cat k 767).Prime :=
  ⟨3, by norm_num, by rw [show cat 767 3 = 7673 by decide]; norm_num, by rw [show cat 3 767 = 3767 by decide]; norm_num⟩
private theorem exists_768 (hd : 768 % 10 = 1 ∨ 768 % 10 = 3 ∨ 768 % 10 = 7 ∨ 768 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 768 k).Prime ∧ (cat k 768).Prime :=
  by omega
private theorem exists_769 (hd : 769 % 10 = 1 ∨ 769 % 10 = 3 ∨ 769 % 10 = 7 ∨ 769 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 769 k).Prime ∧ (cat k 769).Prime :=
  ⟨9, by norm_num, by rw [show cat 769 9 = 7699 by decide]; norm_num, by rw [show cat 9 769 = 9769 by decide]; norm_num⟩
private theorem exists_770 (hd : 770 % 10 = 1 ∨ 770 % 10 = 3 ∨ 770 % 10 = 7 ∨ 770 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 770 k).Prime ∧ (cat k 770).Prime :=
  by omega
private theorem exists_771 (hd : 771 % 10 = 1 ∨ 771 % 10 = 3 ∨ 771 % 10 = 7 ∨ 771 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 771 k).Prime ∧ (cat k 771).Prime :=
  ⟨41, by norm_num, by rw [show cat 771 41 = 77141 by decide]; norm_num, by rw [show cat 41 771 = 41771 by decide]; norm_num⟩
private theorem exists_772 (hd : 772 % 10 = 1 ∨ 772 % 10 = 3 ∨ 772 % 10 = 7 ∨ 772 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 772 k).Prime ∧ (cat k 772).Prime :=
  by omega
private theorem exists_773 (hd : 773 % 10 = 1 ∨ 773 % 10 = 3 ∨ 773 % 10 = 7 ∨ 773 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 773 k).Prime ∧ (cat k 773).Prime :=
  ⟨23, by norm_num, by rw [show cat 773 23 = 77323 by decide]; norm_num, by rw [show cat 23 773 = 23773 by decide]; norm_num⟩
private theorem exists_774 (hd : 774 % 10 = 1 ∨ 774 % 10 = 3 ∨ 774 % 10 = 7 ∨ 774 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 774 k).Prime ∧ (cat k 774).Prime :=
  by omega
private theorem exists_775 (hd : 775 % 10 = 1 ∨ 775 % 10 = 3 ∨ 775 % 10 = 7 ∨ 775 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 775 k).Prime ∧ (cat k 775).Prime :=
  by omega
private theorem exists_776 (hd : 776 % 10 = 1 ∨ 776 % 10 = 3 ∨ 776 % 10 = 7 ∨ 776 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 776 k).Prime ∧ (cat k 776).Prime :=
  by omega
private theorem exists_777 (hd : 777 % 10 = 1 ∨ 777 % 10 = 3 ∨ 777 % 10 = 7 ∨ 777 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 777 k).Prime ∧ (cat k 777).Prime :=
  ⟨11, by norm_num, by rw [show cat 777 11 = 77711 by decide]; norm_num, by rw [show cat 11 777 = 11777 by decide]; norm_num⟩
private theorem exists_778 (hd : 778 % 10 = 1 ∨ 778 % 10 = 3 ∨ 778 % 10 = 7 ∨ 778 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 778 k).Prime ∧ (cat k 778).Prime :=
  by omega
private theorem exists_779 (hd : 779 % 10 = 1 ∨ 779 % 10 = 3 ∨ 779 % 10 = 7 ∨ 779 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 779 k).Prime ∧ (cat k 779).Prime :=
  ⟨3, by norm_num, by rw [show cat 779 3 = 7793 by decide]; norm_num, by rw [show cat 3 779 = 3779 by decide]; norm_num⟩
private theorem exists_780 (hd : 780 % 10 = 1 ∨ 780 % 10 = 3 ∨ 780 % 10 = 7 ∨ 780 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 780 k).Prime ∧ (cat k 780).Prime :=
  by omega
private theorem exists_781 (hd : 781 % 10 = 1 ∨ 781 % 10 = 3 ∨ 781 % 10 = 7 ∨ 781 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 781 k).Prime ∧ (cat k 781).Prime :=
  ⟨37, by norm_num, by rw [show cat 781 37 = 78137 by decide]; norm_num, by rw [show cat 37 781 = 37781 by decide]; norm_num⟩
private theorem exists_782 (hd : 782 % 10 = 1 ∨ 782 % 10 = 3 ∨ 782 % 10 = 7 ∨ 782 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 782 k).Prime ∧ (cat k 782).Prime :=
  by omega
private theorem exists_783 (hd : 783 % 10 = 1 ∨ 783 % 10 = 3 ∨ 783 % 10 = 7 ∨ 783 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 783 k).Prime ∧ (cat k 783).Prime :=
  ⟨11, by norm_num, by rw [show cat 783 11 = 78311 by decide]; norm_num, by rw [show cat 11 783 = 11783 by decide]; norm_num⟩
private theorem exists_784 (hd : 784 % 10 = 1 ∨ 784 % 10 = 3 ∨ 784 % 10 = 7 ∨ 784 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 784 k).Prime ∧ (cat k 784).Prime :=
  by omega
private theorem exists_785 (hd : 785 % 10 = 1 ∨ 785 % 10 = 3 ∨ 785 % 10 = 7 ∨ 785 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 785 k).Prime ∧ (cat k 785).Prime :=
  by omega
private theorem exists_786 (hd : 786 % 10 = 1 ∨ 786 % 10 = 3 ∨ 786 % 10 = 7 ∨ 786 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 786 k).Prime ∧ (cat k 786).Prime :=
  by omega
private theorem exists_787 (hd : 787 % 10 = 1 ∨ 787 % 10 = 3 ∨ 787 % 10 = 7 ∨ 787 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 787 k).Prime ∧ (cat k 787).Prime :=
  ⟨9, by norm_num, by rw [show cat 787 9 = 7879 by decide]; norm_num, by rw [show cat 9 787 = 9787 by decide]; norm_num⟩
private theorem exists_788 (hd : 788 % 10 = 1 ∨ 788 % 10 = 3 ∨ 788 % 10 = 7 ∨ 788 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 788 k).Prime ∧ (cat k 788).Prime :=
  by omega
private theorem exists_789 (hd : 789 % 10 = 1 ∨ 789 % 10 = 3 ∨ 789 % 10 = 7 ∨ 789 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 789 k).Prime ∧ (cat k 789).Prime :=
  ⟨29, by norm_num, by rw [show cat 789 29 = 78929 by decide]; norm_num, by rw [show cat 29 789 = 29789 by decide]; norm_num⟩
private theorem exists_790 (hd : 790 % 10 = 1 ∨ 790 % 10 = 3 ∨ 790 % 10 = 7 ∨ 790 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 790 k).Prime ∧ (cat k 790).Prime :=
  by omega
private theorem exists_791 (hd : 791 % 10 = 1 ∨ 791 % 10 = 3 ∨ 791 % 10 = 7 ∨ 791 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 791 k).Prime ∧ (cat k 791).Prime :=
  ⟨9, by norm_num, by rw [show cat 791 9 = 7919 by decide]; norm_num, by rw [show cat 9 791 = 9791 by decide]; norm_num⟩
private theorem exists_792 (hd : 792 % 10 = 1 ∨ 792 % 10 = 3 ∨ 792 % 10 = 7 ∨ 792 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 792 k).Prime ∧ (cat k 792).Prime :=
  by omega
private theorem exists_793 (hd : 793 % 10 = 1 ∨ 793 % 10 = 3 ∨ 793 % 10 = 7 ∨ 793 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 793 k).Prime ∧ (cat k 793).Prime :=
  ⟨3, by norm_num, by rw [show cat 793 3 = 7933 by decide]; norm_num, by rw [show cat 3 793 = 3793 by decide]; norm_num⟩
private theorem exists_794 (hd : 794 % 10 = 1 ∨ 794 % 10 = 3 ∨ 794 % 10 = 7 ∨ 794 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 794 k).Prime ∧ (cat k 794).Prime :=
  by omega
private theorem exists_795 (hd : 795 % 10 = 1 ∨ 795 % 10 = 3 ∨ 795 % 10 = 7 ∨ 795 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 795 k).Prime ∧ (cat k 795).Prime :=
  by omega
private theorem exists_796 (hd : 796 % 10 = 1 ∨ 796 % 10 = 3 ∨ 796 % 10 = 7 ∨ 796 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 796 k).Prime ∧ (cat k 796).Prime :=
  by omega
private theorem exists_797 (hd : 797 % 10 = 1 ∨ 797 % 10 = 3 ∨ 797 % 10 = 7 ∨ 797 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 797 k).Prime ∧ (cat k 797).Prime :=
  ⟨77, by norm_num, by rw [show cat 797 77 = 79777 by decide]; norm_num, by rw [show cat 77 797 = 77797 by decide]; norm_num⟩
private theorem exists_798 (hd : 798 % 10 = 1 ∨ 798 % 10 = 3 ∨ 798 % 10 = 7 ∨ 798 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 798 k).Prime ∧ (cat k 798).Prime :=
  by omega
private theorem exists_799 (hd : 799 % 10 = 1 ∨ 799 % 10 = 3 ∨ 799 % 10 = 7 ∨ 799 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 799 k).Prime ∧ (cat k 799).Prime :=
  ⟨39, by norm_num, by rw [show cat 799 39 = 79939 by decide]; norm_num, by rw [show cat 39 799 = 39799 by decide]; norm_num⟩
private theorem exists_800 (hd : 800 % 10 = 1 ∨ 800 % 10 = 3 ∨ 800 % 10 = 7 ∨ 800 % 10 = 9) : ∃ k : ℕ, 0 < k ∧ (cat 800 k).Prime ∧ (cat k 800).Prime :=
  by omega

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_651 h1
  · exact exists_652 h1
  · exact exists_653 h1
  · exact exists_654 h1
  · exact exists_655 h1
  · exact exists_656 h1
  · exact exists_657 h1
  · exact exists_658 h1
  · exact exists_659 h1
  · exact exists_660 h1
  · exact exists_661 h1
  · exact exists_662 h1
  · exact exists_663 h1
  · exact exists_664 h1
  · exact exists_665 h1
  · exact exists_666 h1
  · exact exists_667 h1
  · exact exists_668 h1
  · exact exists_669 h1
  · exact exists_670 h1
  · exact exists_671 h1
  · exact exists_672 h1
  · exact exists_673 h1
  · exact exists_674 h1
  · exact exists_675 h1
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_676 h1
  · exact exists_677 h1
  · exact exists_678 h1
  · exact exists_679 h1
  · exact exists_680 h1
  · exact exists_681 h1
  · exact exists_682 h1
  · exact exists_683 h1
  · exact exists_684 h1
  · exact exists_685 h1
  · exact exists_686 h1
  · exact exists_687 h1
  · exact exists_688 h1
  · exact exists_689 h1
  · exact exists_690 h1
  · exact exists_691 h1
  · exact exists_692 h1
  · exact exists_693 h1
  · exact exists_694 h1
  · exact exists_695 h1
  · exact exists_696 h1
  · exact exists_697 h1
  · exact exists_698 h1
  · exact exists_699 h1
  · exact exists_700 h1
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_701 h1
  · exact exists_702 h1
  · exact exists_703 h1
  · exact exists_704 h1
  · exact exists_705 h1
  · exact exists_706 h1
  · exact exists_707 h1
  · exact exists_708 h1
  · exact exists_709 h1
  · exact exists_710 h1
  · exact exists_711 h1
  · exact exists_712 h1
  · exact exists_713 h1
  · exact exists_714 h1
  · exact exists_715 h1
  · exact exists_716 h1
  · exact exists_717 h1
  · exact exists_718 h1
  · exact exists_719 h1
  · exact exists_720 h1
  · exact exists_721 h1
  · exact exists_722 h1
  · exact exists_723 h1
  · exact exists_724 h1
  · exact exists_725 h1
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_726 h1
  · exact exists_727 h1
  · exact exists_728 h1
  · exact exists_729 h1
  · exact exists_730 h1
  · exact exists_731 h1
  · exact exists_732 h1
  · exact exists_733 h1
  · exact exists_734 h1
  · exact exists_735 h1
  · exact exists_736 h1
  · exact exists_737 h1
  · exact exists_738 h1
  · exact exists_739 h1
  · exact exists_740 h1
  · exact exists_741 h1
  · exact exists_742 h1
  · exact exists_743 h1
  · exact exists_744 h1
  · exact exists_745 h1
  · exact exists_746 h1
  · exact exists_747 h1
  · exact exists_748 h1
  · exact exists_749 h1
  · exact exists_750 h1
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_751 h1
  · exact exists_752 h1
  · exact exists_753 h1
  · exact exists_754 h1
  · exact exists_755 h1
  · exact exists_756 h1
  · exact exists_757 h1
  · exact exists_758 h1
  · exact exists_759 h1
  · exact exists_760 h1
  · exact exists_761 h1
  · exact exists_762 h1
  · exact exists_763 h1
  · exact exists_764 h1
  · exact exists_765 h1
  · exact exists_766 h1
  · exact exists_767 h1
  · exact exists_768 h1
  · exact exists_769 h1
  · exact exists_770 h1
  · exact exists_771 h1
  · exact exists_772 h1
  · exact exists_773 h1
  · exact exists_774 h1
  · exact exists_775 h1
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  interval_cases n
  · exact exists_776 h1
  · exact exists_777 h1
  · exact exists_778 h1
  · exact exists_779 h1
  · exact exists_780 h1
  · exact exists_781 h1
  · exact exists_782 h1
  · exact exists_783 h1
  · exact exists_784 h1
  · exact exists_785 h1
  · exact exists_786 h1
  · exact exists_787 h1
  · exact exists_788 h1
  · exact exists_789 h1
  · exact exists_790 h1
  · exact exists_791 h1
  · exact exists_792 h1
  · exact exists_793 h1
  · exact exists_794 h1
  · exact exists_795 h1
  · exact exists_796 h1
  · exact exists_797 h1
  · exact exists_798 h1
  · exact exists_799 h1
  · exact exists_800 h1

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : 0 < n) (h1 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) :
    ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0 h1
  exact block_776_800 n h776 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

def H2 : Prop := ∀ n : ℕ, 800 < n → 0 < n → n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9 → ∃ k : ℕ, 0 < k ∧ (cat n k).Prime ∧ (cat k n).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a243374_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a243374_R1_H2_R1_H2_R1_H2_R1
