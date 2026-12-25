import OMAReductions.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401145.R1.H2.R1.H2.R1.H2.R1 at n = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (he : Even 651) (h1 : ¬ Nat.Prime (2 * 651 - 1)) (h2 : ¬ Nat.Prime (3 * 651 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 651 ∧ Nat.Prime (651 + a * (651 - a)) :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) (h1 : ¬ Nat.Prime (2 * 652 - 1)) (h2 : ¬ Nat.Prime (3 * 652 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 652 ∧ Nat.Prime (652 + a * (652 - a)) :=
  absurd (by norm_num) h1
private theorem exists_653 (he : Even 653) (h1 : ¬ Nat.Prime (2 * 653 - 1)) (h2 : ¬ Nat.Prime (3 * 653 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 653 ∧ Nat.Prime (653 + a * (653 - a)) :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) (h1 : ¬ Nat.Prime (2 * 654 - 1)) (h2 : ¬ Nat.Prime (3 * 654 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 654 ∧ Nat.Prime (654 + a * (654 - a)) :=
  absurd (by norm_num) h1
private theorem exists_655 (he : Even 655) (h1 : ¬ Nat.Prime (2 * 655 - 1)) (h2 : ¬ Nat.Prime (3 * 655 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 655 ∧ Nat.Prime (655 + a * (655 - a)) :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) (h1 : ¬ Nat.Prime (2 * 656 - 1)) (h2 : ¬ Nat.Prime (3 * 656 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 656 ∧ Nat.Prime (656 + a * (656 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (he : Even 657) (h1 : ¬ Nat.Prime (2 * 657 - 1)) (h2 : ¬ Nat.Prime (3 * 657 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 657 ∧ Nat.Prime (657 + a * (657 - a)) :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) (h1 : ¬ Nat.Prime (2 * 658 - 1)) (h2 : ¬ Nat.Prime (3 * 658 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 658 ∧ Nat.Prime (658 + a * (658 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (he : Even 659) (h1 : ¬ Nat.Prime (2 * 659 - 1)) (h2 : ¬ Nat.Prime (3 * 659 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 659 ∧ Nat.Prime (659 + a * (659 - a)) :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) (h1 : ¬ Nat.Prime (2 * 660 - 1)) (h2 : ¬ Nat.Prime (3 * 660 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 660 ∧ Nat.Prime (660 + a * (660 - a)) :=
  absurd (by norm_num) h1
private theorem exists_661 (he : Even 661) (h1 : ¬ Nat.Prime (2 * 661 - 1)) (h2 : ¬ Nat.Prime (3 * 661 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 661 ∧ Nat.Prime (661 + a * (661 - a)) :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) (h1 : ¬ Nat.Prime (2 * 662 - 1)) (h2 : ¬ Nat.Prime (3 * 662 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 662 ∧ Nat.Prime (662 + a * (662 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (he : Even 663) (h1 : ¬ Nat.Prime (2 * 663 - 1)) (h2 : ¬ Nat.Prime (3 * 663 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 663 ∧ Nat.Prime (663 + a * (663 - a)) :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) (h1 : ¬ Nat.Prime (2 * 664 - 1)) (h2 : ¬ Nat.Prime (3 * 664 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 664 ∧ Nat.Prime (664 + a * (664 - a)) :=
  absurd (by norm_num) h1
private theorem exists_665 (he : Even 665) (h1 : ¬ Nat.Prime (2 * 665 - 1)) (h2 : ¬ Nat.Prime (3 * 665 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 665 ∧ Nat.Prime (665 + a * (665 - a)) :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) (h1 : ¬ Nat.Prime (2 * 666 - 1)) (h2 : ¬ Nat.Prime (3 * 666 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 666 ∧ Nat.Prime (666 + a * (666 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (he : Even 667) (h1 : ¬ Nat.Prime (2 * 667 - 1)) (h2 : ¬ Nat.Prime (3 * 667 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 667 ∧ Nat.Prime (667 + a * (667 - a)) :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) (h1 : ¬ Nat.Prime (2 * 668 - 1)) (h2 : ¬ Nat.Prime (3 * 668 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 668 ∧ Nat.Prime (668 + a * (668 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (he : Even 669) (h1 : ¬ Nat.Prime (2 * 669 - 1)) (h2 : ¬ Nat.Prime (3 * 669 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 669 ∧ Nat.Prime (669 + a * (669 - a)) :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) (h1 : ¬ Nat.Prime (2 * 670 - 1)) (h2 : ¬ Nat.Prime (3 * 670 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 670 ∧ Nat.Prime (670 + a * (670 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (he : Even 671) (h1 : ¬ Nat.Prime (2 * 671 - 1)) (h2 : ¬ Nat.Prime (3 * 671 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 671 ∧ Nat.Prime (671 + a * (671 - a)) :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) (h1 : ¬ Nat.Prime (2 * 672 - 1)) (h2 : ¬ Nat.Prime (3 * 672 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 672 ∧ Nat.Prime (672 + a * (672 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (he : Even 673) (h1 : ¬ Nat.Prime (2 * 673 - 1)) (h2 : ¬ Nat.Prime (3 * 673 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 673 ∧ Nat.Prime (673 + a * (673 - a)) :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) (h1 : ¬ Nat.Prime (2 * 674 - 1)) (h2 : ¬ Nat.Prime (3 * 674 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 674 ∧ Nat.Prime (674 + a * (674 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (he : Even 675) (h1 : ¬ Nat.Prime (2 * 675 - 1)) (h2 : ¬ Nat.Prime (3 * 675 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 675 ∧ Nat.Prime (675 + a * (675 - a)) :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) (h1 : ¬ Nat.Prime (2 * 676 - 1)) (h2 : ¬ Nat.Prime (3 * 676 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 676 ∧ Nat.Prime (676 + a * (676 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (he : Even 677) (h1 : ¬ Nat.Prime (2 * 677 - 1)) (h2 : ¬ Nat.Prime (3 * 677 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 677 ∧ Nat.Prime (677 + a * (677 - a)) :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) (h1 : ¬ Nat.Prime (2 * 678 - 1)) (h2 : ¬ Nat.Prime (3 * 678 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 678 ∧ Nat.Prime (678 + a * (678 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (he : Even 679) (h1 : ¬ Nat.Prime (2 * 679 - 1)) (h2 : ¬ Nat.Prime (3 * 679 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 679 ∧ Nat.Prime (679 + a * (679 - a)) :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) (h1 : ¬ Nat.Prime (2 * 680 - 1)) (h2 : ¬ Nat.Prime (3 * 680 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 680 ∧ Nat.Prime (680 + a * (680 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (he : Even 681) (h1 : ¬ Nat.Prime (2 * 681 - 1)) (h2 : ¬ Nat.Prime (3 * 681 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 681 ∧ Nat.Prime (681 + a * (681 - a)) :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) (h1 : ¬ Nat.Prime (2 * 682 - 1)) (h2 : ¬ Nat.Prime (3 * 682 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 682 ∧ Nat.Prime (682 + a * (682 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (he : Even 683) (h1 : ¬ Nat.Prime (2 * 683 - 1)) (h2 : ¬ Nat.Prime (3 * 683 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 683 ∧ Nat.Prime (683 + a * (683 - a)) :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) (h1 : ¬ Nat.Prime (2 * 684 - 1)) (h2 : ¬ Nat.Prime (3 * 684 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 684 ∧ Nat.Prime (684 + a * (684 - a)) :=
  absurd (by norm_num) h1
private theorem exists_685 (he : Even 685) (h1 : ¬ Nat.Prime (2 * 685 - 1)) (h2 : ¬ Nat.Prime (3 * 685 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 685 ∧ Nat.Prime (685 + a * (685 - a)) :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) (h1 : ¬ Nat.Prime (2 * 686 - 1)) (h2 : ¬ Nat.Prime (3 * 686 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 686 ∧ Nat.Prime (686 + a * (686 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (he : Even 687) (h1 : ¬ Nat.Prime (2 * 687 - 1)) (h2 : ¬ Nat.Prime (3 * 687 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 687 ∧ Nat.Prime (687 + a * (687 - a)) :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) (h1 : ¬ Nat.Prime (2 * 688 - 1)) (h2 : ¬ Nat.Prime (3 * 688 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 688 ∧ Nat.Prime (688 + a * (688 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (he : Even 689) (h1 : ¬ Nat.Prime (2 * 689 - 1)) (h2 : ¬ Nat.Prime (3 * 689 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 689 ∧ Nat.Prime (689 + a * (689 - a)) :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) (h1 : ¬ Nat.Prime (2 * 690 - 1)) (h2 : ¬ Nat.Prime (3 * 690 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 690 ∧ Nat.Prime (690 + a * (690 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (he : Even 691) (h1 : ¬ Nat.Prime (2 * 691 - 1)) (h2 : ¬ Nat.Prime (3 * 691 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 691 ∧ Nat.Prime (691 + a * (691 - a)) :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) (h1 : ¬ Nat.Prime (2 * 692 - 1)) (h2 : ¬ Nat.Prime (3 * 692 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 692 ∧ Nat.Prime (692 + a * (692 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (he : Even 693) (h1 : ¬ Nat.Prime (2 * 693 - 1)) (h2 : ¬ Nat.Prime (3 * 693 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 693 ∧ Nat.Prime (693 + a * (693 - a)) :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) (h1 : ¬ Nat.Prime (2 * 694 - 1)) (h2 : ¬ Nat.Prime (3 * 694 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 694 ∧ Nat.Prime (694 + a * (694 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (he : Even 695) (h1 : ¬ Nat.Prime (2 * 695 - 1)) (h2 : ¬ Nat.Prime (3 * 695 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 695 ∧ Nat.Prime (695 + a * (695 - a)) :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) (h1 : ¬ Nat.Prime (2 * 696 - 1)) (h2 : ¬ Nat.Prime (3 * 696 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 696 ∧ Nat.Prime (696 + a * (696 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (he : Even 697) (h1 : ¬ Nat.Prime (2 * 697 - 1)) (h2 : ¬ Nat.Prime (3 * 697 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 697 ∧ Nat.Prime (697 + a * (697 - a)) :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) (h1 : ¬ Nat.Prime (2 * 698 - 1)) (h2 : ¬ Nat.Prime (3 * 698 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 698 ∧ Nat.Prime (698 + a * (698 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (he : Even 699) (h1 : ¬ Nat.Prime (2 * 699 - 1)) (h2 : ¬ Nat.Prime (3 * 699 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 699 ∧ Nat.Prime (699 + a * (699 - a)) :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) (h1 : ¬ Nat.Prime (2 * 700 - 1)) (h2 : ¬ Nat.Prime (3 * 700 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 700 ∧ Nat.Prime (700 + a * (700 - a)) :=
  absurd (by norm_num) h1
private theorem exists_701 (he : Even 701) (h1 : ¬ Nat.Prime (2 * 701 - 1)) (h2 : ¬ Nat.Prime (3 * 701 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 701 ∧ Nat.Prime (701 + a * (701 - a)) :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) (h1 : ¬ Nat.Prime (2 * 702 - 1)) (h2 : ¬ Nat.Prime (3 * 702 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 702 ∧ Nat.Prime (702 + a * (702 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (he : Even 703) (h1 : ¬ Nat.Prime (2 * 703 - 1)) (h2 : ¬ Nat.Prime (3 * 703 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 703 ∧ Nat.Prime (703 + a * (703 - a)) :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) (h1 : ¬ Nat.Prime (2 * 704 - 1)) (h2 : ¬ Nat.Prime (3 * 704 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 704 ∧ Nat.Prime (704 + a * (704 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (he : Even 705) (h1 : ¬ Nat.Prime (2 * 705 - 1)) (h2 : ¬ Nat.Prime (3 * 705 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 705 ∧ Nat.Prime (705 + a * (705 - a)) :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) (h1 : ¬ Nat.Prime (2 * 706 - 1)) (h2 : ¬ Nat.Prime (3 * 706 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 706 ∧ Nat.Prime (706 + a * (706 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (he : Even 707) (h1 : ¬ Nat.Prime (2 * 707 - 1)) (h2 : ¬ Nat.Prime (3 * 707 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 707 ∧ Nat.Prime (707 + a * (707 - a)) :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) (h1 : ¬ Nat.Prime (2 * 708 - 1)) (h2 : ¬ Nat.Prime (3 * 708 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 708 ∧ Nat.Prime (708 + a * (708 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (he : Even 709) (h1 : ¬ Nat.Prime (2 * 709 - 1)) (h2 : ¬ Nat.Prime (3 * 709 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 709 ∧ Nat.Prime (709 + a * (709 - a)) :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) (h1 : ¬ Nat.Prime (2 * 710 - 1)) (h2 : ¬ Nat.Prime (3 * 710 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 710 ∧ Nat.Prime (710 + a * (710 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (he : Even 711) (h1 : ¬ Nat.Prime (2 * 711 - 1)) (h2 : ¬ Nat.Prime (3 * 711 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 711 ∧ Nat.Prime (711 + a * (711 - a)) :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) (h1 : ¬ Nat.Prime (2 * 712 - 1)) (h2 : ¬ Nat.Prime (3 * 712 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 712 ∧ Nat.Prime (712 + a * (712 - a)) :=
  absurd (by norm_num) h1
private theorem exists_713 (he : Even 713) (h1 : ¬ Nat.Prime (2 * 713 - 1)) (h2 : ¬ Nat.Prime (3 * 713 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 713 ∧ Nat.Prime (713 + a * (713 - a)) :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) (h1 : ¬ Nat.Prime (2 * 714 - 1)) (h2 : ¬ Nat.Prime (3 * 714 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 714 ∧ Nat.Prime (714 + a * (714 - a)) :=
  absurd (by norm_num) h1
private theorem exists_715 (he : Even 715) (h1 : ¬ Nat.Prime (2 * 715 - 1)) (h2 : ¬ Nat.Prime (3 * 715 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 715 ∧ Nat.Prime (715 + a * (715 - a)) :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) (h1 : ¬ Nat.Prime (2 * 716 - 1)) (h2 : ¬ Nat.Prime (3 * 716 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 716 ∧ Nat.Prime (716 + a * (716 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (he : Even 717) (h1 : ¬ Nat.Prime (2 * 717 - 1)) (h2 : ¬ Nat.Prime (3 * 717 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 717 ∧ Nat.Prime (717 + a * (717 - a)) :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) (h1 : ¬ Nat.Prime (2 * 718 - 1)) (h2 : ¬ Nat.Prime (3 * 718 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 718 ∧ Nat.Prime (718 + a * (718 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (he : Even 719) (h1 : ¬ Nat.Prime (2 * 719 - 1)) (h2 : ¬ Nat.Prime (3 * 719 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 719 ∧ Nat.Prime (719 + a * (719 - a)) :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) (h1 : ¬ Nat.Prime (2 * 720 - 1)) (h2 : ¬ Nat.Prime (3 * 720 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 720 ∧ Nat.Prime (720 + a * (720 - a)) :=
  absurd (by norm_num) h1
private theorem exists_721 (he : Even 721) (h1 : ¬ Nat.Prime (2 * 721 - 1)) (h2 : ¬ Nat.Prime (3 * 721 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 721 ∧ Nat.Prime (721 + a * (721 - a)) :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) (h1 : ¬ Nat.Prime (2 * 722 - 1)) (h2 : ¬ Nat.Prime (3 * 722 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 722 ∧ Nat.Prime (722 + a * (722 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (he : Even 723) (h1 : ¬ Nat.Prime (2 * 723 - 1)) (h2 : ¬ Nat.Prime (3 * 723 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 723 ∧ Nat.Prime (723 + a * (723 - a)) :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) (h1 : ¬ Nat.Prime (2 * 724 - 1)) (h2 : ¬ Nat.Prime (3 * 724 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 724 ∧ Nat.Prime (724 + a * (724 - a)) :=
  absurd (by norm_num) h1
private theorem exists_725 (he : Even 725) (h1 : ¬ Nat.Prime (2 * 725 - 1)) (h2 : ¬ Nat.Prime (3 * 725 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 725 ∧ Nat.Prime (725 + a * (725 - a)) :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) (h1 : ¬ Nat.Prime (2 * 726 - 1)) (h2 : ¬ Nat.Prime (3 * 726 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 726 ∧ Nat.Prime (726 + a * (726 - a)) :=
  absurd (by norm_num) h1
private theorem exists_727 (he : Even 727) (h1 : ¬ Nat.Prime (2 * 727 - 1)) (h2 : ¬ Nat.Prime (3 * 727 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 727 ∧ Nat.Prime (727 + a * (727 - a)) :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) (h1 : ¬ Nat.Prime (2 * 728 - 1)) (h2 : ¬ Nat.Prime (3 * 728 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 728 ∧ Nat.Prime (728 + a * (728 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (he : Even 729) (h1 : ¬ Nat.Prime (2 * 729 - 1)) (h2 : ¬ Nat.Prime (3 * 729 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 729 ∧ Nat.Prime (729 + a * (729 - a)) :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) (h1 : ¬ Nat.Prime (2 * 730 - 1)) (h2 : ¬ Nat.Prime (3 * 730 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 730 ∧ Nat.Prime (730 + a * (730 - a)) :=
  absurd (by norm_num) h1
private theorem exists_731 (he : Even 731) (h1 : ¬ Nat.Prime (2 * 731 - 1)) (h2 : ¬ Nat.Prime (3 * 731 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 731 ∧ Nat.Prime (731 + a * (731 - a)) :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) (h1 : ¬ Nat.Prime (2 * 732 - 1)) (h2 : ¬ Nat.Prime (3 * 732 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 732 ∧ Nat.Prime (732 + a * (732 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (he : Even 733) (h1 : ¬ Nat.Prime (2 * 733 - 1)) (h2 : ¬ Nat.Prime (3 * 733 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 733 ∧ Nat.Prime (733 + a * (733 - a)) :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) (h1 : ¬ Nat.Prime (2 * 734 - 1)) (h2 : ¬ Nat.Prime (3 * 734 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 734 ∧ Nat.Prime (734 + a * (734 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (he : Even 735) (h1 : ¬ Nat.Prime (2 * 735 - 1)) (h2 : ¬ Nat.Prime (3 * 735 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 735 ∧ Nat.Prime (735 + a * (735 - a)) :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) (h1 : ¬ Nat.Prime (2 * 736 - 1)) (h2 : ¬ Nat.Prime (3 * 736 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 736 ∧ Nat.Prime (736 + a * (736 - a)) :=
  absurd (by norm_num) h1
private theorem exists_737 (he : Even 737) (h1 : ¬ Nat.Prime (2 * 737 - 1)) (h2 : ¬ Nat.Prime (3 * 737 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 737 ∧ Nat.Prime (737 + a * (737 - a)) :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) (h1 : ¬ Nat.Prime (2 * 738 - 1)) (h2 : ¬ Nat.Prime (3 * 738 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 738 ∧ Nat.Prime (738 + a * (738 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (he : Even 739) (h1 : ¬ Nat.Prime (2 * 739 - 1)) (h2 : ¬ Nat.Prime (3 * 739 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 739 ∧ Nat.Prime (739 + a * (739 - a)) :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) (h1 : ¬ Nat.Prime (2 * 740 - 1)) (h2 : ¬ Nat.Prime (3 * 740 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 740 ∧ Nat.Prime (740 + a * (740 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (he : Even 741) (h1 : ¬ Nat.Prime (2 * 741 - 1)) (h2 : ¬ Nat.Prime (3 * 741 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 741 ∧ Nat.Prime (741 + a * (741 - a)) :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) (h1 : ¬ Nat.Prime (2 * 742 - 1)) (h2 : ¬ Nat.Prime (3 * 742 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 742 ∧ Nat.Prime (742 + a * (742 - a)) :=
  absurd (by norm_num) h1
private theorem exists_743 (he : Even 743) (h1 : ¬ Nat.Prime (2 * 743 - 1)) (h2 : ¬ Nat.Prime (3 * 743 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 743 ∧ Nat.Prime (743 + a * (743 - a)) :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) (h1 : ¬ Nat.Prime (2 * 744 - 1)) (h2 : ¬ Nat.Prime (3 * 744 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 744 ∧ Nat.Prime (744 + a * (744 - a)) :=
  absurd (by norm_num) h1
private theorem exists_745 (he : Even 745) (h1 : ¬ Nat.Prime (2 * 745 - 1)) (h2 : ¬ Nat.Prime (3 * 745 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 745 ∧ Nat.Prime (745 + a * (745 - a)) :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) (h1 : ¬ Nat.Prime (2 * 746 - 1)) (h2 : ¬ Nat.Prime (3 * 746 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 746 ∧ Nat.Prime (746 + a * (746 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (he : Even 747) (h1 : ¬ Nat.Prime (2 * 747 - 1)) (h2 : ¬ Nat.Prime (3 * 747 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 747 ∧ Nat.Prime (747 + a * (747 - a)) :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) (h1 : ¬ Nat.Prime (2 * 748 - 1)) (h2 : ¬ Nat.Prime (3 * 748 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 748 ∧ Nat.Prime (748 + a * (748 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (he : Even 749) (h1 : ¬ Nat.Prime (2 * 749 - 1)) (h2 : ¬ Nat.Prime (3 * 749 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 749 ∧ Nat.Prime (749 + a * (749 - a)) :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) (h1 : ¬ Nat.Prime (2 * 750 - 1)) (h2 : ¬ Nat.Prime (3 * 750 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 750 ∧ Nat.Prime (750 + a * (750 - a)) :=
  absurd (by norm_num) h1
private theorem exists_751 (he : Even 751) (h1 : ¬ Nat.Prime (2 * 751 - 1)) (h2 : ¬ Nat.Prime (3 * 751 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 751 ∧ Nat.Prime (751 + a * (751 - a)) :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) (h1 : ¬ Nat.Prime (2 * 752 - 1)) (h2 : ¬ Nat.Prime (3 * 752 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 752 ∧ Nat.Prime (752 + a * (752 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (he : Even 753) (h1 : ¬ Nat.Prime (2 * 753 - 1)) (h2 : ¬ Nat.Prime (3 * 753 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 753 ∧ Nat.Prime (753 + a * (753 - a)) :=
  absurd he (by decide)
private theorem exists_754 (he : Even 754) (h1 : ¬ Nat.Prime (2 * 754 - 1)) (h2 : ¬ Nat.Prime (3 * 754 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 754 ∧ Nat.Prime (754 + a * (754 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (he : Even 755) (h1 : ¬ Nat.Prime (2 * 755 - 1)) (h2 : ¬ Nat.Prime (3 * 755 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 755 ∧ Nat.Prime (755 + a * (755 - a)) :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) (h1 : ¬ Nat.Prime (2 * 756 - 1)) (h2 : ¬ Nat.Prime (3 * 756 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 756 ∧ Nat.Prime (756 + a * (756 - a)) :=
  absurd (by norm_num) h1
private theorem exists_757 (he : Even 757) (h1 : ¬ Nat.Prime (2 * 757 - 1)) (h2 : ¬ Nat.Prime (3 * 757 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 757 ∧ Nat.Prime (757 + a * (757 - a)) :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) (h1 : ¬ Nat.Prime (2 * 758 - 1)) (h2 : ¬ Nat.Prime (3 * 758 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 758 ∧ Nat.Prime (758 + a * (758 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (he : Even 759) (h1 : ¬ Nat.Prime (2 * 759 - 1)) (h2 : ¬ Nat.Prime (3 * 759 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 759 ∧ Nat.Prime (759 + a * (759 - a)) :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) (h1 : ¬ Nat.Prime (2 * 760 - 1)) (h2 : ¬ Nat.Prime (3 * 760 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 760 ∧ Nat.Prime (760 + a * (760 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (he : Even 761) (h1 : ¬ Nat.Prime (2 * 761 - 1)) (h2 : ¬ Nat.Prime (3 * 761 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 761 ∧ Nat.Prime (761 + a * (761 - a)) :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) (h1 : ¬ Nat.Prime (2 * 762 - 1)) (h2 : ¬ Nat.Prime (3 * 762 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 762 ∧ Nat.Prime (762 + a * (762 - a)) :=
  absurd (by norm_num) h1
private theorem exists_763 (he : Even 763) (h1 : ¬ Nat.Prime (2 * 763 - 1)) (h2 : ¬ Nat.Prime (3 * 763 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 763 ∧ Nat.Prime (763 + a * (763 - a)) :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) (h1 : ¬ Nat.Prime (2 * 764 - 1)) (h2 : ¬ Nat.Prime (3 * 764 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 764 ∧ Nat.Prime (764 + a * (764 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (he : Even 765) (h1 : ¬ Nat.Prime (2 * 765 - 1)) (h2 : ¬ Nat.Prime (3 * 765 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 765 ∧ Nat.Prime (765 + a * (765 - a)) :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) (h1 : ¬ Nat.Prime (2 * 766 - 1)) (h2 : ¬ Nat.Prime (3 * 766 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 766 ∧ Nat.Prime (766 + a * (766 - a)) :=
  absurd (by norm_num) h1
private theorem exists_767 (he : Even 767) (h1 : ¬ Nat.Prime (2 * 767 - 1)) (h2 : ¬ Nat.Prime (3 * 767 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 767 ∧ Nat.Prime (767 + a * (767 - a)) :=
  absurd he (by decide)
private theorem exists_768 (he : Even 768) (h1 : ¬ Nat.Prime (2 * 768 - 1)) (h2 : ¬ Nat.Prime (3 * 768 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 768 ∧ Nat.Prime (768 + a * (768 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (he : Even 769) (h1 : ¬ Nat.Prime (2 * 769 - 1)) (h2 : ¬ Nat.Prime (3 * 769 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 769 ∧ Nat.Prime (769 + a * (769 - a)) :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) (h1 : ¬ Nat.Prime (2 * 770 - 1)) (h2 : ¬ Nat.Prime (3 * 770 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 770 ∧ Nat.Prime (770 + a * (770 - a)) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (he : Even 771) (h1 : ¬ Nat.Prime (2 * 771 - 1)) (h2 : ¬ Nat.Prime (3 * 771 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 771 ∧ Nat.Prime (771 + a * (771 - a)) :=
  absurd he (by decide)
private theorem exists_772 (he : Even 772) (h1 : ¬ Nat.Prime (2 * 772 - 1)) (h2 : ¬ Nat.Prime (3 * 772 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 772 ∧ Nat.Prime (772 + a * (772 - a)) :=
  absurd (by norm_num) h1
private theorem exists_773 (he : Even 773) (h1 : ¬ Nat.Prime (2 * 773 - 1)) (h2 : ¬ Nat.Prime (3 * 773 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 773 ∧ Nat.Prime (773 + a * (773 - a)) :=
  absurd he (by decide)
private theorem exists_774 (he : Even 774) (h1 : ¬ Nat.Prime (2 * 774 - 1)) (h2 : ¬ Nat.Prime (3 * 774 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 774 ∧ Nat.Prime (774 + a * (774 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (he : Even 775) (h1 : ¬ Nat.Prime (2 * 775 - 1)) (h2 : ¬ Nat.Prime (3 * 775 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 775 ∧ Nat.Prime (775 + a * (775 - a)) :=
  absurd he (by decide)
private theorem exists_776 (he : Even 776) (h1 : ¬ Nat.Prime (2 * 776 - 1)) (h2 : ¬ Nat.Prime (3 * 776 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 776 ∧ Nat.Prime (776 + a * (776 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (he : Even 777) (h1 : ¬ Nat.Prime (2 * 777 - 1)) (h2 : ¬ Nat.Prime (3 * 777 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 777 ∧ Nat.Prime (777 + a * (777 - a)) :=
  absurd he (by decide)
private theorem exists_778 (he : Even 778) (h1 : ¬ Nat.Prime (2 * 778 - 1)) (h2 : ¬ Nat.Prime (3 * 778 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 778 ∧ Nat.Prime (778 + a * (778 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (he : Even 779) (h1 : ¬ Nat.Prime (2 * 779 - 1)) (h2 : ¬ Nat.Prime (3 * 779 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 779 ∧ Nat.Prime (779 + a * (779 - a)) :=
  absurd he (by decide)
private theorem exists_780 (he : Even 780) (h1 : ¬ Nat.Prime (2 * 780 - 1)) (h2 : ¬ Nat.Prime (3 * 780 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 780 ∧ Nat.Prime (780 + a * (780 - a)) :=
  absurd (by norm_num) h1
private theorem exists_781 (he : Even 781) (h1 : ¬ Nat.Prime (2 * 781 - 1)) (h2 : ¬ Nat.Prime (3 * 781 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 781 ∧ Nat.Prime (781 + a * (781 - a)) :=
  absurd he (by decide)
private theorem exists_782 (he : Even 782) (h1 : ¬ Nat.Prime (2 * 782 - 1)) (h2 : ¬ Nat.Prime (3 * 782 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 782 ∧ Nat.Prime (782 + a * (782 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (he : Even 783) (h1 : ¬ Nat.Prime (2 * 783 - 1)) (h2 : ¬ Nat.Prime (3 * 783 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 783 ∧ Nat.Prime (783 + a * (783 - a)) :=
  absurd he (by decide)
private theorem exists_784 (he : Even 784) (h1 : ¬ Nat.Prime (2 * 784 - 1)) (h2 : ¬ Nat.Prime (3 * 784 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 784 ∧ Nat.Prime (784 + a * (784 - a)) :=
  absurd (by norm_num) h1
private theorem exists_785 (he : Even 785) (h1 : ¬ Nat.Prime (2 * 785 - 1)) (h2 : ¬ Nat.Prime (3 * 785 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 785 ∧ Nat.Prime (785 + a * (785 - a)) :=
  absurd he (by decide)
private theorem exists_786 (he : Even 786) (h1 : ¬ Nat.Prime (2 * 786 - 1)) (h2 : ¬ Nat.Prime (3 * 786 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 786 ∧ Nat.Prime (786 + a * (786 - a)) :=
  absurd (by norm_num) h1
private theorem exists_787 (he : Even 787) (h1 : ¬ Nat.Prime (2 * 787 - 1)) (h2 : ¬ Nat.Prime (3 * 787 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 787 ∧ Nat.Prime (787 + a * (787 - a)) :=
  absurd he (by decide)
private theorem exists_788 (he : Even 788) (h1 : ¬ Nat.Prime (2 * 788 - 1)) (h2 : ¬ Nat.Prime (3 * 788 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 788 ∧ Nat.Prime (788 + a * (788 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (he : Even 789) (h1 : ¬ Nat.Prime (2 * 789 - 1)) (h2 : ¬ Nat.Prime (3 * 789 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 789 ∧ Nat.Prime (789 + a * (789 - a)) :=
  absurd he (by decide)
private theorem exists_790 (he : Even 790) (h1 : ¬ Nat.Prime (2 * 790 - 1)) (h2 : ¬ Nat.Prime (3 * 790 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 790 ∧ Nat.Prime (790 + a * (790 - a)) :=
  absurd (by norm_num) h1
private theorem exists_791 (he : Even 791) (h1 : ¬ Nat.Prime (2 * 791 - 1)) (h2 : ¬ Nat.Prime (3 * 791 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 791 ∧ Nat.Prime (791 + a * (791 - a)) :=
  absurd he (by decide)
private theorem exists_792 (he : Even 792) (h1 : ¬ Nat.Prime (2 * 792 - 1)) (h2 : ¬ Nat.Prime (3 * 792 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 792 ∧ Nat.Prime (792 + a * (792 - a)) :=
  absurd (by norm_num) h1
private theorem exists_793 (he : Even 793) (h1 : ¬ Nat.Prime (2 * 793 - 1)) (h2 : ¬ Nat.Prime (3 * 793 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 793 ∧ Nat.Prime (793 + a * (793 - a)) :=
  absurd he (by decide)
private theorem exists_794 (he : Even 794) (h1 : ¬ Nat.Prime (2 * 794 - 1)) (h2 : ¬ Nat.Prime (3 * 794 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 794 ∧ Nat.Prime (794 + a * (794 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (he : Even 795) (h1 : ¬ Nat.Prime (2 * 795 - 1)) (h2 : ¬ Nat.Prime (3 * 795 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 795 ∧ Nat.Prime (795 + a * (795 - a)) :=
  absurd he (by decide)
private theorem exists_796 (he : Even 796) (h1 : ¬ Nat.Prime (2 * 796 - 1)) (h2 : ¬ Nat.Prime (3 * 796 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 796 ∧ Nat.Prime (796 + a * (796 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (he : Even 797) (h1 : ¬ Nat.Prime (2 * 797 - 1)) (h2 : ¬ Nat.Prime (3 * 797 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 797 ∧ Nat.Prime (797 + a * (797 - a)) :=
  absurd he (by decide)
private theorem exists_798 (he : Even 798) (h1 : ¬ Nat.Prime (2 * 798 - 1)) (h2 : ¬ Nat.Prime (3 * 798 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 798 ∧ Nat.Prime (798 + a * (798 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (he : Even 799) (h1 : ¬ Nat.Prime (2 * 799 - 1)) (h2 : ¬ Nat.Prime (3 * 799 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 799 ∧ Nat.Prime (799 + a * (799 - a)) :=
  absurd he (by decide)
private theorem exists_800 (he : Even 800) (h1 : ¬ Nat.Prime (2 * 800 - 1)) (h2 : ¬ Nat.Prime (3 * 800 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 800 ∧ Nat.Prime (800 + a * (800 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_651 h0 h1 h2
  · exact exists_652 h0 h1 h2
  · exact exists_653 h0 h1 h2
  · exact exists_654 h0 h1 h2
  · exact exists_655 h0 h1 h2
  · exact exists_656 h0 h1 h2
  · exact exists_657 h0 h1 h2
  · exact exists_658 h0 h1 h2
  · exact exists_659 h0 h1 h2
  · exact exists_660 h0 h1 h2
  · exact exists_661 h0 h1 h2
  · exact exists_662 h0 h1 h2
  · exact exists_663 h0 h1 h2
  · exact exists_664 h0 h1 h2
  · exact exists_665 h0 h1 h2
  · exact exists_666 h0 h1 h2
  · exact exists_667 h0 h1 h2
  · exact exists_668 h0 h1 h2
  · exact exists_669 h0 h1 h2
  · exact exists_670 h0 h1 h2
  · exact exists_671 h0 h1 h2
  · exact exists_672 h0 h1 h2
  · exact exists_673 h0 h1 h2
  · exact exists_674 h0 h1 h2
  · exact exists_675 h0 h1 h2
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_676 h0 h1 h2
  · exact exists_677 h0 h1 h2
  · exact exists_678 h0 h1 h2
  · exact exists_679 h0 h1 h2
  · exact exists_680 h0 h1 h2
  · exact exists_681 h0 h1 h2
  · exact exists_682 h0 h1 h2
  · exact exists_683 h0 h1 h2
  · exact exists_684 h0 h1 h2
  · exact exists_685 h0 h1 h2
  · exact exists_686 h0 h1 h2
  · exact exists_687 h0 h1 h2
  · exact exists_688 h0 h1 h2
  · exact exists_689 h0 h1 h2
  · exact exists_690 h0 h1 h2
  · exact exists_691 h0 h1 h2
  · exact exists_692 h0 h1 h2
  · exact exists_693 h0 h1 h2
  · exact exists_694 h0 h1 h2
  · exact exists_695 h0 h1 h2
  · exact exists_696 h0 h1 h2
  · exact exists_697 h0 h1 h2
  · exact exists_698 h0 h1 h2
  · exact exists_699 h0 h1 h2
  · exact exists_700 h0 h1 h2
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_701 h0 h1 h2
  · exact exists_702 h0 h1 h2
  · exact exists_703 h0 h1 h2
  · exact exists_704 h0 h1 h2
  · exact exists_705 h0 h1 h2
  · exact exists_706 h0 h1 h2
  · exact exists_707 h0 h1 h2
  · exact exists_708 h0 h1 h2
  · exact exists_709 h0 h1 h2
  · exact exists_710 h0 h1 h2
  · exact exists_711 h0 h1 h2
  · exact exists_712 h0 h1 h2
  · exact exists_713 h0 h1 h2
  · exact exists_714 h0 h1 h2
  · exact exists_715 h0 h1 h2
  · exact exists_716 h0 h1 h2
  · exact exists_717 h0 h1 h2
  · exact exists_718 h0 h1 h2
  · exact exists_719 h0 h1 h2
  · exact exists_720 h0 h1 h2
  · exact exists_721 h0 h1 h2
  · exact exists_722 h0 h1 h2
  · exact exists_723 h0 h1 h2
  · exact exists_724 h0 h1 h2
  · exact exists_725 h0 h1 h2
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_726 h0 h1 h2
  · exact exists_727 h0 h1 h2
  · exact exists_728 h0 h1 h2
  · exact exists_729 h0 h1 h2
  · exact exists_730 h0 h1 h2
  · exact exists_731 h0 h1 h2
  · exact exists_732 h0 h1 h2
  · exact exists_733 h0 h1 h2
  · exact exists_734 h0 h1 h2
  · exact exists_735 h0 h1 h2
  · exact exists_736 h0 h1 h2
  · exact exists_737 h0 h1 h2
  · exact exists_738 h0 h1 h2
  · exact exists_739 h0 h1 h2
  · exact exists_740 h0 h1 h2
  · exact exists_741 h0 h1 h2
  · exact exists_742 h0 h1 h2
  · exact exists_743 h0 h1 h2
  · exact exists_744 h0 h1 h2
  · exact exists_745 h0 h1 h2
  · exact exists_746 h0 h1 h2
  · exact exists_747 h0 h1 h2
  · exact exists_748 h0 h1 h2
  · exact exists_749 h0 h1 h2
  · exact exists_750 h0 h1 h2
private theorem block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_751 h0 h1 h2
  · exact exists_752 h0 h1 h2
  · exact exists_753 h0 h1 h2
  · exact exists_754 h0 h1 h2
  · exact exists_755 h0 h1 h2
  · exact exists_756 h0 h1 h2
  · exact exists_757 h0 h1 h2
  · exact exists_758 h0 h1 h2
  · exact exists_759 h0 h1 h2
  · exact exists_760 h0 h1 h2
  · exact exists_761 h0 h1 h2
  · exact exists_762 h0 h1 h2
  · exact exists_763 h0 h1 h2
  · exact exists_764 h0 h1 h2
  · exact exists_765 h0 h1 h2
  · exact exists_766 h0 h1 h2
  · exact exists_767 h0 h1 h2
  · exact exists_768 h0 h1 h2
  · exact exists_769 h0 h1 h2
  · exact exists_770 h0 h1 h2
  · exact exists_771 h0 h1 h2
  · exact exists_772 h0 h1 h2
  · exact exists_773 h0 h1 h2
  · exact exists_774 h0 h1 h2
  · exact exists_775 h0 h1 h2
private theorem block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_776 h0 h1 h2
  · exact exists_777 h0 h1 h2
  · exact exists_778 h0 h1 h2
  · exact exists_779 h0 h1 h2
  · exact exists_780 h0 h1 h2
  · exact exists_781 h0 h1 h2
  · exact exists_782 h0 h1 h2
  · exact exists_783 h0 h1 h2
  · exact exists_784 h0 h1 h2
  · exact exists_785 h0 h1 h2
  · exact exists_786 h0 h1 h2
  · exact exists_787 h0 h1 h2
  · exact exists_788 h0 h1 h2
  · exact exists_789 h0 h1 h2
  · exact exists_790 h0 h1 h2
  · exact exists_791 h0 h1 h2
  · exact exists_792 h0 h1 h2
  · exact exists_793 h0 h1 h2
  · exact exists_794 h0 h1 h2
  · exact exists_795 h0 h1 h2
  · exact exists_796 h0 h1 h2
  · exact exists_797 h0 h1 h2
  · exact exists_798 h0 h1 h2
  · exact exists_799 h0 h1 h2
  · exact exists_800 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 651 ≤ n) (hN : n ≤ 800) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n hlo (Nat.lt_succ_iff.mp h676) h0 h1 h2
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1 h2
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1 h2
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact block_726_750 n h726 (Nat.lt_succ_iff.mp h751) h0 h1 h2
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact block_751_775 n h751 (Nat.lt_succ_iff.mp h776) h0 h1 h2
  exact block_776_800 n h776 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 650 < n → n ≤ 800 → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

def H2 : Prop := ∀ n : ℕ, 800 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 651 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1
