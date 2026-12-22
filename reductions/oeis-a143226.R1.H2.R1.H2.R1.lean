import OMAReductions.R_oeis_a143226_R1_H2_R1
import Mathlib

/-
  Every n with 650 < n ≤ 800: there is a prime p with n^2 < p < (n+1)^2.
  The leftover is every n > 800.
-/

namespace OMA.R_oeis_a143226_R1_H2_R1_H2_R1

private theorem exists_651 : ∃ p : ℕ, p.Prime ∧ 651 ^ 2 < p ∧ p < (651 + 1) ^ 2 :=
  ⟨423803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ p : ℕ, p.Prime ∧ 652 ^ 2 < p ∧ p < (652 + 1) ^ 2 :=
  ⟨425107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ p : ℕ, p.Prime ∧ 653 ^ 2 < p ∧ p < (653 + 1) ^ 2 :=
  ⟨426421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ p : ℕ, p.Prime ∧ 654 ^ 2 < p ∧ p < (654 + 1) ^ 2 :=
  ⟨427717, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ p : ℕ, p.Prime ∧ 655 ^ 2 < p ∧ p < (655 + 1) ^ 2 :=
  ⟨429043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ p : ℕ, p.Prime ∧ 656 ^ 2 < p ∧ p < (656 + 1) ^ 2 :=
  ⟨430343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ p : ℕ, p.Prime ∧ 657 ^ 2 < p ∧ p < (657 + 1) ^ 2 :=
  ⟨431657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ p : ℕ, p.Prime ∧ 658 ^ 2 < p ∧ p < (658 + 1) ^ 2 :=
  ⟨432979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ p : ℕ, p.Prime ∧ 659 ^ 2 < p ∧ p < (659 + 1) ^ 2 :=
  ⟨434293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ p : ℕ, p.Prime ∧ 660 ^ 2 < p ∧ p < (660 + 1) ^ 2 :=
  ⟨435619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ p : ℕ, p.Prime ∧ 661 ^ 2 < p ∧ p < (661 + 1) ^ 2 :=
  ⟨436957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ p : ℕ, p.Prime ∧ 662 ^ 2 < p ∧ p < (662 + 1) ^ 2 :=
  ⟨438253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ p : ℕ, p.Prime ∧ 663 ^ 2 < p ∧ p < (663 + 1) ^ 2 :=
  ⟨439573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ p : ℕ, p.Prime ∧ 664 ^ 2 < p ∧ p < (664 + 1) ^ 2 :=
  ⟨440903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ p : ℕ, p.Prime ∧ 665 ^ 2 < p ∧ p < (665 + 1) ^ 2 :=
  ⟨442229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ p : ℕ, p.Prime ∧ 666 ^ 2 < p ∧ p < (666 + 1) ^ 2 :=
  ⟨443561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ p : ℕ, p.Prime ∧ 667 ^ 2 < p ∧ p < (667 + 1) ^ 2 :=
  ⟨444893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ p : ℕ, p.Prime ∧ 668 ^ 2 < p ∧ p < (668 + 1) ^ 2 :=
  ⟨446227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ p : ℕ, p.Prime ∧ 669 ^ 2 < p ∧ p < (669 + 1) ^ 2 :=
  ⟨447569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ p : ℕ, p.Prime ∧ 670 ^ 2 < p ∧ p < (670 + 1) ^ 2 :=
  ⟨448907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ p : ℕ, p.Prime ∧ 671 ^ 2 < p ∧ p < (671 + 1) ^ 2 :=
  ⟨450257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p : ℕ, p.Prime ∧ 672 ^ 2 < p ∧ p < (672 + 1) ^ 2 :=
  ⟨451601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p : ℕ, p.Prime ∧ 673 ^ 2 < p ∧ p < (673 + 1) ^ 2 :=
  ⟨452953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p : ℕ, p.Prime ∧ 674 ^ 2 < p ∧ p < (674 + 1) ^ 2 :=
  ⟨454277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p : ℕ, p.Prime ∧ 675 ^ 2 < p ∧ p < (675 + 1) ^ 2 :=
  ⟨455627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p : ℕ, p.Prime ∧ 676 ^ 2 < p ∧ p < (676 + 1) ^ 2 :=
  ⟨456979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p : ℕ, p.Prime ∧ 677 ^ 2 < p ∧ p < (677 + 1) ^ 2 :=
  ⟨458333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p : ℕ, p.Prime ∧ 678 ^ 2 < p ∧ p < (678 + 1) ^ 2 :=
  ⟨459691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p : ℕ, p.Prime ∧ 679 ^ 2 < p ∧ p < (679 + 1) ^ 2 :=
  ⟨461051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p : ℕ, p.Prime ∧ 680 ^ 2 < p ∧ p < (680 + 1) ^ 2 :=
  ⟨462401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p : ℕ, p.Prime ∧ 681 ^ 2 < p ∧ p < (681 + 1) ^ 2 :=
  ⟨463763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p : ℕ, p.Prime ∧ 682 ^ 2 < p ∧ p < (682 + 1) ^ 2 :=
  ⟨465133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p : ℕ, p.Prime ∧ 683 ^ 2 < p ∧ p < (683 + 1) ^ 2 :=
  ⟨466517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p : ℕ, p.Prime ∧ 684 ^ 2 < p ∧ p < (684 + 1) ^ 2 :=
  ⟨467867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p : ℕ, p.Prime ∧ 685 ^ 2 < p ∧ p < (685 + 1) ^ 2 :=
  ⟨469229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p : ℕ, p.Prime ∧ 686 ^ 2 < p ∧ p < (686 + 1) ^ 2 :=
  ⟨470597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p : ℕ, p.Prime ∧ 687 ^ 2 < p ∧ p < (687 + 1) ^ 2 :=
  ⟨471997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p : ℕ, p.Prime ∧ 688 ^ 2 < p ∧ p < (688 + 1) ^ 2 :=
  ⟨473351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p : ℕ, p.Prime ∧ 689 ^ 2 < p ∧ p < (689 + 1) ^ 2 :=
  ⟨474737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p : ℕ, p.Prime ∧ 690 ^ 2 < p ∧ p < (690 + 1) ^ 2 :=
  ⟨476101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p : ℕ, p.Prime ∧ 691 ^ 2 < p ∧ p < (691 + 1) ^ 2 :=
  ⟨477497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p : ℕ, p.Prime ∧ 692 ^ 2 < p ∧ p < (692 + 1) ^ 2 :=
  ⟨478871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p : ℕ, p.Prime ∧ 693 ^ 2 < p ∧ p < (693 + 1) ^ 2 :=
  ⟨480287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p : ℕ, p.Prime ∧ 694 ^ 2 < p ∧ p < (694 + 1) ^ 2 :=
  ⟨481639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p : ℕ, p.Prime ∧ 695 ^ 2 < p ∧ p < (695 + 1) ^ 2 :=
  ⟨483031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p : ℕ, p.Prime ∧ 696 ^ 2 < p ∧ p < (696 + 1) ^ 2 :=
  ⟨484417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p : ℕ, p.Prime ∧ 697 ^ 2 < p ∧ p < (697 + 1) ^ 2 :=
  ⟨485819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p : ℕ, p.Prime ∧ 698 ^ 2 < p ∧ p < (698 + 1) ^ 2 :=
  ⟨487211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p : ℕ, p.Prime ∧ 699 ^ 2 < p ∧ p < (699 + 1) ^ 2 :=
  ⟨488603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p : ℕ, p.Prime ∧ 700 ^ 2 < p ∧ p < (700 + 1) ^ 2 :=
  ⟨490001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ p : ℕ, p.Prime ∧ 701 ^ 2 < p ∧ p < (701 + 1) ^ 2 :=
  ⟨491417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ p : ℕ, p.Prime ∧ 702 ^ 2 < p ∧ p < (702 + 1) ^ 2 :=
  ⟨492839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ p : ℕ, p.Prime ∧ 703 ^ 2 < p ∧ p < (703 + 1) ^ 2 :=
  ⟨494213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ p : ℕ, p.Prime ∧ 704 ^ 2 < p ∧ p < (704 + 1) ^ 2 :=
  ⟨495617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ p : ℕ, p.Prime ∧ 705 ^ 2 < p ∧ p < (705 + 1) ^ 2 :=
  ⟨497041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ p : ℕ, p.Prime ∧ 706 ^ 2 < p ∧ p < (706 + 1) ^ 2 :=
  ⟨498439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ p : ℕ, p.Prime ∧ 707 ^ 2 < p ∧ p < (707 + 1) ^ 2 :=
  ⟨499853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ p : ℕ, p.Prime ∧ 708 ^ 2 < p ∧ p < (708 + 1) ^ 2 :=
  ⟨501271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ p : ℕ, p.Prime ∧ 709 ^ 2 < p ∧ p < (709 + 1) ^ 2 :=
  ⟨502687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ p : ℕ, p.Prime ∧ 710 ^ 2 < p ∧ p < (710 + 1) ^ 2 :=
  ⟨504103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ p : ℕ, p.Prime ∧ 711 ^ 2 < p ∧ p < (711 + 1) ^ 2 :=
  ⟨505523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ p : ℕ, p.Prime ∧ 712 ^ 2 < p ∧ p < (712 + 1) ^ 2 :=
  ⟨506963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ p : ℕ, p.Prime ∧ 713 ^ 2 < p ∧ p < (713 + 1) ^ 2 :=
  ⟨508373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ p : ℕ, p.Prime ∧ 714 ^ 2 < p ∧ p < (714 + 1) ^ 2 :=
  ⟨509797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ p : ℕ, p.Prime ∧ 715 ^ 2 < p ∧ p < (715 + 1) ^ 2 :=
  ⟨511237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ p : ℕ, p.Prime ∧ 716 ^ 2 < p ∧ p < (716 + 1) ^ 2 :=
  ⟨512657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ p : ℕ, p.Prime ∧ 717 ^ 2 < p ∧ p < (717 + 1) ^ 2 :=
  ⟨514093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ p : ℕ, p.Prime ∧ 718 ^ 2 < p ∧ p < (718 + 1) ^ 2 :=
  ⟨515539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ p : ℕ, p.Prime ∧ 719 ^ 2 < p ∧ p < (719 + 1) ^ 2 :=
  ⟨516973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ p : ℕ, p.Prime ∧ 720 ^ 2 < p ∧ p < (720 + 1) ^ 2 :=
  ⟨518411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ p : ℕ, p.Prime ∧ 721 ^ 2 < p ∧ p < (721 + 1) ^ 2 :=
  ⟨519863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ p : ℕ, p.Prime ∧ 722 ^ 2 < p ∧ p < (722 + 1) ^ 2 :=
  ⟨521299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ p : ℕ, p.Prime ∧ 723 ^ 2 < p ∧ p < (723 + 1) ^ 2 :=
  ⟨522737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ p : ℕ, p.Prime ∧ 724 ^ 2 < p ∧ p < (724 + 1) ^ 2 :=
  ⟨524189, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ p : ℕ, p.Prime ∧ 725 ^ 2 < p ∧ p < (725 + 1) ^ 2 :=
  ⟨525641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ p : ℕ, p.Prime ∧ 726 ^ 2 < p ∧ p < (726 + 1) ^ 2 :=
  ⟨527081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ p : ℕ, p.Prime ∧ 727 ^ 2 < p ∧ p < (727 + 1) ^ 2 :=
  ⟨528559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ p : ℕ, p.Prime ∧ 728 ^ 2 < p ∧ p < (728 + 1) ^ 2 :=
  ⟨529987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ p : ℕ, p.Prime ∧ 729 ^ 2 < p ∧ p < (729 + 1) ^ 2 :=
  ⟨531457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ p : ℕ, p.Prime ∧ 730 ^ 2 < p ∧ p < (730 + 1) ^ 2 :=
  ⟨532907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ p : ℕ, p.Prime ∧ 731 ^ 2 < p ∧ p < (731 + 1) ^ 2 :=
  ⟨534367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ p : ℕ, p.Prime ∧ 732 ^ 2 < p ∧ p < (732 + 1) ^ 2 :=
  ⟨535849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ p : ℕ, p.Prime ∧ 733 ^ 2 < p ∧ p < (733 + 1) ^ 2 :=
  ⟨537307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ p : ℕ, p.Prime ∧ 734 ^ 2 < p ∧ p < (734 + 1) ^ 2 :=
  ⟨538763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ p : ℕ, p.Prime ∧ 735 ^ 2 < p ∧ p < (735 + 1) ^ 2 :=
  ⟨540233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ p : ℕ, p.Prime ∧ 736 ^ 2 < p ∧ p < (736 + 1) ^ 2 :=
  ⟨541699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ p : ℕ, p.Prime ∧ 737 ^ 2 < p ∧ p < (737 + 1) ^ 2 :=
  ⟨543187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ p : ℕ, p.Prime ∧ 738 ^ 2 < p ∧ p < (738 + 1) ^ 2 :=
  ⟨544651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ p : ℕ, p.Prime ∧ 739 ^ 2 < p ∧ p < (739 + 1) ^ 2 :=
  ⟨546137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ p : ℕ, p.Prime ∧ 740 ^ 2 < p ∧ p < (740 + 1) ^ 2 :=
  ⟨547601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ p : ℕ, p.Prime ∧ 741 ^ 2 < p ∧ p < (741 + 1) ^ 2 :=
  ⟨549089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ p : ℕ, p.Prime ∧ 742 ^ 2 < p ∧ p < (742 + 1) ^ 2 :=
  ⟨550577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ p : ℕ, p.Prime ∧ 743 ^ 2 < p ∧ p < (743 + 1) ^ 2 :=
  ⟨552053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ p : ℕ, p.Prime ∧ 744 ^ 2 < p ∧ p < (744 + 1) ^ 2 :=
  ⟨553543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ p : ℕ, p.Prime ∧ 745 ^ 2 < p ∧ p < (745 + 1) ^ 2 :=
  ⟨555029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ p : ℕ, p.Prime ∧ 746 ^ 2 < p ∧ p < (746 + 1) ^ 2 :=
  ⟨556519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ p : ℕ, p.Prime ∧ 747 ^ 2 < p ∧ p < (747 + 1) ^ 2 :=
  ⟨558017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ p : ℕ, p.Prime ∧ 748 ^ 2 < p ∧ p < (748 + 1) ^ 2 :=
  ⟨559511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ p : ℕ, p.Prime ∧ 749 ^ 2 < p ∧ p < (749 + 1) ^ 2 :=
  ⟨561019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ p : ℕ, p.Prime ∧ 750 ^ 2 < p ∧ p < (750 + 1) ^ 2 :=
  ⟨562501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ p : ℕ, p.Prime ∧ 751 ^ 2 < p ∧ p < (751 + 1) ^ 2 :=
  ⟨564013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 : ∃ p : ℕ, p.Prime ∧ 752 ^ 2 < p ∧ p < (752 + 1) ^ 2 :=
  ⟨565507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ p : ℕ, p.Prime ∧ 753 ^ 2 < p ∧ p < (753 + 1) ^ 2 :=
  ⟨567011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ p : ℕ, p.Prime ∧ 754 ^ 2 < p ∧ p < (754 + 1) ^ 2 :=
  ⟨568523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ p : ℕ, p.Prime ∧ 755 ^ 2 < p ∧ p < (755 + 1) ^ 2 :=
  ⟨570029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ p : ℕ, p.Prime ∧ 756 ^ 2 < p ∧ p < (756 + 1) ^ 2 :=
  ⟨571541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ p : ℕ, p.Prime ∧ 757 ^ 2 < p ∧ p < (757 + 1) ^ 2 :=
  ⟨573101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ p : ℕ, p.Prime ∧ 758 ^ 2 < p ∧ p < (758 + 1) ^ 2 :=
  ⟨574597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ p : ℕ, p.Prime ∧ 759 ^ 2 < p ∧ p < (759 + 1) ^ 2 :=
  ⟨576089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ p : ℕ, p.Prime ∧ 760 ^ 2 < p ∧ p < (760 + 1) ^ 2 :=
  ⟨577601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ p : ℕ, p.Prime ∧ 761 ^ 2 < p ∧ p < (761 + 1) ^ 2 :=
  ⟨579133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ p : ℕ, p.Prime ∧ 762 ^ 2 < p ∧ p < (762 + 1) ^ 2 :=
  ⟨580663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ p : ℕ, p.Prime ∧ 763 ^ 2 < p ∧ p < (763 + 1) ^ 2 :=
  ⟨582173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ p : ℕ, p.Prime ∧ 764 ^ 2 < p ∧ p < (764 + 1) ^ 2 :=
  ⟨583697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ p : ℕ, p.Prime ∧ 765 ^ 2 < p ∧ p < (765 + 1) ^ 2 :=
  ⟨585251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ p : ℕ, p.Prime ∧ 766 ^ 2 < p ∧ p < (766 + 1) ^ 2 :=
  ⟨586769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ p : ℕ, p.Prime ∧ 767 ^ 2 < p ∧ p < (767 + 1) ^ 2 :=
  ⟨588293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ p : ℕ, p.Prime ∧ 768 ^ 2 < p ∧ p < (768 + 1) ^ 2 :=
  ⟨589829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ p : ℕ, p.Prime ∧ 769 ^ 2 < p ∧ p < (769 + 1) ^ 2 :=
  ⟨591377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ p : ℕ, p.Prime ∧ 770 ^ 2 < p ∧ p < (770 + 1) ^ 2 :=
  ⟨592903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ p : ℕ, p.Prime ∧ 771 ^ 2 < p ∧ p < (771 + 1) ^ 2 :=
  ⟨594449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ p : ℕ, p.Prime ∧ 772 ^ 2 < p ∧ p < (772 + 1) ^ 2 :=
  ⟨596009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ p : ℕ, p.Prime ∧ 773 ^ 2 < p ∧ p < (773 + 1) ^ 2 :=
  ⟨597539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ p : ℕ, p.Prime ∧ 774 ^ 2 < p ∧ p < (774 + 1) ^ 2 :=
  ⟨599087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ p : ℕ, p.Prime ∧ 775 ^ 2 < p ∧ p < (775 + 1) ^ 2 :=
  ⟨600631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ p : ℕ, p.Prime ∧ 776 ^ 2 < p ∧ p < (776 + 1) ^ 2 :=
  ⟨602179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ p : ℕ, p.Prime ∧ 777 ^ 2 < p ∧ p < (777 + 1) ^ 2 :=
  ⟨603731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ p : ℕ, p.Prime ∧ 778 ^ 2 < p ∧ p < (778 + 1) ^ 2 :=
  ⟨605309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ p : ℕ, p.Prime ∧ 779 ^ 2 < p ∧ p < (779 + 1) ^ 2 :=
  ⟨606847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ p : ℕ, p.Prime ∧ 780 ^ 2 < p ∧ p < (780 + 1) ^ 2 :=
  ⟨608401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ p : ℕ, p.Prime ∧ 781 ^ 2 < p ∧ p < (781 + 1) ^ 2 :=
  ⟨609979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ p : ℕ, p.Prime ∧ 782 ^ 2 < p ∧ p < (782 + 1) ^ 2 :=
  ⟨611531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ p : ℕ, p.Prime ∧ 783 ^ 2 < p ∧ p < (783 + 1) ^ 2 :=
  ⟨613097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ p : ℕ, p.Prime ∧ 784 ^ 2 < p ∧ p < (784 + 1) ^ 2 :=
  ⟨614657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ p : ℕ, p.Prime ∧ 785 ^ 2 < p ∧ p < (785 + 1) ^ 2 :=
  ⟨616229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ p : ℕ, p.Prime ∧ 786 ^ 2 < p ∧ p < (786 + 1) ^ 2 :=
  ⟨617801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ p : ℕ, p.Prime ∧ 787 ^ 2 < p ∧ p < (787 + 1) ^ 2 :=
  ⟨619373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ p : ℕ, p.Prime ∧ 788 ^ 2 < p ∧ p < (788 + 1) ^ 2 :=
  ⟨620947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ p : ℕ, p.Prime ∧ 789 ^ 2 < p ∧ p < (789 + 1) ^ 2 :=
  ⟨622529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ p : ℕ, p.Prime ∧ 790 ^ 2 < p ∧ p < (790 + 1) ^ 2 :=
  ⟨624119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ p : ℕ, p.Prime ∧ 791 ^ 2 < p ∧ p < (791 + 1) ^ 2 :=
  ⟨625697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ p : ℕ, p.Prime ∧ 792 ^ 2 < p ∧ p < (792 + 1) ^ 2 :=
  ⟨627269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ p : ℕ, p.Prime ∧ 793 ^ 2 < p ∧ p < (793 + 1) ^ 2 :=
  ⟨628861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ p : ℕ, p.Prime ∧ 794 ^ 2 < p ∧ p < (794 + 1) ^ 2 :=
  ⟨630451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ p : ℕ, p.Prime ∧ 795 ^ 2 < p ∧ p < (795 + 1) ^ 2 :=
  ⟨632029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ p : ℕ, p.Prime ∧ 796 ^ 2 < p ∧ p < (796 + 1) ^ 2 :=
  ⟨633623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ p : ℕ, p.Prime ∧ 797 ^ 2 < p ∧ p < (797 + 1) ^ 2 :=
  ⟨635249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ p : ℕ, p.Prime ∧ 798 ^ 2 < p ∧ p < (798 + 1) ^ 2 :=
  ⟨636809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ p : ℕ, p.Prime ∧ 799 ^ 2 < p ∧ p < (799 + 1) ^ 2 :=
  ⟨638423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ p : ℕ, p.Prime ∧ 800 ^ 2 < p ∧ p < (800 + 1) ^ 2 :=
  ⟨640007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_651_670 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 670) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
private theorem exists_block_671_690 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 690) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
private theorem exists_block_691_710 (n : ℕ) (hlo : 691 ≤ n) (hhi : n ≤ 710) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
private theorem exists_block_711_730 (n : ℕ) (hlo : 711 ≤ n) (hhi : n ≤ 730) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
private theorem exists_block_731_750 (n : ℕ) (hlo : 731 ≤ n) (hhi : n ≤ 750) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
private theorem exists_block_751_770 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 770) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
private theorem exists_block_771_790 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 790) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
private theorem exists_block_791_800 (n : ℕ) (hlo : 791 ≤ n) (hhi : n ≤ 800) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800

private theorem exists_of_range (n : ℕ) (hn : 650 < n) (hN : n ≤ 800) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact exists_block_651_670 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h671)
  rcases Nat.lt_or_ge n 691 with h691 | h691
  · exact exists_block_671_690 n h671 (Nat.lt_succ_iff.mp h691)
  rcases Nat.lt_or_ge n 711 with h711 | h711
  · exact exists_block_691_710 n h691 (Nat.lt_succ_iff.mp h711)
  rcases Nat.lt_or_ge n 731 with h731 | h731
  · exact exists_block_711_730 n h711 (Nat.lt_succ_iff.mp h731)
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact exists_block_731_750 n h731 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge n 771 with h771 | h771
  · exact exists_block_751_770 n h751 (Nat.lt_succ_iff.mp h771)
  rcases Nat.lt_or_ge n 791 with h791 | h791
  · exact exists_block_771_790 n h771 (Nat.lt_succ_iff.mp h791)
  exact exists_block_791_800 n h791 hN

def H1 : Prop :=
  ∀ n : ℕ, 650 < n → n ≤ 800 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a143226_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 800 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a143226_R1_H2_R1_H2_R1
