import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 830 (cases in [681, 830]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_681 (hd : (¬ 5 ∣ 681)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 681 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_682 (hd : (¬ 5 ∣ 682)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 682 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_683 (hd : (¬ 5 ∣ 683)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 683 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_684 (hd : (¬ 5 ∣ 684)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 684 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_685 (hd : (¬ 5 ∣ 685)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 685 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_686 (hd : (¬ 5 ∣ 686)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 686 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_687 (hd : (¬ 5 ∣ 687)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 687 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_688 (hd : (¬ 5 ∣ 688)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 688 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_689 (hd : (¬ 5 ∣ 689)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 689 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_690 (hd : (¬ 5 ∣ 690)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 690 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_691 (hd : (¬ 5 ∣ 691)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 691 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_692 (hd : (¬ 5 ∣ 692)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 692 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_693 (hd : (¬ 5 ∣ 693)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 693 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_694 (hd : (¬ 5 ∣ 694)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 694 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_695 (hd : (¬ 5 ∣ 695)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 695 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_696 (hd : (¬ 5 ∣ 696)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 696 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_697 (hd : (¬ 5 ∣ 697)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 697 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_698 (hd : (¬ 5 ∣ 698)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 698 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_699 (hd : (¬ 5 ∣ 699)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 699 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_700 (hd : (¬ 5 ∣ 700)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 700 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_701 (hd : (¬ 5 ∣ 701)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 701 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_702 (hd : (¬ 5 ∣ 702)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 702 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_703 (hd : (¬ 5 ∣ 703)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 703 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_704 (hd : (¬ 5 ∣ 704)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 704 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_705 (hd : (¬ 5 ∣ 705)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 705 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_706 (hd : (¬ 5 ∣ 706)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 706 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_707 (hd : (¬ 5 ∣ 707)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 707 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_708 (hd : (¬ 5 ∣ 708)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 708 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_709 (hd : (¬ 5 ∣ 709)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 709 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_710 (hd : (¬ 5 ∣ 710)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 710 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_711 (hd : (¬ 5 ∣ 711)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 711 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_712 (hd : (¬ 5 ∣ 712)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 712 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_713 (hd : (¬ 5 ∣ 713)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 713 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_714 (hd : (¬ 5 ∣ 714)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 714 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_715 (hd : (¬ 5 ∣ 715)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 715 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_716 (hd : (¬ 5 ∣ 716)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 716 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_717 (hd : (¬ 5 ∣ 717)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 717 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_718 (hd : (¬ 5 ∣ 718)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 718 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_719 (hd : (¬ 5 ∣ 719)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 719 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_720 (hd : (¬ 5 ∣ 720)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 720 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_721 (hd : (¬ 5 ∣ 721)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 721 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_722 (hd : (¬ 5 ∣ 722)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 722 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_723 (hd : (¬ 5 ∣ 723)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 723 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_724 (hd : (¬ 5 ∣ 724)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 724 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_725 (hd : (¬ 5 ∣ 725)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 725 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_726 (hd : (¬ 5 ∣ 726)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 726 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_727 (hd : (¬ 5 ∣ 727)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 727 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_728 (hd : (¬ 5 ∣ 728)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 728 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_729 (hd : (¬ 5 ∣ 729)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 729 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_730 (hd : (¬ 5 ∣ 730)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 730 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_731 (hd : (¬ 5 ∣ 731)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 731 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_732 (hd : (¬ 5 ∣ 732)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 732 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_733 (hd : (¬ 5 ∣ 733)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 733 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_734 (hd : (¬ 5 ∣ 734)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 734 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_735 (hd : (¬ 5 ∣ 735)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 735 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_736 (hd : (¬ 5 ∣ 736)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 736 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_737 (hd : (¬ 5 ∣ 737)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 737 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_738 (hd : (¬ 5 ∣ 738)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 738 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_739 (hd : (¬ 5 ∣ 739)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 739 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_740 (hd : (¬ 5 ∣ 740)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 740 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_741 (hd : (¬ 5 ∣ 741)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 741 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_742 (hd : (¬ 5 ∣ 742)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 742 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_743 (hd : (¬ 5 ∣ 743)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 743 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_744 (hd : (¬ 5 ∣ 744)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 744 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_745 (hd : (¬ 5 ∣ 745)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 745 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_746 (hd : (¬ 5 ∣ 746)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 746 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_747 (hd : (¬ 5 ∣ 747)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 747 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_748 (hd : (¬ 5 ∣ 748)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 748 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_749 (hd : (¬ 5 ∣ 749)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 749 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_750 (hd : (¬ 5 ∣ 750)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 750 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_751 (hd : (¬ 5 ∣ 751)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 751 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_752 (hd : (¬ 5 ∣ 752)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 752 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_753 (hd : (¬ 5 ∣ 753)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 753 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_754 (hd : (¬ 5 ∣ 754)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 754 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_755 (hd : (¬ 5 ∣ 755)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 755 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_756 (hd : (¬ 5 ∣ 756)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 756 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_757 (hd : (¬ 5 ∣ 757)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 757 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_758 (hd : (¬ 5 ∣ 758)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 758 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_759 (hd : (¬ 5 ∣ 759)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 759 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_760 (hd : (¬ 5 ∣ 760)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 760 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_761 (hd : (¬ 5 ∣ 761)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 761 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_762 (hd : (¬ 5 ∣ 762)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 762 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_763 (hd : (¬ 5 ∣ 763)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 763 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_764 (hd : (¬ 5 ∣ 764)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 764 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_765 (hd : (¬ 5 ∣ 765)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 765 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_766 (hd : (¬ 5 ∣ 766)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 766 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_767 (hd : (¬ 5 ∣ 767)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 767 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_768 (hd : (¬ 5 ∣ 768)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 768 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_769 (hd : (¬ 5 ∣ 769)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 769 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_770 (hd : (¬ 5 ∣ 770)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 770 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_771 (hd : (¬ 5 ∣ 771)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 771 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_772 (hd : (¬ 5 ∣ 772)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 772 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_773 (hd : (¬ 5 ∣ 773)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 773 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_774 (hd : (¬ 5 ∣ 774)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 774 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_775 (hd : (¬ 5 ∣ 775)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 775 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_776 (hd : (¬ 5 ∣ 776)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 776 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_777 (hd : (¬ 5 ∣ 777)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 777 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_778 (hd : (¬ 5 ∣ 778)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 778 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_779 (hd : (¬ 5 ∣ 779)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 779 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_780 (hd : (¬ 5 ∣ 780)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 780 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_781 (hd : (¬ 5 ∣ 781)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 781 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_782 (hd : (¬ 5 ∣ 782)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 782 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_783 (hd : (¬ 5 ∣ 783)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 783 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_784 (hd : (¬ 5 ∣ 784)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 784 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_785 (hd : (¬ 5 ∣ 785)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 785 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_786 (hd : (¬ 5 ∣ 786)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 786 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_787 (hd : (¬ 5 ∣ 787)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 787 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_788 (hd : (¬ 5 ∣ 788)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 788 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_789 (hd : (¬ 5 ∣ 789)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 789 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_790 (hd : (¬ 5 ∣ 790)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 790 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_791 (hd : (¬ 5 ∣ 791)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 791 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_792 (hd : (¬ 5 ∣ 792)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 792 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_793 (hd : (¬ 5 ∣ 793)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 793 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_794 (hd : (¬ 5 ∣ 794)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 794 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_795 (hd : (¬ 5 ∣ 795)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 795 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_796 (hd : (¬ 5 ∣ 796)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 796 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_797 (hd : (¬ 5 ∣ 797)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 797 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_798 (hd : (¬ 5 ∣ 798)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 798 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_799 (hd : (¬ 5 ∣ 799)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 799 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_800 (hd : (¬ 5 ∣ 800)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 800 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_801 (hd : (¬ 5 ∣ 801)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 801 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_802 (hd : (¬ 5 ∣ 802)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 802 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_803 (hd : (¬ 5 ∣ 803)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 803 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_804 (hd : (¬ 5 ∣ 804)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 804 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_805 (hd : (¬ 5 ∣ 805)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 805 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_806 (hd : (¬ 5 ∣ 806)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 806 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_807 (hd : (¬ 5 ∣ 807)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 807 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_808 (hd : (¬ 5 ∣ 808)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 808 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_809 (hd : (¬ 5 ∣ 809)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 809 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_810 (hd : (¬ 5 ∣ 810)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 810 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_811 (hd : (¬ 5 ∣ 811)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 811 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_812 (hd : (¬ 5 ∣ 812)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 812 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_813 (hd : (¬ 5 ∣ 813)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 813 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_814 (hd : (¬ 5 ∣ 814)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 814 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_815 (hd : (¬ 5 ∣ 815)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 815 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_816 (hd : (¬ 5 ∣ 816)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 816 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_817 (hd : (¬ 5 ∣ 817)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 817 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_818 (hd : (¬ 5 ∣ 818)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 818 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_819 (hd : (¬ 5 ∣ 819)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 819 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_820 (hd : (¬ 5 ∣ 820)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 820 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_821 (hd : (¬ 5 ∣ 821)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 821 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_822 (hd : (¬ 5 ∣ 822)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 822 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_823 (hd : (¬ 5 ∣ 823)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 823 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_824 (hd : (¬ 5 ∣ 824)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 824 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_825 (hd : (¬ 5 ∣ 825)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 825 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_826 (hd : (¬ 5 ∣ 826)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 826 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_827 (hd : (¬ 5 ∣ 827)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 827 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_828 (hd : (¬ 5 ∣ 828)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 828 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_829 (hd : (¬ 5 ∣ 829)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 829 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_830 (hd : (¬ 5 ∣ 830)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 830 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_681_705 (m : ℕ) (hlo : 681 ≤ m) (hhi : m ≤ 705) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
private theorem block_706_730 (m : ℕ) (hlo : 706 ≤ m) (hhi : m ≤ 730) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
private theorem block_731_755 (m : ℕ) (hlo : 731 ≤ m) (hhi : m ≤ 755) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_751 h0
  · exact exists_752 h0
  · exact exists_753 h0
  · exact exists_754 h0
  · exact exists_755 h0
private theorem block_756_780 (m : ℕ) (hlo : 756 ≤ m) (hhi : m ≤ 780) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_756 h0
  · exact exists_757 h0
  · exact exists_758 h0
  · exact exists_759 h0
  · exact exists_760 h0
  · exact exists_761 h0
  · exact exists_762 h0
  · exact exists_763 h0
  · exact exists_764 h0
  · exact exists_765 h0
  · exact exists_766 h0
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
  · exact exists_776 h0
  · exact exists_777 h0
  · exact exists_778 h0
  · exact exists_779 h0
  · exact exists_780 h0
private theorem block_781_805 (m : ℕ) (hlo : 781 ≤ m) (hhi : m ≤ 805) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_781 h0
  · exact exists_782 h0
  · exact exists_783 h0
  · exact exists_784 h0
  · exact exists_785 h0
  · exact exists_786 h0
  · exact exists_787 h0
  · exact exists_788 h0
  · exact exists_789 h0
  · exact exists_790 h0
  · exact exists_791 h0
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
  · exact exists_801 h0
  · exact exists_802 h0
  · exact exists_803 h0
  · exact exists_804 h0
  · exact exists_805 h0
private theorem block_806_830 (m : ℕ) (hlo : 806 ≤ m) (hhi : m ≤ 830) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_806 h0
  · exact exists_807 h0
  · exact exists_808 h0
  · exact exists_809 h0
  · exact exists_810 h0
  · exact exists_811 h0
  · exact exists_812 h0
  · exact exists_813 h0
  · exact exists_814 h0
  · exact exists_815 h0
  · exact exists_816 h0
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0

private theorem of_range (m : ℕ) (hlo : 681 ≤ m) (hN : m ≤ 830) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 706 with h706 | h706
  · exact block_681_705 m hlo (Nat.lt_succ_iff.mp h706) h0
  rcases Nat.lt_or_ge m 731 with h731 | h731
  · exact block_706_730 m h706 (Nat.lt_succ_iff.mp h731) h0
  rcases Nat.lt_or_ge m 756 with h756 | h756
  · exact block_731_755 m h731 (Nat.lt_succ_iff.mp h756) h0
  rcases Nat.lt_or_ge m 781 with h781 | h781
  · exact block_756_780 m h756 (Nat.lt_succ_iff.mp h781) h0
  rcases Nat.lt_or_ge m 806 with h806 | h806
  · exact block_781_805 m h781 (Nat.lt_succ_iff.mp h806) h0
  exact block_806_830 m h806 hN h0

def H1 : Prop := ∀ m : ℕ, 680 < m → m ≤ 830 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 830 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 681 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 830
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
