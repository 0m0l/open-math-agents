import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Brocard reduction by @menelikbaye-digitalmethod.
The rows certify distances at most 53 above the square.
-/

private def closePrime (n : ℕ) : Prop :=
  ∃ j : ℕ, 2 * j + 1 ≤ 53 ∧ (n^2 + (2 * j + 1)).Prime

private theorem row_664 : closePrime 664 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_666 : closePrime 666 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_668 : closePrime 668 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_670 : closePrime 670 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_672 : closePrime 672 :=
  ⟨8, by decide, by norm_num⟩
private theorem row_674 : closePrime 674 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_676 : closePrime 676 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_678 : closePrime 678 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_680 : closePrime 680 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_682 : closePrime 682 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_684 : closePrime 684 :=
  ⟨5, by decide, by norm_num⟩
private theorem row_686 : closePrime 686 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_688 : closePrime 688 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_690 : closePrime 690 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_692 : closePrime 692 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_694 : closePrime 694 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_696 : closePrime 696 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_698 : closePrime 698 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_700 : closePrime 700 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_702 : closePrime 702 :=
  ⟨17, by decide, by norm_num⟩
private theorem row_704 : closePrime 704 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_706 : closePrime 706 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_708 : closePrime 708 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_710 : closePrime 710 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_712 : closePrime 712 :=
  ⟨9, by decide, by norm_num⟩
private theorem row_714 : closePrime 714 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_716 : closePrime 716 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_718 : closePrime 718 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_720 : closePrime 720 :=
  ⟨5, by decide, by norm_num⟩
private theorem row_722 : closePrime 722 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_724 : closePrime 724 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_726 : closePrime 726 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_728 : closePrime 728 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_730 : closePrime 730 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_732 : closePrime 732 :=
  ⟨12, by decide, by norm_num⟩
private theorem row_734 : closePrime 734 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_736 : closePrime 736 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_738 : closePrime 738 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_740 : closePrime 740 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_742 : closePrime 742 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_744 : closePrime 744 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_746 : closePrime 746 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_748 : closePrime 748 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_750 : closePrime 750 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_752 : closePrime 752 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_754 : closePrime 754 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_756 : closePrime 756 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_758 : closePrime 758 :=
  ⟨16, by decide, by norm_num⟩
private theorem row_760 : closePrime 760 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_762 : closePrime 762 :=
  ⟨9, by decide, by norm_num⟩
private theorem row_764 : closePrime 764 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_766 : closePrime 766 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_768 : closePrime 768 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_770 : closePrime 770 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_772 : closePrime 772 :=
  ⟨12, by decide, by norm_num⟩
private theorem row_774 : closePrime 774 :=
  ⟨5, by decide, by norm_num⟩
private theorem row_776 : closePrime 776 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_778 : closePrime 778 :=
  ⟨12, by decide, by norm_num⟩
private theorem row_780 : closePrime 780 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_782 : closePrime 782 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_784 : closePrime 784 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_786 : closePrime 786 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_788 : closePrime 788 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_790 : closePrime 790 :=
  ⟨9, by decide, by norm_num⟩
private theorem row_792 : closePrime 792 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_794 : closePrime 794 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_796 : closePrime 796 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_798 : closePrime 798 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_800 : closePrime 800 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_802 : closePrime 802 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_804 : closePrime 804 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_806 : closePrime 806 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_808 : closePrime 808 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_810 : closePrime 810 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_812 : closePrime 812 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_814 : closePrime 814 :=
  ⟨10, by decide, by norm_num⟩
private theorem row_816 : closePrime 816 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_818 : closePrime 818 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_820 : closePrime 820 :=
  ⟨19, by decide, by norm_num⟩
private theorem row_822 : closePrime 822 :=
  ⟨14, by decide, by norm_num⟩
private theorem row_824 : closePrime 824 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_826 : closePrime 826 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_828 : closePrime 828 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_830 : closePrime 830 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_832 : closePrime 832 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_834 : closePrime 834 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_836 : closePrime 836 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_838 : closePrime 838 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_840 : closePrime 840 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_842 : closePrime 842 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_844 : closePrime 844 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_846 : closePrime 846 :=
  ⟨5, by decide, by norm_num⟩
private theorem row_848 : closePrime 848 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_850 : closePrime 850 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_852 : closePrime 852 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_854 : closePrime 854 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_856 : closePrime 856 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_858 : closePrime 858 :=
  ⟨8, by decide, by norm_num⟩
private theorem row_860 : closePrime 860 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_862 : closePrime 862 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_864 : closePrime 864 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_866 : closePrime 866 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_868 : closePrime 868 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_870 : closePrime 870 :=
  ⟨9, by decide, by norm_num⟩
private theorem row_872 : closePrime 872 :=
  ⟨13, by decide, by norm_num⟩
private theorem row_874 : closePrime 874 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_876 : closePrime 876 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_878 : closePrime 878 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_880 : closePrime 880 :=
  ⟨13, by decide, by norm_num⟩
private theorem row_882 : closePrime 882 :=
  ⟨26, by decide, by norm_num⟩
private theorem row_884 : closePrime 884 :=
  ⟨12, by decide, by norm_num⟩
private theorem row_886 : closePrime 886 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_888 : closePrime 888 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_890 : closePrime 890 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_892 : closePrime 892 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_894 : closePrime 894 :=
  ⟨11, by decide, by norm_num⟩
private theorem row_896 : closePrime 896 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_898 : closePrime 898 :=
  ⟨21, by decide, by norm_num⟩
private theorem row_900 : closePrime 900 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_902 : closePrime 902 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_904 : closePrime 904 :=
  ⟨10, by decide, by norm_num⟩
private theorem row_906 : closePrime 906 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_908 : closePrime 908 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_910 : closePrime 910 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_912 : closePrime 912 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_914 : closePrime 914 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_916 : closePrime 916 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_918 : closePrime 918 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_920 : closePrime 920 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_922 : closePrime 922 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_924 : closePrime 924 :=
  ⟨8, by decide, by norm_num⟩
private theorem row_926 : closePrime 926 :=
  ⟨18, by decide, by norm_num⟩
private theorem row_928 : closePrime 928 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_930 : closePrime 930 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_932 : closePrime 932 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_934 : closePrime 934 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_936 : closePrime 936 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_938 : closePrime 938 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_940 : closePrime 940 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_942 : closePrime 942 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_944 : closePrime 944 :=
  ⟨7, by decide, by norm_num⟩
private theorem row_946 : closePrime 946 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_948 : closePrime 948 :=
  ⟨6, by decide, by norm_num⟩
private theorem row_950 : closePrime 950 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_952 : closePrime 952 :=
  ⟨4, by decide, by norm_num⟩
private theorem row_954 : closePrime 954 :=
  ⟨2, by decide, by norm_num⟩
private theorem row_956 : closePrime 956 :=
  ⟨3, by decide, by norm_num⟩
private theorem row_958 : closePrime 958 :=
  ⟨1, by decide, by norm_num⟩
private theorem row_960 : closePrime 960 :=
  ⟨0, by decide, by norm_num⟩
private theorem row_962 : closePrime 962 :=
  ⟨1, by decide, by norm_num⟩

set_option maxHeartbeats 8000000 in
private theorem nearby (k : ℕ) (hl : 332 ≤ k) (hu : k ≤ 481) :
    closePrime (2 * k) := by
  interval_cases k
  · exact row_664
  · exact row_666
  · exact row_668
  · exact row_670
  · exact row_672
  · exact row_674
  · exact row_676
  · exact row_678
  · exact row_680
  · exact row_682
  · exact row_684
  · exact row_686
  · exact row_688
  · exact row_690
  · exact row_692
  · exact row_694
  · exact row_696
  · exact row_698
  · exact row_700
  · exact row_702
  · exact row_704
  · exact row_706
  · exact row_708
  · exact row_710
  · exact row_712
  · exact row_714
  · exact row_716
  · exact row_718
  · exact row_720
  · exact row_722
  · exact row_724
  · exact row_726
  · exact row_728
  · exact row_730
  · exact row_732
  · exact row_734
  · exact row_736
  · exact row_738
  · exact row_740
  · exact row_742
  · exact row_744
  · exact row_746
  · exact row_748
  · exact row_750
  · exact row_752
  · exact row_754
  · exact row_756
  · exact row_758
  · exact row_760
  · exact row_762
  · exact row_764
  · exact row_766
  · exact row_768
  · exact row_770
  · exact row_772
  · exact row_774
  · exact row_776
  · exact row_778
  · exact row_780
  · exact row_782
  · exact row_784
  · exact row_786
  · exact row_788
  · exact row_790
  · exact row_792
  · exact row_794
  · exact row_796
  · exact row_798
  · exact row_800
  · exact row_802
  · exact row_804
  · exact row_806
  · exact row_808
  · exact row_810
  · exact row_812
  · exact row_814
  · exact row_816
  · exact row_818
  · exact row_820
  · exact row_822
  · exact row_824
  · exact row_826
  · exact row_828
  · exact row_830
  · exact row_832
  · exact row_834
  · exact row_836
  · exact row_838
  · exact row_840
  · exact row_842
  · exact row_844
  · exact row_846
  · exact row_848
  · exact row_850
  · exact row_852
  · exact row_854
  · exact row_856
  · exact row_858
  · exact row_860
  · exact row_862
  · exact row_864
  · exact row_866
  · exact row_868
  · exact row_870
  · exact row_872
  · exact row_874
  · exact row_876
  · exact row_878
  · exact row_880
  · exact row_882
  · exact row_884
  · exact row_886
  · exact row_888
  · exact row_890
  · exact row_892
  · exact row_894
  · exact row_896
  · exact row_898
  · exact row_900
  · exact row_902
  · exact row_904
  · exact row_906
  · exact row_908
  · exact row_910
  · exact row_912
  · exact row_914
  · exact row_916
  · exact row_918
  · exact row_920
  · exact row_922
  · exact row_924
  · exact row_926
  · exact row_928
  · exact row_930
  · exact row_932
  · exact row_934
  · exact row_936
  · exact row_938
  · exact row_940
  · exact row_942
  · exact row_944
  · exact row_946
  · exact row_948
  · exact row_950
  · exact row_952
  · exact row_954
  · exact row_956
  · exact row_958
  · exact row_960
  · exact row_962

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro x hl hu hx
  obtain ⟨k, hk⟩ := hx
  have e : x = 2 * k := by omega
  obtain ⟨j, hb, hp⟩ := nearby k (by omega) (by omega)
  rw [← e] at hp
  exact ⟨j, by omega, hp⟩
