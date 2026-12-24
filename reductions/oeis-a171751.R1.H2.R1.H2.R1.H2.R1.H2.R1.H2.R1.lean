import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 3820 (150 cases in [3671, 3820]). -/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem case_3671 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3671 ∧ (3671 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3672 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3672 ∧ (3672 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3673 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3673 ∧ (3673 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3674 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3674 ∧ (3674 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3675 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3675 ∧ (3675 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3676 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3676 ∧ (3676 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3677 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3677 ∧ (3677 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3678 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3678 ∧ (3678 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3679 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3679 ∧ (3679 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3680 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3680 ∧ (3680 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3681 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3681 ∧ (3681 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem case_3682 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3682 ∧ (3682 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3683 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3683 ∧ (3683 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3684 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3684 ∧ (3684 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3685 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3685 ∧ (3685 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3686 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3686 ∧ (3686 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3687 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3687 ∧ (3687 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3688 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3688 ∧ (3688 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3689 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3689 ∧ (3689 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3690 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3690 ∧ (3690 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3691 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3691 ∧ (3691 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3692 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3692 ∧ (3692 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3693 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3693 ∧ (3693 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3694 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3694 ∧ (3694 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3695 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3695 ∧ (3695 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3696 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3696 ∧ (3696 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3697 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3697 ∧ (3697 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem case_3698 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3698 ∧ (3698 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3699 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3699 ∧ (3699 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3700 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3700 ∧ (3700 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3701 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3701 ∧ (3701 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem case_3702 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3702 ∧ (3702 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3703 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3703 ∧ (3703 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3704 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3704 ∧ (3704 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3705 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3705 ∧ (3705 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3706 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3706 ∧ (3706 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3707 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3707 ∧ (3707 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3708 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3708 ∧ (3708 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3709 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3709 ∧ (3709 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem case_3710 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3710 ∧ (3710 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3711 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3711 ∧ (3711 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3712 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3712 ∧ (3712 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3713 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3713 ∧ (3713 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3714 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3714 ∧ (3714 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3715 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3715 ∧ (3715 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3716 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3716 ∧ (3716 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3717 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3717 ∧ (3717 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3718 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3718 ∧ (3718 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3719 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3719 ∧ (3719 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3720 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3720 ∧ (3720 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3721 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3721 ∧ (3721 * k + 1).Prime :=
  ⟨46, by norm_num, by norm_num, by norm_num⟩
private theorem case_3722 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3722 ∧ (3722 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem case_3723 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3723 ∧ (3723 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem case_3724 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3724 ∧ (3724 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3725 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3725 ∧ (3725 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3726 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3726 ∧ (3726 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3727 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3727 ∧ (3727 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem case_3728 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3728 ∧ (3728 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3729 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3729 ∧ (3729 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3730 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3730 ∧ (3730 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3731 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3731 ∧ (3731 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3732 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3732 ∧ (3732 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3733 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3733 ∧ (3733 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3734 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3734 ∧ (3734 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3735 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3735 ∧ (3735 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3736 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3736 ∧ (3736 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3737 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3737 ∧ (3737 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem case_3738 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3738 ∧ (3738 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3739 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3739 ∧ (3739 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3740 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3740 ∧ (3740 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3741 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3741 ∧ (3741 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3742 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3742 ∧ (3742 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3743 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3743 ∧ (3743 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3744 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3744 ∧ (3744 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3745 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3745 ∧ (3745 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem case_3746 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3746 ∧ (3746 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3747 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3747 ∧ (3747 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3748 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3748 ∧ (3748 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3749 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3749 ∧ (3749 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3750 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3750 ∧ (3750 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3751 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3751 ∧ (3751 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3752 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3752 ∧ (3752 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3753 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3753 ∧ (3753 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3754 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3754 ∧ (3754 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3755 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3755 ∧ (3755 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3756 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3756 ∧ (3756 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem case_3757 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3757 ∧ (3757 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3758 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3758 ∧ (3758 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3759 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3759 ∧ (3759 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3760 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3760 ∧ (3760 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3761 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3761 ∧ (3761 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3762 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3762 ∧ (3762 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3763 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3763 ∧ (3763 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3764 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3764 ∧ (3764 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3765 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3765 ∧ (3765 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3766 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3766 ∧ (3766 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3767 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3767 ∧ (3767 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3768 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3768 ∧ (3768 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3769 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3769 ∧ (3769 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3770 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3770 ∧ (3770 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3771 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3771 ∧ (3771 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3772 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3772 ∧ (3772 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3773 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3773 ∧ (3773 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3774 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3774 ∧ (3774 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3775 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3775 ∧ (3775 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3776 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3776 ∧ (3776 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3777 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3777 ∧ (3777 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3778 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3778 ∧ (3778 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3779 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3779 ∧ (3779 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3780 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3780 ∧ (3780 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3781 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3781 ∧ (3781 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3782 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3782 ∧ (3782 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3783 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3783 ∧ (3783 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3784 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3784 ∧ (3784 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3785 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3785 ∧ (3785 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem case_3786 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3786 ∧ (3786 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3787 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3787 ∧ (3787 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3788 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3788 ∧ (3788 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3789 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3789 ∧ (3789 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem case_3790 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3790 ∧ (3790 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3791 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3791 ∧ (3791 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3792 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3792 ∧ (3792 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3793 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3793 ∧ (3793 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3794 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3794 ∧ (3794 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3795 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3795 ∧ (3795 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3796 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3796 ∧ (3796 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3797 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3797 ∧ (3797 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem case_3798 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3798 ∧ (3798 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3799 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3799 ∧ (3799 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem case_3800 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3800 ∧ (3800 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3801 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3801 ∧ (3801 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3802 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3802 ∧ (3802 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem case_3803 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3803 ∧ (3803 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3804 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3804 ∧ (3804 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3805 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3805 ∧ (3805 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem case_3806 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3806 ∧ (3806 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3807 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3807 ∧ (3807 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3808 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3808 ∧ (3808 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3809 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3809 ∧ (3809 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3810 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3810 ∧ (3810 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3811 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3811 ∧ (3811 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem case_3812 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3812 ∧ (3812 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3813 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3813 ∧ (3813 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem case_3814 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3814 ∧ (3814 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem case_3815 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3815 ∧ (3815 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem case_3816 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3816 ∧ (3816 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem case_3817 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3817 ∧ (3817 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem case_3818 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3818 ∧ (3818 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem case_3819 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3819 ∧ (3819 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem case_3820 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3820 ∧ (3820 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem block_3671_3695 (n : ℕ) (hlo : 3671 ≤ n) (hhi : n ≤ 3695) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3671
  · exact case_3672
  · exact case_3673
  · exact case_3674
  · exact case_3675
  · exact case_3676
  · exact case_3677
  · exact case_3678
  · exact case_3679
  · exact case_3680
  · exact case_3681
  · exact case_3682
  · exact case_3683
  · exact case_3684
  · exact case_3685
  · exact case_3686
  · exact case_3687
  · exact case_3688
  · exact case_3689
  · exact case_3690
  · exact case_3691
  · exact case_3692
  · exact case_3693
  · exact case_3694
  · exact case_3695

private theorem block_3696_3720 (n : ℕ) (hlo : 3696 ≤ n) (hhi : n ≤ 3720) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3696
  · exact case_3697
  · exact case_3698
  · exact case_3699
  · exact case_3700
  · exact case_3701
  · exact case_3702
  · exact case_3703
  · exact case_3704
  · exact case_3705
  · exact case_3706
  · exact case_3707
  · exact case_3708
  · exact case_3709
  · exact case_3710
  · exact case_3711
  · exact case_3712
  · exact case_3713
  · exact case_3714
  · exact case_3715
  · exact case_3716
  · exact case_3717
  · exact case_3718
  · exact case_3719
  · exact case_3720

private theorem block_3721_3745 (n : ℕ) (hlo : 3721 ≤ n) (hhi : n ≤ 3745) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3721
  · exact case_3722
  · exact case_3723
  · exact case_3724
  · exact case_3725
  · exact case_3726
  · exact case_3727
  · exact case_3728
  · exact case_3729
  · exact case_3730
  · exact case_3731
  · exact case_3732
  · exact case_3733
  · exact case_3734
  · exact case_3735
  · exact case_3736
  · exact case_3737
  · exact case_3738
  · exact case_3739
  · exact case_3740
  · exact case_3741
  · exact case_3742
  · exact case_3743
  · exact case_3744
  · exact case_3745

private theorem block_3746_3770 (n : ℕ) (hlo : 3746 ≤ n) (hhi : n ≤ 3770) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3746
  · exact case_3747
  · exact case_3748
  · exact case_3749
  · exact case_3750
  · exact case_3751
  · exact case_3752
  · exact case_3753
  · exact case_3754
  · exact case_3755
  · exact case_3756
  · exact case_3757
  · exact case_3758
  · exact case_3759
  · exact case_3760
  · exact case_3761
  · exact case_3762
  · exact case_3763
  · exact case_3764
  · exact case_3765
  · exact case_3766
  · exact case_3767
  · exact case_3768
  · exact case_3769
  · exact case_3770

private theorem block_3771_3795 (n : ℕ) (hlo : 3771 ≤ n) (hhi : n ≤ 3795) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3771
  · exact case_3772
  · exact case_3773
  · exact case_3774
  · exact case_3775
  · exact case_3776
  · exact case_3777
  · exact case_3778
  · exact case_3779
  · exact case_3780
  · exact case_3781
  · exact case_3782
  · exact case_3783
  · exact case_3784
  · exact case_3785
  · exact case_3786
  · exact case_3787
  · exact case_3788
  · exact case_3789
  · exact case_3790
  · exact case_3791
  · exact case_3792
  · exact case_3793
  · exact case_3794
  · exact case_3795

private theorem block_3796_3820 (n : ℕ) (hlo : 3796 ≤ n) (hhi : n ≤ 3820) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact case_3796
  · exact case_3797
  · exact case_3798
  · exact case_3799
  · exact case_3800
  · exact case_3801
  · exact case_3802
  · exact case_3803
  · exact case_3804
  · exact case_3805
  · exact case_3806
  · exact case_3807
  · exact case_3808
  · exact case_3809
  · exact case_3810
  · exact case_3811
  · exact case_3812
  · exact case_3813
  · exact case_3814
  · exact case_3815
  · exact case_3816
  · exact case_3817
  · exact case_3818
  · exact case_3819
  · exact case_3820

def H1 : Prop := ∀ n : ℕ, 3670 < n → n ≤ 3820 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop := ∀ n : ℕ, 3820 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have h1 : 3671 ≤ n := by omega
  rcases Nat.lt_or_ge n 3696 with h3696 | h3696
  · exact block_3671_3695 n h1 (Nat.lt_succ_iff.mp h3696)
  rcases Nat.lt_or_ge n 3721 with h3721 | h3721
  · exact block_3696_3720 n h3696 (Nat.lt_succ_iff.mp h3721)
  rcases Nat.lt_or_ge n 3746 with h3746 | h3746
  · exact block_3721_3745 n h3721 (Nat.lt_succ_iff.mp h3746)
  rcases Nat.lt_or_ge n 3771 with h3771 | h3771
  · exact block_3746_3770 n h3746 (Nat.lt_succ_iff.mp h3771)
  rcases Nat.lt_or_ge n 3796 with h3796 | h3796
  · exact block_3771_3795 n h3771 (Nat.lt_succ_iff.mp h3796)
  exact block_3796_3820 n h3796 hhi

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3820
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
