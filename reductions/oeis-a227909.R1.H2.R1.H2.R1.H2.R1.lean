import OMAReductions.R_oeis_a227909_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 2650 < n ≤ 2800 satisfies the leftover claim of oeis-a227909.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (2500 < n ≤ 2650).
  The leftover is every n > 2800.
-/

namespace OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2651 : ∃ p q : ℕ, p + q = 2 * 2651 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2652 : ∃ p q : ℕ, p + q = 2 * 2652 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 5237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2653 : ∃ p q : ℕ, p + q = 2 * 2653 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2654 : ∃ p q : ℕ, p + q = 2 * 2654 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨431, 4877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2655 : ∃ p q : ℕ, p + q = 2 * 2655 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨131, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2656 : ∃ p q : ℕ, p + q = 2 * 2656 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨79, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2657 : ∃ p q : ℕ, p + q = 2 * 2657 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨227, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2658 : ∃ p q : ℕ, p + q = 2 * 2658 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2659 : ∃ p q : ℕ, p + q = 2 * 2659 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨139, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2660 : ∃ p q : ℕ, p + q = 2 * 2660 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2661 : ∃ p q : ℕ, p + q = 2 * 2661 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2662 : ∃ p q : ℕ, p + q = 2 * 2662 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨223, 5101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2663 : ∃ p q : ℕ, p + q = 2 * 2663 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2664 : ∃ p q : ℕ, p + q = 2 * 2664 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2665 : ∃ p q : ℕ, p + q = 2 * 2665 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨397, 4933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2666 : ∃ p q : ℕ, p + q = 2 * 2666 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2667 : ∃ p q : ℕ, p + q = 2 * 2667 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2668 : ∃ p q : ℕ, p + q = 2 * 2668 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2669 : ∃ p q : ℕ, p + q = 2 * 2669 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨59, 5279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2670 : ∃ p q : ℕ, p + q = 2 * 2670 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2671 : ∃ p q : ℕ, p + q = 2 * 2671 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2672 : ∃ p q : ℕ, p + q = 2 * 2672 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2673 : ∃ p q : ℕ, p + q = 2 * 2673 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2674 : ∃ p q : ℕ, p + q = 2 * 2674 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨151, 5197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2675 : ∃ p q : ℕ, p + q = 2 * 2675 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨347, 5003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2676 : ∃ p q : ℕ, p + q = 2 * 2676 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2677 : ∃ p q : ℕ, p + q = 2 * 2677 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨541, 4813, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2678 : ∃ p q : ℕ, p + q = 2 * 2678 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2679 : ∃ p q : ℕ, p + q = 2 * 2679 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2680 : ∃ p q : ℕ, p + q = 2 * 2680 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨367, 4993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2681 : ∃ p q : ℕ, p + q = 2 * 2681 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨29, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2682 : ∃ p q : ℕ, p + q = 2 * 2682 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2683 : ∃ p q : ℕ, p + q = 2 * 2683 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2684 : ∃ p q : ℕ, p + q = 2 * 2684 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨197, 5171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2685 : ∃ p q : ℕ, p + q = 2 * 2685 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨191, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2686 : ∃ p q : ℕ, p + q = 2 * 2686 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨139, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2687 : ∃ p q : ℕ, p + q = 2 * 2687 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2688 : ∃ p q : ℕ, p + q = 2 * 2688 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2689 : ∃ p q : ℕ, p + q = 2 * 2689 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2690 : ∃ p q : ℕ, p + q = 2 * 2690 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2691 : ∃ p q : ℕ, p + q = 2 * 2691 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨79, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2692 : ∃ p q : ℕ, p + q = 2 * 2692 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2693 : ∃ p q : ℕ, p + q = 2 * 2693 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨83, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2694 : ∃ p q : ℕ, p + q = 2 * 2694 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2695 : ∃ p q : ℕ, p + q = 2 * 2695 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 5323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2696 : ∃ p q : ℕ, p + q = 2 * 2696 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2697 : ∃ p q : ℕ, p + q = 2 * 2697 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5387, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2698 : ∃ p q : ℕ, p + q = 2 * 2698 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨613, 4783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2699 : ∃ p q : ℕ, p + q = 2 * 2699 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2700 : ∃ p q : ℕ, p + q = 2 * 2700 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2701 : ∃ p q : ℕ, p + q = 2 * 2701 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2702 : ∃ p q : ℕ, p + q = 2 * 2702 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2703 : ∃ p q : ℕ, p + q = 2 * 2703 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨103, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2704 : ∃ p q : ℕ, p + q = 2 * 2704 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨229, 5179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2705 : ∃ p q : ℕ, p + q = 2 * 2705 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨401, 5009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2706 : ∃ p q : ℕ, p + q = 2 * 2706 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5381, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2707 : ∃ p q : ℕ, p + q = 2 * 2707 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨307, 5107, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2708 : ∃ p q : ℕ, p + q = 2 * 2708 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2709 : ∃ p q : ℕ, p + q = 2 * 2709 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5387, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2710 : ∃ p q : ℕ, p + q = 2 * 2710 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨211, 5209, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2711 : ∃ p q : ℕ, p + q = 2 * 2711 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2712 : ∃ p q : ℕ, p + q = 2 * 2712 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2713 : ∃ p q : ℕ, p + q = 2 * 2713 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨313, 5113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2714 : ∃ p q : ℕ, p + q = 2 * 2714 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨191, 5237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2715 : ∃ p q : ℕ, p + q = 2 * 2715 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2716 : ∃ p q : ℕ, p + q = 2 * 2716 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨151, 5281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2717 : ∃ p q : ℕ, p + q = 2 * 2717 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5387, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2718 : ∃ p q : ℕ, p + q = 2 * 2718 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2719 : ∃ p q : ℕ, p + q = 2 * 2719 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨211, 5227, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2720 : ∃ p q : ℕ, p + q = 2 * 2720 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨401, 5039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2721 : ∃ p q : ℕ, p + q = 2 * 2721 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2722 : ∃ p q : ℕ, p + q = 2 * 2722 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2723 : ∃ p q : ℕ, p + q = 2 * 2723 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2724 : ∃ p q : ℕ, p + q = 2 * 2724 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2725 : ∃ p q : ℕ, p + q = 2 * 2725 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨127, 5323, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2726 : ∃ p q : ℕ, p + q = 2 * 2726 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2727 : ∃ p q : ℕ, p + q = 2 * 2727 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2728 : ∃ p q : ℕ, p + q = 2 * 2728 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2729 : ∃ p q : ℕ, p + q = 2 * 2729 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2730 : ∃ p q : ℕ, p + q = 2 * 2730 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2731 : ∃ p q : ℕ, p + q = 2 * 2731 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨229, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2732 : ∃ p q : ℕ, p + q = 2 * 2732 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2733 : ∃ p q : ℕ, p + q = 2 * 2733 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨53, 5413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2734 : ∃ p q : ℕ, p + q = 2 * 2734 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨271, 5197, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2735 : ∃ p q : ℕ, p + q = 2 * 2735 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2736 : ∃ p q : ℕ, p + q = 2 * 2736 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2737 : ∃ p q : ℕ, p + q = 2 * 2737 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨61, 5413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2738 : ∃ p q : ℕ, p + q = 2 * 2738 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨59, 5417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2739 : ∃ p q : ℕ, p + q = 2 * 2739 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2740 : ∃ p q : ℕ, p + q = 2 * 2740 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨457, 5023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2741 : ∃ p q : ℕ, p + q = 2 * 2741 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2742 : ∃ p q : ℕ, p + q = 2 * 2742 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2743 : ∃ p q : ℕ, p + q = 2 * 2743 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨43, 5443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2744 : ∃ p q : ℕ, p + q = 2 * 2744 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2745 : ∃ p q : ℕ, p + q = 2 * 2745 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2746 : ∃ p q : ℕ, p + q = 2 * 2746 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨79, 5413, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2747 : ∃ p q : ℕ, p + q = 2 * 2747 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2748 : ∃ p q : ℕ, p + q = 2 * 2748 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2749 : ∃ p q : ℕ, p + q = 2 * 2749 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2750 : ∃ p q : ℕ, p + q = 2 * 2750 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2751 : ∃ p q : ℕ, p + q = 2 * 2751 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2752 : ∃ p q : ℕ, p + q = 2 * 2752 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨3, 5501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2753 : ∃ p q : ℕ, p + q = 2 * 2753 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2754 : ∃ p q : ℕ, p + q = 2 * 2754 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2755 : ∃ p q : ℕ, p + q = 2 * 2755 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2756 : ∃ p q : ℕ, p + q = 2 * 2756 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2757 : ∃ p q : ℕ, p + q = 2 * 2757 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2758 : ∃ p q : ℕ, p + q = 2 * 2758 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2759 : ∃ p q : ℕ, p + q = 2 * 2759 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2760 : ∃ p q : ℕ, p + q = 2 * 2760 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2761 : ∃ p q : ℕ, p + q = 2 * 2761 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨613, 4909, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2762 : ∃ p q : ℕ, p + q = 2 * 2762 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2763 : ∃ p q : ℕ, p + q = 2 * 2763 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2764 : ∃ p q : ℕ, p + q = 2 * 2764 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2765 : ∃ p q : ℕ, p + q = 2 * 2765 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨947, 4583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2766 : ∃ p q : ℕ, p + q = 2 * 2766 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5527, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2767 : ∃ p q : ℕ, p + q = 2 * 2767 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2768 : ∃ p q : ℕ, p + q = 2 * 2768 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨449, 5087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2769 : ∃ p q : ℕ, p + q = 2 * 2769 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2770 : ∃ p q : ℕ, p + q = 2 * 2770 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2771 : ∃ p q : ℕ, p + q = 2 * 2771 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨23, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2772 : ∃ p q : ℕ, p + q = 2 * 2772 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨13, 5531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2773 : ∃ p q : ℕ, p + q = 2 * 2773 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2774 : ∃ p q : ℕ, p + q = 2 * 2774 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2775 : ∃ p q : ℕ, p + q = 2 * 2775 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨67, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2776 : ∃ p q : ℕ, p + q = 2 * 2776 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨1039, 4513, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2777 : ∃ p q : ℕ, p + q = 2 * 2777 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2778 : ∃ p q : ℕ, p + q = 2 * 2778 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨37, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2779 : ∃ p q : ℕ, p + q = 2 * 2779 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨79, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2780 : ∃ p q : ℕ, p + q = 2 * 2780 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨257, 5303, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2781 : ∃ p q : ℕ, p + q = 2 * 2781 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨41, 5521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2782 : ∃ p q : ℕ, p + q = 2 * 2782 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨7, 5557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2783 : ∃ p q : ℕ, p + q = 2 * 2783 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨47, 5519, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2784 : ∃ p q : ℕ, p + q = 2 * 2784 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2785 : ∃ p q : ℕ, p + q = 2 * 2785 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨337, 5233, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2786 : ∃ p q : ℕ, p + q = 2 * 2786 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2787 : ∃ p q : ℕ, p + q = 2 * 2787 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2788 : ∃ p q : ℕ, p + q = 2 * 2788 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2789 : ∃ p q : ℕ, p + q = 2 * 2789 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨71, 5507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2790 : ∃ p q : ℕ, p + q = 2 * 2790 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨101, 5479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2791 : ∃ p q : ℕ, p + q = 2 * 2791 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨19, 5563, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2792 : ∃ p q : ℕ, p + q = 2 * 2792 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨101, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2793 : ∃ p q : ℕ, p + q = 2 * 2793 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨17, 5569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2794 : ∃ p q : ℕ, p + q = 2 * 2794 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5557, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2795 : ∃ p q : ℕ, p + q = 2 * 2795 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨107, 5483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2796 : ∃ p q : ℕ, p + q = 2 * 2796 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨11, 5581, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2797 : ∃ p q : ℕ, p + q = 2 * 2797 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5563, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2798 : ∃ p q : ℕ, p + q = 2 * 2798 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨5, 5591, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2799 : ∃ p q : ℕ, p + q = 2 * 2799 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨97, 5501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2800 : ∃ p q : ℕ, p + q = 2 * 2800 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) :=
  ⟨31, 5569, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2651_2670 (n : ℕ) (hlo : 2651 ≤ n) (hhi : n ≤ 2670) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2651
  · exact exists_2652
  · exact exists_2653
  · exact exists_2654
  · exact exists_2655
  · exact exists_2656
  · exact exists_2657
  · exact exists_2658
  · exact exists_2659
  · exact exists_2660
  · exact exists_2661
  · exact exists_2662
  · exact exists_2663
  · exact exists_2664
  · exact exists_2665
  · exact exists_2666
  · exact exists_2667
  · exact exists_2668
  · exact exists_2669
  · exact exists_2670
private theorem exists_block_2671_2690 (n : ℕ) (hlo : 2671 ≤ n) (hhi : n ≤ 2690) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2671
  · exact exists_2672
  · exact exists_2673
  · exact exists_2674
  · exact exists_2675
  · exact exists_2676
  · exact exists_2677
  · exact exists_2678
  · exact exists_2679
  · exact exists_2680
  · exact exists_2681
  · exact exists_2682
  · exact exists_2683
  · exact exists_2684
  · exact exists_2685
  · exact exists_2686
  · exact exists_2687
  · exact exists_2688
  · exact exists_2689
  · exact exists_2690
private theorem exists_block_2691_2710 (n : ℕ) (hlo : 2691 ≤ n) (hhi : n ≤ 2710) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2691
  · exact exists_2692
  · exact exists_2693
  · exact exists_2694
  · exact exists_2695
  · exact exists_2696
  · exact exists_2697
  · exact exists_2698
  · exact exists_2699
  · exact exists_2700
  · exact exists_2701
  · exact exists_2702
  · exact exists_2703
  · exact exists_2704
  · exact exists_2705
  · exact exists_2706
  · exact exists_2707
  · exact exists_2708
  · exact exists_2709
  · exact exists_2710
private theorem exists_block_2711_2730 (n : ℕ) (hlo : 2711 ≤ n) (hhi : n ≤ 2730) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2711
  · exact exists_2712
  · exact exists_2713
  · exact exists_2714
  · exact exists_2715
  · exact exists_2716
  · exact exists_2717
  · exact exists_2718
  · exact exists_2719
  · exact exists_2720
  · exact exists_2721
  · exact exists_2722
  · exact exists_2723
  · exact exists_2724
  · exact exists_2725
  · exact exists_2726
  · exact exists_2727
  · exact exists_2728
  · exact exists_2729
  · exact exists_2730
private theorem exists_block_2731_2750 (n : ℕ) (hlo : 2731 ≤ n) (hhi : n ≤ 2750) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2731
  · exact exists_2732
  · exact exists_2733
  · exact exists_2734
  · exact exists_2735
  · exact exists_2736
  · exact exists_2737
  · exact exists_2738
  · exact exists_2739
  · exact exists_2740
  · exact exists_2741
  · exact exists_2742
  · exact exists_2743
  · exact exists_2744
  · exact exists_2745
  · exact exists_2746
  · exact exists_2747
  · exact exists_2748
  · exact exists_2749
  · exact exists_2750
private theorem exists_block_2751_2770 (n : ℕ) (hlo : 2751 ≤ n) (hhi : n ≤ 2770) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2751
  · exact exists_2752
  · exact exists_2753
  · exact exists_2754
  · exact exists_2755
  · exact exists_2756
  · exact exists_2757
  · exact exists_2758
  · exact exists_2759
  · exact exists_2760
  · exact exists_2761
  · exact exists_2762
  · exact exists_2763
  · exact exists_2764
  · exact exists_2765
  · exact exists_2766
  · exact exists_2767
  · exact exists_2768
  · exact exists_2769
  · exact exists_2770
private theorem exists_block_2771_2790 (n : ℕ) (hlo : 2771 ≤ n) (hhi : n ≤ 2790) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2771
  · exact exists_2772
  · exact exists_2773
  · exact exists_2774
  · exact exists_2775
  · exact exists_2776
  · exact exists_2777
  · exact exists_2778
  · exact exists_2779
  · exact exists_2780
  · exact exists_2781
  · exact exists_2782
  · exact exists_2783
  · exact exists_2784
  · exact exists_2785
  · exact exists_2786
  · exact exists_2787
  · exact exists_2788
  · exact exists_2789
  · exact exists_2790
private theorem exists_block_2791_2800 (n : ℕ) (hlo : 2791 ≤ n) (hhi : n ≤ 2800) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  interval_cases n
  · exact exists_2791
  · exact exists_2792
  · exact exists_2793
  · exact exists_2794
  · exact exists_2795
  · exact exists_2796
  · exact exists_2797
  · exact exists_2798
  · exact exists_2799
  · exact exists_2800

private theorem exists_of_range (n : ℕ) (hn : 2650 < n) (hN : n ≤ 2800) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1) := by
  rcases Nat.lt_or_ge n 2671 with h2671 | h2671
  · exact exists_block_2651_2670 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2671)
  rcases Nat.lt_or_ge n 2691 with h2691 | h2691
  · exact exists_block_2671_2690 n h2671 (Nat.lt_succ_iff.mp h2691)
  rcases Nat.lt_or_ge n 2711 with h2711 | h2711
  · exact exists_block_2691_2710 n h2691 (Nat.lt_succ_iff.mp h2711)
  rcases Nat.lt_or_ge n 2731 with h2731 | h2731
  · exact exists_block_2711_2730 n h2711 (Nat.lt_succ_iff.mp h2731)
  rcases Nat.lt_or_ge n 2751 with h2751 | h2751
  · exact exists_block_2731_2750 n h2731 (Nat.lt_succ_iff.mp h2751)
  rcases Nat.lt_or_ge n 2771 with h2771 | h2771
  · exact exists_block_2751_2770 n h2751 (Nat.lt_succ_iff.mp h2771)
  rcases Nat.lt_or_ge n 2791 with h2791 | h2791
  · exact exists_block_2771_2790 n h2771 (Nat.lt_succ_iff.mp h2791)
  exact exists_block_2791_2800 n h2791 hN

def H1 : Prop :=
  ∀ n : ℕ, 2650 < n → n ≤ 2800 → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 2800 < n → 1 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime ((p - 1) * (q + 1) - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a227909_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 2800 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a227909_R1_H2_R1_H2_R1_H2_R1
