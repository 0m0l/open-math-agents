import OMAReductions.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1

-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-5)
/-! The record at 10^13-4, split into four certificate checks of about equal size. The divisors n, n/2, n/4 of n = 10^13-4
give 94*9^11 (Digit93811.four_split), so it suffices that every smaller positive m has digitProductSum m < 94*9^11. The
smaller numbers are sorted by their last three digits: twenty residues (split once more at 99*10^11), sixty further
residues, and all others. -/

namespace OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1
open OMA.S_oeis_a093811

/-- The twenty costliest residues, numbers below 99*10^11. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m < 99 * 10 ^ 11 → m % 1000 ∈ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ) →
  digitProductSum m < 94 * 9 ^ 11

/-- The twenty costliest residues, numbers from 99*10^11 on. -/
def H2 : Prop := ∀ m : ℕ, 99 * 10 ^ 11 ≤ m → m < 10 ^ 13 - 4 → m % 1000 ∈ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ) →
  digitProductSum m < 94 * 9 ^ 11

/-- Sixty further residues. -/
def H3 : Prop := ∀ m : ℕ, 0 < m → m < 10 ^ 13 - 4 → m % 1000 ∈ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ) →
  digitProductSum m < 94 * 9 ^ 11

/-- All other residues. -/
def H4 : Prop := ∀ m : ℕ, 0 < m → m < 10 ^ 13 - 4 → m % 1000 ∉ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ) →
  m % 1000 ∉ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ) → digitProductSum m < 94 * 9 ^ 11

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1.H2 := by
  intro low high sixty rest
  have lower := Digit93811.four_split 11
  dsimp only at lower
  have e : (10 : ℕ) ^ (11 + 2) - 4 = 10 ^ 13 - 4 := by norm_num
  rw [e] at lower
  show recordAt (10 ^ 13 - 4)
  refine ⟨by norm_num, ?_⟩
  intro m mp hlt
  have key : digitProductSum m < 94 * 9 ^ 11 := by
    by_cases h20 : m % 1000 ∈ ([576, 596, 688, 696, 768, 776, 788, 796, 798, 888, 896, 898, 968, 976, 978, 984, 988, 992, 996, 998] : List ℕ)
    · by_cases hc : m < 99 * 10 ^ 11
      · exact low m mp hc h20
      · exact high m (by omega) hlt h20
    · by_cases h60 : m % 1000 ∈ ([176, 192, 288, 296, 336, 352, 368, 376, 384, 388, 392, 396, 456, 488, 496, 528, 536, 552, 556, 568, 578, 584, 588, 592, 598, 648, 656, 664, 668, 676, 698, 728, 736, 744, 748, 752, 756, 758, 778, 784, 792, 794, 848, 856, 864, 868, 872, 876, 878, 912, 928, 936, 944, 948, 952, 956, 958, 974, 986, 994] : List ℕ)
      · exact sixty m mp hlt h60
      · exact rest m mp hlt h20 h60
  omega

end OMA.R_oeis_a093811_R2_H3_R2_H1_R1_H3_R1_H2_R1
