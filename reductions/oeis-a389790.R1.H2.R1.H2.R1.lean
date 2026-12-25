import OMAReductions.R_oeis_a389790_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a389790.R1.H2.R1 at n = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a389790_R1_H2_R1_H2_R1

open OMA.S_oeis_a389790

private theorem exists_851 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 851 = p + p' + q + q' := by
  refine ⟨23, 823, 29, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_852 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 852 = p + p' + q + q' := by
  refine ⟨29, 821, 31, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_853 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 853 = p + p' + q + q' := by
  refine ⟨97, 751, 101, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_854 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 854 = p + p' + q + q' := by
  refine ⟨23, 827, 29, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_855 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 855 = p + p' + q + q' := by
  refine ⟨29, 823, 31, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_856 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 856 = p + p' + q + q' := by
  refine ⟨31, 821, 37, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_857 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 857 = p + p' + q + q' := by
  refine ⟨83, 769, 89, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_858 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 858 = p + p' + q + q' := by
  refine ⟨29, 827, 31, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_859 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 859 = p + p' + q + q' := by
  refine ⟨3, 853, 5, 857, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 854 ∨ s = 855 ∨ s = 856 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_860 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 860 = p + p' + q + q' := by
  refine ⟨47, 809, 53, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_861 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 861 = p + p' + q + q' := by
  refine ⟨5, 853, 7, 857, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 854 ∨ s = 855 ∨ s = 856 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_862 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 862 = p + p' + q + q' := by
  refine ⟨3, 857, 5, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_863 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 863 = p + p' + q + q' := by
  refine ⟨173, 683, 179, 691, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 174 ∨ s = 175 ∨ s = 176 ∨ s = 177 ∨ s = 178 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 684 ∨ s = 685 ∨ s = 686 ∨ s = 687 ∨ s = 688 ∨ s = 689 ∨ s = 690 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_864 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 864 = p + p' + q + q' := by
  refine ⟨5, 857, 7, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_865 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 865 = p + p' + q + q' := by
  refine ⟨3, 859, 5, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_866 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 866 = p + p' + q + q' := by
  refine ⟨53, 809, 59, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_867 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 867 = p + p' + q + q' := by
  refine ⟨5, 859, 7, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_868 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 868 = p + p' + q + q' := by
  refine ⟨137, 727, 139, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_869 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 869 = p + p' + q + q' := by
  refine ⟨251, 613, 257, 617, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 252 ∨ s = 253 ∨ s = 254 ∨ s = 255 ∨ s = 256 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 614 ∨ s = 615 ∨ s = 616 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_870 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 870 = p + p' + q + q' := by
  refine ⟨11, 857, 13, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_871 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 871 = p + p' + q + q' := by
  refine ⟨367, 499, 373, 503, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 368 ∨ s = 369 ∨ s = 370 ∨ s = 371 ∨ s = 372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 500 ∨ s = 501 ∨ s = 502 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_872 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 872 = p + p' + q + q' := by
  refine ⟨47, 821, 53, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_873 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 873 = p + p' + q + q' := by
  refine ⟨11, 859, 13, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_874 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 874 = p + p' + q + q' := by
  refine ⟨61, 809, 67, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_875 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 875 = p + p' + q + q' := by
  refine ⟨47, 823, 53, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_876 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 876 = p + p' + q + q' := by
  refine ⟨17, 857, 19, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_877 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 877 = p + p' + q + q' := by
  refine ⟨373, 499, 379, 503, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 374 ∨ s = 375 ∨ s = 376 ∨ s = 377 ∨ s = 378 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 500 ∨ s = 501 ∨ s = 502 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_878 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 878 = p + p' + q + q' := by
  refine ⟨47, 827, 53, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_879 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 879 = p + p' + q + q' := by
  refine ⟨17, 859, 19, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_880 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 880 = p + p' + q + q' := by
  refine ⟨149, 727, 151, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_881 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 881 = p + p' + q + q' := by
  refine ⟨23, 853, 29, 857, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 854 ∨ s = 855 ∨ s = 856 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_882 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 882 = p + p' + q + q' := by
  refine ⟨59, 821, 61, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_883 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 883 = p + p' + q + q' := by
  refine ⟨3, 877, 5, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_884 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 884 = p + p' + q + q' := by
  refine ⟨23, 857, 29, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_885 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 885 = p + p' + q + q' := by
  refine ⟨5, 877, 7, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_886 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 886 = p + p' + q + q' := by
  refine ⟨3, 881, 5, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_887 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 887 = p + p' + q + q' := by
  refine ⟨23, 859, 29, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_888 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 888 = p + p' + q + q' := by
  refine ⟨5, 881, 7, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_889 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 889 = p + p' + q + q' := by
  refine ⟨3, 883, 5, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_890 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 890 = p + p' + q + q' := by
  refine ⟨151, 733, 157, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 152 ∨ s = 153 ∨ s = 154 ∨ s = 155 ∨ s = 156 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_891 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 891 = p + p' + q + q' := by
  refine ⟨5, 883, 7, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_892 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 892 = p + p' + q + q' := by
  refine ⟨31, 857, 37, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_893 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 893 = p + p' + q + q' := by
  refine ⟨131, 757, 137, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 132 ∨ s = 133 ∨ s = 134 ∨ s = 135 ∨ s = 136 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_894 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 894 = p + p' + q + q' := by
  refine ⟨11, 881, 13, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_895 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 895 = p + p' + q + q' := by
  refine ⟨31, 859, 37, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_896 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 896 = p + p' + q + q' := by
  refine ⟨83, 809, 89, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_897 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 897 = p + p' + q + q' := by
  refine ⟨11, 883, 13, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_898 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 898 = p + p' + q + q' := by
  refine ⟨73, 821, 79, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_899 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 899 = p + p' + q + q' := by
  refine ⟨251, 643, 257, 647, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 252 ∨ s = 253 ∨ s = 254 ∨ s = 255 ∨ s = 256 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 644 ∨ s = 645 ∨ s = 646 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_900 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 900 = p + p' + q + q' := by
  refine ⟨17, 881, 19, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_901 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 901 = p + p' + q + q' := by
  refine ⟨73, 823, 79, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_902 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 902 = p + p' + q + q' := by
  refine ⟨257, 641, 263, 643, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 258 ∨ s = 259 ∨ s = 260 ∨ s = 261 ∨ s = 262 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 642 := by omega
    subst hs
    norm_num
private theorem exists_903 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 903 = p + p' + q + q' := by
  refine ⟨17, 883, 19, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_904 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 904 = p + p' + q + q' := by
  refine ⟨73, 827, 79, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_905 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 905 = p + p' + q + q' := by
  refine ⟨23, 877, 29, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_906 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 906 = p + p' + q + q' := by
  refine ⟨19, 883, 23, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_907 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 907 = p + p' + q + q' := by
  refine ⟨157, 743, 163, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_908 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 908 = p + p' + q + q' := by
  refine ⟨23, 881, 29, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_909 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 909 = p + p' + q + q' := by
  refine ⟨29, 877, 31, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_910 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 910 = p + p' + q + q' := by
  refine ⟨179, 727, 181, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 180 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_911 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 911 = p + p' + q + q' := by
  refine ⟨23, 883, 29, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_912 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 912 = p + p' + q + q' := by
  refine ⟨29, 881, 31, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_913 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 913 = p + p' + q + q' := by
  refine ⟨3, 907, 5, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_914 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 914 = p + p' + q + q' := by
  refine ⟨53, 857, 59, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_915 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 915 = p + p' + q + q' := by
  refine ⟨5, 907, 7, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_916 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 916 = p + p' + q + q' := by
  refine ⟨31, 881, 37, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_917 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 917 = p + p' + q + q' := by
  refine ⟨53, 859, 59, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_918 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 918 = p + p' + q + q' := by
  refine ⟨59, 857, 61, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_919 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 919 = p + p' + q + q' := by
  refine ⟨31, 883, 37, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_920 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 920 = p + p' + q + q' := by
  refine ⟨239, 677, 241, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 240 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_921 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 921 = p + p' + q + q' := by
  refine ⟨11, 907, 13, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_922 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 922 = p + p' + q + q' := by
  refine ⟨61, 857, 67, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_923 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 923 = p + p' + q + q' := by
  refine ⟨173, 743, 179, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 174 ∨ s = 175 ∨ s = 176 ∨ s = 177 ∨ s = 178 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_924 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 924 = p + p' + q + q' := by
  refine ⟨41, 881, 43, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_925 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 925 = p + p' + q + q' := by
  refine ⟨61, 859, 67, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_926 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 926 = p + p' + q + q' := by
  refine ⟨263, 659, 269, 661, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 264 ∨ s = 265 ∨ s = 266 ∨ s = 267 ∨ s = 268 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 660 := by omega
    subst hs
    norm_num
private theorem exists_927 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 927 = p + p' + q + q' := by
  refine ⟨17, 907, 19, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_928 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 928 = p + p' + q + q' := by
  refine ⟨191, 733, 193, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 192 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_929 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 929 = p + p' + q + q' := by
  refine ⟨47, 877, 53, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_930 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 930 = p + p' + q + q' := by
  refine ⟨71, 857, 73, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_931 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 931 = p + p' + q + q' := by
  refine ⟨73, 853, 79, 857, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 854 ∨ s = 855 ∨ s = 856 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_932 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 932 = p + p' + q + q' := by
  refine ⟨47, 881, 53, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_933 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 933 = p + p' + q + q' := by
  refine ⟨71, 859, 73, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_934 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 934 = p + p' + q + q' := by
  refine ⟨73, 857, 79, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_935 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 935 = p + p' + q + q' := by
  refine ⟨23, 907, 29, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_936 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 936 = p + p' + q + q' := by
  refine ⟨107, 827, 109, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_937 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 937 = p + p' + q + q' := by
  refine ⟨73, 859, 79, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_938 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 938 = p + p' + q + q' := by
  refine ⟨53, 881, 59, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_939 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 939 = p + p' + q + q' := by
  refine ⟨29, 907, 31, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_940 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 940 = p + p' + q + q' := by
  refine ⟨257, 677, 263, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 258 ∨ s = 259 ∨ s = 260 ∨ s = 261 ∨ s = 262 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_941 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 941 = p + p' + q + q' := by
  refine ⟨53, 883, 59, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_942 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 942 = p + p' + q + q' := by
  refine ⟨59, 881, 61, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_943 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 943 = p + p' + q + q' := by
  refine ⟨3, 937, 5, 941, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 938 ∨ s = 939 ∨ s = 940 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_944 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 944 = p + p' + q + q' := by
  refine ⟨83, 857, 89, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_945 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 945 = p + p' + q + q' := by
  refine ⟨5, 937, 7, 941, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 938 ∨ s = 939 ∨ s = 940 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_946 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 946 = p + p' + q + q' := by
  refine ⟨61, 881, 67, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_947 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 947 = p + p' + q + q' := by
  refine ⟨83, 859, 89, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_948 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 948 = p + p' + q + q' := by
  refine ⟨137, 809, 139, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_949 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 949 = p + p' + q + q' := by
  refine ⟨61, 883, 67, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_950 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 950 = p + p' + q + q' := by
  refine ⟨5, 941, 7, 947, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 942 ∨ s = 943 ∨ s = 944 ∨ s = 945 ∨ s = 946 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_951 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 951 = p + p' + q + q' := by
  refine ⟨11, 937, 13, 941, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 938 ∨ s = 939 ∨ s = 940 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_952 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 952 = p + p' + q + q' := by
  refine ⟨197, 751, 199, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 198 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_953 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 953 = p + p' + q + q' := by
  refine ⟨7, 941, 11, 947, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 942 ∨ s = 943 ∨ s = 944 ∨ s = 945 ∨ s = 946 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_954 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 954 = p + p' + q + q' := by
  refine ⟨71, 881, 73, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_955 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 955 = p + p' + q + q' := by
  refine ⟨73, 877, 79, 881, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 878 ∨ s = 879 ∨ s = 880 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_956 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 956 = p + p' + q + q' := by
  refine ⟨5, 947, 7, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_957 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 957 = p + p' + q + q' := by
  refine ⟨17, 937, 19, 941, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 938 ∨ s = 939 ∨ s = 940 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_958 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 958 = p + p' + q + q' := by
  refine ⟨73, 881, 79, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_959 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 959 = p + p' + q + q' := by
  refine ⟨7, 947, 11, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_960 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 960 = p + p' + q + q' := by
  refine ⟨101, 857, 103, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_961 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 961 = p + p' + q + q' := by
  refine ⟨73, 883, 79, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_962 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 962 = p + p' + q + q' := by
  refine ⟨11, 947, 13, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_963 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 963 = p + p' + q + q' := by
  refine ⟨79, 881, 83, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_964 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 964 = p + p' + q + q' := by
  refine ⟨151, 809, 157, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 152 ∨ s = 153 ∨ s = 154 ∨ s = 155 ∨ s = 156 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_965 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 965 = p + p' + q + q' := by
  refine ⟨13, 947, 17, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_966 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 966 = p + p' + q + q' := by
  refine ⟨107, 857, 109, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_967 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 967 = p + p' + q + q' := by
  refine ⟨229, 733, 233, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 230 ∨ s = 231 ∨ s = 232 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_968 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 968 = p + p' + q + q' := by
  refine ⟨17, 947, 19, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_969 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 969 = p + p' + q + q' := by
  refine ⟨29, 937, 31, 941, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 938 ∨ s = 939 ∨ s = 940 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_970 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 970 = p + p' + q + q' := by
  refine ⟨23, 941, 29, 947, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 942 ∨ s = 943 ∨ s = 944 ∨ s = 945 ∨ s = 946 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_971 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 971 = p + p' + q + q' := by
  refine ⟨19, 947, 23, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_972 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 972 = p + p' + q + q' := by
  refine ⟨149, 821, 151, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_973 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 973 = p + p' + q + q' := by
  refine ⟨3, 967, 5, 971, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 968 ∨ s = 969 ∨ s = 970 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_974 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 974 = p + p' + q + q' := by
  refine ⟨29, 941, 31, 947, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 942 ∨ s = 943 ∨ s = 944 ∨ s = 945 ∨ s = 946 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_975 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 975 = p + p' + q + q' := by
  refine ⟨5, 967, 7, 971, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 968 ∨ s = 969 ∨ s = 970 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_976 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 976 = p + p' + q + q' := by
  refine ⟨23, 947, 29, 953, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 948 ∨ s = 949 ∨ s = 950 ∨ s = 951 ∨ s = 952 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_977 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 977 = p + p' + q + q' := by
  refine ⟨233, 739, 239, 743, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 234 ∨ s = 235 ∨ s = 236 ∨ s = 237 ∨ s = 238 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 740 ∨ s = 741 ∨ s = 742 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_978 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 978 = p + p' + q + q' := by
  refine ⟨149, 827, 151, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_979 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 979 = p + p' + q + q' := by
  refine ⟨151, 823, 157, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 152 ∨ s = 153 ∨ s = 154 ∨ s = 155 ∨ s = 156 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_980 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 980 = p + p' + q + q' := by
  refine ⟨5, 971, 7, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_981 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 981 = p + p' + q + q' := by
  refine ⟨11, 967, 13, 971, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 968 ∨ s = 969 ∨ s = 970 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_982 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 982 = p + p' + q + q' := by
  refine ⟨151, 827, 157, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 152 ∨ s = 153 ∨ s = 154 ∨ s = 155 ∨ s = 156 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_983 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 983 = p + p' + q + q' := by
  refine ⟨7, 971, 11, 977, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 972 ∨ s = 973 ∨ s = 974 ∨ s = 975 ∨ s = 976 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_984 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 984 = p + p' + q + q' := by
  refine ⟨101, 881, 103, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_985 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 985 = p + p' + q + q' := by
  refine ⟨73, 907, 79, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_986 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 986 = p + p' + q + q' := by
  refine ⟨5, 977, 7, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_987 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 987 = p + p' + q + q' := by
  refine ⟨17, 967, 19, 971, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 968 ∨ s = 969 ∨ s = 970 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_988 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 988 = p + p' + q + q' := by
  refine ⟨157, 827, 163, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_989 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 989 = p + p' + q + q' := by
  refine ⟨7, 977, 11, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_990 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 990 = p + p' + q + q' := by
  refine ⟨107, 881, 109, 883, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 882 := by omega
    subst hs
    norm_num
private theorem exists_991 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 991 = p + p' + q + q' := by
  refine ⟨373, 613, 379, 617, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 374 ∨ s = 375 ∨ s = 376 ∨ s = 377 ∨ s = 378 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 614 ∨ s = 615 ∨ s = 616 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_992 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 992 = p + p' + q + q' := by
  refine ⟨11, 977, 13, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_993 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 993 = p + p' + q + q' := by
  refine ⟨107, 883, 109, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_994 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 994 = p + p' + q + q' := by
  refine ⟨47, 941, 53, 947, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 942 ∨ s = 943 ∨ s = 944 ∨ s = 945 ∨ s = 946 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_995 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 995 = p + p' + q + q' := by
  refine ⟨13, 977, 17, 983, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 978 ∨ s = 979 ∨ s = 980 ∨ s = 981 ∨ s = 982 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_996 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 996 = p + p' + q + q' := by
  refine ⟨137, 857, 139, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_997 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 997 = p + p' + q + q' := by
  refine ⟨61, 929, 67, 937, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 930 ∨ s = 931 ∨ s = 932 ∨ s = 933 ∨ s = 934 ∨ s = 935 ∨ s = 936 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_998 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 998 = p + p' + q + q' := by
  refine ⟨3, 991, 5, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_999 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 999 = p + p' + q + q' := by
  refine ⟨29, 967, 31, 971, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 968 ∨ s = 969 ∨ s = 970 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1000 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1000 = p + p' + q + q' := by
  refine ⟨5, 991, 7, 997, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 992 ∨ s = 993 ∨ s = 994 ∨ s = 995 ∨ s = 996 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_851
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_876
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_901
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_926
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_951
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_976
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000

private theorem of_range (n : ℕ) (hlo : 851 ≤ n) (hN : n ≤ 1000) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n hlo (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  exact block_976_1000 n h976 hN h0

def H1 : Prop := ∀ n : ℕ, 850 < n → n ≤ 1000 → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

def H2 : Prop := ∀ n : ℕ, 1000 < n → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 851 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a389790_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a389790_R1_H2_R1_H2_R1
