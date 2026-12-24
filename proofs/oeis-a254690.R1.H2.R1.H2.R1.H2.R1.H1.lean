import OMAReductions.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1

-- A symmetric prime pair, and a prime pair at distance six bracketing its gap.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ p+q = 2*i ∧ Nat.Prime r ∧ Nat.Prime (r+6) ∧ r < q-p ∧ q-p < r+6

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 610) : Row i := by
  interval_cases i
  · exact ⟨463, 739, 271, by norm_num⟩
  · exact ⟨563, 641, 73, by norm_num⟩
  · exact ⟨599, 607, 5, by norm_num⟩
  · exact ⟨601, 607, 5, by norm_num⟩
  · exact ⟨593, 617, 23, by norm_num⟩
  · exact ⟨599, 613, 11, by norm_num⟩
  · exact ⟨601, 613, 7, by norm_num⟩
  · exact ⟨599, 617, 13, by norm_num⟩
  · exact ⟨601, 617, 11, by norm_num⟩
  · exact ⟨607, 613, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases611 (i : ℕ) (lo : 611 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨569, 653, 83, by norm_num⟩
  · exact ⟨607, 617, 5, by norm_num⟩
  · exact ⟨607, 619, 7, by norm_num⟩
  · exact ⟨587, 641, 53, by norm_num⟩
  · exact ⟨599, 631, 31, by norm_num⟩
  · exact ⟨613, 619, 5, by norm_num⟩
  · exact ⟨593, 641, 47, by norm_num⟩
  · exact ⟨593, 643, 47, by norm_num⟩
  · exact ⟨607, 631, 23, by norm_num⟩
  · exact ⟨599, 641, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨601, 641, 37, by norm_num⟩
  · exact ⟨613, 631, 13, by norm_num⟩
  · exact ⟨599, 647, 47, by norm_num⟩
  · exact ⟨617, 631, 11, by norm_num⟩
  · exact ⟨619, 631, 7, by norm_num⟩
  · exact ⟨599, 653, 53, by norm_num⟩
  · exact ⟨613, 641, 23, by norm_num⟩
  · exact ⟨547, 709, 157, by norm_num⟩
  · exact ⟨617, 641, 23, by norm_num⟩
  · exact ⟨619, 641, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 640) : Row i := by
  interval_cases i
  · exact ⟨619, 643, 23, by norm_num⟩
  · exact ⟨503, 761, 257, by norm_num⟩
  · exact ⟨619, 647, 23, by norm_num⟩
  · exact ⟨607, 661, 53, by norm_num⟩
  · exact ⟨617, 653, 31, by norm_num⟩
  · exact ⟨631, 641, 5, by norm_num⟩
  · exact ⟨631, 643, 7, by norm_num⟩
  · exact ⟨617, 659, 37, by norm_num⟩
  · exact ⟨631, 647, 11, by norm_num⟩
  · exact ⟨619, 661, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases641 (i : ℕ) (lo : 641 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨599, 683, 83, by norm_num⟩
  · exact ⟨631, 653, 17, by norm_num⟩
  · exact ⟨577, 709, 131, by norm_num⟩
  · exact ⟨641, 647, 5, by norm_num⟩
  · exact ⟨631, 659, 23, by norm_num⟩
  · exact ⟨619, 673, 53, by norm_num⟩
  · exact ⟨641, 653, 7, by norm_num⟩
  · exact ⟨643, 653, 5, by norm_num⟩
  · exact ⟨607, 691, 83, by norm_num⟩
  · exact ⟨647, 653, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨643, 659, 11, by norm_num⟩
  · exact ⟨643, 661, 13, by norm_num⟩
  · exact ⟨647, 659, 7, by norm_num⟩
  · exact ⟨647, 661, 11, by norm_num⟩
  · exact ⟨619, 691, 67, by norm_num⟩
  · exact ⟨653, 659, 5, by norm_num⟩
  · exact ⟨653, 661, 5, by norm_num⟩
  · exact ⟨607, 709, 97, by norm_num⟩
  · exact ⟨641, 677, 31, by norm_num⟩
  · exact ⟨647, 673, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 670) : Row i := by
  interval_cases i
  · exact ⟨439, 883, 443, by norm_num⟩
  · exact ⟨641, 683, 37, by norm_num⟩
  · exact ⟨653, 673, 17, by norm_num⟩
  · exact ⟨577, 751, 173, by norm_num⟩
  · exact ⟨653, 677, 23, by norm_num⟩
  · exact ⟨659, 673, 11, by norm_num⟩
  · exact ⟨661, 673, 7, by norm_num⟩
  · exact ⟨659, 677, 13, by norm_num⟩
  · exact ⟨661, 677, 11, by norm_num⟩
  · exact ⟨631, 709, 73, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases671 (i : ℕ) (lo : 671 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨659, 683, 23, by norm_num⟩
  · exact ⟨661, 683, 17, by norm_num⟩
  · exact ⟨619, 727, 103, by norm_num⟩
  · exact ⟨647, 701, 53, by norm_num⟩
  · exact ⟨659, 691, 31, by norm_num⟩
  · exact ⟨643, 709, 61, by norm_num⟩
  · exact ⟨653, 701, 47, by norm_num⟩
  · exact ⟨673, 683, 5, by norm_num⟩
  · exact ⟨601, 757, 151, by norm_num⟩
  · exact ⟨677, 683, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨661, 701, 37, by norm_num⟩
  · exact ⟨673, 691, 13, by norm_num⟩
  · exact ⟨647, 719, 67, by norm_num⟩
  · exact ⟨677, 691, 11, by norm_num⟩
  · exact ⟨661, 709, 47, by norm_num⟩
  · exact ⟨653, 719, 61, by norm_num⟩
  · exact ⟨683, 691, 5, by norm_num⟩
  · exact ⟨607, 769, 157, by norm_num⟩
  · exact ⟨677, 701, 23, by norm_num⟩
  · exact ⟨661, 719, 53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 700) : Row i := by
  interval_cases i
  · exact ⟨673, 709, 31, by norm_num⟩
  · exact ⟨683, 701, 13, by norm_num⟩
  · exact ⟨677, 709, 31, by norm_num⟩
  · exact ⟨661, 727, 61, by norm_num⟩
  · exact ⟨617, 773, 151, by norm_num⟩
  · exact ⟨691, 701, 5, by norm_num⟩
  · exact ⟨661, 733, 67, by norm_num⟩
  · exact ⟨677, 719, 37, by norm_num⟩
  · exact ⟨647, 751, 101, by norm_num⟩
  · exact ⟨691, 709, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases701 (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨683, 719, 31, by norm_num⟩
  · exact ⟨677, 727, 47, by norm_num⟩
  · exact ⟨619, 787, 167, by norm_num⟩
  · exact ⟨587, 821, 233, by norm_num⟩
  · exact ⟨701, 709, 5, by norm_num⟩
  · exact ⟨673, 739, 61, by norm_num⟩
  · exact ⟨653, 761, 103, by norm_num⟩
  · exact ⟨683, 733, 47, by norm_num⟩
  · exact ⟨691, 727, 31, by norm_num⟩
  · exact ⟨701, 719, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨683, 739, 53, by norm_num⟩
  · exact ⟨691, 733, 37, by norm_num⟩
  · exact ⟨617, 809, 191, by norm_num⟩
  · exact ⟨709, 719, 5, by norm_num⟩
  · exact ⟨691, 739, 47, by norm_num⟩
  · exact ⟨419, 1013, 593, by norm_num⟩
  · exact ⟨701, 733, 31, by norm_num⟩
  · exact ⟨709, 727, 13, by norm_num⟩
  · exact ⟨677, 761, 83, by norm_num⟩
  · exact ⟨701, 739, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  · exact ⟨709, 733, 23, by norm_num⟩
  · exact ⟨701, 743, 37, by norm_num⟩
  · exact ⟨719, 727, 5, by norm_num⟩
  · exact ⟨691, 757, 61, by norm_num⟩
  · exact ⟨641, 809, 167, by norm_num⟩
  · exact ⟨719, 733, 11, by norm_num⟩
  · exact ⟨643, 811, 167, by norm_num⟩
  · exact ⟨647, 809, 157, by norm_num⟩
  · exact ⟨719, 739, 17, by norm_num⟩
  · exact ⟨727, 733, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨719, 743, 23, by norm_num⟩
  · exact ⟨677, 787, 107, by norm_num⟩
  · exact ⟨727, 739, 7, by norm_num⟩
  · exact ⟨647, 821, 173, by norm_num⟩
  · exact ⟨727, 743, 11, by norm_num⟩
  · exact ⟨733, 739, 5, by norm_num⟩
  · exact ⟨701, 773, 67, by norm_num⟩
  · exact ⟨733, 743, 5, by norm_num⟩
  · exact ⟨727, 751, 23, by norm_num⟩
  · exact ⟨719, 761, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨709, 773, 61, by norm_num⟩
  · exact ⟨733, 751, 13, by norm_num⟩
  · exact ⟨677, 809, 131, by norm_num⟩
  · exact ⟨727, 761, 31, by norm_num⟩
  · exact ⟨739, 751, 7, by norm_num⟩
  · exact ⟨719, 773, 53, by norm_num⟩
  · exact ⟨743, 751, 5, by norm_num⟩
  · exact ⟨739, 757, 13, by norm_num⟩
  · exact ⟨617, 881, 263, by norm_num⟩
  · exact ⟨743, 757, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases751 (i : ℕ) (lo : 751 ≤ i) (hi : i ≤ 760) : Row i := by
  interval_cases i
  · exact ⟨733, 769, 31, by norm_num⟩
  · exact ⟨743, 761, 13, by norm_num⟩
  · exact ⟨733, 773, 37, by norm_num⟩
  · exact ⟨751, 757, 5, by norm_num⟩
  · exact ⟨701, 809, 103, by norm_num⟩
  · exact ⟨751, 761, 5, by norm_num⟩
  · exact ⟨691, 823, 131, by norm_num⟩
  · exact ⟨719, 797, 73, by norm_num⟩
  · exact ⟨709, 809, 97, by norm_num⟩
  · exact ⟨751, 769, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases761 (i : ℕ) (lo : 761 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨683, 839, 151, by norm_num⟩
  · exact ⟨751, 773, 17, by norm_num⟩
  · exact ⟨757, 769, 7, by norm_num⟩
  · exact ⟨647, 881, 233, by norm_num⟩
  · exact ⟨761, 769, 5, by norm_num⟩
  · exact ⟨463, 1069, 601, by norm_num⟩
  · exact ⟨761, 773, 7, by norm_num⟩
  · exact ⟨739, 797, 53, by norm_num⟩
  · exact ⟨751, 787, 31, by norm_num⟩
  · exact ⟨743, 797, 53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 780) : Row i := by
  interval_cases i
  · exact ⟨733, 809, 73, by norm_num⟩
  · exact ⟨733, 811, 73, by norm_num⟩
  · exact ⟨719, 827, 103, by norm_num⟩
  · exact ⟨761, 787, 23, by norm_num⟩
  · exact ⟨739, 811, 67, by norm_num⟩
  · exact ⟨743, 809, 61, by norm_num⟩
  · exact ⟨757, 797, 37, by norm_num⟩
  · exact ⟨769, 787, 13, by norm_num⟩
  · exact ⟨761, 797, 31, by norm_num⟩
  · exact ⟨773, 787, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases781 (i : ℕ) (lo : 781 ≤ i) (hi : i ≤ 790) : Row i := by
  interval_cases i
  · exact ⟨739, 823, 83, by norm_num⟩
  · exact ⟨743, 821, 73, by norm_num⟩
  · exact ⟨769, 797, 23, by norm_num⟩
  · exact ⟨757, 811, 53, by norm_num⟩
  · exact ⟨773, 797, 23, by norm_num⟩
  · exact ⟨761, 811, 47, by norm_num⟩
  · exact ⟨751, 823, 67, by norm_num⟩
  · exact ⟨647, 929, 277, by norm_num⟩
  · exact ⟨769, 809, 37, by norm_num⟩
  · exact ⟨769, 811, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases791 (i : ℕ) (lo : 791 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨773, 809, 31, by norm_num⟩
  · exact ⟨787, 797, 5, by norm_num⟩
  · exact ⟨757, 829, 67, by norm_num⟩
  · exact ⟨761, 827, 61, by norm_num⟩
  · exact ⟨769, 821, 47, by norm_num⟩
  · exact ⟨769, 823, 53, by norm_num⟩
  · exact ⟨773, 821, 47, by norm_num⟩
  · exact ⟨787, 809, 17, by norm_num⟩
  · exact ⟨787, 811, 23, by norm_num⟩
  · exact ⟨773, 827, 53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases801 (i : ℕ) (lo : 801 ≤ i) (hi : i ≤ 810) : Row i := by
  interval_cases i
  · exact ⟨773, 829, 53, by norm_num⟩
  · exact ⟨751, 853, 97, by norm_num⟩
  · exact ⟨797, 809, 7, by norm_num⟩
  · exact ⟨797, 811, 11, by norm_num⟩
  · exact ⟨787, 823, 31, by norm_num⟩
  · exact ⟨773, 839, 61, by norm_num⟩
  · exact ⟨787, 827, 37, by norm_num⟩
  · exact ⟨787, 829, 37, by norm_num⟩
  · exact ⟨797, 821, 23, by norm_num⟩
  · exact ⟨797, 823, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases811 (i : ℕ) (lo : 811 ≤ i) (hi : i ≤ 820) : Row i := by
  interval_cases i
  · exact ⟨769, 853, 83, by norm_num⟩
  · exact ⟨761, 863, 97, by norm_num⟩
  · exact ⟨797, 829, 31, by norm_num⟩
  · exact ⟨541, 1087, 541, by norm_num⟩
  · exact ⟨809, 821, 7, by norm_num⟩
  · exact ⟨811, 821, 5, by norm_num⟩
  · exact ⟨811, 823, 7, by norm_num⟩
  · exact ⟨809, 827, 13, by norm_num⟩
  · exact ⟨811, 827, 11, by norm_num⟩
  · exact ⟨811, 829, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases821 (i : ℕ) (lo : 821 ≤ i) (hi : i ≤ 830) : Row i := by
  interval_cases i
  · exact ⟨269, 1373, 1103, by norm_num⟩
  · exact ⟨787, 857, 67, by norm_num⟩
  · exact ⟨787, 859, 67, by norm_num⟩
  · exact ⟨821, 827, 5, by norm_num⟩
  · exact ⟨821, 829, 5, by norm_num⟩
  · exact ⟨823, 829, 5, by norm_num⟩
  · exact ⟨773, 881, 103, by norm_num⟩
  · exact ⟨797, 859, 61, by norm_num⟩
  · exact ⟨751, 907, 151, by norm_num⟩
  · exact ⟨821, 839, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases831 (i : ℕ) (lo : 831 ≤ i) (hi : i ≤ 840) : Row i := by
  interval_cases i
  · exact ⟨823, 839, 11, by norm_num⟩
  · exact ⟨811, 853, 37, by norm_num⟩
  · exact ⟨827, 839, 7, by norm_num⟩
  · exact ⟨829, 839, 5, by norm_num⟩
  · exact ⟨811, 859, 47, by norm_num⟩
  · exact ⟨809, 863, 53, by norm_num⟩
  · exact ⟨821, 853, 31, by norm_num⟩
  · exact ⟨757, 919, 157, by norm_num⟩
  · exact ⟨821, 857, 31, by norm_num⟩
  · exact ⟨827, 853, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases841 (i : ℕ) (lo : 841 ≤ i) (hi : i ≤ 850) : Row i := by
  interval_cases i
  · exact ⟨829, 853, 23, by norm_num⟩
  · exact ⟨821, 863, 37, by norm_num⟩
  · exact ⟨829, 857, 23, by norm_num⟩
  · exact ⟨811, 877, 61, by norm_num⟩
  · exact ⟨827, 863, 31, by norm_num⟩
  · exact ⟨839, 853, 11, by norm_num⟩
  · exact ⟨811, 883, 67, by norm_num⟩
  · exact ⟨839, 857, 13, by norm_num⟩
  · exact ⟨839, 859, 17, by norm_num⟩
  · exact ⟨823, 877, 53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases851 (i : ℕ) (lo : 851 ≤ i) (hi : i ≤ 860) : Row i := by
  interval_cases i
  · exact ⟨839, 863, 23, by norm_num⟩
  · exact ⟨827, 877, 47, by norm_num⟩
  · exact ⟨829, 877, 47, by norm_num⟩
  · exact ⟨827, 881, 53, by norm_num⟩
  · exact ⟨829, 881, 47, by norm_num⟩
  · exact ⟨853, 859, 5, by norm_num⟩
  · exact ⟨773, 941, 167, by norm_num⟩
  · exact ⟨853, 863, 5, by norm_num⟩
  · exact ⟨727, 991, 263, by norm_num⟩
  · exact ⟨857, 863, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases861 (i : ℕ) (lo : 861 ≤ i) (hi : i ≤ 870) : Row i := by
  interval_cases i
  · exact ⟨839, 883, 41, by norm_num⟩
  · exact ⟨733, 991, 257, by norm_num⟩
  · exact ⟨839, 887, 47, by norm_num⟩
  · exact ⟨821, 907, 83, by norm_num⟩
  · exact ⟨853, 877, 23, by norm_num⟩
  · exact ⟨569, 1163, 593, by norm_num⟩
  · exact ⟨857, 877, 17, by norm_num⟩
  · exact ⟨859, 877, 13, by norm_num⟩
  · exact ⟨857, 881, 23, by norm_num⟩
  · exact ⟨863, 877, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases871 (i : ℕ) (lo : 871 ≤ i) (hi : i ≤ 880) : Row i := by
  interval_cases i
  · exact ⟨859, 883, 23, by norm_num⟩
  · exact ⟨863, 881, 13, by norm_num⟩
  · exact ⟨863, 883, 17, by norm_num⟩
  · exact ⟨757, 991, 233, by norm_num⟩
  · exact ⟨863, 887, 23, by norm_num⟩
  · exact ⟨823, 929, 101, by norm_num⟩
  · exact ⟨691, 1063, 367, by norm_num⟩
  · exact ⟨827, 929, 97, by norm_num⟩
  · exact ⟨829, 929, 97, by norm_num⟩
  · exact ⟨877, 883, 5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases881 (i : ℕ) (lo : 881 ≤ i) (hi : i ≤ 890) : Row i := by
  interval_cases i
  · exact ⟨743, 1019, 271, by norm_num⟩
  · exact ⟨877, 887, 5, by norm_num⟩
  · exact ⟨859, 907, 47, by norm_num⟩
  · exact ⟨881, 887, 5, by norm_num⟩
  · exact ⟨863, 907, 41, by norm_num⟩
  · exact ⟨853, 919, 61, by norm_num⟩
  · exact ⟨863, 911, 47, by norm_num⟩
  · exact ⟨857, 919, 61, by norm_num⟩
  · exact ⟨811, 967, 151, by norm_num⟩
  · exact ⟨839, 941, 97, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases891 (i : ℕ) (lo : 891 ≤ i) (hi : i ≤ 900) : Row i := by
  interval_cases i
  · exact ⟨863, 919, 53, by norm_num⟩
  · exact ⟨751, 1033, 277, by norm_num⟩
  · exact ⟨857, 929, 67, by norm_num⟩
  · exact ⟨881, 907, 23, by norm_num⟩
  · exact ⟨883, 907, 23, by norm_num⟩
  · exact ⟨863, 929, 61, by norm_num⟩
  · exact ⟨887, 907, 17, by norm_num⟩
  · exact ⟨877, 919, 37, by norm_num⟩
  · exact ⟨887, 911, 23, by norm_num⟩
  · exact ⟨881, 919, 37, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 900) : Row i := by
  by_cases hb601 : i ≤ 610
  · exact cases601 i (by omega) hb601
  by_cases hb611 : i ≤ 620
  · exact cases611 i (by omega) hb611
  by_cases hb621 : i ≤ 630
  · exact cases621 i (by omega) hb621
  by_cases hb631 : i ≤ 640
  · exact cases631 i (by omega) hb631
  by_cases hb641 : i ≤ 650
  · exact cases641 i (by omega) hb641
  by_cases hb651 : i ≤ 660
  · exact cases651 i (by omega) hb651
  by_cases hb661 : i ≤ 670
  · exact cases661 i (by omega) hb661
  by_cases hb671 : i ≤ 680
  · exact cases671 i (by omega) hb671
  by_cases hb681 : i ≤ 690
  · exact cases681 i (by omega) hb681
  by_cases hb691 : i ≤ 700
  · exact cases691 i (by omega) hb691
  by_cases hb701 : i ≤ 710
  · exact cases701 i (by omega) hb701
  by_cases hb711 : i ≤ 720
  · exact cases711 i (by omega) hb711
  by_cases hb721 : i ≤ 730
  · exact cases721 i (by omega) hb721
  by_cases hb731 : i ≤ 740
  · exact cases731 i (by omega) hb731
  by_cases hb741 : i ≤ 750
  · exact cases741 i (by omega) hb741
  by_cases hb751 : i ≤ 760
  · exact cases751 i (by omega) hb751
  by_cases hb761 : i ≤ 770
  · exact cases761 i (by omega) hb761
  by_cases hb771 : i ≤ 780
  · exact cases771 i (by omega) hb771
  by_cases hb781 : i ≤ 790
  · exact cases781 i (by omega) hb781
  by_cases hb791 : i ≤ 800
  · exact cases791 i (by omega) hb791
  by_cases hb801 : i ≤ 810
  · exact cases801 i (by omega) hb801
  by_cases hb811 : i ≤ 820
  · exact cases811 i (by omega) hb811
  by_cases hb821 : i ≤ 830
  · exact cases821 i (by omega) hb821
  by_cases hb831 : i ≤ 840
  · exact cases831 i (by omega) hb831
  by_cases hb841 : i ≤ 850
  · exact cases841 i (by omega) hb841
  by_cases hb851 : i ≤ 860
  · exact cases851 i (by omega) hb851
  by_cases hb861 : i ≤ 870
  · exact cases861 i (by omega) hb861
  by_cases hb871 : i ≤ 880
  · exact cases871 i (by omega) hb871
  by_cases hb881 : i ≤ 890
  · exact cases881 i (by omega) hb881
  exact cases891 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a254690_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
