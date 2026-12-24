import OMAReductions.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1

-- Write i as a twin prime plus a product of two distinct primes.
private abbrev Row (i : ℕ) : Prop :=
  ∃ t p q : ℕ, t.Prime ∧ ((t-2).Prime ∨ (t+2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t+p*q = i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases601 (i : ℕ) (lo : 601 ≤ i) (hi : i ≤ 610) : Row i := by
  interval_cases i
  · exact ⟨347, 2, 127, by norm_num⟩
  · exact ⟨569, 3, 11, by norm_num⟩
  · exact ⟨569, 2, 17, by norm_num⟩
  · exact ⟨571, 3, 11, by norm_num⟩
  · exact ⟨599, 2, 3, by norm_num⟩
  · exact ⟨571, 5, 7, by norm_num⟩
  · exact ⟨601, 2, 3, by norm_num⟩
  · exact ⟨569, 3, 13, by norm_num⟩
  · exact ⟨599, 2, 5, by norm_num⟩
  · exact ⟨571, 3, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases611 (i : ℕ) (lo : 611 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨601, 2, 5, by norm_num⟩
  · exact ⟨347, 5, 53, by norm_num⟩
  · exact ⟨599, 2, 7, by norm_num⟩
  · exact ⟨599, 3, 5, by norm_num⟩
  · exact ⟨601, 2, 7, by norm_num⟩
  · exact ⟨601, 3, 5, by norm_num⟩
  · exact ⟨571, 2, 23, by norm_num⟩
  · exact ⟨523, 5, 19, by norm_num⟩
  · exact ⟨461, 2, 79, by norm_num⟩
  · exact ⟨599, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 630) : Row i := by
  interval_cases i
  · exact ⟨599, 2, 11, by norm_num⟩
  · exact ⟨601, 3, 7, by norm_num⟩
  · exact ⟨617, 2, 3, by norm_num⟩
  · exact ⟨569, 5, 11, by norm_num⟩
  · exact ⟨619, 2, 3, by norm_num⟩
  · exact ⟨569, 3, 19, by norm_num⟩
  · exact ⟨617, 2, 5, by norm_num⟩
  · exact ⟨571, 3, 19, by norm_num⟩
  · exact ⟨619, 2, 5, by norm_num⟩
  · exact ⟨7, 7, 89, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases631 (i : ℕ) (lo : 631 ≤ i) (hi : i ≤ 640) : Row i := by
  interval_cases i
  · exact ⟨617, 2, 7, by norm_num⟩
  · exact ⟨617, 3, 5, by norm_num⟩
  · exact ⟨619, 2, 7, by norm_num⟩
  · exact ⟨619, 3, 5, by norm_num⟩
  · exact ⟨601, 2, 17, by norm_num⟩
  · exact ⟨3, 3, 211, by norm_num⟩
  · exact ⟨599, 2, 19, by norm_num⟩
  · exact ⟨617, 3, 7, by norm_num⟩
  · exact ⟨617, 2, 11, by norm_num⟩
  · exact ⟨619, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases641 (i : ℕ) (lo : 641 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨619, 2, 11, by norm_num⟩
  · exact ⟨347, 5, 59, by norm_num⟩
  · exact ⟨617, 2, 13, by norm_num⟩
  · exact ⟨521, 3, 41, by norm_num⟩
  · exact ⟨619, 2, 13, by norm_num⟩
  · exact ⟨523, 3, 41, by norm_num⟩
  · exact ⟨641, 2, 3, by norm_num⟩
  · exact ⟨463, 5, 37, by norm_num⟩
  · exact ⟨643, 2, 3, by norm_num⟩
  · exact ⟨617, 3, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases651 (i : ℕ) (lo : 651 ≤ i) (hi : i ≤ 660) : Row i := by
  interval_cases i
  · exact ⟨641, 2, 5, by norm_num⟩
  · exact ⟨619, 3, 11, by norm_num⟩
  · exact ⟨643, 2, 5, by norm_num⟩
  · exact ⟨619, 5, 7, by norm_num⟩
  · exact ⟨641, 2, 7, by norm_num⟩
  · exact ⟨641, 3, 5, by norm_num⟩
  · exact ⟨643, 2, 7, by norm_num⟩
  · exact ⟨643, 3, 5, by norm_num⟩
  · exact ⟨601, 2, 29, by norm_num⟩
  · exact ⟨5, 5, 131, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases661 (i : ℕ) (lo : 661 ≤ i) (hi : i ≤ 670) : Row i := by
  interval_cases i
  · exact ⟨599, 2, 31, by norm_num⟩
  · exact ⟨641, 3, 7, by norm_num⟩
  · exact ⟨641, 2, 11, by norm_num⟩
  · exact ⟨643, 3, 7, by norm_num⟩
  · exact ⟨659, 2, 3, by norm_num⟩
  · exact ⟨601, 5, 13, by norm_num⟩
  · exact ⟨661, 2, 3, by norm_num⟩
  · exact ⟨617, 3, 17, by norm_num⟩
  · exact ⟨659, 2, 5, by norm_num⟩
  · exact ⟨619, 3, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases671 (i : ℕ) (lo : 671 ≤ i) (hi : i ≤ 680) : Row i := by
  interval_cases i
  · exact ⟨661, 2, 5, by norm_num⟩
  · exact ⟨3, 3, 223, by norm_num⟩
  · exact ⟨659, 2, 7, by norm_num⟩
  · exact ⟨659, 3, 5, by norm_num⟩
  · exact ⟨661, 2, 7, by norm_num⟩
  · exact ⟨661, 3, 5, by norm_num⟩
  · exact ⟨643, 2, 17, by norm_num⟩
  · exact ⟨643, 5, 7, by norm_num⟩
  · exact ⟨641, 2, 19, by norm_num⟩
  · exact ⟨659, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases681 (i : ℕ) (lo : 681 ≤ i) (hi : i ≤ 690) : Row i := by
  interval_cases i
  · exact ⟨659, 2, 11, by norm_num⟩
  · exact ⟨661, 3, 7, by norm_num⟩
  · exact ⟨661, 2, 11, by norm_num⟩
  · exact ⟨3, 3, 227, by norm_num⟩
  · exact ⟨659, 2, 13, by norm_num⟩
  · exact ⟨617, 3, 23, by norm_num⟩
  · exact ⟨661, 2, 13, by norm_num⟩
  · exact ⟨619, 3, 23, by norm_num⟩
  · exact ⟨643, 2, 23, by norm_num⟩
  · exact ⟨3, 3, 229, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases691 (i : ℕ) (lo : 691 ≤ i) (hi : i ≤ 700) : Row i := by
  interval_cases i
  · exact ⟨617, 2, 37, by norm_num⟩
  · exact ⟨659, 3, 11, by norm_num⟩
  · exact ⟨659, 2, 17, by norm_num⟩
  · exact ⟨661, 3, 11, by norm_num⟩
  · exact ⟨661, 2, 17, by norm_num⟩
  · exact ⟨661, 5, 7, by norm_num⟩
  · exact ⟨659, 2, 19, by norm_num⟩
  · exact ⟨659, 3, 13, by norm_num⟩
  · exact ⟨661, 2, 19, by norm_num⟩
  · exact ⟨661, 3, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases701 (i : ℕ) (lo : 701 ≤ i) (hi : i ≤ 710) : Row i := by
  interval_cases i
  · exact ⟨643, 2, 29, by norm_num⟩
  · exact ⟨3, 3, 233, by norm_num⟩
  · exact ⟨641, 2, 31, by norm_num⟩
  · exact ⟨617, 3, 29, by norm_num⟩
  · exact ⟨659, 2, 23, by norm_num⟩
  · exact ⟨619, 3, 29, by norm_num⟩
  · exact ⟨661, 2, 23, by norm_num⟩
  · exact ⟨643, 5, 13, by norm_num⟩
  · exact ⟨431, 2, 139, by norm_num⟩
  · exact ⟨659, 3, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases711 (i : ℕ) (lo : 711 ≤ i) (hi : i ≤ 720) : Row i := by
  interval_cases i
  · exact ⟨617, 2, 47, by norm_num⟩
  · exact ⟨661, 3, 17, by norm_num⟩
  · exact ⟨619, 2, 47, by norm_num⟩
  · exact ⟨659, 5, 11, by norm_num⟩
  · exact ⟨641, 2, 37, by norm_num⟩
  · exact ⟨659, 3, 19, by norm_num⟩
  · exact ⟨659, 2, 29, by norm_num⟩
  · exact ⟨661, 3, 19, by norm_num⟩
  · exact ⟨661, 2, 29, by norm_num⟩
  · exact ⟨3, 3, 239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases721 (i : ℕ) (lo : 721 ≤ i) (hi : i ≤ 730) : Row i := by
  interval_cases i
  · exact ⟨659, 2, 31, by norm_num⟩
  · exact ⟨599, 3, 41, by norm_num⟩
  · exact ⟨661, 2, 31, by norm_num⟩
  · exact ⟨601, 3, 41, by norm_num⟩
  · exact ⟨643, 2, 41, by norm_num⟩
  · exact ⟨3, 3, 241, by norm_num⟩
  · exact ⟨641, 2, 43, by norm_num⟩
  · exact ⟨659, 3, 23, by norm_num⟩
  · exact ⟨643, 2, 43, by norm_num⟩
  · exact ⟨661, 3, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases731 (i : ℕ) (lo : 731 ≤ i) (hi : i ≤ 740) : Row i := by
  interval_cases i
  · exact ⟨433, 2, 149, by norm_num⟩
  · exact ⟨617, 5, 23, by norm_num⟩
  · exact ⟨659, 2, 37, by norm_num⟩
  · exact ⟨641, 3, 31, by norm_num⟩
  · exact ⟨661, 2, 37, by norm_num⟩
  · exact ⟨643, 3, 31, by norm_num⟩
  · exact ⟨643, 2, 47, by norm_num⟩
  · exact ⟨643, 5, 19, by norm_num⟩
  · exact ⟨617, 2, 61, by norm_num⟩
  · exact ⟨617, 3, 41, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases741 (i : ℕ) (lo : 741 ≤ i) (hi : i ≤ 750) : Row i := by
  interval_cases i
  · exact ⟨659, 2, 41, by norm_num⟩
  · exact ⟨619, 3, 41, by norm_num⟩
  · exact ⟨661, 2, 41, by norm_num⟩
  · exact ⟨659, 5, 17, by norm_num⟩
  · exact ⟨659, 2, 43, by norm_num⟩
  · exact ⟨659, 3, 29, by norm_num⟩
  · exact ⟨661, 2, 43, by norm_num⟩
  · exact ⟨661, 3, 29, by norm_num⟩
  · exact ⟨643, 2, 53, by norm_num⟩
  · exact ⟨5, 5, 149, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases751 (i : ℕ) (lo : 751 ≤ i) (hi : i ≤ 760) : Row i := by
  interval_cases i
  · exact ⟨617, 2, 67, by norm_num⟩
  · exact ⟨659, 3, 31, by norm_num⟩
  · exact ⟨659, 2, 47, by norm_num⟩
  · exact ⟨661, 3, 31, by norm_num⟩
  · exact ⟨661, 2, 47, by norm_num⟩
  · exact ⟨3, 3, 251, by norm_num⟩
  · exact ⟨599, 2, 79, by norm_num⟩
  · exact ⟨617, 3, 47, by norm_num⟩
  · exact ⟨641, 2, 59, by norm_num⟩
  · exact ⟨619, 3, 47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases761 (i : ℕ) (lo : 761 ≤ i) (hi : i ≤ 770) : Row i := by
  interval_cases i
  · exact ⟨643, 2, 59, by norm_num⟩
  · exact ⟨617, 5, 29, by norm_num⟩
  · exact ⟨641, 2, 61, by norm_num⟩
  · exact ⟨641, 3, 41, by norm_num⟩
  · exact ⟨659, 2, 53, by norm_num⟩
  · exact ⟨643, 3, 41, by norm_num⟩
  · exact ⟨661, 2, 53, by norm_num⟩
  · exact ⟨463, 5, 61, by norm_num⟩
  · exact ⟨347, 2, 211, by norm_num⟩
  · exact ⟨659, 3, 37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases771 (i : ℕ) (lo : 771 ≤ i) (hi : i ≤ 780) : Row i := by
  interval_cases i
  · exact ⟨569, 2, 101, by norm_num⟩
  · exact ⟨661, 3, 37, by norm_num⟩
  · exact ⟨571, 2, 101, by norm_num⟩
  · exact ⟨3, 3, 257, by norm_num⟩
  · exact ⟨641, 2, 67, by norm_num⟩
  · exact ⟨617, 3, 53, by norm_num⟩
  · exact ⟨659, 2, 59, by norm_num⟩
  · exact ⟨619, 3, 53, by norm_num⟩
  · exact ⟨661, 2, 59, by norm_num⟩
  · exact ⟨661, 7, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases781 (i : ℕ) (lo : 781 ≤ i) (hi : i ≤ 790) : Row i := by
  interval_cases i
  · exact ⟨659, 2, 61, by norm_num⟩
  · exact ⟨659, 3, 41, by norm_num⟩
  · exact ⟨661, 2, 61, by norm_num⟩
  · exact ⟨661, 3, 41, by norm_num⟩
  · exact ⟨643, 2, 71, by norm_num⟩
  · exact ⟨641, 5, 29, by norm_num⟩
  · exact ⟨641, 2, 73, by norm_num⟩
  · exact ⟨659, 3, 43, by norm_num⟩
  · exact ⟨643, 2, 73, by norm_num⟩
  · exact ⟨661, 3, 43, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases791 (i : ℕ) (lo : 791 ≤ i) (hi : i ≤ 800) : Row i := by
  interval_cases i
  · exact ⟨433, 2, 179, by norm_num⟩
  · exact ⟨3, 3, 263, by norm_num⟩
  · exact ⟨659, 2, 67, by norm_num⟩
  · exact ⟨617, 3, 59, by norm_num⟩
  · exact ⟨661, 2, 67, by norm_num⟩
  · exact ⟨619, 3, 59, by norm_num⟩
  · exact ⟨619, 2, 89, by norm_num⟩
  · exact ⟨643, 5, 31, by norm_num⟩
  · exact ⟨641, 2, 79, by norm_num⟩
  · exact ⟨659, 3, 47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases801 (i : ℕ) (lo : 801 ≤ i) (hi : i ≤ 810) : Row i := by
  interval_cases i
  · exact ⟨659, 2, 71, by norm_num⟩
  · exact ⟨661, 3, 47, by norm_num⟩
  · exact ⟨661, 2, 71, by norm_num⟩
  · exact ⟨659, 5, 29, by norm_num⟩
  · exact ⟨659, 2, 73, by norm_num⟩
  · exact ⟨569, 3, 79, by norm_num⟩
  · exact ⟨661, 2, 73, by norm_num⟩
  · exact ⟨571, 3, 79, by norm_num⟩
  · exact ⟨643, 2, 83, by norm_num⟩
  · exact ⟨3, 3, 269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases811 (i : ℕ) (lo : 811 ≤ i) (hi : i ≤ 820) : Row i := by
  interval_cases i
  · exact ⟨617, 2, 97, by norm_num⟩
  · exact ⟨599, 3, 71, by norm_num⟩
  · exact ⟨619, 2, 97, by norm_num⟩
  · exact ⟨601, 3, 71, by norm_num⟩
  · exact ⟨809, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 271, by norm_num⟩
  · exact ⟨811, 2, 3, by norm_num⟩
  · exact ⟨659, 3, 53, by norm_num⟩
  · exact ⟨809, 2, 5, by norm_num⟩
  · exact ⟨661, 3, 53, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases821 (i : ℕ) (lo : 821 ≤ i) (hi : i ≤ 830) : Row i := by
  interval_cases i
  · exact ⟨811, 2, 5, by norm_num⟩
  · exact ⟨617, 5, 41, by norm_num⟩
  · exact ⟨809, 2, 7, by norm_num⟩
  · exact ⟨809, 3, 5, by norm_num⟩
  · exact ⟨811, 2, 7, by norm_num⟩
  · exact ⟨811, 3, 5, by norm_num⟩
  · exact ⟨821, 2, 3, by norm_num⟩
  · exact ⟨643, 5, 37, by norm_num⟩
  · exact ⟨823, 2, 3, by norm_num⟩
  · exact ⟨809, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases831 (i : ℕ) (lo : 831 ≤ i) (hi : i ≤ 840) : Row i := by
  interval_cases i
  · exact ⟨821, 2, 5, by norm_num⟩
  · exact ⟨811, 3, 7, by norm_num⟩
  · exact ⟨827, 2, 3, by norm_num⟩
  · exact ⟨3, 3, 277, by norm_num⟩
  · exact ⟨829, 2, 3, by norm_num⟩
  · exact ⟨821, 3, 5, by norm_num⟩
  · exact ⟨827, 2, 5, by norm_num⟩
  · exact ⟨823, 3, 5, by norm_num⟩
  · exact ⟨829, 2, 5, by norm_num⟩
  · exact ⟨5, 5, 167, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases841 (i : ℕ) (lo : 841 ≤ i) (hi : i ≤ 850) : Row i := by
  interval_cases i
  · exact ⟨827, 2, 7, by norm_num⟩
  · exact ⟨827, 3, 5, by norm_num⟩
  · exact ⟨829, 2, 7, by norm_num⟩
  · exact ⟨829, 3, 5, by norm_num⟩
  · exact ⟨823, 2, 11, by norm_num⟩
  · exact ⟨3, 3, 281, by norm_num⟩
  · exact ⟨821, 2, 13, by norm_num⟩
  · exact ⟨827, 3, 7, by norm_num⟩
  · exact ⟨827, 2, 11, by norm_num⟩
  · exact ⟨829, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases851 (i : ℕ) (lo : 851 ≤ i) (hi : i ≤ 860) : Row i := by
  interval_cases i
  · exact ⟨829, 2, 11, by norm_num⟩
  · exact ⟨3, 3, 283, by norm_num⟩
  · exact ⟨827, 2, 13, by norm_num⟩
  · exact ⟨821, 3, 11, by norm_num⟩
  · exact ⟨829, 2, 13, by norm_num⟩
  · exact ⟨823, 3, 11, by norm_num⟩
  · exact ⟨823, 2, 17, by norm_num⟩
  · exact ⟨823, 5, 7, by norm_num⟩
  · exact ⟨821, 2, 19, by norm_num⟩
  · exact ⟨827, 3, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases861 (i : ℕ) (lo : 861 ≤ i) (hi : i ≤ 870) : Row i := by
  interval_cases i
  · exact ⟨827, 2, 17, by norm_num⟩
  · exact ⟨829, 3, 11, by norm_num⟩
  · exact ⟨857, 2, 3, by norm_num⟩
  · exact ⟨829, 5, 7, by norm_num⟩
  · exact ⟨859, 2, 3, by norm_num⟩
  · exact ⟨827, 3, 13, by norm_num⟩
  · exact ⟨857, 2, 5, by norm_num⟩
  · exact ⟨829, 3, 13, by norm_num⟩
  · exact ⟨859, 2, 5, by norm_num⟩
  · exact ⟨5, 5, 173, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases871 (i : ℕ) (lo : 871 ≤ i) (hi : i ≤ 880) : Row i := by
  interval_cases i
  · exact ⟨857, 2, 7, by norm_num⟩
  · exact ⟨857, 3, 5, by norm_num⟩
  · exact ⟨859, 2, 7, by norm_num⟩
  · exact ⟨859, 3, 5, by norm_num⟩
  · exact ⟨829, 2, 23, by norm_num⟩
  · exact ⟨821, 5, 11, by norm_num⟩
  · exact ⟨659, 2, 109, by norm_num⟩
  · exact ⟨857, 3, 7, by norm_num⟩
  · exact ⟨857, 2, 11, by norm_num⟩
  · exact ⟨859, 3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases881 (i : ℕ) (lo : 881 ≤ i) (hi : i ≤ 890) : Row i := by
  interval_cases i
  · exact ⟨859, 2, 11, by norm_num⟩
  · exact ⟨3, 3, 293, by norm_num⟩
  · exact ⟨857, 2, 13, by norm_num⟩
  · exact ⟨827, 3, 19, by norm_num⟩
  · exact ⟨859, 2, 13, by norm_num⟩
  · exact ⟨829, 3, 19, by norm_num⟩
  · exact ⟨881, 2, 3, by norm_num⟩
  · exact ⟨823, 5, 13, by norm_num⟩
  · exact ⟨883, 2, 3, by norm_num⟩
  · exact ⟨857, 3, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases891 (i : ℕ) (lo : 891 ≤ i) (hi : i ≤ 900) : Row i := by
  interval_cases i
  · exact ⟨881, 2, 5, by norm_num⟩
  · exact ⟨859, 3, 11, by norm_num⟩
  · exact ⟨883, 2, 5, by norm_num⟩
  · exact ⟨859, 5, 7, by norm_num⟩
  · exact ⟨881, 2, 7, by norm_num⟩
  · exact ⟨881, 3, 5, by norm_num⟩
  · exact ⟨883, 2, 7, by norm_num⟩
  · exact ⟨883, 3, 5, by norm_num⟩
  · exact ⟨601, 2, 149, by norm_num⟩
  · exact ⟨5, 5, 179, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
