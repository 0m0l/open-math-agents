import OMAReductions.R_oeis_a249112_R2_H2_R1_H4_R1_H2_R1

-- The two witnesses are the first distinct triangular increments that work.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧ (i + a * (a+1) / 2).Prime ∧ (i + b * (b+1) / 2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17651 (i : ℕ) (lo : 17651 ≤ i) (hi : i ≤ 17665) : Row i := by
  interval_cases i
  · exact ⟨3, 12, by norm_num⟩
  · exact ⟨10, 25, by norm_num⟩
  · exact ⟨3, 7, by norm_num⟩
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨7, 16, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨24, 35, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨4, 12, by norm_num⟩
  · exact ⟨6, 21, by norm_num⟩
  · exact ⟨19, 40, by norm_num⟩
  · exact ⟨6, 9, by norm_num⟩
  · exact ⟨3, 11, by norm_num⟩
  · exact ⟨25, 37, by norm_num⟩
  · exact ⟨27, 47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17666 (i : ℕ) (lo : 17666 ≤ i) (hi : i ≤ 17680) : Row i := by
  interval_cases i
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨55, 76, by norm_num⟩
  · exact ⟨1, 5, by norm_num⟩
  · exact ⟨12, 15, by norm_num⟩
  · exact ⟨13, 22, by norm_num⟩
  · exact ⟨4, 8, by norm_num⟩
  · exact ⟨21, 33, by norm_num⟩
  · exact ⟨4, 19, by norm_num⟩
  · exact ⟨10, 17, by norm_num⟩
  · exact ⟨3, 36, by norm_num⟩
  · exact ⟨22, 37, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨2, 14, by norm_num⟩
  · exact ⟨7, 55, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17681 (i : ℕ) (lo : 17681 ≤ i) (hi : i ≤ 17695) : Row i := by
  interval_cases i
  · exact ⟨11, 20, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨11, 12, by norm_num⟩
  · exact ⟨9, 14, by norm_num⟩
  · exact ⟨7, 31, by norm_num⟩
  · exact ⟨6, 14, by norm_num⟩
  · exact ⟨15, 24, by norm_num⟩
  · exact ⟨25, 49, by norm_num⟩
  · exact ⟨24, 32, by norm_num⟩
  · exact ⟨21, 26, by norm_num⟩
  · exact ⟨16, 19, by norm_num⟩
  · exact ⟨5, 6, by norm_num⟩
  · exact ⟨8, 20, by norm_num⟩
  · exact ⟨10, 34, by norm_num⟩
  · exact ⟨11, 23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17696 (i : ℕ) (lo : 17696 ≤ i) (hi : i ≤ 17710) : Row i := by
  interval_cases i
  · exact ⟨26, 29, by norm_num⟩
  · exact ⟨4, 40, by norm_num⟩
  · exact ⟨5, 13, by norm_num⟩
  · exact ⟨20, 27, by norm_num⟩
  · exact ⟨13, 97, by norm_num⟩
  · exact ⟨3, 7, by norm_num⟩
  · exact ⟨9, 14, by norm_num⟩
  · exact ⟨4, 16, by norm_num⟩
  · exact ⟨2, 9, by norm_num⟩
  · exact ⟨12, 23, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨3, 15, by norm_num⟩
  · exact ⟨6, 21, by norm_num⟩
  · exact ⟨7, 52, by norm_num⟩
  · exact ⟨2, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17711 (i : ℕ) (lo : 17711 ≤ i) (hi : i ≤ 17725) : Row i := by
  interval_cases i
  · exact ⟨8, 12, by norm_num⟩
  · exact ⟨1, 34, by norm_num⟩
  · exact ⟨8, 12, by norm_num⟩
  · exact ⟨5, 29, by norm_num⟩
  · exact ⟨16, 28, by norm_num⟩
  · exact ⟨6, 9, by norm_num⟩
  · exact ⟨11, 15, by norm_num⟩
  · exact ⟨22, 25, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨18, 38, by norm_num⟩
  · exact ⟨7, 19, by norm_num⟩
  · exact ⟨5, 14, by norm_num⟩
  · exact ⟨3, 11, by norm_num⟩
  · exact ⟨22, 25, by norm_num⟩
  · exact ⟨8, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17726 (i : ℕ) (lo : 17726 ≤ i) (hi : i ≤ 17740) : Row i := by
  interval_cases i
  · exact ⟨2, 6, by norm_num⟩
  · exact ⟨4, 16, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨12, 20, by norm_num⟩
  · exact ⟨37, 58, by norm_num⟩
  · exact ⟨3, 15, by norm_num⟩
  · exact ⟨5, 14, by norm_num⟩
  · exact ⟨7, 19, by norm_num⟩
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨36, 48, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨4, 23, by norm_num⟩
  · exact ⟨9, 17, by norm_num⟩
  · exact ⟨4, 19, by norm_num⟩
  · exact ⟨6, 18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17741 (i : ℕ) (lo : 17741 ≤ i) (hi : i ≤ 17755) : Row i := by
  interval_cases i
  · exact ⟨3, 11, by norm_num⟩
  · exact ⟨73, 85, by norm_num⟩
  · exact ⟨3, 15, by norm_num⟩
  · exact ⟨2, 9, by norm_num⟩
  · exact ⟨16, 43, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨8, 20, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨12, 19, by norm_num⟩
  · exact ⟨17, 18, by norm_num⟩
  · exact ⟨4, 67, by norm_num⟩
  · exact ⟨10, 18, by norm_num⟩
  · exact ⟨8, 27, by norm_num⟩
  · exact ⟨37, 49, by norm_num⟩
  · exact ⟨3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17756 (i : ℕ) (lo : 17756 ≤ i) (hi : i ≤ 17770) : Row i := by
  interval_cases i
  · exact ⟨17, 21, by norm_num⟩
  · exact ⟨31, 88, by norm_num⟩
  · exact ⟨2, 14, by norm_num⟩
  · exact ⟨12, 24, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨7, 11, by norm_num⟩
  · exact ⟨6, 9, by norm_num⟩
  · exact ⟨7, 28, by norm_num⟩
  · exact ⟨25, 29, by norm_num⟩
  · exact ⟨23, 27, by norm_num⟩
  · exact ⟨58, 82, by norm_num⟩
  · exact ⟨16, 19, by norm_num⟩
  · exact ⟨5, 6, by norm_num⟩
  · exact ⟨19, 55, by norm_num⟩
  · exact ⟨6, 17, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17771 (i : ℕ) (lo : 17771 ≤ i) (hi : i ≤ 17785) : Row i := by
  interval_cases i
  · exact ⟨8, 11, by norm_num⟩
  · exact ⟨10, 13, by norm_num⟩
  · exact ⟨4, 11, by norm_num⟩
  · exact ⟨5, 54, by norm_num⟩
  · exact ⟨16, 28, by norm_num⟩
  · exact ⟨5, 14, by norm_num⟩
  · exact ⟨3, 20, by norm_num⟩
  · exact ⟨37, 46, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨2, 26, by norm_num⟩
  · exact ⟨4, 19, by norm_num⟩
  · exact ⟨1, 9, by norm_num⟩
  · exact ⟨3, 15, by norm_num⟩
  · exact ⟨10, 34, by norm_num⟩
  · exact ⟨3, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17786 (i : ℕ) (lo : 17786 ≤ i) (hi : i ≤ 17800) : Row i := by
  interval_cases i
  · exact ⟨2, 6, by norm_num⟩
  · exact ⟨16, 19, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨15, 24, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨8, 15, by norm_num⟩
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨16, 28, by norm_num⟩
  · exact ⟨9, 22, by norm_num⟩
  · exact ⟨36, 51, by norm_num⟩
  · exact ⟨10, 22, by norm_num⟩
  · exact ⟨4, 11, by norm_num⟩
  · exact ⟨14, 26, by norm_num⟩
  · exact ⟨7, 19, by norm_num⟩
  · exact ⟨13, 18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17801 (i : ℕ) (lo : 17801 ≤ i) (hi : i ≤ 17815) : Row i := by
  interval_cases i
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨25, 34, by norm_num⟩
  · exact ⟨8, 12, by norm_num⟩
  · exact ⟨2, 14, by norm_num⟩
  · exact ⟨28, 31, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨39, 44, by norm_num⟩
  · exact ⟨10, 22, by norm_num⟩
  · exact ⟨7, 15, by norm_num⟩
  · exact ⟨18, 21, by norm_num⟩
  · exact ⟨7, 28, by norm_num⟩
  · exact ⟨5, 13, by norm_num⟩
  · exact ⟨12, 23, by norm_num⟩
  · exact ⟨37, 94, by norm_num⟩
  · exact ⟨8, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17816 (i : ℕ) (lo : 17816 ≤ i) (hi : i ≤ 17830) : Row i := by
  interval_cases i
  · exact ⟨6, 14, by norm_num⟩
  · exact ⟨4, 28, by norm_num⟩
  · exact ⟨6, 9, by norm_num⟩
  · exact ⟨15, 24, by norm_num⟩
  · exact ⟨13, 37, by norm_num⟩
  · exact ⟨3, 16, by norm_num⟩
  · exact ⟨5, 29, by norm_num⟩
  · exact ⟨7, 16, by norm_num⟩
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨11, 12, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨4, 8, by norm_num⟩
  · exact ⟨17, 21, by norm_num⟩
  · exact ⟨4, 52, by norm_num⟩
  · exact ⟨6, 13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17831 (i : ℕ) (lo : 17831 ≤ i) (hi : i ≤ 17845) : Row i := by
  interval_cases i
  · exact ⟨3, 12, by norm_num⟩
  · exact ⟨13, 34, by norm_num⟩
  · exact ⟨3, 12, by norm_num⟩
  · exact ⟨2, 14, by norm_num⟩
  · exact ⟨7, 16, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨11, 15, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨15, 20, by norm_num⟩
  · exact ⟨26, 33, by norm_num⟩
  · exact ⟨4, 16, by norm_num⟩
  · exact ⟨6, 18, by norm_num⟩
  · exact ⟨11, 12, by norm_num⟩
  · exact ⟨22, 25, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17846 (i : ℕ) (lo : 17846 ≤ i) (hi : i ≤ 17860) : Row i := by
  interval_cases i
  · exact ⟨9, 21, by norm_num⟩
  · exact ⟨28, 43, by norm_num⟩
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨20, 24, by norm_num⟩
  · exact ⟨1, 37, by norm_num⟩
  · exact ⟨12, 15, by norm_num⟩
  · exact ⟨14, 29, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨10, 14, by norm_num⟩
  · exact ⟨8, 11, by norm_num⟩
  · exact ⟨10, 25, by norm_num⟩
  · exact ⟨3, 11, by norm_num⟩
  · exact ⟨9, 21, by norm_num⟩
  · exact ⟨19, 40, by norm_num⟩
  · exact ⟨2, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17861 (i : ℕ) (lo : 17861 ≤ i) (hi : i ≤ 17875) : Row i := by
  interval_cases i
  · exact ⟨12, 15, by norm_num⟩
  · exact ⟨1, 34, by norm_num⟩
  · exact ⟨7, 11, by norm_num⟩
  · exact ⟨9, 30, by norm_num⟩
  · exact ⟨67, 91, by norm_num⟩
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨8, 15, by norm_num⟩
  · exact ⟨10, 13, by norm_num⟩
  · exact ⟨15, 19, by norm_num⟩
  · exact ⟨6, 18, by norm_num⟩
  · exact ⟨4, 19, by norm_num⟩
  · exact ⟨14, 18, by norm_num⟩
  · exact ⟨8, 11, by norm_num⟩
  · exact ⟨10, 22, by norm_num⟩
  · exact ⟨3, 7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17876 (i : ℕ) (lo : 17876 ≤ i) (hi : i ≤ 17890) : Row i := by
  interval_cases i
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨16, 55, by norm_num⟩
  · exact ⟨2, 9, by norm_num⟩
  · exact ⟨12, 20, by norm_num⟩
  · exact ⟨1, 13, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨6, 14, by norm_num⟩
  · exact ⟨7, 28, by norm_num⟩
  · exact ⟨9, 10, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨13, 25, by norm_num⟩
  · exact ⟨8, 19, by norm_num⟩
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨52, 55, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17891 (i : ℕ) (lo : 17891 ≤ i) (hi : i ≤ 17905) : Row i := by
  interval_cases i
  · exact ⟨11, 24, by norm_num⟩
  · exact ⟨25, 46, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨7, 28, by norm_num⟩
  · exact ⟨5, 13, by norm_num⟩
  · exact ⟨3, 48, by norm_num⟩
  · exact ⟨13, 25, by norm_num⟩
  · exact ⟨4, 12, by norm_num⟩
  · exact ⟨2, 6, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨10, 25, by norm_num⟩
  · exact ⟨3, 11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17906 (i : ℕ) (lo : 17906 ≤ i) (hi : i ≤ 17920) : Row i := by
  interval_cases i
  · exact ⟨2, 5, by norm_num⟩
  · exact ⟨16, 19, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩
  · exact ⟨12, 20, by norm_num⟩
  · exact ⟨1, 61, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨9, 21, by norm_num⟩
  · exact ⟨4, 16, by norm_num⟩
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨3, 11, by norm_num⟩
  · exact ⟨10, 22, by norm_num⟩
  · exact ⟨3, 20, by norm_num⟩
  · exact ⟨2, 6, by norm_num⟩
  · exact ⟨4, 112, by norm_num⟩
  · exact ⟨1, 2, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17921 (i : ℕ) (lo : 17921 ≤ i) (hi : i ≤ 17935) : Row i := by
  interval_cases i
  · exact ⟨8, 11, by norm_num⟩
  · exact ⟨1, 10, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨5, 17, by norm_num⟩
  · exact ⟨16, 88, by norm_num⟩
  · exact ⟨2, 9, by norm_num⟩
  · exact ⟨15, 36, by norm_num⟩
  · exact ⟨1, 22, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨38, 57, by norm_num⟩
  · exact ⟨7, 19, by norm_num⟩
  · exact ⟨9, 10, by norm_num⟩
  · exact ⟨3, 20, by norm_num⟩
  · exact ⟨10, 37, by norm_num⟩
  · exact ⟨8, 12, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases17936 (i : ℕ) (lo : 17936 ≤ i) (hi : i ≤ 17950) : Row i := by
  interval_cases i
  · exact ⟨2, 6, by norm_num⟩
  · exact ⟨19, 31, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨15, 20, by norm_num⟩
  · exact ⟨73, 121, by norm_num⟩
  · exact ⟨8, 15, by norm_num⟩
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨7, 19, by norm_num⟩
  · exact ⟨5, 9, by norm_num⟩
  · exact ⟨8, 47, by norm_num⟩
  · exact ⟨22, 34, by norm_num⟩
  · exact ⟨4, 11, by norm_num⟩
  · exact ⟨18, 30, by norm_num⟩
  · exact ⟨4, 7, by norm_num⟩
  · exact ⟨6, 13, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 17651 ≤ i) (hi : i ≤ 17950) : Row i := by
  by_cases hb17651 : i ≤ 17665
  · exact cases17651 i (by omega) hb17651
  by_cases hb17666 : i ≤ 17680
  · exact cases17666 i (by omega) hb17666
  by_cases hb17681 : i ≤ 17695
  · exact cases17681 i (by omega) hb17681
  by_cases hb17696 : i ≤ 17710
  · exact cases17696 i (by omega) hb17696
  by_cases hb17711 : i ≤ 17725
  · exact cases17711 i (by omega) hb17711
  by_cases hb17726 : i ≤ 17740
  · exact cases17726 i (by omega) hb17726
  by_cases hb17741 : i ≤ 17755
  · exact cases17741 i (by omega) hb17741
  by_cases hb17756 : i ≤ 17770
  · exact cases17756 i (by omega) hb17756
  by_cases hb17771 : i ≤ 17785
  · exact cases17771 i (by omega) hb17771
  by_cases hb17786 : i ≤ 17800
  · exact cases17786 i (by omega) hb17786
  by_cases hb17801 : i ≤ 17815
  · exact cases17801 i (by omega) hb17801
  by_cases hb17816 : i ≤ 17830
  · exact cases17816 i (by omega) hb17816
  by_cases hb17831 : i ≤ 17845
  · exact cases17831 i (by omega) hb17831
  by_cases hb17846 : i ≤ 17860
  · exact cases17846 i (by omega) hb17846
  by_cases hb17861 : i ≤ 17875
  · exact cases17861 i (by omega) hb17861
  by_cases hb17876 : i ≤ 17890
  · exact cases17876 i (by omega) hb17876
  by_cases hb17891 : i ≤ 17905
  · exact cases17891 i (by omega) hb17891
  by_cases hb17906 : i ≤ 17920
  · exact cases17906 i (by omega) hb17906
  by_cases hb17921 : i ≤ 17935
  · exact cases17921 i (by omega) hb17921
  exact cases17936 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a249112_R2_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
