import OMAReductions.R_oeis_a204065_R1_H2_R1_H2_R1_H2_R1

-- The prime-producing offsets in this interval are at most 141.
private abbrev Row (i : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ 141 ∧ (i+k).Prime ∧ (i+k^2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3451 (i : ℕ) (lo : 3451 ≤ i) (hi : i ≤ 3460) : Row i := by
  interval_cases i
  · exact ⟨40, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3461 (i : ℕ) (lo : 3461 ≤ i) (hi : i ≤ 3470) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨63, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨21, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3471 (i : ℕ) (lo : 3471 ≤ i) (hi : i ≤ 3480) : Row i := by
  interval_cases i
  · exact ⟨56, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3481 (i : ℕ) (lo : 3481 ≤ i) (hi : i ≤ 3490) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨72, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨39, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3491 (i : ℕ) (lo : 3491 ≤ i) (hi : i ≤ 3500) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨27, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3501 (i : ℕ) (lo : 3501 ≤ i) (hi : i ≤ 3510) : Row i := by
  interval_cases i
  · exact ⟨26, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3511 (i : ℕ) (lo : 3511 ≤ i) (hi : i ≤ 3520) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨39, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3521 (i : ℕ) (lo : 3521 ≤ i) (hi : i ≤ 3530) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3531 (i : ℕ) (lo : 3531 ≤ i) (hi : i ≤ 3540) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨141, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3541 (i : ℕ) (lo : 3541 ≤ i) (hi : i ≤ 3550) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3551 (i : ℕ) (lo : 3551 ≤ i) (hi : i ≤ 3560) : Row i := by
  interval_cases i
  · exact ⟨30, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨21, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3561 (i : ℕ) (lo : 3561 ≤ i) (hi : i ≤ 3570) : Row i := by
  interval_cases i
  · exact ⟨70, by norm_num⟩
  · exact ⟨9, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨105, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨108, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3571 (i : ℕ) (lo : 3571 ≤ i) (hi : i ≤ 3580) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨48, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3581 (i : ℕ) (lo : 3581 ≤ i) (hi : i ≤ 3590) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨46, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨28, by norm_num⟩
  · exact ⟨33, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3591 (i : ℕ) (lo : 3591 ≤ i) (hi : i ≤ 3600) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3601 (i : ℕ) (lo : 3601 ≤ i) (hi : i ≤ 3610) : Row i := by
  interval_cases i
  · exact ⟨6, by norm_num⟩
  · exact ⟨69, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3611 (i : ℕ) (lo : 3611 ≤ i) (hi : i ≤ 3620) : Row i := by
  interval_cases i
  · exact ⟨60, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨51, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3621 (i : ℕ) (lo : 3621 ≤ i) (hi : i ≤ 3630) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨42, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3631 (i : ℕ) (lo : 3631 ≤ i) (hi : i ≤ 3640) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨39, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3641 (i : ℕ) (lo : 3641 ≤ i) (hi : i ≤ 3650) : Row i := by
  interval_cases i
  · exact ⟨36, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨56, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨21, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3651 (i : ℕ) (lo : 3651 ≤ i) (hi : i ≤ 3660) : Row i := by
  interval_cases i
  · exact ⟨20, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨31, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3661 (i : ℕ) (lo : 3661 ≤ i) (hi : i ≤ 3670) : Row i := by
  interval_cases i
  · exact ⟨10, by norm_num⟩
  · exact ⟨57, by norm_num⟩
  · exact ⟨8, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨10, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3671 (i : ℕ) (lo : 3671 ≤ i) (hi : i ≤ 3680) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨87, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨141, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3681 (i : ℕ) (lo : 3681 ≤ i) (hi : i ≤ 3690) : Row i := by
  interval_cases i
  · exact ⟨116, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨106, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3691 (i : ℕ) (lo : 3691 ≤ i) (hi : i ≤ 3700) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨24, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨21, by norm_num⟩
  · exact ⟨20, by norm_num⟩
  · exact ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3701 (i : ℕ) (lo : 3701 ≤ i) (hi : i ≤ 3710) : Row i := by
  interval_cases i
  · exact ⟨0, by norm_num⟩
  · exact ⟨25, by norm_num⟩
  · exact ⟨6, by norm_num⟩
  · exact ⟨15, by norm_num⟩
  · exact ⟨34, by norm_num⟩
  · exact ⟨91, by norm_num⟩
  · exact ⟨12, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨51, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3711 (i : ℕ) (lo : 3711 ≤ i) (hi : i ≤ 3720) : Row i := by
  interval_cases i
  · exact ⟨16, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨66, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨106, by norm_num⟩
  · exact ⟨45, by norm_num⟩
  · exact ⟨22, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3721 (i : ℕ) (lo : 3721 ≤ i) (hi : i ≤ 3730) : Row i := by
  interval_cases i
  · exact ⟨76, by norm_num⟩
  · exact ⟨57, by norm_num⟩
  · exact ⟨4, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨33, by norm_num⟩
  · exact ⟨50, by norm_num⟩
  · exact ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3731 (i : ℕ) (lo : 3731 ≤ i) (hi : i ≤ 3740) : Row i := by
  interval_cases i
  · exact ⟨66, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨27, by norm_num⟩
  · exact ⟨32, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨30, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨39, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3741 (i : ℕ) (lo : 3741 ≤ i) (hi : i ≤ 3750) : Row i := by
  interval_cases i
  · exact ⟨80, by norm_num⟩
  · exact ⟨51, by norm_num⟩
  · exact ⟨36, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨16, by norm_num⟩
  · exact ⟨75, by norm_num⟩
  · exact ⟨14, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨18, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3451 ≤ i) (hi : i ≤ 3750) : Row i := by
  by_cases hb3451 : i ≤ 3460
  · exact cases3451 i (by omega) hb3451
  by_cases hb3461 : i ≤ 3470
  · exact cases3461 i (by omega) hb3461
  by_cases hb3471 : i ≤ 3480
  · exact cases3471 i (by omega) hb3471
  by_cases hb3481 : i ≤ 3490
  · exact cases3481 i (by omega) hb3481
  by_cases hb3491 : i ≤ 3500
  · exact cases3491 i (by omega) hb3491
  by_cases hb3501 : i ≤ 3510
  · exact cases3501 i (by omega) hb3501
  by_cases hb3511 : i ≤ 3520
  · exact cases3511 i (by omega) hb3511
  by_cases hb3521 : i ≤ 3530
  · exact cases3521 i (by omega) hb3521
  by_cases hb3531 : i ≤ 3540
  · exact cases3531 i (by omega) hb3531
  by_cases hb3541 : i ≤ 3550
  · exact cases3541 i (by omega) hb3541
  by_cases hb3551 : i ≤ 3560
  · exact cases3551 i (by omega) hb3551
  by_cases hb3561 : i ≤ 3570
  · exact cases3561 i (by omega) hb3561
  by_cases hb3571 : i ≤ 3580
  · exact cases3571 i (by omega) hb3571
  by_cases hb3581 : i ≤ 3590
  · exact cases3581 i (by omega) hb3581
  by_cases hb3591 : i ≤ 3600
  · exact cases3591 i (by omega) hb3591
  by_cases hb3601 : i ≤ 3610
  · exact cases3601 i (by omega) hb3601
  by_cases hb3611 : i ≤ 3620
  · exact cases3611 i (by omega) hb3611
  by_cases hb3621 : i ≤ 3630
  · exact cases3621 i (by omega) hb3621
  by_cases hb3631 : i ≤ 3640
  · exact cases3631 i (by omega) hb3631
  by_cases hb3641 : i ≤ 3650
  · exact cases3641 i (by omega) hb3641
  by_cases hb3651 : i ≤ 3660
  · exact cases3651 i (by omega) hb3651
  by_cases hb3661 : i ≤ 3670
  · exact cases3661 i (by omega) hb3661
  by_cases hb3671 : i ≤ 3680
  · exact cases3671 i (by omega) hb3671
  by_cases hb3681 : i ≤ 3690
  · exact cases3681 i (by omega) hb3681
  by_cases hb3691 : i ≤ 3700
  · exact cases3691 i (by omega) hb3691
  by_cases hb3701 : i ≤ 3710
  · exact cases3701 i (by omega) hb3701
  by_cases hb3711 : i ≤ 3720
  · exact cases3711 i (by omega) hb3711
  by_cases hb3721 : i ≤ 3730
  · exact cases3721 i (by omega) hb3721
  by_cases hb3731 : i ≤ 3740
  · exact cases3731 i (by omega) hb3731
  exact cases3741 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a204065_R1_H2_R1_H2_R1_H2_R1.H1 := by

  intro n hl hh _ _ _ _ _
  obtain ⟨k, hk, h₁, h₂⟩ := allCases n (by omega) hh
  have hn : (3450 : ℝ) < n := by exact_mod_cast hl
  have hroot : 50 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
  have hlog : 5 ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mpr
    calc
      Real.exp 5 = Real.exp 1 ^ 5 := by norm_num [← Real.exp_nat_mul]
      _ ≤ (3 : ℝ) ^ 5 := by gcongr; exact Real.exp_one_lt_three.le
      _ ≤ n := by linarith
  have hbound := mul_le_mul hroot hlog (by norm_num) (Real.sqrt_nonneg _)
  have hk' : (k : ℝ) ≤ 141 := by exact_mod_cast hk
  exact ⟨k, by linarith, h₁, h₂⟩
