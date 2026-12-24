import OMAReductions.R_mse_1464339_R1_H2_R1_H1_R1

-- Prime witnesses indexed by odd candidates.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2*i+1
  n.Prime → ∃ q : ℕ, q.Prime ∧ ((n-1)*q-1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7500 (i : ℕ) (lo : 7500 ≤ i) (hi : i ≤ 7509) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7510 (i : ℕ) (lo : 7510 ≤ i) (hi : i ≤ 7519) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7520 (i : ℕ) (lo : 7520 ≤ i) (hi : i ≤ 7529) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7530 (i : ℕ) (lo : 7530 ≤ i) (hi : i ≤ 7539) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨83, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7540 (i : ℕ) (lo : 7540 ≤ i) (hi : i ≤ 7549) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7550 (i : ℕ) (lo : 7550 ≤ i) (hi : i ≤ 7559) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7560 (i : ℕ) (lo : 7560 ≤ i) (hi : i ≤ 7569) : Row i := by
  interval_cases i
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7570 (i : ℕ) (lo : 7570 ≤ i) (hi : i ≤ 7579) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7580 (i : ℕ) (lo : 7580 ≤ i) (hi : i ≤ 7589) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨41, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7590 (i : ℕ) (lo : 7590 ≤ i) (hi : i ≤ 7599) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7600 (i : ℕ) (lo : 7600 ≤ i) (hi : i ≤ 7609) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7610 (i : ℕ) (lo : 7610 ≤ i) (hi : i ≤ 7619) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7620 (i : ℕ) (lo : 7620 ≤ i) (hi : i ≤ 7629) : Row i := by
  interval_cases i
  · exact fun _ => ⟨19, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7630 (i : ℕ) (lo : 7630 ≤ i) (hi : i ≤ 7639) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨53, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7640 (i : ℕ) (lo : 7640 ≤ i) (hi : i ≤ 7649) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7650 (i : ℕ) (lo : 7650 ≤ i) (hi : i ≤ 7659) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7660 (i : ℕ) (lo : 7660 ≤ i) (hi : i ≤ 7669) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7670 (i : ℕ) (lo : 7670 ≤ i) (hi : i ≤ 7679) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7680 (i : ℕ) (lo : 7680 ≤ i) (hi : i ≤ 7689) : Row i := by
  interval_cases i
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨53, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7690 (i : ℕ) (lo : 7690 ≤ i) (hi : i ≤ 7699) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7700 (i : ℕ) (lo : 7700 ≤ i) (hi : i ≤ 7709) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7710 (i : ℕ) (lo : 7710 ≤ i) (hi : i ≤ 7719) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7720 (i : ℕ) (lo : 7720 ≤ i) (hi : i ≤ 7729) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7730 (i : ℕ) (lo : 7730 ≤ i) (hi : i ≤ 7739) : Row i := by
  interval_cases i
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7740 (i : ℕ) (lo : 7740 ≤ i) (hi : i ≤ 7749) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7750 (i : ℕ) (lo : 7750 ≤ i) (hi : i ≤ 7759) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7760 (i : ℕ) (lo : 7760 ≤ i) (hi : i ≤ 7769) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7770 (i : ℕ) (lo : 7770 ≤ i) (hi : i ≤ 7779) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7780 (i : ℕ) (lo : 7780 ≤ i) (hi : i ≤ 7789) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7790 (i : ℕ) (lo : 7790 ≤ i) (hi : i ≤ 7799) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7800 (i : ℕ) (lo : 7800 ≤ i) (hi : i ≤ 7809) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7810 (i : ℕ) (lo : 7810 ≤ i) (hi : i ≤ 7819) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7820 (i : ℕ) (lo : 7820 ≤ i) (hi : i ≤ 7829) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7830 (i : ℕ) (lo : 7830 ≤ i) (hi : i ≤ 7839) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨59, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7840 (i : ℕ) (lo : 7840 ≤ i) (hi : i ≤ 7849) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7850 (i : ℕ) (lo : 7850 ≤ i) (hi : i ≤ 7859) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7860 (i : ℕ) (lo : 7860 ≤ i) (hi : i ≤ 7869) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨31, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7870 (i : ℕ) (lo : 7870 ≤ i) (hi : i ≤ 7879) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨23, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7880 (i : ℕ) (lo : 7880 ≤ i) (hi : i ≤ 7889) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7890 (i : ℕ) (lo : 7890 ≤ i) (hi : i ≤ 7899) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨89, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7900 (i : ℕ) (lo : 7900 ≤ i) (hi : i ≤ 7909) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨59, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7910 (i : ℕ) (lo : 7910 ≤ i) (hi : i ≤ 7919) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7920 (i : ℕ) (lo : 7920 ≤ i) (hi : i ≤ 7929) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7930 (i : ℕ) (lo : 7930 ≤ i) (hi : i ≤ 7939) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7940 (i : ℕ) (lo : 7940 ≤ i) (hi : i ≤ 7949) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7950 (i : ℕ) (lo : 7950 ≤ i) (hi : i ≤ 7959) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7960 (i : ℕ) (lo : 7960 ≤ i) (hi : i ≤ 7969) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7970 (i : ℕ) (lo : 7970 ≤ i) (hi : i ≤ 7979) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨23, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7980 (i : ℕ) (lo : 7980 ≤ i) (hi : i ≤ 7989) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases7990 (i : ℕ) (lo : 7990 ≤ i) (hi : i ≤ 7999) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 7500 ≤ i) (hi : i ≤ 7999) : Row i := by
  by_cases hb7500 : i ≤ 7509
  · exact cases7500 i (by omega) hb7500
  by_cases hb7510 : i ≤ 7519
  · exact cases7510 i (by omega) hb7510
  by_cases hb7520 : i ≤ 7529
  · exact cases7520 i (by omega) hb7520
  by_cases hb7530 : i ≤ 7539
  · exact cases7530 i (by omega) hb7530
  by_cases hb7540 : i ≤ 7549
  · exact cases7540 i (by omega) hb7540
  by_cases hb7550 : i ≤ 7559
  · exact cases7550 i (by omega) hb7550
  by_cases hb7560 : i ≤ 7569
  · exact cases7560 i (by omega) hb7560
  by_cases hb7570 : i ≤ 7579
  · exact cases7570 i (by omega) hb7570
  by_cases hb7580 : i ≤ 7589
  · exact cases7580 i (by omega) hb7580
  by_cases hb7590 : i ≤ 7599
  · exact cases7590 i (by omega) hb7590
  by_cases hb7600 : i ≤ 7609
  · exact cases7600 i (by omega) hb7600
  by_cases hb7610 : i ≤ 7619
  · exact cases7610 i (by omega) hb7610
  by_cases hb7620 : i ≤ 7629
  · exact cases7620 i (by omega) hb7620
  by_cases hb7630 : i ≤ 7639
  · exact cases7630 i (by omega) hb7630
  by_cases hb7640 : i ≤ 7649
  · exact cases7640 i (by omega) hb7640
  by_cases hb7650 : i ≤ 7659
  · exact cases7650 i (by omega) hb7650
  by_cases hb7660 : i ≤ 7669
  · exact cases7660 i (by omega) hb7660
  by_cases hb7670 : i ≤ 7679
  · exact cases7670 i (by omega) hb7670
  by_cases hb7680 : i ≤ 7689
  · exact cases7680 i (by omega) hb7680
  by_cases hb7690 : i ≤ 7699
  · exact cases7690 i (by omega) hb7690
  by_cases hb7700 : i ≤ 7709
  · exact cases7700 i (by omega) hb7700
  by_cases hb7710 : i ≤ 7719
  · exact cases7710 i (by omega) hb7710
  by_cases hb7720 : i ≤ 7729
  · exact cases7720 i (by omega) hb7720
  by_cases hb7730 : i ≤ 7739
  · exact cases7730 i (by omega) hb7730
  by_cases hb7740 : i ≤ 7749
  · exact cases7740 i (by omega) hb7740
  by_cases hb7750 : i ≤ 7759
  · exact cases7750 i (by omega) hb7750
  by_cases hb7760 : i ≤ 7769
  · exact cases7760 i (by omega) hb7760
  by_cases hb7770 : i ≤ 7779
  · exact cases7770 i (by omega) hb7770
  by_cases hb7780 : i ≤ 7789
  · exact cases7780 i (by omega) hb7780
  by_cases hb7790 : i ≤ 7799
  · exact cases7790 i (by omega) hb7790
  by_cases hb7800 : i ≤ 7809
  · exact cases7800 i (by omega) hb7800
  by_cases hb7810 : i ≤ 7819
  · exact cases7810 i (by omega) hb7810
  by_cases hb7820 : i ≤ 7829
  · exact cases7820 i (by omega) hb7820
  by_cases hb7830 : i ≤ 7839
  · exact cases7830 i (by omega) hb7830
  by_cases hb7840 : i ≤ 7849
  · exact cases7840 i (by omega) hb7840
  by_cases hb7850 : i ≤ 7859
  · exact cases7850 i (by omega) hb7850
  by_cases hb7860 : i ≤ 7869
  · exact cases7860 i (by omega) hb7860
  by_cases hb7870 : i ≤ 7879
  · exact cases7870 i (by omega) hb7870
  by_cases hb7880 : i ≤ 7889
  · exact cases7880 i (by omega) hb7880
  by_cases hb7890 : i ≤ 7899
  · exact cases7890 i (by omega) hb7890
  by_cases hb7900 : i ≤ 7909
  · exact cases7900 i (by omega) hb7900
  by_cases hb7910 : i ≤ 7919
  · exact cases7910 i (by omega) hb7910
  by_cases hb7920 : i ≤ 7929
  · exact cases7920 i (by omega) hb7920
  by_cases hb7930 : i ≤ 7939
  · exact cases7930 i (by omega) hb7930
  by_cases hb7940 : i ≤ 7949
  · exact cases7940 i (by omega) hb7940
  by_cases hb7950 : i ≤ 7959
  · exact cases7950 i (by omega) hb7950
  by_cases hb7960 : i ≤ 7969
  · exact cases7960 i (by omega) hb7960
  by_cases hb7970 : i ≤ 7979
  · exact cases7970 i (by omega) hb7970
  by_cases hb7980 : i ≤ 7989
  · exact cases7980 i (by omega) hb7980
  exact cases7990 i (by omega) hi

theorem OMA.solution : OMA.R_mse_1464339_R1_H2_R1_H1_R1.H1 := by
  intro n hp hl hh
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [show 2*(n/2)+1 = n by omega] at h
  exact h hp
