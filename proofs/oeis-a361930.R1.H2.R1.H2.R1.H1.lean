import OMAReductions.R_oeis_a361930_R1_H2_R1_H2_R1

-- Subtract a prime cube and a prime square from the fourth power.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  n.Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q^2+r^3=n^4

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases75 (i : ℕ) (lo : 75 ≤ i) (hi : i ≤ 84) : Row i := by
  interval_cases i
  · exact fun _ => ⟨1669, 22543, 227, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5503, 8837, 809, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨22079, 22109, 601, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨757, 25999, 467, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases85 (i : ℕ) (lo : 85 ≤ i) (hi : i ≤ 94) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨12487, 16319, 857, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1217, 32009, 127, by norm_num⟩
  · exact fun _ => ⟨12451, 15493, 941, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases95 (i : ℕ) (lo : 95 ≤ i) (hi : i ≤ 104) : Row i := by
  interval_cases i
  · exact fun _ => ⟨14011, 27883, 821, by norm_num⟩
  · exact fun _ => ⟨311, 36319, 409, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨26083, 21601, 1013, by norm_num⟩
  · exact fun _ => ⟨6961, 34591, 719, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases105 (i : ℕ) (lo : 105 ≤ i) (hi : i ≤ 114) : Row i := by
  interval_cases i
  · exact fun _ => ⟨26591, 5801, 1249, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨251, 48973, 421, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29033, 51421, 223, by norm_num⟩
  · exact fun _ => ⟨42841, 52153, 311, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases115 (i : ℕ) (lo : 115 ≤ i) (hi : i ≤ 124) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13033, 54163, 239, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1499, 57119, 61, by norm_num⟩
  · exact fun _ => ⟨16127, 34519, 1297, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases125 (i : ℕ) (lo : 125 ≤ i) (hi : i ≤ 134) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2803, 25321, 1493, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨9041, 58217, 991, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5477, 21851, 1627, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1801, 47501, 1439, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases135 (i : ℕ) (lo : 135 ≤ i) (hi : i ≤ 144) : Row i := by
  interval_cases i
  · exact fun _ => ⟨2729, 39317, 1567, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36563, 53101, 1453, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3547, 42989, 1637, by norm_num⟩
  · exact fun _ => ⟨28759, 79201, 521, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases145 (i : ℕ) (lo : 145 ≤ i) (hi : i ≤ 154) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨45233, 52639, 1663, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8377, 92801, 647, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases155 (i : ℕ) (lo : 155 ≤ i) (hi : i ≤ 164) : Row i := by
  interval_cases i
  · exact fun _ => ⟨10181, 93923, 811, by norm_num⟩
  · exact fun _ => ⟨20549, 89399, 1171, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨11069, 80681, 1531, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases165 (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 174) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5189, 107099, 811, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨15581, 113329, 379, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨16871, 51287, 2281, by norm_num⟩
  · exact fun _ => ⟨1931, 34651, 2389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases175 (i : ℕ) (lo : 175 ≤ i) (hi : i ≤ 184) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨29339, 32467, 2437, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨13649, 128873, 127, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨34211, 67129, 2389, by norm_num⟩
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases185 (i : ℕ) (lo : 185 ≤ i) (hi : i ≤ 194) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨39451, 97687, 2141, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4289, 143629, 151, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14821, 132817, 1571, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3221, 151141, 379, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases195 (i : ℕ) (lo : 195 ≤ i) (hi : i ≤ 204) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1087, 22961, 2897, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1637, 160711, 307, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨17291, 166807, 541, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases205 (i : ℕ) (lo : 205 ≤ i) (hi : i ≤ 214) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨14519, 175013, 577, by norm_num⟩
  · exact fun _ => ⟨10687, 23321, 3137, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases215 (i : ℕ) (lo : 215 ≤ i) (hi : i ≤ 224) : Row i := by
  interval_cases i
  · exact fun _ => ⟨16249, 178753, 1367, by norm_num⟩
  · exact fun _ => ⟨30119, 43117, 3217, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8581, 108421, 2939, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨709, 195733, 587, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3547, 133451, 2837, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 75 ≤ i) (hi : i ≤ 224) : Row i := by
  by_cases hb75 : i ≤ 84
  · exact cases75 i (by omega) hb75
  by_cases hb85 : i ≤ 94
  · exact cases85 i (by omega) hb85
  by_cases hb95 : i ≤ 104
  · exact cases95 i (by omega) hb95
  by_cases hb105 : i ≤ 114
  · exact cases105 i (by omega) hb105
  by_cases hb115 : i ≤ 124
  · exact cases115 i (by omega) hb115
  by_cases hb125 : i ≤ 134
  · exact cases125 i (by omega) hb125
  by_cases hb135 : i ≤ 144
  · exact cases135 i (by omega) hb135
  by_cases hb145 : i ≤ 154
  · exact cases145 i (by omega) hb145
  by_cases hb155 : i ≤ 164
  · exact cases155 i (by omega) hb155
  by_cases hb165 : i ≤ 174
  · exact cases165 i (by omega) hb165
  by_cases hb175 : i ≤ 184
  · exact cases175 i (by omega) hb175
  by_cases hb185 : i ≤ 194
  · exact cases185 i (by omega) hb185
  by_cases hb195 : i ≤ 204
  · exact cases195 i (by omega) hb195
  by_cases hb205 : i ≤ 214
  · exact cases205 i (by omega) hb205
  exact cases215 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a361930_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp _
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
