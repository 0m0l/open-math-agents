import OMAReductions.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a083339.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := 6 * i + 1
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases76 (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 90) : Row i := by
  interval_cases i
  · exact ⟨7, 907, by norm_num⟩
  · exact ⟨7, 919, by norm_num⟩
  · exact ⟨19, 919, by norm_num⟩
  · exact ⟨13, 937, by norm_num⟩
  · exact ⟨43, 919, by norm_num⟩
  · exact ⟨7, 967, by norm_num⟩
  · exact ⟨19, 967, by norm_num⟩
  · exact ⟨7, 991, by norm_num⟩
  · exact ⟨13, 997, by norm_num⟩
  · exact ⟨13, 1009, by norm_num⟩
  · exact ⟨13, 1021, by norm_num⟩
  · exact ⟨7, 1039, by norm_num⟩
  · exact ⟨7, 1051, by norm_num⟩
  · exact ⟨7, 1063, by norm_num⟩
  · exact ⟨13, 1069, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases91 (i : ℕ) (lo : 91 ≤ i) (hi : i ≤ 105) : Row i := by
  interval_cases i
  · exact ⟨7, 1087, by norm_num⟩
  · exact ⟨13, 1093, by norm_num⟩
  · exact ⟨31, 1087, by norm_num⟩
  · exact ⟨7, 1123, by norm_num⟩
  · exact ⟨13, 1129, by norm_num⟩
  · exact ⟨31, 1123, by norm_num⟩
  · exact ⟨13, 1153, by norm_num⟩
  · exact ⟨7, 1171, by norm_num⟩
  · exact ⟨19, 1171, by norm_num⟩
  · exact ⟨31, 1171, by norm_num⟩
  · exact ⟨13, 1201, by norm_num⟩
  · exact ⟨13, 1213, by norm_num⟩
  · exact ⟨7, 1231, by norm_num⟩
  · exact ⟨13, 1237, by norm_num⟩
  · exact ⟨13, 1249, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases106 (i : ℕ) (lo : 106 ≤ i) (hi : i ≤ 120) : Row i := by
  interval_cases i
  · exact ⟨37, 1237, by norm_num⟩
  · exact ⟨7, 1279, by norm_num⟩
  · exact ⟨7, 1291, by norm_num⟩
  · exact ⟨7, 1303, by norm_num⟩
  · exact ⟨19, 1303, by norm_num⟩
  · exact ⟨7, 1327, by norm_num⟩
  · exact ⟨19, 1327, by norm_num⟩
  · exact ⟨31, 1327, by norm_num⟩
  · exact ⟨43, 1327, by norm_num⟩
  · exact ⟨61, 1321, by norm_num⟩
  · exact ⟨13, 1381, by norm_num⟩
  · exact ⟨7, 1399, by norm_num⟩
  · exact ⟨19, 1399, by norm_num⟩
  · exact ⟨7, 1423, by norm_num⟩
  · exact ⟨13, 1429, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases121 (i : ℕ) (lo : 121 ≤ i) (hi : i ≤ 125) : Row i := by
  interval_cases i
  · exact ⟨7, 1447, by norm_num⟩
  · exact ⟨7, 1459, by norm_num⟩
  · exact ⟨7, 1471, by norm_num⟩
  · exact ⟨7, 1483, by norm_num⟩
  · exact ⟨13, 1489, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 76 ≤ i) (hi : i ≤ 125) : Row i := by
  by_cases hb76 : i ≤ 90
  · exact cases76 i (by omega) hb76
  by_cases hb91 : i ≤ 105
  · exact cases91 i (by omega) hb91
  by_cases hb106 : i ≤ 120
  · exact cases106 i (by omega) hb106
  exact cases121 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1 h2
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 6 * (n / 6) + 1 by omega] at h
