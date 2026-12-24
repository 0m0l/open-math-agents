import OMAReductions.R_oeis_a396570_R1_H2_R1_H2_R1

-- Both summands are upper members of twin prime pairs.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 2
  ∃ a b : ℕ, a.Prime ∧ (a - 2).Prime ∧ b.Prime ∧ (b - 2).Prime ∧ a ≠ b ∧ n = a + b

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases984 (i : ℕ) (lo : 984 ≤ i) (hi : i ≤ 993) : Row i := by
  interval_cases i
  · exact ⟨463, 5443, by norm_num⟩
  · exact ⟨31, 5881, by norm_num⟩
  · exact ⟨1279, 4639, by norm_num⟩
  · exact ⟨43, 5881, by norm_num⟩
  · exact ⟨61, 5869, by norm_num⟩
  · exact ⟨193, 5743, by norm_num⟩
  · exact ⟨61, 5881, by norm_num⟩
  · exact ⟨1429, 4519, by norm_num⟩
  · exact ⟨73, 5881, by norm_num⟩
  · exact ⟨109, 5851, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases994 (i : ℕ) (lo : 994 ≤ i) (hi : i ≤ 1003) : Row i := by
  interval_cases i
  · exact ⟨313, 5653, by norm_num⟩
  · exact ⟨103, 5869, by norm_num⟩
  · exact ⟨109, 5869, by norm_num⟩
  · exact ⟨103, 5881, by norm_num⟩
  · exact ⟨109, 5881, by norm_num⟩
  · exact ⟨1063, 4933, by norm_num⟩
  · exact ⟨151, 5851, by norm_num⟩
  · exact ⟨139, 5869, by norm_num⟩
  · exact ⟨271, 5743, by norm_num⟩
  · exact ⟨139, 5881, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1004 (i : ℕ) (lo : 1004 ≤ i) (hi : i ≤ 1013) : Row i := by
  interval_cases i
  · exact ⟨283, 5743, by norm_num⟩
  · exact ⟨151, 5881, by norm_num⟩
  · exact ⟨619, 5419, by norm_num⟩
  · exact ⟨193, 5851, by norm_num⟩
  · exact ⟨181, 5869, by norm_num⟩
  · exact ⟨313, 5743, by norm_num⟩
  · exact ⟨181, 5881, by norm_num⟩
  · exact ⟨199, 5869, by norm_num⟩
  · exact ⟨193, 5881, by norm_num⟩
  · exact ⟨199, 5881, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1014 (i : ℕ) (lo : 1014 ≤ i) (hi : i ≤ 1023) : Row i := by
  interval_cases i
  · exact ⟨433, 5653, by norm_num⟩
  · exact ⟨241, 5851, by norm_num⟩
  · exact ⟨7, 6091, by norm_num⟩
  · exact ⟨13, 6091, by norm_num⟩
  · exact ⟨19, 6091, by norm_num⟩
  · exact ⟨463, 5653, by norm_num⟩
  · exact ⟨31, 6091, by norm_num⟩
  · exact ⟨1489, 4639, by norm_num⟩
  · exact ⟨43, 6091, by norm_num⟩
  · exact ⟨7, 6133, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases1024 (i : ℕ) (lo : 1024 ≤ i) (hi : i ≤ 1033) : Row i := by
  interval_cases i
  · exact ⟨13, 6133, by norm_num⟩
  · exact ⟨19, 6133, by norm_num⟩
  · exact ⟨1609, 4549, by norm_num⟩
  · exact ⟨31, 6133, by norm_num⟩
  · exact ⟨1621, 4549, by norm_num⟩
  · exact ⟨43, 6133, by norm_num⟩
  · exact ⟨313, 5869, by norm_num⟩
  · exact ⟨1669, 4519, by norm_num⟩
  · exact ⟨61, 6133, by norm_num⟩
  · exact ⟨109, 6091, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 984 ≤ i) (hi : i ≤ 1033) : Row i := by
  by_cases hb984 : i ≤ 993
  · exact cases984 i (by omega) hb984
  by_cases hb994 : i ≤ 1003
  · exact cases994 i (by omega) hb994
  by_cases hb1004 : i ≤ 1013
  · exact cases1004 i (by omega) hb1004
  by_cases hb1014 : i ≤ 1023
  · exact cases1014 i (by omega) hb1014
  exact cases1024 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a396570_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm
  have he : n = 6 * (n / 6) + 2 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact by
    obtain ⟨a, b, ha, ha2, hb, hb2, hab, heq⟩ := h
    exact ⟨a, b, ⟨ha, ha2⟩, ⟨hb, hb2⟩, hab, heq⟩
