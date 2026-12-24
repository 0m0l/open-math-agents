import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a111252.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let k := 3 * i + 2
  ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases67 (i : ℕ) (lo : 67 ≤ i) (hi : i ≤ 81) : Row i := by
  interval_cases i
  · exact ⟨41213, by norm_num⟩
  · exact ⟨42437, by norm_num⟩
  · exact ⟨43691, by norm_num⟩
  · exact ⟨44953, by norm_num⟩
  · exact ⟨46229, by norm_num⟩
  · exact ⟨47527, by norm_num⟩
  · exact ⟨48847, by norm_num⟩
  · exact ⟨50177, by norm_num⟩
  · exact ⟨51539, by norm_num⟩
  · exact ⟨52901, by norm_num⟩
  · exact ⟨54293, by norm_num⟩
  · exact ⟨55697, by norm_num⟩
  · exact ⟨57131, by norm_num⟩
  · exact ⟨58567, by norm_num⟩
  · exact ⟨60029, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases82 (i : ℕ) (lo : 82 ≤ i) (hi : i ≤ 96) : Row i := by
  interval_cases i
  · exact ⟨61507, by norm_num⟩
  · exact ⟨63029, by norm_num⟩
  · exact ⟨64553, by norm_num⟩
  · exact ⟨66067, by norm_num⟩
  · exact ⟨67601, by norm_num⟩
  · exact ⟨69191, by norm_num⟩
  · exact ⟨70769, by norm_num⟩
  · exact ⟨72367, by norm_num⟩
  · exact ⟨73999, by norm_num⟩
  · exact ⟨75629, by norm_num⟩
  · exact ⟨77291, by norm_num⟩
  · exact ⟨78977, by norm_num⟩
  · exact ⟨80657, by norm_num⟩
  · exact ⟨82373, by norm_num⟩
  · exact ⟨84121, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases97 (i : ℕ) (lo : 97 ≤ i) (hi : i ≤ 111) : Row i := by
  interval_cases i
  · exact ⟨85853, by norm_num⟩
  · exact ⟨87623, by norm_num⟩
  · exact ⟨89413, by norm_num⟩
  · exact ⟨91229, by norm_num⟩
  · exact ⟨93047, by norm_num⟩
  · exact ⟨94873, by norm_num⟩
  · exact ⟨96731, by norm_num⟩
  · exact ⟨98597, by norm_num⟩
  · exact ⟨100493, by norm_num⟩
  · exact ⟨102407, by norm_num⟩
  · exact ⟨104347, by norm_num⟩
  · exact ⟨106277, by norm_num⟩
  · exact ⟨108247, by norm_num⟩
  · exact ⟨110233, by norm_num⟩
  · exact ⟨112237, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases112 (i : ℕ) (lo : 112 ≤ i) (hi : i ≤ 116) : Row i := by
  interval_cases i
  · exact ⟨114259, by norm_num⟩
  · exact ⟨116293, by norm_num⟩
  · exact ⟨118343, by norm_num⟩
  · exact ⟨120413, by norm_num⟩
  · exact ⟨122501, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 67 ≤ i) (hi : i ≤ 116) : Row i := by
  by_cases hb67 : i ≤ 81
  · exact cases67 i (by omega) hb67
  by_cases hb82 : i ≤ 96
  · exact cases82 i (by omega) hb82
  by_cases hb97 : i ≤ 111
  · exact cases97 i (by omega) hb97
  exact cases112 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a111252_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  have h := allCases (n / 3) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 3 * (n / 3) + 2 by omega] at h
