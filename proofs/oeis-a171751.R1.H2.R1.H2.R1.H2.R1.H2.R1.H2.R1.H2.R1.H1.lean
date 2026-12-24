import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Small prime witnesses in the progression 1 modulo i.
private abbrev Row (i : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ i ∧ (i * k + 1).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3821 (i : ℕ) (lo : 3821 ≤ i) (hi : i ≤ 3830) : Row i := by
  interval_cases i
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3831 (i : ℕ) (lo : 3831 ≤ i) (hi : i ≤ 3840) : Row i := by
  interval_cases i
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨60, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3841 (i : ℕ) (lo : 3841 ≤ i) (hi : i ≤ 3850) : Row i := by
  interval_cases i
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3851 (i : ℕ) (lo : 3851 ≤ i) (hi : i ≤ 3860) : Row i := by
  interval_cases i
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3861 (i : ℕ) (lo : 3861 ≤ i) (hi : i ≤ 3870) : Row i := by
  interval_cases i
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3871 (i : ℕ) (lo : 3871 ≤ i) (hi : i ≤ 3880) : Row i := by
  interval_cases i
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨28, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3881 (i : ℕ) (lo : 3881 ≤ i) (hi : i ≤ 3890) : Row i := by
  interval_cases i
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨16, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3891 (i : ℕ) (lo : 3891 ≤ i) (hi : i ≤ 3900) : Row i := by
  interval_cases i
  · exact ⟨18, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3901 (i : ℕ) (lo : 3901 ≤ i) (hi : i ≤ 3910) : Row i := by
  interval_cases i
  · exact ⟨16, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num⟩
  · exact ⟨32, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3911 (i : ℕ) (lo : 3911 ≤ i) (hi : i ≤ 3920) : Row i := by
  interval_cases i
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3921 (i : ℕ) (lo : 3921 ≤ i) (hi : i ≤ 3930) : Row i := by
  interval_cases i
  · exact ⟨22, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3931 (i : ℕ) (lo : 3931 ≤ i) (hi : i ≤ 3940) : Row i := by
  interval_cases i
  · exact ⟨16, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3941 (i : ℕ) (lo : 3941 ≤ i) (hi : i ≤ 3950) : Row i := by
  interval_cases i
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3951 (i : ℕ) (lo : 3951 ≤ i) (hi : i ≤ 3960) : Row i := by
  interval_cases i
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3961 (i : ℕ) (lo : 3961 ≤ i) (hi : i ≤ 3970) : Row i := by
  interval_cases i
  · exact ⟨6, by decide, by decide, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3821 ≤ i) (hi : i ≤ 3970) : Row i := by
  by_cases hb3821 : i ≤ 3830
  · exact cases3821 i (by omega) hb3821
  by_cases hb3831 : i ≤ 3840
  · exact cases3831 i (by omega) hb3831
  by_cases hb3841 : i ≤ 3850
  · exact cases3841 i (by omega) hb3841
  by_cases hb3851 : i ≤ 3860
  · exact cases3851 i (by omega) hb3851
  by_cases hb3861 : i ≤ 3870
  · exact cases3861 i (by omega) hb3861
  by_cases hb3871 : i ≤ 3880
  · exact cases3871 i (by omega) hb3871
  by_cases hb3881 : i ≤ 3890
  · exact cases3881 i (by omega) hb3881
  by_cases hb3891 : i ≤ 3900
  · exact cases3891 i (by omega) hb3891
  by_cases hb3901 : i ≤ 3910
  · exact cases3901 i (by omega) hb3901
  by_cases hb3911 : i ≤ 3920
  · exact cases3911 i (by omega) hb3911
  by_cases hb3921 : i ≤ 3930
  · exact cases3921 i (by omega) hb3921
  by_cases hb3931 : i ≤ 3940
  · exact cases3931 i (by omega) hb3931
  by_cases hb3941 : i ≤ 3950
  · exact cases3941 i (by omega) hb3941
  by_cases hb3951 : i ≤ 3960
  · exact cases3951 i (by omega) hb3951
  exact cases3961 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  exact allCases n lo hi
