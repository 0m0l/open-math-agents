import OMAReductions.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1

-- Index the class 2 modulo 4 by its quotient.
private abbrev Row (i : ℕ) : Prop :=
  let n := 4 * i + 2
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases38 (i : ℕ) (lo : 38 ≤ i) (hi : i ≤ 52) : Row i := by
  interval_cases i
  · exact ⟨3, 151, by norm_num⟩
  · exact ⟨7, 151, by norm_num⟩
  · exact ⟨5, 157, by norm_num⟩
  · exact ⟨3, 163, by norm_num⟩
  · exact ⟨3, 167, by norm_num⟩
  · exact ⟨7, 167, by norm_num⟩
  · exact ⟨5, 173, by norm_num⟩
  · exact ⟨3, 179, by norm_num⟩
  · exact ⟨5, 181, by norm_num⟩
  · exact ⟨11, 179, by norm_num⟩
  · exact ⟨3, 191, by norm_num⟩
  · exact ⟨5, 193, by norm_num⟩
  · exact ⟨3, 199, by norm_num⟩
  · exact ⟨7, 199, by norm_num⟩
  · exact ⟨11, 199, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases53 (i : ℕ) (lo : 53 ≤ i) (hi : i ≤ 67) : Row i := by
  interval_cases i
  · exact ⟨3, 211, by norm_num⟩
  · exact ⟨7, 211, by norm_num⟩
  · exact ⟨11, 211, by norm_num⟩
  · exact ⟨3, 223, by norm_num⟩
  · exact ⟨3, 227, by norm_num⟩
  · exact ⟨5, 229, by norm_num⟩
  · exact ⟨5, 233, by norm_num⟩
  · exact ⟨3, 239, by norm_num⟩
  · exact ⟨5, 241, by norm_num⟩
  · exact ⟨11, 239, by norm_num⟩
  · exact ⟨3, 251, by norm_num⟩
  · exact ⟨7, 251, by norm_num⟩
  · exact ⟨5, 257, by norm_num⟩
  · exact ⟨3, 263, by norm_num⟩
  · exact ⟨7, 263, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases68 (i : ℕ) (lo : 68 ≤ i) (hi : i ≤ 82) : Row i := by
  interval_cases i
  · exact ⟨3, 271, by norm_num⟩
  · exact ⟨7, 271, by norm_num⟩
  · exact ⟨5, 277, by norm_num⟩
  · exact ⟨3, 283, by norm_num⟩
  · exact ⟨7, 283, by norm_num⟩
  · exact ⟨11, 283, by norm_num⟩
  · exact ⟨5, 293, by norm_num⟩
  · exact ⟨19, 283, by norm_num⟩
  · exact ⟨13, 293, by norm_num⟩
  · exact ⟨3, 307, by norm_num⟩
  · exact ⟨3, 311, by norm_num⟩
  · exact ⟨5, 313, by norm_num⟩
  · exact ⟨5, 317, by norm_num⟩
  · exact ⟨13, 313, by norm_num⟩
  · exact ⟨13, 317, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases83 (i : ℕ) (lo : 83 ≤ i) (hi : i ≤ 97) : Row i := by
  interval_cases i
  · exact ⟨3, 331, by norm_num⟩
  · exact ⟨7, 331, by norm_num⟩
  · exact ⟨5, 337, by norm_num⟩
  · exact ⟨29, 317, by norm_num⟩
  · exact ⟨3, 347, by norm_num⟩
  · exact ⟨5, 349, by norm_num⟩
  · exact ⟨5, 353, by norm_num⟩
  · exact ⟨3, 359, by norm_num⟩
  · exact ⟨7, 359, by norm_num⟩
  · exact ⟨3, 367, by norm_num⟩
  · exact ⟨7, 367, by norm_num⟩
  · exact ⟨5, 373, by norm_num⟩
  · exact ⟨3, 379, by norm_num⟩
  · exact ⟨3, 383, by norm_num⟩
  · exact ⟨7, 383, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases98 (i : ℕ) (lo : 98 ≤ i) (hi : i ≤ 112) : Row i := by
  interval_cases i
  · exact ⟨5, 389, by norm_num⟩
  · exact ⟨19, 379, by norm_num⟩
  · exact ⟨5, 397, by norm_num⟩
  · exact ⟨5, 401, by norm_num⟩
  · exact ⟨13, 397, by norm_num⟩
  · exact ⟨5, 409, by norm_num⟩
  · exact ⟨17, 401, by norm_num⟩
  · exact ⟨3, 419, by norm_num⟩
  · exact ⟨5, 421, by norm_num⟩
  · exact ⟨11, 419, by norm_num⟩
  · exact ⟨3, 431, by norm_num⟩
  · exact ⟨5, 433, by norm_num⟩
  · exact ⟨3, 439, by norm_num⟩
  · exact ⟨3, 443, by norm_num⟩
  · exact ⟨7, 443, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 38 ≤ i) (hi : i ≤ 112) : Row i := by
  by_cases hb38 : i ≤ 52
  · exact cases38 i (by omega) hb38
  by_cases hb53 : i ≤ 67
  · exact cases53 i (by omega) hb53
  by_cases hb68 : i ≤ 82
  · exact cases68 i (by omega) hb68
  by_cases hb83 : i ≤ 97
  · exact cases83 i (by omega) hb83
  exact cases98 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a083338_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hm
  have he : n = 4 * (n / 4) + 2 := by omega
  have h := allCases (n / 4) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
