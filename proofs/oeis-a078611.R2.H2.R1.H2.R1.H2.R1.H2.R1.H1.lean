import OMAReductions.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- The two primes have n as their midpoint.
private abbrev Row (i : ℕ) : Prop :=
  let n := 4 * i + 3
  n.Prime → ∃ d : ℕ, 0 < d ∧ d < n ∧ (n-d).Prime ∧ (n+d).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases225 (i : ℕ) (lo : 225 ≤ i) (hi : i ≤ 239) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨90, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases240 (i : ℕ) (lo : 240 ≤ i) (hi : i ≤ 254) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨72, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨42, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases255 (i : ℕ) (lo : 255 ≤ i) (hi : i ≤ 269) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases270 (i : ℕ) (lo : 270 ≤ i) (hi : i ≤ 284) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨60, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases285 (i : ℕ) (lo : 285 ≤ i) (hi : i ≤ 299) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨54, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 225 ≤ i) (hi : i ≤ 299) : Row i := by
  by_cases hb225 : i ≤ 239
  · exact cases225 i (by omega) hb225
  by_cases hb240 : i ≤ 254
  · exact cases240 i (by omega) hb240
  by_cases hb255 : i ≤ 269
  · exact cases255 i (by omega) hb255
  by_cases hb270 : i ≤ 284
  · exact cases270 i (by omega) hb270
  exact cases285 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm hp _
  have he : n = 4 * (n / 4) + 3 := by omega
  have h := allCases (n / 4) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
