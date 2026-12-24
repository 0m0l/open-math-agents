import OMAReductions.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1

-- The two primes have n as their midpoint.
private abbrev Row (i : ℕ) : Prop :=
  let n := 4 * i + 3
  n.Prime → ∃ d : ℕ, 0 < d ∧ d < n ∧ (n-d).Prime ∧ (n+d).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases150 (i : ℕ) (lo : 150 ≤ i) (hi : i ≤ 164) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases165 (i : ℕ) (lo : 165 ≤ i) (hi : i ≤ 179) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨42, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases180 (i : ℕ) (lo : 180 ≤ i) (hi : i ≤ 194) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨84, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨12, by norm_num⟩
  · exact fun _ => ⟨66, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases195 (i : ℕ) (lo : 195 ≤ i) (hi : i ≤ 209) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases210 (i : ℕ) (lo : 210 ≤ i) (hi : i ≤ 224) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨48, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 150 ≤ i) (hi : i ≤ 224) : Row i := by
  by_cases hb150 : i ≤ 164
  · exact cases150 i (by omega) hb150
  by_cases hb165 : i ≤ 179
  · exact cases165 i (by omega) hb165
  by_cases hb180 : i ≤ 194
  · exact cases180 i (by omega) hb180
  by_cases hb195 : i ≤ 209
  · exact cases195 i (by omega) hb195
  exact cases210 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a078611_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm hp _
  have he : n = 4 * (n / 4) + 3 := by omega
  have h := allCases (n / 4) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
