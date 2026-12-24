import OMAReductions.R_oeis_a078611_R2_H1_R1_H4_R1_H2_R1

-- The two primes have n as their midpoint.
private abbrev Row (i : ℕ) : Prop :=
  let n := 4 * i + 1
  n.Prime → ∃ d : ℕ, 0 < d ∧ d < n ∧ (n-d).Prime ∧ (n+d).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2288 (i : ℕ) (lo : 2288 ≤ i) (hi : i ≤ 2302) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun _ => ⟨120, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨138, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨48, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2303 (i : ℕ) (lo : 2303 ≤ i) (hi : i ≤ 2317) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2318 (i : ℕ) (lo : 2318 ≤ i) (hi : i ≤ 2332) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨120, by norm_num⟩
  · exact fun _ => ⟨42, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨84, by norm_num⟩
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
private theorem cases2333 (i : ℕ) (lo : 2333 ≤ i) (hi : i ≤ 2347) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨54, by norm_num⟩
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨72, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨36, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases2348 (i : ℕ) (lo : 2348 ≤ i) (hi : i ≤ 2362) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨120, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨18, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨30, by norm_num⟩
  · exact fun _ => ⟨24, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 2288 ≤ i) (hi : i ≤ 2362) : Row i := by
  by_cases hb2288 : i ≤ 2302
  · exact cases2288 i (by omega) hb2288
  by_cases hb2303 : i ≤ 2317
  · exact cases2303 i (by omega) hb2303
  by_cases hb2318 : i ≤ 2332
  · exact cases2318 i (by omega) hb2318
  by_cases hb2333 : i ≤ 2347
  · exact cases2333 i (by omega) hb2333
  exact cases2348 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a078611_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi hm hp _
  have he : n = 4 * (n / 4) + 1 := by omega
  have h := allCases (n / 4) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
