import OMAReductions.R_oeis_a341861_R1_H2_R1_H2_R1_H2_R1

-- The witness k gives a prime congruent to 1 modulo 2n and strictly below n².
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  n.Prime → ∃ k : ℕ, 1 ≤ k ∧ (2*k*n+1).Prime ∧ 2*k*n+1 < n^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases375 (i : ℕ) (lo : 375 ≤ i) (hi : i ≤ 389) : Row i := by
  interval_cases i
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases390 (i : ℕ) (lo : 390 ≤ i) (hi : i ≤ 404) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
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
  · exact fun _ => ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases405 (i : ℕ) (lo : 405 ≤ i) (hi : i ≤ 419) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨6, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases420 (i : ℕ) (lo : 420 ≤ i) (hi : i ≤ 434) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun _ => ⟨11, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases435 (i : ℕ) (lo : 435 ≤ i) (hi : i ≤ 449) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases450 (i : ℕ) (lo : 450 ≤ i) (hi : i ≤ 464) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases465 (i : ℕ) (lo : 465 ≤ i) (hi : i ≤ 479) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases480 (i : ℕ) (lo : 480 ≤ i) (hi : i ≤ 494) : Row i := by
  interval_cases i
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨8, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨3, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨4, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨7, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases495 (i : ℕ) (lo : 495 ≤ i) (hi : i ≤ 509) : Row i := by
  interval_cases i
  · exact fun _ => ⟨9, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases510 (i : ℕ) (lo : 510 ≤ i) (hi : i ≤ 524) : Row i := by
  interval_cases i
  · exact fun _ => ⟨5, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨2, by norm_num⟩
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun h => absurd h (by norm_num)
  · exact fun _ => ⟨1, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 375 ≤ i) (hi : i ≤ 524) : Row i := by
  by_cases hb375 : i ≤ 389
  · exact cases375 i (by omega) hb375
  by_cases hb390 : i ≤ 404
  · exact cases390 i (by omega) hb390
  by_cases hb405 : i ≤ 419
  · exact cases405 i (by omega) hb405
  by_cases hb420 : i ≤ 434
  · exact cases420 i (by omega) hb420
  by_cases hb435 : i ≤ 449
  · exact cases435 i (by omega) hb435
  by_cases hb450 : i ≤ 464
  · exact cases450 i (by omega) hb450
  by_cases hb465 : i ≤ 479
  · exact cases465 i (by omega) hb465
  by_cases hb480 : i ≤ 494
  · exact cases480 i (by omega) hb480
  by_cases hb495 : i ≤ 509
  · exact cases495 i (by omega) hb495
  exact cases510 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a341861_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp _
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h hp
