import OMAReductions.R_oeis_a078496_R1_H2_R1_H4_R1_H2_R1

-- A positive distance gives a prime to the left of the midpoint.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p : ℕ, p < n ∧ p.Prime ∧ (2*n - p).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9300 (i : ℕ) (lo : 9300 ≤ i) (hi : i ≤ 9314) : Row i := by
  interval_cases i
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18493, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18553, by norm_num⟩
  · exact ⟨18539, by norm_num⟩
  · exact ⟨18521, by norm_num⟩
  · exact ⟨18439, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18521, by norm_num⟩
  · exact ⟨18481, by norm_num⟩
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18503, by norm_num⟩
  · exact ⟨18493, by norm_num⟩
  · exact ⟨18617, by norm_num⟩
  · exact ⟨18587, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9315 (i : ℕ) (lo : 9315 ≤ i) (hi : i ≤ 9329) : Row i := by
  interval_cases i
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18587, by norm_num⟩
  · exact ⟨18539, by norm_num⟩
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18617, by norm_num⟩
  · exact ⟨18539, by norm_num⟩
  · exact ⟨18493, by norm_num⟩
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18637, by norm_num⟩
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18553, by norm_num⟩
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18617, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9330 (i : ℕ) (lo : 9330 ≤ i) (hi : i ≤ 9344) : Row i := by
  interval_cases i
  · exact ⟨18313, by norm_num⟩
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18617, by norm_num⟩
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18637, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18553, by norm_num⟩
  · exact ⟨18671, by norm_num⟩
  · exact ⟨18443, by norm_num⟩
  · exact ⟨18439, by norm_num⟩
  · exact ⟨18671, by norm_num⟩
  · exact ⟨18617, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18661, by norm_num⟩
  · exact ⟨18539, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9345 (i : ℕ) (lo : 9345 ≤ i) (hi : i ≤ 9359) : Row i := by
  interval_cases i
  · exact ⟨18523, by norm_num⟩
  · exact ⟨18637, by norm_num⟩
  · exact ⟨18671, by norm_num⟩
  · exact ⟨18637, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18671, by norm_num⟩
  · exact ⟨18493, by norm_num⟩
  · exact ⟨18691, by norm_num⟩
  · exact ⟨18701, by norm_num⟩
  · exact ⟨18661, by norm_num⟩
  · exact ⟨18691, by norm_num⟩
  · exact ⟨18587, by norm_num⟩
  · exact ⟨18637, by norm_num⟩
  · exact ⟨18691, by norm_num⟩
  · exact ⟨18539, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9360 (i : ℕ) (lo : 9360 ≤ i) (hi : i ≤ 9374) : Row i := by
  interval_cases i
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18587, by norm_num⟩
  · exact ⟨18719, by norm_num⟩
  · exact ⟨18661, by norm_num⟩
  · exact ⟨18701, by norm_num⟩
  · exact ⟨18719, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18713, by norm_num⟩
  · exact ⟨18731, by norm_num⟩
  · exact ⟨18691, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18713, by norm_num⟩
  · exact ⟨18517, by norm_num⟩
  · exact ⟨18701, by norm_num⟩
  · exact ⟨18701, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9375 (i : ℕ) (lo : 9375 ≤ i) (hi : i ≤ 9389) : Row i := by
  interval_cases i
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18749, by norm_num⟩
  · exact ⟨18713, by norm_num⟩
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18731, by norm_num⟩
  · exact ⟨18749, by norm_num⟩
  · exact ⟨18553, by norm_num⟩
  · exact ⟨18757, by norm_num⟩
  · exact ⟨18731, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18749, by norm_num⟩
  · exact ⟨18749, by norm_num⟩
  · exact ⟨18757, by norm_num⟩
  · exact ⟨18757, by norm_num⟩
  · exact ⟨18719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9390 (i : ℕ) (lo : 9390 ≤ i) (hi : i ≤ 9404) : Row i := by
  interval_cases i
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18773, by norm_num⟩
  · exact ⟨18773, by norm_num⟩
  · exact ⟨18661, by norm_num⟩
  · exact ⟨18719, by norm_num⟩
  · exact ⟨18743, by norm_num⟩
  · exact ⟨18517, by norm_num⟩
  · exact ⟨18793, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18743, by norm_num⟩
  · exact ⟨18593, by norm_num⟩
  · exact ⟨18691, by norm_num⟩
  · exact ⟨18701, by norm_num⟩
  · exact ⟨18749, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9405 (i : ℕ) (lo : 9405 ≤ i) (hi : i ≤ 9419) : Row i := by
  interval_cases i
  · exact ⟨18553, by norm_num⟩
  · exact ⟨18787, by norm_num⟩
  · exact ⟨18731, by norm_num⟩
  · exact ⟨18661, by norm_num⟩
  · exact ⟨18719, by norm_num⟩
  · exact ⟨18803, by norm_num⟩
  · exact ⟨18787, by norm_num⟩
  · exact ⟨18731, by norm_num⟩
  · exact ⟨18743, by norm_num⟩
  · exact ⟨18679, by norm_num⟩
  · exact ⟨18803, by norm_num⟩
  · exact ⟨18797, by norm_num⟩
  · exact ⟨18757, by norm_num⟩
  · exact ⟨18757, by norm_num⟩
  · exact ⟨18731, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9420 (i : ℕ) (lo : 9420 ≤ i) (hi : i ≤ 9434) : Row i := by
  interval_cases i
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18787, by norm_num⟩
  · exact ⟨18773, by norm_num⟩
  · exact ⟨18553, by norm_num⟩
  · exact ⟨18839, by norm_num⟩
  · exact ⟨18803, by norm_num⟩
  · exact ⟨18793, by norm_num⟩
  · exact ⟨18797, by norm_num⟩
  · exact ⟨18803, by norm_num⟩
  · exact ⟨18637, by norm_num⟩
  · exact ⟨18803, by norm_num⟩
  · exact ⟨18713, by norm_num⟩
  · exact ⟨18757, by norm_num⟩
  · exact ⟨18787, by norm_num⟩
  · exact ⟨18839, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases9435 (i : ℕ) (lo : 9435 ≤ i) (hi : i ≤ 9449) : Row i := by
  interval_cases i
  · exact ⟨18691, by norm_num⟩
  · exact ⟨18787, by norm_num⟩
  · exact ⟨18839, by norm_num⟩
  · exact ⟨18541, by norm_num⟩
  · exact ⟨18859, by norm_num⟩
  · exact ⟨18803, by norm_num⟩
  · exact ⟨18793, by norm_num⟩
  · exact ⟨18859, by norm_num⟩
  · exact ⟨18773, by norm_num⟩
  · exact ⟨18859, by norm_num⟩
  · exact ⟨18869, by norm_num⟩
  · exact ⟨18869, by norm_num⟩
  · exact ⟨18583, by norm_num⟩
  · exact ⟨18793, by norm_num⟩
  · exact ⟨18839, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 9300 ≤ i) (hi : i ≤ 9449) : Row i := by
  by_cases hb9300 : i ≤ 9314
  · exact cases9300 i (by omega) hb9300
  by_cases hb9315 : i ≤ 9329
  · exact cases9315 i (by omega) hb9315
  by_cases hb9330 : i ≤ 9344
  · exact cases9330 i (by omega) hb9330
  by_cases hb9345 : i ≤ 9359
  · exact cases9345 i (by omega) hb9345
  by_cases hb9360 : i ≤ 9374
  · exact cases9360 i (by omega) hb9360
  by_cases hb9375 : i ≤ 9389
  · exact cases9375 i (by omega) hb9375
  by_cases hb9390 : i ≤ 9404
  · exact cases9390 i (by omega) hb9390
  by_cases hb9405 : i ≤ 9419
  · exact cases9405 i (by omega) hb9405
  by_cases hb9420 : i ≤ 9434
  · exact cases9420 i (by omega) hb9420
  exact cases9435 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a078496_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hlo hhi hp
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
