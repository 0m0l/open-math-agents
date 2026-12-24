import OMAReductions.R_oeis_a248568_R1_H1_R1_H2_R1_H2_R1

-- For each odd n split the next even integer into two primes.
private abbrev Row (i : ℕ) : Prop :=
  let n := 2 * i + 1
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n+1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨5, 449, by norm_num⟩
  · exact ⟨7, 449, by norm_num⟩
  · exact ⟨19, 439, by norm_num⟩
  · exact ⟨3, 457, by norm_num⟩
  · exact ⟨5, 457, by norm_num⟩
  · exact ⟨3, 461, by norm_num⟩
  · exact ⟨3, 463, by norm_num⟩
  · exact ⟨5, 463, by norm_num⟩
  · exact ⟨3, 467, by norm_num⟩
  · exact ⟨5, 467, by norm_num⟩
  · exact ⟨7, 467, by norm_num⟩
  · exact ⟨13, 463, by norm_num⟩
  · exact ⟨11, 467, by norm_num⟩
  · exact ⟨13, 467, by norm_num⟩
  · exact ⟨3, 479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨5, 479, by norm_num⟩
  · exact ⟨7, 479, by norm_num⟩
  · exact ⟨31, 457, by norm_num⟩
  · exact ⟨3, 487, by norm_num⟩
  · exact ⟨5, 487, by norm_num⟩
  · exact ⟨3, 491, by norm_num⟩
  · exact ⟨5, 491, by norm_num⟩
  · exact ⟨7, 491, by norm_num⟩
  · exact ⟨13, 487, by norm_num⟩
  · exact ⟨3, 499, by norm_num⟩
  · exact ⟨5, 499, by norm_num⟩
  · exact ⟨3, 503, by norm_num⟩
  · exact ⟨5, 503, by norm_num⟩
  · exact ⟨7, 503, by norm_num⟩
  · exact ⟨3, 509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨5, 509, by norm_num⟩
  · exact ⟨7, 509, by norm_num⟩
  · exact ⟨19, 499, by norm_num⟩
  · exact ⟨11, 509, by norm_num⟩
  · exact ⟨13, 509, by norm_num⟩
  · exact ⟨3, 521, by norm_num⟩
  · exact ⟨3, 523, by norm_num⟩
  · exact ⟨5, 523, by norm_num⟩
  · exact ⟨7, 523, by norm_num⟩
  · exact ⟨11, 521, by norm_num⟩
  · exact ⟨11, 523, by norm_num⟩
  · exact ⟨13, 523, by norm_num⟩
  · exact ⟨17, 521, by norm_num⟩
  · exact ⟨17, 523, by norm_num⟩
  · exact ⟨19, 523, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨3, 541, by norm_num⟩
  · exact ⟨5, 541, by norm_num⟩
  · exact ⟨7, 541, by norm_num⟩
  · exact ⟨3, 547, by norm_num⟩
  · exact ⟨5, 547, by norm_num⟩
  · exact ⟨7, 547, by norm_num⟩
  · exact ⟨47, 509, by norm_num⟩
  · exact ⟨11, 547, by norm_num⟩
  · exact ⟨3, 557, by norm_num⟩
  · exact ⟨5, 557, by norm_num⟩
  · exact ⟨7, 557, by norm_num⟩
  · exact ⟨3, 563, by norm_num⟩
  · exact ⟨5, 563, by norm_num⟩
  · exact ⟨7, 563, by norm_num⟩
  · exact ⟨3, 569, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨3, 571, by norm_num⟩
  · exact ⟨5, 571, by norm_num⟩
  · exact ⟨7, 571, by norm_num⟩
  · exact ⟨3, 577, by norm_num⟩
  · exact ⟨5, 577, by norm_num⟩
  · exact ⟨7, 577, by norm_num⟩
  · exact ⟨17, 569, by norm_num⟩
  · exact ⟨11, 577, by norm_num⟩
  · exact ⟨3, 587, by norm_num⟩
  · exact ⟨5, 587, by norm_num⟩
  · exact ⟨7, 587, by norm_num⟩
  · exact ⟨3, 593, by norm_num⟩
  · exact ⟨5, 593, by norm_num⟩
  · exact ⟨7, 593, by norm_num⟩
  · exact ⟨3, 599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨3, 601, by norm_num⟩
  · exact ⟨5, 601, by norm_num⟩
  · exact ⟨7, 601, by norm_num⟩
  · exact ⟨3, 607, by norm_num⟩
  · exact ⟨5, 607, by norm_num⟩
  · exact ⟨7, 607, by norm_num⟩
  · exact ⟨3, 613, by norm_num⟩
  · exact ⟨5, 613, by norm_num⟩
  · exact ⟨3, 617, by norm_num⟩
  · exact ⟨3, 619, by norm_num⟩
  · exact ⟨5, 619, by norm_num⟩
  · exact ⟨7, 619, by norm_num⟩
  · exact ⟨11, 617, by norm_num⟩
  · exact ⟨11, 619, by norm_num⟩
  · exact ⟨13, 619, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨3, 631, by norm_num⟩
  · exact ⟨5, 631, by norm_num⟩
  · exact ⟨7, 631, by norm_num⟩
  · exact ⟨23, 617, by norm_num⟩
  · exact ⟨11, 631, by norm_num⟩
  · exact ⟨3, 641, by norm_num⟩
  · exact ⟨3, 643, by norm_num⟩
  · exact ⟨5, 643, by norm_num⟩
  · exact ⟨3, 647, by norm_num⟩
  · exact ⟨5, 647, by norm_num⟩
  · exact ⟨7, 647, by norm_num⟩
  · exact ⟨3, 653, by norm_num⟩
  · exact ⟨5, 653, by norm_num⟩
  · exact ⟨7, 653, by norm_num⟩
  · exact ⟨3, 659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨3, 661, by norm_num⟩
  · exact ⟨5, 661, by norm_num⟩
  · exact ⟨7, 661, by norm_num⟩
  · exact ⟨11, 659, by norm_num⟩
  · exact ⟨11, 661, by norm_num⟩
  · exact ⟨13, 661, by norm_num⟩
  · exact ⟨3, 673, by norm_num⟩
  · exact ⟨5, 673, by norm_num⟩
  · exact ⟨3, 677, by norm_num⟩
  · exact ⟨5, 677, by norm_num⟩
  · exact ⟨7, 677, by norm_num⟩
  · exact ⟨3, 683, by norm_num⟩
  · exact ⟨5, 683, by norm_num⟩
  · exact ⟨7, 683, by norm_num⟩
  · exact ⟨19, 673, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨3, 691, by norm_num⟩
  · exact ⟨5, 691, by norm_num⟩
  · exact ⟨7, 691, by norm_num⟩
  · exact ⟨17, 683, by norm_num⟩
  · exact ⟨11, 691, by norm_num⟩
  · exact ⟨3, 701, by norm_num⟩
  · exact ⟨5, 701, by norm_num⟩
  · exact ⟨7, 701, by norm_num⟩
  · exact ⟨19, 691, by norm_num⟩
  · exact ⟨3, 709, by norm_num⟩
  · exact ⟨5, 709, by norm_num⟩
  · exact ⟨7, 709, by norm_num⟩
  · exact ⟨17, 701, by norm_num⟩
  · exact ⟨11, 709, by norm_num⟩
  · exact ⟨3, 719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨5, 719, by norm_num⟩
  · exact ⟨7, 719, by norm_num⟩
  · exact ⟨19, 709, by norm_num⟩
  · exact ⟨3, 727, by norm_num⟩
  · exact ⟨5, 727, by norm_num⟩
  · exact ⟨7, 727, by norm_num⟩
  · exact ⟨3, 733, by norm_num⟩
  · exact ⟨5, 733, by norm_num⟩
  · exact ⟨7, 733, by norm_num⟩
  · exact ⟨3, 739, by norm_num⟩
  · exact ⟨5, 739, by norm_num⟩
  · exact ⟨3, 743, by norm_num⟩
  · exact ⟨5, 743, by norm_num⟩
  · exact ⟨7, 743, by norm_num⟩
  · exact ⟨13, 739, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 375) : Row i := by
  by_cases hb226 : i ≤ 240
  · exact cases226 i (by omega) hb226
  by_cases hb241 : i ≤ 255
  · exact cases241 i (by omega) hb241
  by_cases hb256 : i ≤ 270
  · exact cases256 i (by omega) hb256
  by_cases hb271 : i ≤ 285
  · exact cases271 i (by omega) hb271
  by_cases hb286 : i ≤ 300
  · exact cases286 i (by omega) hb286
  by_cases hb301 : i ≤ 315
  · exact cases301 i (by omega) hb301
  by_cases hb316 : i ≤ 330
  · exact cases316 i (by omega) hb316
  by_cases hb331 : i ≤ 345
  · exact cases331 i (by omega) hb331
  by_cases hb346 : i ≤ 360
  · exact cases346 i (by omega) hb346
  exact cases361 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a248568_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho _
  obtain ⟨j,hj⟩ := ho
  have he : n = 2 * (n / 2) + 1 := by omega
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
