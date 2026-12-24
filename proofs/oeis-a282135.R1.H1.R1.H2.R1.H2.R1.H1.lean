import OMAReductions.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a282135.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let m := 2 * i + 1
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases228 (i : ℕ) (lo : 228 ≤ i) (hi : i ≤ 242) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 449, by norm_num⟩
  · exact ⟨3, 7, 449, by norm_num⟩
  · exact ⟨3, 19, 439, by norm_num⟩
  · exact ⟨3, 3, 457, by norm_num⟩
  · exact ⟨3, 5, 457, by norm_num⟩
  · exact ⟨3, 3, 461, by norm_num⟩
  · exact ⟨3, 3, 463, by norm_num⟩
  · exact ⟨3, 5, 463, by norm_num⟩
  · exact ⟨3, 3, 467, by norm_num⟩
  · exact ⟨3, 5, 467, by norm_num⟩
  · exact ⟨3, 7, 467, by norm_num⟩
  · exact ⟨3, 13, 463, by norm_num⟩
  · exact ⟨3, 11, 467, by norm_num⟩
  · exact ⟨3, 13, 467, by norm_num⟩
  · exact ⟨3, 3, 479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases243 (i : ℕ) (lo : 243 ≤ i) (hi : i ≤ 257) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 479, by norm_num⟩
  · exact ⟨3, 7, 479, by norm_num⟩
  · exact ⟨3, 31, 457, by norm_num⟩
  · exact ⟨3, 3, 487, by norm_num⟩
  · exact ⟨3, 5, 487, by norm_num⟩
  · exact ⟨3, 3, 491, by norm_num⟩
  · exact ⟨3, 5, 491, by norm_num⟩
  · exact ⟨3, 7, 491, by norm_num⟩
  · exact ⟨3, 13, 487, by norm_num⟩
  · exact ⟨3, 3, 499, by norm_num⟩
  · exact ⟨3, 5, 499, by norm_num⟩
  · exact ⟨3, 3, 503, by norm_num⟩
  · exact ⟨3, 5, 503, by norm_num⟩
  · exact ⟨3, 7, 503, by norm_num⟩
  · exact ⟨3, 3, 509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases258 (i : ℕ) (lo : 258 ≤ i) (hi : i ≤ 272) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 509, by norm_num⟩
  · exact ⟨3, 7, 509, by norm_num⟩
  · exact ⟨3, 19, 499, by norm_num⟩
  · exact ⟨3, 11, 509, by norm_num⟩
  · exact ⟨3, 13, 509, by norm_num⟩
  · exact ⟨3, 3, 521, by norm_num⟩
  · exact ⟨3, 3, 523, by norm_num⟩
  · exact ⟨3, 5, 523, by norm_num⟩
  · exact ⟨3, 7, 523, by norm_num⟩
  · exact ⟨3, 11, 521, by norm_num⟩
  · exact ⟨3, 11, 523, by norm_num⟩
  · exact ⟨3, 13, 523, by norm_num⟩
  · exact ⟨3, 17, 521, by norm_num⟩
  · exact ⟨3, 17, 523, by norm_num⟩
  · exact ⟨3, 19, 523, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases273 (i : ℕ) (lo : 273 ≤ i) (hi : i ≤ 287) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 541, by norm_num⟩
  · exact ⟨3, 5, 541, by norm_num⟩
  · exact ⟨3, 7, 541, by norm_num⟩
  · exact ⟨3, 3, 547, by norm_num⟩
  · exact ⟨3, 5, 547, by norm_num⟩
  · exact ⟨3, 7, 547, by norm_num⟩
  · exact ⟨3, 47, 509, by norm_num⟩
  · exact ⟨3, 11, 547, by norm_num⟩
  · exact ⟨3, 3, 557, by norm_num⟩
  · exact ⟨3, 5, 557, by norm_num⟩
  · exact ⟨3, 7, 557, by norm_num⟩
  · exact ⟨3, 3, 563, by norm_num⟩
  · exact ⟨3, 5, 563, by norm_num⟩
  · exact ⟨3, 7, 563, by norm_num⟩
  · exact ⟨3, 3, 569, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases288 (i : ℕ) (lo : 288 ≤ i) (hi : i ≤ 302) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 571, by norm_num⟩
  · exact ⟨3, 5, 571, by norm_num⟩
  · exact ⟨3, 7, 571, by norm_num⟩
  · exact ⟨3, 3, 577, by norm_num⟩
  · exact ⟨3, 5, 577, by norm_num⟩
  · exact ⟨3, 7, 577, by norm_num⟩
  · exact ⟨3, 17, 569, by norm_num⟩
  · exact ⟨3, 11, 577, by norm_num⟩
  · exact ⟨3, 3, 587, by norm_num⟩
  · exact ⟨3, 5, 587, by norm_num⟩
  · exact ⟨3, 7, 587, by norm_num⟩
  · exact ⟨3, 3, 593, by norm_num⟩
  · exact ⟨3, 5, 593, by norm_num⟩
  · exact ⟨3, 7, 593, by norm_num⟩
  · exact ⟨3, 3, 599, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases303 (i : ℕ) (lo : 303 ≤ i) (hi : i ≤ 317) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 601, by norm_num⟩
  · exact ⟨3, 5, 601, by norm_num⟩
  · exact ⟨3, 7, 601, by norm_num⟩
  · exact ⟨3, 3, 607, by norm_num⟩
  · exact ⟨3, 5, 607, by norm_num⟩
  · exact ⟨3, 7, 607, by norm_num⟩
  · exact ⟨3, 3, 613, by norm_num⟩
  · exact ⟨3, 5, 613, by norm_num⟩
  · exact ⟨3, 3, 617, by norm_num⟩
  · exact ⟨3, 3, 619, by norm_num⟩
  · exact ⟨3, 5, 619, by norm_num⟩
  · exact ⟨3, 7, 619, by norm_num⟩
  · exact ⟨3, 11, 617, by norm_num⟩
  · exact ⟨3, 11, 619, by norm_num⟩
  · exact ⟨3, 13, 619, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases318 (i : ℕ) (lo : 318 ≤ i) (hi : i ≤ 332) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 631, by norm_num⟩
  · exact ⟨3, 5, 631, by norm_num⟩
  · exact ⟨3, 7, 631, by norm_num⟩
  · exact ⟨3, 23, 617, by norm_num⟩
  · exact ⟨3, 11, 631, by norm_num⟩
  · exact ⟨3, 3, 641, by norm_num⟩
  · exact ⟨3, 3, 643, by norm_num⟩
  · exact ⟨3, 5, 643, by norm_num⟩
  · exact ⟨3, 3, 647, by norm_num⟩
  · exact ⟨3, 5, 647, by norm_num⟩
  · exact ⟨3, 7, 647, by norm_num⟩
  · exact ⟨3, 3, 653, by norm_num⟩
  · exact ⟨3, 5, 653, by norm_num⟩
  · exact ⟨3, 7, 653, by norm_num⟩
  · exact ⟨3, 3, 659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases333 (i : ℕ) (lo : 333 ≤ i) (hi : i ≤ 347) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 661, by norm_num⟩
  · exact ⟨3, 5, 661, by norm_num⟩
  · exact ⟨3, 7, 661, by norm_num⟩
  · exact ⟨3, 11, 659, by norm_num⟩
  · exact ⟨3, 11, 661, by norm_num⟩
  · exact ⟨3, 13, 661, by norm_num⟩
  · exact ⟨3, 3, 673, by norm_num⟩
  · exact ⟨3, 5, 673, by norm_num⟩
  · exact ⟨3, 3, 677, by norm_num⟩
  · exact ⟨3, 5, 677, by norm_num⟩
  · exact ⟨3, 7, 677, by norm_num⟩
  · exact ⟨3, 3, 683, by norm_num⟩
  · exact ⟨3, 5, 683, by norm_num⟩
  · exact ⟨3, 7, 683, by norm_num⟩
  · exact ⟨3, 19, 673, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases348 (i : ℕ) (lo : 348 ≤ i) (hi : i ≤ 362) : Row i := by
  interval_cases i
  · exact ⟨3, 3, 691, by norm_num⟩
  · exact ⟨3, 5, 691, by norm_num⟩
  · exact ⟨3, 7, 691, by norm_num⟩
  · exact ⟨3, 17, 683, by norm_num⟩
  · exact ⟨3, 11, 691, by norm_num⟩
  · exact ⟨3, 3, 701, by norm_num⟩
  · exact ⟨3, 5, 701, by norm_num⟩
  · exact ⟨3, 7, 701, by norm_num⟩
  · exact ⟨3, 19, 691, by norm_num⟩
  · exact ⟨3, 3, 709, by norm_num⟩
  · exact ⟨3, 5, 709, by norm_num⟩
  · exact ⟨3, 7, 709, by norm_num⟩
  · exact ⟨3, 17, 701, by norm_num⟩
  · exact ⟨3, 11, 709, by norm_num⟩
  · exact ⟨3, 3, 719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases363 (i : ℕ) (lo : 363 ≤ i) (hi : i ≤ 377) : Row i := by
  interval_cases i
  · exact ⟨3, 5, 719, by norm_num⟩
  · exact ⟨3, 7, 719, by norm_num⟩
  · exact ⟨3, 19, 709, by norm_num⟩
  · exact ⟨3, 3, 727, by norm_num⟩
  · exact ⟨3, 5, 727, by norm_num⟩
  · exact ⟨3, 7, 727, by norm_num⟩
  · exact ⟨3, 3, 733, by norm_num⟩
  · exact ⟨3, 5, 733, by norm_num⟩
  · exact ⟨3, 7, 733, by norm_num⟩
  · exact ⟨3, 3, 739, by norm_num⟩
  · exact ⟨3, 5, 739, by norm_num⟩
  · exact ⟨3, 3, 743, by norm_num⟩
  · exact ⟨3, 5, 743, by norm_num⟩
  · exact ⟨3, 7, 743, by norm_num⟩
  · exact ⟨3, 13, 739, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 228 ≤ i) (hi : i ≤ 377) : Row i := by
  by_cases hb228 : i ≤ 242
  · exact cases228 i (by omega) hb228
  by_cases hb243 : i ≤ 257
  · exact cases243 i (by omega) hb243
  by_cases hb258 : i ≤ 272
  · exact cases258 i (by omega) hb258
  by_cases hb273 : i ≤ 287
  · exact cases273 i (by omega) hb273
  by_cases hb288 : i ≤ 302
  · exact cases288 i (by omega) hb288
  by_cases hb303 : i ≤ 317
  · exact cases303 i (by omega) hb303
  by_cases hb318 : i ≤ 332
  · exact cases318 i (by omega) hb318
  by_cases hb333 : i ≤ 347
  · exact cases333 i (by omega) hb333
  by_cases hb348 : i ≤ 362
  · exact cases348 i (by omega) hb348
  exact cases363 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0
  obtain ⟨u,huu⟩ := h0
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 2 * (n / 2) + 1 by omega] at h
