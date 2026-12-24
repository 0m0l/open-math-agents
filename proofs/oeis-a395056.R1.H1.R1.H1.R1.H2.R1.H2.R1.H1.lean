import OMAReductions.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Explicit witnesses for oeis-a395056.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.
private abbrev Row (i : ℕ) : Prop :=
  let m := 2 * i
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases229 (i : ℕ) (lo : 229 ≤ i) (hi : i ≤ 243) : Row i := by
  interval_cases i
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
  · exact ⟨5, 479, by norm_num⟩
  · exact ⟨7, 479, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases244 (i : ℕ) (lo : 244 ≤ i) (hi : i ≤ 258) : Row i := by
  interval_cases i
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
  · exact ⟨5, 509, by norm_num⟩
  · exact ⟨7, 509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases259 (i : ℕ) (lo : 259 ≤ i) (hi : i ≤ 273) : Row i := by
  interval_cases i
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
  · exact ⟨3, 541, by norm_num⟩
  · exact ⟨5, 541, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases274 (i : ℕ) (lo : 274 ≤ i) (hi : i ≤ 288) : Row i := by
  interval_cases i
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
  · exact ⟨3, 571, by norm_num⟩
  · exact ⟨5, 571, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases289 (i : ℕ) (lo : 289 ≤ i) (hi : i ≤ 303) : Row i := by
  interval_cases i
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
  · exact ⟨3, 601, by norm_num⟩
  · exact ⟨5, 601, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases304 (i : ℕ) (lo : 304 ≤ i) (hi : i ≤ 318) : Row i := by
  interval_cases i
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
  · exact ⟨3, 631, by norm_num⟩
  · exact ⟨5, 631, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases319 (i : ℕ) (lo : 319 ≤ i) (hi : i ≤ 333) : Row i := by
  interval_cases i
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
  · exact ⟨3, 661, by norm_num⟩
  · exact ⟨5, 661, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases334 (i : ℕ) (lo : 334 ≤ i) (hi : i ≤ 348) : Row i := by
  interval_cases i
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
  · exact ⟨3, 691, by norm_num⟩
  · exact ⟨5, 691, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases349 (i : ℕ) (lo : 349 ≤ i) (hi : i ≤ 363) : Row i := by
  interval_cases i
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
  · exact ⟨5, 719, by norm_num⟩
  · exact ⟨7, 719, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases364 (i : ℕ) (lo : 364 ≤ i) (hi : i ≤ 378) : Row i := by
  interval_cases i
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
  · exact ⟨3, 751, by norm_num⟩
  · exact ⟨5, 751, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 229 ≤ i) (hi : i ≤ 378) : Row i := by
  by_cases hb229 : i ≤ 243
  · exact cases229 i (by omega) hb229
  by_cases hb244 : i ≤ 258
  · exact cases244 i (by omega) hb244
  by_cases hb259 : i ≤ 273
  · exact cases259 i (by omega) hb259
  by_cases hb274 : i ≤ 288
  · exact cases274 i (by omega) hb274
  by_cases hb289 : i ≤ 303
  · exact cases289 i (by omega) hb289
  by_cases hb304 : i ≤ 318
  · exact cases304 i (by omega) hb304
  by_cases hb319 : i ≤ 333
  · exact cases319 i (by omega) hb319
  by_cases hb334 : i ≤ 348
  · exact cases334 i (by omega) hb334
  by_cases hb349 : i ≤ 363
  · exact cases349 i (by omega) hb349
  exact cases364 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu h0 h1
  obtain ⟨u,huu⟩ := h1
  have h := allCases (n / 2) (by omega) (by omega)
  unfold Row at h
  rwa [← show n = 2 * (n / 2) by omega] at h
