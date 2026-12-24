import OMAReductions.R_oeis_a240233_R2_H2_R1_H2_R1

-- Three primes in progression with prescribed spacing 6i.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p+6*i) ∧ Nat.Prime (p+12*i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6151 (i : ℕ) (lo : 6151 ≤ i) (hi : i ≤ 6162) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨127, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨499, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6163 (i : ℕ) (lo : 6163 ≤ i) (hi : i ≤ 6174) : Row i := by
  interval_cases i
  · exact ⟨43, by norm_num⟩
  · exact ⟨103, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6175 (i : ℕ) (lo : 6175 ≤ i) (hi : i ≤ 6186) : Row i := by
  interval_cases i
  · exact ⟨67, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨317, by norm_num⟩
  · exact ⟨241, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨149, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨421, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6187 (i : ℕ) (lo : 6187 ≤ i) (hi : i ≤ 6198) : Row i := by
  interval_cases i
  · exact ⟨67, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨89, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨151, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6199 (i : ℕ) (lo : 6199 ≤ i) (hi : i ≤ 6210) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨83, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6211 (i : ℕ) (lo : 6211 ≤ i) (hi : i ≤ 6222) : Row i := by
  interval_cases i
  · exact ⟨41, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨191, by norm_num⟩
  · exact ⟨157, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6223 (i : ℕ) (lo : 6223 ≤ i) (hi : i ≤ 6234) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨19, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6235 (i : ℕ) (lo : 6235 ≤ i) (hi : i ≤ 6246) : Row i := by
  interval_cases i
  · exact ⟨37, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨83, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6247 (i : ℕ) (lo : 6247 ≤ i) (hi : i ≤ 6258) : Row i := by
  interval_cases i
  · exact ⟨47, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨383, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨239, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6259 (i : ℕ) (lo : 6259 ≤ i) (hi : i ≤ 6270) : Row i := by
  interval_cases i
  · exact ⟨53, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨79, by norm_num⟩
  · exact ⟨13, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6271 (i : ℕ) (lo : 6271 ≤ i) (hi : i ≤ 6282) : Row i := by
  interval_cases i
  · exact ⟨17, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨191, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨151, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6283 (i : ℕ) (lo : 6283 ≤ i) (hi : i ≤ 6294) : Row i := by
  interval_cases i
  · exact ⟨83, by norm_num⟩
  · exact ⟨149, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨83, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6295 (i : ℕ) (lo : 6295 ≤ i) (hi : i ≤ 6306) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨89, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6307 (i : ℕ) (lo : 6307 ≤ i) (hi : i ≤ 6318) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨139, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨109, by norm_num⟩
  · exact ⟨331, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6319 (i : ℕ) (lo : 6319 ≤ i) (hi : i ≤ 6330) : Row i := by
  interval_cases i
  · exact ⟨139, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨127, by norm_num⟩
  · exact ⟨107, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨7, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6331 (i : ℕ) (lo : 6331 ≤ i) (hi : i ≤ 6342) : Row i := by
  interval_cases i
  · exact ⟨7, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨151, by norm_num⟩
  · exact ⟨149, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨233, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨149, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6343 (i : ℕ) (lo : 6343 ≤ i) (hi : i ≤ 6354) : Row i := by
  interval_cases i
  · exact ⟨173, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨47, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨443, by norm_num⟩
  · exact ⟨193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6355 (i : ℕ) (lo : 6355 ≤ i) (hi : i ≤ 6366) : Row i := by
  interval_cases i
  · exact ⟨23, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨71, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6367 (i : ℕ) (lo : 6367 ≤ i) (hi : i ≤ 6378) : Row i := by
  interval_cases i
  · exact ⟨17, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨5, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6379 (i : ℕ) (lo : 6379 ≤ i) (hi : i ≤ 6390) : Row i := by
  interval_cases i
  · exact ⟨13, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨359, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨113, by norm_num⟩
  · exact ⟨37, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6391 (i : ℕ) (lo : 6391 ≤ i) (hi : i ≤ 6402) : Row i := by
  interval_cases i
  · exact ⟨5, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨103, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨167, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨137, by norm_num⟩
  · exact ⟨47, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6403 (i : ℕ) (lo : 6403 ≤ i) (hi : i ≤ 6414) : Row i := by
  interval_cases i
  · exact ⟨83, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨23, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨59, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨137, by norm_num⟩
  · exact ⟨97, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨73, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6415 (i : ℕ) (lo : 6415 ≤ i) (hi : i ≤ 6426) : Row i := by
  interval_cases i
  · exact ⟨11, by norm_num⟩
  · exact ⟨251, by norm_num⟩
  · exact ⟨137, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6427 (i : ℕ) (lo : 6427 ≤ i) (hi : i ≤ 6438) : Row i := by
  interval_cases i
  · exact ⟨47, by norm_num⟩
  · exact ⟨101, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨11, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases6439 (i : ℕ) (lo : 6439 ≤ i) (hi : i ≤ 6450) : Row i := by
  interval_cases i
  · exact ⟨79, by norm_num⟩
  · exact ⟨11, by norm_num⟩
  · exact ⟨31, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨53, by norm_num⟩
  · exact ⟨103, by norm_num⟩
  · exact ⟨7, by norm_num⟩
  · exact ⟨17, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨41, by norm_num⟩
  · exact ⟨29, by norm_num⟩
  · exact ⟨47, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 6151 ≤ i) (hi : i ≤ 6450) : Row i := by
  by_cases hb6151 : i ≤ 6162
  · exact cases6151 i (by omega) hb6151
  by_cases hb6163 : i ≤ 6174
  · exact cases6163 i (by omega) hb6163
  by_cases hb6175 : i ≤ 6186
  · exact cases6175 i (by omega) hb6175
  by_cases hb6187 : i ≤ 6198
  · exact cases6187 i (by omega) hb6187
  by_cases hb6199 : i ≤ 6210
  · exact cases6199 i (by omega) hb6199
  by_cases hb6211 : i ≤ 6222
  · exact cases6211 i (by omega) hb6211
  by_cases hb6223 : i ≤ 6234
  · exact cases6223 i (by omega) hb6223
  by_cases hb6235 : i ≤ 6246
  · exact cases6235 i (by omega) hb6235
  by_cases hb6247 : i ≤ 6258
  · exact cases6247 i (by omega) hb6247
  by_cases hb6259 : i ≤ 6270
  · exact cases6259 i (by omega) hb6259
  by_cases hb6271 : i ≤ 6282
  · exact cases6271 i (by omega) hb6271
  by_cases hb6283 : i ≤ 6294
  · exact cases6283 i (by omega) hb6283
  by_cases hb6295 : i ≤ 6306
  · exact cases6295 i (by omega) hb6295
  by_cases hb6307 : i ≤ 6318
  · exact cases6307 i (by omega) hb6307
  by_cases hb6319 : i ≤ 6330
  · exact cases6319 i (by omega) hb6319
  by_cases hb6331 : i ≤ 6342
  · exact cases6331 i (by omega) hb6331
  by_cases hb6343 : i ≤ 6354
  · exact cases6343 i (by omega) hb6343
  by_cases hb6355 : i ≤ 6366
  · exact cases6355 i (by omega) hb6355
  by_cases hb6367 : i ≤ 6378
  · exact cases6367 i (by omega) hb6367
  by_cases hb6379 : i ≤ 6390
  · exact cases6379 i (by omega) hb6379
  by_cases hb6391 : i ≤ 6402
  · exact cases6391 i (by omega) hb6391
  by_cases hb6403 : i ≤ 6414
  · exact cases6403 i (by omega) hb6403
  by_cases hb6415 : i ≤ 6426
  · exact cases6415 i (by omega) hb6415
  by_cases hb6427 : i ≤ 6438
  · exact cases6427 i (by omega) hb6427
  exact cases6439 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a240233_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
