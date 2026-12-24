import OMAReductions.R_oeis_a152522_R1_H1_R1_H2_R1_H2_R1

-- Use two primes of the form 6a + 1.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, Nat.Prime (6*a+1) ∧ Nat.Prime (6*b+1) ∧ a+b=i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨5, 146, by norm_num⟩
  · exact ⟨1, 151, by norm_num⟩
  · exact ⟨2, 151, by norm_num⟩
  · exact ⟨1, 153, by norm_num⟩
  · exact ⟨2, 153, by norm_num⟩
  · exact ⟨3, 153, by norm_num⟩
  · exact ⟨1, 156, by norm_num⟩
  · exact ⟨2, 156, by norm_num⟩
  · exact ⟨3, 156, by norm_num⟩
  · exact ⟨7, 153, by norm_num⟩
  · exact ⟨5, 156, by norm_num⟩
  · exact ⟨1, 161, by norm_num⟩
  · exact ⟨2, 161, by norm_num⟩
  · exact ⟨3, 161, by norm_num⟩
  · exact ⟨12, 153, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨1, 165, by norm_num⟩
  · exact ⟨1, 166, by norm_num⟩
  · exact ⟨2, 166, by norm_num⟩
  · exact ⟨1, 168, by norm_num⟩
  · exact ⟨2, 168, by norm_num⟩
  · exact ⟨1, 170, by norm_num⟩
  · exact ⟨2, 170, by norm_num⟩
  · exact ⟨1, 172, by norm_num⟩
  · exact ⟨1, 173, by norm_num⟩
  · exact ⟨2, 173, by norm_num⟩
  · exact ⟨1, 175, by norm_num⟩
  · exact ⟨2, 175, by norm_num⟩
  · exact ⟨1, 177, by norm_num⟩
  · exact ⟨1, 178, by norm_num⟩
  · exact ⟨2, 178, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨3, 178, by norm_num⟩
  · exact ⟨1, 181, by norm_num⟩
  · exact ⟨1, 182, by norm_num⟩
  · exact ⟨2, 182, by norm_num⟩
  · exact ⟨3, 182, by norm_num⟩
  · exact ⟨5, 181, by norm_num⟩
  · exact ⟨1, 186, by norm_num⟩
  · exact ⟨1, 187, by norm_num⟩
  · exact ⟨1, 188, by norm_num⟩
  · exact ⟨2, 188, by norm_num⟩
  · exact ⟨3, 188, by norm_num⟩
  · exact ⟨5, 187, by norm_num⟩
  · exact ⟨1, 192, by norm_num⟩
  · exact ⟨2, 192, by norm_num⟩
  · exact ⟨3, 192, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨1, 195, by norm_num⟩
  · exact ⟨2, 195, by norm_num⟩
  · exact ⟨3, 195, by norm_num⟩
  · exact ⟨7, 192, by norm_num⟩
  · exact ⟨5, 195, by norm_num⟩
  · exact ⟨1, 200, by norm_num⟩
  · exact ⟨2, 200, by norm_num⟩
  · exact ⟨1, 202, by norm_num⟩
  · exact ⟨2, 202, by norm_num⟩
  · exact ⟨3, 202, by norm_num⟩
  · exact ⟨1, 205, by norm_num⟩
  · exact ⟨1, 206, by norm_num⟩
  · exact ⟨2, 206, by norm_num⟩
  · exact ⟨1, 208, by norm_num⟩
  · exact ⟨2, 208, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨3, 208, by norm_num⟩
  · exact ⟨6, 206, by norm_num⟩
  · exact ⟨5, 208, by norm_num⟩
  · exact ⟨1, 213, by norm_num⟩
  · exact ⟨2, 213, by norm_num⟩
  · exact ⟨1, 215, by norm_num⟩
  · exact ⟨1, 216, by norm_num⟩
  · exact ⟨1, 217, by norm_num⟩
  · exact ⟨2, 217, by norm_num⟩
  · exact ⟨3, 217, by norm_num⟩
  · exact ⟨1, 220, by norm_num⟩
  · exact ⟨1, 221, by norm_num⟩
  · exact ⟨2, 221, by norm_num⟩
  · exact ⟨3, 221, by norm_num⟩
  · exact ⟨5, 220, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨5, 221, by norm_num⟩
  · exact ⟨6, 221, by norm_num⟩
  · exact ⟨7, 221, by norm_num⟩
  · exact ⟨12, 217, by norm_num⟩
  · exact ⟨10, 220, by norm_num⟩
  · exact ⟨1, 230, by norm_num⟩
  · exact ⟨2, 230, by norm_num⟩
  · exact ⟨3, 230, by norm_num⟩
  · exact ⟨1, 233, by norm_num⟩
  · exact ⟨2, 233, by norm_num⟩
  · exact ⟨3, 233, by norm_num⟩
  · exact ⟨7, 230, by norm_num⟩
  · exact ⟨1, 237, by norm_num⟩
  · exact ⟨1, 238, by norm_num⟩
  · exact ⟨2, 238, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨3, 238, by norm_num⟩
  · exact ⟨1, 241, by norm_num⟩
  · exact ⟨1, 242, by norm_num⟩
  · exact ⟨1, 243, by norm_num⟩
  · exact ⟨2, 243, by norm_num⟩
  · exact ⟨1, 245, by norm_num⟩
  · exact ⟨2, 245, by norm_num⟩
  · exact ⟨1, 247, by norm_num⟩
  · exact ⟨1, 248, by norm_num⟩
  · exact ⟨2, 248, by norm_num⟩
  · exact ⟨3, 248, by norm_num⟩
  · exact ⟨5, 247, by norm_num⟩
  · exact ⟨5, 248, by norm_num⟩
  · exact ⟨6, 248, by norm_num⟩
  · exact ⟨7, 248, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨1, 255, by norm_num⟩
  · exact ⟨2, 255, by norm_num⟩
  · exact ⟨1, 257, by norm_num⟩
  · exact ⟨1, 258, by norm_num⟩
  · exact ⟨2, 258, by norm_num⟩
  · exact ⟨3, 258, by norm_num⟩
  · exact ⟨1, 261, by norm_num⟩
  · exact ⟨2, 261, by norm_num⟩
  · exact ⟨1, 263, by norm_num⟩
  · exact ⟨2, 263, by norm_num⟩
  · exact ⟨3, 263, by norm_num⟩
  · exact ⟨1, 266, by norm_num⟩
  · exact ⟨2, 266, by norm_num⟩
  · exact ⟨1, 268, by norm_num⟩
  · exact ⟨2, 268, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨1, 270, by norm_num⟩
  · exact ⟨1, 271, by norm_num⟩
  · exact ⟨2, 271, by norm_num⟩
  · exact ⟨3, 271, by norm_num⟩
  · exact ⟨5, 270, by norm_num⟩
  · exact ⟨5, 271, by norm_num⟩
  · exact ⟨1, 276, by norm_num⟩
  · exact ⟨1, 277, by norm_num⟩
  · exact ⟨1, 278, by norm_num⟩
  · exact ⟨2, 278, by norm_num⟩
  · exact ⟨3, 278, by norm_num⟩
  · exact ⟨5, 277, by norm_num⟩
  · exact ⟨1, 282, by norm_num⟩
  · exact ⟨1, 283, by norm_num⟩
  · exact ⟨2, 283, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨3, 283, by norm_num⟩
  · exact ⟨5, 282, by norm_num⟩
  · exact ⟨1, 287, by norm_num⟩
  · exact ⟨2, 287, by norm_num⟩
  · exact ⟨3, 287, by norm_num⟩
  · exact ⟨1, 290, by norm_num⟩
  · exact ⟨1, 291, by norm_num⟩
  · exact ⟨1, 292, by norm_num⟩
  · exact ⟨1, 293, by norm_num⟩
  · exact ⟨2, 293, by norm_num⟩
  · exact ⟨3, 293, by norm_num⟩
  · exact ⟨1, 296, by norm_num⟩
  · exact ⟨1, 297, by norm_num⟩
  · exact ⟨1, 298, by norm_num⟩
  · exact ⟨2, 298, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨1, 300, by norm_num⟩
  · exact ⟨2, 300, by norm_num⟩
  · exact ⟨3, 300, by norm_num⟩
  · exact ⟨6, 298, by norm_num⟩
  · exact ⟨5, 300, by norm_num⟩
  · exact ⟨1, 305, by norm_num⟩
  · exact ⟨2, 305, by norm_num⟩
  · exact ⟨3, 305, by norm_num⟩
  · exact ⟨11, 298, by norm_num⟩
  · exact ⟨5, 305, by norm_num⟩
  · exact ⟨1, 310, by norm_num⟩
  · exact ⟨1, 311, by norm_num⟩
  · exact ⟨1, 312, by norm_num⟩
  · exact ⟨1, 313, by norm_num⟩
  · exact ⟨2, 313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨3, 313, by norm_num⟩
  · exact ⟨5, 312, by norm_num⟩
  · exact ⟨5, 313, by norm_num⟩
  · exact ⟨6, 313, by norm_num⟩
  · exact ⟨7, 313, by norm_num⟩
  · exact ⟨10, 311, by norm_num⟩
  · exact ⟨10, 312, by norm_num⟩
  · exact ⟨1, 322, by norm_num⟩
  · exact ⟨2, 322, by norm_num⟩
  · exact ⟨3, 322, by norm_num⟩
  · exact ⟨1, 325, by norm_num⟩
  · exact ⟨2, 325, by norm_num⟩
  · exact ⟨3, 325, by norm_num⟩
  · exact ⟨7, 322, by norm_num⟩
  · exact ⟨5, 325, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨6, 325, by norm_num⟩
  · exact ⟨1, 331, by norm_num⟩
  · exact ⟨1, 332, by norm_num⟩
  · exact ⟨1, 333, by norm_num⟩
  · exact ⟨2, 333, by norm_num⟩
  · exact ⟨1, 335, by norm_num⟩
  · exact ⟨1, 336, by norm_num⟩
  · exact ⟨2, 336, by norm_num⟩
  · exact ⟨1, 338, by norm_num⟩
  · exact ⟨2, 338, by norm_num⟩
  · exact ⟨3, 338, by norm_num⟩
  · exact ⟨6, 336, by norm_num⟩
  · exact ⟨1, 342, by norm_num⟩
  · exact ⟨2, 342, by norm_num⟩
  · exact ⟨3, 342, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨10, 336, by norm_num⟩
  · exact ⟨5, 342, by norm_num⟩
  · exact ⟨1, 347, by norm_num⟩
  · exact ⟨1, 348, by norm_num⟩
  · exact ⟨2, 348, by norm_num⟩
  · exact ⟨3, 348, by norm_num⟩
  · exact ⟨5, 347, by norm_num⟩
  · exact ⟨1, 352, by norm_num⟩
  · exact ⟨2, 352, by norm_num⟩
  · exact ⟨3, 352, by norm_num⟩
  · exact ⟨1, 355, by norm_num⟩
  · exact ⟨1, 356, by norm_num⟩
  · exact ⟨1, 357, by norm_num⟩
  · exact ⟨2, 357, by norm_num⟩
  · exact ⟨3, 357, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨1, 360, by norm_num⟩
  · exact ⟨2, 360, by norm_num⟩
  · exact ⟨3, 360, by norm_num⟩
  · exact ⟨1, 363, by norm_num⟩
  · exact ⟨2, 363, by norm_num⟩
  · exact ⟨3, 363, by norm_num⟩
  · exact ⟨7, 360, by norm_num⟩
  · exact ⟨1, 367, by norm_num⟩
  · exact ⟨2, 367, by norm_num⟩
  · exact ⟨3, 367, by norm_num⟩
  · exact ⟨1, 370, by norm_num⟩
  · exact ⟨2, 370, by norm_num⟩
  · exact ⟨3, 370, by norm_num⟩
  · exact ⟨1, 373, by norm_num⟩
  · exact ⟨2, 373, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases376 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨1, 375, by norm_num⟩
  · exact ⟨2, 375, by norm_num⟩
  · exact ⟨3, 375, by norm_num⟩
  · exact ⟨1, 378, by norm_num⟩
  · exact ⟨2, 378, by norm_num⟩
  · exact ⟨1, 380, by norm_num⟩
  · exact ⟨1, 381, by norm_num⟩
  · exact ⟨1, 382, by norm_num⟩
  · exact ⟨2, 382, by norm_num⟩
  · exact ⟨3, 382, by norm_num⟩
  · exact ⟨1, 385, by norm_num⟩
  · exact ⟨2, 385, by norm_num⟩
  · exact ⟨3, 385, by norm_num⟩
  · exact ⟨7, 382, by norm_num⟩
  · exact ⟨5, 385, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 405) : Row i := by
  interval_cases i
  · exact ⟨1, 390, by norm_num⟩
  · exact ⟨1, 391, by norm_num⟩
  · exact ⟨2, 391, by norm_num⟩
  · exact ⟨3, 391, by norm_num⟩
  · exact ⟨5, 390, by norm_num⟩
  · exact ⟨1, 395, by norm_num⟩
  · exact ⟨1, 396, by norm_num⟩
  · exact ⟨1, 397, by norm_num⟩
  · exact ⟨1, 398, by norm_num⟩
  · exact ⟨2, 398, by norm_num⟩
  · exact ⟨3, 398, by norm_num⟩
  · exact ⟨5, 397, by norm_num⟩
  · exact ⟨5, 398, by norm_num⟩
  · exact ⟨6, 398, by norm_num⟩
  · exact ⟨7, 398, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases406 (i : ℕ) (lo : 406 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨10, 396, by norm_num⟩
  · exact ⟨1, 406, by norm_num⟩
  · exact ⟨2, 406, by norm_num⟩
  · exact ⟨3, 406, by norm_num⟩
  · exact ⟨12, 398, by norm_num⟩
  · exact ⟨5, 406, by norm_num⟩
  · exact ⟨1, 411, by norm_num⟩
  · exact ⟨1, 412, by norm_num⟩
  · exact ⟨2, 412, by norm_num⟩
  · exact ⟨3, 412, by norm_num⟩
  · exact ⟨5, 411, by norm_num⟩
  · exact ⟨5, 412, by norm_num⟩
  · exact ⟨1, 417, by norm_num⟩
  · exact ⟨2, 417, by norm_num⟩
  · exact ⟨3, 417, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 435) : Row i := by
  interval_cases i
  · exact ⟨1, 420, by norm_num⟩
  · exact ⟨2, 420, by norm_num⟩
  · exact ⟨3, 420, by norm_num⟩
  · exact ⟨1, 423, by norm_num⟩
  · exact ⟨2, 423, by norm_num⟩
  · exact ⟨1, 425, by norm_num⟩
  · exact ⟨1, 426, by norm_num⟩
  · exact ⟨2, 426, by norm_num⟩
  · exact ⟨3, 426, by norm_num⟩
  · exact ⟨5, 425, by norm_num⟩
  · exact ⟨5, 426, by norm_num⟩
  · exact ⟨6, 426, by norm_num⟩
  · exact ⟨1, 432, by norm_num⟩
  · exact ⟨2, 432, by norm_num⟩
  · exact ⟨3, 432, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases436 (i : ℕ) (lo : 436 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨10, 426, by norm_num⟩
  · exact ⟨1, 436, by norm_num⟩
  · exact ⟨2, 436, by norm_num⟩
  · exact ⟨3, 436, by norm_num⟩
  · exact ⟨17, 423, by norm_num⟩
  · exact ⟨5, 436, by norm_num⟩
  · exact ⟨1, 441, by norm_num⟩
  · exact ⟨2, 441, by norm_num⟩
  · exact ⟨1, 443, by norm_num⟩
  · exact ⟨2, 443, by norm_num⟩
  · exact ⟨1, 445, by norm_num⟩
  · exact ⟨1, 446, by norm_num⟩
  · exact ⟨1, 447, by norm_num⟩
  · exact ⟨1, 448, by norm_num⟩
  · exact ⟨2, 448, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 450) : Row i := by
  by_cases hb151 : i ≤ 165
  · exact cases151 i (by omega) hb151
  by_cases hb166 : i ≤ 180
  · exact cases166 i (by omega) hb166
  by_cases hb181 : i ≤ 195
  · exact cases181 i (by omega) hb181
  by_cases hb196 : i ≤ 210
  · exact cases196 i (by omega) hb196
  by_cases hb211 : i ≤ 225
  · exact cases211 i (by omega) hb211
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
  by_cases hb361 : i ≤ 375
  · exact cases361 i (by omega) hb361
  by_cases hb376 : i ≤ 390
  · exact cases376 i (by omega) hb376
  by_cases hb391 : i ≤ 405
  · exact cases391 i (by omega) hb391
  by_cases hb406 : i ≤ 420
  · exact cases406 i (by omega) hb406
  by_cases hb421 : i ≤ 435
  · exact cases421 i (by omega) hb421
  exact cases436 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
