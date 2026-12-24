import OMAReductions.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1

-- Split i − 1 into two indices of primes in the prescribed residue classes.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, (6*a+5).Prime ∧ (6*b+5).Prime ∧ a+b+1=i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases151 (i : ℕ) (lo : 151 ≤ i) (hi : i ≤ 165) : Row i := by
  interval_cases i
  · exact ⟨3, 147, by norm_num⟩
  · exact ⟨0, 151, by norm_num⟩
  · exact ⟨1, 151, by norm_num⟩
  · exact ⟨2, 151, by norm_num⟩
  · exact ⟨0, 154, by norm_num⟩
  · exact ⟨1, 154, by norm_num⟩
  · exact ⟨0, 156, by norm_num⟩
  · exact ⟨0, 157, by norm_num⟩
  · exact ⟨0, 158, by norm_num⟩
  · exact ⟨1, 158, by norm_num⟩
  · exact ⟨2, 158, by norm_num⟩
  · exact ⟨0, 161, by norm_num⟩
  · exact ⟨0, 162, by norm_num⟩
  · exact ⟨0, 163, by norm_num⟩
  · exact ⟨1, 163, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases166 (i : ℕ) (lo : 166 ≤ i) (hi : i ≤ 180) : Row i := by
  interval_cases i
  · exact ⟨2, 163, by norm_num⟩
  · exact ⟨3, 163, by norm_num⟩
  · exact ⟨4, 163, by norm_num⟩
  · exact ⟨0, 168, by norm_num⟩
  · exact ⟨0, 169, by norm_num⟩
  · exact ⟨1, 169, by norm_num⟩
  · exact ⟨0, 171, by norm_num⟩
  · exact ⟨1, 171, by norm_num⟩
  · exact ⟨2, 171, by norm_num⟩
  · exact ⟨0, 174, by norm_num⟩
  · exact ⟨1, 174, by norm_num⟩
  · exact ⟨0, 176, by norm_num⟩
  · exact ⟨1, 176, by norm_num⟩
  · exact ⟨2, 176, by norm_num⟩
  · exact ⟨3, 176, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases181 (i : ℕ) (lo : 181 ≤ i) (hi : i ≤ 195) : Row i := by
  interval_cases i
  · exact ⟨4, 176, by norm_num⟩
  · exact ⟨0, 181, by norm_num⟩
  · exact ⟨0, 182, by norm_num⟩
  · exact ⟨0, 183, by norm_num⟩
  · exact ⟨0, 184, by norm_num⟩
  · exact ⟨1, 184, by norm_num⟩
  · exact ⟨2, 184, by norm_num⟩
  · exact ⟨3, 184, by norm_num⟩
  · exact ⟨4, 184, by norm_num⟩
  · exact ⟨6, 183, by norm_num⟩
  · exact ⟨6, 184, by norm_num⟩
  · exact ⟨0, 191, by norm_num⟩
  · exact ⟨1, 191, by norm_num⟩
  · exact ⟨0, 193, by norm_num⟩
  · exact ⟨1, 193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases196 (i : ℕ) (lo : 196 ≤ i) (hi : i ≤ 210) : Row i := by
  interval_cases i
  · exact ⟨2, 193, by norm_num⟩
  · exact ⟨0, 196, by norm_num⟩
  · exact ⟨0, 197, by norm_num⟩
  · exact ⟨0, 198, by norm_num⟩
  · exact ⟨1, 198, by norm_num⟩
  · exact ⟨2, 198, by norm_num⟩
  · exact ⟨3, 198, by norm_num⟩
  · exact ⟨0, 202, by norm_num⟩
  · exact ⟨0, 203, by norm_num⟩
  · exact ⟨0, 204, by norm_num⟩
  · exact ⟨1, 204, by norm_num⟩
  · exact ⟨2, 204, by norm_num⟩
  · exact ⟨3, 204, by norm_num⟩
  · exact ⟨4, 204, by norm_num⟩
  · exact ⟨0, 209, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases211 (i : ℕ) (lo : 211 ≤ i) (hi : i ≤ 225) : Row i := by
  interval_cases i
  · exact ⟨1, 209, by norm_num⟩
  · exact ⟨2, 209, by norm_num⟩
  · exact ⟨0, 212, by norm_num⟩
  · exact ⟨0, 213, by norm_num⟩
  · exact ⟨0, 214, by norm_num⟩
  · exact ⟨1, 214, by norm_num⟩
  · exact ⟨0, 216, by norm_num⟩
  · exact ⟨0, 217, by norm_num⟩
  · exact ⟨1, 217, by norm_num⟩
  · exact ⟨0, 219, by norm_num⟩
  · exact ⟨1, 219, by norm_num⟩
  · exact ⟨2, 219, by norm_num⟩
  · exact ⟨3, 219, by norm_num⟩
  · exact ⟨4, 219, by norm_num⟩
  · exact ⟨7, 217, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases226 (i : ℕ) (lo : 226 ≤ i) (hi : i ≤ 240) : Row i := by
  interval_cases i
  · exact ⟨6, 219, by norm_num⟩
  · exact ⟨0, 226, by norm_num⟩
  · exact ⟨0, 227, by norm_num⟩
  · exact ⟨0, 228, by norm_num⟩
  · exact ⟨1, 228, by norm_num⟩
  · exact ⟨2, 228, by norm_num⟩
  · exact ⟨3, 228, by norm_num⟩
  · exact ⟨4, 228, by norm_num⟩
  · exact ⟨6, 227, by norm_num⟩
  · exact ⟨0, 234, by norm_num⟩
  · exact ⟨1, 234, by norm_num⟩
  · exact ⟨2, 234, by norm_num⟩
  · exact ⟨0, 237, by norm_num⟩
  · exact ⟨0, 238, by norm_num⟩
  · exact ⟨0, 239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases241 (i : ℕ) (lo : 241 ≤ i) (hi : i ≤ 255) : Row i := by
  interval_cases i
  · exact ⟨1, 239, by norm_num⟩
  · exact ⟨0, 241, by norm_num⟩
  · exact ⟨1, 241, by norm_num⟩
  · exact ⟨2, 241, by norm_num⟩
  · exact ⟨3, 241, by norm_num⟩
  · exact ⟨4, 241, by norm_num⟩
  · exact ⟨0, 246, by norm_num⟩
  · exact ⟨0, 247, by norm_num⟩
  · exact ⟨0, 248, by norm_num⟩
  · exact ⟨0, 249, by norm_num⟩
  · exact ⟨1, 249, by norm_num⟩
  · exact ⟨0, 251, by norm_num⟩
  · exact ⟨1, 251, by norm_num⟩
  · exact ⟨0, 253, by norm_num⟩
  · exact ⟨1, 253, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases256 (i : ℕ) (lo : 256 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨2, 253, by norm_num⟩
  · exact ⟨3, 253, by norm_num⟩
  · exact ⟨4, 253, by norm_num⟩
  · exact ⟨0, 258, by norm_num⟩
  · exact ⟨0, 259, by norm_num⟩
  · exact ⟨1, 259, by norm_num⟩
  · exact ⟨0, 261, by norm_num⟩
  · exact ⟨1, 261, by norm_num⟩
  · exact ⟨0, 263, by norm_num⟩
  · exact ⟨1, 263, by norm_num⟩
  · exact ⟨2, 263, by norm_num⟩
  · exact ⟨0, 266, by norm_num⟩
  · exact ⟨0, 267, by norm_num⟩
  · exact ⟨0, 268, by norm_num⟩
  · exact ⟨0, 269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 285) : Row i := by
  interval_cases i
  · exact ⟨1, 269, by norm_num⟩
  · exact ⟨2, 269, by norm_num⟩
  · exact ⟨0, 272, by norm_num⟩
  · exact ⟨1, 272, by norm_num⟩
  · exact ⟨2, 272, by norm_num⟩
  · exact ⟨3, 272, by norm_num⟩
  · exact ⟨4, 272, by norm_num⟩
  · exact ⟨0, 277, by norm_num⟩
  · exact ⟨1, 277, by norm_num⟩
  · exact ⟨2, 277, by norm_num⟩
  · exact ⟨3, 277, by norm_num⟩
  · exact ⟨4, 277, by norm_num⟩
  · exact ⟨0, 282, by norm_num⟩
  · exact ⟨1, 282, by norm_num⟩
  · exact ⟨0, 284, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases286 (i : ℕ) (lo : 286 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨1, 284, by norm_num⟩
  · exact ⟨0, 286, by norm_num⟩
  · exact ⟨1, 286, by norm_num⟩
  · exact ⟨0, 288, by norm_num⟩
  · exact ⟨1, 288, by norm_num⟩
  · exact ⟨2, 288, by norm_num⟩
  · exact ⟨3, 288, by norm_num⟩
  · exact ⟨4, 288, by norm_num⟩
  · exact ⟨7, 286, by norm_num⟩
  · exact ⟨6, 288, by norm_num⟩
  · exact ⟨7, 288, by norm_num⟩
  · exact ⟨8, 288, by norm_num⟩
  · exact ⟨0, 297, by norm_num⟩
  · exact ⟨1, 297, by norm_num⟩
  · exact ⟨2, 297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 315) : Row i := by
  interval_cases i
  · exact ⟨3, 297, by norm_num⟩
  · exact ⟨0, 301, by norm_num⟩
  · exact ⟨1, 301, by norm_num⟩
  · exact ⟨0, 303, by norm_num⟩
  · exact ⟨1, 303, by norm_num⟩
  · exact ⟨2, 303, by norm_num⟩
  · exact ⟨3, 303, by norm_num⟩
  · exact ⟨0, 307, by norm_num⟩
  · exact ⟨1, 307, by norm_num⟩
  · exact ⟨2, 307, by norm_num⟩
  · exact ⟨3, 307, by norm_num⟩
  · exact ⟨0, 311, by norm_num⟩
  · exact ⟨0, 312, by norm_num⟩
  · exact ⟨1, 312, by norm_num⟩
  · exact ⟨0, 314, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases316 (i : ℕ) (lo : 316 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨1, 314, by norm_num⟩
  · exact ⟨0, 316, by norm_num⟩
  · exact ⟨0, 317, by norm_num⟩
  · exact ⟨0, 318, by norm_num⟩
  · exact ⟨1, 318, by norm_num⟩
  · exact ⟨2, 318, by norm_num⟩
  · exact ⟨0, 321, by norm_num⟩
  · exact ⟨1, 321, by norm_num⟩
  · exact ⟨2, 321, by norm_num⟩
  · exact ⟨0, 324, by norm_num⟩
  · exact ⟨1, 324, by norm_num⟩
  · exact ⟨2, 324, by norm_num⟩
  · exact ⟨3, 324, by norm_num⟩
  · exact ⟨0, 328, by norm_num⟩
  · exact ⟨0, 329, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 345) : Row i := by
  interval_cases i
  · exact ⟨1, 329, by norm_num⟩
  · exact ⟨2, 329, by norm_num⟩
  · exact ⟨0, 332, by norm_num⟩
  · exact ⟨0, 333, by norm_num⟩
  · exact ⟨1, 333, by norm_num⟩
  · exact ⟨2, 333, by norm_num⟩
  · exact ⟨3, 333, by norm_num⟩
  · exact ⟨0, 337, by norm_num⟩
  · exact ⟨1, 337, by norm_num⟩
  · exact ⟨0, 339, by norm_num⟩
  · exact ⟨1, 339, by norm_num⟩
  · exact ⟨2, 339, by norm_num⟩
  · exact ⟨3, 339, by norm_num⟩
  · exact ⟨0, 343, by norm_num⟩
  · exact ⟨0, 344, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases346 (i : ℕ) (lo : 346 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨1, 344, by norm_num⟩
  · exact ⟨0, 346, by norm_num⟩
  · exact ⟨0, 347, by norm_num⟩
  · exact ⟨1, 347, by norm_num⟩
  · exact ⟨0, 349, by norm_num⟩
  · exact ⟨1, 349, by norm_num⟩
  · exact ⟨0, 351, by norm_num⟩
  · exact ⟨1, 351, by norm_num⟩
  · exact ⟨2, 351, by norm_num⟩
  · exact ⟨0, 354, by norm_num⟩
  · exact ⟨1, 354, by norm_num⟩
  · exact ⟨0, 356, by norm_num⟩
  · exact ⟨1, 356, by norm_num⟩
  · exact ⟨0, 358, by norm_num⟩
  · exact ⟨1, 358, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 375) : Row i := by
  interval_cases i
  · exact ⟨2, 358, by norm_num⟩
  · exact ⟨3, 358, by norm_num⟩
  · exact ⟨4, 358, by norm_num⟩
  · exact ⟨7, 356, by norm_num⟩
  · exact ⟨6, 358, by norm_num⟩
  · exact ⟨7, 358, by norm_num⟩
  · exact ⟨8, 358, by norm_num⟩
  · exact ⟨0, 367, by norm_num⟩
  · exact ⟨0, 368, by norm_num⟩
  · exact ⟨1, 368, by norm_num⟩
  · exact ⟨2, 368, by norm_num⟩
  · exact ⟨3, 368, by norm_num⟩
  · exact ⟨0, 372, by norm_num⟩
  · exact ⟨0, 373, by norm_num⟩
  · exact ⟨1, 373, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases376 (i : ℕ) (lo : 376 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨2, 373, by norm_num⟩
  · exact ⟨3, 373, by norm_num⟩
  · exact ⟨0, 377, by norm_num⟩
  · exact ⟨0, 378, by norm_num⟩
  · exact ⟨1, 378, by norm_num⟩
  · exact ⟨2, 378, by norm_num⟩
  · exact ⟨3, 378, by norm_num⟩
  · exact ⟨0, 382, by norm_num⟩
  · exact ⟨1, 382, by norm_num⟩
  · exact ⟨0, 384, by norm_num⟩
  · exact ⟨1, 384, by norm_num⟩
  · exact ⟨2, 384, by norm_num⟩
  · exact ⟨3, 384, by norm_num⟩
  · exact ⟨0, 388, by norm_num⟩
  · exact ⟨0, 389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 405) : Row i := by
  interval_cases i
  · exact ⟨1, 389, by norm_num⟩
  · exact ⟨0, 391, by norm_num⟩
  · exact ⟨0, 392, by norm_num⟩
  · exact ⟨1, 392, by norm_num⟩
  · exact ⟨2, 392, by norm_num⟩
  · exact ⟨3, 392, by norm_num⟩
  · exact ⟨0, 396, by norm_num⟩
  · exact ⟨1, 396, by norm_num⟩
  · exact ⟨0, 398, by norm_num⟩
  · exact ⟨0, 399, by norm_num⟩
  · exact ⟨1, 399, by norm_num⟩
  · exact ⟨0, 401, by norm_num⟩
  · exact ⟨0, 402, by norm_num⟩
  · exact ⟨0, 403, by norm_num⟩
  · exact ⟨1, 403, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases406 (i : ℕ) (lo : 406 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨2, 403, by norm_num⟩
  · exact ⟨0, 406, by norm_num⟩
  · exact ⟨0, 407, by norm_num⟩
  · exact ⟨1, 407, by norm_num⟩
  · exact ⟨0, 409, by norm_num⟩
  · exact ⟨1, 409, by norm_num⟩
  · exact ⟨2, 409, by norm_num⟩
  · exact ⟨0, 412, by norm_num⟩
  · exact ⟨1, 412, by norm_num⟩
  · exact ⟨2, 412, by norm_num⟩
  · exact ⟨3, 412, by norm_num⟩
  · exact ⟨4, 412, by norm_num⟩
  · exact ⟨8, 409, by norm_num⟩
  · exact ⟨6, 412, by norm_num⟩
  · exact ⟨7, 412, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 435) : Row i := by
  interval_cases i
  · exact ⟨8, 412, by norm_num⟩
  · exact ⟨0, 421, by norm_num⟩
  · exact ⟨1, 421, by norm_num⟩
  · exact ⟨0, 423, by norm_num⟩
  · exact ⟨0, 424, by norm_num⟩
  · exact ⟨1, 424, by norm_num⟩
  · exact ⟨2, 424, by norm_num⟩
  · exact ⟨3, 424, by norm_num⟩
  · exact ⟨4, 424, by norm_num⟩
  · exact ⟨0, 429, by norm_num⟩
  · exact ⟨1, 429, by norm_num⟩
  · exact ⟨0, 431, by norm_num⟩
  · exact ⟨1, 431, by norm_num⟩
  · exact ⟨2, 431, by norm_num⟩
  · exact ⟨0, 434, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases436 (i : ℕ) (lo : 436 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨1, 434, by norm_num⟩
  · exact ⟨0, 436, by norm_num⟩
  · exact ⟨1, 436, by norm_num⟩
  · exact ⟨0, 438, by norm_num⟩
  · exact ⟨1, 438, by norm_num⟩
  · exact ⟨2, 438, by norm_num⟩
  · exact ⟨3, 438, by norm_num⟩
  · exact ⟨0, 442, by norm_num⟩
  · exact ⟨0, 443, by norm_num⟩
  · exact ⟨1, 443, by norm_num⟩
  · exact ⟨2, 443, by norm_num⟩
  · exact ⟨3, 443, by norm_num⟩
  · exact ⟨0, 447, by norm_num⟩
  · exact ⟨0, 448, by norm_num⟩
  · exact ⟨0, 449, by norm_num⟩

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

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi _
  exact allCases n (by omega) hhi
