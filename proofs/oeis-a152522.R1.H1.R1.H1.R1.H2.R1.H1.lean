import OMAReductions.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1

-- Split i − 1 into two indices of primes in the prescribed residue classes.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, (6*a+1).Prime ∧ (6*b+5).Prime ∧ a+b+1=i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases152 (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 166) : Row i := by
  interval_cases i
  · exact ⟨5, 146, by norm_num⟩
  · exact ⟨1, 151, by norm_num⟩
  · exact ⟨2, 151, by norm_num⟩
  · exact ⟨3, 151, by norm_num⟩
  · exact ⟨1, 154, by norm_num⟩
  · exact ⟨2, 154, by norm_num⟩
  · exact ⟨1, 156, by norm_num⟩
  · exact ⟨1, 157, by norm_num⟩
  · exact ⟨1, 158, by norm_num⟩
  · exact ⟨2, 158, by norm_num⟩
  · exact ⟨3, 158, by norm_num⟩
  · exact ⟨1, 161, by norm_num⟩
  · exact ⟨1, 162, by norm_num⟩
  · exact ⟨1, 163, by norm_num⟩
  · exact ⟨2, 163, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases167 (i : ℕ) (lo : 167 ≤ i) (hi : i ≤ 181) : Row i := by
  interval_cases i
  · exact ⟨3, 163, by norm_num⟩
  · exact ⟨5, 162, by norm_num⟩
  · exact ⟨5, 163, by norm_num⟩
  · exact ⟨1, 168, by norm_num⟩
  · exact ⟨1, 169, by norm_num⟩
  · exact ⟨2, 169, by norm_num⟩
  · exact ⟨1, 171, by norm_num⟩
  · exact ⟨2, 171, by norm_num⟩
  · exact ⟨3, 171, by norm_num⟩
  · exact ⟨1, 174, by norm_num⟩
  · exact ⟨2, 174, by norm_num⟩
  · exact ⟨1, 176, by norm_num⟩
  · exact ⟨2, 176, by norm_num⟩
  · exact ⟨3, 176, by norm_num⟩
  · exact ⟨6, 174, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases182 (i : ℕ) (lo : 182 ≤ i) (hi : i ≤ 196) : Row i := by
  interval_cases i
  · exact ⟨5, 176, by norm_num⟩
  · exact ⟨1, 181, by norm_num⟩
  · exact ⟨1, 182, by norm_num⟩
  · exact ⟨1, 183, by norm_num⟩
  · exact ⟨1, 184, by norm_num⟩
  · exact ⟨2, 184, by norm_num⟩
  · exact ⟨3, 184, by norm_num⟩
  · exact ⟨5, 183, by norm_num⟩
  · exact ⟨5, 184, by norm_num⟩
  · exact ⟨6, 184, by norm_num⟩
  · exact ⟨7, 184, by norm_num⟩
  · exact ⟨1, 191, by norm_num⟩
  · exact ⟨2, 191, by norm_num⟩
  · exact ⟨1, 193, by norm_num⟩
  · exact ⟨2, 193, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases197 (i : ℕ) (lo : 197 ≤ i) (hi : i ≤ 211) : Row i := by
  interval_cases i
  · exact ⟨3, 193, by norm_num⟩
  · exact ⟨1, 196, by norm_num⟩
  · exact ⟨1, 197, by norm_num⟩
  · exact ⟨1, 198, by norm_num⟩
  · exact ⟨2, 198, by norm_num⟩
  · exact ⟨3, 198, by norm_num⟩
  · exact ⟨5, 197, by norm_num⟩
  · exact ⟨1, 202, by norm_num⟩
  · exact ⟨1, 203, by norm_num⟩
  · exact ⟨1, 204, by norm_num⟩
  · exact ⟨2, 204, by norm_num⟩
  · exact ⟨3, 204, by norm_num⟩
  · exact ⟨5, 203, by norm_num⟩
  · exact ⟨5, 204, by norm_num⟩
  · exact ⟨1, 209, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases212 (i : ℕ) (lo : 212 ≤ i) (hi : i ≤ 226) : Row i := by
  interval_cases i
  · exact ⟨2, 209, by norm_num⟩
  · exact ⟨3, 209, by norm_num⟩
  · exact ⟨1, 212, by norm_num⟩
  · exact ⟨1, 213, by norm_num⟩
  · exact ⟨1, 214, by norm_num⟩
  · exact ⟨2, 214, by norm_num⟩
  · exact ⟨1, 216, by norm_num⟩
  · exact ⟨1, 217, by norm_num⟩
  · exact ⟨2, 217, by norm_num⟩
  · exact ⟨1, 219, by norm_num⟩
  · exact ⟨2, 219, by norm_num⟩
  · exact ⟨3, 219, by norm_num⟩
  · exact ⟨6, 217, by norm_num⟩
  · exact ⟨5, 219, by norm_num⟩
  · exact ⟨6, 219, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases227 (i : ℕ) (lo : 227 ≤ i) (hi : i ≤ 241) : Row i := by
  interval_cases i
  · exact ⟨7, 219, by norm_num⟩
  · exact ⟨1, 226, by norm_num⟩
  · exact ⟨1, 227, by norm_num⟩
  · exact ⟨1, 228, by norm_num⟩
  · exact ⟨2, 228, by norm_num⟩
  · exact ⟨3, 228, by norm_num⟩
  · exact ⟨5, 227, by norm_num⟩
  · exact ⟨5, 228, by norm_num⟩
  · exact ⟨6, 228, by norm_num⟩
  · exact ⟨1, 234, by norm_num⟩
  · exact ⟨2, 234, by norm_num⟩
  · exact ⟨3, 234, by norm_num⟩
  · exact ⟨1, 237, by norm_num⟩
  · exact ⟨1, 238, by norm_num⟩
  · exact ⟨1, 239, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases242 (i : ℕ) (lo : 242 ≤ i) (hi : i ≤ 256) : Row i := by
  interval_cases i
  · exact ⟨2, 239, by norm_num⟩
  · exact ⟨1, 241, by norm_num⟩
  · exact ⟨2, 241, by norm_num⟩
  · exact ⟨3, 241, by norm_num⟩
  · exact ⟨6, 239, by norm_num⟩
  · exact ⟨5, 241, by norm_num⟩
  · exact ⟨1, 246, by norm_num⟩
  · exact ⟨1, 247, by norm_num⟩
  · exact ⟨1, 248, by norm_num⟩
  · exact ⟨1, 249, by norm_num⟩
  · exact ⟨2, 249, by norm_num⟩
  · exact ⟨1, 251, by norm_num⟩
  · exact ⟨2, 251, by norm_num⟩
  · exact ⟨1, 253, by norm_num⟩
  · exact ⟨2, 253, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases257 (i : ℕ) (lo : 257 ≤ i) (hi : i ≤ 271) : Row i := by
  interval_cases i
  · exact ⟨3, 253, by norm_num⟩
  · exact ⟨6, 251, by norm_num⟩
  · exact ⟨5, 253, by norm_num⟩
  · exact ⟨1, 258, by norm_num⟩
  · exact ⟨1, 259, by norm_num⟩
  · exact ⟨2, 259, by norm_num⟩
  · exact ⟨1, 261, by norm_num⟩
  · exact ⟨2, 261, by norm_num⟩
  · exact ⟨1, 263, by norm_num⟩
  · exact ⟨2, 263, by norm_num⟩
  · exact ⟨3, 263, by norm_num⟩
  · exact ⟨1, 266, by norm_num⟩
  · exact ⟨1, 267, by norm_num⟩
  · exact ⟨1, 268, by norm_num⟩
  · exact ⟨1, 269, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases272 (i : ℕ) (lo : 272 ≤ i) (hi : i ≤ 286) : Row i := by
  interval_cases i
  · exact ⟨2, 269, by norm_num⟩
  · exact ⟨3, 269, by norm_num⟩
  · exact ⟨1, 272, by norm_num⟩
  · exact ⟨2, 272, by norm_num⟩
  · exact ⟨3, 272, by norm_num⟩
  · exact ⟨7, 269, by norm_num⟩
  · exact ⟨5, 272, by norm_num⟩
  · exact ⟨1, 277, by norm_num⟩
  · exact ⟨2, 277, by norm_num⟩
  · exact ⟨3, 277, by norm_num⟩
  · exact ⟨12, 269, by norm_num⟩
  · exact ⟨5, 277, by norm_num⟩
  · exact ⟨1, 282, by norm_num⟩
  · exact ⟨2, 282, by norm_num⟩
  · exact ⟨1, 284, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases287 (i : ℕ) (lo : 287 ≤ i) (hi : i ≤ 301) : Row i := by
  interval_cases i
  · exact ⟨2, 284, by norm_num⟩
  · exact ⟨1, 286, by norm_num⟩
  · exact ⟨2, 286, by norm_num⟩
  · exact ⟨1, 288, by norm_num⟩
  · exact ⟨2, 288, by norm_num⟩
  · exact ⟨3, 288, by norm_num⟩
  · exact ⟨6, 286, by norm_num⟩
  · exact ⟨5, 288, by norm_num⟩
  · exact ⟨6, 288, by norm_num⟩
  · exact ⟨7, 288, by norm_num⟩
  · exact ⟨10, 286, by norm_num⟩
  · exact ⟨11, 286, by norm_num⟩
  · exact ⟨1, 297, by norm_num⟩
  · exact ⟨2, 297, by norm_num⟩
  · exact ⟨3, 297, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases302 (i : ℕ) (lo : 302 ≤ i) (hi : i ≤ 316) : Row i := by
  interval_cases i
  · exact ⟨13, 288, by norm_num⟩
  · exact ⟨1, 301, by norm_num⟩
  · exact ⟨2, 301, by norm_num⟩
  · exact ⟨1, 303, by norm_num⟩
  · exact ⟨2, 303, by norm_num⟩
  · exact ⟨3, 303, by norm_num⟩
  · exact ⟨6, 301, by norm_num⟩
  · exact ⟨1, 307, by norm_num⟩
  · exact ⟨2, 307, by norm_num⟩
  · exact ⟨3, 307, by norm_num⟩
  · exact ⟨10, 301, by norm_num⟩
  · exact ⟨1, 311, by norm_num⟩
  · exact ⟨1, 312, by norm_num⟩
  · exact ⟨2, 312, by norm_num⟩
  · exact ⟨1, 314, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases317 (i : ℕ) (lo : 317 ≤ i) (hi : i ≤ 331) : Row i := by
  interval_cases i
  · exact ⟨2, 314, by norm_num⟩
  · exact ⟨1, 316, by norm_num⟩
  · exact ⟨1, 317, by norm_num⟩
  · exact ⟨1, 318, by norm_num⟩
  · exact ⟨2, 318, by norm_num⟩
  · exact ⟨3, 318, by norm_num⟩
  · exact ⟨1, 321, by norm_num⟩
  · exact ⟨2, 321, by norm_num⟩
  · exact ⟨3, 321, by norm_num⟩
  · exact ⟨1, 324, by norm_num⟩
  · exact ⟨2, 324, by norm_num⟩
  · exact ⟨3, 324, by norm_num⟩
  · exact ⟨7, 321, by norm_num⟩
  · exact ⟨1, 328, by norm_num⟩
  · exact ⟨1, 329, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases332 (i : ℕ) (lo : 332 ≤ i) (hi : i ≤ 346) : Row i := by
  interval_cases i
  · exact ⟨2, 329, by norm_num⟩
  · exact ⟨3, 329, by norm_num⟩
  · exact ⟨1, 332, by norm_num⟩
  · exact ⟨1, 333, by norm_num⟩
  · exact ⟨2, 333, by norm_num⟩
  · exact ⟨3, 333, by norm_num⟩
  · exact ⟨5, 332, by norm_num⟩
  · exact ⟨1, 337, by norm_num⟩
  · exact ⟨2, 337, by norm_num⟩
  · exact ⟨1, 339, by norm_num⟩
  · exact ⟨2, 339, by norm_num⟩
  · exact ⟨3, 339, by norm_num⟩
  · exact ⟨6, 337, by norm_num⟩
  · exact ⟨1, 343, by norm_num⟩
  · exact ⟨1, 344, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases347 (i : ℕ) (lo : 347 ≤ i) (hi : i ≤ 361) : Row i := by
  interval_cases i
  · exact ⟨2, 344, by norm_num⟩
  · exact ⟨1, 346, by norm_num⟩
  · exact ⟨1, 347, by norm_num⟩
  · exact ⟨2, 347, by norm_num⟩
  · exact ⟨1, 349, by norm_num⟩
  · exact ⟨2, 349, by norm_num⟩
  · exact ⟨1, 351, by norm_num⟩
  · exact ⟨2, 351, by norm_num⟩
  · exact ⟨3, 351, by norm_num⟩
  · exact ⟨1, 354, by norm_num⟩
  · exact ⟨2, 354, by norm_num⟩
  · exact ⟨1, 356, by norm_num⟩
  · exact ⟨2, 356, by norm_num⟩
  · exact ⟨1, 358, by norm_num⟩
  · exact ⟨2, 358, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases362 (i : ℕ) (lo : 362 ≤ i) (hi : i ≤ 376) : Row i := by
  interval_cases i
  · exact ⟨3, 358, by norm_num⟩
  · exact ⟨6, 356, by norm_num⟩
  · exact ⟨5, 358, by norm_num⟩
  · exact ⟨6, 358, by norm_num⟩
  · exact ⟨7, 358, by norm_num⟩
  · exact ⟨10, 356, by norm_num⟩
  · exact ⟨11, 356, by norm_num⟩
  · exact ⟨1, 367, by norm_num⟩
  · exact ⟨1, 368, by norm_num⟩
  · exact ⟨2, 368, by norm_num⟩
  · exact ⟨3, 368, by norm_num⟩
  · exact ⟨5, 367, by norm_num⟩
  · exact ⟨1, 372, by norm_num⟩
  · exact ⟨1, 373, by norm_num⟩
  · exact ⟨2, 373, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases377 (i : ℕ) (lo : 377 ≤ i) (hi : i ≤ 391) : Row i := by
  interval_cases i
  · exact ⟨3, 373, by norm_num⟩
  · exact ⟨5, 372, by norm_num⟩
  · exact ⟨1, 377, by norm_num⟩
  · exact ⟨1, 378, by norm_num⟩
  · exact ⟨2, 378, by norm_num⟩
  · exact ⟨3, 378, by norm_num⟩
  · exact ⟨5, 377, by norm_num⟩
  · exact ⟨1, 382, by norm_num⟩
  · exact ⟨2, 382, by norm_num⟩
  · exact ⟨1, 384, by norm_num⟩
  · exact ⟨2, 384, by norm_num⟩
  · exact ⟨3, 384, by norm_num⟩
  · exact ⟨6, 382, by norm_num⟩
  · exact ⟨1, 388, by norm_num⟩
  · exact ⟨1, 389, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases392 (i : ℕ) (lo : 392 ≤ i) (hi : i ≤ 406) : Row i := by
  interval_cases i
  · exact ⟨2, 389, by norm_num⟩
  · exact ⟨1, 391, by norm_num⟩
  · exact ⟨1, 392, by norm_num⟩
  · exact ⟨2, 392, by norm_num⟩
  · exact ⟨3, 392, by norm_num⟩
  · exact ⟨5, 391, by norm_num⟩
  · exact ⟨1, 396, by norm_num⟩
  · exact ⟨2, 396, by norm_num⟩
  · exact ⟨1, 398, by norm_num⟩
  · exact ⟨1, 399, by norm_num⟩
  · exact ⟨2, 399, by norm_num⟩
  · exact ⟨1, 401, by norm_num⟩
  · exact ⟨1, 402, by norm_num⟩
  · exact ⟨1, 403, by norm_num⟩
  · exact ⟨2, 403, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases407 (i : ℕ) (lo : 407 ≤ i) (hi : i ≤ 421) : Row i := by
  interval_cases i
  · exact ⟨3, 403, by norm_num⟩
  · exact ⟨1, 406, by norm_num⟩
  · exact ⟨1, 407, by norm_num⟩
  · exact ⟨2, 407, by norm_num⟩
  · exact ⟨1, 409, by norm_num⟩
  · exact ⟨2, 409, by norm_num⟩
  · exact ⟨3, 409, by norm_num⟩
  · exact ⟨1, 412, by norm_num⟩
  · exact ⟨2, 412, by norm_num⟩
  · exact ⟨3, 412, by norm_num⟩
  · exact ⟨7, 409, by norm_num⟩
  · exact ⟨5, 412, by norm_num⟩
  · exact ⟨6, 412, by norm_num⟩
  · exact ⟨7, 412, by norm_num⟩
  · exact ⟨11, 409, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases422 (i : ℕ) (lo : 422 ≤ i) (hi : i ≤ 436) : Row i := by
  interval_cases i
  · exact ⟨12, 409, by norm_num⟩
  · exact ⟨1, 421, by norm_num⟩
  · exact ⟨2, 421, by norm_num⟩
  · exact ⟨1, 423, by norm_num⟩
  · exact ⟨1, 424, by norm_num⟩
  · exact ⟨2, 424, by norm_num⟩
  · exact ⟨3, 424, by norm_num⟩
  · exact ⟨5, 423, by norm_num⟩
  · exact ⟨5, 424, by norm_num⟩
  · exact ⟨1, 429, by norm_num⟩
  · exact ⟨2, 429, by norm_num⟩
  · exact ⟨1, 431, by norm_num⟩
  · exact ⟨2, 431, by norm_num⟩
  · exact ⟨3, 431, by norm_num⟩
  · exact ⟨1, 434, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases437 (i : ℕ) (lo : 437 ≤ i) (hi : i ≤ 451) : Row i := by
  interval_cases i
  · exact ⟨2, 434, by norm_num⟩
  · exact ⟨1, 436, by norm_num⟩
  · exact ⟨2, 436, by norm_num⟩
  · exact ⟨1, 438, by norm_num⟩
  · exact ⟨2, 438, by norm_num⟩
  · exact ⟨3, 438, by norm_num⟩
  · exact ⟨6, 436, by norm_num⟩
  · exact ⟨1, 442, by norm_num⟩
  · exact ⟨1, 443, by norm_num⟩
  · exact ⟨2, 443, by norm_num⟩
  · exact ⟨3, 443, by norm_num⟩
  · exact ⟨5, 442, by norm_num⟩
  · exact ⟨1, 447, by norm_num⟩
  · exact ⟨1, 448, by norm_num⟩
  · exact ⟨1, 449, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 152 ≤ i) (hi : i ≤ 451) : Row i := by
  by_cases hb152 : i ≤ 166
  · exact cases152 i (by omega) hb152
  by_cases hb167 : i ≤ 181
  · exact cases167 i (by omega) hb167
  by_cases hb182 : i ≤ 196
  · exact cases182 i (by omega) hb182
  by_cases hb197 : i ≤ 211
  · exact cases197 i (by omega) hb197
  by_cases hb212 : i ≤ 226
  · exact cases212 i (by omega) hb212
  by_cases hb227 : i ≤ 241
  · exact cases227 i (by omega) hb227
  by_cases hb242 : i ≤ 256
  · exact cases242 i (by omega) hb242
  by_cases hb257 : i ≤ 271
  · exact cases257 i (by omega) hb257
  by_cases hb272 : i ≤ 286
  · exact cases272 i (by omega) hb272
  by_cases hb287 : i ≤ 301
  · exact cases287 i (by omega) hb287
  by_cases hb302 : i ≤ 316
  · exact cases302 i (by omega) hb302
  by_cases hb317 : i ≤ 331
  · exact cases317 i (by omega) hb317
  by_cases hb332 : i ≤ 346
  · exact cases332 i (by omega) hb332
  by_cases hb347 : i ≤ 361
  · exact cases347 i (by omega) hb347
  by_cases hb362 : i ≤ 376
  · exact cases362 i (by omega) hb362
  by_cases hb377 : i ≤ 391
  · exact cases377 i (by omega) hb377
  by_cases hb392 : i ≤ 406
  · exact cases392 i (by omega) hb392
  by_cases hb407 : i ≤ 421
  · exact cases407 i (by omega) hb407
  by_cases hb422 : i ≤ 436
  · exact cases422 i (by omega) hb422
  exact cases437 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a152522_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
