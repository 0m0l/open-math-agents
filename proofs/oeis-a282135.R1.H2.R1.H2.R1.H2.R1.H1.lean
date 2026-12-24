import OMAReductions.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1

-- Choose distinct indices of primes congruent to one modulo six.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, (6*a+1).Prime ∧ (6*b+1).Prime ∧ a < b ∧ a+b=i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 215) : Row i := by
  interval_cases i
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
  · exact ⟨3, 208, by norm_num⟩
  · exact ⟨6, 206, by norm_num⟩
  · exact ⟨5, 208, by norm_num⟩
  · exact ⟨1, 213, by norm_num⟩
  · exact ⟨2, 213, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases216 (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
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
  · exact ⟨5, 221, by norm_num⟩
  · exact ⟨6, 221, by norm_num⟩
  · exact ⟨7, 221, by norm_num⟩
  · exact ⟨12, 217, by norm_num⟩
  · exact ⟨10, 220, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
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
  · exact ⟨3, 238, by norm_num⟩
  · exact ⟨1, 241, by norm_num⟩
  · exact ⟨1, 242, by norm_num⟩
  · exact ⟨1, 243, by norm_num⟩
  · exact ⟨2, 243, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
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
  · exact ⟨1, 255, by norm_num⟩
  · exact ⟨2, 255, by norm_num⟩
  · exact ⟨1, 257, by norm_num⟩
  · exact ⟨1, 258, by norm_num⟩
  · exact ⟨2, 258, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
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
  · exact ⟨1, 270, by norm_num⟩
  · exact ⟨1, 271, by norm_num⟩
  · exact ⟨2, 271, by norm_num⟩
  · exact ⟨3, 271, by norm_num⟩
  · exact ⟨5, 270, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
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
  · exact ⟨3, 283, by norm_num⟩
  · exact ⟨5, 282, by norm_num⟩
  · exact ⟨1, 287, by norm_num⟩
  · exact ⟨2, 287, by norm_num⟩
  · exact ⟨3, 287, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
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
  · exact ⟨1, 300, by norm_num⟩
  · exact ⟨2, 300, by norm_num⟩
  · exact ⟨3, 300, by norm_num⟩
  · exact ⟨6, 298, by norm_num⟩
  · exact ⟨5, 300, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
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
  · exact ⟨3, 313, by norm_num⟩
  · exact ⟨5, 312, by norm_num⟩
  · exact ⟨5, 313, by norm_num⟩
  · exact ⟨6, 313, by norm_num⟩
  · exact ⟨7, 313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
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
  · exact ⟨6, 325, by norm_num⟩
  · exact ⟨1, 331, by norm_num⟩
  · exact ⟨1, 332, by norm_num⟩
  · exact ⟨1, 333, by norm_num⟩
  · exact ⟨2, 333, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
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
  · exact ⟨10, 336, by norm_num⟩
  · exact ⟨5, 342, by norm_num⟩
  · exact ⟨1, 347, by norm_num⟩
  · exact ⟨1, 348, by norm_num⟩
  · exact ⟨2, 348, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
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
  · exact ⟨1, 360, by norm_num⟩
  · exact ⟨2, 360, by norm_num⟩
  · exact ⟨3, 360, by norm_num⟩
  · exact ⟨1, 363, by norm_num⟩
  · exact ⟨2, 363, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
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
  · exact ⟨1, 375, by norm_num⟩
  · exact ⟨2, 375, by norm_num⟩
  · exact ⟨3, 375, by norm_num⟩
  · exact ⟨1, 378, by norm_num⟩
  · exact ⟨2, 378, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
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
  · exact ⟨1, 390, by norm_num⟩
  · exact ⟨1, 391, by norm_num⟩
  · exact ⟨2, 391, by norm_num⟩
  · exact ⟨3, 391, by norm_num⟩
  · exact ⟨5, 390, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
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
  · exact ⟨10, 396, by norm_num⟩
  · exact ⟨1, 406, by norm_num⟩
  · exact ⟨2, 406, by norm_num⟩
  · exact ⟨3, 406, by norm_num⟩
  · exact ⟨12, 398, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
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
  · exact ⟨1, 420, by norm_num⟩
  · exact ⟨2, 420, by norm_num⟩
  · exact ⟨3, 420, by norm_num⟩
  · exact ⟨1, 423, by norm_num⟩
  · exact ⟨2, 423, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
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
  · exact ⟨10, 426, by norm_num⟩
  · exact ⟨1, 436, by norm_num⟩
  · exact ⟨2, 436, by norm_num⟩
  · exact ⟨3, 436, by norm_num⟩
  · exact ⟨17, 423, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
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
  · exact ⟨3, 448, by norm_num⟩
  · exact ⟨1, 451, by norm_num⟩
  · exact ⟨1, 452, by norm_num⟩
  · exact ⟨1, 453, by norm_num⟩
  · exact ⟨2, 453, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨1, 455, by norm_num⟩
  · exact ⟨2, 455, by norm_num⟩
  · exact ⟨3, 455, by norm_num⟩
  · exact ⟨1, 458, by norm_num⟩
  · exact ⟨2, 458, by norm_num⟩
  · exact ⟨3, 458, by norm_num⟩
  · exact ⟨1, 461, by norm_num⟩
  · exact ⟨2, 461, by norm_num⟩
  · exact ⟨3, 461, by norm_num⟩
  · exact ⟨7, 458, by norm_num⟩
  · exact ⟨1, 465, by norm_num⟩
  · exact ⟨1, 466, by norm_num⟩
  · exact ⟨1, 467, by norm_num⟩
  · exact ⟨2, 467, by norm_num⟩
  · exact ⟨3, 467, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨5, 466, by norm_num⟩
  · exact ⟨5, 467, by norm_num⟩
  · exact ⟨1, 472, by norm_num⟩
  · exact ⟨2, 472, by norm_num⟩
  · exact ⟨3, 472, by norm_num⟩
  · exact ⟨1, 475, by norm_num⟩
  · exact ⟨1, 476, by norm_num⟩
  · exact ⟨2, 476, by norm_num⟩
  · exact ⟨3, 476, by norm_num⟩
  · exact ⟨5, 475, by norm_num⟩
  · exact ⟨5, 476, by norm_num⟩
  · exact ⟨1, 481, by norm_num⟩
  · exact ⟨2, 481, by norm_num⟩
  · exact ⟨3, 481, by norm_num⟩
  · exact ⟨10, 475, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨5, 481, by norm_num⟩
  · exact ⟨1, 486, by norm_num⟩
  · exact ⟨2, 486, by norm_num⟩
  · exact ⟨3, 486, by norm_num⟩
  · exact ⟨18, 472, by norm_num⟩
  · exact ⟨5, 486, by norm_num⟩
  · exact ⟨6, 486, by norm_num⟩
  · exact ⟨1, 492, by norm_num⟩
  · exact ⟨2, 492, by norm_num⟩
  · exact ⟨3, 492, by norm_num⟩
  · exact ⟨1, 495, by norm_num⟩
  · exact ⟨2, 495, by norm_num⟩
  · exact ⟨3, 495, by norm_num⟩
  · exact ⟨7, 492, by norm_num⟩
  · exact ⟨5, 495, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 500) : Row i := by
  by_cases hb201 : i ≤ 215
  · exact cases201 i (by omega) hb201
  by_cases hb216 : i ≤ 230
  · exact cases216 i (by omega) hb216
  by_cases hb231 : i ≤ 245
  · exact cases231 i (by omega) hb231
  by_cases hb246 : i ≤ 260
  · exact cases246 i (by omega) hb246
  by_cases hb261 : i ≤ 275
  · exact cases261 i (by omega) hb261
  by_cases hb276 : i ≤ 290
  · exact cases276 i (by omega) hb276
  by_cases hb291 : i ≤ 305
  · exact cases291 i (by omega) hb291
  by_cases hb306 : i ≤ 320
  · exact cases306 i (by omega) hb306
  by_cases hb321 : i ≤ 335
  · exact cases321 i (by omega) hb321
  by_cases hb336 : i ≤ 350
  · exact cases336 i (by omega) hb336
  by_cases hb351 : i ≤ 365
  · exact cases351 i (by omega) hb351
  by_cases hb366 : i ≤ 380
  · exact cases366 i (by omega) hb366
  by_cases hb381 : i ≤ 395
  · exact cases381 i (by omega) hb381
  by_cases hb396 : i ≤ 410
  · exact cases396 i (by omega) hb396
  by_cases hb411 : i ≤ 425
  · exact cases411 i (by omega) hb411
  by_cases hb426 : i ≤ 440
  · exact cases426 i (by omega) hb426
  by_cases hb441 : i ≤ 455
  · exact cases441 i (by omega) hb441
  by_cases hb456 : i ≤ 470
  · exact cases456 i (by omega) hb456
  by_cases hb471 : i ≤ 485
  · exact cases471 i (by omega) hb471
  exact cases486 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a282135_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ _
  exact allCases n (by omega) hhi
