import OMAReductions.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1

-- Each row gives an explicit witness for the linear prime conditions.
private abbrev Row (i : ℕ) : Prop :=
  ∃ u v : ℕ, 2 * u + v + 1 = i ∧ Nat.Prime (6 * u + 5) ∧ Nat.Prime (6 * v + 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 215) : Row i := by
  interval_cases i
  · exact ⟨0, 200, by norm_num⟩
  · exact ⟨3, 195, by norm_num⟩
  · exact ⟨0, 202, by norm_num⟩
  · exact ⟨4, 195, by norm_num⟩
  · exact ⟨1, 202, by norm_num⟩
  · exact ⟨0, 205, by norm_num⟩
  · exact ⟨0, 206, by norm_num⟩
  · exact ⟨1, 205, by norm_num⟩
  · exact ⟨0, 208, by norm_num⟩
  · exact ⟨2, 205, by norm_num⟩
  · exact ⟨1, 208, by norm_num⟩
  · exact ⟨3, 205, by norm_num⟩
  · exact ⟨2, 208, by norm_num⟩
  · exact ⟨0, 213, by norm_num⟩
  · exact ⟨3, 208, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases216 (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨0, 215, by norm_num⟩
  · exact ⟨0, 216, by norm_num⟩
  · exact ⟨0, 217, by norm_num⟩
  · exact ⟨1, 216, by norm_num⟩
  · exact ⟨1, 217, by norm_num⟩
  · exact ⟨0, 220, by norm_num⟩
  · exact ⟨0, 221, by norm_num⟩
  · exact ⟨1, 220, by norm_num⟩
  · exact ⟨1, 221, by norm_num⟩
  · exact ⟨2, 220, by norm_num⟩
  · exact ⟨2, 221, by norm_num⟩
  · exact ⟨3, 220, by norm_num⟩
  · exact ⟨3, 221, by norm_num⟩
  · exact ⟨4, 220, by norm_num⟩
  · exact ⟨4, 221, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
  · exact ⟨0, 230, by norm_num⟩
  · exact ⟨7, 217, by norm_num⟩
  · exact ⟨1, 230, by norm_num⟩
  · exact ⟨0, 233, by norm_num⟩
  · exact ⟨2, 230, by norm_num⟩
  · exact ⟨1, 233, by norm_num⟩
  · exact ⟨3, 230, by norm_num⟩
  · exact ⟨0, 237, by norm_num⟩
  · exact ⟨0, 238, by norm_num⟩
  · exact ⟨1, 237, by norm_num⟩
  · exact ⟨1, 238, by norm_num⟩
  · exact ⟨0, 241, by norm_num⟩
  · exact ⟨0, 242, by norm_num⟩
  · exact ⟨0, 243, by norm_num⟩
  · exact ⟨1, 242, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨0, 245, by norm_num⟩
  · exact ⟨2, 242, by norm_num⟩
  · exact ⟨0, 247, by norm_num⟩
  · exact ⟨0, 248, by norm_num⟩
  · exact ⟨1, 247, by norm_num⟩
  · exact ⟨1, 248, by norm_num⟩
  · exact ⟨2, 247, by norm_num⟩
  · exact ⟨2, 248, by norm_num⟩
  · exact ⟨3, 247, by norm_num⟩
  · exact ⟨3, 248, by norm_num⟩
  · exact ⟨0, 255, by norm_num⟩
  · exact ⟨4, 248, by norm_num⟩
  · exact ⟨0, 257, by norm_num⟩
  · exact ⟨0, 258, by norm_num⟩
  · exact ⟨1, 257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
  · exact ⟨1, 258, by norm_num⟩
  · exact ⟨0, 261, by norm_num⟩
  · exact ⟨2, 258, by norm_num⟩
  · exact ⟨0, 263, by norm_num⟩
  · exact ⟨3, 258, by norm_num⟩
  · exact ⟨1, 263, by norm_num⟩
  · exact ⟨0, 266, by norm_num⟩
  · exact ⟨2, 263, by norm_num⟩
  · exact ⟨0, 268, by norm_num⟩
  · exact ⟨3, 263, by norm_num⟩
  · exact ⟨0, 270, by norm_num⟩
  · exact ⟨0, 271, by norm_num⟩
  · exact ⟨1, 270, by norm_num⟩
  · exact ⟨1, 271, by norm_num⟩
  · exact ⟨2, 270, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨2, 271, by norm_num⟩
  · exact ⟨0, 276, by norm_num⟩
  · exact ⟨0, 277, by norm_num⟩
  · exact ⟨0, 278, by norm_num⟩
  · exact ⟨1, 277, by norm_num⟩
  · exact ⟨1, 278, by norm_num⟩
  · exact ⟨2, 277, by norm_num⟩
  · exact ⟨0, 282, by norm_num⟩
  · exact ⟨0, 283, by norm_num⟩
  · exact ⟨1, 282, by norm_num⟩
  · exact ⟨1, 283, by norm_num⟩
  · exact ⟨2, 282, by norm_num⟩
  · exact ⟨0, 287, by norm_num⟩
  · exact ⟨3, 282, by norm_num⟩
  · exact ⟨1, 287, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨0, 290, by norm_num⟩
  · exact ⟨0, 291, by norm_num⟩
  · exact ⟨0, 292, by norm_num⟩
  · exact ⟨0, 293, by norm_num⟩
  · exact ⟨1, 292, by norm_num⟩
  · exact ⟨1, 293, by norm_num⟩
  · exact ⟨0, 296, by norm_num⟩
  · exact ⟨0, 297, by norm_num⟩
  · exact ⟨0, 298, by norm_num⟩
  · exact ⟨1, 297, by norm_num⟩
  · exact ⟨0, 300, by norm_num⟩
  · exact ⟨2, 297, by norm_num⟩
  · exact ⟨1, 300, by norm_num⟩
  · exact ⟨3, 297, by norm_num⟩
  · exact ⟨2, 300, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨0, 305, by norm_num⟩
  · exact ⟨3, 300, by norm_num⟩
  · exact ⟨1, 305, by norm_num⟩
  · exact ⟨4, 300, by norm_num⟩
  · exact ⟨2, 305, by norm_num⟩
  · exact ⟨0, 310, by norm_num⟩
  · exact ⟨0, 311, by norm_num⟩
  · exact ⟨0, 312, by norm_num⟩
  · exact ⟨0, 313, by norm_num⟩
  · exact ⟨1, 312, by norm_num⟩
  · exact ⟨1, 313, by norm_num⟩
  · exact ⟨2, 312, by norm_num⟩
  · exact ⟨2, 313, by norm_num⟩
  · exact ⟨3, 312, by norm_num⟩
  · exact ⟨3, 313, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨4, 312, by norm_num⟩
  · exact ⟨4, 313, by norm_num⟩
  · exact ⟨0, 322, by norm_num⟩
  · exact ⟨6, 311, by norm_num⟩
  · exact ⟨1, 322, by norm_num⟩
  · exact ⟨0, 325, by norm_num⟩
  · exact ⟨2, 322, by norm_num⟩
  · exact ⟨1, 325, by norm_num⟩
  · exact ⟨3, 322, by norm_num⟩
  · exact ⟨2, 325, by norm_num⟩
  · exact ⟨4, 322, by norm_num⟩
  · exact ⟨0, 331, by norm_num⟩
  · exact ⟨0, 332, by norm_num⟩
  · exact ⟨0, 333, by norm_num⟩
  · exact ⟨1, 332, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨0, 335, by norm_num⟩
  · exact ⟨0, 336, by norm_num⟩
  · exact ⟨1, 335, by norm_num⟩
  · exact ⟨0, 338, by norm_num⟩
  · exact ⟨2, 335, by norm_num⟩
  · exact ⟨1, 338, by norm_num⟩
  · exact ⟨3, 335, by norm_num⟩
  · exact ⟨0, 342, by norm_num⟩
  · exact ⟨4, 335, by norm_num⟩
  · exact ⟨1, 342, by norm_num⟩
  · exact ⟨6, 333, by norm_num⟩
  · exact ⟨2, 342, by norm_num⟩
  · exact ⟨0, 347, by norm_num⟩
  · exact ⟨0, 348, by norm_num⟩
  · exact ⟨1, 347, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
  · exact ⟨1, 348, by norm_num⟩
  · exact ⟨2, 347, by norm_num⟩
  · exact ⟨0, 352, by norm_num⟩
  · exact ⟨3, 347, by norm_num⟩
  · exact ⟨1, 352, by norm_num⟩
  · exact ⟨0, 355, by norm_num⟩
  · exact ⟨0, 356, by norm_num⟩
  · exact ⟨0, 357, by norm_num⟩
  · exact ⟨1, 356, by norm_num⟩
  · exact ⟨1, 357, by norm_num⟩
  · exact ⟨0, 360, by norm_num⟩
  · exact ⟨2, 357, by norm_num⟩
  · exact ⟨1, 360, by norm_num⟩
  · exact ⟨0, 363, by norm_num⟩
  · exact ⟨2, 360, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨1, 363, by norm_num⟩
  · exact ⟨3, 360, by norm_num⟩
  · exact ⟨0, 367, by norm_num⟩
  · exact ⟨4, 360, by norm_num⟩
  · exact ⟨1, 367, by norm_num⟩
  · exact ⟨0, 370, by norm_num⟩
  · exact ⟨2, 367, by norm_num⟩
  · exact ⟨1, 370, by norm_num⟩
  · exact ⟨0, 373, by norm_num⟩
  · exact ⟨2, 370, by norm_num⟩
  · exact ⟨0, 375, by norm_num⟩
  · exact ⟨3, 370, by norm_num⟩
  · exact ⟨1, 375, by norm_num⟩
  · exact ⟨0, 378, by norm_num⟩
  · exact ⟨2, 375, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨0, 380, by norm_num⟩
  · exact ⟨0, 381, by norm_num⟩
  · exact ⟨0, 382, by norm_num⟩
  · exact ⟨1, 381, by norm_num⟩
  · exact ⟨1, 382, by norm_num⟩
  · exact ⟨0, 385, by norm_num⟩
  · exact ⟨2, 382, by norm_num⟩
  · exact ⟨1, 385, by norm_num⟩
  · exact ⟨3, 382, by norm_num⟩
  · exact ⟨2, 385, by norm_num⟩
  · exact ⟨0, 390, by norm_num⟩
  · exact ⟨0, 391, by norm_num⟩
  · exact ⟨1, 390, by norm_num⟩
  · exact ⟨1, 391, by norm_num⟩
  · exact ⟨2, 390, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨0, 395, by norm_num⟩
  · exact ⟨0, 396, by norm_num⟩
  · exact ⟨0, 397, by norm_num⟩
  · exact ⟨0, 398, by norm_num⟩
  · exact ⟨1, 397, by norm_num⟩
  · exact ⟨1, 398, by norm_num⟩
  · exact ⟨2, 397, by norm_num⟩
  · exact ⟨2, 398, by norm_num⟩
  · exact ⟨3, 397, by norm_num⟩
  · exact ⟨3, 398, by norm_num⟩
  · exact ⟨4, 397, by norm_num⟩
  · exact ⟨0, 406, by norm_num⟩
  · exact ⟨6, 395, by norm_num⟩
  · exact ⟨1, 406, by norm_num⟩
  · exact ⟨6, 397, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
  · exact ⟨2, 406, by norm_num⟩
  · exact ⟨0, 411, by norm_num⟩
  · exact ⟨0, 412, by norm_num⟩
  · exact ⟨1, 411, by norm_num⟩
  · exact ⟨1, 412, by norm_num⟩
  · exact ⟨2, 411, by norm_num⟩
  · exact ⟨2, 412, by norm_num⟩
  · exact ⟨0, 417, by norm_num⟩
  · exact ⟨3, 412, by norm_num⟩
  · exact ⟨1, 417, by norm_num⟩
  · exact ⟨0, 420, by norm_num⟩
  · exact ⟨2, 417, by norm_num⟩
  · exact ⟨1, 420, by norm_num⟩
  · exact ⟨0, 423, by norm_num⟩
  · exact ⟨2, 420, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨0, 425, by norm_num⟩
  · exact ⟨0, 426, by norm_num⟩
  · exact ⟨1, 425, by norm_num⟩
  · exact ⟨1, 426, by norm_num⟩
  · exact ⟨2, 425, by norm_num⟩
  · exact ⟨2, 426, by norm_num⟩
  · exact ⟨3, 425, by norm_num⟩
  · exact ⟨0, 432, by norm_num⟩
  · exact ⟨4, 425, by norm_num⟩
  · exact ⟨1, 432, by norm_num⟩
  · exact ⟨6, 423, by norm_num⟩
  · exact ⟨0, 436, by norm_num⟩
  · exact ⟨6, 425, by norm_num⟩
  · exact ⟨1, 436, by norm_num⟩
  · exact ⟨7, 425, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨2, 436, by norm_num⟩
  · exact ⟨0, 441, by norm_num⟩
  · exact ⟨3, 436, by norm_num⟩
  · exact ⟨0, 443, by norm_num⟩
  · exact ⟨4, 436, by norm_num⟩
  · exact ⟨0, 445, by norm_num⟩
  · exact ⟨0, 446, by norm_num⟩
  · exact ⟨0, 447, by norm_num⟩
  · exact ⟨0, 448, by norm_num⟩
  · exact ⟨1, 447, by norm_num⟩
  · exact ⟨1, 448, by norm_num⟩
  · exact ⟨0, 451, by norm_num⟩
  · exact ⟨0, 452, by norm_num⟩
  · exact ⟨0, 453, by norm_num⟩
  · exact ⟨1, 452, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨0, 455, by norm_num⟩
  · exact ⟨2, 452, by norm_num⟩
  · exact ⟨1, 455, by norm_num⟩
  · exact ⟨0, 458, by norm_num⟩
  · exact ⟨2, 455, by norm_num⟩
  · exact ⟨1, 458, by norm_num⟩
  · exact ⟨0, 461, by norm_num⟩
  · exact ⟨2, 458, by norm_num⟩
  · exact ⟨1, 461, by norm_num⟩
  · exact ⟨3, 458, by norm_num⟩
  · exact ⟨0, 465, by norm_num⟩
  · exact ⟨0, 466, by norm_num⟩
  · exact ⟨0, 467, by norm_num⟩
  · exact ⟨1, 466, by norm_num⟩
  · exact ⟨1, 467, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨2, 466, by norm_num⟩
  · exact ⟨2, 467, by norm_num⟩
  · exact ⟨0, 472, by norm_num⟩
  · exact ⟨3, 467, by norm_num⟩
  · exact ⟨1, 472, by norm_num⟩
  · exact ⟨0, 475, by norm_num⟩
  · exact ⟨0, 476, by norm_num⟩
  · exact ⟨1, 475, by norm_num⟩
  · exact ⟨1, 476, by norm_num⟩
  · exact ⟨2, 475, by norm_num⟩
  · exact ⟨2, 476, by norm_num⟩
  · exact ⟨0, 481, by norm_num⟩
  · exact ⟨3, 476, by norm_num⟩
  · exact ⟨1, 481, by norm_num⟩
  · exact ⟨4, 476, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨2, 481, by norm_num⟩
  · exact ⟨0, 486, by norm_num⟩
  · exact ⟨3, 481, by norm_num⟩
  · exact ⟨1, 486, by norm_num⟩
  · exact ⟨4, 481, by norm_num⟩
  · exact ⟨2, 486, by norm_num⟩
  · exact ⟨8, 475, by norm_num⟩
  · exact ⟨0, 492, by norm_num⟩
  · exact ⟨6, 481, by norm_num⟩
  · exact ⟨1, 492, by norm_num⟩
  · exact ⟨0, 495, by norm_num⟩
  · exact ⟨2, 492, by norm_num⟩
  · exact ⟨1, 495, by norm_num⟩
  · exact ⟨3, 492, by norm_num⟩
  · exact ⟨2, 495, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro n hl hh _ _
  exact allCases n (by omega) hh
