import OMAReductions.R_oeis_a232186_R1_H2_R1_H2_R1

-- Supply a prime p below i and its positive complement q.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, 0 < q ∧ i = p + q ∧ p.Prime ∧ (p ^ 3 + i * q ^ 2).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases251 (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨11, 240, by norm_num⟩
  · exact ⟨5, 247, by norm_num⟩
  · exact ⟨3, 250, by norm_num⟩
  · exact ⟨3, 251, by norm_num⟩
  · exact ⟨2, 253, by norm_num⟩
  · exact ⟨31, 225, by norm_num⟩
  · exact ⟨3, 254, by norm_num⟩
  · exact ⟨5, 253, by norm_num⟩
  · exact ⟨3, 256, by norm_num⟩
  · exact ⟨3, 257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 270) : Row i := by
  interval_cases i
  · exact ⟨5, 256, by norm_num⟩
  · exact ⟨3, 259, by norm_num⟩
  · exact ⟨2, 261, by norm_num⟩
  · exact ⟨13, 251, by norm_num⟩
  · exact ⟨3, 262, by norm_num⟩
  · exact ⟨17, 249, by norm_num⟩
  · exact ⟨7, 260, by norm_num⟩
  · exact ⟨31, 237, by norm_num⟩
  · exact ⟨2, 267, by norm_num⟩
  · exact ⟨17, 253, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases271 (i : ℕ) (lo : 271 ≤ i) (hi : i ≤ 280) : Row i := by
  interval_cases i
  · exact ⟨37, 234, by norm_num⟩
  · exact ⟨47, 225, by norm_num⟩
  · exact ⟨5, 268, by norm_num⟩
  · exact ⟨19, 255, by norm_num⟩
  · exact ⟨17, 258, by norm_num⟩
  · exact ⟨5, 271, by norm_num⟩
  · exact ⟨31, 246, by norm_num⟩
  · exact ⟨3, 275, by norm_num⟩
  · exact ⟨11, 268, by norm_num⟩
  · exact ⟨31, 249, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases281 (i : ℕ) (lo : 281 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨3, 278, by norm_num⟩
  · exact ⟨7, 275, by norm_num⟩
  · exact ⟨7, 276, by norm_num⟩
  · exact ⟨5, 279, by norm_num⟩
  · exact ⟨13, 272, by norm_num⟩
  · exact ⟨43, 243, by norm_num⟩
  · exact ⟨2, 285, by norm_num⟩
  · exact ⟨17, 271, by norm_num⟩
  · exact ⟨19, 270, by norm_num⟩
  · exact ⟨3, 287, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 300) : Row i := by
  interval_cases i
  · exact ⟨11, 280, by norm_num⟩
  · exact ⟨19, 273, by norm_num⟩
  · exact ⟨5, 288, by norm_num⟩
  · exact ⟨11, 283, by norm_num⟩
  · exact ⟨13, 282, by norm_num⟩
  · exact ⟨29, 267, by norm_num⟩
  · exact ⟨5, 292, by norm_num⟩
  · exact ⟨31, 267, by norm_num⟩
  · exact ⟨11, 288, by norm_num⟩
  · exact ⟨7, 293, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases301 (i : ℕ) (lo : 301 ≤ i) (hi : i ≤ 310) : Row i := by
  interval_cases i
  · exact ⟨19, 282, by norm_num⟩
  · exact ⟨17, 285, by norm_num⟩
  · exact ⟨7, 296, by norm_num⟩
  · exact ⟨37, 267, by norm_num⟩
  · exact ⟨17, 288, by norm_num⟩
  · exact ⟨43, 263, by norm_num⟩
  · exact ⟨13, 294, by norm_num⟩
  · exact ⟨5, 303, by norm_num⟩
  · exact ⟨5, 304, by norm_num⟩
  · exact ⟨3, 307, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases311 (i : ℕ) (lo : 311 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨11, 300, by norm_num⟩
  · exact ⟨5, 307, by norm_num⟩
  · exact ⟨3, 310, by norm_num⟩
  · exact ⟨11, 303, by norm_num⟩
  · exact ⟨2, 313, by norm_num⟩
  · exact ⟨19, 297, by norm_num⟩
  · exact ⟨5, 312, by norm_num⟩
  · exact ⟨5, 313, by norm_num⟩
  · exact ⟨13, 306, by norm_num⟩
  · exact ⟨11, 309, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 330) : Row i := by
  interval_cases i
  · exact ⟨11, 310, by norm_num⟩
  · exact ⟨61, 261, by norm_num⟩
  · exact ⟨3, 320, by norm_num⟩
  · exact ⟨5, 319, by norm_num⟩
  · exact ⟨31, 294, by norm_num⟩
  · exact ⟨5, 321, by norm_num⟩
  · exact ⟨7, 320, by norm_num⟩
  · exact ⟨3, 325, by norm_num⟩
  · exact ⟨5, 324, by norm_num⟩
  · exact ⟨7, 323, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases331 (i : ℕ) (lo : 331 ≤ i) (hi : i ≤ 340) : Row i := by
  interval_cases i
  · exact ⟨7, 324, by norm_num⟩
  · exact ⟨17, 315, by norm_num⟩
  · exact ⟨19, 314, by norm_num⟩
  · exact ⟨7, 327, by norm_num⟩
  · exact ⟨3, 332, by norm_num⟩
  · exact ⟨17, 319, by norm_num⟩
  · exact ⟨7, 330, by norm_num⟩
  · exact ⟨17, 321, by norm_num⟩
  · exact ⟨2, 337, by norm_num⟩
  · exact ⟨13, 327, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases341 (i : ℕ) (lo : 341 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨3, 338, by norm_num⟩
  · exact ⟨5, 337, by norm_num⟩
  · exact ⟨43, 300, by norm_num⟩
  · exact ⟨3, 341, by norm_num⟩
  · exact ⟨2, 343, by norm_num⟩
  · exact ⟨13, 333, by norm_num⟩
  · exact ⟨2, 345, by norm_num⟩
  · exact ⟨11, 337, by norm_num⟩
  · exact ⟨193, 156, by norm_num⟩
  · exact ⟨41, 309, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 360) : Row i := by
  interval_cases i
  · exact ⟨5, 346, by norm_num⟩
  · exact ⟨43, 309, by norm_num⟩
  · exact ⟨3, 350, by norm_num⟩
  · exact ⟨7, 347, by norm_num⟩
  · exact ⟨19, 336, by norm_num⟩
  · exact ⟨3, 353, by norm_num⟩
  · exact ⟨37, 320, by norm_num⟩
  · exact ⟨13, 345, by norm_num⟩
  · exact ⟨3, 356, by norm_num⟩
  · exact ⟨13, 347, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases361 (i : ℕ) (lo : 361 ≤ i) (hi : i ≤ 370) : Row i := by
  interval_cases i
  · exact ⟨3, 358, by norm_num⟩
  · exact ⟨5, 357, by norm_num⟩
  · exact ⟨2, 361, by norm_num⟩
  · exact ⟨79, 285, by norm_num⟩
  · exact ⟨2, 363, by norm_num⟩
  · exact ⟨7, 359, by norm_num⟩
  · exact ⟨19, 348, by norm_num⟩
  · exact ⟨5, 363, by norm_num⟩
  · exact ⟨5, 364, by norm_num⟩
  · exact ⟨3, 367, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases371 (i : ℕ) (lo : 371 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨2, 369, by norm_num⟩
  · exact ⟨29, 343, by norm_num⟩
  · exact ⟨7, 366, by norm_num⟩
  · exact ⟨5, 369, by norm_num⟩
  · exact ⟨2, 373, by norm_num⟩
  · exact ⟨7, 369, by norm_num⟩
  · exact ⟨3, 374, by norm_num⟩
  · exact ⟨5, 373, by norm_num⟩
  · exact ⟨43, 336, by norm_num⟩
  · exact ⟨3, 377, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 390) : Row i := by
  interval_cases i
  · exact ⟨7, 374, by norm_num⟩
  · exact ⟨7, 375, by norm_num⟩
  · exact ⟨3, 380, by norm_num⟩
  · exact ⟨17, 367, by norm_num⟩
  · exact ⟨31, 354, by norm_num⟩
  · exact ⟨5, 381, by norm_num⟩
  · exact ⟨13, 374, by norm_num⟩
  · exact ⟨3, 385, by norm_num⟩
  · exact ⟨29, 360, by norm_num⟩
  · exact ⟨19, 371, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases391 (i : ℕ) (lo : 391 ≤ i) (hi : i ≤ 400) : Row i := by
  interval_cases i
  · exact ⟨7, 384, by norm_num⟩
  · exact ⟨11, 381, by norm_num⟩
  · exact ⟨7, 386, by norm_num⟩
  · exact ⟨13, 381, by norm_num⟩
  · exact ⟨29, 366, by norm_num⟩
  · exact ⟨5, 391, by norm_num⟩
  · exact ⟨3, 394, by norm_num⟩
  · exact ⟨23, 375, by norm_num⟩
  · exact ⟨17, 382, by norm_num⟩
  · exact ⟨7, 393, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases401 (i : ℕ) (lo : 401 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨2, 399, by norm_num⟩
  · exact ⟨53, 349, by norm_num⟩
  · exact ⟨3, 400, by norm_num⟩
  · exact ⟨5, 399, by norm_num⟩
  · exact ⟨7, 398, by norm_num⟩
  · exact ⟨31, 375, by norm_num⟩
  · exact ⟨2, 405, by norm_num⟩
  · exact ⟨11, 397, by norm_num⟩
  · exact ⟨79, 330, by norm_num⟩
  · exact ⟨3, 407, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 420) : Row i := by
  interval_cases i
  · exact ⟨11, 400, by norm_num⟩
  · exact ⟨13, 399, by norm_num⟩
  · exact ⟨3, 410, by norm_num⟩
  · exact ⟨7, 407, by norm_num⟩
  · exact ⟨37, 378, by norm_num⟩
  · exact ⟨3, 413, by norm_num⟩
  · exact ⟨13, 404, by norm_num⟩
  · exact ⟨61, 357, by norm_num⟩
  · exact ⟨23, 396, by norm_num⟩
  · exact ⟨53, 367, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases421 (i : ℕ) (lo : 421 ≤ i) (hi : i ≤ 430) : Row i := by
  interval_cases i
  · exact ⟨103, 318, by norm_num⟩
  · exact ⟨3, 419, by norm_num⟩
  · exact ⟨23, 400, by norm_num⟩
  · exact ⟨61, 363, by norm_num⟩
  · exact ⟨2, 423, by norm_num⟩
  · exact ⟨11, 415, by norm_num⟩
  · exact ⟨13, 414, by norm_num⟩
  · exact ⟨29, 399, by norm_num⟩
  · exact ⟨17, 412, by norm_num⟩
  · exact ⟨3, 427, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases431 (i : ℕ) (lo : 431 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨47, 384, by norm_num⟩
  · exact ⟨23, 409, by norm_num⟩
  · exact ⟨31, 402, by norm_num⟩
  · exact ⟨3, 431, by norm_num⟩
  · exact ⟨19, 416, by norm_num⟩
  · exact ⟨7, 429, by norm_num⟩
  · exact ⟨17, 420, by norm_num⟩
  · exact ⟨11, 427, by norm_num⟩
  · exact ⟨31, 408, by norm_num⟩
  · exact ⟨3, 437, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 450) : Row i := by
  interval_cases i
  · exact ⟨5, 436, by norm_num⟩
  · exact ⟨3, 439, by norm_num⟩
  · exact ⟨3, 440, by norm_num⟩
  · exact ⟨29, 415, by norm_num⟩
  · exact ⟨3, 442, by norm_num⟩
  · exact ⟨3, 443, by norm_num⟩
  · exact ⟨7, 440, by norm_num⟩
  · exact ⟨43, 405, by norm_num⟩
  · exact ⟨47, 402, by norm_num⟩
  · exact ⟨29, 421, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases451 (i : ℕ) (lo : 451 ≤ i) (hi : i ≤ 460) : Row i := by
  interval_cases i
  · exact ⟨61, 390, by norm_num⟩
  · exact ⟨3, 449, by norm_num⟩
  · exact ⟨2, 451, by norm_num⟩
  · exact ⟨3, 451, by norm_num⟩
  · exact ⟨3, 452, by norm_num⟩
  · exact ⟨13, 443, by norm_num⟩
  · exact ⟨19, 438, by norm_num⟩
  · exact ⟨11, 447, by norm_num⟩
  · exact ⟨2, 457, by norm_num⟩
  · exact ⟨13, 447, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases461 (i : ℕ) (lo : 461 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨5, 456, by norm_num⟩
  · exact ⟨19, 443, by norm_num⟩
  · exact ⟨3, 460, by norm_num⟩
  · exact ⟨113, 351, by norm_num⟩
  · exact ⟨11, 454, by norm_num⟩
  · exact ⟨97, 369, by norm_num⟩
  · exact ⟨3, 464, by norm_num⟩
  · exact ⟨53, 415, by norm_num⟩
  · exact ⟨13, 456, by norm_num⟩
  · exact ⟨101, 369, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 480) : Row i := by
  interval_cases i
  · exact ⟨2, 469, by norm_num⟩
  · exact ⟨37, 435, by norm_num⟩
  · exact ⟨29, 444, by norm_num⟩
  · exact ⟨7, 467, by norm_num⟩
  · exact ⟨13, 462, by norm_num⟩
  · exact ⟨3, 473, by norm_num⟩
  · exact ⟨2, 475, by norm_num⟩
  · exact ⟨3, 475, by norm_num⟩
  · exact ⟨3, 476, by norm_num⟩
  · exact ⟨11, 469, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases481 (i : ℕ) (lo : 481 ≤ i) (hi : i ≤ 490) : Row i := by
  interval_cases i
  · exact ⟨19, 462, by norm_num⟩
  · exact ⟨71, 411, by norm_num⟩
  · exact ⟨2, 481, by norm_num⟩
  · exact ⟨31, 453, by norm_num⟩
  · exact ⟨11, 474, by norm_num⟩
  · exact ⟨13, 473, by norm_num⟩
  · exact ⟨7, 480, by norm_num⟩
  · exact ⟨29, 459, by norm_num⟩
  · exact ⟨13, 476, by norm_num⟩
  · exact ⟨31, 459, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases491 (i : ℕ) (lo : 491 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨2, 489, by norm_num⟩
  · exact ⟨5, 487, by norm_num⟩
  · exact ⟨13, 480, by norm_num⟩
  · exact ⟨17, 477, by norm_num⟩
  · exact ⟨29, 466, by norm_num⟩
  · exact ⟨37, 459, by norm_num⟩
  · exact ⟨59, 438, by norm_num⟩
  · exact ⟨5, 493, by norm_num⟩
  · exact ⟨7, 492, by norm_num⟩
  · exact ⟨11, 489, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 510) : Row i := by
  interval_cases i
  · exact ⟨2, 499, by norm_num⟩
  · exact ⟨3, 499, by norm_num⟩
  · exact ⟨5, 498, by norm_num⟩
  · exact ⟨47, 457, by norm_num⟩
  · exact ⟨19, 486, by norm_num⟩
  · exact ⟨47, 459, by norm_num⟩
  · exact ⟨7, 500, by norm_num⟩
  · exact ⟨19, 489, by norm_num⟩
  · exact ⟨17, 492, by norm_num⟩
  · exact ⟨7, 503, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases511 (i : ℕ) (lo : 511 ≤ i) (hi : i ≤ 520) : Row i := by
  interval_cases i
  · exact ⟨37, 474, by norm_num⟩
  · exact ⟨23, 489, by norm_num⟩
  · exact ⟨29, 484, by norm_num⟩
  · exact ⟨7, 507, by norm_num⟩
  · exact ⟨2, 513, by norm_num⟩
  · exact ⟨13, 503, by norm_num⟩
  · exact ⟨13, 504, by norm_num⟩
  · exact ⟨11, 507, by norm_num⟩
  · exact ⟨19, 500, by norm_num⟩
  · exact ⟨3, 517, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases521 (i : ℕ) (lo : 521 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨2, 519, by norm_num⟩
  · exact ⟨13, 509, by norm_num⟩
  · exact ⟨3, 520, by norm_num⟩
  · exact ⟨5, 519, by norm_num⟩
  · exact ⟨2, 523, by norm_num⟩
  · exact ⟨3, 523, by norm_num⟩
  · exact ⟨23, 504, by norm_num⟩
  · exact ⟨17, 511, by norm_num⟩
  · exact ⟨7, 522, by norm_num⟩
  · exact ⟨11, 519, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 540) : Row i := by
  interval_cases i
  · exact ⟨19, 512, by norm_num⟩
  · exact ⟨3, 529, by norm_num⟩
  · exact ⟨3, 530, by norm_num⟩
  · exact ⟨7, 527, by norm_num⟩
  · exact ⟨3, 532, by norm_num⟩
  · exact ⟨3, 533, by norm_num⟩
  · exact ⟨5, 532, by norm_num⟩
  · exact ⟨13, 525, by norm_num⟩
  · exact ⟨17, 522, by norm_num⟩
  · exact ⟨7, 533, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases541 (i : ℕ) (lo : 541 ≤ i) (hi : i ≤ 550) : Row i := by
  interval_cases i
  · exact ⟨31, 510, by norm_num⟩
  · exact ⟨41, 501, by norm_num⟩
  · exact ⟨29, 514, by norm_num⟩
  · exact ⟨3, 541, by norm_num⟩
  · exact ⟨11, 534, by norm_num⟩
  · exact ⟨11, 535, by norm_num⟩
  · exact ⟨67, 480, by norm_num⟩
  · exact ⟨11, 537, by norm_num⟩
  · exact ⟨7, 542, by norm_num⟩
  · exact ⟨37, 513, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 251 ≤ i) (hi : i ≤ 550) : Row i := by
  by_cases hb251 : i ≤ 260
  · exact cases251 i (by omega) hb251
  by_cases hb261 : i ≤ 270
  · exact cases261 i (by omega) hb261
  by_cases hb271 : i ≤ 280
  · exact cases271 i (by omega) hb271
  by_cases hb281 : i ≤ 290
  · exact cases281 i (by omega) hb281
  by_cases hb291 : i ≤ 300
  · exact cases291 i (by omega) hb291
  by_cases hb301 : i ≤ 310
  · exact cases301 i (by omega) hb301
  by_cases hb311 : i ≤ 320
  · exact cases311 i (by omega) hb311
  by_cases hb321 : i ≤ 330
  · exact cases321 i (by omega) hb321
  by_cases hb331 : i ≤ 340
  · exact cases331 i (by omega) hb331
  by_cases hb341 : i ≤ 350
  · exact cases341 i (by omega) hb341
  by_cases hb351 : i ≤ 360
  · exact cases351 i (by omega) hb351
  by_cases hb361 : i ≤ 370
  · exact cases361 i (by omega) hb361
  by_cases hb371 : i ≤ 380
  · exact cases371 i (by omega) hb371
  by_cases hb381 : i ≤ 390
  · exact cases381 i (by omega) hb381
  by_cases hb391 : i ≤ 400
  · exact cases391 i (by omega) hb391
  by_cases hb401 : i ≤ 410
  · exact cases401 i (by omega) hb401
  by_cases hb411 : i ≤ 420
  · exact cases411 i (by omega) hb411
  by_cases hb421 : i ≤ 430
  · exact cases421 i (by omega) hb421
  by_cases hb431 : i ≤ 440
  · exact cases431 i (by omega) hb431
  by_cases hb441 : i ≤ 450
  · exact cases441 i (by omega) hb441
  by_cases hb451 : i ≤ 460
  · exact cases451 i (by omega) hb451
  by_cases hb461 : i ≤ 470
  · exact cases461 i (by omega) hb461
  by_cases hb471 : i ≤ 480
  · exact cases471 i (by omega) hb471
  by_cases hb481 : i ≤ 490
  · exact cases481 i (by omega) hb481
  by_cases hb491 : i ≤ 500
  · exact cases491 i (by omega) hb491
  by_cases hb501 : i ≤ 510
  · exact cases501 i (by omega) hb501
  by_cases hb511 : i ≤ 520
  · exact cases511 i (by omega) hb511
  by_cases hb521 : i ≤ 530
  · exact cases521 i (by omega) hb521
  by_cases hb531 : i ≤ 540
  · exact cases531 i (by omega) hb531
  exact cases541 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a232186_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
