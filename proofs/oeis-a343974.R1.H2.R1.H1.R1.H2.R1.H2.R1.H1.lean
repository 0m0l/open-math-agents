import OMAReductions.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Choose a so that 6a+5 starts a twin pair and 6(i−a)+7 is prime.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a+b=i ∧ (6*a+5).Prime ∧ (6*a+7).Prime ∧ (6*b+7).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
  · exact ⟨0, 351, by norm_num⟩
  · exact ⟨1, 351, by norm_num⟩
  · exact ⟨2, 351, by norm_num⟩
  · exact ⟨0, 354, by norm_num⟩
  · exact ⟨0, 355, by norm_num⟩
  · exact ⟨0, 356, by norm_num⟩
  · exact ⟨1, 356, by norm_num⟩
  · exact ⟨2, 356, by norm_num⟩
  · exact ⟨0, 359, by norm_num⟩
  · exact ⟨1, 359, by norm_num⟩
  · exact ⟨2, 359, by norm_num⟩
  · exact ⟨0, 362, by norm_num⟩
  · exact ⟨1, 362, by norm_num⟩
  · exact ⟨2, 362, by norm_num⟩
  · exact ⟨6, 359, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨0, 366, by norm_num⟩
  · exact ⟨1, 366, by norm_num⟩
  · exact ⟨2, 366, by norm_num⟩
  · exact ⟨0, 369, by norm_num⟩
  · exact ⟨1, 369, by norm_num⟩
  · exact ⟨2, 369, by norm_num⟩
  · exact ⟨0, 372, by norm_num⟩
  · exact ⟨1, 372, by norm_num⟩
  · exact ⟨0, 374, by norm_num⟩
  · exact ⟨1, 374, by norm_num⟩
  · exact ⟨2, 374, by norm_num⟩
  · exact ⟨0, 377, by norm_num⟩
  · exact ⟨1, 377, by norm_num⟩
  · exact ⟨0, 379, by norm_num⟩
  · exact ⟨0, 380, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨0, 381, by norm_num⟩
  · exact ⟨1, 381, by norm_num⟩
  · exact ⟨2, 381, by norm_num⟩
  · exact ⟨0, 384, by norm_num⟩
  · exact ⟨1, 384, by norm_num⟩
  · exact ⟨2, 384, by norm_num⟩
  · exact ⟨6, 381, by norm_num⟩
  · exact ⟨4, 384, by norm_num⟩
  · exact ⟨0, 389, by norm_num⟩
  · exact ⟨0, 390, by norm_num⟩
  · exact ⟨1, 390, by norm_num⟩
  · exact ⟨2, 390, by norm_num⟩
  · exact ⟨4, 389, by norm_num⟩
  · exact ⟨0, 394, by norm_num⟩
  · exact ⟨0, 395, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨0, 396, by norm_num⟩
  · exact ⟨0, 397, by norm_num⟩
  · exact ⟨1, 397, by norm_num⟩
  · exact ⟨2, 397, by norm_num⟩
  · exact ⟨4, 396, by norm_num⟩
  · exact ⟨4, 397, by norm_num⟩
  · exact ⟨6, 396, by norm_num⟩
  · exact ⟨6, 397, by norm_num⟩
  · exact ⟨9, 395, by norm_num⟩
  · exact ⟨0, 405, by norm_num⟩
  · exact ⟨1, 405, by norm_num⟩
  · exact ⟨2, 405, by norm_num⟩
  · exact ⟨11, 397, by norm_num⟩
  · exact ⟨4, 405, by norm_num⟩
  · exact ⟨0, 410, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
  · exact ⟨0, 411, by norm_num⟩
  · exact ⟨1, 411, by norm_num⟩
  · exact ⟨2, 411, by norm_num⟩
  · exact ⟨4, 410, by norm_num⟩
  · exact ⟨4, 411, by norm_num⟩
  · exact ⟨0, 416, by norm_num⟩
  · exact ⟨1, 416, by norm_num⟩
  · exact ⟨2, 416, by norm_num⟩
  · exact ⟨0, 419, by norm_num⟩
  · exact ⟨1, 419, by norm_num⟩
  · exact ⟨2, 419, by norm_num⟩
  · exact ⟨0, 422, by norm_num⟩
  · exact ⟨1, 422, by norm_num⟩
  · exact ⟨0, 424, by norm_num⟩
  · exact ⟨0, 425, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨1, 425, by norm_num⟩
  · exact ⟨2, 425, by norm_num⟩
  · exact ⟨4, 424, by norm_num⟩
  · exact ⟨4, 425, by norm_num⟩
  · exact ⟨6, 424, by norm_num⟩
  · exact ⟨0, 431, by norm_num⟩
  · exact ⟨1, 431, by norm_num⟩
  · exact ⟨2, 431, by norm_num⟩
  · exact ⟨9, 425, by norm_num⟩
  · exact ⟨0, 435, by norm_num⟩
  · exact ⟨1, 435, by norm_num⟩
  · exact ⟨2, 435, by norm_num⟩
  · exact ⟨16, 422, by norm_num⟩
  · exact ⟨4, 435, by norm_num⟩
  · exact ⟨0, 440, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨1, 440, by norm_num⟩
  · exact ⟨0, 442, by norm_num⟩
  · exact ⟨1, 442, by norm_num⟩
  · exact ⟨0, 444, by norm_num⟩
  · exact ⟨0, 445, by norm_num⟩
  · exact ⟨0, 446, by norm_num⟩
  · exact ⟨0, 447, by norm_num⟩
  · exact ⟨1, 447, by norm_num⟩
  · exact ⟨2, 447, by norm_num⟩
  · exact ⟨0, 450, by norm_num⟩
  · exact ⟨0, 451, by norm_num⟩
  · exact ⟨0, 452, by norm_num⟩
  · exact ⟨1, 452, by norm_num⟩
  · exact ⟨0, 454, by norm_num⟩
  · exact ⟨1, 454, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨2, 454, by norm_num⟩
  · exact ⟨0, 457, by norm_num⟩
  · exact ⟨1, 457, by norm_num⟩
  · exact ⟨2, 457, by norm_num⟩
  · exact ⟨0, 460, by norm_num⟩
  · exact ⟨1, 460, by norm_num⟩
  · exact ⟨2, 460, by norm_num⟩
  · exact ⟨6, 457, by norm_num⟩
  · exact ⟨0, 464, by norm_num⟩
  · exact ⟨0, 465, by norm_num⟩
  · exact ⟨0, 466, by norm_num⟩
  · exact ⟨1, 466, by norm_num⟩
  · exact ⟨2, 466, by norm_num⟩
  · exact ⟨4, 465, by norm_num⟩
  · exact ⟨4, 466, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨0, 471, by norm_num⟩
  · exact ⟨1, 471, by norm_num⟩
  · exact ⟨2, 471, by norm_num⟩
  · exact ⟨0, 474, by norm_num⟩
  · exact ⟨0, 475, by norm_num⟩
  · exact ⟨1, 475, by norm_num⟩
  · exact ⟨2, 475, by norm_num⟩
  · exact ⟨4, 474, by norm_num⟩
  · exact ⟨4, 475, by norm_num⟩
  · exact ⟨0, 480, by norm_num⟩
  · exact ⟨1, 480, by norm_num⟩
  · exact ⟨2, 480, by norm_num⟩
  · exact ⟨9, 474, by norm_num⟩
  · exact ⟨4, 480, by norm_num⟩
  · exact ⟨0, 485, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨1, 485, by norm_num⟩
  · exact ⟨2, 485, by norm_num⟩
  · exact ⟨17, 471, by norm_num⟩
  · exact ⟨4, 485, by norm_num⟩
  · exact ⟨16, 474, by norm_num⟩
  · exact ⟨0, 491, by norm_num⟩
  · exact ⟨1, 491, by norm_num⟩
  · exact ⟨2, 491, by norm_num⟩
  · exact ⟨0, 494, by norm_num⟩
  · exact ⟨1, 494, by norm_num⟩
  · exact ⟨2, 494, by norm_num⟩
  · exact ⟨6, 491, by norm_num⟩
  · exact ⟨4, 494, by norm_num⟩
  · exact ⟨0, 499, by norm_num⟩
  · exact ⟨1, 499, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases501 (i : ℕ) (lo : 501 ≤ i) (hi : i ≤ 515) : Row i := by
  interval_cases i
  · exact ⟨2, 499, by norm_num⟩
  · exact ⟨0, 502, by norm_num⟩
  · exact ⟨1, 502, by norm_num⟩
  · exact ⟨2, 502, by norm_num⟩
  · exact ⟨0, 505, by norm_num⟩
  · exact ⟨1, 505, by norm_num⟩
  · exact ⟨0, 507, by norm_num⟩
  · exact ⟨1, 507, by norm_num⟩
  · exact ⟨0, 509, by norm_num⟩
  · exact ⟨0, 510, by norm_num⟩
  · exact ⟨1, 510, by norm_num⟩
  · exact ⟨0, 512, by norm_num⟩
  · exact ⟨1, 512, by norm_num⟩
  · exact ⟨2, 512, by norm_num⟩
  · exact ⟨6, 509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases516 (i : ℕ) (lo : 516 ≤ i) (hi : i ≤ 530) : Row i := by
  interval_cases i
  · exact ⟨4, 512, by norm_num⟩
  · exact ⟨0, 517, by norm_num⟩
  · exact ⟨1, 517, by norm_num⟩
  · exact ⟨0, 519, by norm_num⟩
  · exact ⟨1, 519, by norm_num⟩
  · exact ⟨2, 519, by norm_num⟩
  · exact ⟨17, 505, by norm_num⟩
  · exact ⟨4, 519, by norm_num⟩
  · exact ⟨17, 507, by norm_num⟩
  · exact ⟨6, 519, by norm_num⟩
  · exact ⟨0, 526, by norm_num⟩
  · exact ⟨0, 527, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩
  · exact ⟨0, 529, by norm_num⟩
  · exact ⟨0, 530, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases531 (i : ℕ) (lo : 531 ≤ i) (hi : i ≤ 545) : Row i := by
  interval_cases i
  · exact ⟨1, 530, by norm_num⟩
  · exact ⟨2, 530, by norm_num⟩
  · exact ⟨4, 529, by norm_num⟩
  · exact ⟨4, 530, by norm_num⟩
  · exact ⟨0, 535, by norm_num⟩
  · exact ⟨1, 535, by norm_num⟩
  · exact ⟨0, 537, by norm_num⟩
  · exact ⟨1, 537, by norm_num⟩
  · exact ⟨2, 537, by norm_num⟩
  · exact ⟨11, 529, by norm_num⟩
  · exact ⟨0, 541, by norm_num⟩
  · exact ⟨0, 542, by norm_num⟩
  · exact ⟨1, 542, by norm_num⟩
  · exact ⟨0, 544, by norm_num⟩
  · exact ⟨1, 544, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases546 (i : ℕ) (lo : 546 ≤ i) (hi : i ≤ 560) : Row i := by
  interval_cases i
  · exact ⟨2, 544, by norm_num⟩
  · exact ⟨6, 541, by norm_num⟩
  · exact ⟨4, 544, by norm_num⟩
  · exact ⟨0, 549, by norm_num⟩
  · exact ⟨0, 550, by norm_num⟩
  · exact ⟨0, 551, by norm_num⟩
  · exact ⟨0, 552, by norm_num⟩
  · exact ⟨1, 552, by norm_num⟩
  · exact ⟨0, 554, by norm_num⟩
  · exact ⟨1, 554, by norm_num⟩
  · exact ⟨0, 556, by norm_num⟩
  · exact ⟨1, 556, by norm_num⟩
  · exact ⟨2, 556, by norm_num⟩
  · exact ⟨0, 559, by norm_num⟩
  · exact ⟨1, 559, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases561 (i : ℕ) (lo : 561 ≤ i) (hi : i ≤ 575) : Row i := by
  interval_cases i
  · exact ⟨0, 561, by norm_num⟩
  · exact ⟨1, 561, by norm_num⟩
  · exact ⟨2, 561, by norm_num⟩
  · exact ⟨0, 564, by norm_num⟩
  · exact ⟨1, 564, by norm_num⟩
  · exact ⟨2, 564, by norm_num⟩
  · exact ⟨6, 561, by norm_num⟩
  · exact ⟨4, 564, by norm_num⟩
  · exact ⟨17, 552, by norm_num⟩
  · exact ⟨6, 564, by norm_num⟩
  · exact ⟨0, 571, by norm_num⟩
  · exact ⟨1, 571, by norm_num⟩
  · exact ⟨2, 571, by norm_num⟩
  · exact ⟨22, 552, by norm_num⟩
  · exact ⟨0, 575, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases576 (i : ℕ) (lo : 576 ≤ i) (hi : i ≤ 590) : Row i := by
  interval_cases i
  · exact ⟨0, 576, by norm_num⟩
  · exact ⟨0, 577, by norm_num⟩
  · exact ⟨1, 577, by norm_num⟩
  · exact ⟨2, 577, by norm_num⟩
  · exact ⟨4, 576, by norm_num⟩
  · exact ⟨4, 577, by norm_num⟩
  · exact ⟨0, 582, by norm_num⟩
  · exact ⟨1, 582, by norm_num⟩
  · exact ⟨0, 584, by norm_num⟩
  · exact ⟨0, 585, by norm_num⟩
  · exact ⟨1, 585, by norm_num⟩
  · exact ⟨0, 587, by norm_num⟩
  · exact ⟨1, 587, by norm_num⟩
  · exact ⟨0, 589, by norm_num⟩
  · exact ⟨0, 590, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases591 (i : ℕ) (lo : 591 ≤ i) (hi : i ≤ 605) : Row i := by
  interval_cases i
  · exact ⟨1, 590, by norm_num⟩
  · exact ⟨0, 592, by norm_num⟩
  · exact ⟨1, 592, by norm_num⟩
  · exact ⟨0, 594, by norm_num⟩
  · exact ⟨1, 594, by norm_num⟩
  · exact ⟨0, 596, by norm_num⟩
  · exact ⟨1, 596, by norm_num⟩
  · exact ⟨2, 596, by norm_num⟩
  · exact ⟨9, 590, by norm_num⟩
  · exact ⟨0, 600, by norm_num⟩
  · exact ⟨0, 601, by norm_num⟩
  · exact ⟨1, 601, by norm_num⟩
  · exact ⟨2, 601, by norm_num⟩
  · exact ⟨0, 604, by norm_num⟩
  · exact ⟨0, 605, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases606 (i : ℕ) (lo : 606 ≤ i) (hi : i ≤ 620) : Row i := by
  interval_cases i
  · exact ⟨0, 606, by norm_num⟩
  · exact ⟨1, 606, by norm_num⟩
  · exact ⟨2, 606, by norm_num⟩
  · exact ⟨4, 605, by norm_num⟩
  · exact ⟨4, 606, by norm_num⟩
  · exact ⟨0, 611, by norm_num⟩
  · exact ⟨1, 611, by norm_num⟩
  · exact ⟨2, 611, by norm_num⟩
  · exact ⟨0, 614, by norm_num⟩
  · exact ⟨0, 615, by norm_num⟩
  · exact ⟨1, 615, by norm_num⟩
  · exact ⟨0, 617, by norm_num⟩
  · exact ⟨1, 617, by norm_num⟩
  · exact ⟨2, 617, by norm_num⟩
  · exact ⟨0, 620, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases621 (i : ℕ) (lo : 621 ≤ i) (hi : i ≤ 635) : Row i := by
  interval_cases i
  · exact ⟨0, 621, by norm_num⟩
  · exact ⟨0, 622, by norm_num⟩
  · exact ⟨1, 622, by norm_num⟩
  · exact ⟨2, 622, by norm_num⟩
  · exact ⟨4, 621, by norm_num⟩
  · exact ⟨4, 622, by norm_num⟩
  · exact ⟨0, 627, by norm_num⟩
  · exact ⟨1, 627, by norm_num⟩
  · exact ⟨2, 627, by norm_num⟩
  · exact ⟨9, 621, by norm_num⟩
  · exact ⟨0, 631, by norm_num⟩
  · exact ⟨1, 631, by norm_num⟩
  · exact ⟨2, 631, by norm_num⟩
  · exact ⟨17, 617, by norm_num⟩
  · exact ⟨4, 631, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases636 (i : ℕ) (lo : 636 ≤ i) (hi : i ≤ 650) : Row i := by
  interval_cases i
  · exact ⟨0, 636, by norm_num⟩
  · exact ⟨1, 636, by norm_num⟩
  · exact ⟨2, 636, by norm_num⟩
  · exact ⟨17, 622, by norm_num⟩
  · exact ⟨0, 640, by norm_num⟩
  · exact ⟨0, 641, by norm_num⟩
  · exact ⟨1, 641, by norm_num⟩
  · exact ⟨2, 641, by norm_num⟩
  · exact ⟨4, 640, by norm_num⟩
  · exact ⟨0, 645, by norm_num⟩
  · exact ⟨1, 645, by norm_num⟩
  · exact ⟨0, 647, by norm_num⟩
  · exact ⟨1, 647, by norm_num⟩
  · exact ⟨2, 647, by norm_num⟩
  · exact ⟨0, 650, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 650) : Row i := by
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
  by_cases hb486 : i ≤ 500
  · exact cases486 i (by omega) hb486
  by_cases hb501 : i ≤ 515
  · exact cases501 i (by omega) hb501
  by_cases hb516 : i ≤ 530
  · exact cases516 i (by omega) hb516
  by_cases hb531 : i ≤ 545
  · exact cases531 i (by omega) hb531
  by_cases hb546 : i ≤ 560
  · exact cases546 i (by omega) hb546
  by_cases hb561 : i ≤ 575
  · exact cases561 i (by omega) hb561
  by_cases hb576 : i ≤ 590
  · exact cases576 i (by omega) hb576
  by_cases hb591 : i ≤ 605
  · exact cases591 i (by omega) hb591
  by_cases hb606 : i ≤ 620
  · exact cases606 i (by omega) hb606
  by_cases hb621 : i ≤ 635
  · exact cases621 i (by omega) hb621
  exact cases636 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  exact allCases n (by omega) hhi
