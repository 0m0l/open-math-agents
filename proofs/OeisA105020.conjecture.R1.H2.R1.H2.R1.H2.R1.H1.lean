import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Each row gives an explicit witness for the linear prime conditions.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a + b + 2 = 2 * i ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 215) : Row i := by
  interval_cases i
  · exact ⟨4, 396, by norm_num⟩
  · exact ⟨5, 397, by norm_num⟩
  · exact ⟨9, 395, by norm_num⟩
  · exact ⟨1, 405, by norm_num⟩
  · exact ⟨11, 397, by norm_num⟩
  · exact ⟨0, 410, by norm_num⟩
  · exact ⟨1, 411, by norm_num⟩
  · exact ⟨4, 410, by norm_num⟩
  · exact ⟨0, 416, by norm_num⟩
  · exact ⟨2, 416, by norm_num⟩
  · exact ⟨1, 419, by norm_num⟩
  · exact ⟨0, 422, by norm_num⟩
  · exact ⟨0, 424, by norm_num⟩
  · exact ⟨1, 425, by norm_num⟩
  · exact ⟨4, 424, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases216 (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨5, 425, by norm_num⟩
  · exact ⟨1, 431, by norm_num⟩
  · exact ⟨9, 425, by norm_num⟩
  · exact ⟨1, 435, by norm_num⟩
  · exact ⟨16, 422, by norm_num⟩
  · exact ⟨0, 440, by norm_num⟩
  · exact ⟨0, 442, by norm_num⟩
  · exact ⟨0, 444, by norm_num⟩
  · exact ⟨0, 446, by norm_num⟩
  · exact ⟨1, 447, by norm_num⟩
  · exact ⟨0, 450, by norm_num⟩
  · exact ⟨0, 452, by norm_num⟩
  · exact ⟨0, 454, by norm_num⟩
  · exact ⟨2, 454, by norm_num⟩
  · exact ⟨1, 457, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
  · exact ⟨0, 460, by norm_num⟩
  · exact ⟨2, 460, by norm_num⟩
  · exact ⟨0, 464, by norm_num⟩
  · exact ⟨0, 466, by norm_num⟩
  · exact ⟨2, 466, by norm_num⟩
  · exact ⟨4, 466, by norm_num⟩
  · exact ⟨1, 471, by norm_num⟩
  · exact ⟨0, 474, by norm_num⟩
  · exact ⟨1, 475, by norm_num⟩
  · exact ⟨4, 474, by norm_num⟩
  · exact ⟨0, 480, by norm_num⟩
  · exact ⟨2, 480, by norm_num⟩
  · exact ⟨4, 480, by norm_num⟩
  · exact ⟨1, 485, by norm_num⟩
  · exact ⟨17, 471, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨5, 485, by norm_num⟩
  · exact ⟨1, 491, by norm_num⟩
  · exact ⟨0, 494, by norm_num⟩
  · exact ⟨2, 494, by norm_num⟩
  · exact ⟨4, 494, by norm_num⟩
  · exact ⟨1, 499, by norm_num⟩
  · exact ⟨0, 502, by norm_num⟩
  · exact ⟨2, 502, by norm_num⟩
  · exact ⟨1, 505, by norm_num⟩
  · exact ⟨1, 507, by norm_num⟩
  · exact ⟨0, 510, by norm_num⟩
  · exact ⟨0, 512, by norm_num⟩
  · exact ⟨2, 512, by norm_num⟩
  · exact ⟨4, 512, by norm_num⟩
  · exact ⟨1, 517, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
  · exact ⟨1, 519, by norm_num⟩
  · exact ⟨5, 517, by norm_num⟩
  · exact ⟨5, 519, by norm_num⟩
  · exact ⟨0, 526, by norm_num⟩
  · exact ⟨1, 527, by norm_num⟩
  · exact ⟨0, 530, by norm_num⟩
  · exact ⟨2, 530, by norm_num⟩
  · exact ⟨4, 530, by norm_num⟩
  · exact ⟨1, 535, by norm_num⟩
  · exact ⟨1, 537, by norm_num⟩
  · exact ⟨5, 535, by norm_num⟩
  · exact ⟨0, 542, by norm_num⟩
  · exact ⟨0, 544, by norm_num⟩
  · exact ⟨2, 544, by norm_num⟩
  · exact ⟨4, 544, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨0, 550, by norm_num⟩
  · exact ⟨0, 552, by norm_num⟩
  · exact ⟨0, 554, by norm_num⟩
  · exact ⟨0, 556, by norm_num⟩
  · exact ⟨2, 556, by norm_num⟩
  · exact ⟨1, 559, by norm_num⟩
  · exact ⟨1, 561, by norm_num⟩
  · exact ⟨0, 564, by norm_num⟩
  · exact ⟨2, 564, by norm_num⟩
  · exact ⟨4, 564, by norm_num⟩
  · exact ⟨6, 564, by norm_num⟩
  · exact ⟨1, 571, by norm_num⟩
  · exact ⟨10, 564, by norm_num⟩
  · exact ⟨0, 576, by norm_num⟩
  · exact ⟨1, 577, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨4, 576, by norm_num⟩
  · exact ⟨0, 582, by norm_num⟩
  · exact ⟨0, 584, by norm_num⟩
  · exact ⟨1, 585, by norm_num⟩
  · exact ⟨1, 587, by norm_num⟩
  · exact ⟨0, 590, by norm_num⟩
  · exact ⟨0, 592, by norm_num⟩
  · exact ⟨0, 594, by norm_num⟩
  · exact ⟨0, 596, by norm_num⟩
  · exact ⟨2, 596, by norm_num⟩
  · exact ⟨0, 600, by norm_num⟩
  · exact ⟨1, 601, by norm_num⟩
  · exact ⟨0, 604, by norm_num⟩
  · exact ⟨0, 606, by norm_num⟩
  · exact ⟨2, 606, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨4, 606, by norm_num⟩
  · exact ⟨1, 611, by norm_num⟩
  · exact ⟨0, 614, by norm_num⟩
  · exact ⟨1, 615, by norm_num⟩
  · exact ⟨1, 617, by norm_num⟩
  · exact ⟨0, 620, by norm_num⟩
  · exact ⟨0, 622, by norm_num⟩
  · exact ⟨2, 622, by norm_num⟩
  · exact ⟨4, 622, by norm_num⟩
  · exact ⟨1, 627, by norm_num⟩
  · exact ⟨9, 621, by norm_num⟩
  · exact ⟨1, 631, by norm_num⟩
  · exact ⟨12, 622, by norm_num⟩
  · exact ⟨0, 636, by norm_num⟩
  · exact ⟨2, 636, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨0, 640, by norm_num⟩
  · exact ⟨1, 641, by norm_num⟩
  · exact ⟨4, 640, by norm_num⟩
  · exact ⟨1, 645, by norm_num⟩
  · exact ⟨1, 647, by norm_num⟩
  · exact ⟨0, 650, by norm_num⟩
  · exact ⟨0, 652, by norm_num⟩
  · exact ⟨0, 654, by norm_num⟩
  · exact ⟨0, 656, by norm_num⟩
  · exact ⟨2, 656, by norm_num⟩
  · exact ⟨0, 660, by norm_num⟩
  · exact ⟨2, 660, by norm_num⟩
  · exact ⟨4, 660, by norm_num⟩
  · exact ⟨0, 666, by norm_num⟩
  · exact ⟨2, 666, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨0, 670, by norm_num⟩
  · exact ⟨2, 670, by norm_num⟩
  · exact ⟨0, 674, by norm_num⟩
  · exact ⟨1, 675, by norm_num⟩
  · exact ⟨4, 674, by norm_num⟩
  · exact ⟨5, 675, by norm_num⟩
  · exact ⟨0, 682, by norm_num⟩
  · exact ⟨0, 684, by norm_num⟩
  · exact ⟨2, 684, by norm_num⟩
  · exact ⟨1, 687, by norm_num⟩
  · exact ⟨6, 684, by norm_num⟩
  · exact ⟨0, 692, by norm_num⟩
  · exact ⟨2, 692, by norm_num⟩
  · exact ⟨1, 695, by norm_num⟩
  · exact ⟨6, 692, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
  · exact ⟨1, 699, by norm_num⟩
  · exact ⟨0, 702, by norm_num⟩
  · exact ⟨0, 704, by norm_num⟩
  · exact ⟨0, 706, by norm_num⟩
  · exact ⟨2, 706, by norm_num⟩
  · exact ⟨1, 709, by norm_num⟩
  · exact ⟨1, 711, by norm_num⟩
  · exact ⟨5, 709, by norm_num⟩
  · exact ⟨1, 715, by norm_num⟩
  · exact ⟨9, 709, by norm_num⟩
  · exact ⟨0, 720, by norm_num⟩
  · exact ⟨0, 722, by norm_num⟩
  · exact ⟨2, 722, by norm_num⟩
  · exact ⟨0, 726, by norm_num⟩
  · exact ⟨2, 726, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨4, 726, by norm_num⟩
  · exact ⟨6, 726, by norm_num⟩
  · exact ⟨9, 725, by norm_num⟩
  · exact ⟨0, 736, by norm_num⟩
  · exact ⟨2, 736, by norm_num⟩
  · exact ⟨0, 740, by norm_num⟩
  · exact ⟨2, 740, by norm_num⟩
  · exact ⟨4, 740, by norm_num⟩
  · exact ⟨0, 746, by norm_num⟩
  · exact ⟨2, 746, by norm_num⟩
  · exact ⟨0, 750, by norm_num⟩
  · exact ⟨0, 752, by norm_num⟩
  · exact ⟨2, 752, by norm_num⟩
  · exact ⟨4, 752, by norm_num⟩
  · exact ⟨1, 757, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨0, 760, by norm_num⟩
  · exact ⟨2, 760, by norm_num⟩
  · exact ⟨0, 764, by norm_num⟩
  · exact ⟨0, 766, by norm_num⟩
  · exact ⟨2, 766, by norm_num⟩
  · exact ⟨1, 769, by norm_num⟩
  · exact ⟨0, 772, by norm_num⟩
  · exact ⟨0, 774, by norm_num⟩
  · exact ⟨0, 776, by norm_num⟩
  · exact ⟨2, 776, by norm_num⟩
  · exact ⟨4, 776, by norm_num⟩
  · exact ⟨6, 776, by norm_num⟩
  · exact ⟨9, 775, by norm_num⟩
  · exact ⟨0, 786, by norm_num⟩
  · exact ⟨1, 787, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨4, 786, by norm_num⟩
  · exact ⟨0, 792, by norm_num⟩
  · exact ⟨2, 792, by norm_num⟩
  · exact ⟨0, 796, by norm_num⟩
  · exact ⟨1, 797, by norm_num⟩
  · exact ⟨1, 799, by norm_num⟩
  · exact ⟨1, 801, by norm_num⟩
  · exact ⟨0, 804, by norm_num⟩
  · exact ⟨2, 804, by norm_num⟩
  · exact ⟨4, 804, by norm_num⟩
  · exact ⟨1, 809, by norm_num⟩
  · exact ⟨11, 801, by norm_num⟩
  · exact ⟨5, 809, by norm_num⟩
  · exact ⟨0, 816, by norm_num⟩
  · exact ⟨1, 817, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
  · exact ⟨4, 816, by norm_num⟩
  · exact ⟨1, 821, by norm_num⟩
  · exact ⟨0, 824, by norm_num⟩
  · exact ⟨1, 825, by norm_num⟩
  · exact ⟨1, 827, by norm_num⟩
  · exact ⟨0, 830, by norm_num⟩
  · exact ⟨0, 832, by norm_num⟩
  · exact ⟨0, 834, by norm_num⟩
  · exact ⟨0, 836, by norm_num⟩
  · exact ⟨2, 836, by norm_num⟩
  · exact ⟨4, 836, by norm_num⟩
  · exact ⟨0, 842, by norm_num⟩
  · exact ⟨2, 842, by norm_num⟩
  · exact ⟨1, 845, by norm_num⟩
  · exact ⟨6, 842, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨0, 850, by norm_num⟩
  · exact ⟨0, 852, by norm_num⟩
  · exact ⟨2, 852, by norm_num⟩
  · exact ⟨4, 852, by norm_num⟩
  · exact ⟨6, 852, by norm_num⟩
  · exact ⟨0, 860, by norm_num⟩
  · exact ⟨0, 862, by norm_num⟩
  · exact ⟨2, 862, by norm_num⟩
  · exact ⟨1, 865, by norm_num⟩
  · exact ⟨1, 867, by norm_num⟩
  · exact ⟨0, 870, by norm_num⟩
  · exact ⟨1, 871, by norm_num⟩
  · exact ⟨4, 870, by norm_num⟩
  · exact ⟨5, 871, by norm_num⟩
  · exact ⟨11, 867, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨1, 879, by norm_num⟩
  · exact ⟨11, 871, by norm_num⟩
  · exact ⟨5, 879, by norm_num⟩
  · exact ⟨0, 886, by norm_num⟩
  · exact ⟨2, 886, by norm_num⟩
  · exact ⟨0, 890, by norm_num⟩
  · exact ⟨2, 890, by norm_num⟩
  · exact ⟨4, 890, by norm_num⟩
  · exact ⟨6, 890, by norm_num⟩
  · exact ⟨12, 886, by norm_num⟩
  · exact ⟨0, 900, by norm_num⟩
  · exact ⟨0, 902, by norm_num⟩
  · exact ⟨0, 904, by norm_num⟩
  · exact ⟨0, 906, by norm_num⟩
  · exact ⟨1, 907, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨4, 906, by norm_num⟩
  · exact ⟨0, 912, by norm_num⟩
  · exact ⟨2, 912, by norm_num⟩
  · exact ⟨0, 916, by norm_num⟩
  · exact ⟨2, 916, by norm_num⟩
  · exact ⟨0, 920, by norm_num⟩
  · exact ⟨2, 920, by norm_num⟩
  · exact ⟨4, 920, by norm_num⟩
  · exact ⟨0, 926, by norm_num⟩
  · exact ⟨1, 927, by norm_num⟩
  · exact ⟨1, 929, by norm_num⟩
  · exact ⟨5, 927, by norm_num⟩
  · exact ⟨5, 929, by norm_num⟩
  · exact ⟨0, 936, by norm_num⟩
  · exact ⟨2, 936, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨0, 940, by norm_num⟩
  · exact ⟨0, 942, by norm_num⟩
  · exact ⟨2, 942, by norm_num⟩
  · exact ⟨0, 946, by norm_num⟩
  · exact ⟨1, 947, by norm_num⟩
  · exact ⟨1, 949, by norm_num⟩
  · exact ⟨5, 947, by norm_num⟩
  · exact ⟨5, 949, by norm_num⟩
  · exact ⟨0, 956, by norm_num⟩
  · exact ⟨1, 957, by norm_num⟩
  · exact ⟨4, 956, by norm_num⟩
  · exact ⟨0, 962, by norm_num⟩
  · exact ⟨0, 964, by norm_num⟩
  · exact ⟨2, 964, by norm_num⟩
  · exact ⟨4, 964, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨0, 970, by norm_num⟩
  · exact ⟨0, 972, by norm_num⟩
  · exact ⟨0, 974, by norm_num⟩
  · exact ⟨1, 975, by norm_num⟩
  · exact ⟨1, 977, by norm_num⟩
  · exact ⟨1, 979, by norm_num⟩
  · exact ⟨5, 977, by norm_num⟩
  · exact ⟨5, 979, by norm_num⟩
  · exact ⟨0, 986, by norm_num⟩
  · exact ⟨2, 986, by norm_num⟩
  · exact ⟨4, 986, by norm_num⟩
  · exact ⟨1, 991, by norm_num⟩
  · exact ⟨15, 979, by norm_num⟩
  · exact ⟨5, 991, by norm_num⟩
  · exact ⟨12, 986, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh _ _
  exact allCases n (by omega) hh
