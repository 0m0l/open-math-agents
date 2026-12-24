import OMAReductions.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Each row gives an explicit witness for the linear prime conditions.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a + b + 2 = 2 * i ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 215) : Row i := by
  interval_cases i
  · exact ⟨0, 400, by norm_num⟩
  · exact ⟨0, 402, by norm_num⟩
  · exact ⟨2, 402, by norm_num⟩
  · exact ⟨0, 406, by norm_num⟩
  · exact ⟨0, 408, by norm_num⟩
  · exact ⟨2, 408, by norm_num⟩
  · exact ⟨1, 411, by norm_num⟩
  · exact ⟨6, 408, by norm_num⟩
  · exact ⟨5, 411, by norm_num⟩
  · exact ⟨10, 408, by norm_num⟩
  · exact ⟨0, 420, by norm_num⟩
  · exact ⟨0, 422, by norm_num⟩
  · exact ⟨1, 423, by norm_num⟩
  · exact ⟨4, 422, by norm_num⟩
  · exact ⟨0, 428, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases216 (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨0, 430, by norm_num⟩
  · exact ⟨2, 430, by norm_num⟩
  · exact ⟨1, 433, by norm_num⟩
  · exact ⟨1, 435, by norm_num⟩
  · exact ⟨1, 437, by norm_num⟩
  · exact ⟨5, 435, by norm_num⟩
  · exact ⟨0, 442, by norm_num⟩
  · exact ⟨2, 442, by norm_num⟩
  · exact ⟨0, 446, by norm_num⟩
  · exact ⟨0, 448, by norm_num⟩
  · exact ⟨0, 450, by norm_num⟩
  · exact ⟨2, 450, by norm_num⟩
  · exact ⟨1, 453, by norm_num⟩
  · exact ⟨1, 455, by norm_num⟩
  · exact ⟨1, 457, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
  · exact ⟨5, 455, by norm_num⟩
  · exact ⟨1, 461, by norm_num⟩
  · exact ⟨1, 463, by norm_num⟩
  · exact ⟨1, 465, by norm_num⟩
  · exact ⟨0, 468, by norm_num⟩
  · exact ⟨2, 468, by norm_num⟩
  · exact ⟨0, 472, by norm_num⟩
  · exact ⟨2, 472, by norm_num⟩
  · exact ⟨1, 475, by norm_num⟩
  · exact ⟨0, 478, by norm_num⟩
  · exact ⟨2, 478, by norm_num⟩
  · exact ⟨0, 482, by norm_num⟩
  · exact ⟨1, 483, by norm_num⟩
  · exact ⟨0, 486, by norm_num⟩
  · exact ⟨0, 488, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨2, 488, by norm_num⟩
  · exact ⟨0, 492, by norm_num⟩
  · exact ⟨1, 493, by norm_num⟩
  · exact ⟨4, 492, by norm_num⟩
  · exact ⟨0, 498, by norm_num⟩
  · exact ⟨0, 500, by norm_num⟩
  · exact ⟨0, 502, by norm_num⟩
  · exact ⟨2, 502, by norm_num⟩
  · exact ⟨1, 505, by norm_num⟩
  · exact ⟨6, 502, by norm_num⟩
  · exact ⟨5, 505, by norm_num⟩
  · exact ⟨0, 512, by norm_num⟩
  · exact ⟨1, 513, by norm_num⟩
  · exact ⟨4, 512, by norm_num⟩
  · exact ⟨0, 518, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
  · exact ⟨2, 518, by norm_num⟩
  · exact ⟨1, 521, by norm_num⟩
  · exact ⟨6, 518, by norm_num⟩
  · exact ⟨0, 526, by norm_num⟩
  · exact ⟨2, 526, by norm_num⟩
  · exact ⟨0, 530, by norm_num⟩
  · exact ⟨0, 532, by norm_num⟩
  · exact ⟨1, 533, by norm_num⟩
  · exact ⟨1, 535, by norm_num⟩
  · exact ⟨5, 533, by norm_num⟩
  · exact ⟨0, 540, by norm_num⟩
  · exact ⟨1, 541, by norm_num⟩
  · exact ⟨4, 540, by norm_num⟩
  · exact ⟨5, 541, by norm_num⟩
  · exact ⟨0, 548, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨2, 548, by norm_num⟩
  · exact ⟨0, 552, by norm_num⟩
  · exact ⟨1, 553, by norm_num⟩
  · exact ⟨0, 556, by norm_num⟩
  · exact ⟨0, 558, by norm_num⟩
  · exact ⟨0, 560, by norm_num⟩
  · exact ⟨2, 560, by norm_num⟩
  · exact ⟨1, 563, by norm_num⟩
  · exact ⟨0, 566, by norm_num⟩
  · exact ⟨1, 567, by norm_num⟩
  · exact ⟨4, 566, by norm_num⟩
  · exact ⟨5, 567, by norm_num⟩
  · exact ⟨1, 573, by norm_num⟩
  · exact ⟨0, 576, by norm_num⟩
  · exact ⟨2, 576, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨0, 580, by norm_num⟩
  · exact ⟨2, 580, by norm_num⟩
  · exact ⟨4, 580, by norm_num⟩
  · exact ⟨0, 586, by norm_num⟩
  · exact ⟨0, 588, by norm_num⟩
  · exact ⟨2, 588, by norm_num⟩
  · exact ⟨1, 591, by norm_num⟩
  · exact ⟨6, 588, by norm_num⟩
  · exact ⟨1, 595, by norm_num⟩
  · exact ⟨1, 597, by norm_num⟩
  · exact ⟨5, 595, by norm_num⟩
  · exact ⟨0, 602, by norm_num⟩
  · exact ⟨2, 602, by norm_num⟩
  · exact ⟨4, 602, by norm_num⟩
  · exact ⟨0, 608, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨0, 610, by norm_num⟩
  · exact ⟨1, 611, by norm_num⟩
  · exact ⟨4, 610, by norm_num⟩
  · exact ⟨1, 615, by norm_num⟩
  · exact ⟨0, 618, by norm_num⟩
  · exact ⟨2, 618, by norm_num⟩
  · exact ⟨4, 618, by norm_num⟩
  · exact ⟨6, 618, by norm_num⟩
  · exact ⟨0, 626, by norm_num⟩
  · exact ⟨0, 628, by norm_num⟩
  · exact ⟨2, 628, by norm_num⟩
  · exact ⟨0, 632, by norm_num⟩
  · exact ⟨2, 632, by norm_num⟩
  · exact ⟨1, 635, by norm_num⟩
  · exact ⟨1, 637, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨0, 640, by norm_num⟩
  · exact ⟨0, 642, by norm_num⟩
  · exact ⟨2, 642, by norm_num⟩
  · exact ⟨1, 645, by norm_num⟩
  · exact ⟨6, 642, by norm_num⟩
  · exact ⟨0, 650, by norm_num⟩
  · exact ⟨0, 652, by norm_num⟩
  · exact ⟨1, 653, by norm_num⟩
  · exact ⟨0, 656, by norm_num⟩
  · exact ⟨2, 656, by norm_num⟩
  · exact ⟨4, 656, by norm_num⟩
  · exact ⟨6, 656, by norm_num⟩
  · exact ⟨1, 663, by norm_num⟩
  · exact ⟨0, 666, by norm_num⟩
  · exact ⟨0, 668, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨2, 668, by norm_num⟩
  · exact ⟨4, 668, by norm_num⟩
  · exact ⟨1, 673, by norm_num⟩
  · exact ⟨9, 667, by norm_num⟩
  · exact ⟨0, 678, by norm_num⟩
  · exact ⟨0, 680, by norm_num⟩
  · exact ⟨2, 680, by norm_num⟩
  · exact ⟨4, 680, by norm_num⟩
  · exact ⟨0, 686, by norm_num⟩
  · exact ⟨0, 688, by norm_num⟩
  · exact ⟨2, 688, by norm_num⟩
  · exact ⟨1, 691, by norm_num⟩
  · exact ⟨6, 688, by norm_num⟩
  · exact ⟨5, 691, by norm_num⟩
  · exact ⟨10, 688, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
  · exact ⟨0, 700, by norm_num⟩
  · exact ⟨1, 701, by norm_num⟩
  · exact ⟨1, 703, by norm_num⟩
  · exact ⟨1, 705, by norm_num⟩
  · exact ⟨0, 708, by norm_num⟩
  · exact ⟨0, 710, by norm_num⟩
  · exact ⟨0, 712, by norm_num⟩
  · exact ⟨1, 713, by norm_num⟩
  · exact ⟨4, 712, by norm_num⟩
  · exact ⟨5, 713, by norm_num⟩
  · exact ⟨10, 710, by norm_num⟩
  · exact ⟨1, 721, by norm_num⟩
  · exact ⟨1, 723, by norm_num⟩
  · exact ⟨5, 721, by norm_num⟩
  · exact ⟨1, 727, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨0, 730, by norm_num⟩
  · exact ⟨1, 731, by norm_num⟩
  · exact ⟨1, 733, by norm_num⟩
  · exact ⟨1, 735, by norm_num⟩
  · exact ⟨5, 733, by norm_num⟩
  · exact ⟨0, 740, by norm_num⟩
  · exact ⟨0, 742, by norm_num⟩
  · exact ⟨2, 742, by norm_num⟩
  · exact ⟨1, 745, by norm_num⟩
  · exact ⟨1, 747, by norm_num⟩
  · exact ⟨5, 745, by norm_num⟩
  · exact ⟨0, 752, by norm_num⟩
  · exact ⟨2, 752, by norm_num⟩
  · exact ⟨0, 756, by norm_num⟩
  · exact ⟨2, 756, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨4, 756, by norm_num⟩
  · exact ⟨0, 762, by norm_num⟩
  · exact ⟨2, 762, by norm_num⟩
  · exact ⟨4, 762, by norm_num⟩
  · exact ⟨6, 762, by norm_num⟩
  · exact ⟨25, 745, by norm_num⟩
  · exact ⟨0, 772, by norm_num⟩
  · exact ⟨1, 773, by norm_num⟩
  · exact ⟨4, 772, by norm_num⟩
  · exact ⟨0, 778, by norm_num⟩
  · exact ⟨0, 780, by norm_num⟩
  · exact ⟨0, 782, by norm_num⟩
  · exact ⟨2, 782, by norm_num⟩
  · exact ⟨1, 785, by norm_num⟩
  · exact ⟨1, 787, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨0, 790, by norm_num⟩
  · exact ⟨2, 790, by norm_num⟩
  · exact ⟨4, 790, by norm_num⟩
  · exact ⟨0, 796, by norm_num⟩
  · exact ⟨0, 798, by norm_num⟩
  · exact ⟨2, 798, by norm_num⟩
  · exact ⟨1, 801, by norm_num⟩
  · exact ⟨6, 798, by norm_num⟩
  · exact ⟨5, 801, by norm_num⟩
  · exact ⟨10, 798, by norm_num⟩
  · exact ⟨0, 810, by norm_num⟩
  · exact ⟨1, 811, by norm_num⟩
  · exact ⟨1, 813, by norm_num⟩
  · exact ⟨5, 811, by norm_num⟩
  · exact ⟨0, 818, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
  · exact ⟨0, 820, by norm_num⟩
  · exact ⟨0, 822, by norm_num⟩
  · exact ⟨2, 822, by norm_num⟩
  · exact ⟨0, 826, by norm_num⟩
  · exact ⟨1, 827, by norm_num⟩
  · exact ⟨4, 826, by norm_num⟩
  · exact ⟨0, 832, by norm_num⟩
  · exact ⟨1, 833, by norm_num⟩
  · exact ⟨1, 835, by norm_num⟩
  · exact ⟨0, 838, by norm_num⟩
  · exact ⟨0, 840, by norm_num⟩
  · exact ⟨2, 840, by norm_num⟩
  · exact ⟨4, 840, by norm_num⟩
  · exact ⟨0, 846, by norm_num⟩
  · exact ⟨0, 848, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨2, 848, by norm_num⟩
  · exact ⟨4, 848, by norm_num⟩
  · exact ⟨6, 848, by norm_num⟩
  · exact ⟨0, 856, by norm_num⟩
  · exact ⟨1, 857, by norm_num⟩
  · exact ⟨0, 860, by norm_num⟩
  · exact ⟨2, 860, by norm_num⟩
  · exact ⟨1, 863, by norm_num⟩
  · exact ⟨6, 860, by norm_num⟩
  · exact ⟨5, 863, by norm_num⟩
  · exact ⟨0, 870, by norm_num⟩
  · exact ⟨1, 871, by norm_num⟩
  · exact ⟨4, 870, by norm_num⟩
  · exact ⟨1, 875, by norm_num⟩
  · exact ⟨0, 878, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨2, 878, by norm_num⟩
  · exact ⟨0, 882, by norm_num⟩
  · exact ⟨1, 883, by norm_num⟩
  · exact ⟨4, 882, by norm_num⟩
  · exact ⟨1, 887, by norm_num⟩
  · exact ⟨0, 890, by norm_num⟩
  · exact ⟨2, 890, by norm_num⟩
  · exact ⟨4, 890, by norm_num⟩
  · exact ⟨0, 896, by norm_num⟩
  · exact ⟨0, 898, by norm_num⟩
  · exact ⟨2, 898, by norm_num⟩
  · exact ⟨1, 901, by norm_num⟩
  · exact ⟨6, 898, by norm_num⟩
  · exact ⟨1, 905, by norm_num⟩
  · exact ⟨10, 898, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨0, 910, by norm_num⟩
  · exact ⟨0, 912, by norm_num⟩
  · exact ⟨2, 912, by norm_num⟩
  · exact ⟨0, 916, by norm_num⟩
  · exact ⟨0, 918, by norm_num⟩
  · exact ⟨0, 920, by norm_num⟩
  · exact ⟨2, 920, by norm_num⟩
  · exact ⟨4, 920, by norm_num⟩
  · exact ⟨6, 920, by norm_num⟩
  · exact ⟨1, 927, by norm_num⟩
  · exact ⟨0, 930, by norm_num⟩
  · exact ⟨2, 930, by norm_num⟩
  · exact ⟨4, 930, by norm_num⟩
  · exact ⟨6, 930, by norm_num⟩
  · exact ⟨0, 938, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨0, 940, by norm_num⟩
  · exact ⟨1, 941, by norm_num⟩
  · exact ⟨1, 943, by norm_num⟩
  · exact ⟨5, 941, by norm_num⟩
  · exact ⟨1, 947, by norm_num⟩
  · exact ⟨0, 950, by norm_num⟩
  · exact ⟨1, 951, by norm_num⟩
  · exact ⟨4, 950, by norm_num⟩
  · exact ⟨1, 955, by norm_num⟩
  · exact ⟨11, 947, by norm_num⟩
  · exact ⟨5, 955, by norm_num⟩
  · exact ⟨0, 962, by norm_num⟩
  · exact ⟨2, 962, by norm_num⟩
  · exact ⟨0, 966, by norm_num⟩
  · exact ⟨1, 967, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨4, 966, by norm_num⟩
  · exact ⟨0, 972, by norm_num⟩
  · exact ⟨1, 973, by norm_num⟩
  · exact ⟨0, 976, by norm_num⟩
  · exact ⟨0, 978, by norm_num⟩
  · exact ⟨2, 978, by norm_num⟩
  · exact ⟨0, 982, by norm_num⟩
  · exact ⟨2, 982, by norm_num⟩
  · exact ⟨0, 986, by norm_num⟩
  · exact ⟨0, 988, by norm_num⟩
  · exact ⟨2, 988, by norm_num⟩
  · exact ⟨4, 988, by norm_num⟩
  · exact ⟨6, 988, by norm_num⟩
  · exact ⟨0, 996, by norm_num⟩
  · exact ⟨2, 996, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hl hh _
  exact allCases n (by omega) hh
