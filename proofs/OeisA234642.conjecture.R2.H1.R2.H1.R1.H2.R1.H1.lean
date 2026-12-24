import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1

-- Each row gives an explicit witness for the linear prime conditions.
private abbrev Row (i : ℕ) : Prop :=
  ∃ p q : ℕ, p ≤ q ∧ p.Prime ∧ q.Prime ∧ p + q = 2 * i

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases201 (i : ℕ) (lo : 201 ≤ i) (hi : i ≤ 215) : Row i := by
  interval_cases i
  · exact ⟨5, 397, by norm_num⟩
  · exact ⟨3, 401, by norm_num⟩
  · exact ⟨5, 401, by norm_num⟩
  · exact ⟨7, 401, by norm_num⟩
  · exact ⟨13, 397, by norm_num⟩
  · exact ⟨3, 409, by norm_num⟩
  · exact ⟨5, 409, by norm_num⟩
  · exact ⟨7, 409, by norm_num⟩
  · exact ⟨17, 401, by norm_num⟩
  · exact ⟨11, 409, by norm_num⟩
  · exact ⟨3, 419, by norm_num⟩
  · exact ⟨3, 421, by norm_num⟩
  · exact ⟨5, 421, by norm_num⟩
  · exact ⟨7, 421, by norm_num⟩
  · exact ⟨11, 419, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases216 (i : ℕ) (lo : 216 ≤ i) (hi : i ≤ 230) : Row i := by
  interval_cases i
  · exact ⟨11, 421, by norm_num⟩
  · exact ⟨3, 431, by norm_num⟩
  · exact ⟨3, 433, by norm_num⟩
  · exact ⟨5, 433, by norm_num⟩
  · exact ⟨7, 433, by norm_num⟩
  · exact ⟨3, 439, by norm_num⟩
  · exact ⟨5, 439, by norm_num⟩
  · exact ⟨3, 443, by norm_num⟩
  · exact ⟨5, 443, by norm_num⟩
  · exact ⟨7, 443, by norm_num⟩
  · exact ⟨3, 449, by norm_num⟩
  · exact ⟨5, 449, by norm_num⟩
  · exact ⟨7, 449, by norm_num⟩
  · exact ⟨19, 439, by norm_num⟩
  · exact ⟨3, 457, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases231 (i : ℕ) (lo : 231 ≤ i) (hi : i ≤ 245) : Row i := by
  interval_cases i
  · exact ⟨5, 457, by norm_num⟩
  · exact ⟨3, 461, by norm_num⟩
  · exact ⟨3, 463, by norm_num⟩
  · exact ⟨5, 463, by norm_num⟩
  · exact ⟨3, 467, by norm_num⟩
  · exact ⟨5, 467, by norm_num⟩
  · exact ⟨7, 467, by norm_num⟩
  · exact ⟨13, 463, by norm_num⟩
  · exact ⟨11, 467, by norm_num⟩
  · exact ⟨13, 467, by norm_num⟩
  · exact ⟨3, 479, by norm_num⟩
  · exact ⟨5, 479, by norm_num⟩
  · exact ⟨7, 479, by norm_num⟩
  · exact ⟨31, 457, by norm_num⟩
  · exact ⟨3, 487, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases246 (i : ℕ) (lo : 246 ≤ i) (hi : i ≤ 260) : Row i := by
  interval_cases i
  · exact ⟨5, 487, by norm_num⟩
  · exact ⟨3, 491, by norm_num⟩
  · exact ⟨5, 491, by norm_num⟩
  · exact ⟨7, 491, by norm_num⟩
  · exact ⟨13, 487, by norm_num⟩
  · exact ⟨3, 499, by norm_num⟩
  · exact ⟨5, 499, by norm_num⟩
  · exact ⟨3, 503, by norm_num⟩
  · exact ⟨5, 503, by norm_num⟩
  · exact ⟨7, 503, by norm_num⟩
  · exact ⟨3, 509, by norm_num⟩
  · exact ⟨5, 509, by norm_num⟩
  · exact ⟨7, 509, by norm_num⟩
  · exact ⟨19, 499, by norm_num⟩
  · exact ⟨11, 509, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases261 (i : ℕ) (lo : 261 ≤ i) (hi : i ≤ 275) : Row i := by
  interval_cases i
  · exact ⟨13, 509, by norm_num⟩
  · exact ⟨3, 521, by norm_num⟩
  · exact ⟨3, 523, by norm_num⟩
  · exact ⟨5, 523, by norm_num⟩
  · exact ⟨7, 523, by norm_num⟩
  · exact ⟨11, 521, by norm_num⟩
  · exact ⟨11, 523, by norm_num⟩
  · exact ⟨13, 523, by norm_num⟩
  · exact ⟨17, 521, by norm_num⟩
  · exact ⟨17, 523, by norm_num⟩
  · exact ⟨19, 523, by norm_num⟩
  · exact ⟨3, 541, by norm_num⟩
  · exact ⟨5, 541, by norm_num⟩
  · exact ⟨7, 541, by norm_num⟩
  · exact ⟨3, 547, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases276 (i : ℕ) (lo : 276 ≤ i) (hi : i ≤ 290) : Row i := by
  interval_cases i
  · exact ⟨5, 547, by norm_num⟩
  · exact ⟨7, 547, by norm_num⟩
  · exact ⟨47, 509, by norm_num⟩
  · exact ⟨11, 547, by norm_num⟩
  · exact ⟨3, 557, by norm_num⟩
  · exact ⟨5, 557, by norm_num⟩
  · exact ⟨7, 557, by norm_num⟩
  · exact ⟨3, 563, by norm_num⟩
  · exact ⟨5, 563, by norm_num⟩
  · exact ⟨7, 563, by norm_num⟩
  · exact ⟨3, 569, by norm_num⟩
  · exact ⟨3, 571, by norm_num⟩
  · exact ⟨5, 571, by norm_num⟩
  · exact ⟨7, 571, by norm_num⟩
  · exact ⟨3, 577, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases291 (i : ℕ) (lo : 291 ≤ i) (hi : i ≤ 305) : Row i := by
  interval_cases i
  · exact ⟨5, 577, by norm_num⟩
  · exact ⟨7, 577, by norm_num⟩
  · exact ⟨17, 569, by norm_num⟩
  · exact ⟨11, 577, by norm_num⟩
  · exact ⟨3, 587, by norm_num⟩
  · exact ⟨5, 587, by norm_num⟩
  · exact ⟨7, 587, by norm_num⟩
  · exact ⟨3, 593, by norm_num⟩
  · exact ⟨5, 593, by norm_num⟩
  · exact ⟨7, 593, by norm_num⟩
  · exact ⟨3, 599, by norm_num⟩
  · exact ⟨3, 601, by norm_num⟩
  · exact ⟨5, 601, by norm_num⟩
  · exact ⟨7, 601, by norm_num⟩
  · exact ⟨3, 607, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases306 (i : ℕ) (lo : 306 ≤ i) (hi : i ≤ 320) : Row i := by
  interval_cases i
  · exact ⟨5, 607, by norm_num⟩
  · exact ⟨7, 607, by norm_num⟩
  · exact ⟨3, 613, by norm_num⟩
  · exact ⟨5, 613, by norm_num⟩
  · exact ⟨3, 617, by norm_num⟩
  · exact ⟨3, 619, by norm_num⟩
  · exact ⟨5, 619, by norm_num⟩
  · exact ⟨7, 619, by norm_num⟩
  · exact ⟨11, 617, by norm_num⟩
  · exact ⟨11, 619, by norm_num⟩
  · exact ⟨13, 619, by norm_num⟩
  · exact ⟨3, 631, by norm_num⟩
  · exact ⟨5, 631, by norm_num⟩
  · exact ⟨7, 631, by norm_num⟩
  · exact ⟨23, 617, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases321 (i : ℕ) (lo : 321 ≤ i) (hi : i ≤ 335) : Row i := by
  interval_cases i
  · exact ⟨11, 631, by norm_num⟩
  · exact ⟨3, 641, by norm_num⟩
  · exact ⟨3, 643, by norm_num⟩
  · exact ⟨5, 643, by norm_num⟩
  · exact ⟨3, 647, by norm_num⟩
  · exact ⟨5, 647, by norm_num⟩
  · exact ⟨7, 647, by norm_num⟩
  · exact ⟨3, 653, by norm_num⟩
  · exact ⟨5, 653, by norm_num⟩
  · exact ⟨7, 653, by norm_num⟩
  · exact ⟨3, 659, by norm_num⟩
  · exact ⟨3, 661, by norm_num⟩
  · exact ⟨5, 661, by norm_num⟩
  · exact ⟨7, 661, by norm_num⟩
  · exact ⟨11, 659, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases336 (i : ℕ) (lo : 336 ≤ i) (hi : i ≤ 350) : Row i := by
  interval_cases i
  · exact ⟨11, 661, by norm_num⟩
  · exact ⟨13, 661, by norm_num⟩
  · exact ⟨3, 673, by norm_num⟩
  · exact ⟨5, 673, by norm_num⟩
  · exact ⟨3, 677, by norm_num⟩
  · exact ⟨5, 677, by norm_num⟩
  · exact ⟨7, 677, by norm_num⟩
  · exact ⟨3, 683, by norm_num⟩
  · exact ⟨5, 683, by norm_num⟩
  · exact ⟨7, 683, by norm_num⟩
  · exact ⟨19, 673, by norm_num⟩
  · exact ⟨3, 691, by norm_num⟩
  · exact ⟨5, 691, by norm_num⟩
  · exact ⟨7, 691, by norm_num⟩
  · exact ⟨17, 683, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases351 (i : ℕ) (lo : 351 ≤ i) (hi : i ≤ 365) : Row i := by
  interval_cases i
  · exact ⟨11, 691, by norm_num⟩
  · exact ⟨3, 701, by norm_num⟩
  · exact ⟨5, 701, by norm_num⟩
  · exact ⟨7, 701, by norm_num⟩
  · exact ⟨19, 691, by norm_num⟩
  · exact ⟨3, 709, by norm_num⟩
  · exact ⟨5, 709, by norm_num⟩
  · exact ⟨7, 709, by norm_num⟩
  · exact ⟨17, 701, by norm_num⟩
  · exact ⟨11, 709, by norm_num⟩
  · exact ⟨3, 719, by norm_num⟩
  · exact ⟨5, 719, by norm_num⟩
  · exact ⟨7, 719, by norm_num⟩
  · exact ⟨19, 709, by norm_num⟩
  · exact ⟨3, 727, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases366 (i : ℕ) (lo : 366 ≤ i) (hi : i ≤ 380) : Row i := by
  interval_cases i
  · exact ⟨5, 727, by norm_num⟩
  · exact ⟨7, 727, by norm_num⟩
  · exact ⟨3, 733, by norm_num⟩
  · exact ⟨5, 733, by norm_num⟩
  · exact ⟨7, 733, by norm_num⟩
  · exact ⟨3, 739, by norm_num⟩
  · exact ⟨5, 739, by norm_num⟩
  · exact ⟨3, 743, by norm_num⟩
  · exact ⟨5, 743, by norm_num⟩
  · exact ⟨7, 743, by norm_num⟩
  · exact ⟨13, 739, by norm_num⟩
  · exact ⟨3, 751, by norm_num⟩
  · exact ⟨5, 751, by norm_num⟩
  · exact ⟨7, 751, by norm_num⟩
  · exact ⟨3, 757, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases381 (i : ℕ) (lo : 381 ≤ i) (hi : i ≤ 395) : Row i := by
  interval_cases i
  · exact ⟨5, 757, by norm_num⟩
  · exact ⟨3, 761, by norm_num⟩
  · exact ⟨5, 761, by norm_num⟩
  · exact ⟨7, 761, by norm_num⟩
  · exact ⟨13, 757, by norm_num⟩
  · exact ⟨3, 769, by norm_num⟩
  · exact ⟨5, 769, by norm_num⟩
  · exact ⟨3, 773, by norm_num⟩
  · exact ⟨5, 773, by norm_num⟩
  · exact ⟨7, 773, by norm_num⟩
  · exact ⟨13, 769, by norm_num⟩
  · exact ⟨11, 773, by norm_num⟩
  · exact ⟨13, 773, by norm_num⟩
  · exact ⟨19, 769, by norm_num⟩
  · exact ⟨3, 787, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases396 (i : ℕ) (lo : 396 ≤ i) (hi : i ≤ 410) : Row i := by
  interval_cases i
  · exact ⟨5, 787, by norm_num⟩
  · exact ⟨7, 787, by norm_num⟩
  · exact ⟨23, 773, by norm_num⟩
  · exact ⟨11, 787, by norm_num⟩
  · exact ⟨3, 797, by norm_num⟩
  · exact ⟨5, 797, by norm_num⟩
  · exact ⟨7, 797, by norm_num⟩
  · exact ⟨19, 787, by norm_num⟩
  · exact ⟨11, 797, by norm_num⟩
  · exact ⟨13, 797, by norm_num⟩
  · exact ⟨3, 809, by norm_num⟩
  · exact ⟨3, 811, by norm_num⟩
  · exact ⟨5, 811, by norm_num⟩
  · exact ⟨7, 811, by norm_num⟩
  · exact ⟨11, 809, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases411 (i : ℕ) (lo : 411 ≤ i) (hi : i ≤ 425) : Row i := by
  interval_cases i
  · exact ⟨11, 811, by norm_num⟩
  · exact ⟨3, 821, by norm_num⟩
  · exact ⟨3, 823, by norm_num⟩
  · exact ⟨5, 823, by norm_num⟩
  · exact ⟨3, 827, by norm_num⟩
  · exact ⟨3, 829, by norm_num⟩
  · exact ⟨5, 829, by norm_num⟩
  · exact ⟨7, 829, by norm_num⟩
  · exact ⟨11, 827, by norm_num⟩
  · exact ⟨11, 829, by norm_num⟩
  · exact ⟨3, 839, by norm_num⟩
  · exact ⟨5, 839, by norm_num⟩
  · exact ⟨7, 839, by norm_num⟩
  · exact ⟨19, 829, by norm_num⟩
  · exact ⟨11, 839, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases426 (i : ℕ) (lo : 426 ≤ i) (hi : i ≤ 440) : Row i := by
  interval_cases i
  · exact ⟨13, 839, by norm_num⟩
  · exact ⟨31, 823, by norm_num⟩
  · exact ⟨3, 853, by norm_num⟩
  · exact ⟨5, 853, by norm_num⟩
  · exact ⟨3, 857, by norm_num⟩
  · exact ⟨3, 859, by norm_num⟩
  · exact ⟨5, 859, by norm_num⟩
  · exact ⟨3, 863, by norm_num⟩
  · exact ⟨5, 863, by norm_num⟩
  · exact ⟨7, 863, by norm_num⟩
  · exact ⟨13, 859, by norm_num⟩
  · exact ⟨11, 863, by norm_num⟩
  · exact ⟨13, 863, by norm_num⟩
  · exact ⟨19, 859, by norm_num⟩
  · exact ⟨3, 877, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases441 (i : ℕ) (lo : 441 ≤ i) (hi : i ≤ 455) : Row i := by
  interval_cases i
  · exact ⟨5, 877, by norm_num⟩
  · exact ⟨3, 881, by norm_num⟩
  · exact ⟨3, 883, by norm_num⟩
  · exact ⟨5, 883, by norm_num⟩
  · exact ⟨3, 887, by norm_num⟩
  · exact ⟨5, 887, by norm_num⟩
  · exact ⟨7, 887, by norm_num⟩
  · exact ⟨13, 883, by norm_num⟩
  · exact ⟨11, 887, by norm_num⟩
  · exact ⟨13, 887, by norm_num⟩
  · exact ⟨19, 883, by norm_num⟩
  · exact ⟨17, 887, by norm_num⟩
  · exact ⟨19, 887, by norm_num⟩
  · exact ⟨31, 877, by norm_num⟩
  · exact ⟨3, 907, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases456 (i : ℕ) (lo : 456 ≤ i) (hi : i ≤ 470) : Row i := by
  interval_cases i
  · exact ⟨5, 907, by norm_num⟩
  · exact ⟨3, 911, by norm_num⟩
  · exact ⟨5, 911, by norm_num⟩
  · exact ⟨7, 911, by norm_num⟩
  · exact ⟨13, 907, by norm_num⟩
  · exact ⟨3, 919, by norm_num⟩
  · exact ⟨5, 919, by norm_num⟩
  · exact ⟨7, 919, by norm_num⟩
  · exact ⟨17, 911, by norm_num⟩
  · exact ⟨11, 919, by norm_num⟩
  · exact ⟨3, 929, by norm_num⟩
  · exact ⟨5, 929, by norm_num⟩
  · exact ⟨7, 929, by norm_num⟩
  · exact ⟨19, 919, by norm_num⟩
  · exact ⟨3, 937, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases471 (i : ℕ) (lo : 471 ≤ i) (hi : i ≤ 485) : Row i := by
  interval_cases i
  · exact ⟨5, 937, by norm_num⟩
  · exact ⟨3, 941, by norm_num⟩
  · exact ⟨5, 941, by norm_num⟩
  · exact ⟨7, 941, by norm_num⟩
  · exact ⟨3, 947, by norm_num⟩
  · exact ⟨5, 947, by norm_num⟩
  · exact ⟨7, 947, by norm_num⟩
  · exact ⟨3, 953, by norm_num⟩
  · exact ⟨5, 953, by norm_num⟩
  · exact ⟨7, 953, by norm_num⟩
  · exact ⟨43, 919, by norm_num⟩
  · exact ⟨11, 953, by norm_num⟩
  · exact ⟨13, 953, by norm_num⟩
  · exact ⟨31, 937, by norm_num⟩
  · exact ⟨3, 967, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases486 (i : ℕ) (lo : 486 ≤ i) (hi : i ≤ 500) : Row i := by
  interval_cases i
  · exact ⟨5, 967, by norm_num⟩
  · exact ⟨3, 971, by norm_num⟩
  · exact ⟨5, 971, by norm_num⟩
  · exact ⟨7, 971, by norm_num⟩
  · exact ⟨3, 977, by norm_num⟩
  · exact ⟨5, 977, by norm_num⟩
  · exact ⟨7, 977, by norm_num⟩
  · exact ⟨3, 983, by norm_num⟩
  · exact ⟨5, 983, by norm_num⟩
  · exact ⟨7, 983, by norm_num⟩
  · exact ⟨73, 919, by norm_num⟩
  · exact ⟨3, 991, by norm_num⟩
  · exact ⟨5, 991, by norm_num⟩
  · exact ⟨7, 991, by norm_num⟩
  · exact ⟨3, 997, by norm_num⟩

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

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hl hh _ _
  exact allCases n (by omega) hh
