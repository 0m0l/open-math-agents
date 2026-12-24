import OMAReductions.R_oeis_a218007_R1_H2_R1_H2_R1

-- Represent i as two distinct primes, with an extra summand 1 when i is odd.
private abbrev Row (i : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ (a + b = i ∨ 1 + (a + b) = i)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3021 (i : ℕ) (lo : 3021 ≤ i) (hi : i ≤ 3035) : Row i := by
  interval_cases i
  · exact ⟨19, 3001, by norm_num⟩
  · exact ⟨3, 3019, by norm_num⟩
  · exact ⟨3, 3019, by norm_num⟩
  · exact ⟨5, 3019, by norm_num⟩
  · exact ⟨5, 3019, by norm_num⟩
  · exact ⟨3, 3023, by norm_num⟩
  · exact ⟨3, 3023, by norm_num⟩
  · exact ⟨5, 3023, by norm_num⟩
  · exact ⟨5, 3023, by norm_num⟩
  · exact ⟨7, 3023, by norm_num⟩
  · exact ⟨7, 3023, by norm_num⟩
  · exact ⟨13, 3019, by norm_num⟩
  · exact ⟨13, 3019, by norm_num⟩
  · exact ⟨11, 3023, by norm_num⟩
  · exact ⟨11, 3023, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3036 (i : ℕ) (lo : 3036 ≤ i) (hi : i ≤ 3050) : Row i := by
  interval_cases i
  · exact ⟨13, 3023, by norm_num⟩
  · exact ⟨13, 3023, by norm_num⟩
  · exact ⟨19, 3019, by norm_num⟩
  · exact ⟨19, 3019, by norm_num⟩
  · exact ⟨3, 3037, by norm_num⟩
  · exact ⟨3, 3037, by norm_num⟩
  · exact ⟨5, 3037, by norm_num⟩
  · exact ⟨5, 3037, by norm_num⟩
  · exact ⟨3, 3041, by norm_num⟩
  · exact ⟨3, 3041, by norm_num⟩
  · exact ⟨5, 3041, by norm_num⟩
  · exact ⟨5, 3041, by norm_num⟩
  · exact ⟨7, 3041, by norm_num⟩
  · exact ⟨7, 3041, by norm_num⟩
  · exact ⟨13, 3037, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3051 (i : ℕ) (lo : 3051 ≤ i) (hi : i ≤ 3065) : Row i := by
  interval_cases i
  · exact ⟨13, 3037, by norm_num⟩
  · exact ⟨3, 3049, by norm_num⟩
  · exact ⟨3, 3049, by norm_num⟩
  · exact ⟨5, 3049, by norm_num⟩
  · exact ⟨5, 3049, by norm_num⟩
  · exact ⟨7, 3049, by norm_num⟩
  · exact ⟨7, 3049, by norm_num⟩
  · exact ⟨17, 3041, by norm_num⟩
  · exact ⟨17, 3041, by norm_num⟩
  · exact ⟨11, 3049, by norm_num⟩
  · exact ⟨11, 3049, by norm_num⟩
  · exact ⟨13, 3049, by norm_num⟩
  · exact ⟨13, 3049, by norm_num⟩
  · exact ⟨3, 3061, by norm_num⟩
  · exact ⟨3, 3061, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3066 (i : ℕ) (lo : 3066 ≤ i) (hi : i ≤ 3080) : Row i := by
  interval_cases i
  · exact ⟨5, 3061, by norm_num⟩
  · exact ⟨5, 3061, by norm_num⟩
  · exact ⟨7, 3061, by norm_num⟩
  · exact ⟨7, 3061, by norm_num⟩
  · exact ⟨3, 3067, by norm_num⟩
  · exact ⟨3, 3067, by norm_num⟩
  · exact ⟨5, 3067, by norm_num⟩
  · exact ⟨5, 3067, by norm_num⟩
  · exact ⟨7, 3067, by norm_num⟩
  · exact ⟨7, 3067, by norm_num⟩
  · exact ⟨53, 3023, by norm_num⟩
  · exact ⟨53, 3023, by norm_num⟩
  · exact ⟨11, 3067, by norm_num⟩
  · exact ⟨11, 3067, by norm_num⟩
  · exact ⟨13, 3067, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3081 (i : ℕ) (lo : 3081 ≤ i) (hi : i ≤ 3095) : Row i := by
  interval_cases i
  · exact ⟨13, 3067, by norm_num⟩
  · exact ⟨3, 3079, by norm_num⟩
  · exact ⟨3, 3079, by norm_num⟩
  · exact ⟨5, 3079, by norm_num⟩
  · exact ⟨5, 3079, by norm_num⟩
  · exact ⟨3, 3083, by norm_num⟩
  · exact ⟨3, 3083, by norm_num⟩
  · exact ⟨5, 3083, by norm_num⟩
  · exact ⟨5, 3083, by norm_num⟩
  · exact ⟨7, 3083, by norm_num⟩
  · exact ⟨7, 3083, by norm_num⟩
  · exact ⟨3, 3089, by norm_num⟩
  · exact ⟨3, 3089, by norm_num⟩
  · exact ⟨5, 3089, by norm_num⟩
  · exact ⟨5, 3089, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3096 (i : ℕ) (lo : 3096 ≤ i) (hi : i ≤ 3110) : Row i := by
  interval_cases i
  · exact ⟨7, 3089, by norm_num⟩
  · exact ⟨7, 3089, by norm_num⟩
  · exact ⟨19, 3079, by norm_num⟩
  · exact ⟨19, 3079, by norm_num⟩
  · exact ⟨11, 3089, by norm_num⟩
  · exact ⟨11, 3089, by norm_num⟩
  · exact ⟨13, 3089, by norm_num⟩
  · exact ⟨13, 3089, by norm_num⟩
  · exact ⟨37, 3067, by norm_num⟩
  · exact ⟨37, 3067, by norm_num⟩
  · exact ⟨17, 3089, by norm_num⟩
  · exact ⟨17, 3089, by norm_num⟩
  · exact ⟨19, 3089, by norm_num⟩
  · exact ⟨19, 3089, by norm_num⟩
  · exact ⟨31, 3079, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3111 (i : ℕ) (lo : 3111 ≤ i) (hi : i ≤ 3125) : Row i := by
  interval_cases i
  · exact ⟨31, 3079, by norm_num⟩
  · exact ⟨3, 3109, by norm_num⟩
  · exact ⟨3, 3109, by norm_num⟩
  · exact ⟨5, 3109, by norm_num⟩
  · exact ⟨5, 3109, by norm_num⟩
  · exact ⟨7, 3109, by norm_num⟩
  · exact ⟨7, 3109, by norm_num⟩
  · exact ⟨29, 3089, by norm_num⟩
  · exact ⟨29, 3089, by norm_num⟩
  · exact ⟨11, 3109, by norm_num⟩
  · exact ⟨11, 3109, by norm_num⟩
  · exact ⟨3, 3119, by norm_num⟩
  · exact ⟨3, 3119, by norm_num⟩
  · exact ⟨3, 3121, by norm_num⟩
  · exact ⟨3, 3121, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3126 (i : ℕ) (lo : 3126 ≤ i) (hi : i ≤ 3140) : Row i := by
  interval_cases i
  · exact ⟨5, 3121, by norm_num⟩
  · exact ⟨5, 3121, by norm_num⟩
  · exact ⟨7, 3121, by norm_num⟩
  · exact ⟨7, 3121, by norm_num⟩
  · exact ⟨11, 3119, by norm_num⟩
  · exact ⟨11, 3119, by norm_num⟩
  · exact ⟨11, 3121, by norm_num⟩
  · exact ⟨11, 3121, by norm_num⟩
  · exact ⟨13, 3121, by norm_num⟩
  · exact ⟨13, 3121, by norm_num⟩
  · exact ⟨17, 3119, by norm_num⟩
  · exact ⟨17, 3119, by norm_num⟩
  · exact ⟨17, 3121, by norm_num⟩
  · exact ⟨17, 3121, by norm_num⟩
  · exact ⟨3, 3137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3141 (i : ℕ) (lo : 3141 ≤ i) (hi : i ≤ 3155) : Row i := by
  interval_cases i
  · exact ⟨3, 3137, by norm_num⟩
  · exact ⟨5, 3137, by norm_num⟩
  · exact ⟨5, 3137, by norm_num⟩
  · exact ⟨7, 3137, by norm_num⟩
  · exact ⟨7, 3137, by norm_num⟩
  · exact ⟨37, 3109, by norm_num⟩
  · exact ⟨37, 3109, by norm_num⟩
  · exact ⟨11, 3137, by norm_num⟩
  · exact ⟨11, 3137, by norm_num⟩
  · exact ⟨13, 3137, by norm_num⟩
  · exact ⟨13, 3137, by norm_num⟩
  · exact ⟨31, 3121, by norm_num⟩
  · exact ⟨31, 3121, by norm_num⟩
  · exact ⟨17, 3137, by norm_num⟩
  · exact ⟨17, 3137, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3156 (i : ℕ) (lo : 3156 ≤ i) (hi : i ≤ 3170) : Row i := by
  interval_cases i
  · exact ⟨19, 3137, by norm_num⟩
  · exact ⟨19, 3137, by norm_num⟩
  · exact ⟨37, 3121, by norm_num⟩
  · exact ⟨37, 3121, by norm_num⟩
  · exact ⟨23, 3137, by norm_num⟩
  · exact ⟨23, 3137, by norm_num⟩
  · exact ⟨41, 3121, by norm_num⟩
  · exact ⟨41, 3121, by norm_num⟩
  · exact ⟨43, 3121, by norm_num⟩
  · exact ⟨43, 3121, by norm_num⟩
  · exact ⟨3, 3163, by norm_num⟩
  · exact ⟨3, 3163, by norm_num⟩
  · exact ⟨5, 3163, by norm_num⟩
  · exact ⟨5, 3163, by norm_num⟩
  · exact ⟨3, 3167, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3171 (i : ℕ) (lo : 3171 ≤ i) (hi : i ≤ 3185) : Row i := by
  interval_cases i
  · exact ⟨3, 3167, by norm_num⟩
  · exact ⟨3, 3169, by norm_num⟩
  · exact ⟨3, 3169, by norm_num⟩
  · exact ⟨5, 3169, by norm_num⟩
  · exact ⟨5, 3169, by norm_num⟩
  · exact ⟨7, 3169, by norm_num⟩
  · exact ⟨7, 3169, by norm_num⟩
  · exact ⟨11, 3167, by norm_num⟩
  · exact ⟨11, 3167, by norm_num⟩
  · exact ⟨11, 3169, by norm_num⟩
  · exact ⟨11, 3169, by norm_num⟩
  · exact ⟨13, 3169, by norm_num⟩
  · exact ⟨13, 3169, by norm_num⟩
  · exact ⟨3, 3181, by norm_num⟩
  · exact ⟨3, 3181, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3186 (i : ℕ) (lo : 3186 ≤ i) (hi : i ≤ 3200) : Row i := by
  interval_cases i
  · exact ⟨5, 3181, by norm_num⟩
  · exact ⟨5, 3181, by norm_num⟩
  · exact ⟨7, 3181, by norm_num⟩
  · exact ⟨7, 3181, by norm_num⟩
  · exact ⟨3, 3187, by norm_num⟩
  · exact ⟨3, 3187, by norm_num⟩
  · exact ⟨5, 3187, by norm_num⟩
  · exact ⟨5, 3187, by norm_num⟩
  · exact ⟨3, 3191, by norm_num⟩
  · exact ⟨3, 3191, by norm_num⟩
  · exact ⟨5, 3191, by norm_num⟩
  · exact ⟨5, 3191, by norm_num⟩
  · exact ⟨7, 3191, by norm_num⟩
  · exact ⟨7, 3191, by norm_num⟩
  · exact ⟨13, 3187, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3201 (i : ℕ) (lo : 3201 ≤ i) (hi : i ≤ 3215) : Row i := by
  interval_cases i
  · exact ⟨13, 3187, by norm_num⟩
  · exact ⟨11, 3191, by norm_num⟩
  · exact ⟨11, 3191, by norm_num⟩
  · exact ⟨13, 3191, by norm_num⟩
  · exact ⟨13, 3191, by norm_num⟩
  · exact ⟨3, 3203, by norm_num⟩
  · exact ⟨3, 3203, by norm_num⟩
  · exact ⟨5, 3203, by norm_num⟩
  · exact ⟨5, 3203, by norm_num⟩
  · exact ⟨7, 3203, by norm_num⟩
  · exact ⟨7, 3203, by norm_num⟩
  · exact ⟨3, 3209, by norm_num⟩
  · exact ⟨3, 3209, by norm_num⟩
  · exact ⟨5, 3209, by norm_num⟩
  · exact ⟨5, 3209, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3216 (i : ℕ) (lo : 3216 ≤ i) (hi : i ≤ 3230) : Row i := by
  interval_cases i
  · exact ⟨7, 3209, by norm_num⟩
  · exact ⟨7, 3209, by norm_num⟩
  · exact ⟨31, 3187, by norm_num⟩
  · exact ⟨31, 3187, by norm_num⟩
  · exact ⟨3, 3217, by norm_num⟩
  · exact ⟨3, 3217, by norm_num⟩
  · exact ⟨5, 3217, by norm_num⟩
  · exact ⟨5, 3217, by norm_num⟩
  · exact ⟨3, 3221, by norm_num⟩
  · exact ⟨3, 3221, by norm_num⟩
  · exact ⟨5, 3221, by norm_num⟩
  · exact ⟨5, 3221, by norm_num⟩
  · exact ⟨7, 3221, by norm_num⟩
  · exact ⟨7, 3221, by norm_num⟩
  · exact ⟨13, 3217, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3231 (i : ℕ) (lo : 3231 ≤ i) (hi : i ≤ 3245) : Row i := by
  interval_cases i
  · exact ⟨13, 3217, by norm_num⟩
  · exact ⟨3, 3229, by norm_num⟩
  · exact ⟨3, 3229, by norm_num⟩
  · exact ⟨5, 3229, by norm_num⟩
  · exact ⟨5, 3229, by norm_num⟩
  · exact ⟨7, 3229, by norm_num⟩
  · exact ⟨7, 3229, by norm_num⟩
  · exact ⟨17, 3221, by norm_num⟩
  · exact ⟨17, 3221, by norm_num⟩
  · exact ⟨11, 3229, by norm_num⟩
  · exact ⟨11, 3229, by norm_num⟩
  · exact ⟨13, 3229, by norm_num⟩
  · exact ⟨13, 3229, by norm_num⟩
  · exact ⟨23, 3221, by norm_num⟩
  · exact ⟨23, 3221, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3246 (i : ℕ) (lo : 3246 ≤ i) (hi : i ≤ 3260) : Row i := by
  interval_cases i
  · exact ⟨17, 3229, by norm_num⟩
  · exact ⟨17, 3229, by norm_num⟩
  · exact ⟨19, 3229, by norm_num⟩
  · exact ⟨19, 3229, by norm_num⟩
  · exact ⟨29, 3221, by norm_num⟩
  · exact ⟨29, 3221, by norm_num⟩
  · exact ⟨23, 3229, by norm_num⟩
  · exact ⟨23, 3229, by norm_num⟩
  · exact ⟨3, 3251, by norm_num⟩
  · exact ⟨3, 3251, by norm_num⟩
  · exact ⟨3, 3253, by norm_num⟩
  · exact ⟨3, 3253, by norm_num⟩
  · exact ⟨5, 3253, by norm_num⟩
  · exact ⟨5, 3253, by norm_num⟩
  · exact ⟨3, 3257, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3261 (i : ℕ) (lo : 3261 ≤ i) (hi : i ≤ 3275) : Row i := by
  interval_cases i
  · exact ⟨3, 3257, by norm_num⟩
  · exact ⟨3, 3259, by norm_num⟩
  · exact ⟨3, 3259, by norm_num⟩
  · exact ⟨5, 3259, by norm_num⟩
  · exact ⟨5, 3259, by norm_num⟩
  · exact ⟨7, 3259, by norm_num⟩
  · exact ⟨7, 3259, by norm_num⟩
  · exact ⟨11, 3257, by norm_num⟩
  · exact ⟨11, 3257, by norm_num⟩
  · exact ⟨11, 3259, by norm_num⟩
  · exact ⟨11, 3259, by norm_num⟩
  · exact ⟨13, 3259, by norm_num⟩
  · exact ⟨13, 3259, by norm_num⟩
  · exact ⟨3, 3271, by norm_num⟩
  · exact ⟨3, 3271, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3276 (i : ℕ) (lo : 3276 ≤ i) (hi : i ≤ 3290) : Row i := by
  interval_cases i
  · exact ⟨5, 3271, by norm_num⟩
  · exact ⟨5, 3271, by norm_num⟩
  · exact ⟨7, 3271, by norm_num⟩
  · exact ⟨7, 3271, by norm_num⟩
  · exact ⟨23, 3257, by norm_num⟩
  · exact ⟨23, 3257, by norm_num⟩
  · exact ⟨11, 3271, by norm_num⟩
  · exact ⟨11, 3271, by norm_num⟩
  · exact ⟨13, 3271, by norm_num⟩
  · exact ⟨13, 3271, by norm_num⟩
  · exact ⟨29, 3257, by norm_num⟩
  · exact ⟨29, 3257, by norm_num⟩
  · exact ⟨17, 3271, by norm_num⟩
  · exact ⟨17, 3271, by norm_num⟩
  · exact ⟨19, 3271, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3291 (i : ℕ) (lo : 3291 ≤ i) (hi : i ≤ 3305) : Row i := by
  interval_cases i
  · exact ⟨19, 3271, by norm_num⟩
  · exact ⟨41, 3251, by norm_num⟩
  · exact ⟨41, 3251, by norm_num⟩
  · exact ⟨23, 3271, by norm_num⟩
  · exact ⟨23, 3271, by norm_num⟩
  · exact ⟨37, 3259, by norm_num⟩
  · exact ⟨37, 3259, by norm_num⟩
  · exact ⟨41, 3257, by norm_num⟩
  · exact ⟨41, 3257, by norm_num⟩
  · exact ⟨29, 3271, by norm_num⟩
  · exact ⟨29, 3271, by norm_num⟩
  · exact ⟨3, 3299, by norm_num⟩
  · exact ⟨3, 3299, by norm_num⟩
  · exact ⟨3, 3301, by norm_num⟩
  · exact ⟨3, 3301, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3306 (i : ℕ) (lo : 3306 ≤ i) (hi : i ≤ 3320) : Row i := by
  interval_cases i
  · exact ⟨5, 3301, by norm_num⟩
  · exact ⟨5, 3301, by norm_num⟩
  · exact ⟨7, 3301, by norm_num⟩
  · exact ⟨7, 3301, by norm_num⟩
  · exact ⟨3, 3307, by norm_num⟩
  · exact ⟨3, 3307, by norm_num⟩
  · exact ⟨5, 3307, by norm_num⟩
  · exact ⟨5, 3307, by norm_num⟩
  · exact ⟨7, 3307, by norm_num⟩
  · exact ⟨7, 3307, by norm_num⟩
  · exact ⟨3, 3313, by norm_num⟩
  · exact ⟨3, 3313, by norm_num⟩
  · exact ⟨5, 3313, by norm_num⟩
  · exact ⟨5, 3313, by norm_num⟩
  · exact ⟨7, 3313, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3021 ≤ i) (hi : i ≤ 3320) : Row i := by
  by_cases hb3021 : i ≤ 3035
  · exact cases3021 i (by omega) hb3021
  by_cases hb3036 : i ≤ 3050
  · exact cases3036 i (by omega) hb3036
  by_cases hb3051 : i ≤ 3065
  · exact cases3051 i (by omega) hb3051
  by_cases hb3066 : i ≤ 3080
  · exact cases3066 i (by omega) hb3066
  by_cases hb3081 : i ≤ 3095
  · exact cases3081 i (by omega) hb3081
  by_cases hb3096 : i ≤ 3110
  · exact cases3096 i (by omega) hb3096
  by_cases hb3111 : i ≤ 3125
  · exact cases3111 i (by omega) hb3111
  by_cases hb3126 : i ≤ 3140
  · exact cases3126 i (by omega) hb3126
  by_cases hb3141 : i ≤ 3155
  · exact cases3141 i (by omega) hb3141
  by_cases hb3156 : i ≤ 3170
  · exact cases3156 i (by omega) hb3156
  by_cases hb3171 : i ≤ 3185
  · exact cases3171 i (by omega) hb3171
  by_cases hb3186 : i ≤ 3200
  · exact cases3186 i (by omega) hb3186
  by_cases hb3201 : i ≤ 3215
  · exact cases3201 i (by omega) hb3201
  by_cases hb3216 : i ≤ 3230
  · exact cases3216 i (by omega) hb3216
  by_cases hb3231 : i ≤ 3245
  · exact cases3231 i (by omega) hb3231
  by_cases hb3246 : i ≤ 3260
  · exact cases3246 i (by omega) hb3246
  by_cases hb3261 : i ≤ 3275
  · exact cases3261 i (by omega) hb3261
  by_cases hb3276 : i ≤ 3290
  · exact cases3276 i (by omega) hb3276
  by_cases hb3291 : i ≤ 3305
  · exact cases3291 i (by omega) hb3291
  exact cases3306 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a218007_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  obtain ⟨a, b, ha, hb, hab, h | h⟩ := allCases n (by omega) hhi
  · refine ⟨{a, b}, ?_⟩
    simp [hab, ha, hb, h]
  · have h1a : 1 ≠ a := ha.one_lt.ne
    have h1b : 1 ≠ b := hb.one_lt.ne
    refine ⟨{1, a, b}, ?_⟩
    simp [hab, h1a, h1b, ha, hb, h]
