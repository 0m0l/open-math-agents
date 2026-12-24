import OMAReductions.R_oeis_a233793_R1_H2_R1_H2_R1
import Mathlib

/-
Zhi-Wei Sun's OEIS A233793, formalized by @keiichisince1986-bot.
We verify the stronger square-argument condition on this entire interval.
The divisor sums use the method from @josephabickel's previous interval
https://lefttosolve.com/r/107152 with a new table of squares.
-/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_2 : ArithmeticFunction.sigma 1 (2 ^ 2) = 7 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_3 : ArithmeticFunction.sigma 1 (3 ^ 2) = 13 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_7 : ArithmeticFunction.sigma 1 (7 ^ 2) = 57 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_8 : ArithmeticFunction.sigma 1 (8 ^ 2) = 127 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_9 : ArithmeticFunction.sigma 1 (9 ^ 2) = 121 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_12 : ArithmeticFunction.sigma 1 (12 ^ 2) = 403 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_13 : ArithmeticFunction.sigma 1 (13 ^ 2) = 183 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_14 : ArithmeticFunction.sigma 1 (14 ^ 2) = 399 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_17 : ArithmeticFunction.sigma 1 (17 ^ 2) = 307 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_19 : ArithmeticFunction.sigma 1 (19 ^ 2) = 381 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_20 : ArithmeticFunction.sigma 1 (20 ^ 2) = 961 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_21 : ArithmeticFunction.sigma 1 (21 ^ 2) = 741 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_28 : ArithmeticFunction.sigma 1 (28 ^ 2) = 1767 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_30 : ArithmeticFunction.sigma 1 (30 ^ 2) = 2821 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_31 : ArithmeticFunction.sigma 1 (31 ^ 2) = 993 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_36 : ArithmeticFunction.sigma 1 (36 ^ 2) = 3751 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_37 : ArithmeticFunction.sigma 1 (37 ^ 2) = 1407 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem sigma_sq_39 : ArithmeticFunction.sigma 1 (39 ^ 2) = 2379 := by
  rw [ArithmeticFunction.sigma_apply]
  decide +kernel

private def squareRep (n : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < m ∧ m ≤ 39 ∧
    p + ArithmeticFunction.sigma 1 (m ^ 2) = 2 * n

private theorem rep_3151 : squareRep 3151 :=
  ⟨5309, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3152 : squareRep 3152 :=
  ⟨6247, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3153 : squareRep 3153 :=
  ⟨6299, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3154 : squareRep 3154 :=
  ⟨2557, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3155 : squareRep 3155 :=
  ⟨5569, 21, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_21]⟩
private theorem rep_3156 : squareRep 3156 :=
  ⟨3491, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3157 : squareRep 3157 :=
  ⟨6257, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3158 : squareRep 3158 :=
  ⟨5323, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3159 : squareRep 3159 :=
  ⟨6311, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3160 : squareRep 3160 :=
  ⟨3499, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3161 : squareRep 3161 :=
  ⟨5923, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3162 : squareRep 3162 :=
  ⟨6317, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3163 : squareRep 3163 :=
  ⟨5333, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3164 : squareRep 3164 :=
  ⟨6271, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3165 : squareRep 3165 :=
  ⟨2579, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3166 : squareRep 3166 :=
  ⟨3511, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3167 : squareRep 3167 :=
  ⟨6277, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3168 : squareRep 3168 :=
  ⟨6329, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3169 : squareRep 3169 :=
  ⟨3517, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3170 : squareRep 3170 :=
  ⟨5347, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3171 : squareRep 3171 :=
  ⟨2591, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3172 : squareRep 3172 :=
  ⟨5351, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3173 : squareRep 3173 :=
  ⟨6163, 13, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_13]⟩
private theorem rep_3174 : squareRep 3174 :=
  ⟨3527, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3175 : squareRep 3175 :=
  ⟨3529, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3176 : squareRep 3176 :=
  ⟨5953, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3177 : squareRep 3177 :=
  ⟨3533, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3178 : squareRep 3178 :=
  ⟨6299, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3179 : squareRep 3179 :=
  ⟨6301, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3180 : squareRep 3180 :=
  ⟨3539, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3181 : squareRep 3181 :=
  ⟨3541, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3182 : squareRep 3182 :=
  ⟨5623, 21, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_21]⟩
private theorem rep_3183 : squareRep 3183 :=
  ⟨6359, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3184 : squareRep 3184 :=
  ⟨3547, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3185 : squareRep 3185 :=
  ⟨4603, 28, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_28]⟩
private theorem rep_3186 : squareRep 3186 :=
  ⟨2621, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3187 : squareRep 3187 :=
  ⟨5381, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3188 : squareRep 3188 :=
  ⟨4969, 37, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_37]⟩
private theorem rep_3189 : squareRep 3189 :=
  ⟨3557, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3190 : squareRep 3190 :=
  ⟨3559, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3191 : squareRep 3191 :=
  ⟨5641, 21, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_21]⟩
private theorem rep_3192 : squareRep 3192 :=
  ⟨2633, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3193 : squareRep 3193 :=
  ⟨5393, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3194 : squareRep 3194 :=
  ⟨6007, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3195 : squareRep 3195 :=
  ⟨6269, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3196 : squareRep 3196 :=
  ⟨3571, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3197 : squareRep 3197 :=
  ⟨6337, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3198 : squareRep 3198 :=
  ⟨6389, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3199 : squareRep 3199 :=
  ⟨2647, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3200 : squareRep 3200 :=
  ⟨5407, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3201 : squareRep 3201 :=
  ⟨3581, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3202 : squareRep 3202 :=
  ⟨3583, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3203 : squareRep 3203 :=
  ⟨5413, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3204 : squareRep 3204 :=
  ⟨2657, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3205 : squareRep 3205 :=
  ⟨5417, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3206 : squareRep 3206 :=
  ⟨5419, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3207 : squareRep 3207 :=
  ⟨3593, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3208 : squareRep 3208 :=
  ⟨6359, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3209 : squareRep 3209 :=
  ⟨6361, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3210 : squareRep 3210 :=
  ⟨6299, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3211 : squareRep 3211 :=
  ⟨2671, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3212 : squareRep 3212 :=
  ⟨5431, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3213 : squareRep 3213 :=
  ⟨6299, 8, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_8]⟩
private theorem rep_3214 : squareRep 3214 :=
  ⟨3607, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3215 : squareRep 3215 :=
  ⟨5437, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3216 : squareRep 3216 :=
  ⟨6311, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3217 : squareRep 3217 :=
  ⟨3613, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3218 : squareRep 3218 :=
  ⟨5443, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3219 : squareRep 3219 :=
  ⟨3617, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3220 : squareRep 3220 :=
  ⟨2689, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3221 : squareRep 3221 :=
  ⟨5449, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3222 : squareRep 3222 :=
  ⟨3623, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3223 : squareRep 3223 :=
  ⟨6389, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3224 : squareRep 3224 :=
  ⟨6067, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3225 : squareRep 3225 :=
  ⟨2699, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3226 : squareRep 3226 :=
  ⟨3631, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3227 : squareRep 3227 :=
  ⟨6397, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3228 : squareRep 3228 :=
  ⟨6449, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3229 : squareRep 3229 :=
  ⟨3637, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3230 : squareRep 3230 :=
  ⟨6079, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3231 : squareRep 3231 :=
  ⟨2711, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3232 : squareRep 3232 :=
  ⟨3643, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3233 : squareRep 3233 :=
  ⟨6067, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3234 : squareRep 3234 :=
  ⟨5507, 20, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_20]⟩
private theorem rep_3235 : squareRep 3235 :=
  ⟨5477, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3236 : squareRep 3236 :=
  ⟨5479, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3237 : squareRep 3237 :=
  ⟨6353, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3238 : squareRep 3238 :=
  ⟨5483, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3239 : squareRep 3239 :=
  ⟨6421, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3240 : squareRep 3240 :=
  ⟨3659, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3241 : squareRep 3241 :=
  ⟨2731, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3242 : squareRep 3242 :=
  ⟨6427, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3243 : squareRep 3243 :=
  ⟨6473, 3, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_3]⟩
private theorem rep_3244 : squareRep 3244 :=
  ⟨6481, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3245 : squareRep 3245 :=
  ⟨6091, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3246 : squareRep 3246 :=
  ⟨3671, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3247 : squareRep 3247 :=
  ⟨3673, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3248 : squareRep 3248 :=
  ⟨5503, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3249 : squareRep 3249 :=
  ⟨3677, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3250 : squareRep 3250 :=
  ⟨5507, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3251 : squareRep 3251 :=
  ⟨6121, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3252 : squareRep 3252 :=
  ⟨2753, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3253 : squareRep 3253 :=
  ⟨6449, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3254 : squareRep 3254 :=
  ⟨6451, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3255 : squareRep 3255 :=
  ⟨6389, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3256 : squareRep 3256 :=
  ⟨3691, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3257 : squareRep 3257 :=
  ⟨5521, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3258 : squareRep 3258 :=
  ⟨6113, 12, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_12]⟩
private theorem rep_3259 : squareRep 3259 :=
  ⟨3697, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3260 : squareRep 3260 :=
  ⟨5527, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3261 : squareRep 3261 :=
  ⟨3701, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3262 : squareRep 3262 :=
  ⟨5531, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3263 : squareRep 3263 :=
  ⟨6469, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3264 : squareRep 3264 :=
  ⟨2777, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3265 : squareRep 3265 :=
  ⟨3709, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3266 : squareRep 3266 :=
  ⟨6151, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3267 : squareRep 3267 :=
  ⟨6521, 3, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_3]⟩
private theorem rep_3268 : squareRep 3268 :=
  ⟨6529, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3269 : squareRep 3269 :=
  ⟨6481, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3270 : squareRep 3270 :=
  ⟨3719, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3271 : squareRep 3271 :=
  ⟨2791, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3272 : squareRep 3272 :=
  ⟨6163, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3273 : squareRep 3273 :=
  ⟨6143, 12, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_12]⟩
private theorem rep_3274 : squareRep 3274 :=
  ⟨3727, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3275 : squareRep 3275 :=
  ⟨5557, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3276 : squareRep 3276 :=
  ⟨2801, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3277 : squareRep 3277 :=
  ⟨3733, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3278 : squareRep 3278 :=
  ⟨5563, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3279 : squareRep 3279 :=
  ⟨6551, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3280 : squareRep 3280 :=
  ⟨3739, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3281 : squareRep 3281 :=
  ⟨5569, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3282 : squareRep 3282 :=
  ⟨6551, 3, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_3]⟩
private theorem rep_3283 : squareRep 3283 :=
  ⟨5573, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3284 : squareRep 3284 :=
  ⟨5827, 21, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_21]⟩
private theorem rep_3285 : squareRep 3285 :=
  ⟨2819, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3286 : squareRep 3286 :=
  ⟨6173, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3287 : squareRep 3287 :=
  ⟨5581, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3288 : squareRep 3288 :=
  ⟨6569, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3289 : squareRep 3289 :=
  ⟨6521, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3290 : squareRep 3290 :=
  ⟨6199, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3291 : squareRep 3291 :=
  ⟨3761, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3292 : squareRep 3292 :=
  ⟨5591, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3293 : squareRep 3293 :=
  ⟨6529, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3294 : squareRep 3294 :=
  ⟨3767, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3295 : squareRep 3295 :=
  ⟨3769, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3296 : squareRep 3296 :=
  ⟨6211, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3297 : squareRep 3297 :=
  ⟨2843, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3298 : squareRep 3298 :=
  ⟨6197, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3299 : squareRep 3299 :=
  ⟨6217, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3300 : squareRep 3300 :=
  ⟨3779, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3301 : squareRep 3301 :=
  ⟨2851, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3302 : squareRep 3302 :=
  ⟨6547, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3303 : squareRep 3303 :=
  ⟨6599, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3304 : squareRep 3304 :=
  ⟨6551, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3305 : squareRep 3305 :=
  ⟨6553, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3306 : squareRep 3306 :=
  ⟨2861, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3307 : squareRep 3307 :=
  ⟨3793, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3308 : squareRep 3308 :=
  ⟨5623, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3309 : squareRep 3309 :=
  ⟨3797, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3310 : squareRep 3310 :=
  ⟨6563, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3311 : squareRep 3311 :=
  ⟨5881, 21, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_21]⟩
private theorem rep_3312 : squareRep 3312 :=
  ⟨3803, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3313 : squareRep 3313 :=
  ⟨6569, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3314 : squareRep 3314 :=
  ⟨6571, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3315 : squareRep 3315 :=
  ⟨2879, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3316 : squareRep 3316 :=
  ⟨5639, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3317 : squareRep 3317 :=
  ⟨5641, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3318 : squareRep 3318 :=
  ⟨6329, 17, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_17]⟩
private theorem rep_3319 : squareRep 3319 :=
  ⟨6581, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3320 : squareRep 3320 :=
  ⟨5647, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3321 : squareRep 3321 :=
  ⟨3821, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3322 : squareRep 3322 :=
  ⟨3823, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3323 : squareRep 3323 :=
  ⟨5653, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3324 : squareRep 3324 :=
  ⟨2897, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3325 : squareRep 3325 :=
  ⟨5657, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3326 : squareRep 3326 :=
  ⟨5659, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3327 : squareRep 3327 :=
  ⟨3833, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3328 : squareRep 3328 :=
  ⟨6599, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3329 : squareRep 3329 :=
  ⟨6277, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3330 : squareRep 3330 :=
  ⟨2909, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3331 : squareRep 3331 :=
  ⟨5669, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3332 : squareRep 3332 :=
  ⟨6607, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3333 : squareRep 3333 :=
  ⟨6659, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3334 : squareRep 3334 :=
  ⟨3847, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3335 : squareRep 3335 :=
  ⟨6271, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3336 : squareRep 3336 :=
  ⟨3851, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3337 : squareRep 3337 :=
  ⟨3853, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3338 : squareRep 3338 :=
  ⟨5683, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3339 : squareRep 3339 :=
  ⟨2927, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3340 : squareRep 3340 :=
  ⟨6673, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3341 : squareRep 3341 :=
  ⟨5689, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3342 : squareRep 3342 :=
  ⟨3863, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3343 : squareRep 3343 :=
  ⟨5693, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3344 : squareRep 3344 :=
  ⟨5281, 37, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_37]⟩
private theorem rep_3345 : squareRep 3345 :=
  ⟨2939, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3346 : squareRep 3346 :=
  ⟨6311, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3347 : squareRep 3347 :=
  ⟨5701, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3348 : squareRep 3348 :=
  ⟨6689, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3349 : squareRep 3349 :=
  ⟨3877, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3350 : squareRep 3350 :=
  ⟨6301, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3351 : squareRep 3351 :=
  ⟨3881, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3352 : squareRep 3352 :=
  ⟨5711, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3353 : squareRep 3353 :=
  ⟨4327, 39, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_39]⟩
private theorem rep_3354 : squareRep 3354 :=
  ⟨2957, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3355 : squareRep 3355 :=
  ⟨3889, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3356 : squareRep 3356 :=
  ⟨6529, 13, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_13]⟩
private theorem rep_3357 : squareRep 3357 :=
  ⟨2963, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3358 : squareRep 3358 :=
  ⟨6659, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3359 : squareRep 3359 :=
  ⟨6661, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3360 : squareRep 3360 :=
  ⟨2969, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3361 : squareRep 3361 :=
  ⟨2971, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3362 : squareRep 3362 :=
  ⟨6343, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3363 : squareRep 3363 :=
  ⟨6719, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3364 : squareRep 3364 :=
  ⟨3907, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3365 : squareRep 3365 :=
  ⟨5737, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3366 : squareRep 3366 :=
  ⟨3911, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3367 : squareRep 3367 :=
  ⟨5741, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3368 : squareRep 3368 :=
  ⟨5743, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3369 : squareRep 3369 :=
  ⟨3917, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3370 : squareRep 3370 :=
  ⟨3919, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3371 : squareRep 3371 :=
  ⟨5749, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3372 : squareRep 3372 :=
  ⟨3923, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3373 : squareRep 3373 :=
  ⟨6689, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3374 : squareRep 3374 :=
  ⟨6691, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3375 : squareRep 3375 :=
  ⟨3929, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3376 : squareRep 3376 :=
  ⟨3931, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3377 : squareRep 3377 :=
  ⟨6373, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3378 : squareRep 3378 :=
  ⟨6353, 12, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_12]⟩
private theorem rep_3379 : squareRep 3379 :=
  ⟨6701, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3380 : squareRep 3380 :=
  ⟨6703, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3381 : squareRep 3381 :=
  ⟨3011, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3382 : squareRep 3382 :=
  ⟨3943, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3383 : squareRep 3383 :=
  ⟨6709, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3384 : squareRep 3384 :=
  ⟨3947, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3385 : squareRep 3385 :=
  ⟨3019, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3386 : squareRep 3386 :=
  ⟨5779, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3387 : squareRep 3387 :=
  ⟨3023, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3388 : squareRep 3388 :=
  ⟨5783, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3389 : squareRep 3389 :=
  ⟨6397, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3390 : squareRep 3390 :=
  ⟨6659, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3391 : squareRep 3391 :=
  ⟨6661, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3392 : squareRep 3392 :=
  ⟨5791, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3393 : squareRep 3393 :=
  ⟨6779, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3394 : squareRep 3394 :=
  ⟨3967, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3395 : squareRep 3395 :=
  ⟨6733, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3396 : squareRep 3396 :=
  ⟨3041, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3397 : squareRep 3397 :=
  ⟨5801, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3398 : squareRep 3398 :=
  ⟨6397, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3399 : squareRep 3399 :=
  ⟨6791, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3400 : squareRep 3400 :=
  ⟨5807, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3401 : squareRep 3401 :=
  ⟨6421, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3402 : squareRep 3402 :=
  ⟨6791, 3, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_3]⟩
private theorem rep_3403 : squareRep 3403 :=
  ⟨5813, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3404 : squareRep 3404 :=
  ⟨6427, 19, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_19]⟩
private theorem rep_3405 : squareRep 3405 :=
  ⟨3989, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3406 : squareRep 3406 :=
  ⟨3061, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3407 : squareRep 3407 :=
  ⟨5821, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3408 : squareRep 3408 :=
  ⟨6803, 3, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_3]⟩
private theorem rep_3409 : squareRep 3409 :=
  ⟨6761, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3410 : squareRep 3410 :=
  ⟨5827, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3411 : squareRep 3411 :=
  ⟨4001, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3412 : squareRep 3412 :=
  ⟨4003, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3413 : squareRep 3413 :=
  ⟨6427, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3414 : squareRep 3414 :=
  ⟨4007, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3415 : squareRep 3415 :=
  ⟨3079, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3416 : squareRep 3416 :=
  ⟨5839, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3417 : squareRep 3417 :=
  ⟨4013, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3418 : squareRep 3418 :=
  ⟨5843, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3419 : squareRep 3419 :=
  ⟨6781, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3420 : squareRep 3420 :=
  ⟨4019, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3421 : squareRep 3421 :=
  ⟨4021, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3422 : squareRep 3422 :=
  ⟨5851, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3423 : squareRep 3423 :=
  ⟨6833, 3, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_3]⟩
private theorem rep_3424 : squareRep 3424 :=
  ⟨4027, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3425 : squareRep 3425 :=
  ⟨5857, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3426 : squareRep 3426 :=
  ⟨6449, 12, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_12]⟩
private theorem rep_3427 : squareRep 3427 :=
  ⟨5861, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3428 : squareRep 3428 :=
  ⟨6673, 13, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_13]⟩
private theorem rep_3429 : squareRep 3429 :=
  ⟨6737, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3430 : squareRep 3430 :=
  ⟨5867, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3431 : squareRep 3431 :=
  ⟨5869, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3432 : squareRep 3432 :=
  ⟨6857, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3433 : squareRep 3433 :=
  ⟨5099, 28, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_28]⟩
private theorem rep_3434 : squareRep 3434 :=
  ⟨6469, 14, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_14]⟩
private theorem rep_3435 : squareRep 3435 :=
  ⟨4049, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3436 : squareRep 3436 :=
  ⟨4051, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3437 : squareRep 3437 :=
  ⟨5881, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3438 : squareRep 3438 :=
  ⟨6869, 2, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_2]⟩
private theorem rep_3439 : squareRep 3439 :=
  ⟨4057, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3440 : squareRep 3440 :=
  ⟨6823, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3441 : squareRep 3441 :=
  ⟨6761, 9, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_9]⟩
private theorem rep_3442 : squareRep 3442 :=
  ⟨6827, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3443 : squareRep 3443 :=
  ⟨6829, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3444 : squareRep 3444 :=
  ⟨3137, 36, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_36]⟩
private theorem rep_3445 : squareRep 3445 :=
  ⟨5897, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3446 : squareRep 3446 :=
  ⟨6151, 21, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_21]⟩
private theorem rep_3447 : squareRep 3447 :=
  ⟨4073, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩
private theorem rep_3448 : squareRep 3448 :=
  ⟨5903, 31, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_31]⟩
private theorem rep_3449 : squareRep 3449 :=
  ⟨6841, 7, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_7]⟩
private theorem rep_3450 : squareRep 3450 :=
  ⟨4079, 30, by norm_num, by decide, by decide, by decide, by rw [sigma_sq_30]⟩

set_option maxHeartbeats 8000000 in
private theorem squares_in_range (n : ℕ) (hl : 3150 < n) (hu : n ≤ 3450) : squareRep n := by
  interval_cases n
  · exact rep_3151
  · exact rep_3152
  · exact rep_3153
  · exact rep_3154
  · exact rep_3155
  · exact rep_3156
  · exact rep_3157
  · exact rep_3158
  · exact rep_3159
  · exact rep_3160
  · exact rep_3161
  · exact rep_3162
  · exact rep_3163
  · exact rep_3164
  · exact rep_3165
  · exact rep_3166
  · exact rep_3167
  · exact rep_3168
  · exact rep_3169
  · exact rep_3170
  · exact rep_3171
  · exact rep_3172
  · exact rep_3173
  · exact rep_3174
  · exact rep_3175
  · exact rep_3176
  · exact rep_3177
  · exact rep_3178
  · exact rep_3179
  · exact rep_3180
  · exact rep_3181
  · exact rep_3182
  · exact rep_3183
  · exact rep_3184
  · exact rep_3185
  · exact rep_3186
  · exact rep_3187
  · exact rep_3188
  · exact rep_3189
  · exact rep_3190
  · exact rep_3191
  · exact rep_3192
  · exact rep_3193
  · exact rep_3194
  · exact rep_3195
  · exact rep_3196
  · exact rep_3197
  · exact rep_3198
  · exact rep_3199
  · exact rep_3200
  · exact rep_3201
  · exact rep_3202
  · exact rep_3203
  · exact rep_3204
  · exact rep_3205
  · exact rep_3206
  · exact rep_3207
  · exact rep_3208
  · exact rep_3209
  · exact rep_3210
  · exact rep_3211
  · exact rep_3212
  · exact rep_3213
  · exact rep_3214
  · exact rep_3215
  · exact rep_3216
  · exact rep_3217
  · exact rep_3218
  · exact rep_3219
  · exact rep_3220
  · exact rep_3221
  · exact rep_3222
  · exact rep_3223
  · exact rep_3224
  · exact rep_3225
  · exact rep_3226
  · exact rep_3227
  · exact rep_3228
  · exact rep_3229
  · exact rep_3230
  · exact rep_3231
  · exact rep_3232
  · exact rep_3233
  · exact rep_3234
  · exact rep_3235
  · exact rep_3236
  · exact rep_3237
  · exact rep_3238
  · exact rep_3239
  · exact rep_3240
  · exact rep_3241
  · exact rep_3242
  · exact rep_3243
  · exact rep_3244
  · exact rep_3245
  · exact rep_3246
  · exact rep_3247
  · exact rep_3248
  · exact rep_3249
  · exact rep_3250
  · exact rep_3251
  · exact rep_3252
  · exact rep_3253
  · exact rep_3254
  · exact rep_3255
  · exact rep_3256
  · exact rep_3257
  · exact rep_3258
  · exact rep_3259
  · exact rep_3260
  · exact rep_3261
  · exact rep_3262
  · exact rep_3263
  · exact rep_3264
  · exact rep_3265
  · exact rep_3266
  · exact rep_3267
  · exact rep_3268
  · exact rep_3269
  · exact rep_3270
  · exact rep_3271
  · exact rep_3272
  · exact rep_3273
  · exact rep_3274
  · exact rep_3275
  · exact rep_3276
  · exact rep_3277
  · exact rep_3278
  · exact rep_3279
  · exact rep_3280
  · exact rep_3281
  · exact rep_3282
  · exact rep_3283
  · exact rep_3284
  · exact rep_3285
  · exact rep_3286
  · exact rep_3287
  · exact rep_3288
  · exact rep_3289
  · exact rep_3290
  · exact rep_3291
  · exact rep_3292
  · exact rep_3293
  · exact rep_3294
  · exact rep_3295
  · exact rep_3296
  · exact rep_3297
  · exact rep_3298
  · exact rep_3299
  · exact rep_3300
  · exact rep_3301
  · exact rep_3302
  · exact rep_3303
  · exact rep_3304
  · exact rep_3305
  · exact rep_3306
  · exact rep_3307
  · exact rep_3308
  · exact rep_3309
  · exact rep_3310
  · exact rep_3311
  · exact rep_3312
  · exact rep_3313
  · exact rep_3314
  · exact rep_3315
  · exact rep_3316
  · exact rep_3317
  · exact rep_3318
  · exact rep_3319
  · exact rep_3320
  · exact rep_3321
  · exact rep_3322
  · exact rep_3323
  · exact rep_3324
  · exact rep_3325
  · exact rep_3326
  · exact rep_3327
  · exact rep_3328
  · exact rep_3329
  · exact rep_3330
  · exact rep_3331
  · exact rep_3332
  · exact rep_3333
  · exact rep_3334
  · exact rep_3335
  · exact rep_3336
  · exact rep_3337
  · exact rep_3338
  · exact rep_3339
  · exact rep_3340
  · exact rep_3341
  · exact rep_3342
  · exact rep_3343
  · exact rep_3344
  · exact rep_3345
  · exact rep_3346
  · exact rep_3347
  · exact rep_3348
  · exact rep_3349
  · exact rep_3350
  · exact rep_3351
  · exact rep_3352
  · exact rep_3353
  · exact rep_3354
  · exact rep_3355
  · exact rep_3356
  · exact rep_3357
  · exact rep_3358
  · exact rep_3359
  · exact rep_3360
  · exact rep_3361
  · exact rep_3362
  · exact rep_3363
  · exact rep_3364
  · exact rep_3365
  · exact rep_3366
  · exact rep_3367
  · exact rep_3368
  · exact rep_3369
  · exact rep_3370
  · exact rep_3371
  · exact rep_3372
  · exact rep_3373
  · exact rep_3374
  · exact rep_3375
  · exact rep_3376
  · exact rep_3377
  · exact rep_3378
  · exact rep_3379
  · exact rep_3380
  · exact rep_3381
  · exact rep_3382
  · exact rep_3383
  · exact rep_3384
  · exact rep_3385
  · exact rep_3386
  · exact rep_3387
  · exact rep_3388
  · exact rep_3389
  · exact rep_3390
  · exact rep_3391
  · exact rep_3392
  · exact rep_3393
  · exact rep_3394
  · exact rep_3395
  · exact rep_3396
  · exact rep_3397
  · exact rep_3398
  · exact rep_3399
  · exact rep_3400
  · exact rep_3401
  · exact rep_3402
  · exact rep_3403
  · exact rep_3404
  · exact rep_3405
  · exact rep_3406
  · exact rep_3407
  · exact rep_3408
  · exact rep_3409
  · exact rep_3410
  · exact rep_3411
  · exact rep_3412
  · exact rep_3413
  · exact rep_3414
  · exact rep_3415
  · exact rep_3416
  · exact rep_3417
  · exact rep_3418
  · exact rep_3419
  · exact rep_3420
  · exact rep_3421
  · exact rep_3422
  · exact rep_3423
  · exact rep_3424
  · exact rep_3425
  · exact rep_3426
  · exact rep_3427
  · exact rep_3428
  · exact rep_3429
  · exact rep_3430
  · exact rep_3431
  · exact rep_3432
  · exact rep_3433
  · exact rep_3434
  · exact rep_3435
  · exact rep_3436
  · exact rep_3437
  · exact rep_3438
  · exact rep_3439
  · exact rep_3440
  · exact rep_3441
  · exact rep_3442
  · exact rep_3443
  · exact rep_3444
  · exact rep_3445
  · exact rep_3446
  · exact rep_3447
  · exact rep_3448
  · exact rep_3449
  · exact rep_3450

theorem OMA.solution : OMA.R_oeis_a233793_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p, m, hp, hp2, hm, _, he⟩ := squares_in_range n hl hu
  exact ⟨p, m ^ 2, hp, hp2, pow_pos hm _, he⟩
