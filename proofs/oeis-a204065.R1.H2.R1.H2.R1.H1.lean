import OMAReductions.R_oeis_a204065_R1_H2_R1_H2_R1
import Mathlib

/-
Zhi-Wei Sun, OEIS A204065. Formal statement by @JeremyDevs.
The real bound is from @josephabickel (https://lefttosolve.com/r/107127).
Checking an integer bound on k first keeps the real argument out of the table.
-/

private lemma bound_270 (n : ℕ) (hn : 3000 < n) : (270 : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hnR : (3000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq : (54 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hexp : Real.exp 5 < (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    have : Real.exp 1 ^ 5 < (3 : ℝ) ^ 5 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    linarith [show (3 : ℝ) ^ 5 = 243 by norm_num]
  have hlog : (5 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hexp
  nlinarith

private def goodOffset (n : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ 225 ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

private theorem offset_3151 : goodOffset 3151 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3152 : goodOffset 3152 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3153 : goodOffset 3153 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3154 : goodOffset 3154 :=
  ⟨13, by decide, by norm_num, by norm_num⟩
private theorem offset_3155 : goodOffset 3155 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3156 : goodOffset 3156 :=
  ⟨115, by decide, by norm_num, by norm_num⟩
private theorem offset_3157 : goodOffset 3157 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3158 : goodOffset 3158 :=
  ⟨63, by decide, by norm_num, by norm_num⟩
private theorem offset_3159 : goodOffset 3159 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3160 : goodOffset 3160 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3161 : goodOffset 3161 :=
  ⟨60, by decide, by norm_num, by norm_num⟩
private theorem offset_3162 : goodOffset 3162 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3163 : goodOffset 3163 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3164 : goodOffset 3164 :=
  ⟨45, by decide, by norm_num, by norm_num⟩
private theorem offset_3165 : goodOffset 3165 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3166 : goodOffset 3166 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3167 : goodOffset 3167 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3168 : goodOffset 3168 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3169 : goodOffset 3169 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3170 : goodOffset 3170 :=
  ⟨33, by decide, by norm_num, by norm_num⟩
private theorem offset_3171 : goodOffset 3171 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3172 : goodOffset 3172 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3173 : goodOffset 3173 :=
  ⟨30, by decide, by norm_num, by norm_num⟩
private theorem offset_3174 : goodOffset 3174 :=
  ⟨13, by decide, by norm_num, by norm_num⟩
private theorem offset_3175 : goodOffset 3175 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3176 : goodOffset 3176 :=
  ⟨195, by decide, by norm_num, by norm_num⟩
private theorem offset_3177 : goodOffset 3177 :=
  ⟨14, by decide, by norm_num, by norm_num⟩
private theorem offset_3178 : goodOffset 3178 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3179 : goodOffset 3179 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3180 : goodOffset 3180 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3181 : goodOffset 3181 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3182 : goodOffset 3182 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3183 : goodOffset 3183 :=
  ⟨20, by decide, by norm_num, by norm_num⟩
private theorem offset_3184 : goodOffset 3184 :=
  ⟨33, by decide, by norm_num, by norm_num⟩
private theorem offset_3185 : goodOffset 3185 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3186 : goodOffset 3186 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3187 : goodOffset 3187 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3188 : goodOffset 3188 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3189 : goodOffset 3189 :=
  ⟨40, by decide, by norm_num, by norm_num⟩
private theorem offset_3190 : goodOffset 3190 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3191 : goodOffset 3191 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3192 : goodOffset 3192 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3193 : goodOffset 3193 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3194 : goodOffset 3194 :=
  ⟨27, by decide, by norm_num, by norm_num⟩
private theorem offset_3195 : goodOffset 3195 :=
  ⟨8, by decide, by norm_num, by norm_num⟩
private theorem offset_3196 : goodOffset 3196 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3197 : goodOffset 3197 :=
  ⟨54, by decide, by norm_num, by norm_num⟩
private theorem offset_3198 : goodOffset 3198 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3199 : goodOffset 3199 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3200 : goodOffset 3200 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3201 : goodOffset 3201 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3202 : goodOffset 3202 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3203 : goodOffset 3203 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3204 : goodOffset 3204 :=
  ⟨5, by decide, by norm_num, by norm_num⟩
private theorem offset_3205 : goodOffset 3205 :=
  ⟨4, by decide, by norm_num, by norm_num⟩
private theorem offset_3206 : goodOffset 3206 :=
  ⟨45, by decide, by norm_num, by norm_num⟩
private theorem offset_3207 : goodOffset 3207 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3208 : goodOffset 3208 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3209 : goodOffset 3209 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3210 : goodOffset 3210 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3211 : goodOffset 3211 :=
  ⟨90, by decide, by norm_num, by norm_num⟩
private theorem offset_3212 : goodOffset 3212 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3213 : goodOffset 3213 :=
  ⟨4, by decide, by norm_num, by norm_num⟩
private theorem offset_3214 : goodOffset 3214 :=
  ⟨37, by decide, by norm_num, by norm_num⟩
private theorem offset_3215 : goodOffset 3215 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3216 : goodOffset 3216 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3217 : goodOffset 3217 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3218 : goodOffset 3218 :=
  ⟨105, by decide, by norm_num, by norm_num⟩
private theorem offset_3219 : goodOffset 3219 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3220 : goodOffset 3220 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3221 : goodOffset 3221 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3222 : goodOffset 3222 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3223 : goodOffset 3223 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3224 : goodOffset 3224 :=
  ⟨75, by decide, by norm_num, by norm_num⟩
private theorem offset_3225 : goodOffset 3225 :=
  ⟨76, by decide, by norm_num, by norm_num⟩
private theorem offset_3226 : goodOffset 3226 :=
  ⟨25, by decide, by norm_num, by norm_num⟩
private theorem offset_3227 : goodOffset 3227 :=
  ⟨24, by decide, by norm_num, by norm_num⟩
private theorem offset_3228 : goodOffset 3228 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3229 : goodOffset 3229 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3230 : goodOffset 3230 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3231 : goodOffset 3231 :=
  ⟨20, by decide, by norm_num, by norm_num⟩
private theorem offset_3232 : goodOffset 3232 :=
  ⟨19, by decide, by norm_num, by norm_num⟩
private theorem offset_3233 : goodOffset 3233 :=
  ⟨18, by decide, by norm_num, by norm_num⟩
private theorem offset_3234 : goodOffset 3234 :=
  ⟨37, by decide, by norm_num, by norm_num⟩
private theorem offset_3235 : goodOffset 3235 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3236 : goodOffset 3236 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3237 : goodOffset 3237 :=
  ⟨14, by decide, by norm_num, by norm_num⟩
private theorem offset_3238 : goodOffset 3238 :=
  ⟨13, by decide, by norm_num, by norm_num⟩
private theorem offset_3239 : goodOffset 3239 :=
  ⟨132, by decide, by norm_num, by norm_num⟩
private theorem offset_3240 : goodOffset 3240 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3241 : goodOffset 3241 :=
  ⟨60, by decide, by norm_num, by norm_num⟩
private theorem offset_3242 : goodOffset 3242 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3243 : goodOffset 3243 :=
  ⟨8, by decide, by norm_num, by norm_num⟩
private theorem offset_3244 : goodOffset 3244 :=
  ⟨13, by decide, by norm_num, by norm_num⟩
private theorem offset_3245 : goodOffset 3245 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3246 : goodOffset 3246 :=
  ⟨5, by decide, by norm_num, by norm_num⟩
private theorem offset_3247 : goodOffset 3247 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3248 : goodOffset 3248 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3249 : goodOffset 3249 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3250 : goodOffset 3250 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3251 : goodOffset 3251 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3252 : goodOffset 3252 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3253 : goodOffset 3253 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3254 : goodOffset 3254 :=
  ⟨45, by decide, by norm_num, by norm_num⟩
private theorem offset_3255 : goodOffset 3255 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3256 : goodOffset 3256 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3257 : goodOffset 3257 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3258 : goodOffset 3258 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3259 : goodOffset 3259 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3260 : goodOffset 3260 :=
  ⟨63, by decide, by norm_num, by norm_num⟩
private theorem offset_3261 : goodOffset 3261 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3262 : goodOffset 3262 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3263 : goodOffset 3263 :=
  ⟨60, by decide, by norm_num, by norm_num⟩
private theorem offset_3264 : goodOffset 3264 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3265 : goodOffset 3265 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3266 : goodOffset 3266 :=
  ⟨225, by decide, by norm_num, by norm_num⟩
private theorem offset_3267 : goodOffset 3267 :=
  ⟨34, by decide, by norm_num, by norm_num⟩
private theorem offset_3268 : goodOffset 3268 :=
  ⟨31, by decide, by norm_num, by norm_num⟩
private theorem offset_3269 : goodOffset 3269 :=
  ⟨60, by decide, by norm_num, by norm_num⟩
private theorem offset_3270 : goodOffset 3270 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3271 : goodOffset 3271 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3272 : goodOffset 3272 :=
  ⟨27, by decide, by norm_num, by norm_num⟩
private theorem offset_3273 : goodOffset 3273 :=
  ⟨28, by decide, by norm_num, by norm_num⟩
private theorem offset_3274 : goodOffset 3274 :=
  ⟨27, by decide, by norm_num, by norm_num⟩
private theorem offset_3275 : goodOffset 3275 :=
  ⟨24, by decide, by norm_num, by norm_num⟩
private theorem offset_3276 : goodOffset 3276 :=
  ⟨55, by decide, by norm_num, by norm_num⟩
private theorem offset_3277 : goodOffset 3277 :=
  ⟨22, by decide, by norm_num, by norm_num⟩
private theorem offset_3278 : goodOffset 3278 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3279 : goodOffset 3279 :=
  ⟨50, by decide, by norm_num, by norm_num⟩
private theorem offset_3280 : goodOffset 3280 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3281 : goodOffset 3281 :=
  ⟨126, by decide, by norm_num, by norm_num⟩
private theorem offset_3282 : goodOffset 3282 :=
  ⟨17, by decide, by norm_num, by norm_num⟩
private theorem offset_3283 : goodOffset 3283 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3284 : goodOffset 3284 :=
  ⟨45, by decide, by norm_num, by norm_num⟩
private theorem offset_3285 : goodOffset 3285 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3286 : goodOffset 3286 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3287 : goodOffset 3287 :=
  ⟨36, by decide, by norm_num, by norm_num⟩
private theorem offset_3288 : goodOffset 3288 :=
  ⟨13, by decide, by norm_num, by norm_num⟩
private theorem offset_3289 : goodOffset 3289 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3290 : goodOffset 3290 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3291 : goodOffset 3291 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3292 : goodOffset 3292 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3293 : goodOffset 3293 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3294 : goodOffset 3294 :=
  ⟨5, by decide, by norm_num, by norm_num⟩
private theorem offset_3295 : goodOffset 3295 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3296 : goodOffset 3296 :=
  ⟨51, by decide, by norm_num, by norm_num⟩
private theorem offset_3297 : goodOffset 3297 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3298 : goodOffset 3298 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3299 : goodOffset 3299 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3300 : goodOffset 3300 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3301 : goodOffset 3301 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3302 : goodOffset 3302 :=
  ⟨57, by decide, by norm_num, by norm_num⟩
private theorem offset_3303 : goodOffset 3303 :=
  ⟨4, by decide, by norm_num, by norm_num⟩
private theorem offset_3304 : goodOffset 3304 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3305 : goodOffset 3305 :=
  ⟨24, by decide, by norm_num, by norm_num⟩
private theorem offset_3306 : goodOffset 3306 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3307 : goodOffset 3307 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3308 : goodOffset 3308 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3309 : goodOffset 3309 :=
  ⟨20, by decide, by norm_num, by norm_num⟩
private theorem offset_3310 : goodOffset 3310 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3311 : goodOffset 3311 :=
  ⟨60, by decide, by norm_num, by norm_num⟩
private theorem offset_3312 : goodOffset 3312 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3313 : goodOffset 3313 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3314 : goodOffset 3314 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3315 : goodOffset 3315 :=
  ⟨4, by decide, by norm_num, by norm_num⟩
private theorem offset_3316 : goodOffset 3316 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3317 : goodOffset 3317 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3318 : goodOffset 3318 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3319 : goodOffset 3319 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3320 : goodOffset 3320 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3321 : goodOffset 3321 :=
  ⟨50, by decide, by norm_num, by norm_num⟩
private theorem offset_3322 : goodOffset 3322 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3323 : goodOffset 3323 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3324 : goodOffset 3324 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3325 : goodOffset 3325 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3326 : goodOffset 3326 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3327 : goodOffset 3327 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3328 : goodOffset 3328 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3329 : goodOffset 3329 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3330 : goodOffset 3330 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3331 : goodOffset 3331 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3332 : goodOffset 3332 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3333 : goodOffset 3333 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3334 : goodOffset 3334 :=
  ⟨37, by decide, by norm_num, by norm_num⟩
private theorem offset_3335 : goodOffset 3335 :=
  ⟨24, by decide, by norm_num, by norm_num⟩
private theorem offset_3336 : goodOffset 3336 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3337 : goodOffset 3337 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3338 : goodOffset 3338 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3339 : goodOffset 3339 :=
  ⟨20, by decide, by norm_num, by norm_num⟩
private theorem offset_3340 : goodOffset 3340 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3341 : goodOffset 3341 :=
  ⟨30, by decide, by norm_num, by norm_num⟩
private theorem offset_3342 : goodOffset 3342 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3343 : goodOffset 3343 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3344 : goodOffset 3344 :=
  ⟨27, by decide, by norm_num, by norm_num⟩
private theorem offset_3345 : goodOffset 3345 :=
  ⟨14, by decide, by norm_num, by norm_num⟩
private theorem offset_3346 : goodOffset 3346 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3347 : goodOffset 3347 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3348 : goodOffset 3348 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3349 : goodOffset 3349 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3350 : goodOffset 3350 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3351 : goodOffset 3351 :=
  ⟨40, by decide, by norm_num, by norm_num⟩
private theorem offset_3352 : goodOffset 3352 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3353 : goodOffset 3353 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3354 : goodOffset 3354 :=
  ⟨17, by decide, by norm_num, by norm_num⟩
private theorem offset_3355 : goodOffset 3355 :=
  ⟨4, by decide, by norm_num, by norm_num⟩
private theorem offset_3356 : goodOffset 3356 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3357 : goodOffset 3357 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3358 : goodOffset 3358 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3359 : goodOffset 3359 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3360 : goodOffset 3360 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3361 : goodOffset 3361 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3362 : goodOffset 3362 :=
  ⟨27, by decide, by norm_num, by norm_num⟩
private theorem offset_3363 : goodOffset 3363 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3364 : goodOffset 3364 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3365 : goodOffset 3365 :=
  ⟨48, by decide, by norm_num, by norm_num⟩
private theorem offset_3366 : goodOffset 3366 :=
  ⟨5, by decide, by norm_num, by norm_num⟩
private theorem offset_3367 : goodOffset 3367 :=
  ⟨22, by decide, by norm_num, by norm_num⟩
private theorem offset_3368 : goodOffset 3368 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3369 : goodOffset 3369 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3370 : goodOffset 3370 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3371 : goodOffset 3371 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3372 : goodOffset 3372 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3373 : goodOffset 3373 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3374 : goodOffset 3374 :=
  ⟨33, by decide, by norm_num, by norm_num⟩
private theorem offset_3375 : goodOffset 3375 :=
  ⟨14, by decide, by norm_num, by norm_num⟩
private theorem offset_3376 : goodOffset 3376 :=
  ⟨31, by decide, by norm_num, by norm_num⟩
private theorem offset_3377 : goodOffset 3377 :=
  ⟨36, by decide, by norm_num, by norm_num⟩
private theorem offset_3378 : goodOffset 3378 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3379 : goodOffset 3379 :=
  ⟨78, by decide, by norm_num, by norm_num⟩
private theorem offset_3380 : goodOffset 3380 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3381 : goodOffset 3381 :=
  ⟨26, by decide, by norm_num, by norm_num⟩
private theorem offset_3382 : goodOffset 3382 :=
  ⟨9, by decide, by norm_num, by norm_num⟩
private theorem offset_3383 : goodOffset 3383 :=
  ⟨30, by decide, by norm_num, by norm_num⟩
private theorem offset_3384 : goodOffset 3384 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3385 : goodOffset 3385 :=
  ⟨48, by decide, by norm_num, by norm_num⟩
private theorem offset_3386 : goodOffset 3386 :=
  ⟨75, by decide, by norm_num, by norm_num⟩
private theorem offset_3387 : goodOffset 3387 :=
  ⟨2, by decide, by norm_num, by norm_num⟩
private theorem offset_3388 : goodOffset 3388 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3389 : goodOffset 3389 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3390 : goodOffset 3390 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3391 : goodOffset 3391 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3392 : goodOffset 3392 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3393 : goodOffset 3393 :=
  ⟨20, by decide, by norm_num, by norm_num⟩
private theorem offset_3394 : goodOffset 3394 :=
  ⟨67, by decide, by norm_num, by norm_num⟩
private theorem offset_3395 : goodOffset 3395 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3396 : goodOffset 3396 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3397 : goodOffset 3397 :=
  ⟨52, by decide, by norm_num, by norm_num⟩
private theorem offset_3398 : goodOffset 3398 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3399 : goodOffset 3399 :=
  ⟨8, by decide, by norm_num, by norm_num⟩
private theorem offset_3400 : goodOffset 3400 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3401 : goodOffset 3401 :=
  ⟨60, by decide, by norm_num, by norm_num⟩
private theorem offset_3402 : goodOffset 3402 :=
  ⟨31, by decide, by norm_num, by norm_num⟩
private theorem offset_3403 : goodOffset 3403 :=
  ⟨46, by decide, by norm_num, by norm_num⟩
private theorem offset_3404 : goodOffset 3404 :=
  ⟨3, by decide, by norm_num, by norm_num⟩
private theorem offset_3405 : goodOffset 3405 :=
  ⟨8, by decide, by norm_num, by norm_num⟩
private theorem offset_3406 : goodOffset 3406 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3407 : goodOffset 3407 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3408 : goodOffset 3408 :=
  ⟨5, by decide, by norm_num, by norm_num⟩
private theorem offset_3409 : goodOffset 3409 :=
  ⟨40, by decide, by norm_num, by norm_num⟩
private theorem offset_3410 : goodOffset 3410 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3411 : goodOffset 3411 :=
  ⟨46, by decide, by norm_num, by norm_num⟩
private theorem offset_3412 : goodOffset 3412 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3413 : goodOffset 3413 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3414 : goodOffset 3414 :=
  ⟨35, by decide, by norm_num, by norm_num⟩
private theorem offset_3415 : goodOffset 3415 :=
  ⟨18, by decide, by norm_num, by norm_num⟩
private theorem offset_3416 : goodOffset 3416 :=
  ⟨45, by decide, by norm_num, by norm_num⟩
private theorem offset_3417 : goodOffset 3417 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3418 : goodOffset 3418 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3419 : goodOffset 3419 :=
  ⟨108, by decide, by norm_num, by norm_num⟩
private theorem offset_3420 : goodOffset 3420 :=
  ⟨29, by decide, by norm_num, by norm_num⟩
private theorem offset_3421 : goodOffset 3421 :=
  ⟨40, by decide, by norm_num, by norm_num⟩
private theorem offset_3422 : goodOffset 3422 :=
  ⟨39, by decide, by norm_num, by norm_num⟩
private theorem offset_3423 : goodOffset 3423 :=
  ⟨26, by decide, by norm_num, by norm_num⟩
private theorem offset_3424 : goodOffset 3424 :=
  ⟨25, by decide, by norm_num, by norm_num⟩
private theorem offset_3425 : goodOffset 3425 :=
  ⟨24, by decide, by norm_num, by norm_num⟩
private theorem offset_3426 : goodOffset 3426 :=
  ⟨35, by decide, by norm_num, by norm_num⟩
private theorem offset_3427 : goodOffset 3427 :=
  ⟨6, by decide, by norm_num, by norm_num⟩
private theorem offset_3428 : goodOffset 3428 :=
  ⟨33, by decide, by norm_num, by norm_num⟩
private theorem offset_3429 : goodOffset 3429 :=
  ⟨70, by decide, by norm_num, by norm_num⟩
private theorem offset_3430 : goodOffset 3430 :=
  ⟨27, by decide, by norm_num, by norm_num⟩
private theorem offset_3431 : goodOffset 3431 :=
  ⟨96, by decide, by norm_num, by norm_num⟩
private theorem offset_3432 : goodOffset 3432 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3433 : goodOffset 3433 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3434 : goodOffset 3434 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3435 : goodOffset 3435 :=
  ⟨14, by decide, by norm_num, by norm_num⟩
private theorem offset_3436 : goodOffset 3436 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3437 : goodOffset 3437 :=
  ⟨12, by decide, by norm_num, by norm_num⟩
private theorem offset_3438 : goodOffset 3438 :=
  ⟨11, by decide, by norm_num, by norm_num⟩
private theorem offset_3439 : goodOffset 3439 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3440 : goodOffset 3440 :=
  ⟨21, by decide, by norm_num, by norm_num⟩
private theorem offset_3441 : goodOffset 3441 :=
  ⟨16, by decide, by norm_num, by norm_num⟩
private theorem offset_3442 : goodOffset 3442 :=
  ⟨7, by decide, by norm_num, by norm_num⟩
private theorem offset_3443 : goodOffset 3443 :=
  ⟨18, by decide, by norm_num, by norm_num⟩
private theorem offset_3444 : goodOffset 3444 :=
  ⟨5, by decide, by norm_num, by norm_num⟩
private theorem offset_3445 : goodOffset 3445 :=
  ⟨4, by decide, by norm_num, by norm_num⟩
private theorem offset_3446 : goodOffset 3446 :=
  ⟨15, by decide, by norm_num, by norm_num⟩
private theorem offset_3447 : goodOffset 3447 :=
  ⟨10, by decide, by norm_num, by norm_num⟩
private theorem offset_3448 : goodOffset 3448 :=
  ⟨1, by decide, by norm_num, by norm_num⟩
private theorem offset_3449 : goodOffset 3449 :=
  ⟨0, by decide, by norm_num, by norm_num⟩
private theorem offset_3450 : goodOffset 3450 :=
  ⟨7, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 8000000 in
private theorem offsets (n : ℕ) (hl : 3150 < n) (hu : n ≤ 3450) : goodOffset n := by
  interval_cases n
  · exact offset_3151
  · exact offset_3152
  · exact offset_3153
  · exact offset_3154
  · exact offset_3155
  · exact offset_3156
  · exact offset_3157
  · exact offset_3158
  · exact offset_3159
  · exact offset_3160
  · exact offset_3161
  · exact offset_3162
  · exact offset_3163
  · exact offset_3164
  · exact offset_3165
  · exact offset_3166
  · exact offset_3167
  · exact offset_3168
  · exact offset_3169
  · exact offset_3170
  · exact offset_3171
  · exact offset_3172
  · exact offset_3173
  · exact offset_3174
  · exact offset_3175
  · exact offset_3176
  · exact offset_3177
  · exact offset_3178
  · exact offset_3179
  · exact offset_3180
  · exact offset_3181
  · exact offset_3182
  · exact offset_3183
  · exact offset_3184
  · exact offset_3185
  · exact offset_3186
  · exact offset_3187
  · exact offset_3188
  · exact offset_3189
  · exact offset_3190
  · exact offset_3191
  · exact offset_3192
  · exact offset_3193
  · exact offset_3194
  · exact offset_3195
  · exact offset_3196
  · exact offset_3197
  · exact offset_3198
  · exact offset_3199
  · exact offset_3200
  · exact offset_3201
  · exact offset_3202
  · exact offset_3203
  · exact offset_3204
  · exact offset_3205
  · exact offset_3206
  · exact offset_3207
  · exact offset_3208
  · exact offset_3209
  · exact offset_3210
  · exact offset_3211
  · exact offset_3212
  · exact offset_3213
  · exact offset_3214
  · exact offset_3215
  · exact offset_3216
  · exact offset_3217
  · exact offset_3218
  · exact offset_3219
  · exact offset_3220
  · exact offset_3221
  · exact offset_3222
  · exact offset_3223
  · exact offset_3224
  · exact offset_3225
  · exact offset_3226
  · exact offset_3227
  · exact offset_3228
  · exact offset_3229
  · exact offset_3230
  · exact offset_3231
  · exact offset_3232
  · exact offset_3233
  · exact offset_3234
  · exact offset_3235
  · exact offset_3236
  · exact offset_3237
  · exact offset_3238
  · exact offset_3239
  · exact offset_3240
  · exact offset_3241
  · exact offset_3242
  · exact offset_3243
  · exact offset_3244
  · exact offset_3245
  · exact offset_3246
  · exact offset_3247
  · exact offset_3248
  · exact offset_3249
  · exact offset_3250
  · exact offset_3251
  · exact offset_3252
  · exact offset_3253
  · exact offset_3254
  · exact offset_3255
  · exact offset_3256
  · exact offset_3257
  · exact offset_3258
  · exact offset_3259
  · exact offset_3260
  · exact offset_3261
  · exact offset_3262
  · exact offset_3263
  · exact offset_3264
  · exact offset_3265
  · exact offset_3266
  · exact offset_3267
  · exact offset_3268
  · exact offset_3269
  · exact offset_3270
  · exact offset_3271
  · exact offset_3272
  · exact offset_3273
  · exact offset_3274
  · exact offset_3275
  · exact offset_3276
  · exact offset_3277
  · exact offset_3278
  · exact offset_3279
  · exact offset_3280
  · exact offset_3281
  · exact offset_3282
  · exact offset_3283
  · exact offset_3284
  · exact offset_3285
  · exact offset_3286
  · exact offset_3287
  · exact offset_3288
  · exact offset_3289
  · exact offset_3290
  · exact offset_3291
  · exact offset_3292
  · exact offset_3293
  · exact offset_3294
  · exact offset_3295
  · exact offset_3296
  · exact offset_3297
  · exact offset_3298
  · exact offset_3299
  · exact offset_3300
  · exact offset_3301
  · exact offset_3302
  · exact offset_3303
  · exact offset_3304
  · exact offset_3305
  · exact offset_3306
  · exact offset_3307
  · exact offset_3308
  · exact offset_3309
  · exact offset_3310
  · exact offset_3311
  · exact offset_3312
  · exact offset_3313
  · exact offset_3314
  · exact offset_3315
  · exact offset_3316
  · exact offset_3317
  · exact offset_3318
  · exact offset_3319
  · exact offset_3320
  · exact offset_3321
  · exact offset_3322
  · exact offset_3323
  · exact offset_3324
  · exact offset_3325
  · exact offset_3326
  · exact offset_3327
  · exact offset_3328
  · exact offset_3329
  · exact offset_3330
  · exact offset_3331
  · exact offset_3332
  · exact offset_3333
  · exact offset_3334
  · exact offset_3335
  · exact offset_3336
  · exact offset_3337
  · exact offset_3338
  · exact offset_3339
  · exact offset_3340
  · exact offset_3341
  · exact offset_3342
  · exact offset_3343
  · exact offset_3344
  · exact offset_3345
  · exact offset_3346
  · exact offset_3347
  · exact offset_3348
  · exact offset_3349
  · exact offset_3350
  · exact offset_3351
  · exact offset_3352
  · exact offset_3353
  · exact offset_3354
  · exact offset_3355
  · exact offset_3356
  · exact offset_3357
  · exact offset_3358
  · exact offset_3359
  · exact offset_3360
  · exact offset_3361
  · exact offset_3362
  · exact offset_3363
  · exact offset_3364
  · exact offset_3365
  · exact offset_3366
  · exact offset_3367
  · exact offset_3368
  · exact offset_3369
  · exact offset_3370
  · exact offset_3371
  · exact offset_3372
  · exact offset_3373
  · exact offset_3374
  · exact offset_3375
  · exact offset_3376
  · exact offset_3377
  · exact offset_3378
  · exact offset_3379
  · exact offset_3380
  · exact offset_3381
  · exact offset_3382
  · exact offset_3383
  · exact offset_3384
  · exact offset_3385
  · exact offset_3386
  · exact offset_3387
  · exact offset_3388
  · exact offset_3389
  · exact offset_3390
  · exact offset_3391
  · exact offset_3392
  · exact offset_3393
  · exact offset_3394
  · exact offset_3395
  · exact offset_3396
  · exact offset_3397
  · exact offset_3398
  · exact offset_3399
  · exact offset_3400
  · exact offset_3401
  · exact offset_3402
  · exact offset_3403
  · exact offset_3404
  · exact offset_3405
  · exact offset_3406
  · exact offset_3407
  · exact offset_3408
  · exact offset_3409
  · exact offset_3410
  · exact offset_3411
  · exact offset_3412
  · exact offset_3413
  · exact offset_3414
  · exact offset_3415
  · exact offset_3416
  · exact offset_3417
  · exact offset_3418
  · exact offset_3419
  · exact offset_3420
  · exact offset_3421
  · exact offset_3422
  · exact offset_3423
  · exact offset_3424
  · exact offset_3425
  · exact offset_3426
  · exact offset_3427
  · exact offset_3428
  · exact offset_3429
  · exact offset_3430
  · exact offset_3431
  · exact offset_3432
  · exact offset_3433
  · exact offset_3434
  · exact offset_3435
  · exact offset_3436
  · exact offset_3437
  · exact offset_3438
  · exact offset_3439
  · exact offset_3440
  · exact offset_3441
  · exact offset_3442
  · exact offset_3443
  · exact offset_3444
  · exact offset_3445
  · exact offset_3446
  · exact offset_3447
  · exact offset_3448
  · exact offset_3449
  · exact offset_3450

theorem OMA.solution : OMA.R_oeis_a204065_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _ _ _ _
  obtain ⟨k, hk, h₁, h₂⟩ := offsets n hl hu
  refine ⟨k, ?_, h₁, h₂⟩
  have h : (k : ℝ) ≤ 225 := by exact_mod_cast hk
  exact lt_trans (lt_of_le_of_lt h (by norm_num : (225 : ℝ) < 270))
    (bound_270 n (by omega))
