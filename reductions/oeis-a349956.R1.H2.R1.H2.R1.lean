import OMAReductions.R_oeis_a349956_R1_H2_R1
import Mathlib

/-
  For each m ∈ {5, 65, 85} and every n with 250 < n ≤ 310, there is an explicit
  representation m n = m (x ^ 2 + 2 y ^ 2) + z ^ 4 + 4 w ^ 4. The leftover is the
  same claim for every such n > 310.
-/

namespace OMA.R_oeis_a349956_R1_H2_R1_H2_R1

private theorem exists_5_251 :
    ∃ x y z w : ℕ, 5 * 251 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 11, 0, 0, by norm_num⟩
private theorem exists_5_252 :
    ∃ x y z w : ℕ, 5 * 252 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 11, 1, 1, by norm_num⟩
private theorem exists_5_253 :
    ∃ x y z w : ℕ, 5 * 253 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 4, 1, 4, by norm_num⟩
private theorem exists_5_254 :
    ∃ x y z w : ℕ, 5 * 254 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 1, 2, by norm_num⟩
private theorem exists_5_255 :
    ∃ x y z w : ℕ, 5 * 255 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 7, 1, 2, by norm_num⟩
private theorem exists_5_256 :
    ∃ x y z w : ℕ, 5 * 256 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 0, 0, 0, by norm_num⟩
private theorem exists_5_257 :
    ∃ x y z w : ℕ, 5 * 257 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 4, 0, 0, by norm_num⟩
private theorem exists_5_258 :
    ∃ x y z w : ℕ, 5 * 258 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 1, 0, 0, by norm_num⟩
private theorem exists_5_259 :
    ∃ x y z w : ℕ, 5 * 259 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 1, 1, 1, by norm_num⟩
private theorem exists_5_260 :
    ∃ x y z w : ℕ, 5 * 260 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 0, 2, 1, by norm_num⟩
private theorem exists_5_261 :
    ∃ x y z w : ℕ, 5 * 261 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 1, 3, by norm_num⟩
private theorem exists_5_262 :
    ∃ x y z w : ℕ, 5 * 262 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 9, 0, 0, by norm_num⟩
private theorem exists_5_263 :
    ∃ x y z w : ℕ, 5 * 263 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 9, 1, 1, by norm_num⟩
private theorem exists_5_264 :
    ∃ x y z w : ℕ, 5 * 264 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 2, 0, 0, by norm_num⟩
private theorem exists_5_265 :
    ∃ x y z w : ℕ, 5 * 265 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 2, 1, 1, by norm_num⟩
private theorem exists_5_266 :
    ∃ x y z w : ℕ, 5 * 266 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 4, 1, 3, by norm_num⟩
private theorem exists_5_267 :
    ∃ x y z w : ℕ, 5 * 267 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 7, 0, 0, by norm_num⟩
private theorem exists_5_268 :
    ∃ x y z w : ℕ, 5 * 268 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 6, 0, 0, by norm_num⟩
private theorem exists_5_269 :
    ∃ x y z w : ℕ, 5 * 269 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 6, 1, 1, by norm_num⟩
private theorem exists_5_270 :
    ∃ x y z w : ℕ, 5 * 270 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 4, 1, 2, by norm_num⟩
private theorem exists_5_271 :
    ∃ x y z w : ℕ, 5 * 271 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 1, 1, 2, by norm_num⟩
private theorem exists_5_272 :
    ∃ x y z w : ℕ, 5 * 272 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 0, 0, by norm_num⟩
private theorem exists_5_273 :
    ∃ x y z w : ℕ, 5 * 273 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 1, 1, by norm_num⟩
private theorem exists_5_274 :
    ∃ x y z w : ℕ, 5 * 274 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 3, 0, 0, by norm_num⟩
private theorem exists_5_275 :
    ∃ x y z w : ℕ, 5 * 275 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 5, 0, 0, by norm_num⟩
private theorem exists_5_276 :
    ∃ x y z w : ℕ, 5 * 276 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 5, 1, 1, by norm_num⟩
private theorem exists_5_277 :
    ∃ x y z w : ℕ, 5 * 277 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 2, 1, 2, by norm_num⟩
private theorem exists_5_278 :
    ∃ x y z w : ℕ, 5 * 278 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 11, 0, 0, by norm_num⟩
private theorem exists_5_279 :
    ∃ x y z w : ℕ, 5 * 279 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 11, 1, 1, by norm_num⟩
private theorem exists_5_280 :
    ∃ x y z w : ℕ, 5 * 280 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 7, 1, 2, by norm_num⟩
private theorem exists_5_281 :
    ∃ x y z w : ℕ, 5 * 281 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 10, 0, 0, by norm_num⟩
private theorem exists_5_282 :
    ∃ x y z w : ℕ, 5 * 282 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 10, 1, 1, by norm_num⟩
private theorem exists_5_283 :
    ∃ x y z w : ℕ, 5 * 283 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 0, 0, by norm_num⟩
private theorem exists_5_284 :
    ∃ x y z w : ℕ, 5 * 284 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 1, 1, by norm_num⟩
private theorem exists_5_285 :
    ∃ x y z w : ℕ, 5 * 285 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 1, 2, by norm_num⟩
private theorem exists_5_286 :
    ∃ x y z w : ℕ, 5 * 286 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 0, 1, 4, by norm_num⟩
private theorem exists_5_287 :
    ∃ x y z w : ℕ, 5 * 287 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 3, 1, 2, by norm_num⟩
private theorem exists_5_288 :
    ∃ x y z w : ℕ, 5 * 288 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 4, 0, 0, by norm_num⟩
private theorem exists_5_289 :
    ∃ x y z w : ℕ, 5 * 289 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 0, 0, by norm_num⟩
private theorem exists_5_290 :
    ∃ x y z w : ℕ, 5 * 290 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 1, 1, by norm_num⟩
private theorem exists_5_291 :
    ∃ x y z w : ℕ, 5 * 291 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 1, 0, 0, by norm_num⟩
private theorem exists_5_292 :
    ∃ x y z w : ℕ, 5 * 292 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 12, 0, 0, by norm_num⟩
private theorem exists_5_293 :
    ∃ x y z w : ℕ, 5 * 293 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 12, 1, 1, by norm_num⟩
private theorem exists_5_294 :
    ∃ x y z w : ℕ, 5 * 294 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 0, 0, by norm_num⟩
private theorem exists_5_295 :
    ∃ x y z w : ℕ, 5 * 295 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 1, 1, by norm_num⟩
private theorem exists_5_296 :
    ∃ x y z w : ℕ, 5 * 296 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 1, 2, by norm_num⟩
private theorem exists_5_297 :
    ∃ x y z w : ℕ, 5 * 297 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 0, 0, by norm_num⟩
private theorem exists_5_298 :
    ∃ x y z w : ℕ, 5 * 298 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 1, 1, by norm_num⟩
private theorem exists_5_299 :
    ∃ x y z w : ℕ, 5 * 299 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 2, 2, by norm_num⟩
private theorem exists_5_300 :
    ∃ x y z w : ℕ, 5 * 300 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 10, 0, 0, by norm_num⟩
private theorem exists_5_301 :
    ∃ x y z w : ℕ, 5 * 301 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 10, 1, 1, by norm_num⟩
private theorem exists_5_302 :
    ∃ x y z w : ℕ, 5 * 302 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 1, 2, by norm_num⟩
private theorem exists_5_303 :
    ∃ x y z w : ℕ, 5 * 303 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 7, 1, 4, by norm_num⟩
private theorem exists_5_304 :
    ∃ x y z w : ℕ, 5 * 304 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 0, 0, by norm_num⟩
private theorem exists_5_305 :
    ∃ x y z w : ℕ, 5 * 305 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 1, 1, by norm_num⟩
private theorem exists_5_306 :
    ∃ x y z w : ℕ, 5 * 306 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 5, 0, 0, by norm_num⟩
private theorem exists_5_307 :
    ∃ x y z w : ℕ, 5 * 307 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 3, 0, 0, by norm_num⟩
private theorem exists_5_308 :
    ∃ x y z w : ℕ, 5 * 308 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 3, 1, 1, by norm_num⟩
private theorem exists_5_309 :
    ∃ x y z w : ℕ, 5 * 309 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 2, 3, by norm_num⟩
private theorem exists_5_310 :
    ∃ x y z w : ℕ, 5 * 310 = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 1, 2, by norm_num⟩
private theorem exists_block_5_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_251
  · exact exists_5_252
  · exact exists_5_253
  · exact exists_5_254
  · exact exists_5_255
  · exact exists_5_256
  · exact exists_5_257
  · exact exists_5_258
  · exact exists_5_259
  · exact exists_5_260
  · exact exists_5_261
  · exact exists_5_262
  · exact exists_5_263
  · exact exists_5_264
  · exact exists_5_265
  · exact exists_5_266
  · exact exists_5_267
  · exact exists_5_268
  · exact exists_5_269
  · exact exists_5_270
private theorem exists_block_5_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_271
  · exact exists_5_272
  · exact exists_5_273
  · exact exists_5_274
  · exact exists_5_275
  · exact exists_5_276
  · exact exists_5_277
  · exact exists_5_278
  · exact exists_5_279
  · exact exists_5_280
  · exact exists_5_281
  · exact exists_5_282
  · exact exists_5_283
  · exact exists_5_284
  · exact exists_5_285
  · exact exists_5_286
  · exact exists_5_287
  · exact exists_5_288
  · exact exists_5_289
  · exact exists_5_290
private theorem exists_block_5_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_5_291
  · exact exists_5_292
  · exact exists_5_293
  · exact exists_5_294
  · exact exists_5_295
  · exact exists_5_296
  · exact exists_5_297
  · exact exists_5_298
  · exact exists_5_299
  · exact exists_5_300
  · exact exists_5_301
  · exact exists_5_302
  · exact exists_5_303
  · exact exists_5_304
  · exact exists_5_305
  · exact exists_5_306
  · exact exists_5_307
  · exact exists_5_308
  · exact exists_5_309
  · exact exists_5_310

private theorem exists_of_range_5 (n : ℕ) (hn : 250 < n) (hN : n ≤ 310) :
    ∃ x y z w : ℕ, 5 * n = 5 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 310 := hN
  rcases Nat.lt_or_ge n 271 with hcut5_271 | hcut5_271
  · exact exists_block_5_251_270 n hlo (Nat.lt_succ_iff.mp hcut5_271)
  rcases Nat.lt_or_ge n 291 with hcut5_291 | hcut5_291
  · exact exists_block_5_271_290 n hcut5_271 (Nat.lt_succ_iff.mp hcut5_291)
  exact exists_block_5_291_310 n hcut5_291 hhi

private theorem exists_65_251 :
    ∃ x y z w : ℕ, 65 * 251 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 11, 0, 0, by norm_num⟩
private theorem exists_65_252 :
    ∃ x y z w : ℕ, 65 * 252 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 11, 1, 2, by norm_num⟩
private theorem exists_65_253 :
    ∃ x y z w : ℕ, 65 * 253 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 10, 3, 4, by norm_num⟩
private theorem exists_65_254 :
    ∃ x y z w : ℕ, 65 * 254 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 1, 3, by norm_num⟩
private theorem exists_65_255 :
    ∃ x y z w : ℕ, 65 * 255 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 7, 2, 7, by norm_num⟩
private theorem exists_65_256 :
    ∃ x y z w : ℕ, 65 * 256 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 0, 0, 0, by norm_num⟩
private theorem exists_65_257 :
    ∃ x y z w : ℕ, 65 * 257 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 4, 0, 0, by norm_num⟩
private theorem exists_65_258 :
    ∃ x y z w : ℕ, 65 * 258 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 1, 0, 0, by norm_num⟩
private theorem exists_65_259 :
    ∃ x y z w : ℕ, 65 * 259 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 1, 1, 2, by norm_num⟩
private theorem exists_65_260 :
    ∃ x y z w : ℕ, 65 * 260 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 3, 3, 4, by norm_num⟩
private theorem exists_65_261 :
    ∃ x y z w : ℕ, 65 * 261 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 0, 1, 3, by norm_num⟩
private theorem exists_65_262 :
    ∃ x y z w : ℕ, 65 * 262 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 9, 0, 0, by norm_num⟩
private theorem exists_65_263 :
    ∃ x y z w : ℕ, 65 * 263 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 9, 1, 2, by norm_num⟩
private theorem exists_65_264 :
    ∃ x y z w : ℕ, 65 * 264 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 2, 0, 0, by norm_num⟩
private theorem exists_65_265 :
    ∃ x y z w : ℕ, 65 * 265 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 2, 1, 2, by norm_num⟩
private theorem exists_65_266 :
    ∃ x y z w : ℕ, 65 * 266 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 3, 2, 7, by norm_num⟩
private theorem exists_65_267 :
    ∃ x y z w : ℕ, 65 * 267 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 7, 0, 0, by norm_num⟩
private theorem exists_65_268 :
    ∃ x y z w : ℕ, 65 * 268 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 6, 0, 0, by norm_num⟩
private theorem exists_65_269 :
    ∃ x y z w : ℕ, 65 * 269 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 6, 1, 2, by norm_num⟩
private theorem exists_65_270 :
    ∃ x y z w : ℕ, 65 * 270 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 0, 3, 7, by norm_num⟩
private theorem exists_65_271 :
    ∃ x y z w : ℕ, 65 * 271 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 1, 2, 7, by norm_num⟩
private theorem exists_65_272 :
    ∃ x y z w : ℕ, 65 * 272 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 0, 0, by norm_num⟩
private theorem exists_65_273 :
    ∃ x y z w : ℕ, 65 * 273 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 1, 2, by norm_num⟩
private theorem exists_65_274 :
    ∃ x y z w : ℕ, 65 * 274 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 3, 0, 0, by norm_num⟩
private theorem exists_65_275 :
    ∃ x y z w : ℕ, 65 * 275 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 5, 0, 0, by norm_num⟩
private theorem exists_65_276 :
    ∃ x y z w : ℕ, 65 * 276 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 5, 1, 2, by norm_num⟩
private theorem exists_65_277 :
    ∃ x y z w : ℕ, 65 * 277 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 1, 3, by norm_num⟩
private theorem exists_65_278 :
    ∃ x y z w : ℕ, 65 * 278 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 11, 0, 0, by norm_num⟩
private theorem exists_65_279 :
    ∃ x y z w : ℕ, 65 * 279 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 11, 1, 2, by norm_num⟩
private theorem exists_65_280 :
    ∃ x y z w : ℕ, 65 * 280 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 5, 1, 3, by norm_num⟩
private theorem exists_65_281 :
    ∃ x y z w : ℕ, 65 * 281 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 10, 0, 0, by norm_num⟩
private theorem exists_65_282 :
    ∃ x y z w : ℕ, 65 * 282 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 10, 1, 2, by norm_num⟩
private theorem exists_65_283 :
    ∃ x y z w : ℕ, 65 * 283 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 0, 0, by norm_num⟩
private theorem exists_65_284 :
    ∃ x y z w : ℕ, 65 * 284 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 1, 2, by norm_num⟩
private theorem exists_65_285 :
    ∃ x y z w : ℕ, 65 * 285 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 8, 2, 7, by norm_num⟩
private theorem exists_65_286 :
    ∃ x y z w : ℕ, 65 * 286 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 10, 1, 3, by norm_num⟩
private theorem exists_65_287 :
    ∃ x y z w : ℕ, 65 * 287 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 3, 2, 7, by norm_num⟩
private theorem exists_65_288 :
    ∃ x y z w : ℕ, 65 * 288 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 4, 0, 0, by norm_num⟩
private theorem exists_65_289 :
    ∃ x y z w : ℕ, 65 * 289 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 0, 0, by norm_num⟩
private theorem exists_65_290 :
    ∃ x y z w : ℕ, 65 * 290 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 1, 2, by norm_num⟩
private theorem exists_65_291 :
    ∃ x y z w : ℕ, 65 * 291 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 1, 0, 0, by norm_num⟩
private theorem exists_65_292 :
    ∃ x y z w : ℕ, 65 * 292 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 12, 0, 0, by norm_num⟩
private theorem exists_65_293 :
    ∃ x y z w : ℕ, 65 * 293 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 12, 1, 2, by norm_num⟩
private theorem exists_65_294 :
    ∃ x y z w : ℕ, 65 * 294 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 0, 0, by norm_num⟩
private theorem exists_65_295 :
    ∃ x y z w : ℕ, 65 * 295 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 1, 2, by norm_num⟩
private theorem exists_65_296 :
    ∃ x y z w : ℕ, 65 * 296 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 1, 1, 3, by norm_num⟩
private theorem exists_65_297 :
    ∃ x y z w : ℕ, 65 * 297 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 0, 0, by norm_num⟩
private theorem exists_65_298 :
    ∃ x y z w : ℕ, 65 * 298 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 1, 2, by norm_num⟩
private theorem exists_65_299 :
    ∃ x y z w : ℕ, 65 * 299 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 1, 3, by norm_num⟩
private theorem exists_65_300 :
    ∃ x y z w : ℕ, 65 * 300 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 10, 0, 0, by norm_num⟩
private theorem exists_65_301 :
    ∃ x y z w : ℕ, 65 * 301 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 10, 1, 2, by norm_num⟩
private theorem exists_65_302 :
    ∃ x y z w : ℕ, 65 * 302 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 1, 3, by norm_num⟩
private theorem exists_65_303 :
    ∃ x y z w : ℕ, 65 * 303 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 6, 1, by norm_num⟩
private theorem exists_65_304 :
    ∃ x y z w : ℕ, 65 * 304 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 0, 0, by norm_num⟩
private theorem exists_65_305 :
    ∃ x y z w : ℕ, 65 * 305 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 1, 2, by norm_num⟩
private theorem exists_65_306 :
    ∃ x y z w : ℕ, 65 * 306 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 5, 0, 0, by norm_num⟩
private theorem exists_65_307 :
    ∃ x y z w : ℕ, 65 * 307 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 3, 0, 0, by norm_num⟩
private theorem exists_65_308 :
    ∃ x y z w : ℕ, 65 * 308 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 3, 1, 2, by norm_num⟩
private theorem exists_65_309 :
    ∃ x y z w : ℕ, 65 * 309 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 1, 3, by norm_num⟩
private theorem exists_65_310 :
    ∃ x y z w : ℕ, 65 * 310 = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 2, 4, by norm_num⟩
private theorem exists_block_65_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_251
  · exact exists_65_252
  · exact exists_65_253
  · exact exists_65_254
  · exact exists_65_255
  · exact exists_65_256
  · exact exists_65_257
  · exact exists_65_258
  · exact exists_65_259
  · exact exists_65_260
  · exact exists_65_261
  · exact exists_65_262
  · exact exists_65_263
  · exact exists_65_264
  · exact exists_65_265
  · exact exists_65_266
  · exact exists_65_267
  · exact exists_65_268
  · exact exists_65_269
  · exact exists_65_270
private theorem exists_block_65_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_271
  · exact exists_65_272
  · exact exists_65_273
  · exact exists_65_274
  · exact exists_65_275
  · exact exists_65_276
  · exact exists_65_277
  · exact exists_65_278
  · exact exists_65_279
  · exact exists_65_280
  · exact exists_65_281
  · exact exists_65_282
  · exact exists_65_283
  · exact exists_65_284
  · exact exists_65_285
  · exact exists_65_286
  · exact exists_65_287
  · exact exists_65_288
  · exact exists_65_289
  · exact exists_65_290
private theorem exists_block_65_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_65_291
  · exact exists_65_292
  · exact exists_65_293
  · exact exists_65_294
  · exact exists_65_295
  · exact exists_65_296
  · exact exists_65_297
  · exact exists_65_298
  · exact exists_65_299
  · exact exists_65_300
  · exact exists_65_301
  · exact exists_65_302
  · exact exists_65_303
  · exact exists_65_304
  · exact exists_65_305
  · exact exists_65_306
  · exact exists_65_307
  · exact exists_65_308
  · exact exists_65_309
  · exact exists_65_310

private theorem exists_of_range_65 (n : ℕ) (hn : 250 < n) (hN : n ≤ 310) :
    ∃ x y z w : ℕ, 65 * n = 65 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 310 := hN
  rcases Nat.lt_or_ge n 271 with hcut65_271 | hcut65_271
  · exact exists_block_65_251_270 n hlo (Nat.lt_succ_iff.mp hcut65_271)
  rcases Nat.lt_or_ge n 291 with hcut65_291 | hcut65_291
  · exact exists_block_65_271_290 n hcut65_271 (Nat.lt_succ_iff.mp hcut65_291)
  exact exists_block_65_291_310 n hcut65_291 hhi

private theorem exists_85_251 :
    ∃ x y z w : ℕ, 85 * 251 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨3, 11, 0, 0, by norm_num⟩
private theorem exists_85_252 :
    ∃ x y z w : ℕ, 85 * 252 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 3, 1, 7, by norm_num⟩
private theorem exists_85_253 :
    ∃ x y z w : ℕ, 85 * 253 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 8, 1, 6, by norm_num⟩
private theorem exists_85_254 :
    ∃ x y z w : ℕ, 85 * 254 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 6, 1, 6, by norm_num⟩
private theorem exists_85_255 :
    ∃ x y z w : ℕ, 85 * 255 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 5, 1, 6, by norm_num⟩
private theorem exists_85_256 :
    ∃ x y z w : ℕ, 85 * 256 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 0, 0, 0, by norm_num⟩
private theorem exists_85_257 :
    ∃ x y z w : ℕ, 85 * 257 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 4, 0, 0, by norm_num⟩
private theorem exists_85_258 :
    ∃ x y z w : ℕ, 85 * 258 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 1, 0, 0, by norm_num⟩
private theorem exists_85_259 :
    ∃ x y z w : ℕ, 85 * 259 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 1, 1, 6, by norm_num⟩
private theorem exists_85_260 :
    ∃ x y z w : ℕ, 85 * 260 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨7, 7, 1, 7, by norm_num⟩
private theorem exists_85_261 :
    ∃ x y z w : ℕ, 85 * 261 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨0, 10, 1, 6, by norm_num⟩
private theorem exists_85_262 :
    ∃ x y z w : ℕ, 85 * 262 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 9, 0, 0, by norm_num⟩
private theorem exists_85_263 :
    ∃ x y z w : ℕ, 85 * 263 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 5, 1, 7, by norm_num⟩
private theorem exists_85_264 :
    ∃ x y z w : ℕ, 85 * 264 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 2, 0, 0, by norm_num⟩
private theorem exists_85_265 :
    ∃ x y z w : ℕ, 85 * 265 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 2, 1, 6, by norm_num⟩
private theorem exists_85_266 :
    ∃ x y z w : ℕ, 85 * 266 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 4, 1, 7, by norm_num⟩
private theorem exists_85_267 :
    ∃ x y z w : ℕ, 85 * 267 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 7, 0, 0, by norm_num⟩
private theorem exists_85_268 :
    ∃ x y z w : ℕ, 85 * 268 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 6, 0, 0, by norm_num⟩
private theorem exists_85_269 :
    ∃ x y z w : ℕ, 85 * 269 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 6, 3, 1, by norm_num⟩
private theorem exists_85_270 :
    ∃ x y z w : ℕ, 85 * 270 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 8, 1, 6, by norm_num⟩
private theorem exists_85_271 :
    ∃ x y z w : ℕ, 85 * 271 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 7, 2, 3, by norm_num⟩
private theorem exists_85_272 :
    ∃ x y z w : ℕ, 85 * 272 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 0, 0, by norm_num⟩
private theorem exists_85_273 :
    ∃ x y z w : ℕ, 85 * 273 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 8, 3, 1, by norm_num⟩
private theorem exists_85_274 :
    ∃ x y z w : ℕ, 85 * 274 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 3, 0, 0, by norm_num⟩
private theorem exists_85_275 :
    ∃ x y z w : ℕ, 85 * 275 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 5, 0, 0, by norm_num⟩
private theorem exists_85_276 :
    ∃ x y z w : ℕ, 85 * 276 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨1, 9, 1, 7, by norm_num⟩
private theorem exists_85_277 :
    ∃ x y z w : ℕ, 85 * 277 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 6, 1, 6, by norm_num⟩
private theorem exists_85_278 :
    ∃ x y z w : ℕ, 85 * 278 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨6, 11, 0, 0, by norm_num⟩
private theorem exists_85_279 :
    ∃ x y z w : ℕ, 85 * 279 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 9, 1, 7, by norm_num⟩
private theorem exists_85_280 :
    ∃ x y z w : ℕ, 85 * 280 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 5, 1, 6, by norm_num⟩
private theorem exists_85_281 :
    ∃ x y z w : ℕ, 85 * 281 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨9, 10, 0, 0, by norm_num⟩
private theorem exists_85_282 :
    ∃ x y z w : ℕ, 85 * 282 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 0, 1, 7, by norm_num⟩
private theorem exists_85_283 :
    ∃ x y z w : ℕ, 85 * 283 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 0, 0, by norm_num⟩
private theorem exists_85_284 :
    ∃ x y z w : ℕ, 85 * 284 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 1, 1, 7, by norm_num⟩
private theorem exists_85_285 :
    ∃ x y z w : ℕ, 85 * 285 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 6, 1, 7, by norm_num⟩
private theorem exists_85_286 :
    ∃ x y z w : ℕ, 85 * 286 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨15, 0, 1, 6, by norm_num⟩
private theorem exists_85_287 :
    ∃ x y z w : ℕ, 85 * 287 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 9, 1, 6, by norm_num⟩
private theorem exists_85_288 :
    ∃ x y z w : ℕ, 85 * 288 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 4, 0, 0, by norm_num⟩
private theorem exists_85_289 :
    ∃ x y z w : ℕ, 85 * 289 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 0, 0, by norm_num⟩
private theorem exists_85_290 :
    ∃ x y z w : ℕ, 85 * 290 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 2, 1, 7, by norm_num⟩
private theorem exists_85_291 :
    ∃ x y z w : ℕ, 85 * 291 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 1, 0, 0, by norm_num⟩
private theorem exists_85_292 :
    ∃ x y z w : ℕ, 85 * 292 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 12, 0, 0, by norm_num⟩
private theorem exists_85_293 :
    ∃ x y z w : ℕ, 85 * 293 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 0, 2, 3, by norm_num⟩
private theorem exists_85_294 :
    ∃ x y z w : ℕ, 85 * 294 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 0, 0, by norm_num⟩
private theorem exists_85_295 :
    ∃ x y z w : ℕ, 85 * 295 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 1, 2, 3, by norm_num⟩
private theorem exists_85_296 :
    ∃ x y z w : ℕ, 85 * 296 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨2, 12, 2, 3, by norm_num⟩
private theorem exists_85_297 :
    ∃ x y z w : ℕ, 85 * 297 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 0, 0, by norm_num⟩
private theorem exists_85_298 :
    ∃ x y z w : ℕ, 85 * 298 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 7, 2, 3, by norm_num⟩
private theorem exists_85_299 :
    ∃ x y z w : ℕ, 85 * 299 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 9, 6, 2, by norm_num⟩
private theorem exists_85_300 :
    ∃ x y z w : ℕ, 85 * 300 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨10, 10, 0, 0, by norm_num⟩
private theorem exists_85_301 :
    ∃ x y z w : ℕ, 85 * 301 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 2, 2, 3, by norm_num⟩
private theorem exists_85_302 :
    ∃ x y z w : ℕ, 85 * 302 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨13, 6, 1, 6, by norm_num⟩
private theorem exists_85_303 :
    ∃ x y z w : ℕ, 85 * 303 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨12, 7, 1, 6, by norm_num⟩
private theorem exists_85_304 :
    ∃ x y z w : ℕ, 85 * 304 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 0, 0, by norm_num⟩
private theorem exists_85_305 :
    ∃ x y z w : ℕ, 85 * 305 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨8, 8, 1, 7, by norm_num⟩
private theorem exists_85_306 :
    ∃ x y z w : ℕ, 85 * 306 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨16, 5, 0, 0, by norm_num⟩
private theorem exists_85_307 :
    ∃ x y z w : ℕ, 85 * 307 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨17, 3, 0, 0, by norm_num⟩
private theorem exists_85_308 :
    ∃ x y z w : ℕ, 85 * 308 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨4, 12, 2, 3, by norm_num⟩
private theorem exists_85_309 :
    ∃ x y z w : ℕ, 85 * 309 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨14, 0, 1, 7, by norm_num⟩
private theorem exists_85_310 :
    ∃ x y z w : ℕ, 85 * 310 = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 :=
  ⟨11, 8, 1, 6, by norm_num⟩
private theorem exists_block_85_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_251
  · exact exists_85_252
  · exact exists_85_253
  · exact exists_85_254
  · exact exists_85_255
  · exact exists_85_256
  · exact exists_85_257
  · exact exists_85_258
  · exact exists_85_259
  · exact exists_85_260
  · exact exists_85_261
  · exact exists_85_262
  · exact exists_85_263
  · exact exists_85_264
  · exact exists_85_265
  · exact exists_85_266
  · exact exists_85_267
  · exact exists_85_268
  · exact exists_85_269
  · exact exists_85_270
private theorem exists_block_85_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_271
  · exact exists_85_272
  · exact exists_85_273
  · exact exists_85_274
  · exact exists_85_275
  · exact exists_85_276
  · exact exists_85_277
  · exact exists_85_278
  · exact exists_85_279
  · exact exists_85_280
  · exact exists_85_281
  · exact exists_85_282
  · exact exists_85_283
  · exact exists_85_284
  · exact exists_85_285
  · exact exists_85_286
  · exact exists_85_287
  · exact exists_85_288
  · exact exists_85_289
  · exact exists_85_290
private theorem exists_block_85_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  interval_cases n
  · exact exists_85_291
  · exact exists_85_292
  · exact exists_85_293
  · exact exists_85_294
  · exact exists_85_295
  · exact exists_85_296
  · exact exists_85_297
  · exact exists_85_298
  · exact exists_85_299
  · exact exists_85_300
  · exact exists_85_301
  · exact exists_85_302
  · exact exists_85_303
  · exact exists_85_304
  · exact exists_85_305
  · exact exists_85_306
  · exact exists_85_307
  · exact exists_85_308
  · exact exists_85_309
  · exact exists_85_310

private theorem exists_of_range_85 (n : ℕ) (hn : 250 < n) (hN : n ≤ 310) :
    ∃ x y z w : ℕ, 85 * n = 85 * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4 := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 310 := hN
  rcases Nat.lt_or_ge n 271 with hcut85_271 | hcut85_271
  · exact exists_block_85_251_270 n hlo (Nat.lt_succ_iff.mp hcut85_271)
  rcases Nat.lt_or_ge n 291 with hcut85_291 | hcut85_291
  · exact exists_block_85_271_290 n hcut85_271 (Nat.lt_succ_iff.mp hcut85_291)
  exact exists_block_85_291_310 n hcut85_291 hhi

def H1 : Prop :=
  ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, 250 < n → n ≤ 310 →
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

def H2 : Prop :=
  ∀ m : ℕ, (m = 5 ∨ m = 65 ∨ m = 85) → ∀ n : ℕ, 310 < n →
    ∃ x y z w : ℕ, m * n = m * (x ^ 2 + 2 * y ^ 2) + z ^ 4 + 4 * w ^ 4

theorem H1_holds : H1 := by
  intro m hm n hn hN
  rcases hm with rfl | rfl | rfl
  · exact exists_of_range_5 n hn hN
  · exact exists_of_range_65 n hn hN
  · exact exists_of_range_85 n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a349956_R1_H2_R1.H2 := by
  intro h1 h2 m hm n hn
  rcases Nat.lt_or_ge 310 n with h | h
  · exact h2 m hm n h
  · exact h1 m hm n hn h

end OMA.R_oeis_a349956_R1_H2_R1_H2_R1
