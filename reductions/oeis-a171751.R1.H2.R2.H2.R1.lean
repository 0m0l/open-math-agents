import OMAReductions.R_oeis_a171751_R1_H2_R2
import Mathlib

/-
  Every m with 250 < m ≤ 400 has 1 ≤ k ≤ 4m with (4m)k + 1 prime.
  The leftover is every m > 400.
-/

namespace OMA.R_oeis_a171751_R1_H2_R2_H2_R1

private theorem exists_251 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 251 ∧ ((4 * 251) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 252 ∧ ((4 * 252) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 253 ∧ ((4 * 253) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 254 ∧ ((4 * 254) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 255 ∧ ((4 * 255) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 256 ∧ ((4 * 256) * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 257 ∧ ((4 * 257) * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 258 ∧ ((4 * 258) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 259 ∧ ((4 * 259) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 260 ∧ ((4 * 260) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 261 ∧ ((4 * 261) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 262 ∧ ((4 * 262) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 263 ∧ ((4 * 263) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 264 ∧ ((4 * 264) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 265 ∧ ((4 * 265) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 266 ∧ ((4 * 266) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 267 ∧ ((4 * 267) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 268 ∧ ((4 * 268) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 269 ∧ ((4 * 269) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 270 ∧ ((4 * 270) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 271 ∧ ((4 * 271) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 272 ∧ ((4 * 272) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 273 ∧ ((4 * 273) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 274 ∧ ((4 * 274) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 275 ∧ ((4 * 275) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 276 ∧ ((4 * 276) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 277 ∧ ((4 * 277) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 278 ∧ ((4 * 278) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 279 ∧ ((4 * 279) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 280 ∧ ((4 * 280) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 281 ∧ ((4 * 281) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 282 ∧ ((4 * 282) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 283 ∧ ((4 * 283) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 284 ∧ ((4 * 284) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 285 ∧ ((4 * 285) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 286 ∧ ((4 * 286) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 287 ∧ ((4 * 287) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 288 ∧ ((4 * 288) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 289 ∧ ((4 * 289) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 290 ∧ ((4 * 290) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 291 ∧ ((4 * 291) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 292 ∧ ((4 * 292) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 293 ∧ ((4 * 293) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 294 ∧ ((4 * 294) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 295 ∧ ((4 * 295) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 296 ∧ ((4 * 296) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 297 ∧ ((4 * 297) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 298 ∧ ((4 * 298) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 299 ∧ ((4 * 299) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 300 ∧ ((4 * 300) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 301 ∧ ((4 * 301) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 302 ∧ ((4 * 302) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 303 ∧ ((4 * 303) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 304 ∧ ((4 * 304) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 305 ∧ ((4 * 305) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 306 ∧ ((4 * 306) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 307 ∧ ((4 * 307) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 308 ∧ ((4 * 308) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 309 ∧ ((4 * 309) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 310 ∧ ((4 * 310) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 311 ∧ ((4 * 311) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 312 ∧ ((4 * 312) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 313 ∧ ((4 * 313) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 314 ∧ ((4 * 314) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 315 ∧ ((4 * 315) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 316 ∧ ((4 * 316) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 317 ∧ ((4 * 317) * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 318 ∧ ((4 * 318) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 319 ∧ ((4 * 319) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 320 ∧ ((4 * 320) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 321 ∧ ((4 * 321) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 322 ∧ ((4 * 322) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 323 ∧ ((4 * 323) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 324 ∧ ((4 * 324) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 325 ∧ ((4 * 325) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 326 ∧ ((4 * 326) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 327 ∧ ((4 * 327) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 328 ∧ ((4 * 328) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 329 ∧ ((4 * 329) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 330 ∧ ((4 * 330) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 331 ∧ ((4 * 331) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 332 ∧ ((4 * 332) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 333 ∧ ((4 * 333) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 334 ∧ ((4 * 334) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 335 ∧ ((4 * 335) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 336 ∧ ((4 * 336) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 337 ∧ ((4 * 337) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 338 ∧ ((4 * 338) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 339 ∧ ((4 * 339) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 340 ∧ ((4 * 340) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 341 ∧ ((4 * 341) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 342 ∧ ((4 * 342) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 343 ∧ ((4 * 343) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 344 ∧ ((4 * 344) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 345 ∧ ((4 * 345) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 346 ∧ ((4 * 346) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 347 ∧ ((4 * 347) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 348 ∧ ((4 * 348) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 349 ∧ ((4 * 349) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 350 ∧ ((4 * 350) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 351 ∧ ((4 * 351) * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 352 ∧ ((4 * 352) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 353 ∧ ((4 * 353) * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 354 ∧ ((4 * 354) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 355 ∧ ((4 * 355) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 356 ∧ ((4 * 356) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 357 ∧ ((4 * 357) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 358 ∧ ((4 * 358) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 359 ∧ ((4 * 359) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 360 ∧ ((4 * 360) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 361 ∧ ((4 * 361) * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 362 ∧ ((4 * 362) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 363 ∧ ((4 * 363) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 364 ∧ ((4 * 364) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 365 ∧ ((4 * 365) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 366 ∧ ((4 * 366) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 367 ∧ ((4 * 367) * k + 1).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 368 ∧ ((4 * 368) * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 369 ∧ ((4 * 369) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 370 ∧ ((4 * 370) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 371 ∧ ((4 * 371) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 372 ∧ ((4 * 372) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 373 ∧ ((4 * 373) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 374 ∧ ((4 * 374) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 375 ∧ ((4 * 375) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 376 ∧ ((4 * 376) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 377 ∧ ((4 * 377) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 378 ∧ ((4 * 378) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 379 ∧ ((4 * 379) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 380 ∧ ((4 * 380) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 381 ∧ ((4 * 381) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 382 ∧ ((4 * 382) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 383 ∧ ((4 * 383) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 384 ∧ ((4 * 384) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 385 ∧ ((4 * 385) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 386 ∧ ((4 * 386) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 387 ∧ ((4 * 387) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 388 ∧ ((4 * 388) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 389 ∧ ((4 * 389) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 390 ∧ ((4 * 390) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 391 ∧ ((4 * 391) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 392 ∧ ((4 * 392) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 393 ∧ ((4 * 393) * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 394 ∧ ((4 * 394) * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 395 ∧ ((4 * 395) * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 396 ∧ ((4 * 396) * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 397 ∧ ((4 * 397) * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 398 ∧ ((4 * 398) * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 399 ∧ ((4 * 399) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * 400 ∧ ((4 * 400) * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_251_270 (m : ℕ) (hlo : 251 ≤ m) (hhi : m ≤ 270) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
private theorem exists_block_271_290 (m : ℕ) (hlo : 271 ≤ m) (hhi : m ≤ 290) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
private theorem exists_block_291_310 (m : ℕ) (hlo : 291 ≤ m) (hhi : m ≤ 310) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
private theorem exists_block_311_330 (m : ℕ) (hlo : 311 ≤ m) (hhi : m ≤ 330) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
private theorem exists_block_331_350 (m : ℕ) (hlo : 331 ≤ m) (hhi : m ≤ 350) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
private theorem exists_block_351_370 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 370) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
private theorem exists_block_371_390 (m : ℕ) (hlo : 371 ≤ m) (hhi : m ≤ 390) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
private theorem exists_block_391_400 (m : ℕ) (hlo : 391 ≤ m) (hhi : m ≤ 400) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  interval_cases m
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (m : ℕ) (hn : 250 < m) (hN : m ≤ 400) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime := by
  rcases Nat.lt_or_ge m 271 with h271 | h271
  · exact exists_block_251_270 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge m 291 with h291 | h291
  · exact exists_block_271_290 m h271 (Nat.lt_succ_iff.mp h291)
  rcases Nat.lt_or_ge m 311 with h311 | h311
  · exact exists_block_291_310 m h291 (Nat.lt_succ_iff.mp h311)
  rcases Nat.lt_or_ge m 331 with h331 | h331
  · exact exists_block_311_330 m h311 (Nat.lt_succ_iff.mp h331)
  rcases Nat.lt_or_ge m 351 with h351 | h351
  · exact exists_block_331_350 m h331 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge m 371 with h371 | h371
  · exact exists_block_351_370 m h351 (Nat.lt_succ_iff.mp h371)
  rcases Nat.lt_or_ge m 391 with h391 | h391
  · exact exists_block_371_390 m h371 (Nat.lt_succ_iff.mp h391)
  exact exists_block_391_400 m h391 hN

def H1 : Prop :=
  ∀ m : ℕ, 250 < m → m ≤ 400 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 400 < m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 * m ∧ ((4 * m) * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 400 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a171751_R1_H2_R2_H2_R1
