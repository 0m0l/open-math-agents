import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H1_R2
import Mathlib

/-
  Every prime q with 257 ≤ q ≤ 656 satisfies OeisA135508.conjecture.R1.H2.R2.H1.R2.H1.
  The leftover is every prime q with 656 < q ≤ 100000000.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R1

private theorem exists_257 (_ : Nat.Prime 257) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 257 ∣ r + 2 ∧ r < 257 ^ 2 :=
  ⟨1283, by norm_num, by norm_num, ⟨427, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 258 ∣ r + 2 ∧ r < 258 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 259 ∣ r + 2 ∧ r < 259 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 260 ∣ r + 2 ∧ r < 260 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 261 ∣ r + 2 ∧ r < 261 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 262 ∣ r + 2 ∧ r < 262 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_263 (_ : Nat.Prime 263) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 263 ∣ r + 2 ∧ r < 263 ^ 2 :=
  ⟨6047, by norm_num, by norm_num, ⟨2015, by norm_num⟩, ⟨23, by norm_num⟩, by norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 264 ∣ r + 2 ∧ r < 264 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 265 ∣ r + 2 ∧ r < 265 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 266 ∣ r + 2 ∧ r < 266 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 267 ∣ r + 2 ∧ r < 267 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 268 ∣ r + 2 ∧ r < 268 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_269 (_ : Nat.Prime 269) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 269 ∣ r + 2 ∧ r < 269 ^ 2 :=
  ⟨2957, by norm_num, by norm_num, ⟨985, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 270 ∣ r + 2 ∧ r < 270 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_271 (_ : Nat.Prime 271) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 271 ∣ r + 2 ∧ r < 271 ^ 2 :=
  ⟨269, by norm_num, by norm_num, ⟨89, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_272 (hp : Nat.Prime 272) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 272 ∣ r + 2 ∧ r < 272 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 273 ∣ r + 2 ∧ r < 273 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 274 ∣ r + 2 ∧ r < 274 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 275 ∣ r + 2 ∧ r < 275 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 276 ∣ r + 2 ∧ r < 276 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_277 (_ : Nat.Prime 277) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 277 ∣ r + 2 ∧ r < 277 ^ 2 :=
  ⟨5261, by norm_num, by norm_num, ⟨1753, by norm_num⟩, ⟨19, by norm_num⟩, by norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 278 ∣ r + 2 ∧ r < 278 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 279 ∣ r + 2 ∧ r < 279 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 280 ∣ r + 2 ∧ r < 280 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_281 (_ : Nat.Prime 281) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 281 ∣ r + 2 ∧ r < 281 ^ 2 :=
  ⟨3089, by norm_num, by norm_num, ⟨1029, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 282 ∣ r + 2 ∧ r < 282 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_283 (_ : Nat.Prime 283) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 283 ∣ r + 2 ∧ r < 283 ^ 2 :=
  ⟨281, by norm_num, by norm_num, ⟨93, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_284 (hp : Nat.Prime 284) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 284 ∣ r + 2 ∧ r < 284 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 285 ∣ r + 2 ∧ r < 285 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 286 ∣ r + 2 ∧ r < 286 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 287 ∣ r + 2 ∧ r < 287 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 288 ∣ r + 2 ∧ r < 288 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 289 ∣ r + 2 ∧ r < 289 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 290 ∣ r + 2 ∧ r < 290 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 291 ∣ r + 2 ∧ r < 291 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 292 ∣ r + 2 ∧ r < 292 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_293 (_ : Nat.Prime 293) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 293 ∣ r + 2 ∧ r < 293 ^ 2 :=
  ⟨3221, by norm_num, by norm_num, ⟨1073, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 294 ∣ r + 2 ∧ r < 294 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 295 ∣ r + 2 ∧ r < 295 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 296 ∣ r + 2 ∧ r < 296 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 297 ∣ r + 2 ∧ r < 297 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 298 ∣ r + 2 ∧ r < 298 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 299 ∣ r + 2 ∧ r < 299 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 300 ∣ r + 2 ∧ r < 300 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 301 ∣ r + 2 ∧ r < 301 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 302 ∣ r + 2 ∧ r < 302 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 303 ∣ r + 2 ∧ r < 303 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 304 ∣ r + 2 ∧ r < 304 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 305 ∣ r + 2 ∧ r < 305 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 306 ∣ r + 2 ∧ r < 306 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_307 (_ : Nat.Prime 307) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 307 ∣ r + 2 ∧ r < 307 ^ 2 :=
  ⟨3989, by norm_num, by norm_num, ⟨1329, by norm_num⟩, ⟨13, by norm_num⟩, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 308 ∣ r + 2 ∧ r < 308 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 309 ∣ r + 2 ∧ r < 309 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 310 ∣ r + 2 ∧ r < 310 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_311 (_ : Nat.Prime 311) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 311 ∣ r + 2 ∧ r < 311 ^ 2 :=
  ⟨1553, by norm_num, by norm_num, ⟨517, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 312 ∣ r + 2 ∧ r < 312 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_313 (_ : Nat.Prime 313) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 313 ∣ r + 2 ∧ r < 313 ^ 2 :=
  ⟨311, by norm_num, by norm_num, ⟨103, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 314 ∣ r + 2 ∧ r < 314 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 315 ∣ r + 2 ∧ r < 315 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 316 ∣ r + 2 ∧ r < 316 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_317 (_ : Nat.Prime 317) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 317 ∣ r + 2 ∧ r < 317 ^ 2 :=
  ⟨1583, by norm_num, by norm_num, ⟨527, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 318 ∣ r + 2 ∧ r < 318 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 319 ∣ r + 2 ∧ r < 319 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 320 ∣ r + 2 ∧ r < 320 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 321 ∣ r + 2 ∧ r < 321 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 322 ∣ r + 2 ∧ r < 322 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 323 ∣ r + 2 ∧ r < 323 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 324 ∣ r + 2 ∧ r < 324 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 325 ∣ r + 2 ∧ r < 325 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 326 ∣ r + 2 ∧ r < 326 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 327 ∣ r + 2 ∧ r < 327 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 328 ∣ r + 2 ∧ r < 328 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 329 ∣ r + 2 ∧ r < 329 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 330 ∣ r + 2 ∧ r < 330 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_331 (_ : Nat.Prime 331) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 331 ∣ r + 2 ∧ r < 331 ^ 2 :=
  ⟨6287, by norm_num, by norm_num, ⟨2095, by norm_num⟩, ⟨19, by norm_num⟩, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 332 ∣ r + 2 ∧ r < 332 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 333 ∣ r + 2 ∧ r < 333 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 334 ∣ r + 2 ∧ r < 334 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 335 ∣ r + 2 ∧ r < 335 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 336 ∣ r + 2 ∧ r < 336 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_337 (_ : Nat.Prime 337) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 337 ∣ r + 2 ∧ r < 337 ^ 2 :=
  ⟨2357, by norm_num, by norm_num, ⟨785, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 338 ∣ r + 2 ∧ r < 338 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 339 ∣ r + 2 ∧ r < 339 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 340 ∣ r + 2 ∧ r < 340 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 341 ∣ r + 2 ∧ r < 341 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 342 ∣ r + 2 ∧ r < 342 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 343 ∣ r + 2 ∧ r < 343 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 344 ∣ r + 2 ∧ r < 344 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 345 ∣ r + 2 ∧ r < 345 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 346 ∣ r + 2 ∧ r < 346 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_347 (_ : Nat.Prime 347) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 347 ∣ r + 2 ∧ r < 347 ^ 2 :=
  ⟨1733, by norm_num, by norm_num, ⟨577, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 348 ∣ r + 2 ∧ r < 348 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_349 (_ : Nat.Prime 349) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 349 ∣ r + 2 ∧ r < 349 ^ 2 :=
  ⟨347, by norm_num, by norm_num, ⟨115, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 350 ∣ r + 2 ∧ r < 350 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 351 ∣ r + 2 ∧ r < 351 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 352 ∣ r + 2 ∧ r < 352 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_353 (_ : Nat.Prime 353) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 353 ∣ r + 2 ∧ r < 353 ^ 2 :=
  ⟨3881, by norm_num, by norm_num, ⟨1293, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 354 ∣ r + 2 ∧ r < 354 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 355 ∣ r + 2 ∧ r < 355 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 356 ∣ r + 2 ∧ r < 356 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 357 ∣ r + 2 ∧ r < 357 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 358 ∣ r + 2 ∧ r < 358 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_359 (_ : Nat.Prime 359) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 359 ∣ r + 2 ∧ r < 359 ^ 2 :=
  ⟨3947, by norm_num, by norm_num, ⟨1315, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 360 ∣ r + 2 ∧ r < 360 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 361 ∣ r + 2 ∧ r < 361 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 362 ∣ r + 2 ∧ r < 362 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 363 ∣ r + 2 ∧ r < 363 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 364 ∣ r + 2 ∧ r < 364 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 365 ∣ r + 2 ∧ r < 365 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 366 ∣ r + 2 ∧ r < 366 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_367 (_ : Nat.Prime 367) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 367 ∣ r + 2 ∧ r < 367 ^ 2 :=
  ⟨6971, by norm_num, by norm_num, ⟨2323, by norm_num⟩, ⟨19, by norm_num⟩, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 368 ∣ r + 2 ∧ r < 368 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 369 ∣ r + 2 ∧ r < 369 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 370 ∣ r + 2 ∧ r < 370 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 371 ∣ r + 2 ∧ r < 371 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 372 ∣ r + 2 ∧ r < 372 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_373 (_ : Nat.Prime 373) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 373 ∣ r + 2 ∧ r < 373 ^ 2 :=
  ⟨2609, by norm_num, by norm_num, ⟨869, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 374 ∣ r + 2 ∧ r < 374 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 375 ∣ r + 2 ∧ r < 375 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 376 ∣ r + 2 ∧ r < 376 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 377 ∣ r + 2 ∧ r < 377 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 378 ∣ r + 2 ∧ r < 378 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_379 (_ : Nat.Prime 379) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 379 ∣ r + 2 ∧ r < 379 ^ 2 :=
  ⟨9473, by norm_num, by norm_num, ⟨3157, by norm_num⟩, ⟨25, by norm_num⟩, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 380 ∣ r + 2 ∧ r < 380 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 381 ∣ r + 2 ∧ r < 381 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 382 ∣ r + 2 ∧ r < 382 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_383 (_ : Nat.Prime 383) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 383 ∣ r + 2 ∧ r < 383 ^ 2 :=
  ⟨1913, by norm_num, by norm_num, ⟨637, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 384 ∣ r + 2 ∧ r < 384 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 385 ∣ r + 2 ∧ r < 385 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 386 ∣ r + 2 ∧ r < 386 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 387 ∣ r + 2 ∧ r < 387 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 388 ∣ r + 2 ∧ r < 388 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_389 (_ : Nat.Prime 389) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 389 ∣ r + 2 ∧ r < 389 ^ 2 :=
  ⟨11279, by norm_num, by norm_num, ⟨3759, by norm_num⟩, ⟨29, by norm_num⟩, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 390 ∣ r + 2 ∧ r < 390 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 391 ∣ r + 2 ∧ r < 391 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 392 ∣ r + 2 ∧ r < 392 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 393 ∣ r + 2 ∧ r < 393 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 394 ∣ r + 2 ∧ r < 394 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 395 ∣ r + 2 ∧ r < 395 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 396 ∣ r + 2 ∧ r < 396 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_397 (_ : Nat.Prime 397) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 397 ∣ r + 2 ∧ r < 397 ^ 2 :=
  ⟨2777, by norm_num, by norm_num, ⟨925, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 398 ∣ r + 2 ∧ r < 398 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 399 ∣ r + 2 ∧ r < 399 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 400 ∣ r + 2 ∧ r < 400 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_401 (_ : Nat.Prime 401) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 401 ∣ r + 2 ∧ r < 401 ^ 2 :=
  ⟨2003, by norm_num, by norm_num, ⟨667, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 402 ∣ r + 2 ∧ r < 402 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 403 ∣ r + 2 ∧ r < 403 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 404 ∣ r + 2 ∧ r < 404 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 405 ∣ r + 2 ∧ r < 405 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 406 ∣ r + 2 ∧ r < 406 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 407 ∣ r + 2 ∧ r < 407 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 408 ∣ r + 2 ∧ r < 408 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_409 (_ : Nat.Prime 409) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 409 ∣ r + 2 ∧ r < 409 ^ 2 :=
  ⟨2861, by norm_num, by norm_num, ⟨953, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 410 ∣ r + 2 ∧ r < 410 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 411 ∣ r + 2 ∧ r < 411 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 412 ∣ r + 2 ∧ r < 412 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 413 ∣ r + 2 ∧ r < 413 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 414 ∣ r + 2 ∧ r < 414 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 415 ∣ r + 2 ∧ r < 415 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 416 ∣ r + 2 ∧ r < 416 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 417 ∣ r + 2 ∧ r < 417 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 418 ∣ r + 2 ∧ r < 418 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_419 (_ : Nat.Prime 419) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 419 ∣ r + 2 ∧ r < 419 ^ 2 :=
  ⟨7121, by norm_num, by norm_num, ⟨2373, by norm_num⟩, ⟨17, by norm_num⟩, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 420 ∣ r + 2 ∧ r < 420 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_421 (_ : Nat.Prime 421) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 421 ∣ r + 2 ∧ r < 421 ^ 2 :=
  ⟨419, by norm_num, by norm_num, ⟨139, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 422 ∣ r + 2 ∧ r < 422 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 423 ∣ r + 2 ∧ r < 423 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 424 ∣ r + 2 ∧ r < 424 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 425 ∣ r + 2 ∧ r < 425 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 426 ∣ r + 2 ∧ r < 426 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 427 ∣ r + 2 ∧ r < 427 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 428 ∣ r + 2 ∧ r < 428 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 429 ∣ r + 2 ∧ r < 429 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 430 ∣ r + 2 ∧ r < 430 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_431 (_ : Nat.Prime 431) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 431 ∣ r + 2 ∧ r < 431 ^ 2 :=
  ⟨2153, by norm_num, by norm_num, ⟨717, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 432 ∣ r + 2 ∧ r < 432 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_433 (_ : Nat.Prime 433) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 433 ∣ r + 2 ∧ r < 433 ^ 2 :=
  ⟨431, by norm_num, by norm_num, ⟨143, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 434 ∣ r + 2 ∧ r < 434 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 435 ∣ r + 2 ∧ r < 435 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 436 ∣ r + 2 ∧ r < 436 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 437 ∣ r + 2 ∧ r < 437 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 438 ∣ r + 2 ∧ r < 438 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_439 (_ : Nat.Prime 439) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 439 ∣ r + 2 ∧ r < 439 ^ 2 :=
  ⟨10973, by norm_num, by norm_num, ⟨3657, by norm_num⟩, ⟨25, by norm_num⟩, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 440 ∣ r + 2 ∧ r < 440 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 441 ∣ r + 2 ∧ r < 441 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 442 ∣ r + 2 ∧ r < 442 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_443 (_ : Nat.Prime 443) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 443 ∣ r + 2 ∧ r < 443 ^ 2 :=
  ⟨2213, by norm_num, by norm_num, ⟨737, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 444 ∣ r + 2 ∧ r < 444 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 445 ∣ r + 2 ∧ r < 445 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 446 ∣ r + 2 ∧ r < 446 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 447 ∣ r + 2 ∧ r < 447 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 448 ∣ r + 2 ∧ r < 448 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_449 (_ : Nat.Prime 449) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 449 ∣ r + 2 ∧ r < 449 ^ 2 :=
  ⟨2243, by norm_num, by norm_num, ⟨747, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 450 ∣ r + 2 ∧ r < 450 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 451 ∣ r + 2 ∧ r < 451 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 452 ∣ r + 2 ∧ r < 452 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 453 ∣ r + 2 ∧ r < 453 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 454 ∣ r + 2 ∧ r < 454 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 455 ∣ r + 2 ∧ r < 455 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 456 ∣ r + 2 ∧ r < 456 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_457 (_ : Nat.Prime 457) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 457 ∣ r + 2 ∧ r < 457 ^ 2 :=
  ⟨5939, by norm_num, by norm_num, ⟨1979, by norm_num⟩, ⟨13, by norm_num⟩, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 458 ∣ r + 2 ∧ r < 458 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 459 ∣ r + 2 ∧ r < 459 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 460 ∣ r + 2 ∧ r < 460 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_461 (_ : Nat.Prime 461) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 461 ∣ r + 2 ∧ r < 461 ^ 2 :=
  ⟨10601, by norm_num, by norm_num, ⟨3533, by norm_num⟩, ⟨23, by norm_num⟩, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 462 ∣ r + 2 ∧ r < 462 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_463 (_ : Nat.Prime 463) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 463 ∣ r + 2 ∧ r < 463 ^ 2 :=
  ⟨461, by norm_num, by norm_num, ⟨153, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 464 ∣ r + 2 ∧ r < 464 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 465 ∣ r + 2 ∧ r < 465 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 466 ∣ r + 2 ∧ r < 466 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_467 (_ : Nat.Prime 467) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 467 ∣ r + 2 ∧ r < 467 ^ 2 :=
  ⟨2333, by norm_num, by norm_num, ⟨777, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 468 ∣ r + 2 ∧ r < 468 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 469 ∣ r + 2 ∧ r < 469 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 470 ∣ r + 2 ∧ r < 470 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 471 ∣ r + 2 ∧ r < 471 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 472 ∣ r + 2 ∧ r < 472 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 473 ∣ r + 2 ∧ r < 473 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 474 ∣ r + 2 ∧ r < 474 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 475 ∣ r + 2 ∧ r < 475 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 476 ∣ r + 2 ∧ r < 476 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 477 ∣ r + 2 ∧ r < 477 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 478 ∣ r + 2 ∧ r < 478 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_479 (_ : Nat.Prime 479) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 479 ∣ r + 2 ∧ r < 479 ^ 2 :=
  ⟨2393, by norm_num, by norm_num, ⟨797, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 480 ∣ r + 2 ∧ r < 480 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 481 ∣ r + 2 ∧ r < 481 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 482 ∣ r + 2 ∧ r < 482 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 483 ∣ r + 2 ∧ r < 483 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 484 ∣ r + 2 ∧ r < 484 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 485 ∣ r + 2 ∧ r < 485 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 486 ∣ r + 2 ∧ r < 486 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_487 (_ : Nat.Prime 487) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 487 ∣ r + 2 ∧ r < 487 ^ 2 :=
  ⟨3407, by norm_num, by norm_num, ⟨1135, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 488 ∣ r + 2 ∧ r < 488 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 489 ∣ r + 2 ∧ r < 489 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 490 ∣ r + 2 ∧ r < 490 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_491 (_ : Nat.Prime 491) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 491 ∣ r + 2 ∧ r < 491 ^ 2 :=
  ⟨5399, by norm_num, by norm_num, ⟨1799, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 492 ∣ r + 2 ∧ r < 492 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 493 ∣ r + 2 ∧ r < 493 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 494 ∣ r + 2 ∧ r < 494 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 495 ∣ r + 2 ∧ r < 495 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 496 ∣ r + 2 ∧ r < 496 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 497 ∣ r + 2 ∧ r < 497 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 498 ∣ r + 2 ∧ r < 498 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_499 (_ : Nat.Prime 499) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 499 ∣ r + 2 ∧ r < 499 ^ 2 :=
  ⟨3491, by norm_num, by norm_num, ⟨1163, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 500 ∣ r + 2 ∧ r < 500 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 501 ∣ r + 2 ∧ r < 501 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 502 ∣ r + 2 ∧ r < 502 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_503 (_ : Nat.Prime 503) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 503 ∣ r + 2 ∧ r < 503 ^ 2 :=
  ⟨5531, by norm_num, by norm_num, ⟨1843, by norm_num⟩, ⟨11, by norm_num⟩, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 504 ∣ r + 2 ∧ r < 504 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 505 ∣ r + 2 ∧ r < 505 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 506 ∣ r + 2 ∧ r < 506 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 507 ∣ r + 2 ∧ r < 507 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 508 ∣ r + 2 ∧ r < 508 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_509 (_ : Nat.Prime 509) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 509 ∣ r + 2 ∧ r < 509 ^ 2 :=
  ⟨2543, by norm_num, by norm_num, ⟨847, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 510 ∣ r + 2 ∧ r < 510 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 511 ∣ r + 2 ∧ r < 511 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 512 ∣ r + 2 ∧ r < 512 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 513 ∣ r + 2 ∧ r < 513 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 514 ∣ r + 2 ∧ r < 514 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 515 ∣ r + 2 ∧ r < 515 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 516 ∣ r + 2 ∧ r < 516 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 517 ∣ r + 2 ∧ r < 517 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 518 ∣ r + 2 ∧ r < 518 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 519 ∣ r + 2 ∧ r < 519 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 520 ∣ r + 2 ∧ r < 520 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_521 (_ : Nat.Prime 521) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 521 ∣ r + 2 ∧ r < 521 ^ 2 :=
  ⟨11981, by norm_num, by norm_num, ⟨3993, by norm_num⟩, ⟨23, by norm_num⟩, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 522 ∣ r + 2 ∧ r < 522 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_523 (_ : Nat.Prime 523) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 523 ∣ r + 2 ∧ r < 523 ^ 2 :=
  ⟨521, by norm_num, by norm_num, ⟨173, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 524 ∣ r + 2 ∧ r < 524 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 525 ∣ r + 2 ∧ r < 525 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 526 ∣ r + 2 ∧ r < 526 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 527 ∣ r + 2 ∧ r < 527 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 528 ∣ r + 2 ∧ r < 528 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 529 ∣ r + 2 ∧ r < 529 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 530 ∣ r + 2 ∧ r < 530 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 531 ∣ r + 2 ∧ r < 531 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 532 ∣ r + 2 ∧ r < 532 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 533 ∣ r + 2 ∧ r < 533 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 534 ∣ r + 2 ∧ r < 534 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 535 ∣ r + 2 ∧ r < 535 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 536 ∣ r + 2 ∧ r < 536 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 537 ∣ r + 2 ∧ r < 537 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 538 ∣ r + 2 ∧ r < 538 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 539 ∣ r + 2 ∧ r < 539 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 540 ∣ r + 2 ∧ r < 540 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_541 (_ : Nat.Prime 541) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 541 ∣ r + 2 ∧ r < 541 ^ 2 :=
  ⟨13523, by norm_num, by norm_num, ⟨4507, by norm_num⟩, ⟨25, by norm_num⟩, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 542 ∣ r + 2 ∧ r < 542 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 543 ∣ r + 2 ∧ r < 543 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 544 ∣ r + 2 ∧ r < 544 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 545 ∣ r + 2 ∧ r < 545 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 546 ∣ r + 2 ∧ r < 546 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_547 (_ : Nat.Prime 547) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 547 ∣ r + 2 ∧ r < 547 ^ 2 :=
  ⟨7109, by norm_num, by norm_num, ⟨2369, by norm_num⟩, ⟨13, by norm_num⟩, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 548 ∣ r + 2 ∧ r < 548 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 549 ∣ r + 2 ∧ r < 549 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 550 ∣ r + 2 ∧ r < 550 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 551 ∣ r + 2 ∧ r < 551 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 552 ∣ r + 2 ∧ r < 552 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 553 ∣ r + 2 ∧ r < 553 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 554 ∣ r + 2 ∧ r < 554 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 555 ∣ r + 2 ∧ r < 555 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 556 ∣ r + 2 ∧ r < 556 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_557 (_ : Nat.Prime 557) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 557 ∣ r + 2 ∧ r < 557 ^ 2 :=
  ⟨9467, by norm_num, by norm_num, ⟨3155, by norm_num⟩, ⟨17, by norm_num⟩, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 558 ∣ r + 2 ∧ r < 558 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 559 ∣ r + 2 ∧ r < 559 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 560 ∣ r + 2 ∧ r < 560 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 561 ∣ r + 2 ∧ r < 561 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 562 ∣ r + 2 ∧ r < 562 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_563 (_ : Nat.Prime 563) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 563 ∣ r + 2 ∧ r < 563 ^ 2 :=
  ⟨23081, by norm_num, by norm_num, ⟨7693, by norm_num⟩, ⟨41, by norm_num⟩, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 564 ∣ r + 2 ∧ r < 564 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 565 ∣ r + 2 ∧ r < 565 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 566 ∣ r + 2 ∧ r < 566 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 567 ∣ r + 2 ∧ r < 567 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 568 ∣ r + 2 ∧ r < 568 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_569 (_ : Nat.Prime 569) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 569 ∣ r + 2 ∧ r < 569 ^ 2 :=
  ⟨2843, by norm_num, by norm_num, ⟨947, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 570 ∣ r + 2 ∧ r < 570 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_571 (_ : Nat.Prime 571) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 571 ∣ r + 2 ∧ r < 571 ^ 2 :=
  ⟨569, by norm_num, by norm_num, ⟨189, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 572 ∣ r + 2 ∧ r < 572 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 573 ∣ r + 2 ∧ r < 573 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 574 ∣ r + 2 ∧ r < 574 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 575 ∣ r + 2 ∧ r < 575 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 576 ∣ r + 2 ∧ r < 576 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_577 (_ : Nat.Prime 577) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 577 ∣ r + 2 ∧ r < 577 ^ 2 :=
  ⟨7499, by norm_num, by norm_num, ⟨2499, by norm_num⟩, ⟨13, by norm_num⟩, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 578 ∣ r + 2 ∧ r < 578 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 579 ∣ r + 2 ∧ r < 579 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 580 ∣ r + 2 ∧ r < 580 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 581 ∣ r + 2 ∧ r < 581 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 582 ∣ r + 2 ∧ r < 582 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 583 ∣ r + 2 ∧ r < 583 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 584 ∣ r + 2 ∧ r < 584 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 585 ∣ r + 2 ∧ r < 585 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 586 ∣ r + 2 ∧ r < 586 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_587 (_ : Nat.Prime 587) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 587 ∣ r + 2 ∧ r < 587 ^ 2 :=
  ⟨13499, by norm_num, by norm_num, ⟨4499, by norm_num⟩, ⟨23, by norm_num⟩, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 588 ∣ r + 2 ∧ r < 588 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 589 ∣ r + 2 ∧ r < 589 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 590 ∣ r + 2 ∧ r < 590 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 591 ∣ r + 2 ∧ r < 591 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 592 ∣ r + 2 ∧ r < 592 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_593 (_ : Nat.Prime 593) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 593 ∣ r + 2 ∧ r < 593 ^ 2 :=
  ⟨2963, by norm_num, by norm_num, ⟨987, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 594 ∣ r + 2 ∧ r < 594 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 595 ∣ r + 2 ∧ r < 595 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 596 ∣ r + 2 ∧ r < 596 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 597 ∣ r + 2 ∧ r < 597 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 598 ∣ r + 2 ∧ r < 598 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_599 (_ : Nat.Prime 599) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 599 ∣ r + 2 ∧ r < 599 ^ 2 :=
  ⟨10181, by norm_num, by norm_num, ⟨3393, by norm_num⟩, ⟨17, by norm_num⟩, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 600 ∣ r + 2 ∧ r < 600 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_601 (_ : Nat.Prime 601) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 601 ∣ r + 2 ∧ r < 601 ^ 2 :=
  ⟨599, by norm_num, by norm_num, ⟨199, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 602 ∣ r + 2 ∧ r < 602 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 603 ∣ r + 2 ∧ r < 603 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 604 ∣ r + 2 ∧ r < 604 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 605 ∣ r + 2 ∧ r < 605 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 606 ∣ r + 2 ∧ r < 606 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_607 (_ : Nat.Prime 607) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 607 ∣ r + 2 ∧ r < 607 ^ 2 :=
  ⟨15173, by norm_num, by norm_num, ⟨5057, by norm_num⟩, ⟨25, by norm_num⟩, by norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 608 ∣ r + 2 ∧ r < 608 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 609 ∣ r + 2 ∧ r < 609 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 610 ∣ r + 2 ∧ r < 610 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 611 ∣ r + 2 ∧ r < 611 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 612 ∣ r + 2 ∧ r < 612 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_613 (_ : Nat.Prime 613) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 613 ∣ r + 2 ∧ r < 613 ^ 2 :=
  ⟨4289, by norm_num, by norm_num, ⟨1429, by norm_num⟩, ⟨7, by norm_num⟩, by norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 614 ∣ r + 2 ∧ r < 614 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 615 ∣ r + 2 ∧ r < 615 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 616 ∣ r + 2 ∧ r < 616 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_617 (_ : Nat.Prime 617) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 617 ∣ r + 2 ∧ r < 617 ^ 2 :=
  ⟨3083, by norm_num, by norm_num, ⟨1027, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 618 ∣ r + 2 ∧ r < 618 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_619 (_ : Nat.Prime 619) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 619 ∣ r + 2 ∧ r < 619 ^ 2 :=
  ⟨617, by norm_num, by norm_num, ⟨205, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 620 ∣ r + 2 ∧ r < 620 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 621 ∣ r + 2 ∧ r < 621 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 622 ∣ r + 2 ∧ r < 622 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 623 ∣ r + 2 ∧ r < 623 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 624 ∣ r + 2 ∧ r < 624 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 625 ∣ r + 2 ∧ r < 625 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 626 ∣ r + 2 ∧ r < 626 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 627 ∣ r + 2 ∧ r < 627 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 628 ∣ r + 2 ∧ r < 628 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 629 ∣ r + 2 ∧ r < 629 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 630 ∣ r + 2 ∧ r < 630 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_631 (_ : Nat.Prime 631) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 631 ∣ r + 2 ∧ r < 631 ^ 2 :=
  ⟨11987, by norm_num, by norm_num, ⟨3995, by norm_num⟩, ⟨19, by norm_num⟩, by norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 632 ∣ r + 2 ∧ r < 632 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 633 ∣ r + 2 ∧ r < 633 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 634 ∣ r + 2 ∧ r < 634 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 635 ∣ r + 2 ∧ r < 635 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 636 ∣ r + 2 ∧ r < 636 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 637 ∣ r + 2 ∧ r < 637 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 638 ∣ r + 2 ∧ r < 638 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 639 ∣ r + 2 ∧ r < 639 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 640 ∣ r + 2 ∧ r < 640 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_641 (_ : Nat.Prime 641) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 641 ∣ r + 2 ∧ r < 641 ^ 2 :=
  ⟨3203, by norm_num, by norm_num, ⟨1067, by norm_num⟩, ⟨5, by norm_num⟩, by norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 642 ∣ r + 2 ∧ r < 642 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_643 (_ : Nat.Prime 643) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 643 ∣ r + 2 ∧ r < 643 ^ 2 :=
  ⟨641, by norm_num, by norm_num, ⟨213, by norm_num⟩, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 644 ∣ r + 2 ∧ r < 644 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 645 ∣ r + 2 ∧ r < 645 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 646 ∣ r + 2 ∧ r < 646 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_647 (_ : Nat.Prime 647) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 647 ∣ r + 2 ∧ r < 647 ^ 2 :=
  ⟨14879, by norm_num, by norm_num, ⟨4959, by norm_num⟩, ⟨23, by norm_num⟩, by norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 648 ∣ r + 2 ∧ r < 648 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 649 ∣ r + 2 ∧ r < 649 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 650 ∣ r + 2 ∧ r < 650 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 651 ∣ r + 2 ∧ r < 651 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 652 ∣ r + 2 ∧ r < 652 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_653 (_ : Nat.Prime 653) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 653 ∣ r + 2 ∧ r < 653 ^ 2 :=
  ⟨15017, by norm_num, by norm_num, ⟨5005, by norm_num⟩, ⟨23, by norm_num⟩, by norm_num⟩
private theorem exists_654 (hp : Nat.Prime 654) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 654 ∣ r + 2 ∧ r < 654 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 655 ∣ r + 2 ∧ r < 655 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) : ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ 656 ∣ r + 2 ∧ r < 656 ^ 2 :=
  absurd hp (by norm_num)
private theorem exists_block_257_276 (q : ℕ) (hlo : 257 ≤ q) (hhi : q ≤ 276) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_257 hp
  · exact exists_258 hp
  · exact exists_259 hp
  · exact exists_260 hp
  · exact exists_261 hp
  · exact exists_262 hp
  · exact exists_263 hp
  · exact exists_264 hp
  · exact exists_265 hp
  · exact exists_266 hp
  · exact exists_267 hp
  · exact exists_268 hp
  · exact exists_269 hp
  · exact exists_270 hp
  · exact exists_271 hp
  · exact exists_272 hp
  · exact exists_273 hp
  · exact exists_274 hp
  · exact exists_275 hp
  · exact exists_276 hp
private theorem exists_block_277_296 (q : ℕ) (hlo : 277 ≤ q) (hhi : q ≤ 296) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_277 hp
  · exact exists_278 hp
  · exact exists_279 hp
  · exact exists_280 hp
  · exact exists_281 hp
  · exact exists_282 hp
  · exact exists_283 hp
  · exact exists_284 hp
  · exact exists_285 hp
  · exact exists_286 hp
  · exact exists_287 hp
  · exact exists_288 hp
  · exact exists_289 hp
  · exact exists_290 hp
  · exact exists_291 hp
  · exact exists_292 hp
  · exact exists_293 hp
  · exact exists_294 hp
  · exact exists_295 hp
  · exact exists_296 hp
private theorem exists_block_297_316 (q : ℕ) (hlo : 297 ≤ q) (hhi : q ≤ 316) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_297 hp
  · exact exists_298 hp
  · exact exists_299 hp
  · exact exists_300 hp
  · exact exists_301 hp
  · exact exists_302 hp
  · exact exists_303 hp
  · exact exists_304 hp
  · exact exists_305 hp
  · exact exists_306 hp
  · exact exists_307 hp
  · exact exists_308 hp
  · exact exists_309 hp
  · exact exists_310 hp
  · exact exists_311 hp
  · exact exists_312 hp
  · exact exists_313 hp
  · exact exists_314 hp
  · exact exists_315 hp
  · exact exists_316 hp
private theorem exists_block_317_336 (q : ℕ) (hlo : 317 ≤ q) (hhi : q ≤ 336) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_317 hp
  · exact exists_318 hp
  · exact exists_319 hp
  · exact exists_320 hp
  · exact exists_321 hp
  · exact exists_322 hp
  · exact exists_323 hp
  · exact exists_324 hp
  · exact exists_325 hp
  · exact exists_326 hp
  · exact exists_327 hp
  · exact exists_328 hp
  · exact exists_329 hp
  · exact exists_330 hp
  · exact exists_331 hp
  · exact exists_332 hp
  · exact exists_333 hp
  · exact exists_334 hp
  · exact exists_335 hp
  · exact exists_336 hp
private theorem exists_block_337_356 (q : ℕ) (hlo : 337 ≤ q) (hhi : q ≤ 356) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_337 hp
  · exact exists_338 hp
  · exact exists_339 hp
  · exact exists_340 hp
  · exact exists_341 hp
  · exact exists_342 hp
  · exact exists_343 hp
  · exact exists_344 hp
  · exact exists_345 hp
  · exact exists_346 hp
  · exact exists_347 hp
  · exact exists_348 hp
  · exact exists_349 hp
  · exact exists_350 hp
  · exact exists_351 hp
  · exact exists_352 hp
  · exact exists_353 hp
  · exact exists_354 hp
  · exact exists_355 hp
  · exact exists_356 hp
private theorem exists_block_357_376 (q : ℕ) (hlo : 357 ≤ q) (hhi : q ≤ 376) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_357 hp
  · exact exists_358 hp
  · exact exists_359 hp
  · exact exists_360 hp
  · exact exists_361 hp
  · exact exists_362 hp
  · exact exists_363 hp
  · exact exists_364 hp
  · exact exists_365 hp
  · exact exists_366 hp
  · exact exists_367 hp
  · exact exists_368 hp
  · exact exists_369 hp
  · exact exists_370 hp
  · exact exists_371 hp
  · exact exists_372 hp
  · exact exists_373 hp
  · exact exists_374 hp
  · exact exists_375 hp
  · exact exists_376 hp
private theorem exists_block_377_396 (q : ℕ) (hlo : 377 ≤ q) (hhi : q ≤ 396) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_377 hp
  · exact exists_378 hp
  · exact exists_379 hp
  · exact exists_380 hp
  · exact exists_381 hp
  · exact exists_382 hp
  · exact exists_383 hp
  · exact exists_384 hp
  · exact exists_385 hp
  · exact exists_386 hp
  · exact exists_387 hp
  · exact exists_388 hp
  · exact exists_389 hp
  · exact exists_390 hp
  · exact exists_391 hp
  · exact exists_392 hp
  · exact exists_393 hp
  · exact exists_394 hp
  · exact exists_395 hp
  · exact exists_396 hp
private theorem exists_block_397_416 (q : ℕ) (hlo : 397 ≤ q) (hhi : q ≤ 416) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_397 hp
  · exact exists_398 hp
  · exact exists_399 hp
  · exact exists_400 hp
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
private theorem exists_block_417_436 (q : ℕ) (hlo : 417 ≤ q) (hhi : q ≤ 436) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
private theorem exists_block_437_456 (q : ℕ) (hlo : 437 ≤ q) (hhi : q ≤ 456) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
private theorem exists_block_457_476 (q : ℕ) (hlo : 457 ≤ q) (hhi : q ≤ 476) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
private theorem exists_block_477_496 (q : ℕ) (hlo : 477 ≤ q) (hhi : q ≤ 496) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
private theorem exists_block_497_516 (q : ℕ) (hlo : 497 ≤ q) (hhi : q ≤ 516) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
private theorem exists_block_517_536 (q : ℕ) (hlo : 517 ≤ q) (hhi : q ≤ 536) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
private theorem exists_block_537_556 (q : ℕ) (hlo : 537 ≤ q) (hhi : q ≤ 556) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp
  · exact exists_551 hp
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
private theorem exists_block_557_576 (q : ℕ) (hlo : 557 ≤ q) (hhi : q ≤ 576) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
  · exact exists_571 hp
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
private theorem exists_block_577_596 (q : ℕ) (hlo : 577 ≤ q) (hhi : q ≤ 596) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
  · exact exists_591 hp
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
private theorem exists_block_597_616 (q : ℕ) (hlo : 597 ≤ q) (hhi : q ≤ 616) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp
  · exact exists_601 hp
  · exact exists_602 hp
  · exact exists_603 hp
  · exact exists_604 hp
  · exact exists_605 hp
  · exact exists_606 hp
  · exact exists_607 hp
  · exact exists_608 hp
  · exact exists_609 hp
  · exact exists_610 hp
  · exact exists_611 hp
  · exact exists_612 hp
  · exact exists_613 hp
  · exact exists_614 hp
  · exact exists_615 hp
  · exact exists_616 hp
private theorem exists_block_617_636 (q : ℕ) (hlo : 617 ≤ q) (hhi : q ≤ 636) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_617 hp
  · exact exists_618 hp
  · exact exists_619 hp
  · exact exists_620 hp
  · exact exists_621 hp
  · exact exists_622 hp
  · exact exists_623 hp
  · exact exists_624 hp
  · exact exists_625 hp
  · exact exists_626 hp
  · exact exists_627 hp
  · exact exists_628 hp
  · exact exists_629 hp
  · exact exists_630 hp
  · exact exists_631 hp
  · exact exists_632 hp
  · exact exists_633 hp
  · exact exists_634 hp
  · exact exists_635 hp
  · exact exists_636 hp
private theorem exists_block_637_656 (q : ℕ) (hlo : 637 ≤ q) (hhi : q ≤ 656) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  interval_cases q
  · exact exists_637 hp
  · exact exists_638 hp
  · exact exists_639 hp
  · exact exists_640 hp
  · exact exists_641 hp
  · exact exists_642 hp
  · exact exists_643 hp
  · exact exists_644 hp
  · exact exists_645 hp
  · exact exists_646 hp
  · exact exists_647 hp
  · exact exists_648 hp
  · exact exists_649 hp
  · exact exists_650 hp
  · exact exists_651 hp
  · exact exists_652 hp
  · exact exists_653 hp
  · exact exists_654 hp
  · exact exists_655 hp
  · exact exists_656 hp

private theorem exists_of_range (q : ℕ) (hn : 256 < q) (hN : q ≤ 656) (hp : q.Prime) :
    ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2 := by
  rcases Nat.lt_or_ge q 277 with h277 | h277
  · exact exists_block_257_276 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h277) hp
  rcases Nat.lt_or_ge q 297 with h297 | h297
  · exact exists_block_277_296 q h277 (Nat.lt_succ_iff.mp h297) hp
  rcases Nat.lt_or_ge q 317 with h317 | h317
  · exact exists_block_297_316 q h297 (Nat.lt_succ_iff.mp h317) hp
  rcases Nat.lt_or_ge q 337 with h337 | h337
  · exact exists_block_317_336 q h317 (Nat.lt_succ_iff.mp h337) hp
  rcases Nat.lt_or_ge q 357 with h357 | h357
  · exact exists_block_337_356 q h337 (Nat.lt_succ_iff.mp h357) hp
  rcases Nat.lt_or_ge q 377 with h377 | h377
  · exact exists_block_357_376 q h357 (Nat.lt_succ_iff.mp h377) hp
  rcases Nat.lt_or_ge q 397 with h397 | h397
  · exact exists_block_377_396 q h377 (Nat.lt_succ_iff.mp h397) hp
  rcases Nat.lt_or_ge q 417 with h417 | h417
  · exact exists_block_397_416 q h397 (Nat.lt_succ_iff.mp h417) hp
  rcases Nat.lt_or_ge q 437 with h437 | h437
  · exact exists_block_417_436 q h417 (Nat.lt_succ_iff.mp h437) hp
  rcases Nat.lt_or_ge q 457 with h457 | h457
  · exact exists_block_437_456 q h437 (Nat.lt_succ_iff.mp h457) hp
  rcases Nat.lt_or_ge q 477 with h477 | h477
  · exact exists_block_457_476 q h457 (Nat.lt_succ_iff.mp h477) hp
  rcases Nat.lt_or_ge q 497 with h497 | h497
  · exact exists_block_477_496 q h477 (Nat.lt_succ_iff.mp h497) hp
  rcases Nat.lt_or_ge q 517 with h517 | h517
  · exact exists_block_497_516 q h497 (Nat.lt_succ_iff.mp h517) hp
  rcases Nat.lt_or_ge q 537 with h537 | h537
  · exact exists_block_517_536 q h517 (Nat.lt_succ_iff.mp h537) hp
  rcases Nat.lt_or_ge q 557 with h557 | h557
  · exact exists_block_537_556 q h537 (Nat.lt_succ_iff.mp h557) hp
  rcases Nat.lt_or_ge q 577 with h577 | h577
  · exact exists_block_557_576 q h557 (Nat.lt_succ_iff.mp h577) hp
  rcases Nat.lt_or_ge q 597 with h597 | h597
  · exact exists_block_577_596 q h577 (Nat.lt_succ_iff.mp h597) hp
  rcases Nat.lt_or_ge q 617 with h617 | h617
  · exact exists_block_597_616 q h597 (Nat.lt_succ_iff.mp h617) hp
  rcases Nat.lt_or_ge q 637 with h637 | h637
  · exact exists_block_617_636 q h617 (Nat.lt_succ_iff.mp h637) hp
  exact exists_block_637_656 q h637 hN hp

def H1 : Prop :=
  ∀ q : ℕ, 256 < q → q ≤ 656 → q.Prime → ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2

def H2 : Prop :=
  ∀ q : ℕ, 656 < q → q ≤ 100000000 → q.Prime → ∃ r : ℕ, 7 ≤ r ∧ r.Prime ∧ 3 ∣ r - 2 ∧ q ∣ r + 2 ∧ r < q ^ 2

theorem H1_holds : H1 := by
  intro q hq hQ hp
  exact exists_of_range q hq hQ hp

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2.H1 := by
  intro h1 h2 q hq hQ hp
  rcases Nat.lt_or_ge 656 q with h | h
  · exact h2 q h hQ hp
  · exact h1 q hq h hp

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R2_H1_R1
