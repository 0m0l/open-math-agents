import OMAReductions.R_oeis_a071636_R1_H1_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 and n % 24 = 18 is p + q with p, q prime, p % 24 = 5, q % 24 = 13.
  The leftover is every such n > 450.
-/

namespace OMA.R_oeis_a071636_R1_H1_R1_H3_R1

private theorem exists_301 (hm : 301 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 301 :=
  absurd hm (by norm_num)
private theorem exists_302 (hm : 302 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 302 :=
  absurd hm (by norm_num)
private theorem exists_303 (hm : 303 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 303 :=
  absurd hm (by norm_num)
private theorem exists_304 (hm : 304 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 304 :=
  absurd hm (by norm_num)
private theorem exists_305 (hm : 305 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 305 :=
  absurd hm (by norm_num)
private theorem exists_306 (hm : 306 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 306 :=
  ⟨29, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hm : 307 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 307 :=
  absurd hm (by norm_num)
private theorem exists_308 (hm : 308 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 308 :=
  absurd hm (by norm_num)
private theorem exists_309 (hm : 309 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 309 :=
  absurd hm (by norm_num)
private theorem exists_310 (hm : 310 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 310 :=
  absurd hm (by norm_num)
private theorem exists_311 (hm : 311 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 311 :=
  absurd hm (by norm_num)
private theorem exists_312 (hm : 312 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 312 :=
  absurd hm (by norm_num)
private theorem exists_313 (hm : 313 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 313 :=
  absurd hm (by norm_num)
private theorem exists_314 (hm : 314 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 314 :=
  absurd hm (by norm_num)
private theorem exists_315 (hm : 315 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 315 :=
  absurd hm (by norm_num)
private theorem exists_316 (hm : 316 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 316 :=
  absurd hm (by norm_num)
private theorem exists_317 (hm : 317 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 317 :=
  absurd hm (by norm_num)
private theorem exists_318 (hm : 318 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 318 :=
  absurd hm (by norm_num)
private theorem exists_319 (hm : 319 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 319 :=
  absurd hm (by norm_num)
private theorem exists_320 (hm : 320 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 320 :=
  absurd hm (by norm_num)
private theorem exists_321 (hm : 321 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 321 :=
  absurd hm (by norm_num)
private theorem exists_322 (hm : 322 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 322 :=
  absurd hm (by norm_num)
private theorem exists_323 (hm : 323 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 323 :=
  absurd hm (by norm_num)
private theorem exists_324 (hm : 324 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 324 :=
  absurd hm (by norm_num)
private theorem exists_325 (hm : 325 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 325 :=
  absurd hm (by norm_num)
private theorem exists_326 (hm : 326 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 326 :=
  absurd hm (by norm_num)
private theorem exists_327 (hm : 327 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 327 :=
  absurd hm (by norm_num)
private theorem exists_328 (hm : 328 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 328 :=
  absurd hm (by norm_num)
private theorem exists_329 (hm : 329 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 329 :=
  absurd hm (by norm_num)
private theorem exists_330 (hm : 330 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 330 :=
  ⟨53, 277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hm : 331 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 331 :=
  absurd hm (by norm_num)
private theorem exists_332 (hm : 332 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 332 :=
  absurd hm (by norm_num)
private theorem exists_333 (hm : 333 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 333 :=
  absurd hm (by norm_num)
private theorem exists_334 (hm : 334 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 334 :=
  absurd hm (by norm_num)
private theorem exists_335 (hm : 335 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 335 :=
  absurd hm (by norm_num)
private theorem exists_336 (hm : 336 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 336 :=
  absurd hm (by norm_num)
private theorem exists_337 (hm : 337 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 337 :=
  absurd hm (by norm_num)
private theorem exists_338 (hm : 338 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 338 :=
  absurd hm (by norm_num)
private theorem exists_339 (hm : 339 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 339 :=
  absurd hm (by norm_num)
private theorem exists_340 (hm : 340 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 340 :=
  absurd hm (by norm_num)
private theorem exists_341 (hm : 341 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 341 :=
  absurd hm (by norm_num)
private theorem exists_342 (hm : 342 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 342 :=
  absurd hm (by norm_num)
private theorem exists_343 (hm : 343 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 343 :=
  absurd hm (by norm_num)
private theorem exists_344 (hm : 344 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 344 :=
  absurd hm (by norm_num)
private theorem exists_345 (hm : 345 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 345 :=
  absurd hm (by norm_num)
private theorem exists_346 (hm : 346 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 346 :=
  absurd hm (by norm_num)
private theorem exists_347 (hm : 347 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 347 :=
  absurd hm (by norm_num)
private theorem exists_348 (hm : 348 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 348 :=
  absurd hm (by norm_num)
private theorem exists_349 (hm : 349 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 349 :=
  absurd hm (by norm_num)
private theorem exists_350 (hm : 350 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 350 :=
  absurd hm (by norm_num)
private theorem exists_351 (hm : 351 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 351 :=
  absurd hm (by norm_num)
private theorem exists_352 (hm : 352 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 352 :=
  absurd hm (by norm_num)
private theorem exists_353 (hm : 353 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 353 :=
  absurd hm (by norm_num)
private theorem exists_354 (hm : 354 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 354 :=
  ⟨5, 349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hm : 355 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 355 :=
  absurd hm (by norm_num)
private theorem exists_356 (hm : 356 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 356 :=
  absurd hm (by norm_num)
private theorem exists_357 (hm : 357 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 357 :=
  absurd hm (by norm_num)
private theorem exists_358 (hm : 358 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 358 :=
  absurd hm (by norm_num)
private theorem exists_359 (hm : 359 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 359 :=
  absurd hm (by norm_num)
private theorem exists_360 (hm : 360 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 360 :=
  absurd hm (by norm_num)
private theorem exists_361 (hm : 361 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 361 :=
  absurd hm (by norm_num)
private theorem exists_362 (hm : 362 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 362 :=
  absurd hm (by norm_num)
private theorem exists_363 (hm : 363 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 363 :=
  absurd hm (by norm_num)
private theorem exists_364 (hm : 364 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 364 :=
  absurd hm (by norm_num)
private theorem exists_365 (hm : 365 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 365 :=
  absurd hm (by norm_num)
private theorem exists_366 (hm : 366 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 366 :=
  absurd hm (by norm_num)
private theorem exists_367 (hm : 367 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 367 :=
  absurd hm (by norm_num)
private theorem exists_368 (hm : 368 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 368 :=
  absurd hm (by norm_num)
private theorem exists_369 (hm : 369 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 369 :=
  absurd hm (by norm_num)
private theorem exists_370 (hm : 370 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 370 :=
  absurd hm (by norm_num)
private theorem exists_371 (hm : 371 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 371 :=
  absurd hm (by norm_num)
private theorem exists_372 (hm : 372 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 372 :=
  absurd hm (by norm_num)
private theorem exists_373 (hm : 373 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 373 :=
  absurd hm (by norm_num)
private theorem exists_374 (hm : 374 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 374 :=
  absurd hm (by norm_num)
private theorem exists_375 (hm : 375 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 375 :=
  absurd hm (by norm_num)
private theorem exists_376 (hm : 376 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 376 :=
  absurd hm (by norm_num)
private theorem exists_377 (hm : 377 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 377 :=
  absurd hm (by norm_num)
private theorem exists_378 (hm : 378 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 378 :=
  ⟨5, 373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hm : 379 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 379 :=
  absurd hm (by norm_num)
private theorem exists_380 (hm : 380 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 380 :=
  absurd hm (by norm_num)
private theorem exists_381 (hm : 381 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 381 :=
  absurd hm (by norm_num)
private theorem exists_382 (hm : 382 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 382 :=
  absurd hm (by norm_num)
private theorem exists_383 (hm : 383 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 383 :=
  absurd hm (by norm_num)
private theorem exists_384 (hm : 384 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 384 :=
  absurd hm (by norm_num)
private theorem exists_385 (hm : 385 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 385 :=
  absurd hm (by norm_num)
private theorem exists_386 (hm : 386 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 386 :=
  absurd hm (by norm_num)
private theorem exists_387 (hm : 387 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 387 :=
  absurd hm (by norm_num)
private theorem exists_388 (hm : 388 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 388 :=
  absurd hm (by norm_num)
private theorem exists_389 (hm : 389 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 389 :=
  absurd hm (by norm_num)
private theorem exists_390 (hm : 390 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 390 :=
  absurd hm (by norm_num)
private theorem exists_391 (hm : 391 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 391 :=
  absurd hm (by norm_num)
private theorem exists_392 (hm : 392 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 392 :=
  absurd hm (by norm_num)
private theorem exists_393 (hm : 393 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 393 :=
  absurd hm (by norm_num)
private theorem exists_394 (hm : 394 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 394 :=
  absurd hm (by norm_num)
private theorem exists_395 (hm : 395 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 395 :=
  absurd hm (by norm_num)
private theorem exists_396 (hm : 396 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 396 :=
  absurd hm (by norm_num)
private theorem exists_397 (hm : 397 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 397 :=
  absurd hm (by norm_num)
private theorem exists_398 (hm : 398 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 398 :=
  absurd hm (by norm_num)
private theorem exists_399 (hm : 399 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 399 :=
  absurd hm (by norm_num)
private theorem exists_400 (hm : 400 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 400 :=
  absurd hm (by norm_num)
private theorem exists_401 (hm : 401 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 401 :=
  absurd hm (by norm_num)
private theorem exists_402 (hm : 402 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 402 :=
  ⟨5, 397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hm : 403 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 403 :=
  absurd hm (by norm_num)
private theorem exists_404 (hm : 404 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 404 :=
  absurd hm (by norm_num)
private theorem exists_405 (hm : 405 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 405 :=
  absurd hm (by norm_num)
private theorem exists_406 (hm : 406 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 406 :=
  absurd hm (by norm_num)
private theorem exists_407 (hm : 407 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 407 :=
  absurd hm (by norm_num)
private theorem exists_408 (hm : 408 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 408 :=
  absurd hm (by norm_num)
private theorem exists_409 (hm : 409 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 409 :=
  absurd hm (by norm_num)
private theorem exists_410 (hm : 410 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 410 :=
  absurd hm (by norm_num)
private theorem exists_411 (hm : 411 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 411 :=
  absurd hm (by norm_num)
private theorem exists_412 (hm : 412 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 412 :=
  absurd hm (by norm_num)
private theorem exists_413 (hm : 413 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 413 :=
  absurd hm (by norm_num)
private theorem exists_414 (hm : 414 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 414 :=
  absurd hm (by norm_num)
private theorem exists_415 (hm : 415 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 415 :=
  absurd hm (by norm_num)
private theorem exists_416 (hm : 416 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 416 :=
  absurd hm (by norm_num)
private theorem exists_417 (hm : 417 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 417 :=
  absurd hm (by norm_num)
private theorem exists_418 (hm : 418 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 418 :=
  absurd hm (by norm_num)
private theorem exists_419 (hm : 419 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 419 :=
  absurd hm (by norm_num)
private theorem exists_420 (hm : 420 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 420 :=
  absurd hm (by norm_num)
private theorem exists_421 (hm : 421 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 421 :=
  absurd hm (by norm_num)
private theorem exists_422 (hm : 422 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 422 :=
  absurd hm (by norm_num)
private theorem exists_423 (hm : 423 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 423 :=
  absurd hm (by norm_num)
private theorem exists_424 (hm : 424 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 424 :=
  absurd hm (by norm_num)
private theorem exists_425 (hm : 425 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 425 :=
  absurd hm (by norm_num)
private theorem exists_426 (hm : 426 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 426 :=
  ⟨5, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hm : 427 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 427 :=
  absurd hm (by norm_num)
private theorem exists_428 (hm : 428 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 428 :=
  absurd hm (by norm_num)
private theorem exists_429 (hm : 429 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 429 :=
  absurd hm (by norm_num)
private theorem exists_430 (hm : 430 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 430 :=
  absurd hm (by norm_num)
private theorem exists_431 (hm : 431 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 431 :=
  absurd hm (by norm_num)
private theorem exists_432 (hm : 432 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 432 :=
  absurd hm (by norm_num)
private theorem exists_433 (hm : 433 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 433 :=
  absurd hm (by norm_num)
private theorem exists_434 (hm : 434 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 434 :=
  absurd hm (by norm_num)
private theorem exists_435 (hm : 435 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 435 :=
  absurd hm (by norm_num)
private theorem exists_436 (hm : 436 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 436 :=
  absurd hm (by norm_num)
private theorem exists_437 (hm : 437 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 437 :=
  absurd hm (by norm_num)
private theorem exists_438 (hm : 438 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 438 :=
  absurd hm (by norm_num)
private theorem exists_439 (hm : 439 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 439 :=
  absurd hm (by norm_num)
private theorem exists_440 (hm : 440 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 440 :=
  absurd hm (by norm_num)
private theorem exists_441 (hm : 441 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 441 :=
  absurd hm (by norm_num)
private theorem exists_442 (hm : 442 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 442 :=
  absurd hm (by norm_num)
private theorem exists_443 (hm : 443 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 443 :=
  absurd hm (by norm_num)
private theorem exists_444 (hm : 444 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 444 :=
  absurd hm (by norm_num)
private theorem exists_445 (hm : 445 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 445 :=
  absurd hm (by norm_num)
private theorem exists_446 (hm : 446 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 446 :=
  absurd hm (by norm_num)
private theorem exists_447 (hm : 447 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 447 :=
  absurd hm (by norm_num)
private theorem exists_448 (hm : 448 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 448 :=
  absurd hm (by norm_num)
private theorem exists_449 (hm : 449 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 449 :=
  absurd hm (by norm_num)
private theorem exists_450 (hm : 450 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 450 :=
  ⟨29, 421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_301 hm
  · exact exists_302 hm
  · exact exists_303 hm
  · exact exists_304 hm
  · exact exists_305 hm
  · exact exists_306 hm
  · exact exists_307 hm
  · exact exists_308 hm
  · exact exists_309 hm
  · exact exists_310 hm
  · exact exists_311 hm
  · exact exists_312 hm
  · exact exists_313 hm
  · exact exists_314 hm
  · exact exists_315 hm
  · exact exists_316 hm
  · exact exists_317 hm
  · exact exists_318 hm
  · exact exists_319 hm
  · exact exists_320 hm
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_321 hm
  · exact exists_322 hm
  · exact exists_323 hm
  · exact exists_324 hm
  · exact exists_325 hm
  · exact exists_326 hm
  · exact exists_327 hm
  · exact exists_328 hm
  · exact exists_329 hm
  · exact exists_330 hm
  · exact exists_331 hm
  · exact exists_332 hm
  · exact exists_333 hm
  · exact exists_334 hm
  · exact exists_335 hm
  · exact exists_336 hm
  · exact exists_337 hm
  · exact exists_338 hm
  · exact exists_339 hm
  · exact exists_340 hm
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_341 hm
  · exact exists_342 hm
  · exact exists_343 hm
  · exact exists_344 hm
  · exact exists_345 hm
  · exact exists_346 hm
  · exact exists_347 hm
  · exact exists_348 hm
  · exact exists_349 hm
  · exact exists_350 hm
  · exact exists_351 hm
  · exact exists_352 hm
  · exact exists_353 hm
  · exact exists_354 hm
  · exact exists_355 hm
  · exact exists_356 hm
  · exact exists_357 hm
  · exact exists_358 hm
  · exact exists_359 hm
  · exact exists_360 hm
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_361 hm
  · exact exists_362 hm
  · exact exists_363 hm
  · exact exists_364 hm
  · exact exists_365 hm
  · exact exists_366 hm
  · exact exists_367 hm
  · exact exists_368 hm
  · exact exists_369 hm
  · exact exists_370 hm
  · exact exists_371 hm
  · exact exists_372 hm
  · exact exists_373 hm
  · exact exists_374 hm
  · exact exists_375 hm
  · exact exists_376 hm
  · exact exists_377 hm
  · exact exists_378 hm
  · exact exists_379 hm
  · exact exists_380 hm
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_381 hm
  · exact exists_382 hm
  · exact exists_383 hm
  · exact exists_384 hm
  · exact exists_385 hm
  · exact exists_386 hm
  · exact exists_387 hm
  · exact exists_388 hm
  · exact exists_389 hm
  · exact exists_390 hm
  · exact exists_391 hm
  · exact exists_392 hm
  · exact exists_393 hm
  · exact exists_394 hm
  · exact exists_395 hm
  · exact exists_396 hm
  · exact exists_397 hm
  · exact exists_398 hm
  · exact exists_399 hm
  · exact exists_400 hm
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_401 hm
  · exact exists_402 hm
  · exact exists_403 hm
  · exact exists_404 hm
  · exact exists_405 hm
  · exact exists_406 hm
  · exact exists_407 hm
  · exact exists_408 hm
  · exact exists_409 hm
  · exact exists_410 hm
  · exact exists_411 hm
  · exact exists_412 hm
  · exact exists_413 hm
  · exact exists_414 hm
  · exact exists_415 hm
  · exact exists_416 hm
  · exact exists_417 hm
  · exact exists_418 hm
  · exact exists_419 hm
  · exact exists_420 hm
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_421 hm
  · exact exists_422 hm
  · exact exists_423 hm
  · exact exists_424 hm
  · exact exists_425 hm
  · exact exists_426 hm
  · exact exists_427 hm
  · exact exists_428 hm
  · exact exists_429 hm
  · exact exists_430 hm
  · exact exists_431 hm
  · exact exists_432 hm
  · exact exists_433 hm
  · exact exists_434 hm
  · exact exists_435 hm
  · exact exists_436 hm
  · exact exists_437 hm
  · exact exists_438 hm
  · exact exists_439 hm
  · exact exists_440 hm
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_441 hm
  · exact exists_442 hm
  · exact exists_443 hm
  · exact exists_444 hm
  · exact exists_445 hm
  · exact exists_446 hm
  · exact exists_447 hm
  · exact exists_448 hm
  · exact exists_449 hm
  · exact exists_450 hm

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hm
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) hm
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) hm
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) hm
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) hm
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) hm
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hm
  exact exists_block_441_450 n h441 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → n % 24 = 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n % 24 = 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H1_R1.H3 := by
  intro h1 h2 n hn hm
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hm
  · exact h1 n hn h hm

end OMA.R_oeis_a071636_R1_H1_R1_H3_R1
