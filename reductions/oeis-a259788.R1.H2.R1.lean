import OMAReductions.R_oeis_a259788_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has a safe prime strictly between n and 2n.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a259788_R1_H2_R1

open OMA.S_oeis_a259788

private theorem exists_301 : ∃ p : ℕ, 301 < p ∧ p < 2 * 301 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_302 : ∃ p : ℕ, 302 < p ∧ p < 2 * 302 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_303 : ∃ p : ℕ, 303 < p ∧ p < 2 * 303 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_304 : ∃ p : ℕ, 304 < p ∧ p < 2 * 304 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_305 : ∃ p : ℕ, 305 < p ∧ p < 2 * 305 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_306 : ∃ p : ℕ, 306 < p ∧ p < 2 * 306 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_307 : ∃ p : ℕ, 307 < p ∧ p < 2 * 307 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_308 : ∃ p : ℕ, 308 < p ∧ p < 2 * 308 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_309 : ∃ p : ℕ, 309 < p ∧ p < 2 * 309 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_310 : ∃ p : ℕ, 310 < p ∧ p < 2 * 310 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_311 : ∃ p : ℕ, 311 < p ∧ p < 2 * 311 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_312 : ∃ p : ℕ, 312 < p ∧ p < 2 * 312 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_313 : ∃ p : ℕ, 313 < p ∧ p < 2 * 313 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_314 : ∃ p : ℕ, 314 < p ∧ p < 2 * 314 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_315 : ∃ p : ℕ, 315 < p ∧ p < 2 * 315 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_316 : ∃ p : ℕ, 316 < p ∧ p < 2 * 316 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_317 : ∃ p : ℕ, 317 < p ∧ p < 2 * 317 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_318 : ∃ p : ℕ, 318 < p ∧ p < 2 * 318 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_319 : ∃ p : ℕ, 319 < p ∧ p < 2 * 319 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_320 : ∃ p : ℕ, 320 < p ∧ p < 2 * 320 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_321 : ∃ p : ℕ, 321 < p ∧ p < 2 * 321 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_322 : ∃ p : ℕ, 322 < p ∧ p < 2 * 322 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_323 : ∃ p : ℕ, 323 < p ∧ p < 2 * 323 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_324 : ∃ p : ℕ, 324 < p ∧ p < 2 * 324 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_325 : ∃ p : ℕ, 325 < p ∧ p < 2 * 325 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_326 : ∃ p : ℕ, 326 < p ∧ p < 2 * 326 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_327 : ∃ p : ℕ, 327 < p ∧ p < 2 * 327 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_328 : ∃ p : ℕ, 328 < p ∧ p < 2 * 328 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_329 : ∃ p : ℕ, 329 < p ∧ p < 2 * 329 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_330 : ∃ p : ℕ, 330 < p ∧ p < 2 * 330 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_331 : ∃ p : ℕ, 331 < p ∧ p < 2 * 331 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_332 : ∃ p : ℕ, 332 < p ∧ p < 2 * 332 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_333 : ∃ p : ℕ, 333 < p ∧ p < 2 * 333 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_334 : ∃ p : ℕ, 334 < p ∧ p < 2 * 334 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_335 : ∃ p : ℕ, 335 < p ∧ p < 2 * 335 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_336 : ∃ p : ℕ, 336 < p ∧ p < 2 * 336 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_337 : ∃ p : ℕ, 337 < p ∧ p < 2 * 337 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_338 : ∃ p : ℕ, 338 < p ∧ p < 2 * 338 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_339 : ∃ p : ℕ, 339 < p ∧ p < 2 * 339 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_340 : ∃ p : ℕ, 340 < p ∧ p < 2 * 340 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_341 : ∃ p : ℕ, 341 < p ∧ p < 2 * 341 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_342 : ∃ p : ℕ, 342 < p ∧ p < 2 * 342 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_343 : ∃ p : ℕ, 343 < p ∧ p < 2 * 343 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_344 : ∃ p : ℕ, 344 < p ∧ p < 2 * 344 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_345 : ∃ p : ℕ, 345 < p ∧ p < 2 * 345 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_346 : ∃ p : ℕ, 346 < p ∧ p < 2 * 346 ∧ IsSafePrime p :=
  ⟨347, by decide, by decide, 173, by norm_num, by decide, by norm_num⟩
private theorem exists_347 : ∃ p : ℕ, 347 < p ∧ p < 2 * 347 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_348 : ∃ p : ℕ, 348 < p ∧ p < 2 * 348 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_349 : ∃ p : ℕ, 349 < p ∧ p < 2 * 349 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_350 : ∃ p : ℕ, 350 < p ∧ p < 2 * 350 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_351 : ∃ p : ℕ, 351 < p ∧ p < 2 * 351 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_352 : ∃ p : ℕ, 352 < p ∧ p < 2 * 352 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_353 : ∃ p : ℕ, 353 < p ∧ p < 2 * 353 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_354 : ∃ p : ℕ, 354 < p ∧ p < 2 * 354 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_355 : ∃ p : ℕ, 355 < p ∧ p < 2 * 355 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_356 : ∃ p : ℕ, 356 < p ∧ p < 2 * 356 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_357 : ∃ p : ℕ, 357 < p ∧ p < 2 * 357 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_358 : ∃ p : ℕ, 358 < p ∧ p < 2 * 358 ∧ IsSafePrime p :=
  ⟨359, by decide, by decide, 179, by norm_num, by decide, by norm_num⟩
private theorem exists_359 : ∃ p : ℕ, 359 < p ∧ p < 2 * 359 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_360 : ∃ p : ℕ, 360 < p ∧ p < 2 * 360 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_361 : ∃ p : ℕ, 361 < p ∧ p < 2 * 361 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_362 : ∃ p : ℕ, 362 < p ∧ p < 2 * 362 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_363 : ∃ p : ℕ, 363 < p ∧ p < 2 * 363 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_364 : ∃ p : ℕ, 364 < p ∧ p < 2 * 364 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_365 : ∃ p : ℕ, 365 < p ∧ p < 2 * 365 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_366 : ∃ p : ℕ, 366 < p ∧ p < 2 * 366 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_367 : ∃ p : ℕ, 367 < p ∧ p < 2 * 367 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_368 : ∃ p : ℕ, 368 < p ∧ p < 2 * 368 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_369 : ∃ p : ℕ, 369 < p ∧ p < 2 * 369 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_370 : ∃ p : ℕ, 370 < p ∧ p < 2 * 370 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_371 : ∃ p : ℕ, 371 < p ∧ p < 2 * 371 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_372 : ∃ p : ℕ, 372 < p ∧ p < 2 * 372 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_373 : ∃ p : ℕ, 373 < p ∧ p < 2 * 373 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_374 : ∃ p : ℕ, 374 < p ∧ p < 2 * 374 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_375 : ∃ p : ℕ, 375 < p ∧ p < 2 * 375 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_376 : ∃ p : ℕ, 376 < p ∧ p < 2 * 376 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_377 : ∃ p : ℕ, 377 < p ∧ p < 2 * 377 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_378 : ∃ p : ℕ, 378 < p ∧ p < 2 * 378 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_379 : ∃ p : ℕ, 379 < p ∧ p < 2 * 379 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_380 : ∃ p : ℕ, 380 < p ∧ p < 2 * 380 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_381 : ∃ p : ℕ, 381 < p ∧ p < 2 * 381 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_382 : ∃ p : ℕ, 382 < p ∧ p < 2 * 382 ∧ IsSafePrime p :=
  ⟨383, by decide, by decide, 191, by norm_num, by decide, by norm_num⟩
private theorem exists_383 : ∃ p : ℕ, 383 < p ∧ p < 2 * 383 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_384 : ∃ p : ℕ, 384 < p ∧ p < 2 * 384 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_385 : ∃ p : ℕ, 385 < p ∧ p < 2 * 385 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_386 : ∃ p : ℕ, 386 < p ∧ p < 2 * 386 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_387 : ∃ p : ℕ, 387 < p ∧ p < 2 * 387 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_388 : ∃ p : ℕ, 388 < p ∧ p < 2 * 388 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_389 : ∃ p : ℕ, 389 < p ∧ p < 2 * 389 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_390 : ∃ p : ℕ, 390 < p ∧ p < 2 * 390 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_391 : ∃ p : ℕ, 391 < p ∧ p < 2 * 391 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_392 : ∃ p : ℕ, 392 < p ∧ p < 2 * 392 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_393 : ∃ p : ℕ, 393 < p ∧ p < 2 * 393 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_394 : ∃ p : ℕ, 394 < p ∧ p < 2 * 394 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_395 : ∃ p : ℕ, 395 < p ∧ p < 2 * 395 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_396 : ∃ p : ℕ, 396 < p ∧ p < 2 * 396 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_397 : ∃ p : ℕ, 397 < p ∧ p < 2 * 397 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_398 : ∃ p : ℕ, 398 < p ∧ p < 2 * 398 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_399 : ∃ p : ℕ, 399 < p ∧ p < 2 * 399 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_400 : ∃ p : ℕ, 400 < p ∧ p < 2 * 400 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_401 : ∃ p : ℕ, 401 < p ∧ p < 2 * 401 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, 402 < p ∧ p < 2 * 402 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, 403 < p ∧ p < 2 * 403 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, 404 < p ∧ p < 2 * 404 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, 405 < p ∧ p < 2 * 405 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, 406 < p ∧ p < 2 * 406 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, 407 < p ∧ p < 2 * 407 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, 408 < p ∧ p < 2 * 408 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, 409 < p ∧ p < 2 * 409 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, 410 < p ∧ p < 2 * 410 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, 411 < p ∧ p < 2 * 411 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, 412 < p ∧ p < 2 * 412 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, 413 < p ∧ p < 2 * 413 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, 414 < p ∧ p < 2 * 414 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, 415 < p ∧ p < 2 * 415 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, 416 < p ∧ p < 2 * 416 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, 417 < p ∧ p < 2 * 417 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, 418 < p ∧ p < 2 * 418 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, 419 < p ∧ p < 2 * 419 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, 420 < p ∧ p < 2 * 420 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, 421 < p ∧ p < 2 * 421 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, 422 < p ∧ p < 2 * 422 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, 423 < p ∧ p < 2 * 423 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, 424 < p ∧ p < 2 * 424 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, 425 < p ∧ p < 2 * 425 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, 426 < p ∧ p < 2 * 426 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, 427 < p ∧ p < 2 * 427 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, 428 < p ∧ p < 2 * 428 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, 429 < p ∧ p < 2 * 429 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, 430 < p ∧ p < 2 * 430 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, 431 < p ∧ p < 2 * 431 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, 432 < p ∧ p < 2 * 432 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, 433 < p ∧ p < 2 * 433 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, 434 < p ∧ p < 2 * 434 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, 435 < p ∧ p < 2 * 435 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, 436 < p ∧ p < 2 * 436 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, 437 < p ∧ p < 2 * 437 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, 438 < p ∧ p < 2 * 438 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, 439 < p ∧ p < 2 * 439 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, 440 < p ∧ p < 2 * 440 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, 441 < p ∧ p < 2 * 441 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, 442 < p ∧ p < 2 * 442 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, 443 < p ∧ p < 2 * 443 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, 444 < p ∧ p < 2 * 444 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, 445 < p ∧ p < 2 * 445 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, 446 < p ∧ p < 2 * 446 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, 447 < p ∧ p < 2 * 447 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, 448 < p ∧ p < 2 * 448 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, 449 < p ∧ p < 2 * 449 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_450 : ∃ p : ℕ, 450 < p ∧ p < 2 * 450 ∧ IsSafePrime p :=
  ⟨467, by decide, by decide, 233, by norm_num, by decide, by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 n h441 hN

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ IsSafePrime p

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a259788_R1.H2 := by
  intro h1 h2 n hn h24
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h24
  · exact h1 n hn h h24

end OMA.R_oeis_a259788_R1_H2_R1
