import OMAReductions.R_oeis_a087243_R1_H2_R1_H2_R1
import Mathlib

/-
  Every k with 316 < k ≤ 466 satisfies the leftover claim of oeis-a087243.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (166 < k ≤ 316).
  The leftover is every k > 466.
-/

namespace OMA.R_oeis_a087243_R1_H2_R1_H2_R1_H2_R1

private theorem exists_317 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 317 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 318 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 319 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 320 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 321 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 322 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 323 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 324 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 325 + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 326 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 327 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 328 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 329 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 330 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 331 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 332 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 333 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 334 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 335 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 336 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 337 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 338 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 339 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 340 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 341 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 342 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 343 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 344 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 345 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 346 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 347 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 348 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 349 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 350 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 351 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 352 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 353 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 354 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 355 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 356 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 357 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 358 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 359 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 360 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 361 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 362 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 363 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 364 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 365 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 366 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 367 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 368 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 369 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 370 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 371 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 372 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 373 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 374 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 375 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 376 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 377 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 378 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 379 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 380 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 381 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 382 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 383 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 384 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 385 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 386 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 387 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 388 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 389 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 390 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 391 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 392 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 393 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 394 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 395 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 396 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 397 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 398 + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 399 + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 400 + 1) + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 401 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 402 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 403 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 404 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 405 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 406 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 407 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 408 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 409 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 410 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 411 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 412 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 413 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 414 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 415 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 416 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 417 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 418 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 419 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 420 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 421 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 422 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 423 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 424 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 425 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 426 + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 427 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 428 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 429 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 430 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 431 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 432 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 433 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 434 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 435 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 436 + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 437 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 438 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 439 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 440 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 441 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 442 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 443 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 444 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 445 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 446 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 447 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 448 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 449 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 450 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 451 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 452 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 453 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 454 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 455 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 456 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 457 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 458 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 459 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 460 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 461 + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 462 + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 463 + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 464 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 465 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + 466 + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_block_317_336 (k : ℕ) (hlo : 317 ≤ k) (hhi : k ≤ 336) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
private theorem exists_block_337_356 (k : ℕ) (hlo : 337 ≤ k) (hhi : k ≤ 356) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
private theorem exists_block_357_376 (k : ℕ) (hlo : 357 ≤ k) (hhi : k ≤ 376) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
private theorem exists_block_377_396 (k : ℕ) (hlo : 377 ≤ k) (hhi : k ≤ 396) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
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
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
private theorem exists_block_397_416 (k : ℕ) (hlo : 397 ≤ k) (hhi : k ≤ 416) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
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
private theorem exists_block_417_436 (k : ℕ) (hlo : 417 ≤ k) (hhi : k ≤ 436) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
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
private theorem exists_block_437_456 (k : ℕ) (hlo : 437 ≤ k) (hhi : k ≤ 456) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
private theorem exists_block_457_466 (k : ℕ) (hlo : 457 ≤ k) (hhi : k ≤ 466) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  interval_cases k
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466

private theorem exists_of_range (k : ℕ) (hn : 316 < k) (hN : k ≤ 466) :
    ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime := by
  rcases Nat.lt_or_ge k 337 with h337 | h337
  · exact exists_block_317_336 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h337)
  rcases Nat.lt_or_ge k 357 with h357 | h357
  · exact exists_block_337_356 k h337 (Nat.lt_succ_iff.mp h357)
  rcases Nat.lt_or_ge k 377 with h377 | h377
  · exact exists_block_357_376 k h357 (Nat.lt_succ_iff.mp h377)
  rcases Nat.lt_or_ge k 397 with h397 | h397
  · exact exists_block_377_396 k h377 (Nat.lt_succ_iff.mp h397)
  rcases Nat.lt_or_ge k 417 with h417 | h417
  · exact exists_block_397_416 k h397 (Nat.lt_succ_iff.mp h417)
  rcases Nat.lt_or_ge k 437 with h437 | h437
  · exact exists_block_417_436 k h417 (Nat.lt_succ_iff.mp h437)
  rcases Nat.lt_or_ge k 457 with h457 | h457
  · exact exists_block_437_456 k h437 (Nat.lt_succ_iff.mp h457)
  exact exists_block_457_466 k h457 hN

def H1 : Prop :=
  ∀ k : ℕ, 316 < k → k ≤ 466 → ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 466 < k → ¬ (6 * k + 5).Prime → ∃ a : ℕ, (6 * a + 5).Prime ∧ (6 * (a + k + 1) + 1).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hl hx0
  rcases Nat.lt_or_ge 466 k with h | h
  · exact h2 k h hx0
  · exact h1 k hl h

end OMA.R_oeis_a087243_R1_H2_R1_H2_R1_H2_R1
