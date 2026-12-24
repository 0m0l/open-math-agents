import OMAReductions.R_oeis_a232109_R1_H2_R1
import Mathlib

/-
  Every m with 334 ≤ m ≤ 483 satisfies A232109 H1.
  The leftover is every m > 483.
-/

namespace OMA.R_oeis_a232109_R1_H2_R1_H1_R1

private theorem exists_334 (_ : ¬ (3 * 334 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 334 ∧ (6 * k + 5).Prime ∧ (3 * 334 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (_ : ¬ (3 * 335 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 335 ∧ (6 * k + 5).Prime ∧ (3 * 335 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hnp : ¬ (3 * 336 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 336 ∧ (6 * k + 5).Prime ∧ (3 * 336 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_337 (_ : ¬ (3 * 337 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 337 ∧ (6 * k + 5).Prime ∧ (3 * 337 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (_ : ¬ (3 * 338 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 338 ∧ (6 * k + 5).Prime ∧ (3 * 338 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (_ : ¬ (3 * 339 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 339 ∧ (6 * k + 5).Prime ∧ (3 * 339 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hnp : ¬ (3 * 340 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 340 ∧ (6 * k + 5).Prime ∧ (3 * 340 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_341 (_ : ¬ (3 * 341 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 341 ∧ (6 * k + 5).Prime ∧ (3 * 341 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (_ : ¬ (3 * 342 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 342 ∧ (6 * k + 5).Prime ∧ (3 * 342 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (_ : ¬ (3 * 343 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 343 ∧ (6 * k + 5).Prime ∧ (3 * 343 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hnp : ¬ (3 * 344 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 344 ∧ (6 * k + 5).Prime ∧ (3 * 344 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_345 (_ : ¬ (3 * 345 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 345 ∧ (6 * k + 5).Prime ∧ (3 * 345 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hnp : ¬ (3 * 346 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 346 ∧ (6 * k + 5).Prime ∧ (3 * 346 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_347 (_ : ¬ (3 * 347 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 347 ∧ (6 * k + 5).Prime ∧ (3 * 347 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (_ : ¬ (3 * 348 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 348 ∧ (6 * k + 5).Prime ∧ (3 * 348 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (_ : ¬ (3 * 349 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 349 ∧ (6 * k + 5).Prime ∧ (3 * 349 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hnp : ¬ (3 * 350 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 350 ∧ (6 * k + 5).Prime ∧ (3 * 350 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_351 (_ : ¬ (3 * 351 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 351 ∧ (6 * k + 5).Prime ∧ (3 * 351 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (_ : ¬ (3 * 352 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 352 ∧ (6 * k + 5).Prime ∧ (3 * 352 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (_ : ¬ (3 * 353 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 353 ∧ (6 * k + 5).Prime ∧ (3 * 353 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hnp : ¬ (3 * 354 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 354 ∧ (6 * k + 5).Prime ∧ (3 * 354 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_355 (_ : ¬ (3 * 355 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 355 ∧ (6 * k + 5).Prime ∧ (3 * 355 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hnp : ¬ (3 * 356 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 356 ∧ (6 * k + 5).Prime ∧ (3 * 356 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_357 (_ : ¬ (3 * 357 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 357 ∧ (6 * k + 5).Prime ∧ (3 * 357 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (_ : ¬ (3 * 358 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 358 ∧ (6 * k + 5).Prime ∧ (3 * 358 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (_ : ¬ (3 * 359 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 359 ∧ (6 * k + 5).Prime ∧ (3 * 359 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (_ : ¬ (3 * 360 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 360 ∧ (6 * k + 5).Prime ∧ (3 * 360 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (_ : ¬ (3 * 361 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 361 ∧ (6 * k + 5).Prime ∧ (3 * 361 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hnp : ¬ (3 * 362 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 362 ∧ (6 * k + 5).Prime ∧ (3 * 362 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_363 (_ : ¬ (3 * 363 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 363 ∧ (6 * k + 5).Prime ∧ (3 * 363 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hnp : ¬ (3 * 364 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 364 ∧ (6 * k + 5).Prime ∧ (3 * 364 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_365 (_ : ¬ (3 * 365 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 365 ∧ (6 * k + 5).Prime ∧ (3 * 365 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (_ : ¬ (3 * 366 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 366 ∧ (6 * k + 5).Prime ∧ (3 * 366 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (_ : ¬ (3 * 367 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 367 ∧ (6 * k + 5).Prime ∧ (3 * 367 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (_ : ¬ (3 * 368 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 368 ∧ (6 * k + 5).Prime ∧ (3 * 368 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (_ : ¬ (3 * 369 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 369 ∧ (6 * k + 5).Prime ∧ (3 * 369 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (_ : ¬ (3 * 370 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 370 ∧ (6 * k + 5).Prime ∧ (3 * 370 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (_ : ¬ (3 * 371 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 371 ∧ (6 * k + 5).Prime ∧ (3 * 371 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hnp : ¬ (3 * 372 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 372 ∧ (6 * k + 5).Prime ∧ (3 * 372 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_373 (_ : ¬ (3 * 373 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 373 ∧ (6 * k + 5).Prime ∧ (3 * 373 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hnp : ¬ (3 * 374 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 374 ∧ (6 * k + 5).Prime ∧ (3 * 374 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_375 (_ : ¬ (3 * 375 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 375 ∧ (6 * k + 5).Prime ∧ (3 * 375 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hnp : ¬ (3 * 376 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 376 ∧ (6 * k + 5).Prime ∧ (3 * 376 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_377 (_ : ¬ (3 * 377 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 377 ∧ (6 * k + 5).Prime ∧ (3 * 377 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (_ : ¬ (3 * 378 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 378 ∧ (6 * k + 5).Prime ∧ (3 * 378 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (_ : ¬ (3 * 379 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 379 ∧ (6 * k + 5).Prime ∧ (3 * 379 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (_ : ¬ (3 * 380 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 380 ∧ (6 * k + 5).Prime ∧ (3 * 380 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (_ : ¬ (3 * 381 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 381 ∧ (6 * k + 5).Prime ∧ (3 * 381 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (_ : ¬ (3 * 382 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 382 ∧ (6 * k + 5).Prime ∧ (3 * 382 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (_ : ¬ (3 * 383 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 383 ∧ (6 * k + 5).Prime ∧ (3 * 383 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hnp : ¬ (3 * 384 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 384 ∧ (6 * k + 5).Prime ∧ (3 * 384 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_385 (_ : ¬ (3 * 385 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 385 ∧ (6 * k + 5).Prime ∧ (3 * 385 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (_ : ¬ (3 * 386 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 386 ∧ (6 * k + 5).Prime ∧ (3 * 386 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (_ : ¬ (3 * 387 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 387 ∧ (6 * k + 5).Prime ∧ (3 * 387 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (_ : ¬ (3 * 388 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 388 ∧ (6 * k + 5).Prime ∧ (3 * 388 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (_ : ¬ (3 * 389 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 389 ∧ (6 * k + 5).Prime ∧ (3 * 389 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hnp : ¬ (3 * 390 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 390 ∧ (6 * k + 5).Prime ∧ (3 * 390 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_391 (_ : ¬ (3 * 391 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 391 ∧ (6 * k + 5).Prime ∧ (3 * 391 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (_ : ¬ (3 * 392 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 392 ∧ (6 * k + 5).Prime ∧ (3 * 392 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (_ : ¬ (3 * 393 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 393 ∧ (6 * k + 5).Prime ∧ (3 * 393 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (_ : ¬ (3 * 394 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 394 ∧ (6 * k + 5).Prime ∧ (3 * 394 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (_ : ¬ (3 * 395 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 395 ∧ (6 * k + 5).Prime ∧ (3 * 395 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (_ : ¬ (3 * 396 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 396 ∧ (6 * k + 5).Prime ∧ (3 * 396 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (_ : ¬ (3 * 397 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 397 ∧ (6 * k + 5).Prime ∧ (3 * 397 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (_ : ¬ (3 * 398 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 398 ∧ (6 * k + 5).Prime ∧ (3 * 398 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (_ : ¬ (3 * 399 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 399 ∧ (6 * k + 5).Prime ∧ (3 * 399 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hnp : ¬ (3 * 400 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 400 ∧ (6 * k + 5).Prime ∧ (3 * 400 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_401 (_ : ¬ (3 * 401 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 401 ∧ (6 * k + 5).Prime ∧ (3 * 401 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (_ : ¬ (3 * 402 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 402 ∧ (6 * k + 5).Prime ∧ (3 * 402 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (_ : ¬ (3 * 403 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 403 ∧ (6 * k + 5).Prime ∧ (3 * 403 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hnp : ¬ (3 * 404 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 404 ∧ (6 * k + 5).Prime ∧ (3 * 404 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_405 (_ : ¬ (3 * 405 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 405 ∧ (6 * k + 5).Prime ∧ (3 * 405 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (_ : ¬ (3 * 406 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 406 ∧ (6 * k + 5).Prime ∧ (3 * 406 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (_ : ¬ (3 * 407 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 407 ∧ (6 * k + 5).Prime ∧ (3 * 407 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (_ : ¬ (3 * 408 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 408 ∧ (6 * k + 5).Prime ∧ (3 * 408 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (_ : ¬ (3 * 409 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 409 ∧ (6 * k + 5).Prime ∧ (3 * 409 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hnp : ¬ (3 * 410 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 410 ∧ (6 * k + 5).Prime ∧ (3 * 410 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_411 (_ : ¬ (3 * 411 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 411 ∧ (6 * k + 5).Prime ∧ (3 * 411 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (hnp : ¬ (3 * 412 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 412 ∧ (6 * k + 5).Prime ∧ (3 * 412 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_413 (_ : ¬ (3 * 413 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 413 ∧ (6 * k + 5).Prime ∧ (3 * 413 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (_ : ¬ (3 * 414 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 414 ∧ (6 * k + 5).Prime ∧ (3 * 414 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (_ : ¬ (3 * 415 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 415 ∧ (6 * k + 5).Prime ∧ (3 * 415 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (hnp : ¬ (3 * 416 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 416 ∧ (6 * k + 5).Prime ∧ (3 * 416 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_417 (_ : ¬ (3 * 417 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 417 ∧ (6 * k + 5).Prime ∧ (3 * 417 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (_ : ¬ (3 * 418 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 418 ∧ (6 * k + 5).Prime ∧ (3 * 418 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (_ : ¬ (3 * 419 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 419 ∧ (6 * k + 5).Prime ∧ (3 * 419 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (_ : ¬ (3 * 420 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 420 ∧ (6 * k + 5).Prime ∧ (3 * 420 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (_ : ¬ (3 * 421 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 421 ∧ (6 * k + 5).Prime ∧ (3 * 421 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (_ : ¬ (3 * 422 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 422 ∧ (6 * k + 5).Prime ∧ (3 * 422 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (_ : ¬ (3 * 423 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 423 ∧ (6 * k + 5).Prime ∧ (3 * 423 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (_ : ¬ (3 * 424 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 424 ∧ (6 * k + 5).Prime ∧ (3 * 424 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (_ : ¬ (3 * 425 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 425 ∧ (6 * k + 5).Prime ∧ (3 * 425 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hnp : ¬ (3 * 426 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 426 ∧ (6 * k + 5).Prime ∧ (3 * 426 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_427 (_ : ¬ (3 * 427 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 427 ∧ (6 * k + 5).Prime ∧ (3 * 427 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (_ : ¬ (3 * 428 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 428 ∧ (6 * k + 5).Prime ∧ (3 * 428 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (_ : ¬ (3 * 429 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 429 ∧ (6 * k + 5).Prime ∧ (3 * 429 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hnp : ¬ (3 * 430 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 430 ∧ (6 * k + 5).Prime ∧ (3 * 430 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_431 (_ : ¬ (3 * 431 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 431 ∧ (6 * k + 5).Prime ∧ (3 * 431 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hnp : ¬ (3 * 432 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 432 ∧ (6 * k + 5).Prime ∧ (3 * 432 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_433 (_ : ¬ (3 * 433 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 433 ∧ (6 * k + 5).Prime ∧ (3 * 433 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hnp : ¬ (3 * 434 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 434 ∧ (6 * k + 5).Prime ∧ (3 * 434 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_435 (_ : ¬ (3 * 435 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 435 ∧ (6 * k + 5).Prime ∧ (3 * 435 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (_ : ¬ (3 * 436 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 436 ∧ (6 * k + 5).Prime ∧ (3 * 436 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (_ : ¬ (3 * 437 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 437 ∧ (6 * k + 5).Prime ∧ (3 * 437 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (_ : ¬ (3 * 438 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 438 ∧ (6 * k + 5).Prime ∧ (3 * 438 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (_ : ¬ (3 * 439 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 439 ∧ (6 * k + 5).Prime ∧ (3 * 439 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hnp : ¬ (3 * 440 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 440 ∧ (6 * k + 5).Prime ∧ (3 * 440 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_441 (_ : ¬ (3 * 441 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 441 ∧ (6 * k + 5).Prime ∧ (3 * 441 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hnp : ¬ (3 * 442 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 442 ∧ (6 * k + 5).Prime ∧ (3 * 442 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_443 (_ : ¬ (3 * 443 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 443 ∧ (6 * k + 5).Prime ∧ (3 * 443 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (_ : ¬ (3 * 444 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 444 ∧ (6 * k + 5).Prime ∧ (3 * 444 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (_ : ¬ (3 * 445 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 445 ∧ (6 * k + 5).Prime ∧ (3 * 445 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (_ : ¬ (3 * 446 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 446 ∧ (6 * k + 5).Prime ∧ (3 * 446 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (_ : ¬ (3 * 447 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 447 ∧ (6 * k + 5).Prime ∧ (3 * 447 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (_ : ¬ (3 * 448 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 448 ∧ (6 * k + 5).Prime ∧ (3 * 448 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (_ : ¬ (3 * 449 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 449 ∧ (6 * k + 5).Prime ∧ (3 * 449 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (_ : ¬ (3 * 450 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 450 ∧ (6 * k + 5).Prime ∧ (3 * 450 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (_ : ¬ (3 * 451 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 451 ∧ (6 * k + 5).Prime ∧ (3 * 451 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (_ : ¬ (3 * 452 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 452 ∧ (6 * k + 5).Prime ∧ (3 * 452 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (_ : ¬ (3 * 453 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 453 ∧ (6 * k + 5).Prime ∧ (3 * 453 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (_ : ¬ (3 * 454 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 454 ∧ (6 * k + 5).Prime ∧ (3 * 454 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (_ : ¬ (3 * 455 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 455 ∧ (6 * k + 5).Prime ∧ (3 * 455 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (_ : ¬ (3 * 456 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 456 ∧ (6 * k + 5).Prime ∧ (3 * 456 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (_ : ¬ (3 * 457 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 457 ∧ (6 * k + 5).Prime ∧ (3 * 457 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (_ : ¬ (3 * 458 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 458 ∧ (6 * k + 5).Prime ∧ (3 * 458 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (_ : ¬ (3 * 459 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 459 ∧ (6 * k + 5).Prime ∧ (3 * 459 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hnp : ¬ (3 * 460 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 460 ∧ (6 * k + 5).Prime ∧ (3 * 460 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_461 (_ : ¬ (3 * 461 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 461 ∧ (6 * k + 5).Prime ∧ (3 * 461 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (_ : ¬ (3 * 462 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 462 ∧ (6 * k + 5).Prime ∧ (3 * 462 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (_ : ¬ (3 * 463 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 463 ∧ (6 * k + 5).Prime ∧ (3 * 463 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (_ : ¬ (3 * 464 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 464 ∧ (6 * k + 5).Prime ∧ (3 * 464 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (_ : ¬ (3 * 465 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 465 ∧ (6 * k + 5).Prime ∧ (3 * 465 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hnp : ¬ (3 * 466 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 466 ∧ (6 * k + 5).Prime ∧ (3 * 466 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_467 (_ : ¬ (3 * 467 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 467 ∧ (6 * k + 5).Prime ∧ (3 * 467 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (_ : ¬ (3 * 468 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 468 ∧ (6 * k + 5).Prime ∧ (3 * 468 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (_ : ¬ (3 * 469 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 469 ∧ (6 * k + 5).Prime ∧ (3 * 469 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (_ : ¬ (3 * 470 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 470 ∧ (6 * k + 5).Prime ∧ (3 * 470 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (_ : ¬ (3 * 471 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 471 ∧ (6 * k + 5).Prime ∧ (3 * 471 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (_ : ¬ (3 * 472 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 472 ∧ (6 * k + 5).Prime ∧ (3 * 472 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (_ : ¬ (3 * 473 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 473 ∧ (6 * k + 5).Prime ∧ (3 * 473 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hnp : ¬ (3 * 474 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 474 ∧ (6 * k + 5).Prime ∧ (3 * 474 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_475 (_ : ¬ (3 * 475 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 475 ∧ (6 * k + 5).Prime ∧ (3 * 475 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hnp : ¬ (3 * 476 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 476 ∧ (6 * k + 5).Prime ∧ (3 * 476 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_477 (_ : ¬ (3 * 477 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 477 ∧ (6 * k + 5).Prime ∧ (3 * 477 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (_ : ¬ (3 * 478 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 478 ∧ (6 * k + 5).Prime ∧ (3 * 478 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (_ : ¬ (3 * 479 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 479 ∧ (6 * k + 5).Prime ∧ (3 * 479 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (_ : ¬ (3 * 480 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 480 ∧ (6 * k + 5).Prime ∧ (3 * 480 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (_ : ¬ (3 * 481 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 481 ∧ (6 * k + 5).Prime ∧ (3 * 481 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hnp : ¬ (3 * 482 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 482 ∧ (6 * k + 5).Prime ∧ (3 * 482 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  absurd (by norm_num) hnp
private theorem exists_483 (_ : ¬ (3 * 483 + 1).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 483 ∧ (6 * k + 5).Prime ∧ (3 * 483 + (9 * (k * (k + 1) / 2) + 1)).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_334_353 (m : ℕ) (hlo : 334 ≤ m) (hhi : m ≤ 353) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_334 hnp
  · exact exists_335 hnp
  · exact exists_336 hnp
  · exact exists_337 hnp
  · exact exists_338 hnp
  · exact exists_339 hnp
  · exact exists_340 hnp
  · exact exists_341 hnp
  · exact exists_342 hnp
  · exact exists_343 hnp
  · exact exists_344 hnp
  · exact exists_345 hnp
  · exact exists_346 hnp
  · exact exists_347 hnp
  · exact exists_348 hnp
  · exact exists_349 hnp
  · exact exists_350 hnp
  · exact exists_351 hnp
  · exact exists_352 hnp
  · exact exists_353 hnp
private theorem exists_block_354_373 (m : ℕ) (hlo : 354 ≤ m) (hhi : m ≤ 373) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_354 hnp
  · exact exists_355 hnp
  · exact exists_356 hnp
  · exact exists_357 hnp
  · exact exists_358 hnp
  · exact exists_359 hnp
  · exact exists_360 hnp
  · exact exists_361 hnp
  · exact exists_362 hnp
  · exact exists_363 hnp
  · exact exists_364 hnp
  · exact exists_365 hnp
  · exact exists_366 hnp
  · exact exists_367 hnp
  · exact exists_368 hnp
  · exact exists_369 hnp
  · exact exists_370 hnp
  · exact exists_371 hnp
  · exact exists_372 hnp
  · exact exists_373 hnp
private theorem exists_block_374_393 (m : ℕ) (hlo : 374 ≤ m) (hhi : m ≤ 393) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_374 hnp
  · exact exists_375 hnp
  · exact exists_376 hnp
  · exact exists_377 hnp
  · exact exists_378 hnp
  · exact exists_379 hnp
  · exact exists_380 hnp
  · exact exists_381 hnp
  · exact exists_382 hnp
  · exact exists_383 hnp
  · exact exists_384 hnp
  · exact exists_385 hnp
  · exact exists_386 hnp
  · exact exists_387 hnp
  · exact exists_388 hnp
  · exact exists_389 hnp
  · exact exists_390 hnp
  · exact exists_391 hnp
  · exact exists_392 hnp
  · exact exists_393 hnp
private theorem exists_block_394_413 (m : ℕ) (hlo : 394 ≤ m) (hhi : m ≤ 413) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_394 hnp
  · exact exists_395 hnp
  · exact exists_396 hnp
  · exact exists_397 hnp
  · exact exists_398 hnp
  · exact exists_399 hnp
  · exact exists_400 hnp
  · exact exists_401 hnp
  · exact exists_402 hnp
  · exact exists_403 hnp
  · exact exists_404 hnp
  · exact exists_405 hnp
  · exact exists_406 hnp
  · exact exists_407 hnp
  · exact exists_408 hnp
  · exact exists_409 hnp
  · exact exists_410 hnp
  · exact exists_411 hnp
  · exact exists_412 hnp
  · exact exists_413 hnp
private theorem exists_block_414_433 (m : ℕ) (hlo : 414 ≤ m) (hhi : m ≤ 433) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_414 hnp
  · exact exists_415 hnp
  · exact exists_416 hnp
  · exact exists_417 hnp
  · exact exists_418 hnp
  · exact exists_419 hnp
  · exact exists_420 hnp
  · exact exists_421 hnp
  · exact exists_422 hnp
  · exact exists_423 hnp
  · exact exists_424 hnp
  · exact exists_425 hnp
  · exact exists_426 hnp
  · exact exists_427 hnp
  · exact exists_428 hnp
  · exact exists_429 hnp
  · exact exists_430 hnp
  · exact exists_431 hnp
  · exact exists_432 hnp
  · exact exists_433 hnp
private theorem exists_block_434_453 (m : ℕ) (hlo : 434 ≤ m) (hhi : m ≤ 453) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_434 hnp
  · exact exists_435 hnp
  · exact exists_436 hnp
  · exact exists_437 hnp
  · exact exists_438 hnp
  · exact exists_439 hnp
  · exact exists_440 hnp
  · exact exists_441 hnp
  · exact exists_442 hnp
  · exact exists_443 hnp
  · exact exists_444 hnp
  · exact exists_445 hnp
  · exact exists_446 hnp
  · exact exists_447 hnp
  · exact exists_448 hnp
  · exact exists_449 hnp
  · exact exists_450 hnp
  · exact exists_451 hnp
  · exact exists_452 hnp
  · exact exists_453 hnp
private theorem exists_block_454_473 (m : ℕ) (hlo : 454 ≤ m) (hhi : m ≤ 473) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_454 hnp
  · exact exists_455 hnp
  · exact exists_456 hnp
  · exact exists_457 hnp
  · exact exists_458 hnp
  · exact exists_459 hnp
  · exact exists_460 hnp
  · exact exists_461 hnp
  · exact exists_462 hnp
  · exact exists_463 hnp
  · exact exists_464 hnp
  · exact exists_465 hnp
  · exact exists_466 hnp
  · exact exists_467 hnp
  · exact exists_468 hnp
  · exact exists_469 hnp
  · exact exists_470 hnp
  · exact exists_471 hnp
  · exact exists_472 hnp
  · exact exists_473 hnp
private theorem exists_block_474_483 (m : ℕ) (hlo : 474 ≤ m) (hhi : m ≤ 483) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  interval_cases m
  · exact exists_474 hnp
  · exact exists_475 hnp
  · exact exists_476 hnp
  · exact exists_477 hnp
  · exact exists_478 hnp
  · exact exists_479 hnp
  · exact exists_480 hnp
  · exact exists_481 hnp
  · exact exists_482 hnp
  · exact exists_483 hnp

private theorem exists_of_range (m : ℕ) (hn : 333 < m) (hN : m ≤ 483) (hnp : ¬ (3 * m + 1).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime := by
  rcases Nat.lt_or_ge m 354 with h354 | h354
  · exact exists_block_334_353 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h354) hnp
  rcases Nat.lt_or_ge m 374 with h374 | h374
  · exact exists_block_354_373 m h354 (Nat.lt_succ_iff.mp h374) hnp
  rcases Nat.lt_or_ge m 394 with h394 | h394
  · exact exists_block_374_393 m h374 (Nat.lt_succ_iff.mp h394) hnp
  rcases Nat.lt_or_ge m 414 with h414 | h414
  · exact exists_block_394_413 m h394 (Nat.lt_succ_iff.mp h414) hnp
  rcases Nat.lt_or_ge m 434 with h434 | h434
  · exact exists_block_414_433 m h414 (Nat.lt_succ_iff.mp h434) hnp
  rcases Nat.lt_or_ge m 454 with h454 | h454
  · exact exists_block_434_453 m h434 (Nat.lt_succ_iff.mp h454) hnp
  rcases Nat.lt_or_ge m 474 with h474 | h474
  · exact exists_block_454_473 m h454 (Nat.lt_succ_iff.mp h474) hnp
  exact exists_block_474_483 m h474 hN hnp

def H1 : Prop :=
  ∀ m : ℕ, 1000 < 3 * m → m ≤ 483 → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

def H2 : Prop :=
  ∀ m : ℕ, 483 < m → ¬ (3 * m + 1).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 5).Prime ∧ (3 * m + (9 * (k * (k + 1) / 2) + 1)).Prime

theorem H1_holds : H1 := by
  intro m hm hN hnp
  exact exists_of_range m (by omega) hN hnp

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1.H1 := by
  intro h1 h2 m hm hnp
  rcases Nat.lt_or_ge 483 m with h | h
  · exact h2 m h hnp
  · exact h1 m hm h hnp

end OMA.R_oeis_a232109_R1_H2_R1_H1_R1
