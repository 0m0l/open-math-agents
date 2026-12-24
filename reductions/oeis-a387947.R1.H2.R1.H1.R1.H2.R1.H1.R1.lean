import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 334 ≤ k ≤ 633 of H1 of oeis-a387947.R1.H2.R1.H1.R1.H2.R1.
  The leftover is the same statement for k > 633.
-/

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1_H1_R1

private theorem exists_334 (hp : (6 * 334 + 1).Prime) (hnp : ¬ (12 * 334 + 1).Prime) : ∃ a : ℕ, a < 334 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 334 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : (6 * 335 + 1).Prime) (hnp : ¬ (12 * 335 + 1).Prime) : ∃ a : ℕ, a < 335 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 335 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_336 (hp : (6 * 336 + 1).Prime) (hnp : ¬ (12 * 336 + 1).Prime) : ∃ a : ℕ, a < 336 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 336 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (hp : (6 * 337 + 1).Prime) (hnp : ¬ (12 * 337 + 1).Prime) : ∃ a : ℕ, a < 337 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 337 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_338 (hp : (6 * 338 + 1).Prime) (hnp : ¬ (12 * 338 + 1).Prime) : ∃ a : ℕ, a < 338 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 338 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_339 (hp : (6 * 339 + 1).Prime) (hnp : ¬ (12 * 339 + 1).Prime) : ∃ a : ℕ, a < 339 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 339 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : (6 * 340 + 1).Prime) (hnp : ¬ (12 * 340 + 1).Prime) : ∃ a : ℕ, a < 340 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 340 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : (6 * 341 + 1).Prime) (hnp : ¬ (12 * 341 + 1).Prime) : ∃ a : ℕ, a < 341 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 341 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : (6 * 342 + 1).Prime) (hnp : ¬ (12 * 342 + 1).Prime) : ∃ a : ℕ, a < 342 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 342 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hp : (6 * 343 + 1).Prime) (hnp : ¬ (12 * 343 + 1).Prime) : ∃ a : ℕ, a < 343 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 343 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : (6 * 344 + 1).Prime) (hnp : ¬ (12 * 344 + 1).Prime) : ∃ a : ℕ, a < 344 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 344 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : (6 * 345 + 1).Prime) (hnp : ¬ (12 * 345 + 1).Prime) : ∃ a : ℕ, a < 345 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 345 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : (6 * 346 + 1).Prime) (hnp : ¬ (12 * 346 + 1).Prime) : ∃ a : ℕ, a < 346 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 346 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : (6 * 347 + 1).Prime) (hnp : ¬ (12 * 347 + 1).Prime) : ∃ a : ℕ, a < 347 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 347 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : (6 * 348 + 1).Prime) (hnp : ¬ (12 * 348 + 1).Prime) : ∃ a : ℕ, a < 348 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 348 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_349 (hp : (6 * 349 + 1).Prime) (hnp : ¬ (12 * 349 + 1).Prime) : ∃ a : ℕ, a < 349 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 349 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_350 (hp : (6 * 350 + 1).Prime) (hnp : ¬ (12 * 350 + 1).Prime) : ∃ a : ℕ, a < 350 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 350 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : (6 * 351 + 1).Prime) (hnp : ¬ (12 * 351 + 1).Prime) : ∃ a : ℕ, a < 351 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 351 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : (6 * 352 + 1).Prime) (hnp : ¬ (12 * 352 + 1).Prime) : ∃ a : ℕ, a < 352 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 352 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hp : (6 * 353 + 1).Prime) (hnp : ¬ (12 * 353 + 1).Prime) : ∃ a : ℕ, a < 353 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 353 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_354 (hp : (6 * 354 + 1).Prime) (hnp : ¬ (12 * 354 + 1).Prime) : ∃ a : ℕ, a < 354 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 354 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : (6 * 355 + 1).Prime) (hnp : ¬ (12 * 355 + 1).Prime) : ∃ a : ℕ, a < 355 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 355 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_356 (hp : (6 * 356 + 1).Prime) (hnp : ¬ (12 * 356 + 1).Prime) : ∃ a : ℕ, a < 356 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 356 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_357 (hp : (6 * 357 + 1).Prime) (hnp : ¬ (12 * 357 + 1).Prime) : ∃ a : ℕ, a < 357 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 357 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hp : (6 * 358 + 1).Prime) (hnp : ¬ (12 * 358 + 1).Prime) : ∃ a : ℕ, a < 358 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 358 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : (6 * 359 + 1).Prime) (hnp : ¬ (12 * 359 + 1).Prime) : ∃ a : ℕ, a < 359 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 359 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_360 (hp : (6 * 360 + 1).Prime) (hnp : ¬ (12 * 360 + 1).Prime) : ∃ a : ℕ, a < 360 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 360 - 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hp : (6 * 361 + 1).Prime) (hnp : ¬ (12 * 361 + 1).Prime) : ∃ a : ℕ, a < 361 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 361 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : (6 * 362 + 1).Prime) (hnp : ¬ (12 * 362 + 1).Prime) : ∃ a : ℕ, a < 362 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 362 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : (6 * 363 + 1).Prime) (hnp : ¬ (12 * 363 + 1).Prime) : ∃ a : ℕ, a < 363 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 363 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_364 (hp : (6 * 364 + 1).Prime) (hnp : ¬ (12 * 364 + 1).Prime) : ∃ a : ℕ, a < 364 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 364 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : (6 * 365 + 1).Prime) (hnp : ¬ (12 * 365 + 1).Prime) : ∃ a : ℕ, a < 365 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 365 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : (6 * 366 + 1).Prime) (hnp : ¬ (12 * 366 + 1).Prime) : ∃ a : ℕ, a < 366 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 366 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : (6 * 367 + 1).Prime) (hnp : ¬ (12 * 367 + 1).Prime) : ∃ a : ℕ, a < 367 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 367 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : (6 * 368 + 1).Prime) (hnp : ¬ (12 * 368 + 1).Prime) : ∃ a : ℕ, a < 368 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 368 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : (6 * 369 + 1).Prime) (hnp : ¬ (12 * 369 + 1).Prime) : ∃ a : ℕ, a < 369 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 369 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : (6 * 370 + 1).Prime) (hnp : ¬ (12 * 370 + 1).Prime) : ∃ a : ℕ, a < 370 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 370 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_371 (hp : (6 * 371 + 1).Prime) (hnp : ¬ (12 * 371 + 1).Prime) : ∃ a : ℕ, a < 371 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 371 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : (6 * 372 + 1).Prime) (hnp : ¬ (12 * 372 + 1).Prime) : ∃ a : ℕ, a < 372 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 372 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : (6 * 373 + 1).Prime) (hnp : ¬ (12 * 373 + 1).Prime) : ∃ a : ℕ, a < 373 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 373 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : (6 * 374 + 1).Prime) (hnp : ¬ (12 * 374 + 1).Prime) : ∃ a : ℕ, a < 374 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 374 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : (6 * 375 + 1).Prime) (hnp : ¬ (12 * 375 + 1).Prime) : ∃ a : ℕ, a < 375 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 375 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hp : (6 * 376 + 1).Prime) (hnp : ¬ (12 * 376 + 1).Prime) : ∃ a : ℕ, a < 376 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 376 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : (6 * 377 + 1).Prime) (hnp : ¬ (12 * 377 + 1).Prime) : ∃ a : ℕ, a < 377 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 377 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : (6 * 378 + 1).Prime) (hnp : ¬ (12 * 378 + 1).Prime) : ∃ a : ℕ, a < 378 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 378 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hp : (6 * 379 + 1).Prime) (hnp : ¬ (12 * 379 + 1).Prime) : ∃ a : ℕ, a < 379 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 379 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_380 (hp : (6 * 380 + 1).Prime) (hnp : ¬ (12 * 380 + 1).Prime) : ∃ a : ℕ, a < 380 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 380 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_381 (hp : (6 * 381 + 1).Prime) (hnp : ¬ (12 * 381 + 1).Prime) : ∃ a : ℕ, a < 381 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 381 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hp : (6 * 382 + 1).Prime) (hnp : ¬ (12 * 382 + 1).Prime) : ∃ a : ℕ, a < 382 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 382 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hp : (6 * 383 + 1).Prime) (hnp : ¬ (12 * 383 + 1).Prime) : ∃ a : ℕ, a < 383 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 383 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_384 (hp : (6 * 384 + 1).Prime) (hnp : ¬ (12 * 384 + 1).Prime) : ∃ a : ℕ, a < 384 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 384 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : (6 * 385 + 1).Prime) (hnp : ¬ (12 * 385 + 1).Prime) : ∃ a : ℕ, a < 385 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 385 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_386 (hp : (6 * 386 + 1).Prime) (hnp : ¬ (12 * 386 + 1).Prime) : ∃ a : ℕ, a < 386 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 386 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : (6 * 387 + 1).Prime) (hnp : ¬ (12 * 387 + 1).Prime) : ∃ a : ℕ, a < 387 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 387 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : (6 * 388 + 1).Prime) (hnp : ¬ (12 * 388 + 1).Prime) : ∃ a : ℕ, a < 388 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 388 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : (6 * 389 + 1).Prime) (hnp : ¬ (12 * 389 + 1).Prime) : ∃ a : ℕ, a < 389 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 389 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_390 (hp : (6 * 390 + 1).Prime) (hnp : ¬ (12 * 390 + 1).Prime) : ∃ a : ℕ, a < 390 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 390 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hp : (6 * 391 + 1).Prime) (hnp : ¬ (12 * 391 + 1).Prime) : ∃ a : ℕ, a < 391 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 391 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hp : (6 * 392 + 1).Prime) (hnp : ¬ (12 * 392 + 1).Prime) : ∃ a : ℕ, a < 392 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 392 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : (6 * 393 + 1).Prime) (hnp : ¬ (12 * 393 + 1).Prime) : ∃ a : ℕ, a < 393 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 393 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : (6 * 394 + 1).Prime) (hnp : ¬ (12 * 394 + 1).Prime) : ∃ a : ℕ, a < 394 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 394 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : (6 * 395 + 1).Prime) (hnp : ¬ (12 * 395 + 1).Prime) : ∃ a : ℕ, a < 395 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 395 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hp : (6 * 396 + 1).Prime) (hnp : ¬ (12 * 396 + 1).Prime) : ∃ a : ℕ, a < 396 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 396 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hp : (6 * 397 + 1).Prime) (hnp : ¬ (12 * 397 + 1).Prime) : ∃ a : ℕ, a < 397 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 397 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : (6 * 398 + 1).Prime) (hnp : ¬ (12 * 398 + 1).Prime) : ∃ a : ℕ, a < 398 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 398 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hp : (6 * 399 + 1).Prime) (hnp : ¬ (12 * 399 + 1).Prime) : ∃ a : ℕ, a < 399 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 399 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : (6 * 400 + 1).Prime) (hnp : ¬ (12 * 400 + 1).Prime) : ∃ a : ℕ, a < 400 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 400 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : (6 * 401 + 1).Prime) (hnp : ¬ (12 * 401 + 1).Prime) : ∃ a : ℕ, a < 401 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 401 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_402 (hp : (6 * 402 + 1).Prime) (hnp : ¬ (12 * 402 + 1).Prime) : ∃ a : ℕ, a < 402 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 402 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : (6 * 403 + 1).Prime) (hnp : ¬ (12 * 403 + 1).Prime) : ∃ a : ℕ, a < 403 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 403 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : (6 * 404 + 1).Prime) (hnp : ¬ (12 * 404 + 1).Prime) : ∃ a : ℕ, a < 404 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 404 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : (6 * 405 + 1).Prime) (hnp : ¬ (12 * 405 + 1).Prime) : ∃ a : ℕ, a < 405 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 405 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : (6 * 406 + 1).Prime) (hnp : ¬ (12 * 406 + 1).Prime) : ∃ a : ℕ, a < 406 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 406 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hp : (6 * 407 + 1).Prime) (hnp : ¬ (12 * 407 + 1).Prime) : ∃ a : ℕ, a < 407 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 407 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : (6 * 408 + 1).Prime) (hnp : ¬ (12 * 408 + 1).Prime) : ∃ a : ℕ, a < 408 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 408 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : (6 * 409 + 1).Prime) (hnp : ¬ (12 * 409 + 1).Prime) : ∃ a : ℕ, a < 409 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 409 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_410 (hp : (6 * 410 + 1).Prime) (hnp : ¬ (12 * 410 + 1).Prime) : ∃ a : ℕ, a < 410 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 410 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : (6 * 411 + 1).Prime) (hnp : ¬ (12 * 411 + 1).Prime) : ∃ a : ℕ, a < 411 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 411 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_412 (hp : (6 * 412 + 1).Prime) (hnp : ¬ (12 * 412 + 1).Prime) : ∃ a : ℕ, a < 412 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 412 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hp : (6 * 413 + 1).Prime) (hnp : ¬ (12 * 413 + 1).Prime) : ∃ a : ℕ, a < 413 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 413 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : (6 * 414 + 1).Prime) (hnp : ¬ (12 * 414 + 1).Prime) : ∃ a : ℕ, a < 414 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 414 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : (6 * 415 + 1).Prime) (hnp : ¬ (12 * 415 + 1).Prime) : ∃ a : ℕ, a < 415 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 415 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : (6 * 416 + 1).Prime) (hnp : ¬ (12 * 416 + 1).Prime) : ∃ a : ℕ, a < 416 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 416 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : (6 * 417 + 1).Prime) (hnp : ¬ (12 * 417 + 1).Prime) : ∃ a : ℕ, a < 417 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 417 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hp : (6 * 418 + 1).Prime) (hnp : ¬ (12 * 418 + 1).Prime) : ∃ a : ℕ, a < 418 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 418 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : (6 * 419 + 1).Prime) (hnp : ¬ (12 * 419 + 1).Prime) : ∃ a : ℕ, a < 419 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 419 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_420 (hp : (6 * 420 + 1).Prime) (hnp : ¬ (12 * 420 + 1).Prime) : ∃ a : ℕ, a < 420 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 420 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hp : (6 * 421 + 1).Prime) (hnp : ¬ (12 * 421 + 1).Prime) : ∃ a : ℕ, a < 421 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 421 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_422 (hp : (6 * 422 + 1).Prime) (hnp : ¬ (12 * 422 + 1).Prime) : ∃ a : ℕ, a < 422 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 422 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : (6 * 423 + 1).Prime) (hnp : ¬ (12 * 423 + 1).Prime) : ∃ a : ℕ, a < 423 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 423 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_424 (hp : (6 * 424 + 1).Prime) (hnp : ¬ (12 * 424 + 1).Prime) : ∃ a : ℕ, a < 424 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 424 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : (6 * 425 + 1).Prime) (hnp : ¬ (12 * 425 + 1).Prime) : ∃ a : ℕ, a < 425 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 425 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_426 (hp : (6 * 426 + 1).Prime) (hnp : ¬ (12 * 426 + 1).Prime) : ∃ a : ℕ, a < 426 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 426 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_427 (hp : (6 * 427 + 1).Prime) (hnp : ¬ (12 * 427 + 1).Prime) : ∃ a : ℕ, a < 427 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 427 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : (6 * 428 + 1).Prime) (hnp : ¬ (12 * 428 + 1).Prime) : ∃ a : ℕ, a < 428 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 428 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : (6 * 429 + 1).Prime) (hnp : ¬ (12 * 429 + 1).Prime) : ∃ a : ℕ, a < 429 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 429 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : (6 * 430 + 1).Prime) (hnp : ¬ (12 * 430 + 1).Prime) : ∃ a : ℕ, a < 430 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 430 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : (6 * 431 + 1).Prime) (hnp : ¬ (12 * 431 + 1).Prime) : ∃ a : ℕ, a < 431 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 431 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_432 (hp : (6 * 432 + 1).Prime) (hnp : ¬ (12 * 432 + 1).Prime) : ∃ a : ℕ, a < 432 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 432 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hp : (6 * 433 + 1).Prime) (hnp : ¬ (12 * 433 + 1).Prime) : ∃ a : ℕ, a < 433 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 433 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_434 (hp : (6 * 434 + 1).Prime) (hnp : ¬ (12 * 434 + 1).Prime) : ∃ a : ℕ, a < 434 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 434 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : (6 * 435 + 1).Prime) (hnp : ¬ (12 * 435 + 1).Prime) : ∃ a : ℕ, a < 435 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 435 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : (6 * 436 + 1).Prime) (hnp : ¬ (12 * 436 + 1).Prime) : ∃ a : ℕ, a < 436 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 436 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_437 (hp : (6 * 437 + 1).Prime) (hnp : ¬ (12 * 437 + 1).Prime) : ∃ a : ℕ, a < 437 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 437 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : (6 * 438 + 1).Prime) (hnp : ¬ (12 * 438 + 1).Prime) : ∃ a : ℕ, a < 438 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 438 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : (6 * 439 + 1).Prime) (hnp : ¬ (12 * 439 + 1).Prime) : ∃ a : ℕ, a < 439 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 439 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_440 (hp : (6 * 440 + 1).Prime) (hnp : ¬ (12 * 440 + 1).Prime) : ∃ a : ℕ, a < 440 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 440 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : (6 * 441 + 1).Prime) (hnp : ¬ (12 * 441 + 1).Prime) : ∃ a : ℕ, a < 441 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 441 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hp : (6 * 442 + 1).Prime) (hnp : ¬ (12 * 442 + 1).Prime) : ∃ a : ℕ, a < 442 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 442 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : (6 * 443 + 1).Prime) (hnp : ¬ (12 * 443 + 1).Prime) : ∃ a : ℕ, a < 443 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 443 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : (6 * 444 + 1).Prime) (hnp : ¬ (12 * 444 + 1).Prime) : ∃ a : ℕ, a < 444 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 444 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : (6 * 445 + 1).Prime) (hnp : ¬ (12 * 445 + 1).Prime) : ∃ a : ℕ, a < 445 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 445 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hp : (6 * 446 + 1).Prime) (hnp : ¬ (12 * 446 + 1).Prime) : ∃ a : ℕ, a < 446 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 446 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hp : (6 * 447 + 1).Prime) (hnp : ¬ (12 * 447 + 1).Prime) : ∃ a : ℕ, a < 447 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 447 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hp : (6 * 448 + 1).Prime) (hnp : ¬ (12 * 448 + 1).Prime) : ∃ a : ℕ, a < 448 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 448 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hp : (6 * 449 + 1).Prime) (hnp : ¬ (12 * 449 + 1).Prime) : ∃ a : ℕ, a < 449 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 449 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_450 (hp : (6 * 450 + 1).Prime) (hnp : ¬ (12 * 450 + 1).Prime) : ∃ a : ℕ, a < 450 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 450 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : (6 * 451 + 1).Prime) (hnp : ¬ (12 * 451 + 1).Prime) : ∃ a : ℕ, a < 451 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 451 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_452 (hp : (6 * 452 + 1).Prime) (hnp : ¬ (12 * 452 + 1).Prime) : ∃ a : ℕ, a < 452 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 452 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hp : (6 * 453 + 1).Prime) (hnp : ¬ (12 * 453 + 1).Prime) : ∃ a : ℕ, a < 453 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 453 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_454 (hp : (6 * 454 + 1).Prime) (hnp : ¬ (12 * 454 + 1).Prime) : ∃ a : ℕ, a < 454 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 454 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : (6 * 455 + 1).Prime) (hnp : ¬ (12 * 455 + 1).Prime) : ∃ a : ℕ, a < 455 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 455 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hp : (6 * 456 + 1).Prime) (hnp : ¬ (12 * 456 + 1).Prime) : ∃ a : ℕ, a < 456 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 456 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : (6 * 457 + 1).Prime) (hnp : ¬ (12 * 457 + 1).Prime) : ∃ a : ℕ, a < 457 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 457 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_458 (hp : (6 * 458 + 1).Prime) (hnp : ¬ (12 * 458 + 1).Prime) : ∃ a : ℕ, a < 458 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 458 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hp : (6 * 459 + 1).Prime) (hnp : ¬ (12 * 459 + 1).Prime) : ∃ a : ℕ, a < 459 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 459 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : (6 * 460 + 1).Prime) (hnp : ¬ (12 * 460 + 1).Prime) : ∃ a : ℕ, a < 460 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 460 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : (6 * 461 + 1).Prime) (hnp : ¬ (12 * 461 + 1).Prime) : ∃ a : ℕ, a < 461 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 461 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : (6 * 462 + 1).Prime) (hnp : ¬ (12 * 462 + 1).Prime) : ∃ a : ℕ, a < 462 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 462 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : (6 * 463 + 1).Prime) (hnp : ¬ (12 * 463 + 1).Prime) : ∃ a : ℕ, a < 463 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 463 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_464 (hp : (6 * 464 + 1).Prime) (hnp : ¬ (12 * 464 + 1).Prime) : ∃ a : ℕ, a < 464 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 464 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : (6 * 465 + 1).Prime) (hnp : ¬ (12 * 465 + 1).Prime) : ∃ a : ℕ, a < 465 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 465 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_466 (hp : (6 * 466 + 1).Prime) (hnp : ¬ (12 * 466 + 1).Prime) : ∃ a : ℕ, a < 466 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 466 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hp : (6 * 467 + 1).Prime) (hnp : ¬ (12 * 467 + 1).Prime) : ∃ a : ℕ, a < 467 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 467 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : (6 * 468 + 1).Prime) (hnp : ¬ (12 * 468 + 1).Prime) : ∃ a : ℕ, a < 468 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 468 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : (6 * 469 + 1).Prime) (hnp : ¬ (12 * 469 + 1).Prime) : ∃ a : ℕ, a < 469 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 469 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : (6 * 470 + 1).Prime) (hnp : ¬ (12 * 470 + 1).Prime) : ∃ a : ℕ, a < 470 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 470 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : (6 * 471 + 1).Prime) (hnp : ¬ (12 * 471 + 1).Prime) : ∃ a : ℕ, a < 471 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 471 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : (6 * 472 + 1).Prime) (hnp : ¬ (12 * 472 + 1).Prime) : ∃ a : ℕ, a < 472 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 472 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hp : (6 * 473 + 1).Prime) (hnp : ¬ (12 * 473 + 1).Prime) : ∃ a : ℕ, a < 473 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 473 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : (6 * 474 + 1).Prime) (hnp : ¬ (12 * 474 + 1).Prime) : ∃ a : ℕ, a < 474 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 474 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : (6 * 475 + 1).Prime) (hnp : ¬ (12 * 475 + 1).Prime) : ∃ a : ℕ, a < 475 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 475 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_476 (hp : (6 * 476 + 1).Prime) (hnp : ¬ (12 * 476 + 1).Prime) : ∃ a : ℕ, a < 476 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 476 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hp : (6 * 477 + 1).Prime) (hnp : ¬ (12 * 477 + 1).Prime) : ∃ a : ℕ, a < 477 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 477 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : (6 * 478 + 1).Prime) (hnp : ¬ (12 * 478 + 1).Prime) : ∃ a : ℕ, a < 478 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 478 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : (6 * 479 + 1).Prime) (hnp : ¬ (12 * 479 + 1).Prime) : ∃ a : ℕ, a < 479 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 479 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_480 (hp : (6 * 480 + 1).Prime) (hnp : ¬ (12 * 480 + 1).Prime) : ∃ a : ℕ, a < 480 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 480 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : (6 * 481 + 1).Prime) (hnp : ¬ (12 * 481 + 1).Prime) : ∃ a : ℕ, a < 481 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 481 - 1 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hp : (6 * 482 + 1).Prime) (hnp : ¬ (12 * 482 + 1).Prime) : ∃ a : ℕ, a < 482 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 482 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : (6 * 483 + 1).Prime) (hnp : ¬ (12 * 483 + 1).Prime) : ∃ a : ℕ, a < 483 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 483 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : (6 * 484 + 1).Prime) (hnp : ¬ (12 * 484 + 1).Prime) : ∃ a : ℕ, a < 484 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 484 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : (6 * 485 + 1).Prime) (hnp : ¬ (12 * 485 + 1).Prime) : ∃ a : ℕ, a < 485 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 485 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : (6 * 486 + 1).Prime) (hnp : ¬ (12 * 486 + 1).Prime) : ∃ a : ℕ, a < 486 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 486 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hp : (6 * 487 + 1).Prime) (hnp : ¬ (12 * 487 + 1).Prime) : ∃ a : ℕ, a < 487 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 487 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_488 (hp : (6 * 488 + 1).Prime) (hnp : ¬ (12 * 488 + 1).Prime) : ∃ a : ℕ, a < 488 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 488 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : (6 * 489 + 1).Prime) (hnp : ¬ (12 * 489 + 1).Prime) : ∃ a : ℕ, a < 489 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 489 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : (6 * 490 + 1).Prime) (hnp : ¬ (12 * 490 + 1).Prime) : ∃ a : ℕ, a < 490 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 490 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : (6 * 491 + 1).Prime) (hnp : ¬ (12 * 491 + 1).Prime) : ∃ a : ℕ, a < 491 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 491 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_492 (hp : (6 * 492 + 1).Prime) (hnp : ¬ (12 * 492 + 1).Prime) : ∃ a : ℕ, a < 492 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 492 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hp : (6 * 493 + 1).Prime) (hnp : ¬ (12 * 493 + 1).Prime) : ∃ a : ℕ, a < 493 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 493 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : (6 * 494 + 1).Prime) (hnp : ¬ (12 * 494 + 1).Prime) : ∃ a : ℕ, a < 494 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 494 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : (6 * 495 + 1).Prime) (hnp : ¬ (12 * 495 + 1).Prime) : ∃ a : ℕ, a < 495 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 495 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hp : (6 * 496 + 1).Prime) (hnp : ¬ (12 * 496 + 1).Prime) : ∃ a : ℕ, a < 496 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 496 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : (6 * 497 + 1).Prime) (hnp : ¬ (12 * 497 + 1).Prime) : ∃ a : ℕ, a < 497 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 497 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : (6 * 498 + 1).Prime) (hnp : ¬ (12 * 498 + 1).Prime) : ∃ a : ℕ, a < 498 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 498 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : (6 * 499 + 1).Prime) (hnp : ¬ (12 * 499 + 1).Prime) : ∃ a : ℕ, a < 499 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 499 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_500 (hp : (6 * 500 + 1).Prime) (hnp : ¬ (12 * 500 + 1).Prime) : ∃ a : ℕ, a < 500 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 500 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hp : (6 * 501 + 1).Prime) (hnp : ¬ (12 * 501 + 1).Prime) : ∃ a : ℕ, a < 501 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 501 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : (6 * 502 + 1).Prime) (hnp : ¬ (12 * 502 + 1).Prime) : ∃ a : ℕ, a < 502 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 502 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : (6 * 503 + 1).Prime) (hnp : ¬ (12 * 503 + 1).Prime) : ∃ a : ℕ, a < 503 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 503 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_504 (hp : (6 * 504 + 1).Prime) (hnp : ¬ (12 * 504 + 1).Prime) : ∃ a : ℕ, a < 504 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 504 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : (6 * 505 + 1).Prime) (hnp : ¬ (12 * 505 + 1).Prime) : ∃ a : ℕ, a < 505 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 505 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : (6 * 506 + 1).Prime) (hnp : ¬ (12 * 506 + 1).Prime) : ∃ a : ℕ, a < 506 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 506 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_507 (hp : (6 * 507 + 1).Prime) (hnp : ¬ (12 * 507 + 1).Prime) : ∃ a : ℕ, a < 507 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 507 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : (6 * 508 + 1).Prime) (hnp : ¬ (12 * 508 + 1).Prime) : ∃ a : ℕ, a < 508 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 508 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hp : (6 * 509 + 1).Prime) (hnp : ¬ (12 * 509 + 1).Prime) : ∃ a : ℕ, a < 509 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 509 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_510 (hp : (6 * 510 + 1).Prime) (hnp : ¬ (12 * 510 + 1).Prime) : ∃ a : ℕ, a < 510 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 510 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_511 (hp : (6 * 511 + 1).Prime) (hnp : ¬ (12 * 511 + 1).Prime) : ∃ a : ℕ, a < 511 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 511 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_512 (hp : (6 * 512 + 1).Prime) (hnp : ¬ (12 * 512 + 1).Prime) : ∃ a : ℕ, a < 512 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 512 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : (6 * 513 + 1).Prime) (hnp : ¬ (12 * 513 + 1).Prime) : ∃ a : ℕ, a < 513 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 513 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hp : (6 * 514 + 1).Prime) (hnp : ¬ (12 * 514 + 1).Prime) : ∃ a : ℕ, a < 514 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 514 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : (6 * 515 + 1).Prime) (hnp : ¬ (12 * 515 + 1).Prime) : ∃ a : ℕ, a < 515 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 515 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : (6 * 516 + 1).Prime) (hnp : ¬ (12 * 516 + 1).Prime) : ∃ a : ℕ, a < 516 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 516 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : (6 * 517 + 1).Prime) (hnp : ¬ (12 * 517 + 1).Prime) : ∃ a : ℕ, a < 517 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 517 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : (6 * 518 + 1).Prime) (hnp : ¬ (12 * 518 + 1).Prime) : ∃ a : ℕ, a < 518 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 518 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_519 (hp : (6 * 519 + 1).Prime) (hnp : ¬ (12 * 519 + 1).Prime) : ∃ a : ℕ, a < 519 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 519 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : (6 * 520 + 1).Prime) (hnp : ¬ (12 * 520 + 1).Prime) : ∃ a : ℕ, a < 520 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 520 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hp : (6 * 521 + 1).Prime) (hnp : ¬ (12 * 521 + 1).Prime) : ∃ a : ℕ, a < 521 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 521 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_522 (hp : (6 * 522 + 1).Prime) (hnp : ¬ (12 * 522 + 1).Prime) : ∃ a : ℕ, a < 522 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 522 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : (6 * 523 + 1).Prime) (hnp : ¬ (12 * 523 + 1).Prime) : ∃ a : ℕ, a < 523 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 523 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_524 (hp : (6 * 524 + 1).Prime) (hnp : ¬ (12 * 524 + 1).Prime) : ∃ a : ℕ, a < 524 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 524 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : (6 * 525 + 1).Prime) (hnp : ¬ (12 * 525 + 1).Prime) : ∃ a : ℕ, a < 525 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 525 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : (6 * 526 + 1).Prime) (hnp : ¬ (12 * 526 + 1).Prime) : ∃ a : ℕ, a < 526 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 526 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : (6 * 527 + 1).Prime) (hnp : ¬ (12 * 527 + 1).Prime) : ∃ a : ℕ, a < 527 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 527 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hp : (6 * 528 + 1).Prime) (hnp : ¬ (12 * 528 + 1).Prime) : ∃ a : ℕ, a < 528 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 528 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_529 (hp : (6 * 529 + 1).Prime) (hnp : ¬ (12 * 529 + 1).Prime) : ∃ a : ℕ, a < 529 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 529 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : (6 * 530 + 1).Prime) (hnp : ¬ (12 * 530 + 1).Prime) : ∃ a : ℕ, a < 530 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 530 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_531 (hp : (6 * 531 + 1).Prime) (hnp : ¬ (12 * 531 + 1).Prime) : ∃ a : ℕ, a < 531 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 531 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_532 (hp : (6 * 532 + 1).Prime) (hnp : ¬ (12 * 532 + 1).Prime) : ∃ a : ℕ, a < 532 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 532 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : (6 * 533 + 1).Prime) (hnp : ¬ (12 * 533 + 1).Prime) : ∃ a : ℕ, a < 533 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 533 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : (6 * 534 + 1).Prime) (hnp : ¬ (12 * 534 + 1).Prime) : ∃ a : ℕ, a < 534 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 534 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : (6 * 535 + 1).Prime) (hnp : ¬ (12 * 535 + 1).Prime) : ∃ a : ℕ, a < 535 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 535 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : (6 * 536 + 1).Prime) (hnp : ¬ (12 * 536 + 1).Prime) : ∃ a : ℕ, a < 536 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 536 - 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hp : (6 * 537 + 1).Prime) (hnp : ¬ (12 * 537 + 1).Prime) : ∃ a : ℕ, a < 537 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 537 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : (6 * 538 + 1).Prime) (hnp : ¬ (12 * 538 + 1).Prime) : ∃ a : ℕ, a < 538 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 538 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hp : (6 * 539 + 1).Prime) (hnp : ¬ (12 * 539 + 1).Prime) : ∃ a : ℕ, a < 539 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 539 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : (6 * 540 + 1).Prime) (hnp : ¬ (12 * 540 + 1).Prime) : ∃ a : ℕ, a < 540 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 540 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : (6 * 541 + 1).Prime) (hnp : ¬ (12 * 541 + 1).Prime) : ∃ a : ℕ, a < 541 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 541 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_542 (hp : (6 * 542 + 1).Prime) (hnp : ¬ (12 * 542 + 1).Prime) : ∃ a : ℕ, a < 542 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 542 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hp : (6 * 543 + 1).Prime) (hnp : ¬ (12 * 543 + 1).Prime) : ∃ a : ℕ, a < 543 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 543 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hp : (6 * 544 + 1).Prime) (hnp : ¬ (12 * 544 + 1).Prime) : ∃ a : ℕ, a < 544 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 544 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : (6 * 545 + 1).Prime) (hnp : ¬ (12 * 545 + 1).Prime) : ∃ a : ℕ, a < 545 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 545 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hp : (6 * 546 + 1).Prime) (hnp : ¬ (12 * 546 + 1).Prime) : ∃ a : ℕ, a < 546 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 546 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : (6 * 547 + 1).Prime) (hnp : ¬ (12 * 547 + 1).Prime) : ∃ a : ℕ, a < 547 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 547 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_548 (hp : (6 * 548 + 1).Prime) (hnp : ¬ (12 * 548 + 1).Prime) : ∃ a : ℕ, a < 548 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 548 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : (6 * 549 + 1).Prime) (hnp : ¬ (12 * 549 + 1).Prime) : ∃ a : ℕ, a < 549 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 549 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : (6 * 550 + 1).Prime) (hnp : ¬ (12 * 550 + 1).Prime) : ∃ a : ℕ, a < 550 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 550 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hp : (6 * 551 + 1).Prime) (hnp : ¬ (12 * 551 + 1).Prime) : ∃ a : ℕ, a < 551 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 551 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hp : (6 * 552 + 1).Prime) (hnp : ¬ (12 * 552 + 1).Prime) : ∃ a : ℕ, a < 552 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 552 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (hp : (6 * 553 + 1).Prime) (hnp : ¬ (12 * 553 + 1).Prime) : ∃ a : ℕ, a < 553 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 553 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_554 (hp : (6 * 554 + 1).Prime) (hnp : ¬ (12 * 554 + 1).Prime) : ∃ a : ℕ, a < 554 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 554 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : (6 * 555 + 1).Prime) (hnp : ¬ (12 * 555 + 1).Prime) : ∃ a : ℕ, a < 555 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 555 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_556 (hp : (6 * 556 + 1).Prime) (hnp : ¬ (12 * 556 + 1).Prime) : ∃ a : ℕ, a < 556 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 556 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : (6 * 557 + 1).Prime) (hnp : ¬ (12 * 557 + 1).Prime) : ∃ a : ℕ, a < 557 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 557 - 1 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : (6 * 558 + 1).Prime) (hnp : ¬ (12 * 558 + 1).Prime) : ∃ a : ℕ, a < 558 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 558 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : (6 * 559 + 1).Prime) (hnp : ¬ (12 * 559 + 1).Prime) : ∃ a : ℕ, a < 559 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 559 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : (6 * 560 + 1).Prime) (hnp : ¬ (12 * 560 + 1).Prime) : ∃ a : ℕ, a < 560 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 560 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (hp : (6 * 561 + 1).Prime) (hnp : ¬ (12 * 561 + 1).Prime) : ∃ a : ℕ, a < 561 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 561 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : (6 * 562 + 1).Prime) (hnp : ¬ (12 * 562 + 1).Prime) : ∃ a : ℕ, a < 562 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 562 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hp : (6 * 563 + 1).Prime) (hnp : ¬ (12 * 563 + 1).Prime) : ∃ a : ℕ, a < 563 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 563 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_564 (hp : (6 * 564 + 1).Prime) (hnp : ¬ (12 * 564 + 1).Prime) : ∃ a : ℕ, a < 564 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 564 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : (6 * 565 + 1).Prime) (hnp : ¬ (12 * 565 + 1).Prime) : ∃ a : ℕ, a < 565 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 565 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_566 (hp : (6 * 566 + 1).Prime) (hnp : ¬ (12 * 566 + 1).Prime) : ∃ a : ℕ, a < 566 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 566 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : (6 * 567 + 1).Prime) (hnp : ¬ (12 * 567 + 1).Prime) : ∃ a : ℕ, a < 567 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 567 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : (6 * 568 + 1).Prime) (hnp : ¬ (12 * 568 + 1).Prime) : ∃ a : ℕ, a < 568 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 568 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : (6 * 569 + 1).Prime) (hnp : ¬ (12 * 569 + 1).Prime) : ∃ a : ℕ, a < 569 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 569 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_570 (hp : (6 * 570 + 1).Prime) (hnp : ¬ (12 * 570 + 1).Prime) : ∃ a : ℕ, a < 570 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 570 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : (6 * 571 + 1).Prime) (hnp : ¬ (12 * 571 + 1).Prime) : ∃ a : ℕ, a < 571 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 571 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_572 (hp : (6 * 572 + 1).Prime) (hnp : ¬ (12 * 572 + 1).Prime) : ∃ a : ℕ, a < 572 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 572 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hp : (6 * 573 + 1).Prime) (hnp : ¬ (12 * 573 + 1).Prime) : ∃ a : ℕ, a < 573 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 573 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : (6 * 574 + 1).Prime) (hnp : ¬ (12 * 574 + 1).Prime) : ∃ a : ℕ, a < 574 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 574 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : (6 * 575 + 1).Prime) (hnp : ¬ (12 * 575 + 1).Prime) : ∃ a : ℕ, a < 575 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 575 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : (6 * 576 + 1).Prime) (hnp : ¬ (12 * 576 + 1).Prime) : ∃ a : ℕ, a < 576 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 576 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (hp : (6 * 577 + 1).Prime) (hnp : ¬ (12 * 577 + 1).Prime) : ∃ a : ℕ, a < 577 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 577 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hp : (6 * 578 + 1).Prime) (hnp : ¬ (12 * 578 + 1).Prime) : ∃ a : ℕ, a < 578 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 578 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hp : (6 * 579 + 1).Prime) (hnp : ¬ (12 * 579 + 1).Prime) : ∃ a : ℕ, a < 579 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 579 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : (6 * 580 + 1).Prime) (hnp : ¬ (12 * 580 + 1).Prime) : ∃ a : ℕ, a < 580 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 580 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : (6 * 581 + 1).Prime) (hnp : ¬ (12 * 581 + 1).Prime) : ∃ a : ℕ, a < 581 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 581 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : (6 * 582 + 1).Prime) (hnp : ¬ (12 * 582 + 1).Prime) : ∃ a : ℕ, a < 582 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 582 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : (6 * 583 + 1).Prime) (hnp : ¬ (12 * 583 + 1).Prime) : ∃ a : ℕ, a < 583 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 583 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_584 (hp : (6 * 584 + 1).Prime) (hnp : ¬ (12 * 584 + 1).Prime) : ∃ a : ℕ, a < 584 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 584 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : (6 * 585 + 1).Prime) (hnp : ¬ (12 * 585 + 1).Prime) : ∃ a : ℕ, a < 585 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 585 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hp : (6 * 586 + 1).Prime) (hnp : ¬ (12 * 586 + 1).Prime) : ∃ a : ℕ, a < 586 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 586 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hp : (6 * 587 + 1).Prime) (hnp : ¬ (12 * 587 + 1).Prime) : ∃ a : ℕ, a < 587 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 587 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_588 (hp : (6 * 588 + 1).Prime) (hnp : ¬ (12 * 588 + 1).Prime) : ∃ a : ℕ, a < 588 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 588 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_589 (hp : (6 * 589 + 1).Prime) (hnp : ¬ (12 * 589 + 1).Prime) : ∃ a : ℕ, a < 589 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 589 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : (6 * 590 + 1).Prime) (hnp : ¬ (12 * 590 + 1).Prime) : ∃ a : ℕ, a < 590 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 590 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hp : (6 * 591 + 1).Prime) (hnp : ¬ (12 * 591 + 1).Prime) : ∃ a : ℕ, a < 591 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 591 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hp : (6 * 592 + 1).Prime) (hnp : ¬ (12 * 592 + 1).Prime) : ∃ a : ℕ, a < 592 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 592 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : (6 * 593 + 1).Prime) (hnp : ¬ (12 * 593 + 1).Prime) : ∃ a : ℕ, a < 593 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 593 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hp : (6 * 594 + 1).Prime) (hnp : ¬ (12 * 594 + 1).Prime) : ∃ a : ℕ, a < 594 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 594 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : (6 * 595 + 1).Prime) (hnp : ¬ (12 * 595 + 1).Prime) : ∃ a : ℕ, a < 595 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 595 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hp : (6 * 596 + 1).Prime) (hnp : ¬ (12 * 596 + 1).Prime) : ∃ a : ℕ, a < 596 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 596 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : (6 * 597 + 1).Prime) (hnp : ¬ (12 * 597 + 1).Prime) : ∃ a : ℕ, a < 597 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 597 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hp : (6 * 598 + 1).Prime) (hnp : ¬ (12 * 598 + 1).Prime) : ∃ a : ℕ, a < 598 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 598 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : (6 * 599 + 1).Prime) (hnp : ¬ (12 * 599 + 1).Prime) : ∃ a : ℕ, a < 599 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 599 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_600 (hp : (6 * 600 + 1).Prime) (hnp : ¬ (12 * 600 + 1).Prime) : ∃ a : ℕ, a < 600 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 600 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_601 (hp : (6 * 601 + 1).Prime) (hnp : ¬ (12 * 601 + 1).Prime) : ∃ a : ℕ, a < 601 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 601 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_602 (hp : (6 * 602 + 1).Prime) (hnp : ¬ (12 * 602 + 1).Prime) : ∃ a : ℕ, a < 602 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 602 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hp : (6 * 603 + 1).Prime) (hnp : ¬ (12 * 603 + 1).Prime) : ∃ a : ℕ, a < 603 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 603 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : (6 * 604 + 1).Prime) (hnp : ¬ (12 * 604 + 1).Prime) : ∃ a : ℕ, a < 604 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 604 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : (6 * 605 + 1).Prime) (hnp : ¬ (12 * 605 + 1).Prime) : ∃ a : ℕ, a < 605 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 605 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hp : (6 * 606 + 1).Prime) (hnp : ¬ (12 * 606 + 1).Prime) : ∃ a : ℕ, a < 606 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 606 - 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hp : (6 * 607 + 1).Prime) (hnp : ¬ (12 * 607 + 1).Prime) : ∃ a : ℕ, a < 607 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 607 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hp : (6 * 608 + 1).Prime) (hnp : ¬ (12 * 608 + 1).Prime) : ∃ a : ℕ, a < 608 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 608 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : (6 * 609 + 1).Prime) (hnp : ¬ (12 * 609 + 1).Prime) : ∃ a : ℕ, a < 609 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 609 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : (6 * 610 + 1).Prime) (hnp : ¬ (12 * 610 + 1).Prime) : ∃ a : ℕ, a < 610 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 610 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : (6 * 611 + 1).Prime) (hnp : ¬ (12 * 611 + 1).Prime) : ∃ a : ℕ, a < 611 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 611 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : (6 * 612 + 1).Prime) (hnp : ¬ (12 * 612 + 1).Prime) : ∃ a : ℕ, a < 612 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 612 - 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hp : (6 * 613 + 1).Prime) (hnp : ¬ (12 * 613 + 1).Prime) : ∃ a : ℕ, a < 613 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 613 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_614 (hp : (6 * 614 + 1).Prime) (hnp : ¬ (12 * 614 + 1).Prime) : ∃ a : ℕ, a < 614 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 614 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : (6 * 615 + 1).Prime) (hnp : ¬ (12 * 615 + 1).Prime) : ∃ a : ℕ, a < 615 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 615 - 1 - a) + 5).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hp : (6 * 616 + 1).Prime) (hnp : ¬ (12 * 616 + 1).Prime) : ∃ a : ℕ, a < 616 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 616 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_617 (hp : (6 * 617 + 1).Prime) (hnp : ¬ (12 * 617 + 1).Prime) : ∃ a : ℕ, a < 617 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 617 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_618 (hp : (6 * 618 + 1).Prime) (hnp : ¬ (12 * 618 + 1).Prime) : ∃ a : ℕ, a < 618 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 618 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_619 (hp : (6 * 619 + 1).Prime) (hnp : ¬ (12 * 619 + 1).Prime) : ∃ a : ℕ, a < 619 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 619 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_620 (hp : (6 * 620 + 1).Prime) (hnp : ¬ (12 * 620 + 1).Prime) : ∃ a : ℕ, a < 620 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 620 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : (6 * 621 + 1).Prime) (hnp : ¬ (12 * 621 + 1).Prime) : ∃ a : ℕ, a < 621 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 621 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hp : (6 * 622 + 1).Prime) (hnp : ¬ (12 * 622 + 1).Prime) : ∃ a : ℕ, a < 622 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 622 - 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hp : (6 * 623 + 1).Prime) (hnp : ¬ (12 * 623 + 1).Prime) : ∃ a : ℕ, a < 623 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 623 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_624 (hp : (6 * 624 + 1).Prime) (hnp : ¬ (12 * 624 + 1).Prime) : ∃ a : ℕ, a < 624 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 624 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : (6 * 625 + 1).Prime) (hnp : ¬ (12 * 625 + 1).Prime) : ∃ a : ℕ, a < 625 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 625 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : (6 * 626 + 1).Prime) (hnp : ¬ (12 * 626 + 1).Prime) : ∃ a : ℕ, a < 626 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 626 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : (6 * 627 + 1).Prime) (hnp : ¬ (12 * 627 + 1).Prime) : ∃ a : ℕ, a < 627 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 627 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : (6 * 628 + 1).Prime) (hnp : ¬ (12 * 628 + 1).Prime) : ∃ a : ℕ, a < 628 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 628 - 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_629 (hp : (6 * 629 + 1).Prime) (hnp : ¬ (12 * 629 + 1).Prime) : ∃ a : ℕ, a < 629 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 629 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : (6 * 630 + 1).Prime) (hnp : ¬ (12 * 630 + 1).Prime) : ∃ a : ℕ, a < 630 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 630 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_631 (hp : (6 * 631 + 1).Prime) (hnp : ¬ (12 * 631 + 1).Prime) : ∃ a : ℕ, a < 631 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 631 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_632 (hp : (6 * 632 + 1).Prime) (hnp : ¬ (12 * 632 + 1).Prime) : ∃ a : ℕ, a < 632 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 632 - 1 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hp : (6 * 633 + 1).Prime) (hnp : ¬ (12 * 633 + 1).Prime) : ∃ a : ℕ, a < 633 ∧ (6 * a + 5).Prime ∧ (6 * (2 * 633 - 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_334_353 (k : ℕ) (hlo : 334 ≤ k) (hhi : k ≤ 353) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_334 hp hnp
  · exact exists_335 hp hnp
  · exact exists_336 hp hnp
  · exact exists_337 hp hnp
  · exact exists_338 hp hnp
  · exact exists_339 hp hnp
  · exact exists_340 hp hnp
  · exact exists_341 hp hnp
  · exact exists_342 hp hnp
  · exact exists_343 hp hnp
  · exact exists_344 hp hnp
  · exact exists_345 hp hnp
  · exact exists_346 hp hnp
  · exact exists_347 hp hnp
  · exact exists_348 hp hnp
  · exact exists_349 hp hnp
  · exact exists_350 hp hnp
  · exact exists_351 hp hnp
  · exact exists_352 hp hnp
  · exact exists_353 hp hnp
private theorem exists_block_354_373 (k : ℕ) (hlo : 354 ≤ k) (hhi : k ≤ 373) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_354 hp hnp
  · exact exists_355 hp hnp
  · exact exists_356 hp hnp
  · exact exists_357 hp hnp
  · exact exists_358 hp hnp
  · exact exists_359 hp hnp
  · exact exists_360 hp hnp
  · exact exists_361 hp hnp
  · exact exists_362 hp hnp
  · exact exists_363 hp hnp
  · exact exists_364 hp hnp
  · exact exists_365 hp hnp
  · exact exists_366 hp hnp
  · exact exists_367 hp hnp
  · exact exists_368 hp hnp
  · exact exists_369 hp hnp
  · exact exists_370 hp hnp
  · exact exists_371 hp hnp
  · exact exists_372 hp hnp
  · exact exists_373 hp hnp
private theorem exists_block_374_393 (k : ℕ) (hlo : 374 ≤ k) (hhi : k ≤ 393) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_374 hp hnp
  · exact exists_375 hp hnp
  · exact exists_376 hp hnp
  · exact exists_377 hp hnp
  · exact exists_378 hp hnp
  · exact exists_379 hp hnp
  · exact exists_380 hp hnp
  · exact exists_381 hp hnp
  · exact exists_382 hp hnp
  · exact exists_383 hp hnp
  · exact exists_384 hp hnp
  · exact exists_385 hp hnp
  · exact exists_386 hp hnp
  · exact exists_387 hp hnp
  · exact exists_388 hp hnp
  · exact exists_389 hp hnp
  · exact exists_390 hp hnp
  · exact exists_391 hp hnp
  · exact exists_392 hp hnp
  · exact exists_393 hp hnp
private theorem exists_block_394_413 (k : ℕ) (hlo : 394 ≤ k) (hhi : k ≤ 413) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_394 hp hnp
  · exact exists_395 hp hnp
  · exact exists_396 hp hnp
  · exact exists_397 hp hnp
  · exact exists_398 hp hnp
  · exact exists_399 hp hnp
  · exact exists_400 hp hnp
  · exact exists_401 hp hnp
  · exact exists_402 hp hnp
  · exact exists_403 hp hnp
  · exact exists_404 hp hnp
  · exact exists_405 hp hnp
  · exact exists_406 hp hnp
  · exact exists_407 hp hnp
  · exact exists_408 hp hnp
  · exact exists_409 hp hnp
  · exact exists_410 hp hnp
  · exact exists_411 hp hnp
  · exact exists_412 hp hnp
  · exact exists_413 hp hnp
private theorem exists_block_414_433 (k : ℕ) (hlo : 414 ≤ k) (hhi : k ≤ 433) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_414 hp hnp
  · exact exists_415 hp hnp
  · exact exists_416 hp hnp
  · exact exists_417 hp hnp
  · exact exists_418 hp hnp
  · exact exists_419 hp hnp
  · exact exists_420 hp hnp
  · exact exists_421 hp hnp
  · exact exists_422 hp hnp
  · exact exists_423 hp hnp
  · exact exists_424 hp hnp
  · exact exists_425 hp hnp
  · exact exists_426 hp hnp
  · exact exists_427 hp hnp
  · exact exists_428 hp hnp
  · exact exists_429 hp hnp
  · exact exists_430 hp hnp
  · exact exists_431 hp hnp
  · exact exists_432 hp hnp
  · exact exists_433 hp hnp
private theorem exists_block_434_453 (k : ℕ) (hlo : 434 ≤ k) (hhi : k ≤ 453) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_434 hp hnp
  · exact exists_435 hp hnp
  · exact exists_436 hp hnp
  · exact exists_437 hp hnp
  · exact exists_438 hp hnp
  · exact exists_439 hp hnp
  · exact exists_440 hp hnp
  · exact exists_441 hp hnp
  · exact exists_442 hp hnp
  · exact exists_443 hp hnp
  · exact exists_444 hp hnp
  · exact exists_445 hp hnp
  · exact exists_446 hp hnp
  · exact exists_447 hp hnp
  · exact exists_448 hp hnp
  · exact exists_449 hp hnp
  · exact exists_450 hp hnp
  · exact exists_451 hp hnp
  · exact exists_452 hp hnp
  · exact exists_453 hp hnp
private theorem exists_block_454_473 (k : ℕ) (hlo : 454 ≤ k) (hhi : k ≤ 473) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_454 hp hnp
  · exact exists_455 hp hnp
  · exact exists_456 hp hnp
  · exact exists_457 hp hnp
  · exact exists_458 hp hnp
  · exact exists_459 hp hnp
  · exact exists_460 hp hnp
  · exact exists_461 hp hnp
  · exact exists_462 hp hnp
  · exact exists_463 hp hnp
  · exact exists_464 hp hnp
  · exact exists_465 hp hnp
  · exact exists_466 hp hnp
  · exact exists_467 hp hnp
  · exact exists_468 hp hnp
  · exact exists_469 hp hnp
  · exact exists_470 hp hnp
  · exact exists_471 hp hnp
  · exact exists_472 hp hnp
  · exact exists_473 hp hnp
private theorem exists_block_474_493 (k : ℕ) (hlo : 474 ≤ k) (hhi : k ≤ 493) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_474 hp hnp
  · exact exists_475 hp hnp
  · exact exists_476 hp hnp
  · exact exists_477 hp hnp
  · exact exists_478 hp hnp
  · exact exists_479 hp hnp
  · exact exists_480 hp hnp
  · exact exists_481 hp hnp
  · exact exists_482 hp hnp
  · exact exists_483 hp hnp
  · exact exists_484 hp hnp
  · exact exists_485 hp hnp
  · exact exists_486 hp hnp
  · exact exists_487 hp hnp
  · exact exists_488 hp hnp
  · exact exists_489 hp hnp
  · exact exists_490 hp hnp
  · exact exists_491 hp hnp
  · exact exists_492 hp hnp
  · exact exists_493 hp hnp
private theorem exists_block_494_513 (k : ℕ) (hlo : 494 ≤ k) (hhi : k ≤ 513) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_494 hp hnp
  · exact exists_495 hp hnp
  · exact exists_496 hp hnp
  · exact exists_497 hp hnp
  · exact exists_498 hp hnp
  · exact exists_499 hp hnp
  · exact exists_500 hp hnp
  · exact exists_501 hp hnp
  · exact exists_502 hp hnp
  · exact exists_503 hp hnp
  · exact exists_504 hp hnp
  · exact exists_505 hp hnp
  · exact exists_506 hp hnp
  · exact exists_507 hp hnp
  · exact exists_508 hp hnp
  · exact exists_509 hp hnp
  · exact exists_510 hp hnp
  · exact exists_511 hp hnp
  · exact exists_512 hp hnp
  · exact exists_513 hp hnp
private theorem exists_block_514_533 (k : ℕ) (hlo : 514 ≤ k) (hhi : k ≤ 533) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_514 hp hnp
  · exact exists_515 hp hnp
  · exact exists_516 hp hnp
  · exact exists_517 hp hnp
  · exact exists_518 hp hnp
  · exact exists_519 hp hnp
  · exact exists_520 hp hnp
  · exact exists_521 hp hnp
  · exact exists_522 hp hnp
  · exact exists_523 hp hnp
  · exact exists_524 hp hnp
  · exact exists_525 hp hnp
  · exact exists_526 hp hnp
  · exact exists_527 hp hnp
  · exact exists_528 hp hnp
  · exact exists_529 hp hnp
  · exact exists_530 hp hnp
  · exact exists_531 hp hnp
  · exact exists_532 hp hnp
  · exact exists_533 hp hnp
private theorem exists_block_534_553 (k : ℕ) (hlo : 534 ≤ k) (hhi : k ≤ 553) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_534 hp hnp
  · exact exists_535 hp hnp
  · exact exists_536 hp hnp
  · exact exists_537 hp hnp
  · exact exists_538 hp hnp
  · exact exists_539 hp hnp
  · exact exists_540 hp hnp
  · exact exists_541 hp hnp
  · exact exists_542 hp hnp
  · exact exists_543 hp hnp
  · exact exists_544 hp hnp
  · exact exists_545 hp hnp
  · exact exists_546 hp hnp
  · exact exists_547 hp hnp
  · exact exists_548 hp hnp
  · exact exists_549 hp hnp
  · exact exists_550 hp hnp
  · exact exists_551 hp hnp
  · exact exists_552 hp hnp
  · exact exists_553 hp hnp
private theorem exists_block_554_573 (k : ℕ) (hlo : 554 ≤ k) (hhi : k ≤ 573) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_554 hp hnp
  · exact exists_555 hp hnp
  · exact exists_556 hp hnp
  · exact exists_557 hp hnp
  · exact exists_558 hp hnp
  · exact exists_559 hp hnp
  · exact exists_560 hp hnp
  · exact exists_561 hp hnp
  · exact exists_562 hp hnp
  · exact exists_563 hp hnp
  · exact exists_564 hp hnp
  · exact exists_565 hp hnp
  · exact exists_566 hp hnp
  · exact exists_567 hp hnp
  · exact exists_568 hp hnp
  · exact exists_569 hp hnp
  · exact exists_570 hp hnp
  · exact exists_571 hp hnp
  · exact exists_572 hp hnp
  · exact exists_573 hp hnp
private theorem exists_block_574_593 (k : ℕ) (hlo : 574 ≤ k) (hhi : k ≤ 593) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_574 hp hnp
  · exact exists_575 hp hnp
  · exact exists_576 hp hnp
  · exact exists_577 hp hnp
  · exact exists_578 hp hnp
  · exact exists_579 hp hnp
  · exact exists_580 hp hnp
  · exact exists_581 hp hnp
  · exact exists_582 hp hnp
  · exact exists_583 hp hnp
  · exact exists_584 hp hnp
  · exact exists_585 hp hnp
  · exact exists_586 hp hnp
  · exact exists_587 hp hnp
  · exact exists_588 hp hnp
  · exact exists_589 hp hnp
  · exact exists_590 hp hnp
  · exact exists_591 hp hnp
  · exact exists_592 hp hnp
  · exact exists_593 hp hnp
private theorem exists_block_594_613 (k : ℕ) (hlo : 594 ≤ k) (hhi : k ≤ 613) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_594 hp hnp
  · exact exists_595 hp hnp
  · exact exists_596 hp hnp
  · exact exists_597 hp hnp
  · exact exists_598 hp hnp
  · exact exists_599 hp hnp
  · exact exists_600 hp hnp
  · exact exists_601 hp hnp
  · exact exists_602 hp hnp
  · exact exists_603 hp hnp
  · exact exists_604 hp hnp
  · exact exists_605 hp hnp
  · exact exists_606 hp hnp
  · exact exists_607 hp hnp
  · exact exists_608 hp hnp
  · exact exists_609 hp hnp
  · exact exists_610 hp hnp
  · exact exists_611 hp hnp
  · exact exists_612 hp hnp
  · exact exists_613 hp hnp
private theorem exists_block_614_633 (k : ℕ) (hlo : 614 ≤ k) (hhi : k ≤ 633) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_614 hp hnp
  · exact exists_615 hp hnp
  · exact exists_616 hp hnp
  · exact exists_617 hp hnp
  · exact exists_618 hp hnp
  · exact exists_619 hp hnp
  · exact exists_620 hp hnp
  · exact exists_621 hp hnp
  · exact exists_622 hp hnp
  · exact exists_623 hp hnp
  · exact exists_624 hp hnp
  · exact exists_625 hp hnp
  · exact exists_626 hp hnp
  · exact exists_627 hp hnp
  · exact exists_628 hp hnp
  · exact exists_629 hp hnp
  · exact exists_630 hp hnp
  · exact exists_631 hp hnp
  · exact exists_632 hp hnp
  · exact exists_633 hp hnp

private theorem exists_of_range (k : ℕ) (hlo : 334 ≤ k) (hN : k ≤ 633) (hp : (6 * k + 1).Prime) (hnp : ¬ (12 * k + 1).Prime) :
    ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 354 with h354 | h354
  · exact exists_block_334_353 k hlo (Nat.lt_succ_iff.mp h354) hp hnp
  rcases Nat.lt_or_ge k 374 with h374 | h374
  · exact exists_block_354_373 k h354 (Nat.lt_succ_iff.mp h374) hp hnp
  rcases Nat.lt_or_ge k 394 with h394 | h394
  · exact exists_block_374_393 k h374 (Nat.lt_succ_iff.mp h394) hp hnp
  rcases Nat.lt_or_ge k 414 with h414 | h414
  · exact exists_block_394_413 k h394 (Nat.lt_succ_iff.mp h414) hp hnp
  rcases Nat.lt_or_ge k 434 with h434 | h434
  · exact exists_block_414_433 k h414 (Nat.lt_succ_iff.mp h434) hp hnp
  rcases Nat.lt_or_ge k 454 with h454 | h454
  · exact exists_block_434_453 k h434 (Nat.lt_succ_iff.mp h454) hp hnp
  rcases Nat.lt_or_ge k 474 with h474 | h474
  · exact exists_block_454_473 k h454 (Nat.lt_succ_iff.mp h474) hp hnp
  rcases Nat.lt_or_ge k 494 with h494 | h494
  · exact exists_block_474_493 k h474 (Nat.lt_succ_iff.mp h494) hp hnp
  rcases Nat.lt_or_ge k 514 with h514 | h514
  · exact exists_block_494_513 k h494 (Nat.lt_succ_iff.mp h514) hp hnp
  rcases Nat.lt_or_ge k 534 with h534 | h534
  · exact exists_block_514_533 k h514 (Nat.lt_succ_iff.mp h534) hp hnp
  rcases Nat.lt_or_ge k 554 with h554 | h554
  · exact exists_block_534_553 k h534 (Nat.lt_succ_iff.mp h554) hp hnp
  rcases Nat.lt_or_ge k 574 with h574 | h574
  · exact exists_block_554_573 k h554 (Nat.lt_succ_iff.mp h574) hp hnp
  rcases Nat.lt_or_ge k 594 with h594 | h594
  · exact exists_block_574_593 k h574 (Nat.lt_succ_iff.mp h594) hp hnp
  rcases Nat.lt_or_ge k 614 with h614 | h614
  · exact exists_block_594_613 k h594 (Nat.lt_succ_iff.mp h614) hp hnp
  exact exists_block_614_633 k h614 hN hp hnp

def H1 : Prop :=
  ∀ k : ℕ, (6 * k + 1).Prime → 2000 < 6 * k + 1 → k ≤ 633 → ¬ (12 * k + 1).Prime → ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, (6 * k + 1).Prime → 633 < k → ¬ (12 * k + 1).Prime → ∃ a : ℕ, a < k ∧ (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hp hlo hhi hnp
  exact exists_of_range k (by omega) hhi hp hnp

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hp hlo hnp
  rcases Nat.lt_or_ge 633 k with h | h
  · exact h2 k hp h hnp
  · exact h1 k hp hlo h hnp

end OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1_H1_R1
