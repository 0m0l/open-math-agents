import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 333 ≤ k ≤ 632 of H2 of oeis-a387947.R1.H2.R1.H1.R1.H2.R1.
  The leftover is the same statement for k > 632.
-/

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_333 (hp : (6 * 333 + 5).Prime) (hnp : ¬ (6 * 333 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 333 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 333 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hp : (6 * 334 + 5).Prime) (hnp : ¬ (6 * 334 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 334 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 334 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : (6 * 335 + 5).Prime) (hnp : ¬ (6 * 335 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 335 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 335 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : (6 * 336 + 5).Prime) (hnp : ¬ (6 * 336 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 336 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 336 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : (6 * 337 + 5).Prime) (hnp : ¬ (6 * 337 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 337 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 337 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_338 (hp : (6 * 338 + 5).Prime) (hnp : ¬ (6 * 338 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 338 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 338 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : (6 * 339 + 5).Prime) (hnp : ¬ (6 * 339 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 339 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 339 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hp : (6 * 340 + 5).Prime) (hnp : ¬ (6 * 340 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 340 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 340 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : (6 * 341 + 5).Prime) (hnp : ¬ (6 * 341 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 341 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 341 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : (6 * 342 + 5).Prime) (hnp : ¬ (6 * 342 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 342 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 342 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : (6 * 343 + 5).Prime) (hnp : ¬ (6 * 343 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 343 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 343 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hp : (6 * 344 + 5).Prime) (hnp : ¬ (6 * 344 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 344 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 344 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hp : (6 * 345 + 5).Prime) (hnp : ¬ (6 * 345 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 345 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 345 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : (6 * 346 + 5).Prime) (hnp : ¬ (6 * 346 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 346 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 346 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_347 (hp : (6 * 347 + 5).Prime) (hnp : ¬ (6 * 347 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 347 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 347 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_348 (hp : (6 * 348 + 5).Prime) (hnp : ¬ (6 * 348 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 348 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 348 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : (6 * 349 + 5).Prime) (hnp : ¬ (6 * 349 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 349 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 349 + 1 - a) + 5).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : (6 * 350 + 5).Prime) (hnp : ¬ (6 * 350 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 350 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 350 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : (6 * 351 + 5).Prime) (hnp : ¬ (6 * 351 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 351 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 351 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_352 (hp : (6 * 352 + 5).Prime) (hnp : ¬ (6 * 352 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 352 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 352 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : (6 * 353 + 5).Prime) (hnp : ¬ (6 * 353 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 353 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 353 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_354 (hp : (6 * 354 + 5).Prime) (hnp : ¬ (6 * 354 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 354 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 354 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_355 (hp : (6 * 355 + 5).Prime) (hnp : ¬ (6 * 355 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 355 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 355 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : (6 * 356 + 5).Prime) (hnp : ¬ (6 * 356 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 356 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 356 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_357 (hp : (6 * 357 + 5).Prime) (hnp : ¬ (6 * 357 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 357 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 357 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : (6 * 358 + 5).Prime) (hnp : ¬ (6 * 358 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 358 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 358 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hp : (6 * 359 + 5).Prime) (hnp : ¬ (6 * 359 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 359 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 359 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_360 (hp : (6 * 360 + 5).Prime) (hnp : ¬ (6 * 360 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 360 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 360 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : (6 * 361 + 5).Prime) (hnp : ¬ (6 * 361 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 361 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 361 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : (6 * 362 + 5).Prime) (hnp : ¬ (6 * 362 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 362 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 362 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : (6 * 363 + 5).Prime) (hnp : ¬ (6 * 363 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 363 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 363 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : (6 * 364 + 5).Prime) (hnp : ¬ (6 * 364 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 364 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 364 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : (6 * 365 + 5).Prime) (hnp : ¬ (6 * 365 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 365 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 365 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : (6 * 366 + 5).Prime) (hnp : ¬ (6 * 366 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 366 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 366 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : (6 * 367 + 5).Prime) (hnp : ¬ (6 * 367 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 367 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 367 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : (6 * 368 + 5).Prime) (hnp : ¬ (6 * 368 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 368 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 368 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (hp : (6 * 369 + 5).Prime) (hnp : ¬ (6 * 369 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 369 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 369 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : (6 * 370 + 5).Prime) (hnp : ¬ (6 * 370 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 370 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 370 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : (6 * 371 + 5).Prime) (hnp : ¬ (6 * 371 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 371 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 371 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : (6 * 372 + 5).Prime) (hnp : ¬ (6 * 372 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 372 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 372 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_373 (hp : (6 * 373 + 5).Prime) (hnp : ¬ (6 * 373 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 373 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 373 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : (6 * 374 + 5).Prime) (hnp : ¬ (6 * 374 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 374 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 374 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : (6 * 375 + 5).Prime) (hnp : ¬ (6 * 375 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 375 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 375 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : (6 * 376 + 5).Prime) (hnp : ¬ (6 * 376 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 376 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 376 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : (6 * 377 + 5).Prime) (hnp : ¬ (6 * 377 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 377 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 377 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_378 (hp : (6 * 378 + 5).Prime) (hnp : ¬ (6 * 378 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 378 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 378 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hp : (6 * 379 + 5).Prime) (hnp : ¬ (6 * 379 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 379 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 379 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_380 (hp : (6 * 380 + 5).Prime) (hnp : ¬ (6 * 380 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 380 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 380 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : (6 * 381 + 5).Prime) (hnp : ¬ (6 * 381 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 381 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 381 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : (6 * 382 + 5).Prime) (hnp : ¬ (6 * 382 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 382 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 382 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hp : (6 * 383 + 5).Prime) (hnp : ¬ (6 * 383 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 383 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 383 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_384 (hp : (6 * 384 + 5).Prime) (hnp : ¬ (6 * 384 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 384 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 384 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_385 (hp : (6 * 385 + 5).Prime) (hnp : ¬ (6 * 385 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 385 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 385 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : (6 * 386 + 5).Prime) (hnp : ¬ (6 * 386 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 386 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 386 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : (6 * 387 + 5).Prime) (hnp : ¬ (6 * 387 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 387 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 387 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : (6 * 388 + 5).Prime) (hnp : ¬ (6 * 388 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 388 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 388 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hp : (6 * 389 + 5).Prime) (hnp : ¬ (6 * 389 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 389 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 389 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_390 (hp : (6 * 390 + 5).Prime) (hnp : ¬ (6 * 390 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 390 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 390 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : (6 * 391 + 5).Prime) (hnp : ¬ (6 * 391 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 391 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 391 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hp : (6 * 392 + 5).Prime) (hnp : ¬ (6 * 392 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 392 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 392 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hp : (6 * 393 + 5).Prime) (hnp : ¬ (6 * 393 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 393 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 393 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : (6 * 394 + 5).Prime) (hnp : ¬ (6 * 394 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 394 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 394 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : (6 * 395 + 5).Prime) (hnp : ¬ (6 * 395 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 395 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 395 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : (6 * 396 + 5).Prime) (hnp : ¬ (6 * 396 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 396 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 396 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_397 (hp : (6 * 397 + 5).Prime) (hnp : ¬ (6 * 397 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 397 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 397 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_398 (hp : (6 * 398 + 5).Prime) (hnp : ¬ (6 * 398 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 398 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 398 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hp : (6 * 399 + 5).Prime) (hnp : ¬ (6 * 399 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 399 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 399 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hp : (6 * 400 + 5).Prime) (hnp : ¬ (6 * 400 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 400 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 400 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : (6 * 401 + 5).Prime) (hnp : ¬ (6 * 401 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 401 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 401 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : (6 * 402 + 5).Prime) (hnp : ¬ (6 * 402 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 402 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 402 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hp : (6 * 403 + 5).Prime) (hnp : ¬ (6 * 403 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 403 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 403 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hp : (6 * 404 + 5).Prime) (hnp : ¬ (6 * 404 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 404 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 404 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : (6 * 405 + 5).Prime) (hnp : ¬ (6 * 405 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 405 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 405 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : (6 * 406 + 5).Prime) (hnp : ¬ (6 * 406 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 406 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 406 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hp : (6 * 407 + 5).Prime) (hnp : ¬ (6 * 407 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 407 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 407 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hp : (6 * 408 + 5).Prime) (hnp : ¬ (6 * 408 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 408 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 408 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : (6 * 409 + 5).Prime) (hnp : ¬ (6 * 409 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 409 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 409 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : (6 * 410 + 5).Prime) (hnp : ¬ (6 * 410 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 410 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 410 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : (6 * 411 + 5).Prime) (hnp : ¬ (6 * 411 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 411 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 411 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : (6 * 412 + 5).Prime) (hnp : ¬ (6 * 412 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 412 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 412 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hp : (6 * 413 + 5).Prime) (hnp : ¬ (6 * 413 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 413 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 413 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : (6 * 414 + 5).Prime) (hnp : ¬ (6 * 414 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 414 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 414 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : (6 * 415 + 5).Prime) (hnp : ¬ (6 * 415 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 415 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 415 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : (6 * 416 + 5).Prime) (hnp : ¬ (6 * 416 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 416 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 416 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : (6 * 417 + 5).Prime) (hnp : ¬ (6 * 417 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 417 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 417 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : (6 * 418 + 5).Prime) (hnp : ¬ (6 * 418 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 418 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 418 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : (6 * 419 + 5).Prime) (hnp : ¬ (6 * 419 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 419 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 419 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_420 (hp : (6 * 420 + 5).Prime) (hnp : ¬ (6 * 420 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 420 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 420 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : (6 * 421 + 5).Prime) (hnp : ¬ (6 * 421 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 421 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 421 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : (6 * 422 + 5).Prime) (hnp : ¬ (6 * 422 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 422 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 422 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : (6 * 423 + 5).Prime) (hnp : ¬ (6 * 423 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 423 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 423 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hp : (6 * 424 + 5).Prime) (hnp : ¬ (6 * 424 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 424 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 424 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_425 (hp : (6 * 425 + 5).Prime) (hnp : ¬ (6 * 425 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 425 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 425 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : (6 * 426 + 5).Prime) (hnp : ¬ (6 * 426 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 426 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 426 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : (6 * 427 + 5).Prime) (hnp : ¬ (6 * 427 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 427 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 427 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : (6 * 428 + 5).Prime) (hnp : ¬ (6 * 428 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 428 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 428 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : (6 * 429 + 5).Prime) (hnp : ¬ (6 * 429 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 429 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 429 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hp : (6 * 430 + 5).Prime) (hnp : ¬ (6 * 430 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 430 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 430 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : (6 * 431 + 5).Prime) (hnp : ¬ (6 * 431 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 431 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 431 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_432 (hp : (6 * 432 + 5).Prime) (hnp : ¬ (6 * 432 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 432 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 432 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : (6 * 433 + 5).Prime) (hnp : ¬ (6 * 433 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 433 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 433 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_434 (hp : (6 * 434 + 5).Prime) (hnp : ¬ (6 * 434 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 434 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 434 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hp : (6 * 435 + 5).Prime) (hnp : ¬ (6 * 435 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 435 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 435 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : (6 * 436 + 5).Prime) (hnp : ¬ (6 * 436 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 436 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 436 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hp : (6 * 437 + 5).Prime) (hnp : ¬ (6 * 437 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 437 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 437 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : (6 * 438 + 5).Prime) (hnp : ¬ (6 * 438 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 438 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 438 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hp : (6 * 439 + 5).Prime) (hnp : ¬ (6 * 439 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 439 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 439 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_440 (hp : (6 * 440 + 5).Prime) (hnp : ¬ (6 * 440 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 440 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 440 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : (6 * 441 + 5).Prime) (hnp : ¬ (6 * 441 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 441 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 441 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : (6 * 442 + 5).Prime) (hnp : ¬ (6 * 442 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 442 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 442 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_443 (hp : (6 * 443 + 5).Prime) (hnp : ¬ (6 * 443 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 443 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 443 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : (6 * 444 + 5).Prime) (hnp : ¬ (6 * 444 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 444 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 444 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : (6 * 445 + 5).Prime) (hnp : ¬ (6 * 445 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 445 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 445 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : (6 * 446 + 5).Prime) (hnp : ¬ (6 * 446 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 446 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 446 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : (6 * 447 + 5).Prime) (hnp : ¬ (6 * 447 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 447 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 447 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_448 (hp : (6 * 448 + 5).Prime) (hnp : ¬ (6 * 448 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 448 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 448 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hp : (6 * 449 + 5).Prime) (hnp : ¬ (6 * 449 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 449 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 449 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : (6 * 450 + 5).Prime) (hnp : ¬ (6 * 450 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 450 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 450 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : (6 * 451 + 5).Prime) (hnp : ¬ (6 * 451 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 451 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 451 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_452 (hp : (6 * 452 + 5).Prime) (hnp : ¬ (6 * 452 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 452 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 452 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : (6 * 453 + 5).Prime) (hnp : ¬ (6 * 453 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 453 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 453 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : (6 * 454 + 5).Prime) (hnp : ¬ (6 * 454 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 454 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 454 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_455 (hp : (6 * 455 + 5).Prime) (hnp : ¬ (6 * 455 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 455 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 455 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : (6 * 456 + 5).Prime) (hnp : ¬ (6 * 456 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 456 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 456 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hp : (6 * 457 + 5).Prime) (hnp : ¬ (6 * 457 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 457 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 457 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_458 (hp : (6 * 458 + 5).Prime) (hnp : ¬ (6 * 458 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 458 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 458 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hp : (6 * 459 + 5).Prime) (hnp : ¬ (6 * 459 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 459 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 459 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : (6 * 460 + 5).Prime) (hnp : ¬ (6 * 460 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 460 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 460 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : (6 * 461 + 5).Prime) (hnp : ¬ (6 * 461 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 461 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 461 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_462 (hp : (6 * 462 + 5).Prime) (hnp : ¬ (6 * 462 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 462 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 462 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hp : (6 * 463 + 5).Prime) (hnp : ¬ (6 * 463 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 463 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 463 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_464 (hp : (6 * 464 + 5).Prime) (hnp : ¬ (6 * 464 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 464 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 464 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_465 (hp : (6 * 465 + 5).Prime) (hnp : ¬ (6 * 465 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 465 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 465 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : (6 * 466 + 5).Prime) (hnp : ¬ (6 * 466 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 466 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 466 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_467 (hp : (6 * 467 + 5).Prime) (hnp : ¬ (6 * 467 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 467 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 467 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_468 (hp : (6 * 468 + 5).Prime) (hnp : ¬ (6 * 468 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 468 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 468 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : (6 * 469 + 5).Prime) (hnp : ¬ (6 * 469 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 469 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 469 + 1 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hp : (6 * 470 + 5).Prime) (hnp : ¬ (6 * 470 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 470 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 470 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : (6 * 471 + 5).Prime) (hnp : ¬ (6 * 471 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 471 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 471 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : (6 * 472 + 5).Prime) (hnp : ¬ (6 * 472 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 472 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 472 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hp : (6 * 473 + 5).Prime) (hnp : ¬ (6 * 473 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 473 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 473 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hp : (6 * 474 + 5).Prime) (hnp : ¬ (6 * 474 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 474 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 474 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : (6 * 475 + 5).Prime) (hnp : ¬ (6 * 475 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 475 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 475 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : (6 * 476 + 5).Prime) (hnp : ¬ (6 * 476 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 476 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 476 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hp : (6 * 477 + 5).Prime) (hnp : ¬ (6 * 477 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 477 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 477 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : (6 * 478 + 5).Prime) (hnp : ¬ (6 * 478 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 478 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 478 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : (6 * 479 + 5).Prime) (hnp : ¬ (6 * 479 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 479 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 479 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : (6 * 480 + 5).Prime) (hnp : ¬ (6 * 480 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 480 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 480 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : (6 * 481 + 5).Prime) (hnp : ¬ (6 * 481 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 481 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 481 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : (6 * 482 + 5).Prime) (hnp : ¬ (6 * 482 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 482 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 482 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hp : (6 * 483 + 5).Prime) (hnp : ¬ (6 * 483 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 483 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 483 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hp : (6 * 484 + 5).Prime) (hnp : ¬ (6 * 484 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 484 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 484 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hp : (6 * 485 + 5).Prime) (hnp : ¬ (6 * 485 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 485 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 485 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : (6 * 486 + 5).Prime) (hnp : ¬ (6 * 486 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 486 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 486 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : (6 * 487 + 5).Prime) (hnp : ¬ (6 * 487 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 487 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 487 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : (6 * 488 + 5).Prime) (hnp : ¬ (6 * 488 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 488 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 488 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : (6 * 489 + 5).Prime) (hnp : ¬ (6 * 489 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 489 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 489 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hp : (6 * 490 + 5).Prime) (hnp : ¬ (6 * 490 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 490 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 490 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : (6 * 491 + 5).Prime) (hnp : ¬ (6 * 491 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 491 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 491 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_492 (hp : (6 * 492 + 5).Prime) (hnp : ¬ (6 * 492 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 492 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 492 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hp : (6 * 493 + 5).Prime) (hnp : ¬ (6 * 493 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 493 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 493 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hp : (6 * 494 + 5).Prime) (hnp : ¬ (6 * 494 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 494 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 494 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_495 (hp : (6 * 495 + 5).Prime) (hnp : ¬ (6 * 495 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 495 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 495 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : (6 * 496 + 5).Prime) (hnp : ¬ (6 * 496 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 496 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 496 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : (6 * 497 + 5).Prime) (hnp : ¬ (6 * 497 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 497 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 497 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : (6 * 498 + 5).Prime) (hnp : ¬ (6 * 498 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 498 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 498 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : (6 * 499 + 5).Prime) (hnp : ¬ (6 * 499 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 499 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 499 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_500 (hp : (6 * 500 + 5).Prime) (hnp : ¬ (6 * 500 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 500 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 500 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : (6 * 501 + 5).Prime) (hnp : ¬ (6 * 501 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 501 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 501 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hp : (6 * 502 + 5).Prime) (hnp : ¬ (6 * 502 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 502 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 502 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : (6 * 503 + 5).Prime) (hnp : ¬ (6 * 503 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 503 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 503 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : (6 * 504 + 5).Prime) (hnp : ¬ (6 * 504 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 504 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 504 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : (6 * 505 + 5).Prime) (hnp : ¬ (6 * 505 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 505 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 505 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : (6 * 506 + 5).Prime) (hnp : ¬ (6 * 506 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 506 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 506 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hp : (6 * 507 + 5).Prime) (hnp : ¬ (6 * 507 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 507 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 507 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : (6 * 508 + 5).Prime) (hnp : ¬ (6 * 508 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 508 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 508 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : (6 * 509 + 5).Prime) (hnp : ¬ (6 * 509 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 509 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 509 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_510 (hp : (6 * 510 + 5).Prime) (hnp : ¬ (6 * 510 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 510 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 510 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : (6 * 511 + 5).Prime) (hnp : ¬ (6 * 511 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 511 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 511 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : (6 * 512 + 5).Prime) (hnp : ¬ (6 * 512 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 512 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 512 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : (6 * 513 + 5).Prime) (hnp : ¬ (6 * 513 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 513 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 513 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hp : (6 * 514 + 5).Prime) (hnp : ¬ (6 * 514 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 514 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 514 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hp : (6 * 515 + 5).Prime) (hnp : ¬ (6 * 515 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 515 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 515 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : (6 * 516 + 5).Prime) (hnp : ¬ (6 * 516 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 516 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 516 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : (6 * 517 + 5).Prime) (hnp : ¬ (6 * 517 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 517 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 517 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : (6 * 518 + 5).Prime) (hnp : ¬ (6 * 518 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 518 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 518 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : (6 * 519 + 5).Prime) (hnp : ¬ (6 * 519 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 519 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 519 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_520 (hp : (6 * 520 + 5).Prime) (hnp : ¬ (6 * 520 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 520 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 520 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : (6 * 521 + 5).Prime) (hnp : ¬ (6 * 521 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 521 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 521 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_522 (hp : (6 * 522 + 5).Prime) (hnp : ¬ (6 * 522 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 522 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 522 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hp : (6 * 523 + 5).Prime) (hnp : ¬ (6 * 523 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 523 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 523 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_524 (hp : (6 * 524 + 5).Prime) (hnp : ¬ (6 * 524 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 524 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 524 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : (6 * 525 + 5).Prime) (hnp : ¬ (6 * 525 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 525 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 525 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : (6 * 526 + 5).Prime) (hnp : ¬ (6 * 526 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 526 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 526 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : (6 * 527 + 5).Prime) (hnp : ¬ (6 * 527 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 527 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 527 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_528 (hp : (6 * 528 + 5).Prime) (hnp : ¬ (6 * 528 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 528 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 528 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : (6 * 529 + 5).Prime) (hnp : ¬ (6 * 529 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 529 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 529 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : (6 * 530 + 5).Prime) (hnp : ¬ (6 * 530 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 530 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 530 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : (6 * 531 + 5).Prime) (hnp : ¬ (6 * 531 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 531 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 531 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hp : (6 * 532 + 5).Prime) (hnp : ¬ (6 * 532 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 532 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 532 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : (6 * 533 + 5).Prime) (hnp : ¬ (6 * 533 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 533 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 533 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hp : (6 * 534 + 5).Prime) (hnp : ¬ (6 * 534 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 534 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 534 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hp : (6 * 535 + 5).Prime) (hnp : ¬ (6 * 535 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 535 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 535 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : (6 * 536 + 5).Prime) (hnp : ¬ (6 * 536 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 536 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 536 + 1 - a) + 5).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hp : (6 * 537 + 5).Prime) (hnp : ¬ (6 * 537 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 537 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 537 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : (6 * 538 + 5).Prime) (hnp : ¬ (6 * 538 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 538 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 538 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : (6 * 539 + 5).Prime) (hnp : ¬ (6 * 539 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 539 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 539 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : (6 * 540 + 5).Prime) (hnp : ¬ (6 * 540 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 540 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 540 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : (6 * 541 + 5).Prime) (hnp : ¬ (6 * 541 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 541 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 541 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_542 (hp : (6 * 542 + 5).Prime) (hnp : ¬ (6 * 542 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 542 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 542 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_543 (hp : (6 * 543 + 5).Prime) (hnp : ¬ (6 * 543 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 543 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 543 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : (6 * 544 + 5).Prime) (hnp : ¬ (6 * 544 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 544 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 544 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : (6 * 545 + 5).Prime) (hnp : ¬ (6 * 545 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 545 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 545 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : (6 * 546 + 5).Prime) (hnp : ¬ (6 * 546 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 546 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 546 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : (6 * 547 + 5).Prime) (hnp : ¬ (6 * 547 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 547 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 547 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_548 (hp : (6 * 548 + 5).Prime) (hnp : ¬ (6 * 548 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 548 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 548 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : (6 * 549 + 5).Prime) (hnp : ¬ (6 * 549 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 549 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 549 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_550 (hp : (6 * 550 + 5).Prime) (hnp : ¬ (6 * 550 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 550 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 550 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : (6 * 551 + 5).Prime) (hnp : ¬ (6 * 551 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 551 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 551 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : (6 * 552 + 5).Prime) (hnp : ¬ (6 * 552 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 552 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 552 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : (6 * 553 + 5).Prime) (hnp : ¬ (6 * 553 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 553 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 553 + 1 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hp : (6 * 554 + 5).Prime) (hnp : ¬ (6 * 554 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 554 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 554 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_555 (hp : (6 * 555 + 5).Prime) (hnp : ¬ (6 * 555 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 555 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 555 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : (6 * 556 + 5).Prime) (hnp : ¬ (6 * 556 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 556 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 556 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : (6 * 557 + 5).Prime) (hnp : ¬ (6 * 557 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 557 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 557 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hp : (6 * 558 + 5).Prime) (hnp : ¬ (6 * 558 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 558 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 558 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : (6 * 559 + 5).Prime) (hnp : ¬ (6 * 559 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 559 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 559 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_560 (hp : (6 * 560 + 5).Prime) (hnp : ¬ (6 * 560 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 560 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 560 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : (6 * 561 + 5).Prime) (hnp : ¬ (6 * 561 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 561 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 561 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_562 (hp : (6 * 562 + 5).Prime) (hnp : ¬ (6 * 562 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 562 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 562 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : (6 * 563 + 5).Prime) (hnp : ¬ (6 * 563 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 563 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 563 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_564 (hp : (6 * 564 + 5).Prime) (hnp : ¬ (6 * 564 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 564 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 564 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_565 (hp : (6 * 565 + 5).Prime) (hnp : ¬ (6 * 565 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 565 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 565 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : (6 * 566 + 5).Prime) (hnp : ¬ (6 * 566 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 566 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 566 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : (6 * 567 + 5).Prime) (hnp : ¬ (6 * 567 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 567 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 567 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hp : (6 * 568 + 5).Prime) (hnp : ¬ (6 * 568 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 568 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 568 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hp : (6 * 569 + 5).Prime) (hnp : ¬ (6 * 569 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 569 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 569 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_570 (hp : (6 * 570 + 5).Prime) (hnp : ¬ (6 * 570 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 570 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 570 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : (6 * 571 + 5).Prime) (hnp : ¬ (6 * 571 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 571 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 571 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_572 (hp : (6 * 572 + 5).Prime) (hnp : ¬ (6 * 572 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 572 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 572 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : (6 * 573 + 5).Prime) (hnp : ¬ (6 * 573 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 573 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 573 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : (6 * 574 + 5).Prime) (hnp : ¬ (6 * 574 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 574 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 574 + 1 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hp : (6 * 575 + 5).Prime) (hnp : ¬ (6 * 575 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 575 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 575 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : (6 * 576 + 5).Prime) (hnp : ¬ (6 * 576 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 576 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 576 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_577 (hp : (6 * 577 + 5).Prime) (hnp : ¬ (6 * 577 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 577 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 577 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_578 (hp : (6 * 578 + 5).Prime) (hnp : ¬ (6 * 578 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 578 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 578 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : (6 * 579 + 5).Prime) (hnp : ¬ (6 * 579 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 579 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 579 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : (6 * 580 + 5).Prime) (hnp : ¬ (6 * 580 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 580 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 580 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : (6 * 581 + 5).Prime) (hnp : ¬ (6 * 581 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 581 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 581 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hp : (6 * 582 + 5).Prime) (hnp : ¬ (6 * 582 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 582 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 582 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : (6 * 583 + 5).Prime) (hnp : ¬ (6 * 583 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 583 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 583 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : (6 * 584 + 5).Prime) (hnp : ¬ (6 * 584 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 584 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 584 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : (6 * 585 + 5).Prime) (hnp : ¬ (6 * 585 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 585 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 585 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : (6 * 586 + 5).Prime) (hnp : ¬ (6 * 586 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 586 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 586 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : (6 * 587 + 5).Prime) (hnp : ¬ (6 * 587 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 587 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 587 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_588 (hp : (6 * 588 + 5).Prime) (hnp : ¬ (6 * 588 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 588 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 588 + 1 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hp : (6 * 589 + 5).Prime) (hnp : ¬ (6 * 589 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 589 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 589 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_590 (hp : (6 * 590 + 5).Prime) (hnp : ¬ (6 * 590 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 590 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 590 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : (6 * 591 + 5).Prime) (hnp : ¬ (6 * 591 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 591 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 591 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : (6 * 592 + 5).Prime) (hnp : ¬ (6 * 592 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 592 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 592 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_593 (hp : (6 * 593 + 5).Prime) (hnp : ¬ (6 * 593 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 593 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 593 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_594 (hp : (6 * 594 + 5).Prime) (hnp : ¬ (6 * 594 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 594 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 594 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : (6 * 595 + 5).Prime) (hnp : ¬ (6 * 595 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 595 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 595 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : (6 * 596 + 5).Prime) (hnp : ¬ (6 * 596 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 596 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 596 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_597 (hp : (6 * 597 + 5).Prime) (hnp : ¬ (6 * 597 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 597 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 597 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : (6 * 598 + 5).Prime) (hnp : ¬ (6 * 598 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 598 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 598 + 1 - a) + 5).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hp : (6 * 599 + 5).Prime) (hnp : ¬ (6 * 599 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 599 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 599 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_600 (hp : (6 * 600 + 5).Prime) (hnp : ¬ (6 * 600 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 600 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 600 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_601 (hp : (6 * 601 + 5).Prime) (hnp : ¬ (6 * 601 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 601 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 601 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_602 (hp : (6 * 602 + 5).Prime) (hnp : ¬ (6 * 602 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 602 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 602 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hp : (6 * 603 + 5).Prime) (hnp : ¬ (6 * 603 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 603 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 603 + 1 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hp : (6 * 604 + 5).Prime) (hnp : ¬ (6 * 604 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 604 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 604 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : (6 * 605 + 5).Prime) (hnp : ¬ (6 * 605 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 605 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 605 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : (6 * 606 + 5).Prime) (hnp : ¬ (6 * 606 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 606 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 606 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_607 (hp : (6 * 607 + 5).Prime) (hnp : ¬ (6 * 607 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 607 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 607 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_608 (hp : (6 * 608 + 5).Prime) (hnp : ¬ (6 * 608 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 608 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 608 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : (6 * 609 + 5).Prime) (hnp : ¬ (6 * 609 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 609 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 609 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hp : (6 * 610 + 5).Prime) (hnp : ¬ (6 * 610 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 610 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 610 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : (6 * 611 + 5).Prime) (hnp : ¬ (6 * 611 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 611 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 611 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_612 (hp : (6 * 612 + 5).Prime) (hnp : ¬ (6 * 612 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 612 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 612 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hp : (6 * 613 + 5).Prime) (hnp : ¬ (6 * 613 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 613 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 613 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_614 (hp : (6 * 614 + 5).Prime) (hnp : ¬ (6 * 614 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 614 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 614 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : (6 * 615 + 5).Prime) (hnp : ¬ (6 * 615 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 615 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 615 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : (6 * 616 + 5).Prime) (hnp : ¬ (6 * 616 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 616 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 616 + 1 - a) + 5).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hp : (6 * 617 + 5).Prime) (hnp : ¬ (6 * 617 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 617 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 617 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_618 (hp : (6 * 618 + 5).Prime) (hnp : ¬ (6 * 618 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 618 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 618 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_619 (hp : (6 * 619 + 5).Prime) (hnp : ¬ (6 * 619 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 619 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 619 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hp : (6 * 620 + 5).Prime) (hnp : ¬ (6 * 620 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 620 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 620 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : (6 * 621 + 5).Prime) (hnp : ¬ (6 * 621 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 621 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 621 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : (6 * 622 + 5).Prime) (hnp : ¬ (6 * 622 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 622 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 622 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : (6 * 623 + 5).Prime) (hnp : ¬ (6 * 623 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 623 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 623 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : (6 * 624 + 5).Prime) (hnp : ¬ (6 * 624 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 624 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 624 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : (6 * 625 + 5).Prime) (hnp : ¬ (6 * 625 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 625 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 625 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : (6 * 626 + 5).Prime) (hnp : ¬ (6 * 626 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 626 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 626 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hp : (6 * 627 + 5).Prime) (hnp : ¬ (6 * 627 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 627 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 627 + 1 - a) + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_628 (hp : (6 * 628 + 5).Prime) (hnp : ¬ (6 * 628 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 628 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 628 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : (6 * 629 + 5).Prime) (hnp : ¬ (6 * 629 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 629 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 629 + 1 - a) + 5).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hp : (6 * 630 + 5).Prime) (hnp : ¬ (6 * 630 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 630 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 630 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_631 (hp : (6 * 631 + 5).Prime) (hnp : ¬ (6 * 631 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 631 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 631 + 1 - a) + 5).Prime :=
  absurd hp (by norm_num)
private theorem exists_632 (hp : (6 * 632 + 5).Prime) (hnp : ¬ (6 * 632 + 7).Prime) : ∃ a : ℕ, a ≤ 2 * 632 + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * 632 + 1 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_333_352 (k : ℕ) (hlo : 333 ≤ k) (hhi : k ≤ 352) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_333 hp hnp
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
private theorem exists_block_353_372 (k : ℕ) (hlo : 353 ≤ k) (hhi : k ≤ 372) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_353 hp hnp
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
private theorem exists_block_373_392 (k : ℕ) (hlo : 373 ≤ k) (hhi : k ≤ 392) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_373 hp hnp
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
private theorem exists_block_393_412 (k : ℕ) (hlo : 393 ≤ k) (hhi : k ≤ 412) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_393 hp hnp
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
private theorem exists_block_413_432 (k : ℕ) (hlo : 413 ≤ k) (hhi : k ≤ 432) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_413 hp hnp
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
private theorem exists_block_433_452 (k : ℕ) (hlo : 433 ≤ k) (hhi : k ≤ 452) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_433 hp hnp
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
private theorem exists_block_453_472 (k : ℕ) (hlo : 453 ≤ k) (hhi : k ≤ 472) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_453 hp hnp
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
private theorem exists_block_473_492 (k : ℕ) (hlo : 473 ≤ k) (hhi : k ≤ 492) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_473 hp hnp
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
private theorem exists_block_493_512 (k : ℕ) (hlo : 493 ≤ k) (hhi : k ≤ 512) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_493 hp hnp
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
private theorem exists_block_513_532 (k : ℕ) (hlo : 513 ≤ k) (hhi : k ≤ 532) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_513 hp hnp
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
private theorem exists_block_533_552 (k : ℕ) (hlo : 533 ≤ k) (hhi : k ≤ 552) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_533 hp hnp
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
private theorem exists_block_553_572 (k : ℕ) (hlo : 553 ≤ k) (hhi : k ≤ 572) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_553 hp hnp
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
private theorem exists_block_573_592 (k : ℕ) (hlo : 573 ≤ k) (hhi : k ≤ 592) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_573 hp hnp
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
private theorem exists_block_593_612 (k : ℕ) (hlo : 593 ≤ k) (hhi : k ≤ 612) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_593 hp hnp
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
private theorem exists_block_613_632 (k : ℕ) (hlo : 613 ≤ k) (hhi : k ≤ 632) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  interval_cases k
  · exact exists_613 hp hnp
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

private theorem exists_of_range (k : ℕ) (hlo : 333 ≤ k) (hN : k ≤ 632) (hp : (6 * k + 5).Prime) (hnp : ¬ (6 * k + 7).Prime) :
    ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 353 with h353 | h353
  · exact exists_block_333_352 k hlo (Nat.lt_succ_iff.mp h353) hp hnp
  rcases Nat.lt_or_ge k 373 with h373 | h373
  · exact exists_block_353_372 k h353 (Nat.lt_succ_iff.mp h373) hp hnp
  rcases Nat.lt_or_ge k 393 with h393 | h393
  · exact exists_block_373_392 k h373 (Nat.lt_succ_iff.mp h393) hp hnp
  rcases Nat.lt_or_ge k 413 with h413 | h413
  · exact exists_block_393_412 k h393 (Nat.lt_succ_iff.mp h413) hp hnp
  rcases Nat.lt_or_ge k 433 with h433 | h433
  · exact exists_block_413_432 k h413 (Nat.lt_succ_iff.mp h433) hp hnp
  rcases Nat.lt_or_ge k 453 with h453 | h453
  · exact exists_block_433_452 k h433 (Nat.lt_succ_iff.mp h453) hp hnp
  rcases Nat.lt_or_ge k 473 with h473 | h473
  · exact exists_block_453_472 k h453 (Nat.lt_succ_iff.mp h473) hp hnp
  rcases Nat.lt_or_ge k 493 with h493 | h493
  · exact exists_block_473_492 k h473 (Nat.lt_succ_iff.mp h493) hp hnp
  rcases Nat.lt_or_ge k 513 with h513 | h513
  · exact exists_block_493_512 k h493 (Nat.lt_succ_iff.mp h513) hp hnp
  rcases Nat.lt_or_ge k 533 with h533 | h533
  · exact exists_block_513_532 k h513 (Nat.lt_succ_iff.mp h533) hp hnp
  rcases Nat.lt_or_ge k 553 with h553 | h553
  · exact exists_block_533_552 k h533 (Nat.lt_succ_iff.mp h553) hp hnp
  rcases Nat.lt_or_ge k 573 with h573 | h573
  · exact exists_block_553_572 k h553 (Nat.lt_succ_iff.mp h573) hp hnp
  rcases Nat.lt_or_ge k 593 with h593 | h593
  · exact exists_block_573_592 k h573 (Nat.lt_succ_iff.mp h593) hp hnp
  rcases Nat.lt_or_ge k 613 with h613 | h613
  · exact exists_block_593_612 k h593 (Nat.lt_succ_iff.mp h613) hp hnp
  exact exists_block_613_632 k h613 hN hp hnp

def H1 : Prop :=
  ∀ k : ℕ, (6 * k + 5).Prime → 2000 < 6 * k + 5 → k ≤ 632 → ¬ (6 * k + 7).Prime → ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime

def H2 : Prop :=
  ∀ k : ℕ, (6 * k + 5).Prime → 632 < k → ¬ (6 * k + 7).Prime → ∃ a : ℕ, a ≤ 2 * k + 1 ∧ (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hp hlo hhi hnp
  exact exists_of_range k (by omega) hhi hp hnp

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hp hlo hnp
  rcases Nat.lt_or_ge 632 k with h | h
  · exact h2 k hp h hnp
  · exact h1 k hp hlo h hnp

end OMA.R_oeis_a387947_R1_H2_R1_H1_R1_H2_R1_H2_R1
