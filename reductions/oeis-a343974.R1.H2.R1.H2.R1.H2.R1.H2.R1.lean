import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1 at n = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_351 (hnp : ¬ (6 * 351 + 7).Prime) :
    ∃ a b : ℕ, a + b = 351 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_352 (hnp : ¬ (6 * 352 + 7).Prime) :
    ∃ a b : ℕ, a + b = 352 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (hnp : ¬ (6 * 353 + 7).Prime) :
    ∃ a b : ℕ, a + b = 353 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hnp : ¬ (6 * 354 + 7).Prime) :
    ∃ a b : ℕ, a + b = 354 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_355 (hnp : ¬ (6 * 355 + 7).Prime) :
    ∃ a b : ℕ, a + b = 355 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_356 (hnp : ¬ (6 * 356 + 7).Prime) :
    ∃ a b : ℕ, a + b = 356 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_357 (hnp : ¬ (6 * 357 + 7).Prime) :
    ∃ a b : ℕ, a + b = 357 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hnp : ¬ (6 * 358 + 7).Prime) :
    ∃ a b : ℕ, a + b = 358 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 358, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hnp : ¬ (6 * 359 + 7).Prime) :
    ∃ a b : ℕ, a + b = 359 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_360 (hnp : ¬ (6 * 360 + 7).Prime) :
    ∃ a b : ℕ, a + b = 360 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 358, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hnp : ¬ (6 * 361 + 7).Prime) :
    ∃ a b : ℕ, a + b = 361 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 344, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hnp : ¬ (6 * 362 + 7).Prime) :
    ∃ a b : ℕ, a + b = 362 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_363 (hnp : ¬ (6 * 363 + 7).Prime) :
    ∃ a b : ℕ, a + b = 363 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 354, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hnp : ¬ (6 * 364 + 7).Prime) :
    ∃ a b : ℕ, a + b = 364 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 358, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hnp : ¬ (6 * 365 + 7).Prime) :
    ∃ a b : ℕ, a + b = 365 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 356, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hnp : ¬ (6 * 366 + 7).Prime) :
    ∃ a b : ℕ, a + b = 366 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_367 (hnp : ¬ (6 * 367 + 7).Prime) :
    ∃ a b : ℕ, a + b = 367 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hnp : ¬ (6 * 368 + 7).Prime) :
    ∃ a b : ℕ, a + b = 368 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (hnp : ¬ (6 * 369 + 7).Prime) :
    ∃ a b : ℕ, a + b = 369 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_370 (hnp : ¬ (6 * 370 + 7).Prime) :
    ∃ a b : ℕ, a + b = 370 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hnp : ¬ (6 * 371 + 7).Prime) :
    ∃ a b : ℕ, a + b = 371 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hnp : ¬ (6 * 372 + 7).Prime) :
    ∃ a b : ℕ, a + b = 372 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_373 (hnp : ¬ (6 * 373 + 7).Prime) :
    ∃ a b : ℕ, a + b = 373 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hnp : ¬ (6 * 374 + 7).Prime) :
    ∃ a b : ℕ, a + b = 374 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_375 (hnp : ¬ (6 * 375 + 7).Prime) :
    ∃ a b : ℕ, a + b = 375 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hnp : ¬ (6 * 376 + 7).Prime) :
    ∃ a b : ℕ, a + b = 376 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hnp : ¬ (6 * 377 + 7).Prime) :
    ∃ a b : ℕ, a + b = 377 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_378 (hnp : ¬ (6 * 378 + 7).Prime) :
    ∃ a b : ℕ, a + b = 378 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hnp : ¬ (6 * 379 + 7).Prime) :
    ∃ a b : ℕ, a + b = 379 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_380 (hnp : ¬ (6 * 380 + 7).Prime) :
    ∃ a b : ℕ, a + b = 380 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_381 (hnp : ¬ (6 * 381 + 7).Prime) :
    ∃ a b : ℕ, a + b = 381 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_382 (hnp : ¬ (6 * 382 + 7).Prime) :
    ∃ a b : ℕ, a + b = 382 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hnp : ¬ (6 * 383 + 7).Prime) :
    ∃ a b : ℕ, a + b = 383 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hnp : ¬ (6 * 384 + 7).Prime) :
    ∃ a b : ℕ, a + b = 384 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_385 (hnp : ¬ (6 * 385 + 7).Prime) :
    ∃ a b : ℕ, a + b = 385 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (hnp : ¬ (6 * 386 + 7).Prime) :
    ∃ a b : ℕ, a + b = 386 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 384, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hnp : ¬ (6 * 387 + 7).Prime) :
    ∃ a b : ℕ, a + b = 387 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hnp : ¬ (6 * 388 + 7).Prime) :
    ∃ a b : ℕ, a + b = 388 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hnp : ¬ (6 * 389 + 7).Prime) :
    ∃ a b : ℕ, a + b = 389 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_390 (hnp : ¬ (6 * 390 + 7).Prime) :
    ∃ a b : ℕ, a + b = 390 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_391 (hnp : ¬ (6 * 391 + 7).Prime) :
    ∃ a b : ℕ, a + b = 391 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 391, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hnp : ¬ (6 * 392 + 7).Prime) :
    ∃ a b : ℕ, a + b = 392 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hnp : ¬ (6 * 393 + 7).Prime) :
    ∃ a b : ℕ, a + b = 393 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (hnp : ¬ (6 * 394 + 7).Prime) :
    ∃ a b : ℕ, a + b = 394 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_395 (hnp : ¬ (6 * 395 + 7).Prime) :
    ∃ a b : ℕ, a + b = 395 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_396 (hnp : ¬ (6 * 396 + 7).Prime) :
    ∃ a b : ℕ, a + b = 396 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_397 (hnp : ¬ (6 * 397 + 7).Prime) :
    ∃ a b : ℕ, a + b = 397 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_398 (hnp : ¬ (6 * 398 + 7).Prime) :
    ∃ a b : ℕ, a + b = 398 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hnp : ¬ (6 * 399 + 7).Prime) :
    ∃ a b : ℕ, a + b = 399 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hnp : ¬ (6 * 400 + 7).Prime) :
    ∃ a b : ℕ, a + b = 400 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (hnp : ¬ (6 * 401 + 7).Prime) :
    ∃ a b : ℕ, a + b = 401 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hnp : ¬ (6 * 402 + 7).Prime) :
    ∃ a b : ℕ, a + b = 402 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 402, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hnp : ¬ (6 * 403 + 7).Prime) :
    ∃ a b : ℕ, a + b = 403 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 403, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hnp : ¬ (6 * 404 + 7).Prime) :
    ∃ a b : ℕ, a + b = 404 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 403, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hnp : ¬ (6 * 405 + 7).Prime) :
    ∃ a b : ℕ, a + b = 405 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_406 (hnp : ¬ (6 * 406 + 7).Prime) :
    ∃ a b : ℕ, a + b = 406 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hnp : ¬ (6 * 407 + 7).Prime) :
    ∃ a b : ℕ, a + b = 407 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hnp : ¬ (6 * 408 + 7).Prime) :
    ∃ a b : ℕ, a + b = 408 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (hnp : ¬ (6 * 409 + 7).Prime) :
    ∃ a b : ℕ, a + b = 409 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hnp : ¬ (6 * 410 + 7).Prime) :
    ∃ a b : ℕ, a + b = 410 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_411 (hnp : ¬ (6 * 411 + 7).Prime) :
    ∃ a b : ℕ, a + b = 411 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_412 (hnp : ¬ (6 * 412 + 7).Prime) :
    ∃ a b : ℕ, a + b = 412 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hnp : ¬ (6 * 413 + 7).Prime) :
    ∃ a b : ℕ, a + b = 413 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hnp : ¬ (6 * 414 + 7).Prime) :
    ∃ a b : ℕ, a + b = 414 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hnp : ¬ (6 * 415 + 7).Prime) :
    ∃ a b : ℕ, a + b = 415 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (hnp : ¬ (6 * 416 + 7).Prime) :
    ∃ a b : ℕ, a + b = 416 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_417 (hnp : ¬ (6 * 417 + 7).Prime) :
    ∃ a b : ℕ, a + b = 417 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 406, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hnp : ¬ (6 * 418 + 7).Prime) :
    ∃ a b : ℕ, a + b = 418 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 412, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hnp : ¬ (6 * 419 + 7).Prime) :
    ∃ a b : ℕ, a + b = 419 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_420 (hnp : ¬ (6 * 420 + 7).Prime) :
    ∃ a b : ℕ, a + b = 420 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hnp : ¬ (6 * 421 + 7).Prime) :
    ∃ a b : ℕ, a + b = 421 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hnp : ¬ (6 * 422 + 7).Prime) :
    ∃ a b : ℕ, a + b = 422 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_423 (hnp : ¬ (6 * 423 + 7).Prime) :
    ∃ a b : ℕ, a + b = 423 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hnp : ¬ (6 * 424 + 7).Prime) :
    ∃ a b : ℕ, a + b = 424 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_425 (hnp : ¬ (6 * 425 + 7).Prime) :
    ∃ a b : ℕ, a + b = 425 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_426 (hnp : ¬ (6 * 426 + 7).Prime) :
    ∃ a b : ℕ, a + b = 426 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hnp : ¬ (6 * 427 + 7).Prime) :
    ∃ a b : ℕ, a + b = 427 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hnp : ¬ (6 * 428 + 7).Prime) :
    ∃ a b : ℕ, a + b = 428 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hnp : ¬ (6 * 429 + 7).Prime) :
    ∃ a b : ℕ, a + b = 429 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hnp : ¬ (6 * 430 + 7).Prime) :
    ∃ a b : ℕ, a + b = 430 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hnp : ¬ (6 * 431 + 7).Prime) :
    ∃ a b : ℕ, a + b = 431 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_432 (hnp : ¬ (6 * 432 + 7).Prime) :
    ∃ a b : ℕ, a + b = 432 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hnp : ¬ (6 * 433 + 7).Prime) :
    ∃ a b : ℕ, a + b = 433 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hnp : ¬ (6 * 434 + 7).Prime) :
    ∃ a b : ℕ, a + b = 434 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 434, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hnp : ¬ (6 * 435 + 7).Prime) :
    ∃ a b : ℕ, a + b = 435 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_436 (hnp : ¬ (6 * 436 + 7).Prime) :
    ∃ a b : ℕ, a + b = 436 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hnp : ¬ (6 * 437 + 7).Prime) :
    ∃ a b : ℕ, a + b = 437 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 436, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (hnp : ¬ (6 * 438 + 7).Prime) :
    ∃ a b : ℕ, a + b = 438 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hnp : ¬ (6 * 439 + 7).Prime) :
    ∃ a b : ℕ, a + b = 439 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hnp : ¬ (6 * 440 + 7).Prime) :
    ∃ a b : ℕ, a + b = 440 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_441 (hnp : ¬ (6 * 441 + 7).Prime) :
    ∃ a b : ℕ, a + b = 441 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 424, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hnp : ¬ (6 * 442 + 7).Prime) :
    ∃ a b : ℕ, a + b = 442 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_443 (hnp : ¬ (6 * 443 + 7).Prime) :
    ∃ a b : ℕ, a + b = 443 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hnp : ¬ (6 * 444 + 7).Prime) :
    ∃ a b : ℕ, a + b = 444 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_445 (hnp : ¬ (6 * 445 + 7).Prime) :
    ∃ a b : ℕ, a + b = 445 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_446 (hnp : ¬ (6 * 446 + 7).Prime) :
    ∃ a b : ℕ, a + b = 446 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_447 (hnp : ¬ (6 * 447 + 7).Prime) :
    ∃ a b : ℕ, a + b = 447 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_448 (hnp : ¬ (6 * 448 + 7).Prime) :
    ∃ a b : ℕ, a + b = 448 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hnp : ¬ (6 * 449 + 7).Prime) :
    ∃ a b : ℕ, a + b = 449 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hnp : ¬ (6 * 450 + 7).Prime) :
    ∃ a b : ℕ, a + b = 450 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_451 (hnp : ¬ (6 * 451 + 7).Prime) :
    ∃ a b : ℕ, a + b = 451 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_452 (hnp : ¬ (6 * 452 + 7).Prime) :
    ∃ a b : ℕ, a + b = 452 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_453 (hnp : ¬ (6 * 453 + 7).Prime) :
    ∃ a b : ℕ, a + b = 453 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (hnp : ¬ (6 * 454 + 7).Prime) :
    ∃ a b : ℕ, a + b = 454 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_455 (hnp : ¬ (6 * 455 + 7).Prime) :
    ∃ a b : ℕ, a + b = 455 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 454, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hnp : ¬ (6 * 456 + 7).Prime) :
    ∃ a b : ℕ, a + b = 456 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 456, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hnp : ¬ (6 * 457 + 7).Prime) :
    ∃ a b : ℕ, a + b = 457 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_458 (hnp : ¬ (6 * 458 + 7).Prime) :
    ∃ a b : ℕ, a + b = 458 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hnp : ¬ (6 * 459 + 7).Prime) :
    ∃ a b : ℕ, a + b = 459 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 458, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hnp : ¬ (6 * 460 + 7).Prime) :
    ∃ a b : ℕ, a + b = 460 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_461 (hnp : ¬ (6 * 461 + 7).Prime) :
    ∃ a b : ℕ, a + b = 461 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨32, 429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hnp : ¬ (6 * 462 + 7).Prime) :
    ∃ a b : ℕ, a + b = 462 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hnp : ¬ (6 * 463 + 7).Prime) :
    ∃ a b : ℕ, a + b = 463 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hnp : ¬ (6 * 464 + 7).Prime) :
    ∃ a b : ℕ, a + b = 464 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_465 (hnp : ¬ (6 * 465 + 7).Prime) :
    ∃ a b : ℕ, a + b = 465 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_466 (hnp : ¬ (6 * 466 + 7).Prime) :
    ∃ a b : ℕ, a + b = 466 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_467 (hnp : ¬ (6 * 467 + 7).Prime) :
    ∃ a b : ℕ, a + b = 467 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 466, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hnp : ¬ (6 * 468 + 7).Prime) :
    ∃ a b : ℕ, a + b = 468 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 466, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hnp : ¬ (6 * 469 + 7).Prime) :
    ∃ a b : ℕ, a + b = 469 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 469, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hnp : ¬ (6 * 470 + 7).Prime) :
    ∃ a b : ℕ, a + b = 470 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 469, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hnp : ¬ (6 * 471 + 7).Prime) :
    ∃ a b : ℕ, a + b = 471 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_472 (hnp : ¬ (6 * 472 + 7).Prime) :
    ∃ a b : ℕ, a + b = 472 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 472, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hnp : ¬ (6 * 473 + 7).Prime) :
    ∃ a b : ℕ, a + b = 473 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hnp : ¬ (6 * 474 + 7).Prime) :
    ∃ a b : ℕ, a + b = 474 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_475 (hnp : ¬ (6 * 475 + 7).Prime) :
    ∃ a b : ℕ, a + b = 475 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_476 (hnp : ¬ (6 * 476 + 7).Prime) :
    ∃ a b : ℕ, a + b = 476 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hnp : ¬ (6 * 477 + 7).Prime) :
    ∃ a b : ℕ, a + b = 477 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hnp : ¬ (6 * 478 + 7).Prime) :
    ∃ a b : ℕ, a + b = 478 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 476, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hnp : ¬ (6 * 479 + 7).Prime) :
    ∃ a b : ℕ, a + b = 479 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hnp : ¬ (6 * 480 + 7).Prime) :
    ∃ a b : ℕ, a + b = 480 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_481 (hnp : ¬ (6 * 481 + 7).Prime) :
    ∃ a b : ℕ, a + b = 481 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hnp : ¬ (6 * 482 + 7).Prime) :
    ∃ a b : ℕ, a + b = 482 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hnp : ¬ (6 * 483 + 7).Prime) :
    ∃ a b : ℕ, a + b = 483 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hnp : ¬ (6 * 484 + 7).Prime) :
    ∃ a b : ℕ, a + b = 484 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hnp : ¬ (6 * 485 + 7).Prime) :
    ∃ a b : ℕ, a + b = 485 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_486 (hnp : ¬ (6 * 486 + 7).Prime) :
    ∃ a b : ℕ, a + b = 486 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 484, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hnp : ¬ (6 * 487 + 7).Prime) :
    ∃ a b : ℕ, a + b = 487 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hnp : ¬ (6 * 488 + 7).Prime) :
    ∃ a b : ℕ, a + b = 488 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hnp : ¬ (6 * 489 + 7).Prime) :
    ∃ a b : ℕ, a + b = 489 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hnp : ¬ (6 * 490 + 7).Prime) :
    ∃ a b : ℕ, a + b = 490 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hnp : ¬ (6 * 491 + 7).Prime) :
    ∃ a b : ℕ, a + b = 491 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_492 (hnp : ¬ (6 * 492 + 7).Prime) :
    ∃ a b : ℕ, a + b = 492 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 492, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hnp : ¬ (6 * 493 + 7).Prime) :
    ∃ a b : ℕ, a + b = 493 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hnp : ¬ (6 * 494 + 7).Prime) :
    ∃ a b : ℕ, a + b = 494 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_495 (hnp : ¬ (6 * 495 + 7).Prime) :
    ∃ a b : ℕ, a + b = 495 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hnp : ¬ (6 * 496 + 7).Prime) :
    ∃ a b : ℕ, a + b = 496 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (hnp : ¬ (6 * 497 + 7).Prime) :
    ∃ a b : ℕ, a + b = 497 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hnp : ¬ (6 * 498 + 7).Prime) :
    ∃ a b : ℕ, a + b = 498 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 494, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hnp : ¬ (6 * 499 + 7).Prime) :
    ∃ a b : ℕ, a + b = 499 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_500 (hnp : ¬ (6 * 500 + 7).Prime) :
    ∃ a b : ℕ, a + b = 500 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0

private theorem of_range (n : ℕ) (hlo : 351 ≤ n) (hN : n ≤ 500) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n hlo (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451) h0
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476) h0
  exact block_476_500 n h476 hN h0

def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 500 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 500 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 351 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1
