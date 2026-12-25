import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092951.R1.H1.R1.H1.R1.H2.R1.H2.R1 at n = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_351 (he : 351 % 2 = 0) (hc : ¬ Nat.Prime (2 * 351 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 351 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 351 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_352 (he : 352 % 2 = 0) (hc : ¬ Nat.Prime (2 * 352 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 352 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 352 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : 353 % 2 = 0) (hc : ¬ Nat.Prime (2 * 353 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 353 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 353 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_354 (he : 354 % 2 = 0) (hc : ¬ Nat.Prime (2 * 354 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 354 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 354 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_355 (he : 355 % 2 = 0) (hc : ¬ Nat.Prime (2 * 355 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 355 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 355 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_356 (he : 356 % 2 = 0) (hc : ¬ Nat.Prime (2 * 356 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 356 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 356 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : 357 % 2 = 0) (hc : ¬ Nat.Prime (2 * 357 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 357 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 357 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_358 (he : 358 % 2 = 0) (hc : ¬ Nat.Prime (2 * 358 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 358 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 358 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : 359 % 2 = 0) (hc : ¬ Nat.Prime (2 * 359 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 359 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 359 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_360 (he : 360 % 2 = 0) (hc : ¬ Nat.Prime (2 * 360 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 360 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 360 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (he : 361 % 2 = 0) (hc : ¬ Nat.Prime (2 * 361 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 361 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 361 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_362 (he : 362 % 2 = 0) (hc : ¬ Nat.Prime (2 * 362 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 362 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 362 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : 363 % 2 = 0) (hc : ¬ Nat.Prime (2 * 363 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 363 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 363 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_364 (he : 364 % 2 = 0) (hc : ¬ Nat.Prime (2 * 364 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 364 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 364 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (he : 365 % 2 = 0) (hc : ¬ Nat.Prime (2 * 365 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 365 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 365 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_366 (he : 366 % 2 = 0) (hc : ¬ Nat.Prime (2 * 366 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 366 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 366 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_367 (he : 367 % 2 = 0) (hc : ¬ Nat.Prime (2 * 367 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 367 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 367 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_368 (he : 368 % 2 = 0) (hc : ¬ Nat.Prime (2 * 368 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 368 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 368 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (he : 369 % 2 = 0) (hc : ¬ Nat.Prime (2 * 369 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 369 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 369 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_370 (he : 370 % 2 = 0) (hc : ¬ Nat.Prime (2 * 370 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 370 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 370 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (he : 371 % 2 = 0) (hc : ¬ Nat.Prime (2 * 371 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 371 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 371 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_372 (he : 372 % 2 = 0) (hc : ¬ Nat.Prime (2 * 372 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 372 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 372 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (he : 373 % 2 = 0) (hc : ¬ Nat.Prime (2 * 373 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 373 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 373 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_374 (he : 374 % 2 = 0) (hc : ¬ Nat.Prime (2 * 374 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 374 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 374 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (he : 375 % 2 = 0) (hc : ¬ Nat.Prime (2 * 375 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 375 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 375 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_376 (he : 376 % 2 = 0) (hc : ¬ Nat.Prime (2 * 376 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 376 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 376 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (he : 377 % 2 = 0) (hc : ¬ Nat.Prime (2 * 377 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 377 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 377 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_378 (he : 378 % 2 = 0) (hc : ¬ Nat.Prime (2 * 378 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 378 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 378 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_379 (he : 379 % 2 = 0) (hc : ¬ Nat.Prime (2 * 379 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 379 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 379 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_380 (he : 380 % 2 = 0) (hc : ¬ Nat.Prime (2 * 380 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 380 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 380 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_381 (he : 381 % 2 = 0) (hc : ¬ Nat.Prime (2 * 381 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 381 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 381 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_382 (he : 382 % 2 = 0) (hc : ¬ Nat.Prime (2 * 382 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 382 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 382 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (he : 383 % 2 = 0) (hc : ¬ Nat.Prime (2 * 383 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 383 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 383 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_384 (he : 384 % 2 = 0) (hc : ¬ Nat.Prime (2 * 384 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 384 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 384 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_385 (he : 385 % 2 = 0) (hc : ¬ Nat.Prime (2 * 385 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 385 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 385 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_386 (he : 386 % 2 = 0) (hc : ¬ Nat.Prime (2 * 386 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 386 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 386 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_387 (he : 387 % 2 = 0) (hc : ¬ Nat.Prime (2 * 387 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 387 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 387 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_388 (he : 388 % 2 = 0) (hc : ¬ Nat.Prime (2 * 388 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 388 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 388 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (he : 389 % 2 = 0) (hc : ¬ Nat.Prime (2 * 389 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 389 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 389 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_390 (he : 390 % 2 = 0) (hc : ¬ Nat.Prime (2 * 390 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 390 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 390 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (he : 391 % 2 = 0) (hc : ¬ Nat.Prime (2 * 391 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 391 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 391 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_392 (he : 392 % 2 = 0) (hc : ¬ Nat.Prime (2 * 392 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 392 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 392 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (he : 393 % 2 = 0) (hc : ¬ Nat.Prime (2 * 393 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 393 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 393 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_394 (he : 394 % 2 = 0) (hc : ¬ Nat.Prime (2 * 394 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 394 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 394 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (he : 395 % 2 = 0) (hc : ¬ Nat.Prime (2 * 395 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 395 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 395 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_396 (he : 396 % 2 = 0) (hc : ¬ Nat.Prime (2 * 396 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 396 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 396 + k ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (he : 397 % 2 = 0) (hc : ¬ Nat.Prime (2 * 397 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 397 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 397 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_398 (he : 398 % 2 = 0) (hc : ¬ Nat.Prime (2 * 398 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 398 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 398 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_399 (he : 399 % 2 = 0) (hc : ¬ Nat.Prime (2 * 399 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 399 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 399 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_400 (he : 400 % 2 = 0) (hc : ¬ Nat.Prime (2 * 400 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 400 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 400 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (he : 401 % 2 = 0) (hc : ¬ Nat.Prime (2 * 401 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 401 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 401 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_402 (he : 402 % 2 = 0) (hc : ¬ Nat.Prime (2 * 402 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 402 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 402 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : 403 % 2 = 0) (hc : ¬ Nat.Prime (2 * 403 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 403 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 403 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_404 (he : 404 % 2 = 0) (hc : ¬ Nat.Prime (2 * 404 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 404 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 404 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_405 (he : 405 % 2 = 0) (hc : ¬ Nat.Prime (2 * 405 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 405 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 405 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_406 (he : 406 % 2 = 0) (hc : ¬ Nat.Prime (2 * 406 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 406 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 406 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (he : 407 % 2 = 0) (hc : ¬ Nat.Prime (2 * 407 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 407 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 407 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_408 (he : 408 % 2 = 0) (hc : ¬ Nat.Prime (2 * 408 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 408 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 408 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : 409 % 2 = 0) (hc : ¬ Nat.Prime (2 * 409 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 409 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 409 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_410 (he : 410 % 2 = 0) (hc : ¬ Nat.Prime (2 * 410 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 410 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 410 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_411 (he : 411 % 2 = 0) (hc : ¬ Nat.Prime (2 * 411 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 411 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 411 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_412 (he : 412 % 2 = 0) (hc : ¬ Nat.Prime (2 * 412 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 412 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 412 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (he : 413 % 2 = 0) (hc : ¬ Nat.Prime (2 * 413 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 413 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 413 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_414 (he : 414 % 2 = 0) (hc : ¬ Nat.Prime (2 * 414 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 414 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 414 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_415 (he : 415 % 2 = 0) (hc : ¬ Nat.Prime (2 * 415 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 415 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 415 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_416 (he : 416 % 2 = 0) (hc : ¬ Nat.Prime (2 * 416 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 416 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 416 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : 417 % 2 = 0) (hc : ¬ Nat.Prime (2 * 417 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 417 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 417 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_418 (he : 418 % 2 = 0) (hc : ¬ Nat.Prime (2 * 418 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 418 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 418 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : 419 % 2 = 0) (hc : ¬ Nat.Prime (2 * 419 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 419 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 419 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_420 (he : 420 % 2 = 0) (hc : ¬ Nat.Prime (2 * 420 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 420 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 420 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (he : 421 % 2 = 0) (hc : ¬ Nat.Prime (2 * 421 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 421 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 421 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_422 (he : 422 % 2 = 0) (hc : ¬ Nat.Prime (2 * 422 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 422 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 422 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : 423 % 2 = 0) (hc : ¬ Nat.Prime (2 * 423 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 423 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 423 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_424 (he : 424 % 2 = 0) (hc : ¬ Nat.Prime (2 * 424 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 424 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 424 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : 425 % 2 = 0) (hc : ¬ Nat.Prime (2 * 425 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 425 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 425 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_426 (he : 426 % 2 = 0) (hc : ¬ Nat.Prime (2 * 426 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 426 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 426 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_427 (he : 427 % 2 = 0) (hc : ¬ Nat.Prime (2 * 427 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 427 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 427 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_428 (he : 428 % 2 = 0) (hc : ¬ Nat.Prime (2 * 428 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 428 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 428 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_429 (he : 429 % 2 = 0) (hc : ¬ Nat.Prime (2 * 429 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 429 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 429 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_430 (he : 430 % 2 = 0) (hc : ¬ Nat.Prime (2 * 430 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 430 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 430 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (he : 431 % 2 = 0) (hc : ¬ Nat.Prime (2 * 431 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 431 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 431 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_432 (he : 432 % 2 = 0) (hc : ¬ Nat.Prime (2 * 432 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 432 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 432 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (he : 433 % 2 = 0) (hc : ¬ Nat.Prime (2 * 433 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 433 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 433 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_434 (he : 434 % 2 = 0) (hc : ¬ Nat.Prime (2 * 434 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 434 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 434 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : 435 % 2 = 0) (hc : ¬ Nat.Prime (2 * 435 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 435 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 435 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_436 (he : 436 % 2 = 0) (hc : ¬ Nat.Prime (2 * 436 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 436 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 436 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : 437 % 2 = 0) (hc : ¬ Nat.Prime (2 * 437 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 437 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 437 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_438 (he : 438 % 2 = 0) (hc : ¬ Nat.Prime (2 * 438 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 438 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 438 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_439 (he : 439 % 2 = 0) (hc : ¬ Nat.Prime (2 * 439 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 439 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 439 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_440 (he : 440 % 2 = 0) (hc : ¬ Nat.Prime (2 * 440 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 440 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 440 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_441 (he : 441 % 2 = 0) (hc : ¬ Nat.Prime (2 * 441 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 441 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 441 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_442 (he : 442 % 2 = 0) (hc : ¬ Nat.Prime (2 * 442 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 442 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 442 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (he : 443 % 2 = 0) (hc : ¬ Nat.Prime (2 * 443 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 443 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 443 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_444 (he : 444 % 2 = 0) (hc : ¬ Nat.Prime (2 * 444 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 444 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 444 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (he : 445 % 2 = 0) (hc : ¬ Nat.Prime (2 * 445 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 445 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 445 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_446 (he : 446 % 2 = 0) (hc : ¬ Nat.Prime (2 * 446 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 446 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 446 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : 447 % 2 = 0) (hc : ¬ Nat.Prime (2 * 447 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 447 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 447 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_448 (he : 448 % 2 = 0) (hc : ¬ Nat.Prime (2 * 448 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 448 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 448 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : 449 % 2 = 0) (hc : ¬ Nat.Prime (2 * 449 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 449 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 449 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_450 (he : 450 % 2 = 0) (hc : ¬ Nat.Prime (2 * 450 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 450 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 450 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : 451 % 2 = 0) (hc : ¬ Nat.Prime (2 * 451 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 451 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 451 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_452 (he : 452 % 2 = 0) (hc : ¬ Nat.Prime (2 * 452 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 452 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 452 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : 453 % 2 = 0) (hc : ¬ Nat.Prime (2 * 453 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 453 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 453 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_454 (he : 454 % 2 = 0) (hc : ¬ Nat.Prime (2 * 454 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 454 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 454 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (he : 455 % 2 = 0) (hc : ¬ Nat.Prime (2 * 455 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 455 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 455 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_456 (he : 456 % 2 = 0) (hc : ¬ Nat.Prime (2 * 456 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 456 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 456 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (he : 457 % 2 = 0) (hc : ¬ Nat.Prime (2 * 457 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 457 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 457 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_458 (he : 458 % 2 = 0) (hc : ¬ Nat.Prime (2 * 458 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 458 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 458 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : 459 % 2 = 0) (hc : ¬ Nat.Prime (2 * 459 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 459 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 459 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_460 (he : 460 % 2 = 0) (hc : ¬ Nat.Prime (2 * 460 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 460 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 460 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (he : 461 % 2 = 0) (hc : ¬ Nat.Prime (2 * 461 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 461 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 461 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_462 (he : 462 % 2 = 0) (hc : ¬ Nat.Prime (2 * 462 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 462 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 462 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : 463 % 2 = 0) (hc : ¬ Nat.Prime (2 * 463 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 463 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 463 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_464 (he : 464 % 2 = 0) (hc : ¬ Nat.Prime (2 * 464 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 464 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 464 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_465 (he : 465 % 2 = 0) (hc : ¬ Nat.Prime (2 * 465 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 465 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 465 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_466 (he : 466 % 2 = 0) (hc : ¬ Nat.Prime (2 * 466 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 466 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 466 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (he : 467 % 2 = 0) (hc : ¬ Nat.Prime (2 * 467 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 467 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 467 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_468 (he : 468 % 2 = 0) (hc : ¬ Nat.Prime (2 * 468 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 468 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 468 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_469 (he : 469 % 2 = 0) (hc : ¬ Nat.Prime (2 * 469 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 469 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 469 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_470 (he : 470 % 2 = 0) (hc : ¬ Nat.Prime (2 * 470 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 470 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 470 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_471 (he : 471 % 2 = 0) (hc : ¬ Nat.Prime (2 * 471 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 471 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 471 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_472 (he : 472 % 2 = 0) (hc : ¬ Nat.Prime (2 * 472 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 472 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 472 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : 473 % 2 = 0) (hc : ¬ Nat.Prime (2 * 473 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 473 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 473 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_474 (he : 474 % 2 = 0) (hc : ¬ Nat.Prime (2 * 474 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 474 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 474 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (he : 475 % 2 = 0) (hc : ¬ Nat.Prime (2 * 475 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 475 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 475 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_476 (he : 476 % 2 = 0) (hc : ¬ Nat.Prime (2 * 476 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 476 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 476 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_477 (he : 477 % 2 = 0) (hc : ¬ Nat.Prime (2 * 477 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 477 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 477 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_478 (he : 478 % 2 = 0) (hc : ¬ Nat.Prime (2 * 478 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 478 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 478 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : 479 % 2 = 0) (hc : ¬ Nat.Prime (2 * 479 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 479 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 479 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_480 (he : 480 % 2 = 0) (hc : ¬ Nat.Prime (2 * 480 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 480 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 480 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : 481 % 2 = 0) (hc : ¬ Nat.Prime (2 * 481 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 481 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 481 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_482 (he : 482 % 2 = 0) (hc : ¬ Nat.Prime (2 * 482 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 482 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 482 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : 483 % 2 = 0) (hc : ¬ Nat.Prime (2 * 483 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 483 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 483 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_484 (he : 484 % 2 = 0) (hc : ¬ Nat.Prime (2 * 484 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 484 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 484 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (he : 485 % 2 = 0) (hc : ¬ Nat.Prime (2 * 485 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 485 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 485 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_486 (he : 486 % 2 = 0) (hc : ¬ Nat.Prime (2 * 486 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 486 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 486 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (he : 487 % 2 = 0) (hc : ¬ Nat.Prime (2 * 487 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 487 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 487 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_488 (he : 488 % 2 = 0) (hc : ¬ Nat.Prime (2 * 488 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 488 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 488 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_489 (he : 489 % 2 = 0) (hc : ¬ Nat.Prime (2 * 489 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 489 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 489 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_490 (he : 490 % 2 = 0) (hc : ¬ Nat.Prime (2 * 490 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 490 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 490 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : 491 % 2 = 0) (hc : ¬ Nat.Prime (2 * 491 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 491 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 491 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_492 (he : 492 % 2 = 0) (hc : ¬ Nat.Prime (2 * 492 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 492 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 492 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (he : 493 % 2 = 0) (hc : ¬ Nat.Prime (2 * 493 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 493 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 493 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_494 (he : 494 % 2 = 0) (hc : ¬ Nat.Prime (2 * 494 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 494 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 494 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : 495 % 2 = 0) (hc : ¬ Nat.Prime (2 * 495 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 495 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 495 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_496 (he : 496 % 2 = 0) (hc : ¬ Nat.Prime (2 * 496 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 496 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 496 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (he : 497 % 2 = 0) (hc : ¬ Nat.Prime (2 * 497 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 497 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 497 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_498 (he : 498 % 2 = 0) (hc : ¬ Nat.Prime (2 * 498 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 498 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 498 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_499 (he : 499 % 2 = 0) (hc : ¬ Nat.Prime (2 * 499 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 499 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 499 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_500 (he : 500 % 2 = 0) (hc : ¬ Nat.Prime (2 * 500 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 500 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 500 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1

private theorem of_range (n : ℕ) (hlo : 351 ≤ n) (hN : n ≤ 500) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n hlo (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451) h0 h1
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476) h0 h1
  exact block_476_500 n h476 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 350 < n → n ≤ 500 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop := ∀ n : ℕ, 500 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 351 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 500
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
