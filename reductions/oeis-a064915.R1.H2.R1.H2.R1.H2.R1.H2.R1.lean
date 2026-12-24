import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 380 < m ≤ 530 satisfies the leftover claim H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every m > 530.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_381 (hd : (¬ 5 ∣ 381)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 381 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_382 (hd : (¬ 5 ∣ 382)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 382 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_383 (hd : (¬ 5 ∣ 383)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 383 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_384 (hd : (¬ 5 ∣ 384)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 384 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_385 (hd : (¬ 5 ∣ 385)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 385 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_386 (hd : (¬ 5 ∣ 386)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 386 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_387 (hd : (¬ 5 ∣ 387)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 387 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_388 (hd : (¬ 5 ∣ 388)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 388 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_389 (hd : (¬ 5 ∣ 389)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 389 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_390 (hd : (¬ 5 ∣ 390)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 390 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_391 (hd : (¬ 5 ∣ 391)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 391 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_392 (hd : (¬ 5 ∣ 392)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 392 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_393 (hd : (¬ 5 ∣ 393)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 393 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_394 (hd : (¬ 5 ∣ 394)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 394 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_395 (hd : (¬ 5 ∣ 395)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 395 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_396 (hd : (¬ 5 ∣ 396)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 396 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_397 (hd : (¬ 5 ∣ 397)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 397 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_398 (hd : (¬ 5 ∣ 398)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 398 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_399 (hd : (¬ 5 ∣ 399)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 399 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_400 (hd : (¬ 5 ∣ 400)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 400 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_401 (hd : (¬ 5 ∣ 401)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 401 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_402 (hd : (¬ 5 ∣ 402)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 402 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_403 (hd : (¬ 5 ∣ 403)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 403 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_404 (hd : (¬ 5 ∣ 404)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 404 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_405 (hd : (¬ 5 ∣ 405)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 405 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_406 (hd : (¬ 5 ∣ 406)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 406 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_407 (hd : (¬ 5 ∣ 407)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 407 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_408 (hd : (¬ 5 ∣ 408)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 408 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_409 (hd : (¬ 5 ∣ 409)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 409 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_410 (hd : (¬ 5 ∣ 410)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 410 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_411 (hd : (¬ 5 ∣ 411)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 411 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_412 (hd : (¬ 5 ∣ 412)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 412 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_413 (hd : (¬ 5 ∣ 413)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 413 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_414 (hd : (¬ 5 ∣ 414)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 414 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_415 (hd : (¬ 5 ∣ 415)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 415 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_416 (hd : (¬ 5 ∣ 416)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 416 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_417 (hd : (¬ 5 ∣ 417)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 417 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_418 (hd : (¬ 5 ∣ 418)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 418 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_419 (hd : (¬ 5 ∣ 419)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 419 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_420 (hd : (¬ 5 ∣ 420)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 420 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_421 (hd : (¬ 5 ∣ 421)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 421 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_422 (hd : (¬ 5 ∣ 422)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 422 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_423 (hd : (¬ 5 ∣ 423)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 423 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_424 (hd : (¬ 5 ∣ 424)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 424 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_425 (hd : (¬ 5 ∣ 425)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 425 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_426 (hd : (¬ 5 ∣ 426)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 426 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_427 (hd : (¬ 5 ∣ 427)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 427 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_428 (hd : (¬ 5 ∣ 428)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 428 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_429 (hd : (¬ 5 ∣ 429)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 429 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_430 (hd : (¬ 5 ∣ 430)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 430 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_431 (hd : (¬ 5 ∣ 431)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 431 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_432 (hd : (¬ 5 ∣ 432)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 432 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_433 (hd : (¬ 5 ∣ 433)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 433 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_434 (hd : (¬ 5 ∣ 434)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 434 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_435 (hd : (¬ 5 ∣ 435)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 435 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_436 (hd : (¬ 5 ∣ 436)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 436 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_437 (hd : (¬ 5 ∣ 437)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 437 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_438 (hd : (¬ 5 ∣ 438)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 438 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_439 (hd : (¬ 5 ∣ 439)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 439 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_440 (hd : (¬ 5 ∣ 440)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 440 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_441 (hd : (¬ 5 ∣ 441)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 441 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_442 (hd : (¬ 5 ∣ 442)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 442 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_443 (hd : (¬ 5 ∣ 443)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 443 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_444 (hd : (¬ 5 ∣ 444)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 444 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_445 (hd : (¬ 5 ∣ 445)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 445 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_446 (hd : (¬ 5 ∣ 446)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 446 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_447 (hd : (¬ 5 ∣ 447)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 447 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_448 (hd : (¬ 5 ∣ 448)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 448 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_449 (hd : (¬ 5 ∣ 449)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 449 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_450 (hd : (¬ 5 ∣ 450)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 450 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_451 (hd : (¬ 5 ∣ 451)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 451 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_452 (hd : (¬ 5 ∣ 452)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 452 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_453 (hd : (¬ 5 ∣ 453)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 453 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_454 (hd : (¬ 5 ∣ 454)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 454 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_455 (hd : (¬ 5 ∣ 455)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 455 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_456 (hd : (¬ 5 ∣ 456)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 456 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_457 (hd : (¬ 5 ∣ 457)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 457 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_458 (hd : (¬ 5 ∣ 458)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 458 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_459 (hd : (¬ 5 ∣ 459)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 459 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_460 (hd : (¬ 5 ∣ 460)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 460 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_461 (hd : (¬ 5 ∣ 461)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 461 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_462 (hd : (¬ 5 ∣ 462)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 462 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_463 (hd : (¬ 5 ∣ 463)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 463 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_464 (hd : (¬ 5 ∣ 464)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 464 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_465 (hd : (¬ 5 ∣ 465)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 465 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_466 (hd : (¬ 5 ∣ 466)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 466 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_467 (hd : (¬ 5 ∣ 467)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 467 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_468 (hd : (¬ 5 ∣ 468)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 468 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_469 (hd : (¬ 5 ∣ 469)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 469 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_470 (hd : (¬ 5 ∣ 470)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 470 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_471 (hd : (¬ 5 ∣ 471)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 471 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_472 (hd : (¬ 5 ∣ 472)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 472 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_473 (hd : (¬ 5 ∣ 473)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 473 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_474 (hd : (¬ 5 ∣ 474)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 474 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_475 (hd : (¬ 5 ∣ 475)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 475 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_476 (hd : (¬ 5 ∣ 476)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 476 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_477 (hd : (¬ 5 ∣ 477)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 477 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_478 (hd : (¬ 5 ∣ 478)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 478 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_479 (hd : (¬ 5 ∣ 479)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 479 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_480 (hd : (¬ 5 ∣ 480)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 480 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_481 (hd : (¬ 5 ∣ 481)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 481 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_482 (hd : (¬ 5 ∣ 482)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 482 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_483 (hd : (¬ 5 ∣ 483)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 483 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_484 (hd : (¬ 5 ∣ 484)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 484 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_485 (hd : (¬ 5 ∣ 485)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 485 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_486 (hd : (¬ 5 ∣ 486)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 486 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_487 (hd : (¬ 5 ∣ 487)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 487 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_488 (hd : (¬ 5 ∣ 488)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 488 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_489 (hd : (¬ 5 ∣ 489)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 489 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_490 (hd : (¬ 5 ∣ 490)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 490 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_491 (hd : (¬ 5 ∣ 491)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 491 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_492 (hd : (¬ 5 ∣ 492)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 492 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_493 (hd : (¬ 5 ∣ 493)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 493 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_494 (hd : (¬ 5 ∣ 494)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 494 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_495 (hd : (¬ 5 ∣ 495)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 495 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_496 (hd : (¬ 5 ∣ 496)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 496 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_497 (hd : (¬ 5 ∣ 497)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 497 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_498 (hd : (¬ 5 ∣ 498)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 498 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_499 (hd : (¬ 5 ∣ 499)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 499 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_500 (hd : (¬ 5 ∣ 500)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 500 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_501 (hd : (¬ 5 ∣ 501)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 501 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_502 (hd : (¬ 5 ∣ 502)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 502 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_503 (hd : (¬ 5 ∣ 503)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 503 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_504 (hd : (¬ 5 ∣ 504)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 504 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_505 (hd : (¬ 5 ∣ 505)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 505 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_506 (hd : (¬ 5 ∣ 506)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 506 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_507 (hd : (¬ 5 ∣ 507)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 507 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_508 (hd : (¬ 5 ∣ 508)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 508 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_509 (hd : (¬ 5 ∣ 509)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 509 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_510 (hd : (¬ 5 ∣ 510)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 510 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_511 (hd : (¬ 5 ∣ 511)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 511 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_512 (hd : (¬ 5 ∣ 512)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 512 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_513 (hd : (¬ 5 ∣ 513)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 513 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_514 (hd : (¬ 5 ∣ 514)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 514 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_515 (hd : (¬ 5 ∣ 515)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 515 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_516 (hd : (¬ 5 ∣ 516)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 516 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_517 (hd : (¬ 5 ∣ 517)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 517 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_518 (hd : (¬ 5 ∣ 518)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 518 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_519 (hd : (¬ 5 ∣ 519)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 519 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_520 (hd : (¬ 5 ∣ 520)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 520 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_521 (hd : (¬ 5 ∣ 521)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 521 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_522 (hd : (¬ 5 ∣ 522)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 522 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_523 (hd : (¬ 5 ∣ 523)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 523 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_524 (hd : (¬ 5 ∣ 524)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 524 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_525 (hd : (¬ 5 ∣ 525)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 525 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_526 (hd : (¬ 5 ∣ 526)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 526 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_527 (hd : (¬ 5 ∣ 527)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 527 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_528 (hd : (¬ 5 ∣ 528)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 528 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_529 (hd : (¬ 5 ∣ 529)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 529 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_530 (hd : (¬ 5 ∣ 530)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 530 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_block_381_400 (m : ℕ) (hlo : 381 ≤ m) (hhi : m ≤ 400) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_381 hd
  · exact exists_382 hd
  · exact exists_383 hd
  · exact exists_384 hd
  · exact exists_385 hd
  · exact exists_386 hd
  · exact exists_387 hd
  · exact exists_388 hd
  · exact exists_389 hd
  · exact exists_390 hd
  · exact exists_391 hd
  · exact exists_392 hd
  · exact exists_393 hd
  · exact exists_394 hd
  · exact exists_395 hd
  · exact exists_396 hd
  · exact exists_397 hd
  · exact exists_398 hd
  · exact exists_399 hd
  · exact exists_400 hd
private theorem exists_block_401_420 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 420) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_401 hd
  · exact exists_402 hd
  · exact exists_403 hd
  · exact exists_404 hd
  · exact exists_405 hd
  · exact exists_406 hd
  · exact exists_407 hd
  · exact exists_408 hd
  · exact exists_409 hd
  · exact exists_410 hd
  · exact exists_411 hd
  · exact exists_412 hd
  · exact exists_413 hd
  · exact exists_414 hd
  · exact exists_415 hd
  · exact exists_416 hd
  · exact exists_417 hd
  · exact exists_418 hd
  · exact exists_419 hd
  · exact exists_420 hd
private theorem exists_block_421_440 (m : ℕ) (hlo : 421 ≤ m) (hhi : m ≤ 440) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_421 hd
  · exact exists_422 hd
  · exact exists_423 hd
  · exact exists_424 hd
  · exact exists_425 hd
  · exact exists_426 hd
  · exact exists_427 hd
  · exact exists_428 hd
  · exact exists_429 hd
  · exact exists_430 hd
  · exact exists_431 hd
  · exact exists_432 hd
  · exact exists_433 hd
  · exact exists_434 hd
  · exact exists_435 hd
  · exact exists_436 hd
  · exact exists_437 hd
  · exact exists_438 hd
  · exact exists_439 hd
  · exact exists_440 hd
private theorem exists_block_441_460 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 460) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_441 hd
  · exact exists_442 hd
  · exact exists_443 hd
  · exact exists_444 hd
  · exact exists_445 hd
  · exact exists_446 hd
  · exact exists_447 hd
  · exact exists_448 hd
  · exact exists_449 hd
  · exact exists_450 hd
  · exact exists_451 hd
  · exact exists_452 hd
  · exact exists_453 hd
  · exact exists_454 hd
  · exact exists_455 hd
  · exact exists_456 hd
  · exact exists_457 hd
  · exact exists_458 hd
  · exact exists_459 hd
  · exact exists_460 hd
private theorem exists_block_461_480 (m : ℕ) (hlo : 461 ≤ m) (hhi : m ≤ 480) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_461 hd
  · exact exists_462 hd
  · exact exists_463 hd
  · exact exists_464 hd
  · exact exists_465 hd
  · exact exists_466 hd
  · exact exists_467 hd
  · exact exists_468 hd
  · exact exists_469 hd
  · exact exists_470 hd
  · exact exists_471 hd
  · exact exists_472 hd
  · exact exists_473 hd
  · exact exists_474 hd
  · exact exists_475 hd
  · exact exists_476 hd
  · exact exists_477 hd
  · exact exists_478 hd
  · exact exists_479 hd
  · exact exists_480 hd
private theorem exists_block_481_500 (m : ℕ) (hlo : 481 ≤ m) (hhi : m ≤ 500) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_481 hd
  · exact exists_482 hd
  · exact exists_483 hd
  · exact exists_484 hd
  · exact exists_485 hd
  · exact exists_486 hd
  · exact exists_487 hd
  · exact exists_488 hd
  · exact exists_489 hd
  · exact exists_490 hd
  · exact exists_491 hd
  · exact exists_492 hd
  · exact exists_493 hd
  · exact exists_494 hd
  · exact exists_495 hd
  · exact exists_496 hd
  · exact exists_497 hd
  · exact exists_498 hd
  · exact exists_499 hd
  · exact exists_500 hd
private theorem exists_block_501_520 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 520) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_501 hd
  · exact exists_502 hd
  · exact exists_503 hd
  · exact exists_504 hd
  · exact exists_505 hd
  · exact exists_506 hd
  · exact exists_507 hd
  · exact exists_508 hd
  · exact exists_509 hd
  · exact exists_510 hd
  · exact exists_511 hd
  · exact exists_512 hd
  · exact exists_513 hd
  · exact exists_514 hd
  · exact exists_515 hd
  · exact exists_516 hd
  · exact exists_517 hd
  · exact exists_518 hd
  · exact exists_519 hd
  · exact exists_520 hd
private theorem exists_block_521_530 (m : ℕ) (hlo : 521 ≤ m) (hhi : m ≤ 530) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_521 hd
  · exact exists_522 hd
  · exact exists_523 hd
  · exact exists_524 hd
  · exact exists_525 hd
  · exact exists_526 hd
  · exact exists_527 hd
  · exact exists_528 hd
  · exact exists_529 hd
  · exact exists_530 hd

private theorem exists_of_range (m : ℕ) (hn : 380 < m) (hN : m ≤ 530) (hd : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 401 with h401 | h401
  · exact exists_block_381_400 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h401) hd
  rcases Nat.lt_or_ge m 421 with h421 | h421
  · exact exists_block_401_420 m h401 (Nat.lt_succ_iff.mp h421) hd
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact exists_block_421_440 m h421 (Nat.lt_succ_iff.mp h441) hd
  rcases Nat.lt_or_ge m 461 with h461 | h461
  · exact exists_block_441_460 m h441 (Nat.lt_succ_iff.mp h461) hd
  rcases Nat.lt_or_ge m 481 with h481 | h481
  · exact exists_block_461_480 m h461 (Nat.lt_succ_iff.mp h481) hd
  rcases Nat.lt_or_ge m 501 with h501 | h501
  · exact exists_block_481_500 m h481 (Nat.lt_succ_iff.mp h501) hd
  rcases Nat.lt_or_ge m 521 with h521 | h521
  · exact exists_block_501_520 m h501 (Nat.lt_succ_iff.mp h521) hd
  exact exists_block_521_530 m h521 hN hd

def H1 : Prop :=
  ∀ m : ℕ, 380 < m → m ≤ 530 → (¬ 5 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop :=
  ∀ m : ℕ, 530 < m → (¬ 5 ∣ m) →
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hn hd
  rcases Nat.lt_or_ge 530 m with h | h
  · exact h2 m h hd
  · exact h1 m hn h hd

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1
