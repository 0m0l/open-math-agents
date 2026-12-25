import OMAReductions.R_oeis_a273302_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a273302.R1.H2.R1 at n = 550 (cases in [401, 550]). -/

namespace OMA.R_oeis_a273302_R1_H2_R1_H2_R1

private theorem exists_401 : ∃ x y z w : ℕ, 401 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 1, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_402 : ∃ x y z w : ℕ, 402 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 0, 20, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_403 : ∃ x y z w : ℕ, 403 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 1, 20, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_404 : ∃ x y z w : ℕ, 404 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 2, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_405 : ∃ x y z w : ℕ, 405 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 3, 14, 14, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_406 : ∃ x y z w : ℕ, 406 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 9, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_407 : ∃ x y z w : ℕ, 407 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 9, 18, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_408 : ∃ x y z w : ℕ, 408 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 20, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_409 : ∃ x y z w : ℕ, 409 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 3, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_410 : ∃ x y z w : ℕ, 410 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 8, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_411 : ∃ x y z w : ℕ, 411 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 7, 19, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_412 : ∃ x y z w : ℕ, 412 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 14, 4, 14, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_413 : ∃ x y z w : ℕ, 413 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 5, 18, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_414 : ∃ x y z w : ℕ, 414 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 10, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_415 : ∃ x y z w : ℕ, 415 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 18, 9, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_416 : ∃ x y z w : ℕ, 416 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 4, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_417 : ∃ x y z w : ℕ, 417 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 17, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_418 : ∃ x y z w : ℕ, 418 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 12, 15, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_419 : ∃ x y z w : ℕ, 419 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 17, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_420 : ∃ x y z w : ℕ, 420 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 13, 15, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_421 : ∃ x y z w : ℕ, 421 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 9, 14, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_422 : ∃ x y z w : ℕ, 422 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 18, 9, 4, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_423 : ∃ x y z w : ℕ, 423 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 9, 7, 17, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_424 : ∃ x y z w : ℕ, 424 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 16, 10, 8, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_425 : ∃ x y z w : ℕ, 425 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 20, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_426 : ∃ x y z w : ℕ, 426 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 16, 13, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_427 : ∃ x y z w : ℕ, 427 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 9, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_428 : ∃ x y z w : ℕ, 428 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 2, 10, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_429 : ∃ x y z w : ℕ, 429 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 2, 20, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_430 : ∃ x y z w : ℕ, 430 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 1, 19, 8, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_431 : ∃ x y z w : ℕ, 431 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 18, 9, 5, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_432 : ∃ x y z w : ℕ, 432 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 4, 0, 20, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_433 : ∃ x y z w : ℕ, 433 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 17, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_434 : ∃ x y z w : ℕ, 434 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 19, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_435 : ∃ x y z w : ℕ, 435 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_436 : ∃ x y z w : ℕ, 436 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 6, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_437 : ∃ x y z w : ℕ, 437 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 2, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_438 : ∃ x y z w : ℕ, 438 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 3, 5, 20, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_439 : ∃ x y z w : ℕ, 439 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨5, 7, 2, 19, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_440 : ∃ x y z w : ℕ, 440 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 20, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_441 : ∃ x y z w : ℕ, 441 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 21, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_442 : ∃ x y z w : ℕ, 442 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 3, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_443 : ∃ x y z w : ℕ, 443 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 0, 21, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_444 : ∃ x y z w : ℕ, 444 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 1, 21, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_445 : ∃ x y z w : ℕ, 445 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 8, 11, 16, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_446 : ∃ x y z w : ℕ, 446 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 10, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_447 : ∃ x y z w : ℕ, 447 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 11, 6, 17, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_448 : ∃ x y z w : ℕ, 448 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 4, 4, 20, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_449 : ∃ x y z w : ℕ, 449 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 7, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_450 : ∃ x y z w : ℕ, 450 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 21, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_451 : ∃ x y z w : ℕ, 451 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 3, 21, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_452 : ∃ x y z w : ℕ, 452 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 18, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_453 : ∃ x y z w : ℕ, 453 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 2, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_454 : ∃ x y z w : ℕ, 454 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 15, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_455 : ∃ x y z w : ℕ, 455 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 18, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_456 : ∃ x y z w : ℕ, 456 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨10, 8, 6, 16, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_457 : ∃ x y z w : ℕ, 457 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 10, 16, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_458 : ∃ x y z w : ℕ, 458 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_459 : ∃ x y z w : ℕ, 459 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 8, 15, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_460 : ∃ x y z w : ℕ, 460 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 3, 21, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_461 : ∃ x y z w : ℕ, 461 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 18, 6, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_462 : ∃ x y z w : ℕ, 462 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 13, 2, 17, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_463 : ∃ x y z w : ℕ, 463 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 1, 19, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_464 : ∃ x y z w : ℕ, 464 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 8, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_465 : ∃ x y z w : ℕ, 465 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 4, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_466 : ∃ x y z w : ℕ, 466 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 21, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_467 : ∃ x y z w : ℕ, 467 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_468 : ∃ x y z w : ℕ, 468 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 18, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_469 : ∃ x y z w : ℕ, 469 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 6, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_470 : ∃ x y z w : ℕ, 470 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 2, 21, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_471 : ∃ x y z w : ℕ, 471 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 2, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_472 : ∃ x y z w : ℕ, 472 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 18, 2, 12, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_473 : ∃ x y z w : ℕ, 473 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 20, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_474 : ∃ x y z w : ℕ, 474 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 5, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_475 : ∃ x y z w : ℕ, 475 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 21, 3, 4, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_476 : ∃ x y z w : ℕ, 476 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 3, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_477 : ∃ x y z w : ℕ, 477 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 2, 8, 20, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_478 : ∃ x y z w : ℕ, 478 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 18, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_479 : ∃ x y z w : ℕ, 479 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 6, 9, 19, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_480 : ∃ x y z w : ℕ, 480 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 20, 8, 4, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_481 : ∃ x y z w : ℕ, 481 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 9, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_482 : ∃ x y z w : ℕ, 482 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 12, 17, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_483 : ∃ x y z w : ℕ, 483 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_484 : ∃ x y z w : ℕ, 484 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 22, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_485 : ∃ x y z w : ℕ, 485 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 16, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_486 : ∃ x y z w : ℕ, 486 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 14, 1, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_487 : ∃ x y z w : ℕ, 487 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 1, 22, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_488 : ∃ x y z w : ℕ, 488 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 2, 18, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_489 : ∃ x y z w : ℕ, 489 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 5, 20, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_490 : ∃ x y z w : ℕ, 490 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_491 : ∃ x y z w : ℕ, 491 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 19, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_492 : ∃ x y z w : ℕ, 492 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 22, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_493 : ∃ x y z w : ℕ, 493 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 22, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_494 : ∃ x y z w : ℕ, 494 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 13, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_495 : ∃ x y z w : ℕ, 495 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 9, 7, 19, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_496 : ∃ x y z w : ℕ, 496 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨20, 8, 4, 4, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_497 : ∃ x y z w : ℕ, 497 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 17, 8, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_498 : ∃ x y z w : ℕ, 498 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 20, 7, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_499 : ∃ x y z w : ℕ, 499 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 3, 21, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_500 : ∃ x y z w : ℕ, 500 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 10, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_501 : ∃ x y z w : ℕ, 501 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 14, 4, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_502 : ∃ x y z w : ℕ, 502 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 22, 3, 3, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_503 : ∃ x y z w : ℕ, 503 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 3, 22, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_504 : ∃ x y z w : ℕ, 504 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 16, 10, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_505 : ∃ x y z w : ℕ, 505 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 12, 0, 19, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_506 : ∃ x y z w : ℕ, 506 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 8, 0, 21, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_507 : ∃ x y z w : ℕ, 507 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 12, 19, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_508 : ∃ x y z w : ℕ, 508 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 21, 3, 7, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_509 : ∃ x y z w : ℕ, 509 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 5, 22, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_510 : ∃ x y z w : ℕ, 510 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 14, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_511 : ∃ x y z w : ℕ, 511 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨3, 9, 14, 15, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_512 : ∃ x y z w : ℕ, 512 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨16, 0, 0, 16, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_513 : ∃ x y z w : ℕ, 513 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 2, 22, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_514 : ∃ x y z w : ℕ, 514 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 8, 21, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_515 : ∃ x y z w : ℕ, 515 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 15, 11, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_516 : ∃ x y z w : ℕ, 516 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 21, 7, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_517 : ∃ x y z w : ℕ, 517 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 7, 12, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_518 : ∃ x y z w : ℕ, 518 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 15, 17, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_519 : ∃ x y z w : ℕ, 519 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 13, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_520 : ∃ x y z w : ℕ, 520 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 4, 10, 20, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_521 : ∃ x y z w : ℕ, 521 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_522 : ∃ x y z w : ℕ, 522 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 16, 3, 16, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_523 : ∃ x y z w : ℕ, 523 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 21, 0, 9, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_524 : ∃ x y z w : ℕ, 524 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 6, 22, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_525 : ∃ x y z w : ℕ, 525 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 10, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_526 : ∃ x y z w : ℕ, 526 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 5, 4, 22, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_527 : ∃ x y z w : ℕ, 527 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 18, 9, 11, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_528 : ∃ x y z w : ℕ, 528 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 8, 8, 20, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_529 : ∃ x y z w : ℕ, 529 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 0, 23, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_530 : ∃ x y z w : ℕ, 530 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 11, 20, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_531 : ∃ x y z w : ℕ, 531 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 0, 23, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_532 : ∃ x y z w : ℕ, 532 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 1, 1, 23, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_533 : ∃ x y z w : ℕ, 533 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 0, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_534 : ∃ x y z w : ℕ, 534 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 1, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_535 : ∃ x y z w : ℕ, 535 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 1, 19, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_536 : ∃ x y z w : ℕ, 536 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨4, 22, 6, 0, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_537 : ∃ x y z w : ℕ, 537 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 2, 23, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_538 : ∃ x y z w : ℕ, 538 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 3, 0, 23, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_539 : ∃ x y z w : ℕ, 539 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 5, 17, 15, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_540 : ∃ x y z w : ℕ, 540 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 14, 4, 18, by norm_num, ⟨8, by norm_num⟩⟩
private theorem exists_541 : ∃ x y z w : ℕ, 541 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨2, 23, 2, 2, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_542 : ∃ x y z w : ℕ, 542 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 3, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_543 : ∃ x y z w : ℕ, 543 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 10, 1, 21, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_544 : ∃ x y z w : ℕ, 544 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 0, 20, 12, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_545 : ∃ x y z w : ℕ, 545 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 20, 8, 9, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_546 : ∃ x y z w : ℕ, 546 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 0, 16, 17, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_547 : ∃ x y z w : ℕ, 547 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨5, 17, 13, 8, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_548 : ∃ x y z w : ℕ, 548 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨1, 3, 3, 23, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_549 : ∃ x y z w : ℕ, 549 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 2, 23, 4, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_550 : ∃ x y z w : ℕ, 550 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) :=
  ⟨0, 17, 6, 15, by norm_num, ⟨9, by norm_num⟩⟩

private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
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
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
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
private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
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
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  interval_cases n
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550

private theorem of_range (n : ℕ) (hlo : 401 ≤ n) (hN : n ≤ 550) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z) := by
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n hlo (Nat.lt_succ_iff.mp h426)
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact block_426_450 n h426 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n h451 (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526)
  exact block_526_550 n h526 hN

def H1 : Prop := ∀ n : ℕ, 400 < n → n ≤ 550 → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

def H2 : Prop := ∀ n : ℕ, 550 < n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 401 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a273302_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 550
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273302_R1_H2_R1_H2_R1
