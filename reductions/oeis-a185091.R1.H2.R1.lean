import OMAReductions.R_oeis_a185091_R1
import Mathlib

/-
  Every n with 400 < n ≤ 600 satisfies 2n-1 = 2p+q with p, q noncomposite.
  The leftover is every n > 600.
-/

namespace OMA.R_oeis_a185091_R1_H2_R1

open OMA.S_oeis_a185091

private theorem exists_401 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 401 - 1 = 2 * p + q :=
  ⟨2, 797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_402 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 402 - 1 = 2 * p + q :=
  ⟨3, 797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_403 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 403 - 1 = 2 * p + q :=
  ⟨31, 743, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_404 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 404 - 1 = 2 * p + q :=
  ⟨5, 797, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_405 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 405 - 1 = 2 * p + q :=
  ⟨11, 787, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_406 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 406 - 1 = 2 * p + q :=
  ⟨1, 809, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_407 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 407 - 1 = 2 * p + q :=
  ⟨1, 811, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_408 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 408 - 1 = 2 * p + q :=
  ⟨2, 811, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_409 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 409 - 1 = 2 * p + q :=
  ⟨3, 811, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_410 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 410 - 1 = 2 * p + q :=
  ⟨5, 809, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_411 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 411 - 1 = 2 * p + q :=
  ⟨5, 811, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_412 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 412 - 1 = 2 * p + q :=
  ⟨1, 821, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_413 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 413 - 1 = 2 * p + q :=
  ⟨1, 823, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_414 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 414 - 1 = 2 * p + q :=
  ⟨2, 823, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_415 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 415 - 1 = 2 * p + q :=
  ⟨1, 827, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_416 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 416 - 1 = 2 * p + q :=
  ⟨1, 829, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_417 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 417 - 1 = 2 * p + q :=
  ⟨2, 829, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_418 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 418 - 1 = 2 * p + q :=
  ⟨3, 829, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_419 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 419 - 1 = 2 * p + q :=
  ⟨5, 827, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_420 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 420 - 1 = 2 * p + q :=
  ⟨5, 829, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_421 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 421 - 1 = 2 * p + q :=
  ⟨1, 839, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_422 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 422 - 1 = 2 * p + q :=
  ⟨2, 839, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_423 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 423 - 1 = 2 * p + q :=
  ⟨3, 839, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_424 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 424 - 1 = 2 * p + q :=
  ⟨13, 821, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_425 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 425 - 1 = 2 * p + q :=
  ⟨5, 839, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_426 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 426 - 1 = 2 * p + q :=
  ⟨11, 829, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_427 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 427 - 1 = 2 * p + q :=
  ⟨7, 839, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_428 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 428 - 1 = 2 * p + q :=
  ⟨1, 853, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_429 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 429 - 1 = 2 * p + q :=
  ⟨2, 853, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_430 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 430 - 1 = 2 * p + q :=
  ⟨1, 857, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_431 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 431 - 1 = 2 * p + q :=
  ⟨1, 859, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_432 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 432 - 1 = 2 * p + q :=
  ⟨2, 859, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_433 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 433 - 1 = 2 * p + q :=
  ⟨1, 863, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_434 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 434 - 1 = 2 * p + q :=
  ⟨2, 863, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_435 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 435 - 1 = 2 * p + q :=
  ⟨3, 863, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_436 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 436 - 1 = 2 * p + q :=
  ⟨7, 857, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_437 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 437 - 1 = 2 * p + q :=
  ⟨5, 863, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_438 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 438 - 1 = 2 * p + q :=
  ⟨11, 853, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_439 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 439 - 1 = 2 * p + q :=
  ⟨7, 863, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_440 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 440 - 1 = 2 * p + q :=
  ⟨1, 877, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_441 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 441 - 1 = 2 * p + q :=
  ⟨2, 877, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_442 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 442 - 1 = 2 * p + q :=
  ⟨1, 881, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_443 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 443 - 1 = 2 * p + q :=
  ⟨1, 883, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_444 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 444 - 1 = 2 * p + q :=
  ⟨2, 883, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_445 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 445 - 1 = 2 * p + q :=
  ⟨1, 887, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_446 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 446 - 1 = 2 * p + q :=
  ⟨2, 887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_447 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 447 - 1 = 2 * p + q :=
  ⟨3, 887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_448 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 448 - 1 = 2 * p + q :=
  ⟨7, 881, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_449 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 449 - 1 = 2 * p + q :=
  ⟨5, 887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_450 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 450 - 1 = 2 * p + q :=
  ⟨11, 877, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_451 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 451 - 1 = 2 * p + q :=
  ⟨7, 887, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_452 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 452 - 1 = 2 * p + q :=
  ⟨11, 881, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_453 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 453 - 1 = 2 * p + q :=
  ⟨11, 883, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_454 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 454 - 1 = 2 * p + q :=
  ⟨13, 881, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_455 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 455 - 1 = 2 * p + q :=
  ⟨1, 907, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_456 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 456 - 1 = 2 * p + q :=
  ⟨2, 907, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_457 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 457 - 1 = 2 * p + q :=
  ⟨1, 911, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_458 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 458 - 1 = 2 * p + q :=
  ⟨2, 911, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_459 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 459 - 1 = 2 * p + q :=
  ⟨3, 911, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_460 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 460 - 1 = 2 * p + q :=
  ⟨19, 881, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_461 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 461 - 1 = 2 * p + q :=
  ⟨1, 919, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_462 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 462 - 1 = 2 * p + q :=
  ⟨2, 919, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_463 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 463 - 1 = 2 * p + q :=
  ⟨3, 919, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_464 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 464 - 1 = 2 * p + q :=
  ⟨23, 881, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_465 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 465 - 1 = 2 * p + q :=
  ⟨5, 919, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_466 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 466 - 1 = 2 * p + q :=
  ⟨1, 929, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_467 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 467 - 1 = 2 * p + q :=
  ⟨2, 929, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_468 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 468 - 1 = 2 * p + q :=
  ⟨3, 929, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_469 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 469 - 1 = 2 * p + q :=
  ⟨13, 911, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_470 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 470 - 1 = 2 * p + q :=
  ⟨1, 937, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_471 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 471 - 1 = 2 * p + q :=
  ⟨2, 937, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_472 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 472 - 1 = 2 * p + q :=
  ⟨1, 941, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_473 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 473 - 1 = 2 * p + q :=
  ⟨2, 941, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_474 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 474 - 1 = 2 * p + q :=
  ⟨3, 941, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_475 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 475 - 1 = 2 * p + q :=
  ⟨1, 947, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_476 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 476 - 1 = 2 * p + q :=
  ⟨2, 947, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_477 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 477 - 1 = 2 * p + q :=
  ⟨3, 947, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_478 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 478 - 1 = 2 * p + q :=
  ⟨1, 953, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_479 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 479 - 1 = 2 * p + q :=
  ⟨2, 953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_480 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 480 - 1 = 2 * p + q :=
  ⟨3, 953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_481 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 481 - 1 = 2 * p + q :=
  ⟨7, 947, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_482 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 482 - 1 = 2 * p + q :=
  ⟨5, 953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_483 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 483 - 1 = 2 * p + q :=
  ⟨23, 919, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_484 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 484 - 1 = 2 * p + q :=
  ⟨7, 953, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_485 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 485 - 1 = 2 * p + q :=
  ⟨1, 967, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_486 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 486 - 1 = 2 * p + q :=
  ⟨2, 967, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_487 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 487 - 1 = 2 * p + q :=
  ⟨1, 971, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_488 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 488 - 1 = 2 * p + q :=
  ⟨2, 971, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_489 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 489 - 1 = 2 * p + q :=
  ⟨3, 971, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_490 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 490 - 1 = 2 * p + q :=
  ⟨1, 977, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_491 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 491 - 1 = 2 * p + q :=
  ⟨2, 977, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_492 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 492 - 1 = 2 * p + q :=
  ⟨3, 977, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_493 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 493 - 1 = 2 * p + q :=
  ⟨1, 983, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_494 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 494 - 1 = 2 * p + q :=
  ⟨2, 983, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_495 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 495 - 1 = 2 * p + q :=
  ⟨3, 983, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_496 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 496 - 1 = 2 * p + q :=
  ⟨7, 977, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_497 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 497 - 1 = 2 * p + q :=
  ⟨1, 991, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_498 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 498 - 1 = 2 * p + q :=
  ⟨2, 991, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_499 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 499 - 1 = 2 * p + q :=
  ⟨3, 991, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_500 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 500 - 1 = 2 * p + q :=
  ⟨1, 997, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_501 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 501 - 1 = 2 * p + q :=
  ⟨2, 997, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_502 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 502 - 1 = 2 * p + q :=
  ⟨3, 997, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_503 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 503 - 1 = 2 * p + q :=
  ⟨7, 991, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_504 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 504 - 1 = 2 * p + q :=
  ⟨5, 997, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_505 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 505 - 1 = 2 * p + q :=
  ⟨13, 983, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_506 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 506 - 1 = 2 * p + q :=
  ⟨1, 1009, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_507 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 507 - 1 = 2 * p + q :=
  ⟨2, 1009, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_508 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 508 - 1 = 2 * p + q :=
  ⟨1, 1013, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_509 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 509 - 1 = 2 * p + q :=
  ⟨2, 1013, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_510 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 510 - 1 = 2 * p + q :=
  ⟨3, 1013, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_511 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 511 - 1 = 2 * p + q :=
  ⟨1, 1019, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_512 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 512 - 1 = 2 * p + q :=
  ⟨1, 1021, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_513 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 513 - 1 = 2 * p + q :=
  ⟨2, 1021, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_514 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 514 - 1 = 2 * p + q :=
  ⟨3, 1021, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_515 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 515 - 1 = 2 * p + q :=
  ⟨5, 1019, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_516 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 516 - 1 = 2 * p + q :=
  ⟨5, 1021, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_517 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 517 - 1 = 2 * p + q :=
  ⟨1, 1031, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_518 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 518 - 1 = 2 * p + q :=
  ⟨1, 1033, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_519 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 519 - 1 = 2 * p + q :=
  ⟨2, 1033, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_520 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 520 - 1 = 2 * p + q :=
  ⟨3, 1033, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_521 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 521 - 1 = 2 * p + q :=
  ⟨1, 1039, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_522 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 522 - 1 = 2 * p + q :=
  ⟨2, 1039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_523 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 523 - 1 = 2 * p + q :=
  ⟨3, 1039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_524 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 524 - 1 = 2 * p + q :=
  ⟨7, 1033, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_525 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 525 - 1 = 2 * p + q :=
  ⟨5, 1039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_526 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 526 - 1 = 2 * p + q :=
  ⟨1, 1049, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_527 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 527 - 1 = 2 * p + q :=
  ⟨1, 1051, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_528 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 528 - 1 = 2 * p + q :=
  ⟨2, 1051, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_529 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 529 - 1 = 2 * p + q :=
  ⟨3, 1051, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_530 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 530 - 1 = 2 * p + q :=
  ⟨5, 1049, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_531 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 531 - 1 = 2 * p + q :=
  ⟨5, 1051, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_532 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 532 - 1 = 2 * p + q :=
  ⟨1, 1061, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_533 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 533 - 1 = 2 * p + q :=
  ⟨1, 1063, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_534 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 534 - 1 = 2 * p + q :=
  ⟨2, 1063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_535 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 535 - 1 = 2 * p + q :=
  ⟨3, 1063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_536 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 536 - 1 = 2 * p + q :=
  ⟨1, 1069, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_537 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 537 - 1 = 2 * p + q :=
  ⟨2, 1069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_538 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 538 - 1 = 2 * p + q :=
  ⟨3, 1069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_539 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 539 - 1 = 2 * p + q :=
  ⟨7, 1063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_540 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 540 - 1 = 2 * p + q :=
  ⟨5, 1069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_541 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 541 - 1 = 2 * p + q :=
  ⟨31, 1019, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_542 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 542 - 1 = 2 * p + q :=
  ⟨7, 1069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_543 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 543 - 1 = 2 * p + q :=
  ⟨11, 1063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_544 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 544 - 1 = 2 * p + q :=
  ⟨13, 1061, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_545 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 545 - 1 = 2 * p + q :=
  ⟨1, 1087, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_546 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 546 - 1 = 2 * p + q :=
  ⟨2, 1087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_547 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 547 - 1 = 2 * p + q :=
  ⟨1, 1091, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_548 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 548 - 1 = 2 * p + q :=
  ⟨1, 1093, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_549 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 549 - 1 = 2 * p + q :=
  ⟨2, 1093, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_550 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 550 - 1 = 2 * p + q :=
  ⟨1, 1097, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_551 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 551 - 1 = 2 * p + q :=
  ⟨2, 1097, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_552 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 552 - 1 = 2 * p + q :=
  ⟨3, 1097, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_553 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 553 - 1 = 2 * p + q :=
  ⟨1, 1103, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_554 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 554 - 1 = 2 * p + q :=
  ⟨2, 1103, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_555 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 555 - 1 = 2 * p + q :=
  ⟨3, 1103, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_556 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 556 - 1 = 2 * p + q :=
  ⟨1, 1109, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_557 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 557 - 1 = 2 * p + q :=
  ⟨2, 1109, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_558 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 558 - 1 = 2 * p + q :=
  ⟨3, 1109, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_559 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 559 - 1 = 2 * p + q :=
  ⟨7, 1103, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_560 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 560 - 1 = 2 * p + q :=
  ⟨1, 1117, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_561 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 561 - 1 = 2 * p + q :=
  ⟨2, 1117, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_562 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 562 - 1 = 2 * p + q :=
  ⟨3, 1117, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_563 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 563 - 1 = 2 * p + q :=
  ⟨1, 1123, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_564 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 564 - 1 = 2 * p + q :=
  ⟨2, 1123, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_565 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 565 - 1 = 2 * p + q :=
  ⟨3, 1123, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_566 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 566 - 1 = 2 * p + q :=
  ⟨1, 1129, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_567 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 567 - 1 = 2 * p + q :=
  ⟨2, 1129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_568 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 568 - 1 = 2 * p + q :=
  ⟨3, 1129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_569 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 569 - 1 = 2 * p + q :=
  ⟨7, 1123, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_570 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 570 - 1 = 2 * p + q :=
  ⟨5, 1129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_571 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 571 - 1 = 2 * p + q :=
  ⟨19, 1103, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_572 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 572 - 1 = 2 * p + q :=
  ⟨7, 1129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_573 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 573 - 1 = 2 * p + q :=
  ⟨11, 1123, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_574 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 574 - 1 = 2 * p + q :=
  ⟨19, 1109, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_575 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 575 - 1 = 2 * p + q :=
  ⟨13, 1123, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_576 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 576 - 1 = 2 * p + q :=
  ⟨11, 1129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_577 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 577 - 1 = 2 * p + q :=
  ⟨1, 1151, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_578 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 578 - 1 = 2 * p + q :=
  ⟨1, 1153, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_579 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 579 - 1 = 2 * p + q :=
  ⟨2, 1153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_580 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 580 - 1 = 2 * p + q :=
  ⟨3, 1153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_581 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 581 - 1 = 2 * p + q :=
  ⟨5, 1151, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_582 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 582 - 1 = 2 * p + q :=
  ⟨5, 1153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_583 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 583 - 1 = 2 * p + q :=
  ⟨1, 1163, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_584 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 584 - 1 = 2 * p + q :=
  ⟨2, 1163, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_585 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 585 - 1 = 2 * p + q :=
  ⟨3, 1163, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_586 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 586 - 1 = 2 * p + q :=
  ⟨31, 1109, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_587 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 587 - 1 = 2 * p + q :=
  ⟨1, 1171, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_588 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 588 - 1 = 2 * p + q :=
  ⟨2, 1171, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_589 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 589 - 1 = 2 * p + q :=
  ⟨3, 1171, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_590 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 590 - 1 = 2 * p + q :=
  ⟨13, 1153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_591 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 591 - 1 = 2 * p + q :=
  ⟨5, 1171, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_592 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 592 - 1 = 2 * p + q :=
  ⟨1, 1181, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_593 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 593 - 1 = 2 * p + q :=
  ⟨2, 1181, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_594 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 594 - 1 = 2 * p + q :=
  ⟨3, 1181, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_595 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 595 - 1 = 2 * p + q :=
  ⟨1, 1187, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_596 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 596 - 1 = 2 * p + q :=
  ⟨2, 1187, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_597 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 597 - 1 = 2 * p + q :=
  ⟨3, 1187, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_598 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 598 - 1 = 2 * p + q :=
  ⟨1, 1193, Or.inl rfl, Or.inr (by norm_num), by norm_num⟩
private theorem exists_599 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 599 - 1 = 2 * p + q :=
  ⟨2, 1193, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_600 : ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * 600 - 1 = 2 * p + q :=
  ⟨3, 1193, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num⟩
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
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
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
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
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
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
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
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
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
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
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  interval_cases n
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 600) :
    ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461)
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541)
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561)
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581)
  exact exists_block_581_600 n h581 hN

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 600 → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → ∃ p q : ℕ, noncomposite p ∧ noncomposite q ∧ 2 * n - 1 = 2 * p + q

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a185091_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a185091_R1_H2_R1
