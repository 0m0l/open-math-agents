import OMAReductions.R_oeis_a276717_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 421 ≤ n ≤ 570 satisfies oeis-a276717.
  The leftover is every n > 570.
-/

namespace OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1

private theorem exists_421 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 421 ^ 2 :=
  ⟨169241, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 422 ^ 2 :=
  ⟨176753, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 423 ^ 2 :=
  ⟨178921, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 424 ^ 2 :=
  ⟨179749, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 425 ^ 2 :=
  ⟨180617, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 426 ^ 2 :=
  ⟨174617, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 427 ^ 2 :=
  ⟨853, 426, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 428 ^ 2 :=
  ⟨183059, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 429 ^ 2 :=
  ⟨857, 428, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 430 ^ 2 :=
  ⟨859, 429, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 431 ^ 2 :=
  ⟨185753, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 432 ^ 2 :=
  ⟨863, 431, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 433 ^ 2 :=
  ⟨187273, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 434 ^ 2 :=
  ⟨168673, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 435 ^ 2 :=
  ⟨186481, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 436 ^ 2 :=
  ⟨185183, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 437 ^ 2 :=
  ⟨190753, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 438 ^ 2 :=
  ⟨162053, 31, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 439 ^ 2 :=
  ⟨877, 438, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 440 ^ 2 :=
  ⟨193573, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 441 ^ 2 :=
  ⟨881, 440, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 442 ^ 2 :=
  ⟨883, 441, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 443 ^ 2 :=
  ⟨196033, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 444 ^ 2 :=
  ⟨887, 443, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 445 ^ 2 :=
  ⟨198017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 446 ^ 2 :=
  ⟨195541, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 447 ^ 2 :=
  ⟨182233, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 448 ^ 2 :=
  ⟨200579, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 449 ^ 2 :=
  ⟨199873, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 450 ^ 2 :=
  ⟨172709, 31, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 451 ^ 2 :=
  ⟨203393, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 452 ^ 2 :=
  ⟨202973, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 453 ^ 2 :=
  ⟨205201, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 454 ^ 2 :=
  ⟨907, 453, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 455 ^ 2 :=
  ⟨207017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 456 ^ 2 :=
  ⟨911, 455, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 457 ^ 2 :=
  ⟨208337, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 458 ^ 2 :=
  ⟨209639, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 459 ^ 2 :=
  ⟨210169, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 460 ^ 2 :=
  ⟨919, 459, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 461 ^ 2 :=
  ⟨204521, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 462 ^ 2 :=
  ⟨213319, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 463 ^ 2 :=
  ⟨206369, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 464 ^ 2 :=
  ⟨172421, 35, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 465 ^ 2 :=
  ⟨929, 464, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 466 ^ 2 :=
  ⟨212243, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 467 ^ 2 :=
  ⟨218081, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 468 ^ 2 :=
  ⟨218681, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 469 ^ 2 :=
  ⟨937, 468, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 470 ^ 2 :=
  ⟨220873, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 471 ^ 2 :=
  ⟨941, 470, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 472 ^ 2 :=
  ⟨222659, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 473 ^ 2 :=
  ⟨223217, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 474 ^ 2 :=
  ⟨947, 473, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 475 ^ 2 :=
  ⟨211801, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 476 ^ 2 :=
  ⟨226549, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 477 ^ 2 :=
  ⟨953, 476, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 478 ^ 2 :=
  ⟨228457, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 479 ^ 2 :=
  ⟨229433, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 480 ^ 2 :=
  ⟨228203, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 481 ^ 2 :=
  ⟨230849, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 482 ^ 2 :=
  ⟨223063, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 483 ^ 2 :=
  ⟨232777, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 484 ^ 2 :=
  ⟨967, 483, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 485 ^ 2 :=
  ⟨235009, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 486 ^ 2 :=
  ⟨971, 485, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 487 ^ 2 :=
  ⟨237161, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 488 ^ 2 :=
  ⟨238019, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 489 ^ 2 :=
  ⟨977, 488, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 490 ^ 2 :=
  ⟨240073, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 491 ^ 2 :=
  ⟨227257, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 492 ^ 2 :=
  ⟨983, 491, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 493 ^ 2 :=
  ⟨241321, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 494 ^ 2 :=
  ⟨244009, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 495 ^ 2 :=
  ⟨205721, 34, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 496 ^ 2 :=
  ⟨991, 495, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 497 ^ 2 :=
  ⟨247001, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 498 ^ 2 :=
  ⟨247879, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 499 ^ 2 :=
  ⟨997, 498, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 500 ^ 2 :=
  ⟨249973, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 501 ^ 2 :=
  ⟨250993, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 502 ^ 2 :=
  ⟨251879, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 503 ^ 2 :=
  ⟨178921, 42, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 504 ^ 2 :=
  ⟨249103, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 505 ^ 2 :=
  ⟨1009, 504, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 506 ^ 2 :=
  ⟨196717, 39, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 507 ^ 2 :=
  ⟨1013, 506, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 508 ^ 2 :=
  ⟨245897, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 509 ^ 2 :=
  ⟨258569, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 510 ^ 2 :=
  ⟨1019, 509, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 511 ^ 2 :=
  ⟨1021, 510, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 512 ^ 2 :=
  ⟨12097, 63, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 513 ^ 2 :=
  ⟨262657, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 514 ^ 2 :=
  ⟨264169, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 515 ^ 2 :=
  ⟨247649, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 516 ^ 2 :=
  ⟨1031, 515, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 517 ^ 2 :=
  ⟨1033, 516, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 518 ^ 2 :=
  ⟨268297, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 519 ^ 2 :=
  ⟨247409, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 520 ^ 2 :=
  ⟨1039, 519, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 521 ^ 2 :=
  ⟨269713, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 522 ^ 2 :=
  ⟨272359, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 523 ^ 2 :=
  ⟨273521, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 524 ^ 2 :=
  ⟨274451, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 525 ^ 2 :=
  ⟨1049, 524, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 526 ^ 2 :=
  ⟨1051, 525, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 527 ^ 2 :=
  ⟨277513, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 528 ^ 2 :=
  ⟨276587, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 529 ^ 2 :=
  ⟨279329, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 530 ^ 2 :=
  ⟨275987, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 531 ^ 2 :=
  ⟨1061, 530, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 532 ^ 2 :=
  ⟨1063, 531, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 533 ^ 2 :=
  ⟨283873, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 534 ^ 2 :=
  ⟨285031, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 535 ^ 2 :=
  ⟨1069, 534, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 536 ^ 2 :=
  ⟨287269, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 537 ^ 2 :=
  ⟨288361, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 538 ^ 2 :=
  ⟨289417, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 539 ^ 2 :=
  ⟨284689, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 540 ^ 2 :=
  ⟨291257, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 541 ^ 2 :=
  ⟨292673, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 542 ^ 2 :=
  ⟨293639, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 543 ^ 2 :=
  ⟨294337, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 544 ^ 2 :=
  ⟨1087, 543, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 545 ^ 2 :=
  ⟨289249, 6, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 546 ^ 2 :=
  ⟨1091, 545, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 547 ^ 2 :=
  ⟨1093, 546, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 548 ^ 2 :=
  ⟨300277, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 549 ^ 2 :=
  ⟨1097, 548, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 550 ^ 2 :=
  ⟨278111, 29, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 551 ^ 2 :=
  ⟨303593, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 552 ^ 2 :=
  ⟨1103, 551, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 553 ^ 2 :=
  ⟨305593, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 554 ^ 2 :=
  ⟨287233, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 555 ^ 2 :=
  ⟨1109, 554, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 556 ^ 2 :=
  ⟨309109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 557 ^ 2 :=
  ⟨309737, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 558 ^ 2 :=
  ⟨311021, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 559 ^ 2 :=
  ⟨1117, 558, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 560 ^ 2 :=
  ⟨312269, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 561 ^ 2 :=
  ⟨313721, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 562 ^ 2 :=
  ⟨1123, 561, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 563 ^ 2 :=
  ⟨316961, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 564 ^ 2 :=
  ⟨317971, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 565 ^ 2 :=
  ⟨1129, 564, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 566 ^ 2 :=
  ⟨320329, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 567 ^ 2 :=
  ⟨257489, 40, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 568 ^ 2 :=
  ⟨317711, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 569 ^ 2 :=
  ⟨323249, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 570 ^ 2 :=
  ⟨324557, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
private theorem exists_block_561_570 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 570) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 420 < n) (hN : n ≤ 570) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h441)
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
  exact exists_block_561_570 n h561 hN

def H1 : Prop :=
  ∀ n : ℕ, 420 < n → n ≤ 570 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 570 < n → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h2n hne
  rcases Nat.lt_or_ge 570 n with h | h
  · exact h2 n h h2n hne
  · exact h1 n hn h

end OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1
