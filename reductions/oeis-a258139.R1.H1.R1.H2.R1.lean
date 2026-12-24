import OMAReductions.R_oeis_a258139_R1_H1_R1
import Mathlib

/-
  Every n with 401 ≤ n ≤ 550: some r ≤ 5 and primes p, q have p^2 + q = n + r.
  The leftover is every n > 550.
-/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1

private theorem exists_401 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 401 + r :=
  ⟨0, 2, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 402 + r :=
  ⟨0, 7, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 403 + r :=
  ⟨1, 5, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 404 + r :=
  ⟨0, 5, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 405 + r :=
  ⟨0, 2, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 406 + r :=
  ⟨0, 3, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 407 + r :=
  ⟨1, 5, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 408 + r :=
  ⟨0, 5, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 409 + r :=
  ⟨1, 3, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 410 + r :=
  ⟨0, 3, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 411 + r :=
  ⟨2, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 412 + r :=
  ⟨1, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 413 + r :=
  ⟨0, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 414 + r :=
  ⟨0, 5, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 415 + r :=
  ⟨1, 7, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 416 + r :=
  ⟨0, 7, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 417 + r :=
  ⟨1, 3, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 418 + r :=
  ⟨0, 3, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 419 + r :=
  ⟨1, 13, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 420 + r :=
  ⟨0, 13, 251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 421 + r :=
  ⟨1, 5, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 422 + r :=
  ⟨0, 5, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 423 + r :=
  ⟨0, 2, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 424 + r :=
  ⟨1, 2, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 425 + r :=
  ⟨0, 2, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 426 + r :=
  ⟨0, 5, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 427 + r :=
  ⟨1, 3, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 428 + r :=
  ⟨0, 3, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 429 + r :=
  ⟨1, 3, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 430 + r :=
  ⟨0, 3, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 431 + r :=
  ⟨1, 7, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 432 + r :=
  ⟨0, 7, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 433 + r :=
  ⟨1, 5, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 434 + r :=
  ⟨0, 5, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 435 + r :=
  ⟨0, 2, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 436 + r :=
  ⟨1, 2, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 437 + r :=
  ⟨0, 2, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 438 + r :=
  ⟨0, 7, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 439 + r :=
  ⟨1, 3, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 440 + r :=
  ⟨0, 3, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 441 + r :=
  ⟨1, 3, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 442 + r :=
  ⟨0, 3, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 443 + r :=
  ⟨0, 2, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 444 + r :=
  ⟨0, 5, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 445 + r :=
  ⟨1, 5, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 446 + r :=
  ⟨0, 5, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 447 + r :=
  ⟨0, 2, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 448 + r :=
  ⟨0, 3, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 449 + r :=
  ⟨1, 7, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 450 + r :=
  ⟨0, 7, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 451 + r :=
  ⟨1, 3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 452 + r :=
  ⟨0, 3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 453 + r :=
  ⟨0, 2, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 454 + r :=
  ⟨2, 5, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 455 + r :=
  ⟨1, 5, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 456 + r :=
  ⟨0, 5, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 457 + r :=
  ⟨1, 3, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 458 + r :=
  ⟨0, 3, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 459 + r :=
  ⟨2, 2, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 460 + r :=
  ⟨1, 2, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 461 + r :=
  ⟨0, 2, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 462 + r :=
  ⟨0, 13, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 463 + r :=
  ⟨1, 5, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 464 + r :=
  ⟨0, 5, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 465 + r :=
  ⟨0, 2, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 466 + r :=
  ⟨0, 3, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 467 + r :=
  ⟨0, 2, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 468 + r :=
  ⟨0, 5, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 469 + r :=
  ⟨1, 3, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 470 + r :=
  ⟨0, 3, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 471 + r :=
  ⟨0, 2, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 472 + r :=
  ⟨0, 3, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 473 + r :=
  ⟨1, 5, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 474 + r :=
  ⟨0, 5, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 475 + r :=
  ⟨1, 3, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 476 + r :=
  ⟨0, 3, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 477 + r :=
  ⟨3, 7, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 478 + r :=
  ⟨2, 7, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 479 + r :=
  ⟨1, 7, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 480 + r :=
  ⟨0, 7, 431, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 481 + r :=
  ⟨1, 5, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 482 + r :=
  ⟨0, 5, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 483 + r :=
  ⟨0, 2, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 484 + r :=
  ⟨2, 5, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 485 + r :=
  ⟨1, 5, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 486 + r :=
  ⟨0, 5, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 487 + r :=
  ⟨1, 3, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 488 + r :=
  ⟨0, 3, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 489 + r :=
  ⟨2, 2, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 490 + r :=
  ⟨1, 2, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 491 + r :=
  ⟨0, 2, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 492 + r :=
  ⟨0, 5, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 493 + r :=
  ⟨1, 11, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 494 + r :=
  ⟨0, 11, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 495 + r :=
  ⟨0, 2, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 496 + r :=
  ⟨0, 3, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 497 + r :=
  ⟨1, 7, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 498 + r :=
  ⟨0, 7, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 499 + r :=
  ⟨1, 3, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 500 + r :=
  ⟨0, 3, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 501 + r :=
  ⟨2, 2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 502 + r :=
  ⟨1, 2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 503 + r :=
  ⟨0, 2, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 504 + r :=
  ⟨0, 5, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 505 + r :=
  ⟨1, 7, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 506 + r :=
  ⟨0, 7, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 507 + r :=
  ⟨0, 2, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 508 + r :=
  ⟨0, 3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 509 + r :=
  ⟨1, 7, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 510 + r :=
  ⟨0, 7, 461, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 511 + r :=
  ⟨1, 3, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 512 + r :=
  ⟨0, 3, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 513 + r :=
  ⟨0, 2, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 514 + r :=
  ⟨2, 5, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 515 + r :=
  ⟨1, 5, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 516 + r :=
  ⟨0, 5, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 517 + r :=
  ⟨1, 3, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 518 + r :=
  ⟨0, 3, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 519 + r :=
  ⟨3, 11, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 520 + r :=
  ⟨2, 11, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 521 + r :=
  ⟨1, 11, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 522 + r :=
  ⟨0, 11, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 523 + r :=
  ⟨1, 5, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 524 + r :=
  ⟨0, 5, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 525 + r :=
  ⟨0, 2, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 526 + r :=
  ⟨1, 2, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 527 + r :=
  ⟨0, 2, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 528 + r :=
  ⟨0, 5, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 529 + r :=
  ⟨1, 3, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 530 + r :=
  ⟨0, 3, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 531 + r :=
  ⟨0, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 532 + r :=
  ⟨0, 3, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 533 + r :=
  ⟨1, 5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 534 + r :=
  ⟨0, 5, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 535 + r :=
  ⟨1, 7, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 536 + r :=
  ⟨0, 7, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 537 + r :=
  ⟨3, 7, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 538 + r :=
  ⟨2, 7, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 539 + r :=
  ⟨1, 7, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 540 + r :=
  ⟨0, 7, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 541 + r :=
  ⟨1, 11, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 542 + r :=
  ⟨0, 11, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 543 + r :=
  ⟨2, 2, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 544 + r :=
  ⟨1, 2, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 545 + r :=
  ⟨0, 2, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 546 + r :=
  ⟨0, 5, 521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 547 + r :=
  ⟨1, 5, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 548 + r :=
  ⟨0, 5, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 549 + r :=
  ⟨1, 3, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 550 + r :=
  ⟨0, 3, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem exists_block_541_550 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 550) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 550) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
  exact exists_block_541_550 n h541 hN

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 550 → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1.H2 := by
  intro h1 h2 n h0 hl
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h h0
  · exact h1 n hl h

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1
