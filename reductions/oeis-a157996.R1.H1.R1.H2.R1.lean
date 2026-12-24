import OMAReductions.R_oeis_a157996_R1_H1_R1
import Mathlib

/-
  Every q with 401 ≤ q ≤ 550: if q is prime, q = 1 + p₁ + p₂ with primes p₁ + 2 < p₂.
  The leftover is every q > 550.
-/

namespace OMA.R_oeis_a157996_R1_H1_R1_H2_R1

private theorem exists_401 (hp : Nat.Prime 401) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 401 = 1 + p₁ + p₂ :=
  ⟨3, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 402 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 403 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 404 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 405 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 406 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 407 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 408 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 409 = 1 + p₁ + p₂ :=
  ⟨7, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 410 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 411 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 412 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 413 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 414 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 415 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 416 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 417 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 418 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 419 = 1 + p₁ + p₂ :=
  ⟨17, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 420 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 421 = 1 + p₁ + p₂ :=
  ⟨11, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 422 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 423 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 424 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 425 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 426 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 427 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 428 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 429 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 430 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 431 = 1 + p₁ + p₂ :=
  ⟨11, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 432 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 433 = 1 + p₁ + p₂ :=
  ⟨11, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 434 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 435 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 436 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 437 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 438 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 439 = 1 + p₁ + p₂ :=
  ⟨5, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 440 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 441 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 442 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 443 = 1 + p₁ + p₂ :=
  ⟨3, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 444 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 445 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 446 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 447 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 448 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 449 = 1 + p₁ + p₂ :=
  ⟨5, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 450 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 451 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 452 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 453 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 454 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 455 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 456 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 457 = 1 + p₁ + p₂ :=
  ⟨7, 449, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 458 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 459 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 460 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 461 = 1 + p₁ + p₂ :=
  ⟨3, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 462 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 463 = 1 + p₁ + p₂ :=
  ⟨5, 457, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 464 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 465 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 466 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 467 = 1 + p₁ + p₂ :=
  ⟨3, 463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 468 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 469 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 470 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 471 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 472 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 473 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 474 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 475 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 476 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 477 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 478 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 479 = 1 + p₁ + p₂ :=
  ⟨11, 467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 480 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 481 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 482 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 483 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 484 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 485 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 486 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 487 = 1 + p₁ + p₂ :=
  ⟨7, 479, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 488 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 489 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 490 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 491 = 1 + p₁ + p₂ :=
  ⟨3, 487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 492 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 493 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 494 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 495 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 496 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 497 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 498 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 499 = 1 + p₁ + p₂ :=
  ⟨7, 491, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 500 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 501 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 502 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 503 = 1 + p₁ + p₂ :=
  ⟨3, 499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 504 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 505 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 506 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 507 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 508 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 509 = 1 + p₁ + p₂ :=
  ⟨5, 503, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 510 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 511 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 512 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 513 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 514 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 515 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 516 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 517 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 518 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 519 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 520 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 521 = 1 + p₁ + p₂ :=
  ⟨11, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 522 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 523 = 1 + p₁ + p₂ :=
  ⟨13, 509, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 524 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 525 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 526 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 527 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 528 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 529 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 530 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 531 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 532 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 533 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 534 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 535 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 536 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 537 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 538 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 539 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 540 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 541 = 1 + p₁ + p₂ :=
  ⟨17, 523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 542 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 543 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 544 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 545 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 546 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 547 = 1 + p₁ + p₂ :=
  ⟨5, 541, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 548 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 549 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ 550 = 1 + p₁ + p₂ :=
  absurd hp (by norm_num)
private theorem exists_block_401_420 (q : ℕ) (hlo : 401 ≤ q) (hhi : q ≤ 420) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
private theorem exists_block_421_440 (q : ℕ) (hlo : 421 ≤ q) (hhi : q ≤ 440) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
private theorem exists_block_441_460 (q : ℕ) (hlo : 441 ≤ q) (hhi : q ≤ 460) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
private theorem exists_block_461_480 (q : ℕ) (hlo : 461 ≤ q) (hhi : q ≤ 480) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
private theorem exists_block_481_500 (q : ℕ) (hlo : 481 ≤ q) (hhi : q ≤ 500) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
private theorem exists_block_501_520 (q : ℕ) (hlo : 501 ≤ q) (hhi : q ≤ 520) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
private theorem exists_block_521_540 (q : ℕ) (hlo : 521 ≤ q) (hhi : q ≤ 540) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
private theorem exists_block_541_550 (q : ℕ) (hlo : 541 ≤ q) (hhi : q ≤ 550) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  interval_cases q
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp

private theorem exists_of_range (q : ℕ) (hn : 400 < q) (hN : q ≤ 550) (hp : q.Prime) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂ := by
  rcases Nat.lt_or_ge q 421 with h421 | h421
  · exact exists_block_401_420 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hp
  rcases Nat.lt_or_ge q 441 with h441 | h441
  · exact exists_block_421_440 q h421 (Nat.lt_succ_iff.mp h441) hp
  rcases Nat.lt_or_ge q 461 with h461 | h461
  · exact exists_block_441_460 q h441 (Nat.lt_succ_iff.mp h461) hp
  rcases Nat.lt_or_ge q 481 with h481 | h481
  · exact exists_block_461_480 q h461 (Nat.lt_succ_iff.mp h481) hp
  rcases Nat.lt_or_ge q 501 with h501 | h501
  · exact exists_block_481_500 q h481 (Nat.lt_succ_iff.mp h501) hp
  rcases Nat.lt_or_ge q 521 with h521 | h521
  · exact exists_block_501_520 q h501 (Nat.lt_succ_iff.mp h521) hp
  rcases Nat.lt_or_ge q 541 with h541 | h541
  · exact exists_block_521_540 q h521 (Nat.lt_succ_iff.mp h541) hp
  exact exists_block_541_550 q h541 hN hp

def H1 : Prop :=
  ∀ q : ℕ, 400 < q → q ≤ 550 → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

def H2 : Prop :=
  ∀ q : ℕ, 550 < q → q.Prime → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ + 2 < p₂ ∧ q = 1 + p₁ + p₂

theorem H1_holds : H1 := by
  intro q hn hN hp
  exact exists_of_range q hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a157996_R1_H1_R1.H2 := by
  intro h1 h2 q hp hl
  rcases Nat.lt_or_ge 550 q with h | h
  · exact h2 q h hp
  · exact h1 q hl h hp

end OMA.R_oeis_a157996_R1_H1_R1_H2_R1
