import OMAReductions.R_oeis_a318202_R1
import Mathlib

/-
  Every prime p with 400 < p ≤ 600 is a sum of 3 twin primes, by explicit witnesses.
  The leftover is every prime p > 600.
-/

namespace OMA.R_oeis_a318202_R1_H2_R1

private theorem exists_401 (hp : Nat.Prime 401) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 401 = a + b + c :=
  by exact ⟨3, 199, 199, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 402 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_403 (hp : Nat.Prime 403) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 403 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_404 (hp : Nat.Prime 404) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 404 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_405 (hp : Nat.Prime 405) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 405 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_406 (hp : Nat.Prime 406) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 406 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_407 (hp : Nat.Prime 407) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 407 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_408 (hp : Nat.Prime 408) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 408 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_409 (hp : Nat.Prime 409) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 409 = a + b + c :=
  by exact ⟨3, 59, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 410 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_411 (hp : Nat.Prime 411) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 411 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_412 (hp : Nat.Prime 412) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 412 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_413 (hp : Nat.Prime 413) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 413 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_414 (hp : Nat.Prime 414) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 414 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_415 (hp : Nat.Prime 415) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 415 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_416 (hp : Nat.Prime 416) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 416 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_417 (hp : Nat.Prime 417) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 417 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_418 (hp : Nat.Prime 418) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 418 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_419 (hp : Nat.Prime 419) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 419 = a + b + c :=
  by exact ⟨3, 103, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 420 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_421 (hp : Nat.Prime 421) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 421 = a + b + c :=
  by exact ⟨3, 71, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 422 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_423 (hp : Nat.Prime 423) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 423 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_424 (hp : Nat.Prime 424) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 424 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_425 (hp : Nat.Prime 425) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 425 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_426 (hp : Nat.Prime 426) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 426 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_427 (hp : Nat.Prime 427) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 427 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_428 (hp : Nat.Prime 428) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 428 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_429 (hp : Nat.Prime 429) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 429 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_430 (hp : Nat.Prime 430) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 430 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_431 (hp : Nat.Prime 431) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 431 = a + b + c :=
  by exact ⟨3, 7, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 432 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_433 (hp : Nat.Prime 433) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 433 = a + b + c :=
  by exact ⟨3, 11, 419, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 434 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_435 (hp : Nat.Prime 435) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 435 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_436 (hp : Nat.Prime 436) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 436 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_437 (hp : Nat.Prime 437) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 437 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_438 (hp : Nat.Prime 438) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 438 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_439 (hp : Nat.Prime 439) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 439 = a + b + c :=
  by exact ⟨3, 3, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 440 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_441 (hp : Nat.Prime 441) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 441 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_442 (hp : Nat.Prime 442) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 442 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_443 (hp : Nat.Prime 443) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 443 = a + b + c :=
  by exact ⟨3, 7, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 444 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_445 (hp : Nat.Prime 445) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 445 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_446 (hp : Nat.Prime 446) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 446 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_447 (hp : Nat.Prime 447) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 447 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_448 (hp : Nat.Prime 448) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 448 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_449 (hp : Nat.Prime 449) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 449 = a + b + c :=
  by exact ⟨3, 13, 433, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 450 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_451 (hp : Nat.Prime 451) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 451 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_452 (hp : Nat.Prime 452) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 452 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_453 (hp : Nat.Prime 453) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 453 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_454 (hp : Nat.Prime 454) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 454 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_455 (hp : Nat.Prime 455) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 455 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_456 (hp : Nat.Prime 456) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 456 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_457 (hp : Nat.Prime 457) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 457 = a + b + c :=
  by exact ⟨3, 107, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 458 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_459 (hp : Nat.Prime 459) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 459 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_460 (hp : Nat.Prime 460) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 460 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_461 (hp : Nat.Prime 461) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 461 = a + b + c :=
  by exact ⟨3, 109, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 462 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_463 (hp : Nat.Prime 463) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 463 = a + b + c :=
  by exact ⟨3, 29, 431, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 464 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_465 (hp : Nat.Prime 465) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 465 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_466 (hp : Nat.Prime 466) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 466 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_467 (hp : Nat.Prime 467) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 467 = a + b + c :=
  by exact ⟨3, 3, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 468 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_469 (hp : Nat.Prime 469) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 469 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_470 (hp : Nat.Prime 470) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 470 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_471 (hp : Nat.Prime 471) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 471 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_472 (hp : Nat.Prime 472) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 472 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_473 (hp : Nat.Prime 473) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 473 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_474 (hp : Nat.Prime 474) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 474 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_475 (hp : Nat.Prime 475) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 475 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_476 (hp : Nat.Prime 476) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 476 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_477 (hp : Nat.Prime 477) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 477 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_478 (hp : Nat.Prime 478) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 478 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_479 (hp : Nat.Prime 479) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 479 = a + b + c :=
  by exact ⟨3, 13, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 480 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_481 (hp : Nat.Prime 481) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 481 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_482 (hp : Nat.Prime 482) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 482 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_483 (hp : Nat.Prime 483) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 483 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_484 (hp : Nat.Prime 484) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 484 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_485 (hp : Nat.Prime 485) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 485 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_486 (hp : Nat.Prime 486) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 486 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_487 (hp : Nat.Prime 487) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 487 = a + b + c :=
  by exact ⟨3, 137, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 488 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_489 (hp : Nat.Prime 489) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 489 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_490 (hp : Nat.Prime 490) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 490 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_491 (hp : Nat.Prime 491) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 491 = a + b + c :=
  by exact ⟨3, 139, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 492 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_493 (hp : Nat.Prime 493) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 493 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_494 (hp : Nat.Prime 494) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 494 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_495 (hp : Nat.Prime 495) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 495 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_496 (hp : Nat.Prime 496) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 496 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_497 (hp : Nat.Prime 497) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 497 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_498 (hp : Nat.Prime 498) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 498 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_499 (hp : Nat.Prime 499) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 499 = a + b + c :=
  by exact ⟨3, 149, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 500 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_501 (hp : Nat.Prime 501) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 501 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_502 (hp : Nat.Prime 502) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 502 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_503 (hp : Nat.Prime 503) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 503 = a + b + c :=
  by exact ⟨3, 151, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 504 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_505 (hp : Nat.Prime 505) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 505 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_506 (hp : Nat.Prime 506) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 506 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_507 (hp : Nat.Prime 507) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 507 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_508 (hp : Nat.Prime 508) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 508 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_509 (hp : Nat.Prime 509) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 509 = a + b + c :=
  by exact ⟨3, 43, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 510 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_511 (hp : Nat.Prime 511) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 511 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_512 (hp : Nat.Prime 512) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 512 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_513 (hp : Nat.Prime 513) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 513 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_514 (hp : Nat.Prime 514) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 514 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_515 (hp : Nat.Prime 515) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 515 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_516 (hp : Nat.Prime 516) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 516 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_517 (hp : Nat.Prime 517) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 517 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_518 (hp : Nat.Prime 518) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 518 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_519 (hp : Nat.Prime 519) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 519 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_520 (hp : Nat.Prime 520) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 520 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_521 (hp : Nat.Prime 521) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 521 = a + b + c :=
  by exact ⟨11, 197, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 522 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_523 (hp : Nat.Prime 523) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 523 = a + b + c :=
  by exact ⟨3, 59, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 524 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_525 (hp : Nat.Prime 525) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 525 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_526 (hp : Nat.Prime 526) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 526 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_527 (hp : Nat.Prime 527) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 527 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_528 (hp : Nat.Prime 528) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 528 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_529 (hp : Nat.Prime 529) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 529 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_530 (hp : Nat.Prime 530) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 530 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_531 (hp : Nat.Prime 531) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 531 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_532 (hp : Nat.Prime 532) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 532 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_533 (hp : Nat.Prime 533) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 533 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_534 (hp : Nat.Prime 534) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 534 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_535 (hp : Nat.Prime 535) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 535 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_536 (hp : Nat.Prime 536) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 536 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_537 (hp : Nat.Prime 537) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 537 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_538 (hp : Nat.Prime 538) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 538 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_539 (hp : Nat.Prime 539) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 539 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_540 (hp : Nat.Prime 540) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 540 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_541 (hp : Nat.Prime 541) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 541 = a + b + c :=
  by exact ⟨3, 17, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 542 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_543 (hp : Nat.Prime 543) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 543 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_544 (hp : Nat.Prime 544) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 544 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_545 (hp : Nat.Prime 545) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 545 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_546 (hp : Nat.Prime 546) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 546 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_547 (hp : Nat.Prime 547) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 547 = a + b + c :=
  by exact ⟨3, 197, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 548 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_549 (hp : Nat.Prime 549) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 549 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_550 (hp : Nat.Prime 550) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 550 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_551 (hp : Nat.Prime 551) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 551 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_552 (hp : Nat.Prime 552) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 552 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_553 (hp : Nat.Prime 553) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 553 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_554 (hp : Nat.Prime 554) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 554 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_555 (hp : Nat.Prime 555) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 555 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_556 (hp : Nat.Prime 556) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 556 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_557 (hp : Nat.Prime 557) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 557 = a + b + c :=
  by exact ⟨3, 31, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 558 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_559 (hp : Nat.Prime 559) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 559 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_560 (hp : Nat.Prime 560) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 560 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_561 (hp : Nat.Prime 561) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 561 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_562 (hp : Nat.Prime 562) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 562 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_563 (hp : Nat.Prime 563) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 563 = a + b + c :=
  by exact ⟨3, 139, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 564 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_565 (hp : Nat.Prime 565) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 565 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_566 (hp : Nat.Prime 566) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 566 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_567 (hp : Nat.Prime 567) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 567 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_568 (hp : Nat.Prime 568) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 568 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_569 (hp : Nat.Prime 569) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 569 = a + b + c :=
  by exact ⟨3, 43, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 570 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_571 (hp : Nat.Prime 571) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 571 = a + b + c :=
  by exact ⟨3, 107, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 572 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_573 (hp : Nat.Prime 573) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 573 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_574 (hp : Nat.Prime 574) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 574 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_575 (hp : Nat.Prime 575) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 575 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_576 (hp : Nat.Prime 576) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 576 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_577 (hp : Nat.Prime 577) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 577 = a + b + c :=
  by exact ⟨3, 3, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 578 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_579 (hp : Nat.Prime 579) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 579 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_580 (hp : Nat.Prime 580) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 580 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_581 (hp : Nat.Prime 581) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 581 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_582 (hp : Nat.Prime 582) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 582 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_583 (hp : Nat.Prime 583) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 583 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_584 (hp : Nat.Prime 584) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 584 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_585 (hp : Nat.Prime 585) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 585 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_586 (hp : Nat.Prime 586) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 586 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_587 (hp : Nat.Prime 587) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 587 = a + b + c :=
  by exact ⟨3, 13, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 588 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_589 (hp : Nat.Prime 589) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 589 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_590 (hp : Nat.Prime 590) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 590 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_591 (hp : Nat.Prime 591) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 591 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_592 (hp : Nat.Prime 592) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 592 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_593 (hp : Nat.Prime 593) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 593 = a + b + c :=
  by exact ⟨3, 19, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 594 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_595 (hp : Nat.Prime 595) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 595 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_596 (hp : Nat.Prime 596) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 596 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_597 (hp : Nat.Prime 597) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 597 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_598 (hp : Nat.Prime 598) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 598 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_599 (hp : Nat.Prime 599) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 599 = a + b + c :=
  by exact ⟨3, 73, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, ⟨by norm_num, Or.inr (by norm_num)⟩, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ 600 = a + b + c :=
  by exfalso; revert hp; norm_num
private theorem exists_block_401_420 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 420) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_421_440 (p : ℕ) (hlo : 421 ≤ p) (hhi : p ≤ 440) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_441_460 (p : ℕ) (hlo : 441 ≤ p) (hhi : p ≤ 460) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_461_480 (p : ℕ) (hlo : 461 ≤ p) (hhi : p ≤ 480) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_481_500 (p : ℕ) (hlo : 481 ≤ p) (hhi : p ≤ 500) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_501_520 (p : ℕ) (hlo : 501 ≤ p) (hhi : p ≤ 520) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_521_540 (p : ℕ) (hlo : 521 ≤ p) (hhi : p ≤ 540) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
private theorem exists_block_541_560 (p : ℕ) (hlo : 541 ≤ p) (hhi : p ≤ 560) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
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
  · exact exists_551 hp
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
private theorem exists_block_561_580 (p : ℕ) (hlo : 561 ≤ p) (hhi : p ≤ 580) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
  · exact exists_571 hp
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
private theorem exists_block_581_600 (p : ℕ) (hlo : 581 ≤ p) (hhi : p ≤ 600) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  interval_cases p
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
  · exact exists_591 hp
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp

private theorem exists_of_range (p : ℕ) (hn : 400 < p) (hN : p ≤ 600) (hp : Nat.Prime p) :
    ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c := by
  rcases Nat.lt_or_ge p 421 with h421 | h421
  · exact exists_block_401_420 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hp
  rcases Nat.lt_or_ge p 441 with h441 | h441
  · exact exists_block_421_440 p h421 (Nat.lt_succ_iff.mp h441) hp
  rcases Nat.lt_or_ge p 461 with h461 | h461
  · exact exists_block_441_460 p h441 (Nat.lt_succ_iff.mp h461) hp
  rcases Nat.lt_or_ge p 481 with h481 | h481
  · exact exists_block_461_480 p h461 (Nat.lt_succ_iff.mp h481) hp
  rcases Nat.lt_or_ge p 501 with h501 | h501
  · exact exists_block_481_500 p h481 (Nat.lt_succ_iff.mp h501) hp
  rcases Nat.lt_or_ge p 521 with h521 | h521
  · exact exists_block_501_520 p h501 (Nat.lt_succ_iff.mp h521) hp
  rcases Nat.lt_or_ge p 541 with h541 | h541
  · exact exists_block_521_540 p h521 (Nat.lt_succ_iff.mp h541) hp
  rcases Nat.lt_or_ge p 561 with h561 | h561
  · exact exists_block_541_560 p h541 (Nat.lt_succ_iff.mp h561) hp
  rcases Nat.lt_or_ge p 581 with h581 | h581
  · exact exists_block_561_580 p h561 (Nat.lt_succ_iff.mp h581) hp
  exact exists_block_581_600 p h581 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 400 < p → p ≤ 600 → Nat.Prime p → ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → 11 ≤ p → ∃ a b c : ℕ, OMA.S_oeis_a318202.Twin a ∧ OMA.S_oeis_a318202.Twin b ∧ OMA.S_oeis_a318202.Twin c ∧ p = a + b + c

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a318202_R1.H2 := by
  intro h1 h2 p h400 hp h11
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p h hp h11
  · exact h1 p h400 h hp

end OMA.R_oeis_a318202_R1_H2_R1
