import OMAReductions.R_oeis_a281659_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a281659.R1.H1.R1.H2.R1 at core = 535 (cases in [386, 535]). -/

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a281659

private theorem exists_386 (hp1 : Odd 386) (hp2 : Squarefree 386) (hp3 : (∀ first second : ℕ, 386 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 386) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_387 (hp1 : Odd 387) (hp2 : Squarefree 387) (hp3 : (∀ first second : ℕ, 387 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 387) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_388 (hp1 : Odd 388) (hp2 : Squarefree 388) (hp3 : (∀ first second : ℕ, 388 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 388) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_389 (hp1 : Odd 389) (hp2 : Squarefree 389) (hp3 : (∀ first second : ℕ, 389 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 389) x y z w :=
  by exact ⟨15, 21, 7, 29, ⟨225, by decide⟩, by decide⟩
private theorem exists_390 (hp1 : Odd 390) (hp2 : Squarefree 390) (hp3 : (∀ first second : ℕ, 390 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 390) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_391 (hp1 : Odd 391) (hp2 : Squarefree 391) (hp3 : (∀ first second : ℕ, 391 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 391) x y z w :=
  by exact ⟨1, 37, 5, 13, ⟨175, by decide⟩, by decide⟩
private theorem exists_392 (hp1 : Odd 392) (hp2 : Squarefree 392) (hp3 : (∀ first second : ℕ, 392 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 392) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_393 (hp1 : Odd 393) (hp2 : Squarefree 393) (hp3 : (∀ first second : ℕ, 393 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 393) x y z w :=
  by exact ⟨2, 4, 16, 36, ⟨262, by decide⟩, by decide⟩
private theorem exists_394 (hp1 : Odd 394) (hp2 : Squarefree 394) (hp3 : (∀ first second : ℕ, 394 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 394) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_395 (hp1 : Odd 395) (hp2 : Squarefree 395) (hp3 : (∀ first second : ℕ, 395 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 395) x y z w :=
  by exact ⟨3, 31, 23, 9, ⟨179, by decide⟩, by decide⟩
private theorem exists_396 (hp1 : Odd 396) (hp2 : Squarefree 396) (hp3 : (∀ first second : ℕ, 396 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 396) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_397 (hp1 : Odd 397) (hp2 : Squarefree 397) (hp3 : (∀ first second : ℕ, 397 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 397) x y z w :=
  by exact ⟨7, 1, 13, 37, ⟨265, by decide⟩, by decide⟩
private theorem exists_398 (hp1 : Odd 398) (hp2 : Squarefree 398) (hp3 : (∀ first second : ℕ, 398 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 398) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_399 (hp1 : Odd 399) (hp2 : Squarefree 399) (hp3 : (∀ first second : ℕ, 399 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 399) x y z w :=
  by exact ⟨1, 1, 37, 15, ⟨209, by decide⟩, by decide⟩
private theorem exists_400 (hp1 : Odd 400) (hp2 : Squarefree 400) (hp3 : (∀ first second : ℕ, 400 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 400) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_401 (hp1 : Odd 401) (hp2 : Squarefree 401) (hp3 : (∀ first second : ℕ, 401 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 401) x y z w :=
  by exact ⟨6, 28, 28, 0, ⟨178, by decide⟩, by decide⟩
private theorem exists_402 (hp1 : Odd 402) (hp2 : Squarefree 402) (hp3 : (∀ first second : ℕ, 402 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 402) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_403 (hp1 : Odd 403) (hp2 : Squarefree 403) (hp3 : (∀ first second : ℕ, 403 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 403) x y z w :=
  by exact ⟨1, 9, 3, 39, ⟨273, by decide⟩, by decide⟩
private theorem exists_404 (hp1 : Odd 404) (hp2 : Squarefree 404) (hp3 : (∀ first second : ℕ, 404 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 404) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_405 (hp1 : Odd 405) (hp2 : Squarefree 405) (hp3 : (∀ first second : ℕ, 405 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 405) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_406 (hp1 : Odd 406) (hp2 : Squarefree 406) (hp3 : (∀ first second : ℕ, 406 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 406) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_407 (hp1 : Odd 407) (hp2 : Squarefree 407) (hp3 : (∀ first second : ℕ, 407 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 407) x y z w :=
  by exact ⟨3, 37, 9, 13, ⟨179, by decide⟩, by decide⟩
private theorem exists_408 (hp1 : Odd 408) (hp2 : Squarefree 408) (hp3 : (∀ first second : ℕ, 408 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 408) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_409 (hp1 : Odd 409) (hp2 : Squarefree 409) (hp3 : (∀ first second : ℕ, 409 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 409) x y z w :=
  by exact ⟨1, 13, 25, 29, ⟨241, by decide⟩, by decide⟩
private theorem exists_410 (hp1 : Odd 410) (hp2 : Squarefree 410) (hp3 : (∀ first second : ℕ, 410 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 410) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_411 (hp1 : Odd 411) (hp2 : Squarefree 411) (hp3 : (∀ first second : ℕ, 411 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 411) x y z w :=
  by exact ⟨1, 33, 23, 5, ⟨177, by decide⟩, by decide⟩
private theorem exists_412 (hp1 : Odd 412) (hp2 : Squarefree 412) (hp3 : (∀ first second : ℕ, 412 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 412) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_413 (hp1 : Odd 413) (hp2 : Squarefree 413) (hp3 : (∀ first second : ℕ, 413 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 413) x y z w :=
  by exact ⟨0, 16, 36, 10, ⟨200, by decide⟩, by decide⟩
private theorem exists_414 (hp1 : Odd 414) (hp2 : Squarefree 414) (hp3 : (∀ first second : ℕ, 414 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 414) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_415 (hp1 : Odd 415) (hp2 : Squarefree 415) (hp3 : (∀ first second : ℕ, 415 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 415) x y z w :=
  by exact ⟨2, 36, 18, 6, ⟨174, by decide⟩, by decide⟩
private theorem exists_416 (hp1 : Odd 416) (hp2 : Squarefree 416) (hp3 : (∀ first second : ℕ, 416 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 416) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_417 (hp1 : Odd 417) (hp2 : Squarefree 417) (hp3 : (∀ first second : ℕ, 417 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 417) x y z w :=
  by exact ⟨0, 2, 8, 40, ⟨280, by decide⟩, by decide⟩
private theorem exists_418 (hp1 : Odd 418) (hp2 : Squarefree 418) (hp3 : (∀ first second : ℕ, 418 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 418) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_419 (hp1 : Odd 419) (hp2 : Squarefree 419) (hp3 : (∀ first second : ℕ, 419 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 419) x y z w :=
  by exact ⟨1, 35, 21, 3, ⟨175, by decide⟩, by decide⟩
private theorem exists_420 (hp1 : Odd 420) (hp2 : Squarefree 420) (hp3 : (∀ first second : ℕ, 420 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 420) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_421 (hp1 : Odd 421) (hp2 : Squarefree 421) (hp3 : (∀ first second : ℕ, 421 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 421) x y z w :=
  by exact ⟨7, 7, 31, 25, ⟨233, by decide⟩, by decide⟩
private theorem exists_422 (hp1 : Odd 422) (hp2 : Squarefree 422) (hp3 : (∀ first second : ℕ, 422 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 422) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_423 (hp1 : Odd 423) (hp2 : Squarefree 423) (hp3 : (∀ first second : ℕ, 423 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 423) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_424 (hp1 : Odd 424) (hp2 : Squarefree 424) (hp3 : (∀ first second : ℕ, 424 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 424) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_425 (hp1 : Odd 425) (hp2 : Squarefree 425) (hp3 : (∀ first second : ℕ, 425 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 425) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_426 (hp1 : Odd 426) (hp2 : Squarefree 426) (hp3 : (∀ first second : ℕ, 426 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 426) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_427 (hp1 : Odd 427) (hp2 : Squarefree 427) (hp3 : (∀ first second : ℕ, 427 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 427) x y z w :=
  by exact ⟨1, 7, 17, 37, ⟨271, by decide⟩, by decide⟩
private theorem exists_428 (hp1 : Odd 428) (hp2 : Squarefree 428) (hp3 : (∀ first second : ℕ, 428 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 428) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_429 (hp1 : Odd 429) (hp2 : Squarefree 429) (hp3 : (∀ first second : ℕ, 429 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 429) x y z w :=
  by exact ⟨5, 11, 27, 29, ⟨245, by decide⟩, by decide⟩
private theorem exists_430 (hp1 : Odd 430) (hp2 : Squarefree 430) (hp3 : (∀ first second : ℕ, 430 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 430) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_431 (hp1 : Odd 431) (hp2 : Squarefree 431) (hp3 : (∀ first second : ℕ, 431 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 431) x y z w :=
  by exact ⟨2, 28, 6, 30, ⟨238, by decide⟩, by decide⟩
private theorem exists_432 (hp1 : Odd 432) (hp2 : Squarefree 432) (hp3 : (∀ first second : ℕ, 432 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 432) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_433 (hp1 : Odd 433) (hp2 : Squarefree 433) (hp3 : (∀ first second : ℕ, 433 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 433) x y z w :=
  by exact ⟨1, 37, 19, 1, ⟨175, by decide⟩, by decide⟩
private theorem exists_434 (hp1 : Odd 434) (hp2 : Squarefree 434) (hp3 : (∀ first second : ℕ, 434 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 434) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_435 (hp1 : Odd 435) (hp2 : Squarefree 435) (hp3 : (∀ first second : ℕ, 435 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 435) x y z w :=
  by exact ⟨1, 3, 19, 37, ⟨273, by decide⟩, by decide⟩
private theorem exists_436 (hp1 : Odd 436) (hp2 : Squarefree 436) (hp3 : (∀ first second : ℕ, 436 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 436) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_437 (hp1 : Odd 437) (hp2 : Squarefree 437) (hp3 : (∀ first second : ℕ, 437 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 437) x y z w :=
  by exact ⟨1, 17, 27, 27, ⟨239, by decide⟩, by decide⟩
private theorem exists_438 (hp1 : Odd 438) (hp2 : Squarefree 438) (hp3 : (∀ first second : ℕ, 438 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 438) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_439 (hp1 : Odd 439) (hp2 : Squarefree 439) (hp3 : (∀ first second : ℕ, 439 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 439) x y z w :=
  by exact ⟨2, 26, 20, 26, ⟨230, by decide⟩, by decide⟩
private theorem exists_440 (hp1 : Odd 440) (hp2 : Squarefree 440) (hp3 : (∀ first second : ℕ, 440 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 440) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_441 (hp1 : Odd 441) (hp2 : Squarefree 441) (hp3 : (∀ first second : ℕ, 441 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 441) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_442 (hp1 : Odd 442) (hp2 : Squarefree 442) (hp3 : (∀ first second : ℕ, 442 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 442) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_443 (hp1 : Odd 443) (hp2 : Squarefree 443) (hp3 : (∀ first second : ℕ, 443 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 443) x y z w :=
  by exact ⟨2, 2, 42, 0, ⟨206, by decide⟩, by decide⟩
private theorem exists_444 (hp1 : Odd 444) (hp2 : Squarefree 444) (hp3 : (∀ first second : ℕ, 444 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 444) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_445 (hp1 : Odd 445) (hp2 : Squarefree 445) (hp3 : (∀ first second : ℕ, 445 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 445) x y z w :=
  by exact ⟨5, 35, 13, 19, ⟨203, by decide⟩, by decide⟩
private theorem exists_446 (hp1 : Odd 446) (hp2 : Squarefree 446) (hp3 : (∀ first second : ℕ, 446 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 446) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_447 (hp1 : Odd 447) (hp2 : Squarefree 447) (hp3 : (∀ first second : ℕ, 447 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 447) x y z w :=
  by exact ⟨1, 9, 41, 5, ⟨207, by decide⟩, by decide⟩
private theorem exists_448 (hp1 : Odd 448) (hp2 : Squarefree 448) (hp3 : (∀ first second : ℕ, 448 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 448) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_449 (hp1 : Odd 449) (hp2 : Squarefree 449) (hp3 : (∀ first second : ℕ, 449 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 449) x y z w :=
  by exact ⟨9, 31, 23, 15, ⟨199, by decide⟩, by decide⟩
private theorem exists_450 (hp1 : Odd 450) (hp2 : Squarefree 450) (hp3 : (∀ first second : ℕ, 450 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 450) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_451 (hp1 : Odd 451) (hp2 : Squarefree 451) (hp3 : (∀ first second : ℕ, 451 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 451) x y z w :=
  by exact ⟨2, 0, 42, 6, ⟨210, by decide⟩, by decide⟩
private theorem exists_452 (hp1 : Odd 452) (hp2 : Squarefree 452) (hp3 : (∀ first second : ℕ, 452 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 452) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_453 (hp1 : Odd 453) (hp2 : Squarefree 453) (hp3 : (∀ first second : ℕ, 453 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 453) x y z w :=
  by exact ⟨1, 19, 9, 37, ⟨271, by decide⟩, by decide⟩
private theorem exists_454 (hp1 : Odd 454) (hp2 : Squarefree 454) (hp3 : (∀ first second : ℕ, 454 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 454) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_455 (hp1 : Odd 455) (hp2 : Squarefree 455) (hp3 : (∀ first second : ℕ, 455 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 455) x y z w :=
  by exact ⟨3, 41, 7, 9, ⟨179, by decide⟩, by decide⟩
private theorem exists_456 (hp1 : Odd 456) (hp2 : Squarefree 456) (hp3 : (∀ first second : ℕ, 456 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 456) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_457 (hp1 : Odd 457) (hp2 : Squarefree 457) (hp3 : (∀ first second : ℕ, 457 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 457) x y z w :=
  by exact ⟨2, 4, 32, 28, ⟨250, by decide⟩, by decide⟩
private theorem exists_458 (hp1 : Odd 458) (hp2 : Squarefree 458) (hp3 : (∀ first second : ℕ, 458 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 458) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_459 (hp1 : Odd 459) (hp2 : Squarefree 459) (hp3 : (∀ first second : ℕ, 459 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 459) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_460 (hp1 : Odd 460) (hp2 : Squarefree 460) (hp3 : (∀ first second : ℕ, 460 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 460) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_461 (hp1 : Odd 461) (hp2 : Squarefree 461) (hp3 : (∀ first second : ℕ, 461 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 461) x y z w :=
  by exact ⟨0, 40, 12, 10, ⟨184, by decide⟩, by decide⟩
private theorem exists_462 (hp1 : Odd 462) (hp2 : Squarefree 462) (hp3 : (∀ first second : ℕ, 462 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 462) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_463 (hp1 : Odd 463) (hp2 : Squarefree 463) (hp3 : (∀ first second : ℕ, 463 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 463) x y z w :=
  by exact ⟨2, 38, 2, 20, ⟨206, by decide⟩, by decide⟩
private theorem exists_464 (hp1 : Odd 464) (hp2 : Squarefree 464) (hp3 : (∀ first second : ℕ, 464 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 464) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_465 (hp1 : Odd 465) (hp2 : Squarefree 465) (hp3 : (∀ first second : ℕ, 465 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 465) x y z w :=
  by exact ⟨1, 27, 31, 13, ⟨207, by decide⟩, by decide⟩
private theorem exists_466 (hp1 : Odd 466) (hp2 : Squarefree 466) (hp3 : (∀ first second : ℕ, 466 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 466) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_467 (hp1 : Odd 467) (hp2 : Squarefree 467) (hp3 : (∀ first second : ℕ, 467 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 467) x y z w :=
  by exact ⟨3, 27, 17, 29, ⟨243, by decide⟩, by decide⟩
private theorem exists_468 (hp1 : Odd 468) (hp2 : Squarefree 468) (hp3 : (∀ first second : ℕ, 468 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 468) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_469 (hp1 : Odd 469) (hp2 : Squarefree 469) (hp3 : (∀ first second : ℕ, 469 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 469) x y z w :=
  by exact ⟨1, 11, 23, 35, ⟨271, by decide⟩, by decide⟩
private theorem exists_470 (hp1 : Odd 470) (hp2 : Squarefree 470) (hp3 : (∀ first second : ℕ, 470 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 470) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_471 (hp1 : Odd 471) (hp2 : Squarefree 471) (hp3 : (∀ first second : ℕ, 471 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 471) x y z w :=
  by exact ⟨1, 43, 5, 3, ⟨175, by decide⟩, by decide⟩
private theorem exists_472 (hp1 : Odd 472) (hp2 : Squarefree 472) (hp3 : (∀ first second : ℕ, 472 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 472) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_473 (hp1 : Odd 473) (hp2 : Squarefree 473) (hp3 : (∀ first second : ℕ, 473 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 473) x y z w :=
  by exact ⟨6, 16, 32, 24, ⟨238, by decide⟩, by decide⟩
private theorem exists_474 (hp1 : Odd 474) (hp2 : Squarefree 474) (hp3 : (∀ first second : ℕ, 474 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 474) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_475 (hp1 : Odd 475) (hp2 : Squarefree 475) (hp3 : (∀ first second : ℕ, 475 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 475) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_476 (hp1 : Odd 476) (hp2 : Squarefree 476) (hp3 : (∀ first second : ℕ, 476 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 476) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_477 (hp1 : Odd 477) (hp2 : Squarefree 477) (hp3 : (∀ first second : ℕ, 477 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 477) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_478 (hp1 : Odd 478) (hp2 : Squarefree 478) (hp3 : (∀ first second : ℕ, 478 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 478) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_479 (hp1 : Odd 479) (hp2 : Squarefree 479) (hp3 : (∀ first second : ℕ, 479 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 479) x y z w :=
  by exact ⟨1, 31, 27, 15, ⟨209, by decide⟩, by decide⟩
private theorem exists_480 (hp1 : Odd 480) (hp2 : Squarefree 480) (hp3 : (∀ first second : ℕ, 480 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 480) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_481 (hp1 : Odd 481) (hp2 : Squarefree 481) (hp3 : (∀ first second : ℕ, 481 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 481) x y z w :=
  by exact ⟨5, 9, 27, 33, ⟨267, by decide⟩, by decide⟩
private theorem exists_482 (hp1 : Odd 482) (hp2 : Squarefree 482) (hp3 : (∀ first second : ℕ, 482 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 482) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_483 (hp1 : Odd 483) (hp2 : Squarefree 483) (hp3 : (∀ first second : ℕ, 483 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 483) x y z w :=
  by exact ⟨1, 29, 19, 27, ⟨239, by decide⟩, by decide⟩
private theorem exists_484 (hp1 : Odd 484) (hp2 : Squarefree 484) (hp3 : (∀ first second : ℕ, 484 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 484) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_485 (hp1 : Odd 485) (hp2 : Squarefree 485) (hp3 : (∀ first second : ℕ, 485 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 485) x y z w :=
  by exact ⟨0, 0, 44, 2, ⟨216, by decide⟩, by decide⟩
private theorem exists_486 (hp1 : Odd 486) (hp2 : Squarefree 486) (hp3 : (∀ first second : ℕ, 486 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 486) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_487 (hp1 : Odd 487) (hp2 : Squarefree 487) (hp3 : (∀ first second : ℕ, 487 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 487) x y z w :=
  by exact ⟨1, 23, 37, 7, ⟨209, by decide⟩, by decide⟩
private theorem exists_488 (hp1 : Odd 488) (hp2 : Squarefree 488) (hp3 : (∀ first second : ℕ, 488 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 488) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_489 (hp1 : Odd 489) (hp2 : Squarefree 489) (hp3 : (∀ first second : ℕ, 489 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 489) x y z w :=
  by exact ⟨5, 15, 41, 5, ⟨213, by decide⟩, by decide⟩
private theorem exists_490 (hp1 : Odd 490) (hp2 : Squarefree 490) (hp3 : (∀ first second : ℕ, 490 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 490) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_491 (hp1 : Odd 491) (hp2 : Squarefree 491) (hp3 : (∀ first second : ℕ, 491 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 491) x y z w :=
  by exact ⟨6, 18, 40, 2, ⟨210, by decide⟩, by decide⟩
private theorem exists_492 (hp1 : Odd 492) (hp2 : Squarefree 492) (hp3 : (∀ first second : ℕ, 492 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 492) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_493 (hp1 : Odd 493) (hp2 : Squarefree 493) (hp3 : (∀ first second : ℕ, 493 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 493) x y z w :=
  by exact ⟨1, 31, 29, 13, ⟨209, by decide⟩, by decide⟩
private theorem exists_494 (hp1 : Odd 494) (hp2 : Squarefree 494) (hp3 : (∀ first second : ℕ, 494 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 494) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_495 (hp1 : Odd 495) (hp2 : Squarefree 495) (hp3 : (∀ first second : ℕ, 495 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 495) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_496 (hp1 : Odd 496) (hp2 : Squarefree 496) (hp3 : (∀ first second : ℕ, 496 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 496) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_497 (hp1 : Odd 497) (hp2 : Squarefree 497) (hp3 : (∀ first second : ℕ, 497 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 497) x y z w :=
  by exact ⟨0, 18, 40, 8, ⟨216, by decide⟩, by decide⟩
private theorem exists_498 (hp1 : Odd 498) (hp2 : Squarefree 498) (hp3 : (∀ first second : ℕ, 498 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 498) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_499 (hp1 : Odd 499) (hp2 : Squarefree 499) (hp3 : (∀ first second : ℕ, 499 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 499) x y z w :=
  by exact ⟨5, 31, 13, 29, ⟨245, by decide⟩, by decide⟩
private theorem exists_500 (hp1 : Odd 500) (hp2 : Squarefree 500) (hp3 : (∀ first second : ℕ, 500 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 500) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_501 (hp1 : Odd 501) (hp2 : Squarefree 501) (hp3 : (∀ first second : ℕ, 501 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 501) x y z w :=
  by exact ⟨2, 0, 20, 40, ⟨294, by decide⟩, by decide⟩
private theorem exists_502 (hp1 : Odd 502) (hp2 : Squarefree 502) (hp3 : (∀ first second : ℕ, 502 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 502) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_503 (hp1 : Odd 503) (hp2 : Squarefree 503) (hp3 : (∀ first second : ℕ, 503 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 503) x y z w :=
  by exact ⟨6, 14, 22, 36, ⟨278, by decide⟩, by decide⟩
private theorem exists_504 (hp1 : Odd 504) (hp2 : Squarefree 504) (hp3 : (∀ first second : ℕ, 504 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 504) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_505 (hp1 : Odd 505) (hp2 : Squarefree 505) (hp3 : (∀ first second : ℕ, 505 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 505) x y z w :=
  by exact ⟨23, 11, 37, 1, ⟨199, by decide⟩, by decide⟩
private theorem exists_506 (hp1 : Odd 506) (hp2 : Squarefree 506) (hp3 : (∀ first second : ℕ, 506 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 506) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_507 (hp1 : Odd 507) (hp2 : Squarefree 507) (hp3 : (∀ first second : ℕ, 507 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 507) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 13 (by decide))
private theorem exists_508 (hp1 : Odd 508) (hp2 : Squarefree 508) (hp3 : (∀ first second : ℕ, 508 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 508) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_509 (hp1 : Odd 509) (hp2 : Squarefree 509) (hp3 : (∀ first second : ℕ, 509 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 509) x y z w :=
  by exact ⟨9, 41, 7, 15, ⟨199, by decide⟩, by decide⟩
private theorem exists_510 (hp1 : Odd 510) (hp2 : Squarefree 510) (hp3 : (∀ first second : ℕ, 510 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 510) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_511 (hp1 : Odd 511) (hp2 : Squarefree 511) (hp3 : (∀ first second : ℕ, 511 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 511) x y z w :=
  by exact ⟨2, 34, 10, 28, ⟨242, by decide⟩, by decide⟩
private theorem exists_512 (hp1 : Odd 512) (hp2 : Squarefree 512) (hp3 : (∀ first second : ℕ, 512 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 512) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_513 (hp1 : Odd 513) (hp2 : Squarefree 513) (hp3 : (∀ first second : ℕ, 513 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 513) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_514 (hp1 : Odd 514) (hp2 : Squarefree 514) (hp3 : (∀ first second : ℕ, 514 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 514) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_515 (hp1 : Odd 515) (hp2 : Squarefree 515) (hp3 : (∀ first second : ℕ, 515 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 515) x y z w :=
  by exact ⟨3, 1, 33, 31, ⟨269, by decide⟩, by decide⟩
private theorem exists_516 (hp1 : Odd 516) (hp2 : Squarefree 516) (hp3 : (∀ first second : ℕ, 516 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 516) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_517 (hp1 : Odd 517) (hp2 : Squarefree 517) (hp3 : (∀ first second : ℕ, 517 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 517) x y z w :=
  by exact ⟨1, 5, 41, 19, ⟨241, by decide⟩, by decide⟩
private theorem exists_518 (hp1 : Odd 518) (hp2 : Squarefree 518) (hp3 : (∀ first second : ℕ, 518 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 518) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_519 (hp1 : Odd 519) (hp2 : Squarefree 519) (hp3 : (∀ first second : ℕ, 519 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 519) x y z w :=
  by exact ⟨3, 29, 1, 35, ⟨269, by decide⟩, by decide⟩
private theorem exists_520 (hp1 : Odd 520) (hp2 : Squarefree 520) (hp3 : (∀ first second : ℕ, 520 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 520) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_521 (hp1 : Odd 521) (hp2 : Squarefree 521) (hp3 : (∀ first second : ℕ, 521 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 521) x y z w :=
  by exact ⟨0, 38, 24, 8, ⟨200, by decide⟩, by decide⟩
private theorem exists_522 (hp1 : Odd 522) (hp2 : Squarefree 522) (hp3 : (∀ first second : ℕ, 522 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 522) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_523 (hp1 : Odd 523) (hp2 : Squarefree 523) (hp3 : (∀ first second : ℕ, 523 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 523) x y z w :=
  by exact ⟨1, 41, 11, 17, ⟨209, by decide⟩, by decide⟩
private theorem exists_524 (hp1 : Odd 524) (hp2 : Squarefree 524) (hp3 : (∀ first second : ℕ, 524 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 524) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_525 (hp1 : Odd 525) (hp2 : Squarefree 525) (hp3 : (∀ first second : ℕ, 525 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 525) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_526 (hp1 : Odd 526) (hp2 : Squarefree 526) (hp3 : (∀ first second : ℕ, 526 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 526) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_527 (hp1 : Odd 527) (hp2 : Squarefree 527) (hp3 : (∀ first second : ℕ, 527 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 527) x y z w :=
  by exact ⟨1, 37, 3, 27, ⟨239, by decide⟩, by decide⟩
private theorem exists_528 (hp1 : Odd 528) (hp2 : Squarefree 528) (hp3 : (∀ first second : ℕ, 528 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 528) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_529 (hp1 : Odd 529) (hp2 : Squarefree 529) (hp3 : (∀ first second : ℕ, 529 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 529) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 23 (by decide))
private theorem exists_530 (hp1 : Odd 530) (hp2 : Squarefree 530) (hp3 : (∀ first second : ℕ, 530 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 530) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_531 (hp1 : Odd 531) (hp2 : Squarefree 531) (hp3 : (∀ first second : ℕ, 531 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 531) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_532 (hp1 : Odd 532) (hp2 : Squarefree 532) (hp3 : (∀ first second : ℕ, 532 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 532) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_533 (hp1 : Odd 533) (hp2 : Squarefree 533) (hp3 : (∀ first second : ℕ, 533 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 533) x y z w :=
  by exact ⟨3, 9, 41, 19, ⟨243, by decide⟩, by decide⟩
private theorem exists_534 (hp1 : Odd 534) (hp2 : Squarefree 534) (hp3 : (∀ first second : ℕ, 534 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 534) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_535 (hp1 : Odd 535) (hp2 : Squarefree 535) (hp3 : (∀ first second : ℕ, 535 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 535) x y z w :=
  by exact ⟨2, 10, 44, 10, ⟨230, by decide⟩, by decide⟩

private theorem block_386_410 (core : ℕ) (hlo : 386 ≤ core) (hhi : core ≤ 410) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_386 h0 h1 h2
  · exact exists_387 h0 h1 h2
  · exact exists_388 h0 h1 h2
  · exact exists_389 h0 h1 h2
  · exact exists_390 h0 h1 h2
  · exact exists_391 h0 h1 h2
  · exact exists_392 h0 h1 h2
  · exact exists_393 h0 h1 h2
  · exact exists_394 h0 h1 h2
  · exact exists_395 h0 h1 h2
  · exact exists_396 h0 h1 h2
  · exact exists_397 h0 h1 h2
  · exact exists_398 h0 h1 h2
  · exact exists_399 h0 h1 h2
  · exact exists_400 h0 h1 h2
  · exact exists_401 h0 h1 h2
  · exact exists_402 h0 h1 h2
  · exact exists_403 h0 h1 h2
  · exact exists_404 h0 h1 h2
  · exact exists_405 h0 h1 h2
  · exact exists_406 h0 h1 h2
  · exact exists_407 h0 h1 h2
  · exact exists_408 h0 h1 h2
  · exact exists_409 h0 h1 h2
  · exact exists_410 h0 h1 h2
private theorem block_411_435 (core : ℕ) (hlo : 411 ≤ core) (hhi : core ≤ 435) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_411 h0 h1 h2
  · exact exists_412 h0 h1 h2
  · exact exists_413 h0 h1 h2
  · exact exists_414 h0 h1 h2
  · exact exists_415 h0 h1 h2
  · exact exists_416 h0 h1 h2
  · exact exists_417 h0 h1 h2
  · exact exists_418 h0 h1 h2
  · exact exists_419 h0 h1 h2
  · exact exists_420 h0 h1 h2
  · exact exists_421 h0 h1 h2
  · exact exists_422 h0 h1 h2
  · exact exists_423 h0 h1 h2
  · exact exists_424 h0 h1 h2
  · exact exists_425 h0 h1 h2
  · exact exists_426 h0 h1 h2
  · exact exists_427 h0 h1 h2
  · exact exists_428 h0 h1 h2
  · exact exists_429 h0 h1 h2
  · exact exists_430 h0 h1 h2
  · exact exists_431 h0 h1 h2
  · exact exists_432 h0 h1 h2
  · exact exists_433 h0 h1 h2
  · exact exists_434 h0 h1 h2
  · exact exists_435 h0 h1 h2
private theorem block_436_460 (core : ℕ) (hlo : 436 ≤ core) (hhi : core ≤ 460) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_436 h0 h1 h2
  · exact exists_437 h0 h1 h2
  · exact exists_438 h0 h1 h2
  · exact exists_439 h0 h1 h2
  · exact exists_440 h0 h1 h2
  · exact exists_441 h0 h1 h2
  · exact exists_442 h0 h1 h2
  · exact exists_443 h0 h1 h2
  · exact exists_444 h0 h1 h2
  · exact exists_445 h0 h1 h2
  · exact exists_446 h0 h1 h2
  · exact exists_447 h0 h1 h2
  · exact exists_448 h0 h1 h2
  · exact exists_449 h0 h1 h2
  · exact exists_450 h0 h1 h2
  · exact exists_451 h0 h1 h2
  · exact exists_452 h0 h1 h2
  · exact exists_453 h0 h1 h2
  · exact exists_454 h0 h1 h2
  · exact exists_455 h0 h1 h2
  · exact exists_456 h0 h1 h2
  · exact exists_457 h0 h1 h2
  · exact exists_458 h0 h1 h2
  · exact exists_459 h0 h1 h2
  · exact exists_460 h0 h1 h2
private theorem block_461_485 (core : ℕ) (hlo : 461 ≤ core) (hhi : core ≤ 485) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_461 h0 h1 h2
  · exact exists_462 h0 h1 h2
  · exact exists_463 h0 h1 h2
  · exact exists_464 h0 h1 h2
  · exact exists_465 h0 h1 h2
  · exact exists_466 h0 h1 h2
  · exact exists_467 h0 h1 h2
  · exact exists_468 h0 h1 h2
  · exact exists_469 h0 h1 h2
  · exact exists_470 h0 h1 h2
  · exact exists_471 h0 h1 h2
  · exact exists_472 h0 h1 h2
  · exact exists_473 h0 h1 h2
  · exact exists_474 h0 h1 h2
  · exact exists_475 h0 h1 h2
  · exact exists_476 h0 h1 h2
  · exact exists_477 h0 h1 h2
  · exact exists_478 h0 h1 h2
  · exact exists_479 h0 h1 h2
  · exact exists_480 h0 h1 h2
  · exact exists_481 h0 h1 h2
  · exact exists_482 h0 h1 h2
  · exact exists_483 h0 h1 h2
  · exact exists_484 h0 h1 h2
  · exact exists_485 h0 h1 h2
private theorem block_486_510 (core : ℕ) (hlo : 486 ≤ core) (hhi : core ≤ 510) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_486 h0 h1 h2
  · exact exists_487 h0 h1 h2
  · exact exists_488 h0 h1 h2
  · exact exists_489 h0 h1 h2
  · exact exists_490 h0 h1 h2
  · exact exists_491 h0 h1 h2
  · exact exists_492 h0 h1 h2
  · exact exists_493 h0 h1 h2
  · exact exists_494 h0 h1 h2
  · exact exists_495 h0 h1 h2
  · exact exists_496 h0 h1 h2
  · exact exists_497 h0 h1 h2
  · exact exists_498 h0 h1 h2
  · exact exists_499 h0 h1 h2
  · exact exists_500 h0 h1 h2
  · exact exists_501 h0 h1 h2
  · exact exists_502 h0 h1 h2
  · exact exists_503 h0 h1 h2
  · exact exists_504 h0 h1 h2
  · exact exists_505 h0 h1 h2
  · exact exists_506 h0 h1 h2
  · exact exists_507 h0 h1 h2
  · exact exists_508 h0 h1 h2
  · exact exists_509 h0 h1 h2
  · exact exists_510 h0 h1 h2
private theorem block_511_535 (core : ℕ) (hlo : 511 ≤ core) (hhi : core ≤ 535) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_511 h0 h1 h2
  · exact exists_512 h0 h1 h2
  · exact exists_513 h0 h1 h2
  · exact exists_514 h0 h1 h2
  · exact exists_515 h0 h1 h2
  · exact exists_516 h0 h1 h2
  · exact exists_517 h0 h1 h2
  · exact exists_518 h0 h1 h2
  · exact exists_519 h0 h1 h2
  · exact exists_520 h0 h1 h2
  · exact exists_521 h0 h1 h2
  · exact exists_522 h0 h1 h2
  · exact exists_523 h0 h1 h2
  · exact exists_524 h0 h1 h2
  · exact exists_525 h0 h1 h2
  · exact exists_526 h0 h1 h2
  · exact exists_527 h0 h1 h2
  · exact exists_528 h0 h1 h2
  · exact exists_529 h0 h1 h2
  · exact exists_530 h0 h1 h2
  · exact exists_531 h0 h1 h2
  · exact exists_532 h0 h1 h2
  · exact exists_533 h0 h1 h2
  · exact exists_534 h0 h1 h2
  · exact exists_535 h0 h1 h2

private theorem of_range (core : ℕ) (hlo : 386 ≤ core) (hN : core ≤ 535) (h0 : Odd core) (h1 : Squarefree core) (h2 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 411 with h411 | h411
  · exact block_386_410 core hlo (Nat.lt_succ_iff.mp h411) h0 h1 h2
  rcases Nat.lt_or_ge core 436 with h436 | h436
  · exact block_411_435 core h411 (Nat.lt_succ_iff.mp h436) h0 h1 h2
  rcases Nat.lt_or_ge core 461 with h461 | h461
  · exact block_436_460 core h436 (Nat.lt_succ_iff.mp h461) h0 h1 h2
  rcases Nat.lt_or_ge core 486 with h486 | h486
  · exact block_461_485 core h461 (Nat.lt_succ_iff.mp h486) h0 h1 h2
  rcases Nat.lt_or_ge core 511 with h511 | h511
  · exact block_486_510 core h486 (Nat.lt_succ_iff.mp h511) h0 h1 h2
  exact block_511_535 core h511 hN h0 h1 h2

def H1 : Prop := ∀ core : ℕ, 385 < core → core ≤ 535 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop := ∀ core : ℕ, 535 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hlo hhi h0 h1 h2
  have hl : 386 ≤ core := by omega
  exact of_range core hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 core hlo a0 a1 a2
  by_cases hle : core ≤ 535
  · exact h1 core hlo hle a0 a1 a2
  · exact h2 core (by omega) a0 a1 a2

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1_H2_R1
