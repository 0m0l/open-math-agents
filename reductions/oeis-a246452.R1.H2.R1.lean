import OMAReductions.R_oeis_a246452_R1
import Mathlib

/-
  Every m with 400 < m ≤ 550 satisfies the leftover claim H2 of oeis-a246452.R1, by explicit witnesses.
  The leftover is every m > 550.
-/

namespace OMA.R_oeis_a246452_R1_H2_R1

open OMA.S_oeis_a246452

private theorem exists_401 (ha : InA 401) (hg : 1 < 401) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 401 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_402 (ha : InA 402) (hg : 1 < 402) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 402 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_403 (ha : InA 403) (hg : 1 < 403) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 403 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_404 (ha : InA 404) (hg : 1 < 404) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 404 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_405 (ha : InA 405) (hg : 1 < 405) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 405 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_406 (ha : InA 406) (hg : 1 < 406) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 406 = a + b :=
  ⟨6, 400, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (ha : InA 407) (hg : 1 < 407) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 407 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_408 (ha : InA 408) (hg : 1 < 408) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 408 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_409 (ha : InA 409) (hg : 1 < 409) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 409 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_410 (ha : InA 410) (hg : 1 < 410) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 410 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_411 (ha : InA 411) (hg : 1 < 411) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 411 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_412 (ha : InA 412) (hg : 1 < 412) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 412 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_413 (ha : InA 413) (hg : 1 < 413) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 413 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_414 (ha : InA 414) (hg : 1 < 414) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 414 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_415 (ha : InA 415) (hg : 1 < 415) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 415 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_416 (ha : InA 416) (hg : 1 < 416) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 416 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_417 (ha : InA 417) (hg : 1 < 417) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 417 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_418 (ha : InA 418) (hg : 1 < 418) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 418 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_419 (ha : InA 419) (hg : 1 < 419) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 419 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_420 (ha : InA 420) (hg : 1 < 420) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 420 = a + b :=
  ⟨14, 406, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (ha : InA 421) (hg : 1 < 421) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 421 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_422 (ha : InA 422) (hg : 1 < 422) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 422 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_423 (ha : InA 423) (hg : 1 < 423) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 423 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_424 (ha : InA 424) (hg : 1 < 424) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 424 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_425 (ha : InA 425) (hg : 1 < 425) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 425 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_426 (ha : InA 426) (hg : 1 < 426) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 426 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_427 (ha : InA 427) (hg : 1 < 427) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 427 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_428 (ha : InA 428) (hg : 1 < 428) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 428 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_429 (ha : InA 429) (hg : 1 < 429) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 429 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_430 (ha : InA 430) (hg : 1 < 430) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 430 = a + b :=
  ⟨10, 420, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (ha : InA 431) (hg : 1 < 431) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 431 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_432 (ha : InA 432) (hg : 1 < 432) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 432 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_433 (ha : InA 433) (hg : 1 < 433) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 433 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_434 (ha : InA 434) (hg : 1 < 434) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 434 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_435 (ha : InA 435) (hg : 1 < 435) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 435 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_436 (ha : InA 436) (hg : 1 < 436) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 436 = a + b :=
  ⟨6, 430, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (ha : InA 437) (hg : 1 < 437) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 437 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_438 (ha : InA 438) (hg : 1 < 438) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 438 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_439 (ha : InA 439) (hg : 1 < 439) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 439 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_440 (ha : InA 440) (hg : 1 < 440) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 440 = a + b :=
  ⟨4, 436, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (ha : InA 441) (hg : 1 < 441) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 441 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_442 (ha : InA 442) (hg : 1 < 442) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 442 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_443 (ha : InA 443) (hg : 1 < 443) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 443 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_444 (ha : InA 444) (hg : 1 < 444) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 444 = a + b :=
  ⟨4, 440, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (ha : InA 445) (hg : 1 < 445) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 445 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_446 (ha : InA 446) (hg : 1 < 446) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 446 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_447 (ha : InA 447) (hg : 1 < 447) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 447 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_448 (ha : InA 448) (hg : 1 < 448) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 448 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_449 (ha : InA 449) (hg : 1 < 449) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 449 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_450 (ha : InA 450) (hg : 1 < 450) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 450 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_451 (ha : InA 451) (hg : 1 < 451) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 451 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_452 (ha : InA 452) (hg : 1 < 452) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 452 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_453 (ha : InA 453) (hg : 1 < 453) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 453 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_454 (ha : InA 454) (hg : 1 < 454) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 454 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_455 (ha : InA 455) (hg : 1 < 455) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 455 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_456 (ha : InA 456) (hg : 1 < 456) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 456 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_457 (ha : InA 457) (hg : 1 < 457) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 457 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_458 (ha : InA 458) (hg : 1 < 458) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 458 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_459 (ha : InA 459) (hg : 1 < 459) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 459 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_460 (ha : InA 460) (hg : 1 < 460) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 460 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_461 (ha : InA 461) (hg : 1 < 461) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 461 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_462 (ha : InA 462) (hg : 1 < 462) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 462 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_463 (ha : InA 463) (hg : 1 < 463) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 463 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_464 (ha : InA 464) (hg : 1 < 464) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 464 = a + b :=
  ⟨20, 444, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (ha : InA 465) (hg : 1 < 465) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 465 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_466 (ha : InA 466) (hg : 1 < 466) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 466 = a + b :=
  ⟨2, 464, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (ha : InA 467) (hg : 1 < 467) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 467 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_468 (ha : InA 468) (hg : 1 < 468) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 468 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_469 (ha : InA 469) (hg : 1 < 469) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 469 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_470 (ha : InA 470) (hg : 1 < 470) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 470 = a + b :=
  ⟨4, 466, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (ha : InA 471) (hg : 1 < 471) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 471 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_472 (ha : InA 472) (hg : 1 < 472) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 472 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_473 (ha : InA 473) (hg : 1 < 473) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 473 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_474 (ha : InA 474) (hg : 1 < 474) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 474 = a + b :=
  ⟨4, 470, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (ha : InA 475) (hg : 1 < 475) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 475 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_476 (ha : InA 476) (hg : 1 < 476) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 476 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_477 (ha : InA 477) (hg : 1 < 477) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 477 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_478 (ha : InA 478) (hg : 1 < 478) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 478 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_479 (ha : InA 479) (hg : 1 < 479) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 479 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_480 (ha : InA 480) (hg : 1 < 480) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 480 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_481 (ha : InA 481) (hg : 1 < 481) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 481 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_482 (ha : InA 482) (hg : 1 < 482) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 482 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_483 (ha : InA 483) (hg : 1 < 483) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 483 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_484 (ha : InA 484) (hg : 1 < 484) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 484 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_485 (ha : InA 485) (hg : 1 < 485) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 485 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_486 (ha : InA 486) (hg : 1 < 486) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 486 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_487 (ha : InA 487) (hg : 1 < 487) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 487 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_488 (ha : InA 488) (hg : 1 < 488) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 488 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_489 (ha : InA 489) (hg : 1 < 489) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 489 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_490 (ha : InA 490) (hg : 1 < 490) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 490 = a + b :=
  ⟨16, 474, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (ha : InA 491) (hg : 1 < 491) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 491 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_492 (ha : InA 492) (hg : 1 < 492) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 492 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_493 (ha : InA 493) (hg : 1 < 493) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 493 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_494 (ha : InA 494) (hg : 1 < 494) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 494 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_495 (ha : InA 495) (hg : 1 < 495) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 495 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_496 (ha : InA 496) (hg : 1 < 496) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 496 = a + b :=
  ⟨6, 490, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (ha : InA 497) (hg : 1 < 497) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 497 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_498 (ha : InA 498) (hg : 1 < 498) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 498 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_499 (ha : InA 499) (hg : 1 < 499) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 499 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_500 (ha : InA 500) (hg : 1 < 500) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 500 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_501 (ha : InA 501) (hg : 1 < 501) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 501 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_502 (ha : InA 502) (hg : 1 < 502) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 502 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_503 (ha : InA 503) (hg : 1 < 503) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 503 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_504 (ha : InA 504) (hg : 1 < 504) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 504 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_505 (ha : InA 505) (hg : 1 < 505) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 505 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_506 (ha : InA 506) (hg : 1 < 506) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 506 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_507 (ha : InA 507) (hg : 1 < 507) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 507 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_508 (ha : InA 508) (hg : 1 < 508) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 508 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_509 (ha : InA 509) (hg : 1 < 509) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 509 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_510 (ha : InA 510) (hg : 1 < 510) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 510 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_511 (ha : InA 511) (hg : 1 < 511) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 511 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_512 (ha : InA 512) (hg : 1 < 512) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 512 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_513 (ha : InA 513) (hg : 1 < 513) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 513 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_514 (ha : InA 514) (hg : 1 < 514) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 514 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_515 (ha : InA 515) (hg : 1 < 515) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 515 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_516 (ha : InA 516) (hg : 1 < 516) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 516 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_517 (ha : InA 517) (hg : 1 < 517) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 517 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_518 (ha : InA 518) (hg : 1 < 518) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 518 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_519 (ha : InA 519) (hg : 1 < 519) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 519 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_520 (ha : InA 520) (hg : 1 < 520) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 520 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_521 (ha : InA 521) (hg : 1 < 521) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 521 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_522 (ha : InA 522) (hg : 1 < 522) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 522 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_523 (ha : InA 523) (hg : 1 < 523) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 523 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_524 (ha : InA 524) (hg : 1 < 524) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 524 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_525 (ha : InA 525) (hg : 1 < 525) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 525 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_526 (ha : InA 526) (hg : 1 < 526) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 526 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_527 (ha : InA 527) (hg : 1 < 527) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 527 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_528 (ha : InA 528) (hg : 1 < 528) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 528 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_529 (ha : InA 529) (hg : 1 < 529) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 529 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_530 (ha : InA 530) (hg : 1 < 530) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 530 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_531 (ha : InA 531) (hg : 1 < 531) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 531 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_532 (ha : InA 532) (hg : 1 < 532) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 532 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_533 (ha : InA 533) (hg : 1 < 533) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 533 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_534 (ha : InA 534) (hg : 1 < 534) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 534 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_535 (ha : InA 535) (hg : 1 < 535) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 535 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_536 (ha : InA 536) (hg : 1 < 536) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 536 = a + b :=
  ⟨40, 496, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (ha : InA 537) (hg : 1 < 537) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 537 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_538 (ha : InA 538) (hg : 1 < 538) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 538 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_539 (ha : InA 539) (hg : 1 < 539) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 539 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_540 (ha : InA 540) (hg : 1 < 540) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 540 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_541 (ha : InA 541) (hg : 1 < 541) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 541 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_542 (ha : InA 542) (hg : 1 < 542) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 542 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_543 (ha : InA 543) (hg : 1 < 543) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 543 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_544 (ha : InA 544) (hg : 1 < 544) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 544 = a + b :=
  ⟨54, 490, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (ha : InA 545) (hg : 1 < 545) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 545 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_546 (ha : InA 546) (hg : 1 < 546) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 546 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_547 (ha : InA 547) (hg : 1 < 547) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 547 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_548 (ha : InA 548) (hg : 1 < 548) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 548 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_549 (ha : InA 549) (hg : 1 < 549) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 549 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_550 (ha : InA 550) (hg : 1 < 550) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 550 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_block_401_420 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 420) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_401 ha hg
  · exact exists_402 ha hg
  · exact exists_403 ha hg
  · exact exists_404 ha hg
  · exact exists_405 ha hg
  · exact exists_406 ha hg
  · exact exists_407 ha hg
  · exact exists_408 ha hg
  · exact exists_409 ha hg
  · exact exists_410 ha hg
  · exact exists_411 ha hg
  · exact exists_412 ha hg
  · exact exists_413 ha hg
  · exact exists_414 ha hg
  · exact exists_415 ha hg
  · exact exists_416 ha hg
  · exact exists_417 ha hg
  · exact exists_418 ha hg
  · exact exists_419 ha hg
  · exact exists_420 ha hg
private theorem exists_block_421_440 (m : ℕ) (hlo : 421 ≤ m) (hhi : m ≤ 440) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_421 ha hg
  · exact exists_422 ha hg
  · exact exists_423 ha hg
  · exact exists_424 ha hg
  · exact exists_425 ha hg
  · exact exists_426 ha hg
  · exact exists_427 ha hg
  · exact exists_428 ha hg
  · exact exists_429 ha hg
  · exact exists_430 ha hg
  · exact exists_431 ha hg
  · exact exists_432 ha hg
  · exact exists_433 ha hg
  · exact exists_434 ha hg
  · exact exists_435 ha hg
  · exact exists_436 ha hg
  · exact exists_437 ha hg
  · exact exists_438 ha hg
  · exact exists_439 ha hg
  · exact exists_440 ha hg
private theorem exists_block_441_460 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 460) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_441 ha hg
  · exact exists_442 ha hg
  · exact exists_443 ha hg
  · exact exists_444 ha hg
  · exact exists_445 ha hg
  · exact exists_446 ha hg
  · exact exists_447 ha hg
  · exact exists_448 ha hg
  · exact exists_449 ha hg
  · exact exists_450 ha hg
  · exact exists_451 ha hg
  · exact exists_452 ha hg
  · exact exists_453 ha hg
  · exact exists_454 ha hg
  · exact exists_455 ha hg
  · exact exists_456 ha hg
  · exact exists_457 ha hg
  · exact exists_458 ha hg
  · exact exists_459 ha hg
  · exact exists_460 ha hg
private theorem exists_block_461_480 (m : ℕ) (hlo : 461 ≤ m) (hhi : m ≤ 480) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_461 ha hg
  · exact exists_462 ha hg
  · exact exists_463 ha hg
  · exact exists_464 ha hg
  · exact exists_465 ha hg
  · exact exists_466 ha hg
  · exact exists_467 ha hg
  · exact exists_468 ha hg
  · exact exists_469 ha hg
  · exact exists_470 ha hg
  · exact exists_471 ha hg
  · exact exists_472 ha hg
  · exact exists_473 ha hg
  · exact exists_474 ha hg
  · exact exists_475 ha hg
  · exact exists_476 ha hg
  · exact exists_477 ha hg
  · exact exists_478 ha hg
  · exact exists_479 ha hg
  · exact exists_480 ha hg
private theorem exists_block_481_500 (m : ℕ) (hlo : 481 ≤ m) (hhi : m ≤ 500) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_481 ha hg
  · exact exists_482 ha hg
  · exact exists_483 ha hg
  · exact exists_484 ha hg
  · exact exists_485 ha hg
  · exact exists_486 ha hg
  · exact exists_487 ha hg
  · exact exists_488 ha hg
  · exact exists_489 ha hg
  · exact exists_490 ha hg
  · exact exists_491 ha hg
  · exact exists_492 ha hg
  · exact exists_493 ha hg
  · exact exists_494 ha hg
  · exact exists_495 ha hg
  · exact exists_496 ha hg
  · exact exists_497 ha hg
  · exact exists_498 ha hg
  · exact exists_499 ha hg
  · exact exists_500 ha hg
private theorem exists_block_501_520 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 520) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_501 ha hg
  · exact exists_502 ha hg
  · exact exists_503 ha hg
  · exact exists_504 ha hg
  · exact exists_505 ha hg
  · exact exists_506 ha hg
  · exact exists_507 ha hg
  · exact exists_508 ha hg
  · exact exists_509 ha hg
  · exact exists_510 ha hg
  · exact exists_511 ha hg
  · exact exists_512 ha hg
  · exact exists_513 ha hg
  · exact exists_514 ha hg
  · exact exists_515 ha hg
  · exact exists_516 ha hg
  · exact exists_517 ha hg
  · exact exists_518 ha hg
  · exact exists_519 ha hg
  · exact exists_520 ha hg
private theorem exists_block_521_540 (m : ℕ) (hlo : 521 ≤ m) (hhi : m ≤ 540) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_521 ha hg
  · exact exists_522 ha hg
  · exact exists_523 ha hg
  · exact exists_524 ha hg
  · exact exists_525 ha hg
  · exact exists_526 ha hg
  · exact exists_527 ha hg
  · exact exists_528 ha hg
  · exact exists_529 ha hg
  · exact exists_530 ha hg
  · exact exists_531 ha hg
  · exact exists_532 ha hg
  · exact exists_533 ha hg
  · exact exists_534 ha hg
  · exact exists_535 ha hg
  · exact exists_536 ha hg
  · exact exists_537 ha hg
  · exact exists_538 ha hg
  · exact exists_539 ha hg
  · exact exists_540 ha hg
private theorem exists_block_541_550 (m : ℕ) (hlo : 541 ≤ m) (hhi : m ≤ 550) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_541 ha hg
  · exact exists_542 ha hg
  · exact exists_543 ha hg
  · exact exists_544 ha hg
  · exact exists_545 ha hg
  · exact exists_546 ha hg
  · exact exists_547 ha hg
  · exact exists_548 ha hg
  · exact exists_549 ha hg
  · exact exists_550 ha hg

private theorem exists_of_range (m : ℕ) (hn : 400 < m) (hN : m ≤ 550) (ha : InA m) (hg : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  rcases Nat.lt_or_ge m 421 with h421 | h421
  · exact exists_block_401_420 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) ha hg
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact exists_block_421_440 m h421 (Nat.lt_succ_iff.mp h441) ha hg
  rcases Nat.lt_or_ge m 461 with h461 | h461
  · exact exists_block_441_460 m h441 (Nat.lt_succ_iff.mp h461) ha hg
  rcases Nat.lt_or_ge m 481 with h481 | h481
  · exact exists_block_461_480 m h461 (Nat.lt_succ_iff.mp h481) ha hg
  rcases Nat.lt_or_ge m 501 with h501 | h501
  · exact exists_block_481_500 m h481 (Nat.lt_succ_iff.mp h501) ha hg
  rcases Nat.lt_or_ge m 521 with h521 | h521
  · exact exists_block_501_520 m h501 (Nat.lt_succ_iff.mp h521) ha hg
  rcases Nat.lt_or_ge m 541 with h541 | h541
  · exact exists_block_521_540 m h521 (Nat.lt_succ_iff.mp h541) ha hg
  exact exists_block_541_550 m h541 hN ha hg

def H1 : Prop :=
  ∀ m : ℕ, 400 < m → m ≤ 550 → InA m → 1 < m →
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

def H2 : Prop :=
  ∀ m : ℕ, 550 < m → InA m → 1 < m →
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

theorem H1_holds : H1 := by
  intro m hn hN ha hg
  exact exists_of_range m hn hN ha hg

theorem main : H1 → H2 → OMA.R_oeis_a246452_R1.H2 := by
  intro h1 h2 m hn ha hg
  rcases Nat.lt_or_ge 550 m with h | h
  · exact h2 m h ha hg
  · exact h1 m hn h ha hg

end OMA.R_oeis_a246452_R1_H2_R1
