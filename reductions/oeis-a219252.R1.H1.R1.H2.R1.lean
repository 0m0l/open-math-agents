import OMAReductions.R_oeis_a219252_R1_H1_R1
import Mathlib

/-
  Every m with 401 ≤ m ≤ 550: if m is odd, m = p + 4q with p, q prime.
  The leftover is every m > 550.
-/

namespace OMA.R_oeis_a219252_R1_H1_R1_H2_R1

private theorem exists_401 (ho : Odd 401) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 401 = p + 4 * q :=
  ⟨389, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 402 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_403 (ho : Odd 403) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 403 = p + 4 * q :=
  ⟨383, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 404 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_405 (ho : Odd 405) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 405 = p + 4 * q :=
  ⟨397, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 406 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_407 (ho : Odd 407) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 407 = p + 4 * q :=
  ⟨379, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 408 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_409 (ho : Odd 409) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 409 = p + 4 * q :=
  ⟨401, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 410 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_411 (ho : Odd 411) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 411 = p + 4 * q :=
  ⟨383, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 412 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_413 (ho : Odd 413) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 413 = p + 4 * q :=
  ⟨401, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 414 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_415 (ho : Odd 415) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 415 = p + 4 * q :=
  ⟨347, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 416 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_417 (ho : Odd 417) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 417 = p + 4 * q :=
  ⟨409, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 418 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_419 (ho : Odd 419) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 419 = p + 4 * q :=
  ⟨367, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 420 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_421 (ho : Odd 421) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 421 = p + 4 * q :=
  ⟨409, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (ho : Odd 422) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 422 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_423 (ho : Odd 423) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 423 = p + 4 * q :=
  ⟨379, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 424 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_425 (ho : Odd 425) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 425 = p + 4 * q :=
  ⟨397, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 426 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_427 (ho : Odd 427) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 427 = p + 4 * q :=
  ⟨419, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 428 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_429 (ho : Odd 429) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 429 = p + 4 * q :=
  ⟨421, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 430 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_431 (ho : Odd 431) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 431 = p + 4 * q :=
  ⟨419, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 432 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_433 (ho : Odd 433) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 433 = p + 4 * q :=
  ⟨421, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 434 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_435 (ho : Odd 435) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 435 = p + 4 * q :=
  ⟨383, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 436 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_437 (ho : Odd 437) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 437 = p + 4 * q :=
  ⟨409, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 438 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_439 (ho : Odd 439) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 439 = p + 4 * q :=
  ⟨431, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 440 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_441 (ho : Odd 441) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 441 = p + 4 * q :=
  ⟨433, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 442 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_443 (ho : Odd 443) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 443 = p + 4 * q :=
  ⟨431, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 444 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_445 (ho : Odd 445) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 445 = p + 4 * q :=
  ⟨433, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 446 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_447 (ho : Odd 447) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 447 = p + 4 * q :=
  ⟨439, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 448 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_449 (ho : Odd 449) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 449 = p + 4 * q :=
  ⟨421, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 450 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_451 (ho : Odd 451) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 451 = p + 4 * q :=
  ⟨443, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 452 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_453 (ho : Odd 453) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 453 = p + 4 * q :=
  ⟨433, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 454 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_455 (ho : Odd 455) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 455 = p + 4 * q :=
  ⟨443, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 456 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_457 (ho : Odd 457) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 457 = p + 4 * q :=
  ⟨449, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 458 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_459 (ho : Odd 459) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 459 = p + 4 * q :=
  ⟨439, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 460 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_461 (ho : Odd 461) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 461 = p + 4 * q :=
  ⟨449, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (ho : Odd 462) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 462 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_463 (ho : Odd 463) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 463 = p + 4 * q :=
  ⟨443, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (ho : Odd 464) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 464 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_465 (ho : Odd 465) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 465 = p + 4 * q :=
  ⟨457, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 466 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_467 (ho : Odd 467) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 467 = p + 4 * q :=
  ⟨439, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (ho : Odd 468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 468 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_469 (ho : Odd 469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 469 = p + 4 * q :=
  ⟨461, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 470 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_471 (ho : Odd 471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 471 = p + 4 * q :=
  ⟨463, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 472 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_473 (ho : Odd 473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 473 = p + 4 * q :=
  ⟨461, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 474 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_475 (ho : Odd 475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 475 = p + 4 * q :=
  ⟨467, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 476 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_477 (ho : Odd 477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 477 = p + 4 * q :=
  ⟨457, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 478 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_479 (ho : Odd 479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 479 = p + 4 * q :=
  ⟨467, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (ho : Odd 480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 480 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_481 (ho : Odd 481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 481 = p + 4 * q :=
  ⟨461, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 482 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_483 (ho : Odd 483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 483 = p + 4 * q :=
  ⟨463, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (ho : Odd 484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 484 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_485 (ho : Odd 485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 485 = p + 4 * q :=
  ⟨457, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (ho : Odd 486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 486 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_487 (ho : Odd 487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 487 = p + 4 * q :=
  ⟨479, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (ho : Odd 488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 488 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_489 (ho : Odd 489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 489 = p + 4 * q :=
  ⟨461, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 490 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_491 (ho : Odd 491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 491 = p + 4 * q :=
  ⟨479, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (ho : Odd 492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 492 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_493 (ho : Odd 493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 493 = p + 4 * q :=
  ⟨449, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 494 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_495 (ho : Odd 495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 495 = p + 4 * q :=
  ⟨487, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 496 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_497 (ho : Odd 497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 497 = p + 4 * q :=
  ⟨421, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 498 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_499 (ho : Odd 499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 499 = p + 4 * q :=
  ⟨491, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (ho : Odd 500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 500 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_501 (ho : Odd 501) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 501 = p + 4 * q :=
  ⟨457, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (ho : Odd 502) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 502 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_503 (ho : Odd 503) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 503 = p + 4 * q :=
  ⟨491, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (ho : Odd 504) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 504 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_505 (ho : Odd 505) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 505 = p + 4 * q :=
  ⟨461, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (ho : Odd 506) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 506 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_507 (ho : Odd 507) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 507 = p + 4 * q :=
  ⟨499, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (ho : Odd 508) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 508 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_509 (ho : Odd 509) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 509 = p + 4 * q :=
  ⟨457, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (ho : Odd 510) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 510 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_511 (ho : Odd 511) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 511 = p + 4 * q :=
  ⟨503, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (ho : Odd 512) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 512 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_513 (ho : Odd 513) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 513 = p + 4 * q :=
  ⟨461, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (ho : Odd 514) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 514 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_515 (ho : Odd 515) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 515 = p + 4 * q :=
  ⟨503, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (ho : Odd 516) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 516 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_517 (ho : Odd 517) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 517 = p + 4 * q :=
  ⟨509, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (ho : Odd 518) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 518 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_519 (ho : Odd 519) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 519 = p + 4 * q :=
  ⟨499, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (ho : Odd 520) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 520 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_521 (ho : Odd 521) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 521 = p + 4 * q :=
  ⟨509, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (ho : Odd 522) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 522 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_523 (ho : Odd 523) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 523 = p + 4 * q :=
  ⟨503, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (ho : Odd 524) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 524 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_525 (ho : Odd 525) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 525 = p + 4 * q :=
  ⟨457, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (ho : Odd 526) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 526 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_527 (ho : Odd 527) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 527 = p + 4 * q :=
  ⟨499, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (ho : Odd 528) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 528 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_529 (ho : Odd 529) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 529 = p + 4 * q :=
  ⟨521, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (ho : Odd 530) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 530 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_531 (ho : Odd 531) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 531 = p + 4 * q :=
  ⟨523, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (ho : Odd 532) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 532 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_533 (ho : Odd 533) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 533 = p + 4 * q :=
  ⟨521, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (ho : Odd 534) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 534 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_535 (ho : Odd 535) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 535 = p + 4 * q :=
  ⟨523, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (ho : Odd 536) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 536 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_537 (ho : Odd 537) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 537 = p + 4 * q :=
  ⟨509, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (ho : Odd 538) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 538 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_539 (ho : Odd 539) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 539 = p + 4 * q :=
  ⟨487, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (ho : Odd 540) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 540 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_541 (ho : Odd 541) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 541 = p + 4 * q :=
  ⟨521, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (ho : Odd 542) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 542 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_543 (ho : Odd 543) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 543 = p + 4 * q :=
  ⟨523, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (ho : Odd 544) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 544 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_545 (ho : Odd 545) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 545 = p + 4 * q :=
  ⟨421, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (ho : Odd 546) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 546 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_547 (ho : Odd 547) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 547 = p + 4 * q :=
  ⟨503, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (ho : Odd 548) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 548 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_549 (ho : Odd 549) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 549 = p + 4 * q :=
  ⟨541, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (ho : Odd 550) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 550 = p + 4 * q :=
  absurd ho (by decide)
private theorem exists_block_401_420 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 420) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_401 ho
  · exact exists_402 ho
  · exact exists_403 ho
  · exact exists_404 ho
  · exact exists_405 ho
  · exact exists_406 ho
  · exact exists_407 ho
  · exact exists_408 ho
  · exact exists_409 ho
  · exact exists_410 ho
  · exact exists_411 ho
  · exact exists_412 ho
  · exact exists_413 ho
  · exact exists_414 ho
  · exact exists_415 ho
  · exact exists_416 ho
  · exact exists_417 ho
  · exact exists_418 ho
  · exact exists_419 ho
  · exact exists_420 ho
private theorem exists_block_421_440 (m : ℕ) (hlo : 421 ≤ m) (hhi : m ≤ 440) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_421 ho
  · exact exists_422 ho
  · exact exists_423 ho
  · exact exists_424 ho
  · exact exists_425 ho
  · exact exists_426 ho
  · exact exists_427 ho
  · exact exists_428 ho
  · exact exists_429 ho
  · exact exists_430 ho
  · exact exists_431 ho
  · exact exists_432 ho
  · exact exists_433 ho
  · exact exists_434 ho
  · exact exists_435 ho
  · exact exists_436 ho
  · exact exists_437 ho
  · exact exists_438 ho
  · exact exists_439 ho
  · exact exists_440 ho
private theorem exists_block_441_460 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 460) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_441 ho
  · exact exists_442 ho
  · exact exists_443 ho
  · exact exists_444 ho
  · exact exists_445 ho
  · exact exists_446 ho
  · exact exists_447 ho
  · exact exists_448 ho
  · exact exists_449 ho
  · exact exists_450 ho
  · exact exists_451 ho
  · exact exists_452 ho
  · exact exists_453 ho
  · exact exists_454 ho
  · exact exists_455 ho
  · exact exists_456 ho
  · exact exists_457 ho
  · exact exists_458 ho
  · exact exists_459 ho
  · exact exists_460 ho
private theorem exists_block_461_480 (m : ℕ) (hlo : 461 ≤ m) (hhi : m ≤ 480) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_461 ho
  · exact exists_462 ho
  · exact exists_463 ho
  · exact exists_464 ho
  · exact exists_465 ho
  · exact exists_466 ho
  · exact exists_467 ho
  · exact exists_468 ho
  · exact exists_469 ho
  · exact exists_470 ho
  · exact exists_471 ho
  · exact exists_472 ho
  · exact exists_473 ho
  · exact exists_474 ho
  · exact exists_475 ho
  · exact exists_476 ho
  · exact exists_477 ho
  · exact exists_478 ho
  · exact exists_479 ho
  · exact exists_480 ho
private theorem exists_block_481_500 (m : ℕ) (hlo : 481 ≤ m) (hhi : m ≤ 500) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_481 ho
  · exact exists_482 ho
  · exact exists_483 ho
  · exact exists_484 ho
  · exact exists_485 ho
  · exact exists_486 ho
  · exact exists_487 ho
  · exact exists_488 ho
  · exact exists_489 ho
  · exact exists_490 ho
  · exact exists_491 ho
  · exact exists_492 ho
  · exact exists_493 ho
  · exact exists_494 ho
  · exact exists_495 ho
  · exact exists_496 ho
  · exact exists_497 ho
  · exact exists_498 ho
  · exact exists_499 ho
  · exact exists_500 ho
private theorem exists_block_501_520 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 520) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_501 ho
  · exact exists_502 ho
  · exact exists_503 ho
  · exact exists_504 ho
  · exact exists_505 ho
  · exact exists_506 ho
  · exact exists_507 ho
  · exact exists_508 ho
  · exact exists_509 ho
  · exact exists_510 ho
  · exact exists_511 ho
  · exact exists_512 ho
  · exact exists_513 ho
  · exact exists_514 ho
  · exact exists_515 ho
  · exact exists_516 ho
  · exact exists_517 ho
  · exact exists_518 ho
  · exact exists_519 ho
  · exact exists_520 ho
private theorem exists_block_521_540 (m : ℕ) (hlo : 521 ≤ m) (hhi : m ≤ 540) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_521 ho
  · exact exists_522 ho
  · exact exists_523 ho
  · exact exists_524 ho
  · exact exists_525 ho
  · exact exists_526 ho
  · exact exists_527 ho
  · exact exists_528 ho
  · exact exists_529 ho
  · exact exists_530 ho
  · exact exists_531 ho
  · exact exists_532 ho
  · exact exists_533 ho
  · exact exists_534 ho
  · exact exists_535 ho
  · exact exists_536 ho
  · exact exists_537 ho
  · exact exists_538 ho
  · exact exists_539 ho
  · exact exists_540 ho
private theorem exists_block_541_550 (m : ℕ) (hlo : 541 ≤ m) (hhi : m ≤ 550) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  interval_cases m
  · exact exists_541 ho
  · exact exists_542 ho
  · exact exists_543 ho
  · exact exists_544 ho
  · exact exists_545 ho
  · exact exists_546 ho
  · exact exists_547 ho
  · exact exists_548 ho
  · exact exists_549 ho
  · exact exists_550 ho

private theorem exists_of_range (m : ℕ) (hn : 400 < m) (hN : m ≤ 550) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q := by
  rcases Nat.lt_or_ge m 421 with h421 | h421
  · exact exists_block_401_420 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) ho
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact exists_block_421_440 m h421 (Nat.lt_succ_iff.mp h441) ho
  rcases Nat.lt_or_ge m 461 with h461 | h461
  · exact exists_block_441_460 m h441 (Nat.lt_succ_iff.mp h461) ho
  rcases Nat.lt_or_ge m 481 with h481 | h481
  · exact exists_block_461_480 m h461 (Nat.lt_succ_iff.mp h481) ho
  rcases Nat.lt_or_ge m 501 with h501 | h501
  · exact exists_block_481_500 m h481 (Nat.lt_succ_iff.mp h501) ho
  rcases Nat.lt_or_ge m 521 with h521 | h521
  · exact exists_block_501_520 m h501 (Nat.lt_succ_iff.mp h521) ho
  rcases Nat.lt_or_ge m 541 with h541 | h541
  · exact exists_block_521_540 m h521 (Nat.lt_succ_iff.mp h541) ho
  exact exists_block_541_550 m h541 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 400 < m → m ≤ 550 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

def H2 : Prop :=
  ∀ m : ℕ, 550 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a219252_R1_H1_R1.H2 := by
  intro h1 h2 m ho hl
  rcases Nat.lt_or_ge 550 m with h | h
  · exact h2 m h ho
  · exact h1 m hl h ho

end OMA.R_oeis_a219252_R1_H1_R1_H2_R1
