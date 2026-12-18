import OMAReductions.R_oeis_a103274_R1
import Mathlib

/-
  Every prime p with 400 < p ≤ 550 is 2q + r with q, r prime.
  The leftover is every prime p > 550.
-/

namespace OMA.R_oeis_a103274_R1_H2_R1

private theorem exists_401 (hp : Nat.Prime 401) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 401 = 2 * q + r :=
  ⟨2, 397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 402 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 403 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 404 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 405 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 406 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 407 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 408 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 409 = 2 * q + r :=
  ⟨13, 383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 410 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 411 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 412 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 413 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 414 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 415 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 416 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 417 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 418 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 419 = 2 * q + r :=
  ⟨5, 409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 420 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 421 = 2 * q + r :=
  ⟨19, 383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 422 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 423 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 424 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 425 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 426 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 427 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 428 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 429 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 430 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 431 = 2 * q + r :=
  ⟨5, 421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 432 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 433 = 2 * q + r :=
  ⟨7, 419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 434 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 435 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 436 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 437 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 438 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 439 = 2 * q + r :=
  ⟨3, 433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 440 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 441 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 442 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 443 = 2 * q + r :=
  ⟨2, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 444 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 445 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 446 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 447 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 448 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 449 = 2 * q + r :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 450 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 451 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 452 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 453 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 454 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 455 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 456 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 457 = 2 * q + r :=
  ⟨7, 443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 458 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 459 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 460 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 461 = 2 * q + r :=
  ⟨2, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 462 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 463 = 2 * q + r :=
  ⟨3, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 464 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 465 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 466 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 467 = 2 * q + r :=
  ⟨2, 463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 468 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 469 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 470 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 471 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 472 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 473 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 474 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 475 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 476 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 477 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 478 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 479 = 2 * q + r :=
  ⟨11, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 480 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 481 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 482 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 483 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 484 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 485 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 486 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 487 = 2 * q + r :=
  ⟨13, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 488 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 489 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 490 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 491 = 2 * q + r :=
  ⟨2, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 492 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 493 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 494 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 495 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 496 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 497 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 498 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 499 = 2 * q + r :=
  ⟨19, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 500 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 501 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 502 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 503 = 2 * q + r :=
  ⟨2, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 504 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 505 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 506 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 507 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 508 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 509 = 2 * q + r :=
  ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 510 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 511 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 512 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 513 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 514 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 515 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 516 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 517 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 518 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 519 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 520 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 521 = 2 * q + r :=
  ⟨11, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 522 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 523 = 2 * q + r :=
  ⟨7, 509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 524 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 525 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 526 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 527 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 528 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 529 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 530 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 531 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 532 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 533 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 534 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 535 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 536 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 537 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 538 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 539 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 540 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 541 = 2 * q + r :=
  ⟨19, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 542 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 543 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 544 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 545 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 546 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 547 = 2 * q + r :=
  ⟨3, 541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 548 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 549 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 550 = 2 * q + r :=
  absurd hp (by norm_num)
private theorem exists_block_401_420 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 420) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
private theorem exists_block_541_550 (p : ℕ) (hlo : 541 ≤ p) (hhi : p ≤ 550) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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

private theorem exists_of_range (p : ℕ) (hn : 400 < p) (hN : p ≤ 550) (hp : Nat.Prime p) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r := by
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
  exact exists_block_541_550 p h541 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 400 < p → p ≤ 550 → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

def H2 : Prop :=
  ∀ p : ℕ, 550 < p → p.Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = 2 * q + r

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a103274_R1.H2 := by
  intro h1 h2 p hn hp _
  rcases Nat.lt_or_ge 550 p with h | h
  · exact h2 p h hp
  · exact h1 p hn h hp

end OMA.R_oeis_a103274_R1_H2_R1
