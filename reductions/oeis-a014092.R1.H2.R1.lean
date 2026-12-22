import OMAReductions.R_oeis_a014092_R1
import Mathlib

/-
  Every n with 400 < n ≤ 550 that is not a sum of two primes is odd.
  The leftover is every n > 550.
-/

namespace OMA.R_oeis_a014092_R1_H2_R1

open OMA.S_oeis_a014092

private theorem exists_401 (hs : IsNotSumOfTwoPrimes 401) : Odd 401 :=
  by decide
private theorem exists_402 (hs : IsNotSumOfTwoPrimes 402) : Odd 402 :=
  absurd (by norm_num) (hs 5 397 (by norm_num) (by norm_num))
private theorem exists_403 (hs : IsNotSumOfTwoPrimes 403) : Odd 403 :=
  by decide
private theorem exists_404 (hs : IsNotSumOfTwoPrimes 404) : Odd 404 :=
  absurd (by norm_num) (hs 3 401 (by norm_num) (by norm_num))
private theorem exists_405 (hs : IsNotSumOfTwoPrimes 405) : Odd 405 :=
  by decide
private theorem exists_406 (hs : IsNotSumOfTwoPrimes 406) : Odd 406 :=
  absurd (by norm_num) (hs 5 401 (by norm_num) (by norm_num))
private theorem exists_407 (hs : IsNotSumOfTwoPrimes 407) : Odd 407 :=
  by decide
private theorem exists_408 (hs : IsNotSumOfTwoPrimes 408) : Odd 408 :=
  absurd (by norm_num) (hs 7 401 (by norm_num) (by norm_num))
private theorem exists_409 (hs : IsNotSumOfTwoPrimes 409) : Odd 409 :=
  by decide
private theorem exists_410 (hs : IsNotSumOfTwoPrimes 410) : Odd 410 :=
  absurd (by norm_num) (hs 13 397 (by norm_num) (by norm_num))
private theorem exists_411 (hs : IsNotSumOfTwoPrimes 411) : Odd 411 :=
  by decide
private theorem exists_412 (hs : IsNotSumOfTwoPrimes 412) : Odd 412 :=
  absurd (by norm_num) (hs 3 409 (by norm_num) (by norm_num))
private theorem exists_413 (hs : IsNotSumOfTwoPrimes 413) : Odd 413 :=
  by decide
private theorem exists_414 (hs : IsNotSumOfTwoPrimes 414) : Odd 414 :=
  absurd (by norm_num) (hs 5 409 (by norm_num) (by norm_num))
private theorem exists_415 (hs : IsNotSumOfTwoPrimes 415) : Odd 415 :=
  by decide
private theorem exists_416 (hs : IsNotSumOfTwoPrimes 416) : Odd 416 :=
  absurd (by norm_num) (hs 7 409 (by norm_num) (by norm_num))
private theorem exists_417 (hs : IsNotSumOfTwoPrimes 417) : Odd 417 :=
  by decide
private theorem exists_418 (hs : IsNotSumOfTwoPrimes 418) : Odd 418 :=
  absurd (by norm_num) (hs 17 401 (by norm_num) (by norm_num))
private theorem exists_419 (hs : IsNotSumOfTwoPrimes 419) : Odd 419 :=
  by decide
private theorem exists_420 (hs : IsNotSumOfTwoPrimes 420) : Odd 420 :=
  absurd (by norm_num) (hs 11 409 (by norm_num) (by norm_num))
private theorem exists_421 (hs : IsNotSumOfTwoPrimes 421) : Odd 421 :=
  by decide
private theorem exists_422 (hs : IsNotSumOfTwoPrimes 422) : Odd 422 :=
  absurd (by norm_num) (hs 3 419 (by norm_num) (by norm_num))
private theorem exists_423 (hs : IsNotSumOfTwoPrimes 423) : Odd 423 :=
  by decide
private theorem exists_424 (hs : IsNotSumOfTwoPrimes 424) : Odd 424 :=
  absurd (by norm_num) (hs 3 421 (by norm_num) (by norm_num))
private theorem exists_425 (hs : IsNotSumOfTwoPrimes 425) : Odd 425 :=
  by decide
private theorem exists_426 (hs : IsNotSumOfTwoPrimes 426) : Odd 426 :=
  absurd (by norm_num) (hs 5 421 (by norm_num) (by norm_num))
private theorem exists_427 (hs : IsNotSumOfTwoPrimes 427) : Odd 427 :=
  by decide
private theorem exists_428 (hs : IsNotSumOfTwoPrimes 428) : Odd 428 :=
  absurd (by norm_num) (hs 7 421 (by norm_num) (by norm_num))
private theorem exists_429 (hs : IsNotSumOfTwoPrimes 429) : Odd 429 :=
  by decide
private theorem exists_430 (hs : IsNotSumOfTwoPrimes 430) : Odd 430 :=
  absurd (by norm_num) (hs 11 419 (by norm_num) (by norm_num))
private theorem exists_431 (hs : IsNotSumOfTwoPrimes 431) : Odd 431 :=
  by decide
private theorem exists_432 (hs : IsNotSumOfTwoPrimes 432) : Odd 432 :=
  absurd (by norm_num) (hs 11 421 (by norm_num) (by norm_num))
private theorem exists_433 (hs : IsNotSumOfTwoPrimes 433) : Odd 433 :=
  by decide
private theorem exists_434 (hs : IsNotSumOfTwoPrimes 434) : Odd 434 :=
  absurd (by norm_num) (hs 3 431 (by norm_num) (by norm_num))
private theorem exists_435 (hs : IsNotSumOfTwoPrimes 435) : Odd 435 :=
  by decide
private theorem exists_436 (hs : IsNotSumOfTwoPrimes 436) : Odd 436 :=
  absurd (by norm_num) (hs 3 433 (by norm_num) (by norm_num))
private theorem exists_437 (hs : IsNotSumOfTwoPrimes 437) : Odd 437 :=
  by decide
private theorem exists_438 (hs : IsNotSumOfTwoPrimes 438) : Odd 438 :=
  absurd (by norm_num) (hs 5 433 (by norm_num) (by norm_num))
private theorem exists_439 (hs : IsNotSumOfTwoPrimes 439) : Odd 439 :=
  by decide
private theorem exists_440 (hs : IsNotSumOfTwoPrimes 440) : Odd 440 :=
  absurd (by norm_num) (hs 7 433 (by norm_num) (by norm_num))
private theorem exists_441 (hs : IsNotSumOfTwoPrimes 441) : Odd 441 :=
  by decide
private theorem exists_442 (hs : IsNotSumOfTwoPrimes 442) : Odd 442 :=
  absurd (by norm_num) (hs 3 439 (by norm_num) (by norm_num))
private theorem exists_443 (hs : IsNotSumOfTwoPrimes 443) : Odd 443 :=
  by decide
private theorem exists_444 (hs : IsNotSumOfTwoPrimes 444) : Odd 444 :=
  absurd (by norm_num) (hs 5 439 (by norm_num) (by norm_num))
private theorem exists_445 (hs : IsNotSumOfTwoPrimes 445) : Odd 445 :=
  by decide
private theorem exists_446 (hs : IsNotSumOfTwoPrimes 446) : Odd 446 :=
  absurd (by norm_num) (hs 3 443 (by norm_num) (by norm_num))
private theorem exists_447 (hs : IsNotSumOfTwoPrimes 447) : Odd 447 :=
  by decide
private theorem exists_448 (hs : IsNotSumOfTwoPrimes 448) : Odd 448 :=
  absurd (by norm_num) (hs 5 443 (by norm_num) (by norm_num))
private theorem exists_449 (hs : IsNotSumOfTwoPrimes 449) : Odd 449 :=
  by decide
private theorem exists_450 (hs : IsNotSumOfTwoPrimes 450) : Odd 450 :=
  absurd (by norm_num) (hs 7 443 (by norm_num) (by norm_num))
private theorem exists_451 (hs : IsNotSumOfTwoPrimes 451) : Odd 451 :=
  by decide
private theorem exists_452 (hs : IsNotSumOfTwoPrimes 452) : Odd 452 :=
  absurd (by norm_num) (hs 3 449 (by norm_num) (by norm_num))
private theorem exists_453 (hs : IsNotSumOfTwoPrimes 453) : Odd 453 :=
  by decide
private theorem exists_454 (hs : IsNotSumOfTwoPrimes 454) : Odd 454 :=
  absurd (by norm_num) (hs 5 449 (by norm_num) (by norm_num))
private theorem exists_455 (hs : IsNotSumOfTwoPrimes 455) : Odd 455 :=
  by decide
private theorem exists_456 (hs : IsNotSumOfTwoPrimes 456) : Odd 456 :=
  absurd (by norm_num) (hs 7 449 (by norm_num) (by norm_num))
private theorem exists_457 (hs : IsNotSumOfTwoPrimes 457) : Odd 457 :=
  by decide
private theorem exists_458 (hs : IsNotSumOfTwoPrimes 458) : Odd 458 :=
  absurd (by norm_num) (hs 19 439 (by norm_num) (by norm_num))
private theorem exists_459 (hs : IsNotSumOfTwoPrimes 459) : Odd 459 :=
  by decide
private theorem exists_460 (hs : IsNotSumOfTwoPrimes 460) : Odd 460 :=
  absurd (by norm_num) (hs 3 457 (by norm_num) (by norm_num))
private theorem exists_461 (hs : IsNotSumOfTwoPrimes 461) : Odd 461 :=
  by decide
private theorem exists_462 (hs : IsNotSumOfTwoPrimes 462) : Odd 462 :=
  absurd (by norm_num) (hs 5 457 (by norm_num) (by norm_num))
private theorem exists_463 (hs : IsNotSumOfTwoPrimes 463) : Odd 463 :=
  by decide
private theorem exists_464 (hs : IsNotSumOfTwoPrimes 464) : Odd 464 :=
  absurd (by norm_num) (hs 3 461 (by norm_num) (by norm_num))
private theorem exists_465 (hs : IsNotSumOfTwoPrimes 465) : Odd 465 :=
  by decide
private theorem exists_466 (hs : IsNotSumOfTwoPrimes 466) : Odd 466 :=
  absurd (by norm_num) (hs 3 463 (by norm_num) (by norm_num))
private theorem exists_467 (hs : IsNotSumOfTwoPrimes 467) : Odd 467 :=
  by decide
private theorem exists_468 (hs : IsNotSumOfTwoPrimes 468) : Odd 468 :=
  absurd (by norm_num) (hs 5 463 (by norm_num) (by norm_num))
private theorem exists_469 (hs : IsNotSumOfTwoPrimes 469) : Odd 469 :=
  by decide
private theorem exists_470 (hs : IsNotSumOfTwoPrimes 470) : Odd 470 :=
  absurd (by norm_num) (hs 3 467 (by norm_num) (by norm_num))
private theorem exists_471 (hs : IsNotSumOfTwoPrimes 471) : Odd 471 :=
  by decide
private theorem exists_472 (hs : IsNotSumOfTwoPrimes 472) : Odd 472 :=
  absurd (by norm_num) (hs 5 467 (by norm_num) (by norm_num))
private theorem exists_473 (hs : IsNotSumOfTwoPrimes 473) : Odd 473 :=
  by decide
private theorem exists_474 (hs : IsNotSumOfTwoPrimes 474) : Odd 474 :=
  absurd (by norm_num) (hs 7 467 (by norm_num) (by norm_num))
private theorem exists_475 (hs : IsNotSumOfTwoPrimes 475) : Odd 475 :=
  by decide
private theorem exists_476 (hs : IsNotSumOfTwoPrimes 476) : Odd 476 :=
  absurd (by norm_num) (hs 13 463 (by norm_num) (by norm_num))
private theorem exists_477 (hs : IsNotSumOfTwoPrimes 477) : Odd 477 :=
  by decide
private theorem exists_478 (hs : IsNotSumOfTwoPrimes 478) : Odd 478 :=
  absurd (by norm_num) (hs 11 467 (by norm_num) (by norm_num))
private theorem exists_479 (hs : IsNotSumOfTwoPrimes 479) : Odd 479 :=
  by decide
private theorem exists_480 (hs : IsNotSumOfTwoPrimes 480) : Odd 480 :=
  absurd (by norm_num) (hs 13 467 (by norm_num) (by norm_num))
private theorem exists_481 (hs : IsNotSumOfTwoPrimes 481) : Odd 481 :=
  by decide
private theorem exists_482 (hs : IsNotSumOfTwoPrimes 482) : Odd 482 :=
  absurd (by norm_num) (hs 3 479 (by norm_num) (by norm_num))
private theorem exists_483 (hs : IsNotSumOfTwoPrimes 483) : Odd 483 :=
  by decide
private theorem exists_484 (hs : IsNotSumOfTwoPrimes 484) : Odd 484 :=
  absurd (by norm_num) (hs 5 479 (by norm_num) (by norm_num))
private theorem exists_485 (hs : IsNotSumOfTwoPrimes 485) : Odd 485 :=
  by decide
private theorem exists_486 (hs : IsNotSumOfTwoPrimes 486) : Odd 486 :=
  absurd (by norm_num) (hs 7 479 (by norm_num) (by norm_num))
private theorem exists_487 (hs : IsNotSumOfTwoPrimes 487) : Odd 487 :=
  by decide
private theorem exists_488 (hs : IsNotSumOfTwoPrimes 488) : Odd 488 :=
  absurd (by norm_num) (hs 31 457 (by norm_num) (by norm_num))
private theorem exists_489 (hs : IsNotSumOfTwoPrimes 489) : Odd 489 :=
  by decide
private theorem exists_490 (hs : IsNotSumOfTwoPrimes 490) : Odd 490 :=
  absurd (by norm_num) (hs 3 487 (by norm_num) (by norm_num))
private theorem exists_491 (hs : IsNotSumOfTwoPrimes 491) : Odd 491 :=
  by decide
private theorem exists_492 (hs : IsNotSumOfTwoPrimes 492) : Odd 492 :=
  absurd (by norm_num) (hs 5 487 (by norm_num) (by norm_num))
private theorem exists_493 (hs : IsNotSumOfTwoPrimes 493) : Odd 493 :=
  by decide
private theorem exists_494 (hs : IsNotSumOfTwoPrimes 494) : Odd 494 :=
  absurd (by norm_num) (hs 3 491 (by norm_num) (by norm_num))
private theorem exists_495 (hs : IsNotSumOfTwoPrimes 495) : Odd 495 :=
  by decide
private theorem exists_496 (hs : IsNotSumOfTwoPrimes 496) : Odd 496 :=
  absurd (by norm_num) (hs 5 491 (by norm_num) (by norm_num))
private theorem exists_497 (hs : IsNotSumOfTwoPrimes 497) : Odd 497 :=
  by decide
private theorem exists_498 (hs : IsNotSumOfTwoPrimes 498) : Odd 498 :=
  absurd (by norm_num) (hs 7 491 (by norm_num) (by norm_num))
private theorem exists_499 (hs : IsNotSumOfTwoPrimes 499) : Odd 499 :=
  by decide
private theorem exists_500 (hs : IsNotSumOfTwoPrimes 500) : Odd 500 :=
  absurd (by norm_num) (hs 13 487 (by norm_num) (by norm_num))
private theorem exists_501 (hs : IsNotSumOfTwoPrimes 501) : Odd 501 :=
  by decide
private theorem exists_502 (hs : IsNotSumOfTwoPrimes 502) : Odd 502 :=
  absurd (by norm_num) (hs 3 499 (by norm_num) (by norm_num))
private theorem exists_503 (hs : IsNotSumOfTwoPrimes 503) : Odd 503 :=
  by decide
private theorem exists_504 (hs : IsNotSumOfTwoPrimes 504) : Odd 504 :=
  absurd (by norm_num) (hs 5 499 (by norm_num) (by norm_num))
private theorem exists_505 (hs : IsNotSumOfTwoPrimes 505) : Odd 505 :=
  by decide
private theorem exists_506 (hs : IsNotSumOfTwoPrimes 506) : Odd 506 :=
  absurd (by norm_num) (hs 3 503 (by norm_num) (by norm_num))
private theorem exists_507 (hs : IsNotSumOfTwoPrimes 507) : Odd 507 :=
  by decide
private theorem exists_508 (hs : IsNotSumOfTwoPrimes 508) : Odd 508 :=
  absurd (by norm_num) (hs 5 503 (by norm_num) (by norm_num))
private theorem exists_509 (hs : IsNotSumOfTwoPrimes 509) : Odd 509 :=
  by decide
private theorem exists_510 (hs : IsNotSumOfTwoPrimes 510) : Odd 510 :=
  absurd (by norm_num) (hs 7 503 (by norm_num) (by norm_num))
private theorem exists_511 (hs : IsNotSumOfTwoPrimes 511) : Odd 511 :=
  by decide
private theorem exists_512 (hs : IsNotSumOfTwoPrimes 512) : Odd 512 :=
  absurd (by norm_num) (hs 3 509 (by norm_num) (by norm_num))
private theorem exists_513 (hs : IsNotSumOfTwoPrimes 513) : Odd 513 :=
  by decide
private theorem exists_514 (hs : IsNotSumOfTwoPrimes 514) : Odd 514 :=
  absurd (by norm_num) (hs 5 509 (by norm_num) (by norm_num))
private theorem exists_515 (hs : IsNotSumOfTwoPrimes 515) : Odd 515 :=
  by decide
private theorem exists_516 (hs : IsNotSumOfTwoPrimes 516) : Odd 516 :=
  absurd (by norm_num) (hs 7 509 (by norm_num) (by norm_num))
private theorem exists_517 (hs : IsNotSumOfTwoPrimes 517) : Odd 517 :=
  by decide
private theorem exists_518 (hs : IsNotSumOfTwoPrimes 518) : Odd 518 :=
  absurd (by norm_num) (hs 19 499 (by norm_num) (by norm_num))
private theorem exists_519 (hs : IsNotSumOfTwoPrimes 519) : Odd 519 :=
  by decide
private theorem exists_520 (hs : IsNotSumOfTwoPrimes 520) : Odd 520 :=
  absurd (by norm_num) (hs 11 509 (by norm_num) (by norm_num))
private theorem exists_521 (hs : IsNotSumOfTwoPrimes 521) : Odd 521 :=
  by decide
private theorem exists_522 (hs : IsNotSumOfTwoPrimes 522) : Odd 522 :=
  absurd (by norm_num) (hs 13 509 (by norm_num) (by norm_num))
private theorem exists_523 (hs : IsNotSumOfTwoPrimes 523) : Odd 523 :=
  by decide
private theorem exists_524 (hs : IsNotSumOfTwoPrimes 524) : Odd 524 :=
  absurd (by norm_num) (hs 3 521 (by norm_num) (by norm_num))
private theorem exists_525 (hs : IsNotSumOfTwoPrimes 525) : Odd 525 :=
  by decide
private theorem exists_526 (hs : IsNotSumOfTwoPrimes 526) : Odd 526 :=
  absurd (by norm_num) (hs 3 523 (by norm_num) (by norm_num))
private theorem exists_527 (hs : IsNotSumOfTwoPrimes 527) : Odd 527 :=
  by decide
private theorem exists_528 (hs : IsNotSumOfTwoPrimes 528) : Odd 528 :=
  absurd (by norm_num) (hs 5 523 (by norm_num) (by norm_num))
private theorem exists_529 (hs : IsNotSumOfTwoPrimes 529) : Odd 529 :=
  by decide
private theorem exists_530 (hs : IsNotSumOfTwoPrimes 530) : Odd 530 :=
  absurd (by norm_num) (hs 7 523 (by norm_num) (by norm_num))
private theorem exists_531 (hs : IsNotSumOfTwoPrimes 531) : Odd 531 :=
  by decide
private theorem exists_532 (hs : IsNotSumOfTwoPrimes 532) : Odd 532 :=
  absurd (by norm_num) (hs 11 521 (by norm_num) (by norm_num))
private theorem exists_533 (hs : IsNotSumOfTwoPrimes 533) : Odd 533 :=
  by decide
private theorem exists_534 (hs : IsNotSumOfTwoPrimes 534) : Odd 534 :=
  absurd (by norm_num) (hs 11 523 (by norm_num) (by norm_num))
private theorem exists_535 (hs : IsNotSumOfTwoPrimes 535) : Odd 535 :=
  by decide
private theorem exists_536 (hs : IsNotSumOfTwoPrimes 536) : Odd 536 :=
  absurd (by norm_num) (hs 13 523 (by norm_num) (by norm_num))
private theorem exists_537 (hs : IsNotSumOfTwoPrimes 537) : Odd 537 :=
  by decide
private theorem exists_538 (hs : IsNotSumOfTwoPrimes 538) : Odd 538 :=
  absurd (by norm_num) (hs 17 521 (by norm_num) (by norm_num))
private theorem exists_539 (hs : IsNotSumOfTwoPrimes 539) : Odd 539 :=
  by decide
private theorem exists_540 (hs : IsNotSumOfTwoPrimes 540) : Odd 540 :=
  absurd (by norm_num) (hs 17 523 (by norm_num) (by norm_num))
private theorem exists_541 (hs : IsNotSumOfTwoPrimes 541) : Odd 541 :=
  by decide
private theorem exists_542 (hs : IsNotSumOfTwoPrimes 542) : Odd 542 :=
  absurd (by norm_num) (hs 19 523 (by norm_num) (by norm_num))
private theorem exists_543 (hs : IsNotSumOfTwoPrimes 543) : Odd 543 :=
  by decide
private theorem exists_544 (hs : IsNotSumOfTwoPrimes 544) : Odd 544 :=
  absurd (by norm_num) (hs 3 541 (by norm_num) (by norm_num))
private theorem exists_545 (hs : IsNotSumOfTwoPrimes 545) : Odd 545 :=
  by decide
private theorem exists_546 (hs : IsNotSumOfTwoPrimes 546) : Odd 546 :=
  absurd (by norm_num) (hs 5 541 (by norm_num) (by norm_num))
private theorem exists_547 (hs : IsNotSumOfTwoPrimes 547) : Odd 547 :=
  by decide
private theorem exists_548 (hs : IsNotSumOfTwoPrimes 548) : Odd 548 :=
  absurd (by norm_num) (hs 7 541 (by norm_num) (by norm_num))
private theorem exists_549 (hs : IsNotSumOfTwoPrimes 549) : Odd 549 :=
  by decide
private theorem exists_550 (hs : IsNotSumOfTwoPrimes 550) : Odd 550 :=
  absurd (by norm_num) (hs 3 547 (by norm_num) (by norm_num))
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_401 hs
  · exact exists_402 hs
  · exact exists_403 hs
  · exact exists_404 hs
  · exact exists_405 hs
  · exact exists_406 hs
  · exact exists_407 hs
  · exact exists_408 hs
  · exact exists_409 hs
  · exact exists_410 hs
  · exact exists_411 hs
  · exact exists_412 hs
  · exact exists_413 hs
  · exact exists_414 hs
  · exact exists_415 hs
  · exact exists_416 hs
  · exact exists_417 hs
  · exact exists_418 hs
  · exact exists_419 hs
  · exact exists_420 hs
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_421 hs
  · exact exists_422 hs
  · exact exists_423 hs
  · exact exists_424 hs
  · exact exists_425 hs
  · exact exists_426 hs
  · exact exists_427 hs
  · exact exists_428 hs
  · exact exists_429 hs
  · exact exists_430 hs
  · exact exists_431 hs
  · exact exists_432 hs
  · exact exists_433 hs
  · exact exists_434 hs
  · exact exists_435 hs
  · exact exists_436 hs
  · exact exists_437 hs
  · exact exists_438 hs
  · exact exists_439 hs
  · exact exists_440 hs
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_441 hs
  · exact exists_442 hs
  · exact exists_443 hs
  · exact exists_444 hs
  · exact exists_445 hs
  · exact exists_446 hs
  · exact exists_447 hs
  · exact exists_448 hs
  · exact exists_449 hs
  · exact exists_450 hs
  · exact exists_451 hs
  · exact exists_452 hs
  · exact exists_453 hs
  · exact exists_454 hs
  · exact exists_455 hs
  · exact exists_456 hs
  · exact exists_457 hs
  · exact exists_458 hs
  · exact exists_459 hs
  · exact exists_460 hs
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_461 hs
  · exact exists_462 hs
  · exact exists_463 hs
  · exact exists_464 hs
  · exact exists_465 hs
  · exact exists_466 hs
  · exact exists_467 hs
  · exact exists_468 hs
  · exact exists_469 hs
  · exact exists_470 hs
  · exact exists_471 hs
  · exact exists_472 hs
  · exact exists_473 hs
  · exact exists_474 hs
  · exact exists_475 hs
  · exact exists_476 hs
  · exact exists_477 hs
  · exact exists_478 hs
  · exact exists_479 hs
  · exact exists_480 hs
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_481 hs
  · exact exists_482 hs
  · exact exists_483 hs
  · exact exists_484 hs
  · exact exists_485 hs
  · exact exists_486 hs
  · exact exists_487 hs
  · exact exists_488 hs
  · exact exists_489 hs
  · exact exists_490 hs
  · exact exists_491 hs
  · exact exists_492 hs
  · exact exists_493 hs
  · exact exists_494 hs
  · exact exists_495 hs
  · exact exists_496 hs
  · exact exists_497 hs
  · exact exists_498 hs
  · exact exists_499 hs
  · exact exists_500 hs
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_501 hs
  · exact exists_502 hs
  · exact exists_503 hs
  · exact exists_504 hs
  · exact exists_505 hs
  · exact exists_506 hs
  · exact exists_507 hs
  · exact exists_508 hs
  · exact exists_509 hs
  · exact exists_510 hs
  · exact exists_511 hs
  · exact exists_512 hs
  · exact exists_513 hs
  · exact exists_514 hs
  · exact exists_515 hs
  · exact exists_516 hs
  · exact exists_517 hs
  · exact exists_518 hs
  · exact exists_519 hs
  · exact exists_520 hs
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_521 hs
  · exact exists_522 hs
  · exact exists_523 hs
  · exact exists_524 hs
  · exact exists_525 hs
  · exact exists_526 hs
  · exact exists_527 hs
  · exact exists_528 hs
  · exact exists_529 hs
  · exact exists_530 hs
  · exact exists_531 hs
  · exact exists_532 hs
  · exact exists_533 hs
  · exact exists_534 hs
  · exact exists_535 hs
  · exact exists_536 hs
  · exact exists_537 hs
  · exact exists_538 hs
  · exact exists_539 hs
  · exact exists_540 hs
private theorem exists_block_541_550 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 550) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  interval_cases n
  · exact exists_541 hs
  · exact exists_542 hs
  · exact exists_543 hs
  · exact exists_544 hs
  · exact exists_545 hs
  · exact exists_546 hs
  · exact exists_547 hs
  · exact exists_548 hs
  · exact exists_549 hs
  · exact exists_550 hs

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 550) (hs : IsNotSumOfTwoPrimes n) :
    Odd n := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hs
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hs
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hs
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hs
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) hs
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) hs
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) hs
  exact exists_block_541_550 n h541 hN hs

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 550 → IsNotSumOfTwoPrimes n → Odd n

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → IsNotSumOfTwoPrimes n → Odd n

theorem H1_holds : H1 := by
  intro n hn hN hs
  exact exists_of_range n hn hN hs

theorem main : H1 → H2 → OMA.R_oeis_a014092_R1.H2 := by
  intro h1 h2 n hn _ hs
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h hs
  · exact h1 n hn h hs

end OMA.R_oeis_a014092_R1_H2_R1
