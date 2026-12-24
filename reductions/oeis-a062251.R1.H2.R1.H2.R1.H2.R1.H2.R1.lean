import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 421 ≤ n ≤ 570: some primes p, q have p + 1 = n(q + 1).
  The leftover is every n > 570.
-/

namespace OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 421 * (q + 1) :=
  ⟨5051, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 422 * (q + 1) :=
  ⟨2531, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 423 * (q + 1) :=
  ⟨10151, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 424 * (q + 1) :=
  ⟨2543, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 425 * (q + 1) :=
  ⟨1699, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 426 * (q + 1) :=
  ⟨1277, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 427 * (q + 1) :=
  ⟨8539, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 428 * (q + 1) :=
  ⟨1283, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 429 * (q + 1) :=
  ⟨5147, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 430 * (q + 1) :=
  ⟨1289, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 431 * (q + 1) :=
  ⟨1723, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 432 * (q + 1) :=
  ⟨2591, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 433 * (q + 1) :=
  ⟨3463, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 434 * (q + 1) :=
  ⟨1301, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 435 * (q + 1) :=
  ⟨2609, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 436 * (q + 1) :=
  ⟨1307, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 437 * (q + 1) :=
  ⟨1747, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 438 * (q + 1) :=
  ⟨6131, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 439 * (q + 1) :=
  ⟨2633, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 440 * (q + 1) :=
  ⟨1319, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 441 * (q + 1) :=
  ⟨3527, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 442 * (q + 1) :=
  ⟨5303, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 443 * (q + 1) :=
  ⟨2657, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 444 * (q + 1) :=
  ⟨2663, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 445 * (q + 1) :=
  ⟨3559, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 446 * (q + 1) :=
  ⟨1783, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 447 * (q + 1) :=
  ⟨1787, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 448 * (q + 1) :=
  ⟨2687, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 449 * (q + 1) :=
  ⟨2693, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 450 * (q + 1) :=
  ⟨2699, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 451 * (q + 1) :=
  ⟨3607, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 452 * (q + 1) :=
  ⟨2711, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 453 * (q + 1) :=
  ⟨1811, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 454 * (q + 1) :=
  ⟨1361, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 455 * (q + 1) :=
  ⟨2729, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 456 * (q + 1) :=
  ⟨1367, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 457 * (q + 1) :=
  ⟨2741, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 458 * (q + 1) :=
  ⟨1373, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 459 * (q + 1) :=
  ⟨2753, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 460 * (q + 1) :=
  ⟨5519, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 461 * (q + 1) :=
  ⟨5531, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 462 * (q + 1) :=
  ⟨1847, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 463 * (q + 1) :=
  ⟨2777, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 464 * (q + 1) :=
  ⟨22271, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 465 * (q + 1) :=
  ⟨2789, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 466 * (q + 1) :=
  ⟨3727, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 467 * (q + 1) :=
  ⟨1867, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 468 * (q + 1) :=
  ⟨1871, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 469 * (q + 1) :=
  ⟨19697, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 470 * (q + 1) :=
  ⟨1409, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 471 * (q + 1) :=
  ⟨3767, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 472 * (q + 1) :=
  ⟨6607, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 473 * (q + 1) :=
  ⟨2837, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 474 * (q + 1) :=
  ⟨2843, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 475 * (q + 1) :=
  ⟨11399, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 476 * (q + 1) :=
  ⟨1427, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 477 * (q + 1) :=
  ⟨1907, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 478 * (q + 1) :=
  ⟨1433, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 479 * (q + 1) :=
  ⟨14369, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 480 * (q + 1) :=
  ⟨1439, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 481 * (q + 1) :=
  ⟨3847, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 482 * (q + 1) :=
  ⟨5783, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 483 * (q + 1) :=
  ⟨1931, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 484 * (q + 1) :=
  ⟨1451, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 485 * (q + 1) :=
  ⟨2909, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 486 * (q + 1) :=
  ⟨6803, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 487 * (q + 1) :=
  ⟨5843, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 488 * (q + 1) :=
  ⟨1951, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 489 * (q + 1) :=
  ⟨3911, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 490 * (q + 1) :=
  ⟨2939, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 491 * (q + 1) :=
  ⟨8837, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 492 * (q + 1) :=
  ⟨5903, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 493 * (q + 1) :=
  ⟨2957, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 494 * (q + 1) :=
  ⟨1481, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 495 * (q + 1) :=
  ⟨1979, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 496 * (q + 1) :=
  ⟨1487, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 497 * (q + 1) :=
  ⟨1987, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 498 * (q + 1) :=
  ⟨1493, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 499 * (q + 1) :=
  ⟨5987, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 500 * (q + 1) :=
  ⟨1499, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 501 * (q + 1) :=
  ⟨2003, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 502 * (q + 1) :=
  ⟨3011, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 503 * (q + 1) :=
  ⟨2011, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 504 * (q + 1) :=
  ⟨1511, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 505 * (q + 1) :=
  ⟨7069, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 506 * (q + 1) :=
  ⟨12143, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 507 * (q + 1) :=
  ⟨2027, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 508 * (q + 1) :=
  ⟨1523, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 509 * (q + 1) :=
  ⟨9161, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 510 * (q + 1) :=
  ⟨2039, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 511 * (q + 1) :=
  ⟨6131, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 512 * (q + 1) :=
  ⟨6143, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 513 * (q + 1) :=
  ⟨10259, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 514 * (q + 1) :=
  ⟨3083, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 515 * (q + 1) :=
  ⟨3089, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 516 * (q + 1) :=
  ⟨2063, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 517 * (q + 1) :=
  ⟨6203, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 518 * (q + 1) :=
  ⟨1553, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 519 * (q + 1) :=
  ⟨9341, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 520 * (q + 1) :=
  ⟨1559, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 521 * (q + 1) :=
  ⟨2083, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 522 * (q + 1) :=
  ⟨2087, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 523 * (q + 1) :=
  ⟨3137, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 524 * (q + 1) :=
  ⟨1571, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 525 * (q + 1) :=
  ⟨2099, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 526 * (q + 1) :=
  ⟨6311, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 527 * (q + 1) :=
  ⟨6323, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 528 * (q + 1) :=
  ⟨1583, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 529 * (q + 1) :=
  ⟨4231, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 530 * (q + 1) :=
  ⟨6359, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 531 * (q + 1) :=
  ⟨7433, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 532 * (q + 1) :=
  ⟨3191, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 533 * (q + 1) :=
  ⟨2131, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 534 * (q + 1) :=
  ⟨1601, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 535 * (q + 1) :=
  ⟨3209, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 536 * (q + 1) :=
  ⟨1607, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 537 * (q + 1) :=
  ⟨3221, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 538 * (q + 1) :=
  ⟨1613, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 539 * (q + 1) :=
  ⟨22637, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 540 * (q + 1) :=
  ⟨1619, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 541 * (q + 1) :=
  ⟨4327, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 542 * (q + 1) :=
  ⟨3251, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 543 * (q + 1) :=
  ⟨3257, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 544 * (q + 1) :=
  ⟨9791, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 545 * (q + 1) :=
  ⟨2179, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 546 * (q + 1) :=
  ⟨1637, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 547 * (q + 1) :=
  ⟨6563, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 548 * (q + 1) :=
  ⟨13151, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 549 * (q + 1) :=
  ⟨4391, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 550 * (q + 1) :=
  ⟨3299, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 551 * (q + 1) :=
  ⟨2203, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 552 * (q + 1) :=
  ⟨2207, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 553 * (q + 1) :=
  ⟨4423, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 554 * (q + 1) :=
  ⟨3323, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 555 * (q + 1) :=
  ⟨3329, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 556 * (q + 1) :=
  ⟨1667, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 557 * (q + 1) :=
  ⟨13367, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 558 * (q + 1) :=
  ⟨3347, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 559 * (q + 1) :=
  ⟨10061, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 560 * (q + 1) :=
  ⟨2239, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 561 * (q + 1) :=
  ⟨2243, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 562 * (q + 1) :=
  ⟨3371, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 563 * (q + 1) :=
  ⟨2251, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 564 * (q + 1) :=
  ⟨10151, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 565 * (q + 1) :=
  ⟨3389, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 566 * (q + 1) :=
  ⟨1697, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 567 * (q + 1) :=
  ⟨2267, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 568 * (q + 1) :=
  ⟨3407, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 569 * (q + 1) :=
  ⟨3413, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = 570 * (q + 1) :=
  ⟨1709, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1) := by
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
  ∀ n : ℕ, 420 < n → n ≤ 570 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 570 < n → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl h1x
  rcases Nat.lt_or_ge 570 n with h | h
  · exact h2 n h h1x
  · exact h1 n hl h

end OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1
