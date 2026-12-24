import OMAReductions.R_oeis_a316141_R1_H2_R1
import Mathlib

/-
  Next 150 values of the leftover of oeis-a316141.R1.H2.R1.
-/

namespace OMA.R_oeis_a316141_R1_H2_R1_H2_R1

open OMA.S_oeis_a316141
private theorem exists_451 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 451 :=
  ⟨19, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_452 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 452 :=
  ⟨67, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_453 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 453 :=
  ⟨73, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_454 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 454 :=
  ⟨223, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_455 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 455 :=
  ⟨23, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_456 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 456 :=
  ⟨71, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_457 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 457 :=
  ⟨59, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_458 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 458 :=
  ⟨73, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_459 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 459 :=
  ⟨61, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_460 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 460 :=
  ⟨83, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_461 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 461 :=
  ⟨29, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_462 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 462 :=
  ⟨227, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_463 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 463 :=
  ⟨31, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_464 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 464 :=
  ⟨79, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_465 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 465 :=
  ⟨67, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_466 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 466 :=
  ⟨89, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_467 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 467 :=
  ⟨89, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_468 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 468 :=
  ⟨83, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_469 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 469 :=
  ⟨37, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_470 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 470 :=
  ⟨101, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_471 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 471 :=
  ⟨73, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_472 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 472 :=
  ⟨103, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_473 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 473 :=
  ⟨41, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_474 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 474 :=
  ⟨89, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_475 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 475 :=
  ⟨43, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_476 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 476 :=
  ⟨107, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_477 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 477 :=
  ⟨79, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_478 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 478 :=
  ⟨101, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_479 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 479 :=
  ⟨47, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_480 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 480 :=
  ⟨103, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_481 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 481 :=
  ⟨83, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_482 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 482 :=
  ⟨97, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_483 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 483 :=
  ⟨103, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_484 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 484 :=
  ⟨107, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_485 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 485 :=
  ⟨53, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_486 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 486 :=
  ⟨101, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_487 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 487 :=
  ⟨89, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_488 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 488 :=
  ⟨103, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_489 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 489 :=
  ⟨109, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_490 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 490 :=
  ⟨113, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_491 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 491 :=
  ⟨59, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_492 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 492 :=
  ⟨107, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_493 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 493 :=
  ⟨61, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_494 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 494 :=
  ⟨109, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_495 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 495 :=
  ⟨97, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_496 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 496 :=
  ⟨127, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_497 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 497 :=
  ⟨251, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_498 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 498 :=
  ⟨113, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_499 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 499 :=
  ⟨67, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_500 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 500 :=
  ⟨131, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_501 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 501 :=
  ⟨103, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_502 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 502 :=
  ⟨269, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_503 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 503 :=
  ⟨71, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_504 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 504 :=
  ⟨127, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_505 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 505 :=
  ⟨73, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_506 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 506 :=
  ⟨137, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_507 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 507 :=
  ⟨109, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_508 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 508 :=
  ⟨131, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_509 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 509 :=
  ⟨131, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_510 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 510 :=
  ⟨277, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_511 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 511 :=
  ⟨79, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_512 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 512 :=
  ⟨127, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_513 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 513 :=
  ⟨137, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_514 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 514 :=
  ⟨137, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_515 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 515 :=
  ⟨83, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_516 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 516 :=
  ⟨131, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_517 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 517 :=
  ⟨137, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_518 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 518 :=
  ⟨149, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_519 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 519 :=
  ⟨139, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_520 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 520 :=
  ⟨151, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_521 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 521 :=
  ⟨89, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_522 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 522 :=
  ⟨137, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_523 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 523 :=
  ⟨149, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_524 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 524 :=
  ⟨3, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_525 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 525 :=
  ⟨127, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_526 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 526 :=
  ⟨5, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_527 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 527 :=
  ⟨149, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_528 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 528 :=
  ⟨7, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_529 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 529 :=
  ⟨97, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_530 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 530 :=
  ⟨263, 11, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_531 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 531 :=
  ⟨151, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_532 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 532 :=
  ⟨11, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_533 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 533 :=
  ⟨101, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_534 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 534 :=
  ⟨13, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_535 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 535 :=
  ⟨103, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_536 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 536 :=
  ⟨151, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_537 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 537 :=
  ⟨139, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_538 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 538 :=
  ⟨17, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_539 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 539 :=
  ⟨107, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_540 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 540 :=
  ⟨19, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_541 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 541 :=
  ⟨109, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_542 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 542 :=
  ⟨157, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_543 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 543 :=
  ⟨163, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_544 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 544 :=
  ⟨23, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_545 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 545 :=
  ⟨113, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_546 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 546 :=
  ⟨311, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_547 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 547 :=
  ⟨149, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_548 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 548 :=
  ⟨163, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_549 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 549 :=
  ⟨151, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_550 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 550 :=
  ⟨29, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_551 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 551 :=
  ⟨173, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_552 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 552 :=
  ⟨31, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_553 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 553 :=
  ⟨173, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_554 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 554 :=
  ⟨389, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_555 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 555 :=
  ⟨157, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_556 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 556 :=
  ⟨179, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_557 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 557 :=
  ⟨179, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_558 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 558 :=
  ⟨37, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_559 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 559 :=
  ⟨127, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_560 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 560 :=
  ⟨191, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_561 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 561 :=
  ⟨163, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_562 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 562 :=
  ⟨41, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_563 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 563 :=
  ⟨131, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_564 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 564 :=
  ⟨43, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_565 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 565 :=
  ⟨167, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_566 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 566 :=
  ⟨181, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_567 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 567 :=
  ⟨191, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_568 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 568 :=
  ⟨47, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_569 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 569 :=
  ⟨137, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_570 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 570 :=
  ⟨193, 7, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_571 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 571 :=
  ⟨139, 12, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_572 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 572 :=
  ⟨337, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_573 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 573 :=
  ⟨193, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_574 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 574 :=
  ⟨53, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_575 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 575 :=
  ⟨197, 8, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_576 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 576 :=
  ⟨191, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_577 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 577 :=
  ⟨179, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_578 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 578 :=
  ⟨193, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_579 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 579 :=
  ⟨3, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_580 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 580 :=
  ⟨59, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_581 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 581 :=
  ⟨5, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_582 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 582 :=
  ⟨61, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_583 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 583 :=
  ⟨7, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_584 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 584 :=
  ⟨199, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_585 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 585 :=
  ⟨211, 9, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_586 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 586 :=
  ⟨353, 13, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_587 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 587 :=
  ⟨11, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_588 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 588 :=
  ⟨67, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_589 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 589 :=
  ⟨13, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_590 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 590 :=
  ⟨359, 8, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_591 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 591 :=
  ⟨193, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_592 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 592 :=
  ⟨71, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_593 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 593 :=
  ⟨17, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_594 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 594 :=
  ⟨73, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_595 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 595 :=
  ⟨19, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_596 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 596 :=
  ⟨211, 10, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_597 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 597 :=
  ⟨199, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_598 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 598 :=
  ⟨229, 4, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_599 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 599 :=
  ⟨23, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_600 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 600 :=
  ⟨3, 4, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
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
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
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
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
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
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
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
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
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
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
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
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
private theorem exists_block_591_600 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 600) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 600) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  rcases Nat.lt_or_ge n 471 with h471 | h471
  · exact exists_block_451_470 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h471)
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n h471 (Nat.lt_succ_iff.mp h491)
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511)
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591)
  exact exists_block_591_600 n h591 hN

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 →
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n →
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a316141_R1_H2_R1_H2_R1
