import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083396.R1.H2.R1.H2.R1 at k = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 451) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_452 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 452) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_453 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 453) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_454 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 454) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_455 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 455) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_456 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 456) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_457 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 457) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_458 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 458) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_459 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 459) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_460 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 460) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_461 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 461) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_462 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 462) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_463 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 463) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_464 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 464) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_465 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 465) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_466 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 466) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_467 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 467) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_468 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 468) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_469 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 469) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_470 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 470) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_471 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 471) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_472 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 472) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_473 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 473) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_474 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 474) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_475 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 475) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_476 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 476) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 31, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_477 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 477) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_478 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 478) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_479 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 479) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_480 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 480) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_481 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 481) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_482 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 482) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_483 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 483) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_484 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 484) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_485 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 485) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_486 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 486) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_487 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 487) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_488 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 488) :=
  ⟨481, ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_489 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 489) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_490 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 490) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_491 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 491) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_492 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 492) :=
  ⟨289, ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_493 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 493) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_494 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 494) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_495 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 495) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_496 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 496) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_497 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 497) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_498 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 498) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_499 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 499) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_500 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 500) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_501 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 501) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_502 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 502) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_503 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 503) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_504 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 504) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_505 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 505) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_506 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 506) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_507 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 507) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_508 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 508) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_509 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 509) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_510 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 510) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_511 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 511) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_512 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 512) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_513 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 513) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_514 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 514) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_515 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 515) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_516 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 516) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_517 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 517) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_518 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 518) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_519 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 519) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_520 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 520) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_521 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 521) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_522 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 522) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_523 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 523) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_524 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 524) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_525 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 525) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_526 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 526) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_527 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 527) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_528 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 528) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_529 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 529) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨11, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_530 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 530) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_531 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 531) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_532 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 532) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_533 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 533) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_534 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 534) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_535 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 535) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_536 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 536) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_537 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 537) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_538 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 538) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_539 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 539) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_540 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 540) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_541 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 541) :=
  ⟨551, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_542 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 542) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_543 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 543) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_544 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 544) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_545 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 545) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_546 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 546) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_547 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 547) :=
  ⟨407, ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_548 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 548) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_549 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 549) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_550 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 550) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_551 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 551) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_552 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 552) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_553 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 553) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_554 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 554) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_555 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 555) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_556 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 556) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_557 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 557) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_558 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 558) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_559 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 559) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_560 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 560) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_561 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 561) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_562 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 562) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_563 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 563) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_564 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 564) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_565 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 565) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_566 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 566) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_567 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 567) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_568 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 568) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_569 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 569) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_570 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 570) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_571 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 571) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_572 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 572) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_573 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 573) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_574 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 574) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨13, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_575 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 575) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_576 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 576) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_577 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 577) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_578 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 578) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_579 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 579) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_580 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 580) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 37, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_581 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 581) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_582 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 582) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_583 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 583) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_584 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 584) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_585 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 585) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_586 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 586) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_587 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 587) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_588 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 588) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 47, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_589 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 589) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨19, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_590 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 590) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 41, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_591 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 591) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_592 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 592) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_593 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 593) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_594 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 594) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_595 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 595) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 43, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_596 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 596) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_597 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 597) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨23, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_598 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 598) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_599 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 599) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_600 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 600) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private theorem block_451_475 (k : ℕ) (hlo : 451 ≤ k) (hhi : k ≤ 475) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (k : ℕ) (hlo : 476 ≤ k) (hhi : k ≤ 500) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_501_525 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 525) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (k : ℕ) (hlo : 526 ≤ k) (hhi : k ≤ 550) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_551_575 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 575) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (k : ℕ) (hlo : 576 ≤ k) (hhi : k ≤ 600) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 451 ≤ k) (hN : k ≤ 600) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 476 with h476 | h476
  · exact block_451_475 k hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge k 501 with h501 | h501
  · exact block_476_500 k h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge k 526 with h526 | h526
  · exact block_501_525 k h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge k 551 with h551 | h551
  · exact block_526_550 k h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge k 576 with h576 | h576
  · exact block_551_575 k h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 k h576 hN

def H1 : Prop := ∀ k : ℕ, 450 < k → k ≤ 600 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop := ∀ k : ℕ, 600 < k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 451 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 600
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1
