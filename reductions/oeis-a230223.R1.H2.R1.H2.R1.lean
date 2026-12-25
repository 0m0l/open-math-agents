import OMAReductions.R_oeis_a230223_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230223.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a230223_R1_H2_R1_H2_R1

open OMA.S_oeis_a230223

private theorem exists_451 (h35 : 35 < 451) (he : Even 451) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 451 :=
  absurd he (by decide)
private theorem exists_452 (h35 : 35 < 452) (he : Even 452) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 452 :=
  by refine ⟨7, 7, 7, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_453 (h35 : 35 < 453) (he : Even 453) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 453 :=
  absurd he (by decide)
private theorem exists_454 (h35 : 35 < 454) (he : Even 454) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 454 :=
  by refine ⟨7, 7, 31, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_455 (h35 : 35 < 455) (he : Even 455) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 455 :=
  absurd he (by decide)
private theorem exists_456 (h35 : 35 < 456) (he : Even 456) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 456 :=
  by refine ⟨7, 7, 11, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_457 (h35 : 35 < 457) (he : Even 457) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 457 :=
  absurd he (by decide)
private theorem exists_458 (h35 : 35 < 458) (he : Even 458) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 458 :=
  by refine ⟨7, 11, 31, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_459 (h35 : 35 < 459) (he : Even 459) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 459 :=
  absurd he (by decide)
private theorem exists_460 (h35 : 35 < 460) (he : Even 460) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 460 :=
  by refine ⟨7, 7, 37, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_461 (h35 : 35 < 461) (he : Even 461) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 461 :=
  absurd he (by decide)
private theorem exists_462 (h35 : 35 < 462) (he : Even 462) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 462 :=
  by refine ⟨7, 7, 17, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_463 (h35 : 35 < 463) (he : Even 463) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 463 :=
  absurd he (by decide)
private theorem exists_464 (h35 : 35 < 464) (he : Even 464) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 464 :=
  by refine ⟨7, 7, 19, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_465 (h35 : 35 < 465) (he : Even 465) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 465 :=
  absurd he (by decide)
private theorem exists_466 (h35 : 35 < 466) (he : Even 466) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 466 :=
  by refine ⟨7, 11, 17, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_467 (h35 : 35 < 467) (he : Even 467) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 467 :=
  absurd he (by decide)
private theorem exists_468 (h35 : 35 < 468) (he : Even 468) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 468 :=
  by refine ⟨7, 11, 19, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_469 (h35 : 35 < 469) (he : Even 469) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 469 :=
  absurd he (by decide)
private theorem exists_470 (h35 : 35 < 470) (he : Even 470) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 470 :=
  by refine ⟨7, 7, 47, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_471 (h35 : 35 < 471) (he : Even 471) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 471 :=
  absurd he (by decide)
private theorem exists_472 (h35 : 35 < 472) (he : Even 472) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 472 :=
  by refine ⟨7, 7, 229, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_473 (h35 : 35 < 473) (he : Even 473) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 473 :=
  absurd he (by decide)
private theorem exists_474 (h35 : 35 < 474) (he : Even 474) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 474 :=
  by refine ⟨7, 11, 47, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_475 (h35 : 35 < 475) (he : Even 475) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 475 :=
  absurd he (by decide)
private theorem exists_476 (h35 : 35 < 476) (he : Even 476) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 476 :=
  by refine ⟨7, 7, 31, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_477 (h35 : 35 < 477) (he : Even 477) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 477 :=
  absurd he (by decide)
private theorem exists_478 (h35 : 35 < 478) (he : Even 478) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 478 :=
  by refine ⟨7, 31, 31, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_479 (h35 : 35 < 479) (he : Even 479) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 479 :=
  absurd he (by decide)
private theorem exists_480 (h35 : 35 < 480) (he : Even 480) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 480 :=
  by refine ⟨7, 11, 31, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_481 (h35 : 35 < 481) (he : Even 481) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 481 :=
  absurd he (by decide)
private theorem exists_482 (h35 : 35 < 482) (he : Even 482) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 482 :=
  by refine ⟨7, 7, 37, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_483 (h35 : 35 < 483) (he : Even 483) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 483 :=
  absurd he (by decide)
private theorem exists_484 (h35 : 35 < 484) (he : Even 484) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 484 :=
  by refine ⟨7, 19, 229, 229, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_485 (h35 : 35 < 485) (he : Even 485) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 485 :=
  absurd he (by decide)
private theorem exists_486 (h35 : 35 < 486) (he : Even 486) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 486 :=
  by refine ⟨7, 11, 37, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_487 (h35 : 35 < 487) (he : Even 487) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 487 :=
  absurd he (by decide)
private theorem exists_488 (h35 : 35 < 488) (he : Even 488) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 488 :=
  by refine ⟨7, 7, 107, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_489 (h35 : 35 < 489) (he : Even 489) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 489 :=
  absurd he (by decide)
private theorem exists_490 (h35 : 35 < 490) (he : Even 490) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 490 :=
  by refine ⟨7, 37, 37, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_491 (h35 : 35 < 491) (he : Even 491) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 491 :=
  absurd he (by decide)
private theorem exists_492 (h35 : 35 < 492) (he : Even 492) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 492 :=
  by refine ⟨7, 7, 47, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_493 (h35 : 35 < 493) (he : Even 493) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 493 :=
  absurd he (by decide)
private theorem exists_494 (h35 : 35 < 494) (he : Even 494) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 494 :=
  by refine ⟨7, 19, 37, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_495 (h35 : 35 < 495) (he : Even 495) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 495 :=
  absurd he (by decide)
private theorem exists_496 (h35 : 35 < 496) (he : Even 496) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 496 :=
  by refine ⟨7, 11, 47, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_497 (h35 : 35 < 497) (he : Even 497) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 497 :=
  absurd he (by decide)
private theorem exists_498 (h35 : 35 < 498) (he : Even 498) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 498 :=
  by refine ⟨7, 17, 107, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_499 (h35 : 35 < 499) (he : Even 499) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 499 :=
  absurd he (by decide)
private theorem exists_500 (h35 : 35 < 500) (he : Even 500) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 500 :=
  by refine ⟨7, 7, 7, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_501 (h35 : 35 < 501) (he : Even 501) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 501 :=
  absurd he (by decide)
private theorem exists_502 (h35 : 35 < 502) (he : Even 502) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 502 :=
  by refine ⟨7, 7, 79, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_503 (h35 : 35 < 503) (he : Even 503) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 503 :=
  absurd he (by decide)
private theorem exists_504 (h35 : 35 < 504) (he : Even 504) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 504 :=
  by refine ⟨7, 7, 11, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_505 (h35 : 35 < 505) (he : Even 505) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 505 :=
  absurd he (by decide)
private theorem exists_506 (h35 : 35 < 506) (he : Even 506) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 506 :=
  by refine ⟨7, 11, 79, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_507 (h35 : 35 < 507) (he : Even 507) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 507 :=
  absurd he (by decide)
private theorem exists_508 (h35 : 35 < 508) (he : Even 508) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 508 :=
  by refine ⟨7, 11, 11, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_509 (h35 : 35 < 509) (he : Even 509) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 509 :=
  absurd he (by decide)
private theorem exists_510 (h35 : 35 < 510) (he : Even 510) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 510 :=
  by refine ⟨7, 7, 17, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_511 (h35 : 35 < 511) (he : Even 511) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 511 :=
  absurd he (by decide)
private theorem exists_512 (h35 : 35 < 512) (he : Even 512) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 512 :=
  by refine ⟨7, 7, 19, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_513 (h35 : 35 < 513) (he : Even 513) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 513 :=
  absurd he (by decide)
private theorem exists_514 (h35 : 35 < 514) (he : Even 514) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 514 :=
  by refine ⟨7, 11, 17, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_515 (h35 : 35 < 515) (he : Even 515) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 515 :=
  absurd he (by decide)
private theorem exists_516 (h35 : 35 < 516) (he : Even 516) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 516 :=
  by refine ⟨7, 11, 19, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_517 (h35 : 35 < 517) (he : Even 517) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 517 :=
  absurd he (by decide)
private theorem exists_518 (h35 : 35 < 518) (he : Even 518) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 518 :=
  by refine ⟨7, 37, 107, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_519 (h35 : 35 < 519) (he : Even 519) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 519 :=
  absurd he (by decide)
private theorem exists_520 (h35 : 35 < 520) (he : Even 520) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 520 :=
  by refine ⟨7, 7, 7, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_521 (h35 : 35 < 521) (he : Even 521) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 521 :=
  absurd he (by decide)
private theorem exists_522 (h35 : 35 < 522) (he : Even 522) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 522 :=
  by refine ⟨7, 17, 19, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_523 (h35 : 35 < 523) (he : Even 523) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 523 :=
  absurd he (by decide)
private theorem exists_524 (h35 : 35 < 524) (he : Even 524) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 524 :=
  by refine ⟨7, 7, 11, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_525 (h35 : 35 < 525) (he : Even 525) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 525 :=
  absurd he (by decide)
private theorem exists_526 (h35 : 35 < 526) (he : Even 526) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 526 :=
  by refine ⟨7, 31, 79, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_527 (h35 : 35 < 527) (he : Even 527) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 527 :=
  absurd he (by decide)
private theorem exists_528 (h35 : 35 < 528) (he : Even 528) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 528 :=
  by refine ⟨7, 11, 11, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_529 (h35 : 35 < 529) (he : Even 529) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 529 :=
  absurd he (by decide)
private theorem exists_530 (h35 : 35 < 530) (he : Even 530) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 530 :=
  by refine ⟨7, 7, 17, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_531 (h35 : 35 < 531) (he : Even 531) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 531 :=
  absurd he (by decide)
private theorem exists_532 (h35 : 35 < 532) (he : Even 532) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 532 :=
  by refine ⟨7, 7, 19, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_533 (h35 : 35 < 533) (he : Even 533) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 533 :=
  absurd he (by decide)
private theorem exists_534 (h35 : 35 < 534) (he : Even 534) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 534 :=
  by refine ⟨7, 11, 17, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_535 (h35 : 35 < 535) (he : Even 535) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 535 :=
  absurd he (by decide)
private theorem exists_536 (h35 : 35 < 536) (he : Even 536) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 536 :=
  by refine ⟨7, 11, 19, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_537 (h35 : 35 < 537) (he : Even 537) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 537 :=
  absurd he (by decide)
private theorem exists_538 (h35 : 35 < 538) (he : Even 538) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 538 :=
  by refine ⟨7, 7, 157, 367, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_539 (h35 : 35 < 539) (he : Even 539) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 539 :=
  absurd he (by decide)
private theorem exists_540 (h35 : 35 < 540) (he : Even 540) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 540 :=
  by refine ⟨7, 7, 47, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_541 (h35 : 35 < 541) (he : Even 541) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 541 :=
  absurd he (by decide)
private theorem exists_542 (h35 : 35 < 542) (he : Even 542) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 542 :=
  by refine ⟨7, 7, 7, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_543 (h35 : 35 < 543) (he : Even 543) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 543 :=
  absurd he (by decide)
private theorem exists_544 (h35 : 35 < 544) (he : Even 544) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 544 :=
  by refine ⟨7, 7, 31, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_545 (h35 : 35 < 545) (he : Even 545) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 545 :=
  absurd he (by decide)
private theorem exists_546 (h35 : 35 < 546) (he : Even 546) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 546 :=
  by refine ⟨7, 7, 11, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_547 (h35 : 35 < 547) (he : Even 547) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 547 :=
  absurd he (by decide)
private theorem exists_548 (h35 : 35 < 548) (he : Even 548) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 548 :=
  by refine ⟨7, 11, 31, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_549 (h35 : 35 < 549) (he : Even 549) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 549 :=
  absurd he (by decide)
private theorem exists_550 (h35 : 35 < 550) (he : Even 550) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 550 :=
  by refine ⟨7, 7, 37, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_551 (h35 : 35 < 551) (he : Even 551) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 551 :=
  absurd he (by decide)
private theorem exists_552 (h35 : 35 < 552) (he : Even 552) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 552 :=
  by refine ⟨7, 7, 17, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_553 (h35 : 35 < 553) (he : Even 553) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 553 :=
  absurd he (by decide)
private theorem exists_554 (h35 : 35 < 554) (he : Even 554) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 554 :=
  by refine ⟨7, 7, 19, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_555 (h35 : 35 < 555) (he : Even 555) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 555 :=
  absurd he (by decide)
private theorem exists_556 (h35 : 35 < 556) (he : Even 556) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 556 :=
  by refine ⟨7, 11, 17, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_557 (h35 : 35 < 557) (he : Even 557) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 557 :=
  absurd he (by decide)
private theorem exists_558 (h35 : 35 < 558) (he : Even 558) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 558 :=
  by refine ⟨7, 11, 19, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_559 (h35 : 35 < 559) (he : Even 559) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 559 :=
  absurd he (by decide)
private theorem exists_560 (h35 : 35 < 560) (he : Even 560) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 560 :=
  by refine ⟨7, 7, 47, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_561 (h35 : 35 < 561) (he : Even 561) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 561 :=
  absurd he (by decide)
private theorem exists_562 (h35 : 35 < 562) (he : Even 562) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 562 :=
  by refine ⟨7, 7, 7, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_563 (h35 : 35 < 563) (he : Even 563) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 563 :=
  absurd he (by decide)
private theorem exists_564 (h35 : 35 < 564) (he : Even 564) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 564 :=
  by refine ⟨7, 11, 47, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_565 (h35 : 35 < 565) (he : Even 565) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 565 :=
  absurd he (by decide)
private theorem exists_566 (h35 : 35 < 566) (he : Even 566) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 566 :=
  by refine ⟨7, 7, 11, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_567 (h35 : 35 < 567) (he : Even 567) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 567 :=
  absurd he (by decide)
private theorem exists_568 (h35 : 35 < 568) (he : Even 568) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 568 :=
  by refine ⟨7, 31, 31, 499, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_569 (h35 : 35 < 569) (he : Even 569) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 569 :=
  absurd he (by decide)
private theorem exists_570 (h35 : 35 < 570) (he : Even 570) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 570 :=
  by refine ⟨7, 11, 11, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_571 (h35 : 35 < 571) (he : Even 571) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 571 :=
  absurd he (by decide)
private theorem exists_572 (h35 : 35 < 572) (he : Even 572) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 572 :=
  by refine ⟨7, 7, 17, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_573 (h35 : 35 < 573) (he : Even 573) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 573 :=
  absurd he (by decide)
private theorem exists_574 (h35 : 35 < 574) (he : Even 574) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 574 :=
  by refine ⟨7, 7, 19, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_575 (h35 : 35 < 575) (he : Even 575) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 575 :=
  absurd he (by decide)
private theorem exists_576 (h35 : 35 < 576) (he : Even 576) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 576 :=
  by refine ⟨7, 7, 131, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_577 (h35 : 35 < 577) (he : Even 577) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 577 :=
  absurd he (by decide)
private theorem exists_578 (h35 : 35 < 578) (he : Even 578) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 578 :=
  by refine ⟨7, 11, 19, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_579 (h35 : 35 < 579) (he : Even 579) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 579 :=
  absurd he (by decide)
private theorem exists_580 (h35 : 35 < 580) (he : Even 580) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 580 :=
  by refine ⟨7, 7, 157, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_581 (h35 : 35 < 581) (he : Even 581) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 581 :=
  absurd he (by decide)
private theorem exists_582 (h35 : 35 < 582) (he : Even 582) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 582 :=
  by refine ⟨7, 7, 47, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_583 (h35 : 35 < 583) (he : Even 583) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 583 :=
  absurd he (by decide)
private theorem exists_584 (h35 : 35 < 584) (he : Even 584) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 584 :=
  by refine ⟨7, 11, 157, 409, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_585 (h35 : 35 < 585) (he : Even 585) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 585 :=
  absurd he (by decide)
private theorem exists_586 (h35 : 35 < 586) (he : Even 586) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 586 :=
  by refine ⟨7, 7, 31, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_587 (h35 : 35 < 587) (he : Even 587) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 587 :=
  absurd he (by decide)
private theorem exists_588 (h35 : 35 < 588) (he : Even 588) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 588 :=
  by refine ⟨7, 19, 131, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_589 (h35 : 35 < 589) (he : Even 589) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 589 :=
  absurd he (by decide)
private theorem exists_590 (h35 : 35 < 590) (he : Even 590) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 590 :=
  by refine ⟨7, 11, 31, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_591 (h35 : 35 < 591) (he : Even 591) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 591 :=
  absurd he (by decide)
private theorem exists_592 (h35 : 35 < 592) (he : Even 592) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 592 :=
  by refine ⟨7, 7, 37, 541, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_593 (h35 : 35 < 593) (he : Even 593) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 593 :=
  absurd he (by decide)
private theorem exists_594 (h35 : 35 < 594) (he : Even 594) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 594 :=
  by refine ⟨7, 7, 59, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_595 (h35 : 35 < 595) (he : Even 595) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 595 :=
  absurd he (by decide)
private theorem exists_596 (h35 : 35 < 596) (he : Even 596) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 596 :=
  by refine ⟨7, 7, 151, 431, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_597 (h35 : 35 < 597) (he : Even 597) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 597 :=
  absurd he (by decide)
private theorem exists_598 (h35 : 35 < 598) (he : Even 598) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 598 :=
  by refine ⟨7, 11, 59, 521, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)
private theorem exists_599 (h35 : 35 < 599) (he : Even 599) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 599 :=
  absurd he (by decide)
private theorem exists_600 (h35 : 35 < 600) (he : Even 600) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = 600 :=
  by refine ⟨7, 7, 107, 479, ?t1, ?t2, ?t3, ?t4, by norm_num⟩ <;> (unfold IsTerm; norm_num)

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_501 h0 h1
  · exact exists_502 h0 h1
  · exact exists_503 h0 h1
  · exact exists_504 h0 h1
  · exact exists_505 h0 h1
  · exact exists_506 h0 h1
  · exact exists_507 h0 h1
  · exact exists_508 h0 h1
  · exact exists_509 h0 h1
  · exact exists_510 h0 h1
  · exact exists_511 h0 h1
  · exact exists_512 h0 h1
  · exact exists_513 h0 h1
  · exact exists_514 h0 h1
  · exact exists_515 h0 h1
  · exact exists_516 h0 h1
  · exact exists_517 h0 h1
  · exact exists_518 h0 h1
  · exact exists_519 h0 h1
  · exact exists_520 h0 h1
  · exact exists_521 h0 h1
  · exact exists_522 h0 h1
  · exact exists_523 h0 h1
  · exact exists_524 h0 h1
  · exact exists_525 h0 h1
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_526 h0 h1
  · exact exists_527 h0 h1
  · exact exists_528 h0 h1
  · exact exists_529 h0 h1
  · exact exists_530 h0 h1
  · exact exists_531 h0 h1
  · exact exists_532 h0 h1
  · exact exists_533 h0 h1
  · exact exists_534 h0 h1
  · exact exists_535 h0 h1
  · exact exists_536 h0 h1
  · exact exists_537 h0 h1
  · exact exists_538 h0 h1
  · exact exists_539 h0 h1
  · exact exists_540 h0 h1
  · exact exists_541 h0 h1
  · exact exists_542 h0 h1
  · exact exists_543 h0 h1
  · exact exists_544 h0 h1
  · exact exists_545 h0 h1
  · exact exists_546 h0 h1
  · exact exists_547 h0 h1
  · exact exists_548 h0 h1
  · exact exists_549 h0 h1
  · exact exists_550 h0 h1
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_551 h0 h1
  · exact exists_552 h0 h1
  · exact exists_553 h0 h1
  · exact exists_554 h0 h1
  · exact exists_555 h0 h1
  · exact exists_556 h0 h1
  · exact exists_557 h0 h1
  · exact exists_558 h0 h1
  · exact exists_559 h0 h1
  · exact exists_560 h0 h1
  · exact exists_561 h0 h1
  · exact exists_562 h0 h1
  · exact exists_563 h0 h1
  · exact exists_564 h0 h1
  · exact exists_565 h0 h1
  · exact exists_566 h0 h1
  · exact exists_567 h0 h1
  · exact exists_568 h0 h1
  · exact exists_569 h0 h1
  · exact exists_570 h0 h1
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 35 < n) (h1 : Even n) :
    ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0 h1
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0 h1
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0 h1
  exact block_576_600 n h576 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 600 < n → 35 < n → Even n → ∃ a b c d : ℕ, IsTerm a ∧ IsTerm b ∧ IsTerm c ∧ IsTerm d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a230223_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a230223_R1_H2_R1_H2_R1
