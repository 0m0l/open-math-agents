import OMAReductions.R_oeis_a259940_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a259940.R1.H2.R1 at a = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a259940_R1_H2_R1_H2_R1

open OMA.S_oeis_a259940

private theorem exists_451 (ha : InA 451) (_h1a : 1 < 451) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 451 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=101701) (n:=203402) (by norm_num) (by norm_num) (by norm_num) : ¬InA 451)
private theorem exists_452 (ha : InA 452) (_h1a : 1 < 452) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 452 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=40861) (n:=204305) (by norm_num) (by norm_num) (by norm_num) : ¬InA 452)
private theorem exists_453 (ha : InA 453) (_h1a : 1 < 453) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 453 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=102605) (n:=205210) (by norm_num) (by norm_num) (by norm_num) : ¬InA 453)
private theorem exists_454 (ha : InA 454) (_h1a : 1 < 454) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 454 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=53) (b:=3889) (n:=206117) (by norm_num) (by norm_num) (by norm_num) : ¬InA 454)
private theorem exists_455 (ha : InA 455) (_h1a : 1 < 455) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 455 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=103513) (n:=207026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 455)
private theorem exists_456 (ha : InA 456) (_h1a : 1 < 456) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 456 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=269) (b:=773) (n:=207937) (by norm_num) (by norm_num) (by norm_num) : ¬InA 456)
private theorem exists_457 (ha : InA 457) (_h1a : 1 < 457) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 457 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=104425) (n:=208850) (by norm_num) (by norm_num) (by norm_num) : ¬InA 457)
private theorem exists_458 (ha : InA 458) (_h1a : 1 < 458) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 458 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=41953) (n:=209765) (by norm_num) (by norm_num) (by norm_num) : ¬InA 458)
private theorem exists_459 (ha : InA 459) (_h1a : 1 < 459) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 459 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=105341) (n:=210682) (by norm_num) (by norm_num) (by norm_num) : ¬InA 459)
private theorem exists_460 (ha : InA 460) (_h1a : 1 < 460) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 460 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=16277) (n:=211601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 460)
private theorem exists_461 (ha : InA 461) (_h1a : 1 < 461) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 461 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=106261) (n:=212522) (by norm_num) (by norm_num) (by norm_num) : ¬InA 461)
private theorem exists_462 (ha : InA 462) (_h1a : 1 < 462) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 462 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=42689) (n:=213445) (by norm_num) (by norm_num) (by norm_num) : ¬InA 462)
private theorem exists_463 (ha : InA 463) (_h1a : 1 < 463) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 463 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=107185) (n:=214370) (by norm_num) (by norm_num) (by norm_num) : ¬InA 463)
private theorem exists_464 (ha : InA 464) (_h1a : 1 < 464) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 464 = b + c :=
  ⟨20, 444, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_465 (ha : InA 465) (_h1a : 1 < 465) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 465 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=108113) (n:=216226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 465)
private theorem exists_466 (ha : InA 466) (_h1a : 1 < 466) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 466 = b + c :=
  ⟨2, 464, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_467 (ha : InA 467) (_h1a : 1 < 467) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 467 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=109045) (n:=218090) (by norm_num) (by norm_num) (by norm_num) : ¬InA 467)
private theorem exists_468 (ha : InA 468) (_h1a : 1 < 468) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 468 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=43805) (n:=219025) (by norm_num) (by norm_num) (by norm_num) : ¬InA 468)
private theorem exists_469 (ha : InA 469) (_h1a : 1 < 469) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 469 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=109981) (n:=219962) (by norm_num) (by norm_num) (by norm_num) : ¬InA 469)
private theorem exists_470 (ha : InA 470) (_h1a : 1 < 470) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 470 = b + c :=
  ⟨4, 466, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_471 (ha : InA 471) (_h1a : 1 < 471) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 471 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=110921) (n:=221842) (by norm_num) (by norm_num) (by norm_num) : ¬InA 471)
private theorem exists_472 (ha : InA 472) (_h1a : 1 < 472) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 472 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=44557) (n:=222785) (by norm_num) (by norm_num) (by norm_num) : ¬InA 472)
private theorem exists_473 (ha : InA 473) (_h1a : 1 < 473) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 473 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=111865) (n:=223730) (by norm_num) (by norm_num) (by norm_num) : ¬InA 473)
private theorem exists_474 (ha : InA 474) (_h1a : 1 < 474) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 474 = b + c :=
  ⟨4, 470, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_475 (ha : InA 475) (_h1a : 1 < 475) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 475 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=112813) (n:=225626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 475)
private theorem exists_476 (ha : InA 476) (_h1a : 1 < 476) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 476 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=17429) (n:=226577) (by norm_num) (by norm_num) (by norm_num) : ¬InA 476)
private theorem exists_477 (ha : InA 477) (_h1a : 1 < 477) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 477 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=113765) (n:=227530) (by norm_num) (by norm_num) (by norm_num) : ¬InA 477)
private theorem exists_478 (ha : InA 478) (_h1a : 1 < 478) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 478 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=45697) (n:=228485) (by norm_num) (by norm_num) (by norm_num) : ¬InA 478)
private theorem exists_479 (ha : InA 479) (_h1a : 1 < 479) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 479 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=114721) (n:=229442) (by norm_num) (by norm_num) (by norm_num) : ¬InA 479)
private theorem exists_480 (ha : InA 480) (_h1a : 1 < 480) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 480 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=13553) (n:=230401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 480)
private theorem exists_481 (ha : InA 481) (_h1a : 1 < 481) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 481 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=115681) (n:=231362) (by norm_num) (by norm_num) (by norm_num) : ¬InA 481)
private theorem exists_482 (ha : InA 482) (_h1a : 1 < 482) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 482 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=46465) (n:=232325) (by norm_num) (by norm_num) (by norm_num) : ¬InA 482)
private theorem exists_483 (ha : InA 483) (_h1a : 1 < 483) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 483 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=116645) (n:=233290) (by norm_num) (by norm_num) (by norm_num) : ¬InA 483)
private theorem exists_484 (ha : InA 484) (_h1a : 1 < 484) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 484 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=73) (b:=3209) (n:=234257) (by norm_num) (by norm_num) (by norm_num) : ¬InA 484)
private theorem exists_485 (ha : InA 485) (_h1a : 1 < 485) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 485 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=117613) (n:=235226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 485)
private theorem exists_486 (ha : InA 486) (_h1a : 1 < 486) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 486 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=18169) (n:=236197) (by norm_num) (by norm_num) (by norm_num) : ¬InA 486)
private theorem exists_487 (ha : InA 487) (_h1a : 1 < 487) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 487 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=118585) (n:=237170) (by norm_num) (by norm_num) (by norm_num) : ¬InA 487)
private theorem exists_488 (ha : InA 488) (_h1a : 1 < 488) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 488 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=47629) (n:=238145) (by norm_num) (by norm_num) (by norm_num) : ¬InA 488)
private theorem exists_489 (ha : InA 489) (_h1a : 1 < 489) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 489 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=119561) (n:=239122) (by norm_num) (by norm_num) (by norm_num) : ¬InA 489)
private theorem exists_490 (ha : InA 490) (_h1a : 1 < 490) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 490 = b + c :=
  ⟨16, 474, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_491 (ha : InA 491) (_h1a : 1 < 491) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 491 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=120541) (n:=241082) (by norm_num) (by norm_num) (by norm_num) : ¬InA 491)
private theorem exists_492 (ha : InA 492) (_h1a : 1 < 492) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 492 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=48413) (n:=242065) (by norm_num) (by norm_num) (by norm_num) : ¬InA 492)
private theorem exists_493 (ha : InA 493) (_h1a : 1 < 493) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 493 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=121525) (n:=243050) (by norm_num) (by norm_num) (by norm_num) : ¬InA 493)
private theorem exists_494 (ha : InA 494) (_h1a : 1 < 494) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 494 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=277) (b:=881) (n:=244037) (by norm_num) (by norm_num) (by norm_num) : ¬InA 494)
private theorem exists_495 (ha : InA 495) (_h1a : 1 < 495) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 495 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=122513) (n:=245026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 495)
private theorem exists_496 (ha : InA 496) (_h1a : 1 < 496) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 496 = b + c :=
  ⟨6, 490, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_497 (ha : InA 497) (_h1a : 1 < 497) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 497 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=123505) (n:=247010) (by norm_num) (by norm_num) (by norm_num) : ¬InA 497)
private theorem exists_498 (ha : InA 498) (_h1a : 1 < 498) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 498 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=49601) (n:=248005) (by norm_num) (by norm_num) (by norm_num) : ¬InA 498)
private theorem exists_499 (ha : InA 499) (_h1a : 1 < 499) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 499 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=124501) (n:=249002) (by norm_num) (by norm_num) (by norm_num) : ¬InA 499)
private theorem exists_500 (ha : InA 500) (_h1a : 1 < 500) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 500 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=53) (b:=4717) (n:=250001) (by norm_num) (by norm_num) (by norm_num) : ¬InA 500)
private theorem exists_501 (ha : InA 501) (_h1a : 1 < 501) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 501 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=125501) (n:=251002) (by norm_num) (by norm_num) (by norm_num) : ¬InA 501)
private theorem exists_502 (ha : InA 502) (_h1a : 1 < 502) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 502 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=50401) (n:=252005) (by norm_num) (by norm_num) (by norm_num) : ¬InA 502)
private theorem exists_503 (ha : InA 503) (_h1a : 1 < 503) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 503 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=126505) (n:=253010) (by norm_num) (by norm_num) (by norm_num) : ¬InA 503)
private theorem exists_504 (ha : InA 504) (_h1a : 1 < 504) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 504 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=389) (b:=653) (n:=254017) (by norm_num) (by norm_num) (by norm_num) : ¬InA 504)
private theorem exists_505 (ha : InA 505) (_h1a : 1 < 505) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 505 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=127513) (n:=255026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 505)
private theorem exists_506 (ha : InA 506) (_h1a : 1 < 506) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 506 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=15061) (n:=256037) (by norm_num) (by norm_num) (by norm_num) : ¬InA 506)
private theorem exists_507 (ha : InA 507) (_h1a : 1 < 507) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 507 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=128525) (n:=257050) (by norm_num) (by norm_num) (by norm_num) : ¬InA 507)
private theorem exists_508 (ha : InA 508) (_h1a : 1 < 508) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 508 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=51613) (n:=258065) (by norm_num) (by norm_num) (by norm_num) : ¬InA 508)
private theorem exists_509 (ha : InA 509) (_h1a : 1 < 509) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 509 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=129541) (n:=259082) (by norm_num) (by norm_num) (by norm_num) : ¬InA 509)
private theorem exists_510 (ha : InA 510) (_h1a : 1 < 510) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 510 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=8969) (n:=260101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 510)
private theorem exists_511 (ha : InA 511) (_h1a : 1 < 511) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 511 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=130561) (n:=261122) (by norm_num) (by norm_num) (by norm_num) : ¬InA 511)
private theorem exists_512 (ha : InA 512) (_h1a : 1 < 512) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 512 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=52429) (n:=262145) (by norm_num) (by norm_num) (by norm_num) : ¬InA 512)
private theorem exists_513 (ha : InA 513) (_h1a : 1 < 513) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 513 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=131585) (n:=263170) (by norm_num) (by norm_num) (by norm_num) : ¬InA 513)
private theorem exists_514 (ha : InA 514) (_h1a : 1 < 514) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 514 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=15541) (n:=264197) (by norm_num) (by norm_num) (by norm_num) : ¬InA 514)
private theorem exists_515 (ha : InA 515) (_h1a : 1 < 515) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 515 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=132613) (n:=265226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 515)
private theorem exists_516 (ha : InA 516) (_h1a : 1 < 516) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 516 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=449) (b:=593) (n:=266257) (by norm_num) (by norm_num) (by norm_num) : ¬InA 516)
private theorem exists_517 (ha : InA 517) (_h1a : 1 < 517) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 517 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=133645) (n:=267290) (by norm_num) (by norm_num) (by norm_num) : ¬InA 517)
private theorem exists_518 (ha : InA 518) (_h1a : 1 < 518) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 518 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=53665) (n:=268325) (by norm_num) (by norm_num) (by norm_num) : ¬InA 518)
private theorem exists_519 (ha : InA 519) (_h1a : 1 < 519) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 519 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=134681) (n:=269362) (by norm_num) (by norm_num) (by norm_num) : ¬InA 519)
private theorem exists_520 (ha : InA 520) (_h1a : 1 < 520) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 520 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=317) (b:=853) (n:=270401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 520)
private theorem exists_521 (ha : InA 521) (_h1a : 1 < 521) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 521 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=135721) (n:=271442) (by norm_num) (by norm_num) (by norm_num) : ¬InA 521)
private theorem exists_522 (ha : InA 522) (_h1a : 1 < 522) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 522 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=54497) (n:=272485) (by norm_num) (by norm_num) (by norm_num) : ¬InA 522)
private theorem exists_523 (ha : InA 523) (_h1a : 1 < 523) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 523 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=136765) (n:=273530) (by norm_num) (by norm_num) (by norm_num) : ¬InA 523)
private theorem exists_524 (ha : InA 524) (_h1a : 1 < 524) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 524 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=7421) (n:=274577) (by norm_num) (by norm_num) (by norm_num) : ¬InA 524)
private theorem exists_525 (ha : InA 525) (_h1a : 1 < 525) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 525 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=137813) (n:=275626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 525)
private theorem exists_526 (ha : InA 526) (_h1a : 1 < 526) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 526 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=337) (b:=821) (n:=276677) (by norm_num) (by norm_num) (by norm_num) : ¬InA 526)
private theorem exists_527 (ha : InA 527) (_h1a : 1 < 527) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 527 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=138865) (n:=277730) (by norm_num) (by norm_num) (by norm_num) : ¬InA 527)
private theorem exists_528 (ha : InA 528) (_h1a : 1 < 528) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 528 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=55757) (n:=278785) (by norm_num) (by norm_num) (by norm_num) : ¬InA 528)
private theorem exists_529 (ha : InA 529) (_h1a : 1 < 529) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 529 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=139921) (n:=279842) (by norm_num) (by norm_num) (by norm_num) : ¬InA 529)
private theorem exists_530 (ha : InA 530) (_h1a : 1 < 530) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 530 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=257) (b:=1093) (n:=280901) (by norm_num) (by norm_num) (by norm_num) : ¬InA 530)
private theorem exists_531 (ha : InA 531) (_h1a : 1 < 531) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 531 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=140981) (n:=281962) (by norm_num) (by norm_num) (by norm_num) : ¬InA 531)
private theorem exists_532 (ha : InA 532) (_h1a : 1 < 532) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 532 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=56605) (n:=283025) (by norm_num) (by norm_num) (by norm_num) : ¬InA 532)
private theorem exists_533 (ha : InA 533) (_h1a : 1 < 533) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 533 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=142045) (n:=284090) (by norm_num) (by norm_num) (by norm_num) : ¬InA 533)
private theorem exists_534 (ha : InA 534) (_h1a : 1 < 534) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 534 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=29) (b:=9833) (n:=285157) (by norm_num) (by norm_num) (by norm_num) : ¬InA 534)
private theorem exists_535 (ha : InA 535) (_h1a : 1 < 535) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 535 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=143113) (n:=286226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 535)
private theorem exists_536 (ha : InA 536) (_h1a : 1 < 536) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 536 = b + c :=
  ⟨40, 496, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_537 (ha : InA 537) (_h1a : 1 < 537) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 537 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=144185) (n:=288370) (by norm_num) (by norm_num) (by norm_num) : ¬InA 537)
private theorem exists_538 (ha : InA 538) (_h1a : 1 < 538) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 538 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=57889) (n:=289445) (by norm_num) (by norm_num) (by norm_num) : ¬InA 538)
private theorem exists_539 (ha : InA 539) (_h1a : 1 < 539) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 539 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=145261) (n:=290522) (by norm_num) (by norm_num) (by norm_num) : ¬InA 539)
private theorem exists_540 (ha : InA 540) (_h1a : 1 < 540) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 540 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=17153) (n:=291601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 540)
private theorem exists_541 (ha : InA 541) (_h1a : 1 < 541) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 541 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=146341) (n:=292682) (by norm_num) (by norm_num) (by norm_num) : ¬InA 541)
private theorem exists_542 (ha : InA 542) (_h1a : 1 < 542) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 542 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=58753) (n:=293765) (by norm_num) (by norm_num) (by norm_num) : ¬InA 542)
private theorem exists_543 (ha : InA 543) (_h1a : 1 < 543) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 543 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=147425) (n:=294850) (by norm_num) (by norm_num) (by norm_num) : ¬InA 543)
private theorem exists_544 (ha : InA 544) (_h1a : 1 < 544) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 544 = b + c :=
  ⟨54, 490, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_545 (ha : InA 545) (_h1a : 1 < 545) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 545 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=148513) (n:=297026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 545)
private theorem exists_546 (ha : InA 546) (_h1a : 1 < 546) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 546 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=241) (b:=1237) (n:=298117) (by norm_num) (by norm_num) (by norm_num) : ¬InA 546)
private theorem exists_547 (ha : InA 547) (_h1a : 1 < 547) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 547 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=149605) (n:=299210) (by norm_num) (by norm_num) (by norm_num) : ¬InA 547)
private theorem exists_548 (ha : InA 548) (_h1a : 1 < 548) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 548 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=60061) (n:=300305) (by norm_num) (by norm_num) (by norm_num) : ¬InA 548)
private theorem exists_549 (ha : InA 549) (_h1a : 1 < 549) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 549 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=150701) (n:=301402) (by norm_num) (by norm_num) (by norm_num) : ¬InA 549)
private theorem exists_550 (ha : InA 550) (_h1a : 1 < 550) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 550 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=113) (b:=2677) (n:=302501) (by norm_num) (by norm_num) (by norm_num) : ¬InA 550)
private theorem exists_551 (ha : InA 551) (_h1a : 1 < 551) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 551 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=151801) (n:=303602) (by norm_num) (by norm_num) (by norm_num) : ¬InA 551)
private theorem exists_552 (ha : InA 552) (_h1a : 1 < 552) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 552 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=60941) (n:=304705) (by norm_num) (by norm_num) (by norm_num) : ¬InA 552)
private theorem exists_553 (ha : InA 553) (_h1a : 1 < 553) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 553 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=152905) (n:=305810) (by norm_num) (by norm_num) (by norm_num) : ¬InA 553)
private theorem exists_554 (ha : InA 554) (_h1a : 1 < 554) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 554 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=23609) (n:=306917) (by norm_num) (by norm_num) (by norm_num) : ¬InA 554)
private theorem exists_555 (ha : InA 555) (_h1a : 1 < 555) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 555 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=154013) (n:=308026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 555)
private theorem exists_556 (ha : InA 556) (_h1a : 1 < 556) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 556 = b + c :=
  ⟨20, 536, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_557 (ha : InA 557) (_h1a : 1 < 557) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 557 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=155125) (n:=310250) (by norm_num) (by norm_num) (by norm_num) : ¬InA 557)
private theorem exists_558 (ha : InA 558) (_h1a : 1 < 558) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 558 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=62273) (n:=311365) (by norm_num) (by norm_num) (by norm_num) : ¬InA 558)
private theorem exists_559 (ha : InA 559) (_h1a : 1 < 559) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 559 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=156241) (n:=312482) (by norm_num) (by norm_num) (by norm_num) : ¬InA 559)
private theorem exists_560 (ha : InA 560) (_h1a : 1 < 560) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 560 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=53) (b:=5917) (n:=313601) (by norm_num) (by norm_num) (by norm_num) : ¬InA 560)
private theorem exists_561 (ha : InA 561) (_h1a : 1 < 561) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 561 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=157361) (n:=314722) (by norm_num) (by norm_num) (by norm_num) : ¬InA 561)
private theorem exists_562 (ha : InA 562) (_h1a : 1 < 562) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 562 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=63169) (n:=315845) (by norm_num) (by norm_num) (by norm_num) : ¬InA 562)
private theorem exists_563 (ha : InA 563) (_h1a : 1 < 563) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 563 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=158485) (n:=316970) (by norm_num) (by norm_num) (by norm_num) : ¬InA 563)
private theorem exists_564 (ha : InA 564) (_h1a : 1 < 564) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 564 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=24469) (n:=318097) (by norm_num) (by norm_num) (by norm_num) : ¬InA 564)
private theorem exists_565 (ha : InA 565) (_h1a : 1 < 565) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 565 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=159613) (n:=319226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 565)
private theorem exists_566 (ha : InA 566) (_h1a : 1 < 566) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 566 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=457) (b:=701) (n:=320357) (by norm_num) (by norm_num) (by norm_num) : ¬InA 566)
private theorem exists_567 (ha : InA 567) (_h1a : 1 < 567) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 567 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=160745) (n:=321490) (by norm_num) (by norm_num) (by norm_num) : ¬InA 567)
private theorem exists_568 (ha : InA 568) (_h1a : 1 < 568) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 568 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=64525) (n:=322625) (by norm_num) (by norm_num) (by norm_num) : ¬InA 568)
private theorem exists_569 (ha : InA 569) (_h1a : 1 < 569) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 569 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=161881) (n:=323762) (by norm_num) (by norm_num) (by norm_num) : ¬InA 569)
private theorem exists_570 (ha : InA 570) (_h1a : 1 < 570) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 570 = b + c :=
  ⟨14, 556, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_571 (ha : InA 571) (_h1a : 1 < 571) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 571 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=163021) (n:=326042) (by norm_num) (by norm_num) (by norm_num) : ¬InA 571)
private theorem exists_572 (ha : InA 572) (_h1a : 1 < 572) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 572 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=65437) (n:=327185) (by norm_num) (by norm_num) (by norm_num) : ¬InA 572)
private theorem exists_573 (ha : InA 573) (_h1a : 1 < 573) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 573 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=164165) (n:=328330) (by norm_num) (by norm_num) (by norm_num) : ¬InA 573)
private theorem exists_574 (ha : InA 574) (_h1a : 1 < 574) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 574 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=17) (b:=19381) (n:=329477) (by norm_num) (by norm_num) (by norm_num) : ¬InA 574)
private theorem exists_575 (ha : InA 575) (_h1a : 1 < 575) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 575 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=165313) (n:=330626) (by norm_num) (by norm_num) (by norm_num) : ¬InA 575)
private theorem exists_576 (ha : InA 576) (_h1a : 1 < 576) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 576 = b + c :=
  ⟨6, 570, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_577 (ha : InA 577) (_h1a : 1 < 577) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 577 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=166465) (n:=332930) (by norm_num) (by norm_num) (by norm_num) : ¬InA 577)
private theorem exists_578 (ha : InA 578) (_h1a : 1 < 578) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 578 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=66817) (n:=334085) (by norm_num) (by norm_num) (by norm_num) : ¬InA 578)
private theorem exists_579 (ha : InA 579) (_h1a : 1 < 579) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 579 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=167621) (n:=335242) (by norm_num) (by norm_num) (by norm_num) : ¬InA 579)
private theorem exists_580 (ha : InA 580) (_h1a : 1 < 580) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 580 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=25877) (n:=336401) (by norm_num) (by norm_num) (by norm_num) : ¬InA 580)
private theorem exists_581 (ha : InA 581) (_h1a : 1 < 581) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 581 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=168781) (n:=337562) (by norm_num) (by norm_num) (by norm_num) : ¬InA 581)
private theorem exists_582 (ha : InA 582) (_h1a : 1 < 582) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 582 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=67745) (n:=338725) (by norm_num) (by norm_num) (by norm_num) : ¬InA 582)
private theorem exists_583 (ha : InA 583) (_h1a : 1 < 583) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 583 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=169945) (n:=339890) (by norm_num) (by norm_num) (by norm_num) : ¬InA 583)
private theorem exists_584 (ha : InA 584) (_h1a : 1 < 584) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 584 = b + c :=
  ⟨14, 570, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_585 (ha : InA 585) (_h1a : 1 < 585) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 585 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=171113) (n:=342226) (by norm_num) (by norm_num) (by norm_num) : ¬InA 585)
private theorem exists_586 (ha : InA 586) (_h1a : 1 < 586) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 586 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=37) (b:=9281) (n:=343397) (by norm_num) (by norm_num) (by norm_num) : ¬InA 586)
private theorem exists_587 (ha : InA 587) (_h1a : 1 < 587) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 587 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=172285) (n:=344570) (by norm_num) (by norm_num) (by norm_num) : ¬InA 587)
private theorem exists_588 (ha : InA 588) (_h1a : 1 < 588) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 588 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=69149) (n:=345745) (by norm_num) (by norm_num) (by norm_num) : ¬InA 588)
private theorem exists_589 (ha : InA 589) (_h1a : 1 < 589) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 589 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=173461) (n:=346922) (by norm_num) (by norm_num) (by norm_num) : ¬InA 589)
private theorem exists_590 (ha : InA 590) (_h1a : 1 < 590) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 590 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=13) (b:=26777) (n:=348101) (by norm_num) (by norm_num) (by norm_num) : ¬InA 590)
private theorem exists_591 (ha : InA 591) (_h1a : 1 < 591) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 591 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=174641) (n:=349282) (by norm_num) (by norm_num) (by norm_num) : ¬InA 591)
private theorem exists_592 (ha : InA 592) (_h1a : 1 < 592) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 592 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=70093) (n:=350465) (by norm_num) (by norm_num) (by norm_num) : ¬InA 592)
private theorem exists_593 (ha : InA 593) (_h1a : 1 < 593) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 593 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=175825) (n:=351650) (by norm_num) (by norm_num) (by norm_num) : ¬InA 593)
private theorem exists_594 (ha : InA 594) (_h1a : 1 < 594) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 594 = b + c :=
  ⟨10, 584, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num⟩
private theorem exists_595 (ha : InA 595) (_h1a : 1 < 595) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 595 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=177013) (n:=354026) (by norm_num) (by norm_num) (by norm_num) : ¬InA 595)
private theorem exists_596 (ha : InA 596) (_h1a : 1 < 596) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 596 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=101) (b:=3517) (n:=355217) (by norm_num) (by norm_num) (by norm_num) : ¬InA 596)
private theorem exists_597 (ha : InA 597) (_h1a : 1 < 597) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 597 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=178205) (n:=356410) (by norm_num) (by norm_num) (by norm_num) : ¬InA 597)
private theorem exists_598 (ha : InA 598) (_h1a : 1 < 598) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 598 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=5) (b:=71521) (n:=357605) (by norm_num) (by norm_num) (by norm_num) : ¬InA 598)
private theorem exists_599 (ha : InA 599) (_h1a : 1 < 599) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 599 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=2) (b:=179401) (n:=358802) (by norm_num) (by norm_num) (by norm_num) : ¬InA 599)
private theorem exists_600 (ha : InA 600) (_h1a : 1 < 600) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ 600 = b + c :=
  absurd ha (Nat.not_prime_of_mul_eq (a:=157) (b:=2293) (n:=360001) (by norm_num) (by norm_num) (by norm_num) : ¬InA 600)

private theorem block_451_475 (a : ℕ) (hlo : 451 ≤ a) (hhi : a ≤ 475) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_476_500 (a : ℕ) (hlo : 476 ≤ a) (hhi : a ≤ 500) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_501_525 (a : ℕ) (hlo : 501 ≤ a) (hhi : a ≤ 525) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_526_550 (a : ℕ) (hlo : 526 ≤ a) (hhi : a ≤ 550) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_551_575 (a : ℕ) (hlo : 551 ≤ a) (hhi : a ≤ 575) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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
private theorem block_576_600 (a : ℕ) (hlo : 576 ≤ a) (hhi : a ≤ 600) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  interval_cases a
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

private theorem of_range (a : ℕ) (hlo : 451 ≤ a) (hN : a ≤ 600) (h0 : InA a) (h1 : 1 < a) :
    ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c := by
  rcases Nat.lt_or_ge a 476 with h476 | h476
  · exact block_451_475 a hlo (Nat.lt_succ_iff.mp h476) h0 h1
  rcases Nat.lt_or_ge a 501 with h501 | h501
  · exact block_476_500 a h476 (Nat.lt_succ_iff.mp h501) h0 h1
  rcases Nat.lt_or_ge a 526 with h526 | h526
  · exact block_501_525 a h501 (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge a 551 with h551 | h551
  · exact block_526_550 a h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge a 576 with h576 | h576
  · exact block_551_575 a h551 (Nat.lt_succ_iff.mp h576) h0 h1
  exact block_576_600 a h576 hN h0 h1

def H1 : Prop := ∀ a : ℕ, 450 < a → a ≤ 600 → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

def H2 : Prop := ∀ a : ℕ, 600 < a → InA a → 1 < a → ∃ b c : ℕ, InA b ∧ InA c ∧ a = b + c

theorem H1_holds : H1 := by
  intro a hlo hhi h0 h1
  have hl : 451 ≤ a := by omega
  exact of_range a hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a259940_R1_H2_R1.H2 := by
  intro h1 h2 a hlo a0 a1
  by_cases hle : a ≤ 600
  · exact h1 a hlo hle a0 a1
  · exact h2 a (by omega) a0 a1

end OMA.R_oeis_a259940_R1_H2_R1_H2_R1
