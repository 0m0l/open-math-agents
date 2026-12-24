import OMAReductions.R_oeis_a033919_R1_H1_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a033919.R1.H1.R2.H1.R1 at k = 600 (cases in [401, 600]). -/

namespace OMA.R_oeis_a033919_R1_H1_R2_H1_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_401 (hm : 401 % 4 = 1) : ∃ m : ℕ, (401 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_402 (hm : 402 % 4 = 1) : ∃ m : ℕ, (402 + 2 ^ m).Prime :=
  by omega
private theorem exists_403 (hm : 403 % 4 = 1) : ∃ m : ℕ, (403 + 2 ^ m).Prime :=
  by omega
private theorem exists_404 (hm : 404 % 4 = 1) : ∃ m : ℕ, (404 + 2 ^ m).Prime :=
  by omega
private theorem exists_405 (hm : 405 % 4 = 1) : ∃ m : ℕ, (405 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_406 (hm : 406 % 4 = 1) : ∃ m : ℕ, (406 + 2 ^ m).Prime :=
  by omega
private theorem exists_407 (hm : 407 % 4 = 1) : ∃ m : ℕ, (407 + 2 ^ m).Prime :=
  by omega
private theorem exists_408 (hm : 408 % 4 = 1) : ∃ m : ℕ, (408 + 2 ^ m).Prime :=
  by omega
private theorem exists_409 (hm : 409 % 4 = 1) : ∃ m : ℕ, (409 + 2 ^ m).Prime :=
  ⟨10, (by norm_num)⟩
private theorem exists_410 (hm : 410 % 4 = 1) : ∃ m : ℕ, (410 + 2 ^ m).Prime :=
  by omega
private theorem exists_411 (hm : 411 % 4 = 1) : ∃ m : ℕ, (411 + 2 ^ m).Prime :=
  by omega
private theorem exists_412 (hm : 412 % 4 = 1) : ∃ m : ℕ, (412 + 2 ^ m).Prime :=
  by omega
private theorem exists_413 (hm : 413 % 4 = 1) : ∃ m : ℕ, (413 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_414 (hm : 414 % 4 = 1) : ∃ m : ℕ, (414 + 2 ^ m).Prime :=
  by omega
private theorem exists_415 (hm : 415 % 4 = 1) : ∃ m : ℕ, (415 + 2 ^ m).Prime :=
  by omega
private theorem exists_416 (hm : 416 % 4 = 1) : ∃ m : ℕ, (416 + 2 ^ m).Prime :=
  by omega
private theorem exists_417 (hm : 417 % 4 = 1) : ∃ m : ℕ, (417 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_418 (hm : 418 % 4 = 1) : ∃ m : ℕ, (418 + 2 ^ m).Prime :=
  by omega
private theorem exists_419 (hm : 419 % 4 = 1) : ∃ m : ℕ, (419 + 2 ^ m).Prime :=
  by omega
private theorem exists_420 (hm : 420 % 4 = 1) : ∃ m : ℕ, (420 + 2 ^ m).Prime :=
  by omega
private theorem exists_421 (hm : 421 % 4 = 1) : ∃ m : ℕ, (421 + 2 ^ m).Prime :=
  ⟨8, (by norm_num)⟩
private theorem exists_422 (hm : 422 % 4 = 1) : ∃ m : ℕ, (422 + 2 ^ m).Prime :=
  by omega
private theorem exists_423 (hm : 423 % 4 = 1) : ∃ m : ℕ, (423 + 2 ^ m).Prime :=
  by omega
private theorem exists_424 (hm : 424 % 4 = 1) : ∃ m : ℕ, (424 + 2 ^ m).Prime :=
  by omega
private theorem exists_425 (hm : 425 % 4 = 1) : ∃ m : ℕ, (425 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_426 (hm : 426 % 4 = 1) : ∃ m : ℕ, (426 + 2 ^ m).Prime :=
  by omega
private theorem exists_427 (hm : 427 % 4 = 1) : ∃ m : ℕ, (427 + 2 ^ m).Prime :=
  by omega
private theorem exists_428 (hm : 428 % 4 = 1) : ∃ m : ℕ, (428 + 2 ^ m).Prime :=
  by omega
private theorem exists_429 (hm : 429 % 4 = 1) : ∃ m : ℕ, (429 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_430 (hm : 430 % 4 = 1) : ∃ m : ℕ, (430 + 2 ^ m).Prime :=
  by omega
private theorem exists_431 (hm : 431 % 4 = 1) : ∃ m : ℕ, (431 + 2 ^ m).Prime :=
  by omega
private theorem exists_432 (hm : 432 % 4 = 1) : ∃ m : ℕ, (432 + 2 ^ m).Prime :=
  by omega
private theorem exists_433 (hm : 433 % 4 = 1) : ∃ m : ℕ, (433 + 2 ^ m).Prime :=
  ⟨4, (by norm_num)⟩
private theorem exists_434 (hm : 434 % 4 = 1) : ∃ m : ℕ, (434 + 2 ^ m).Prime :=
  by omega
private theorem exists_435 (hm : 435 % 4 = 1) : ∃ m : ℕ, (435 + 2 ^ m).Prime :=
  by omega
private theorem exists_436 (hm : 436 % 4 = 1) : ∃ m : ℕ, (436 + 2 ^ m).Prime :=
  by omega
private theorem exists_437 (hm : 437 % 4 = 1) : ∃ m : ℕ, (437 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_438 (hm : 438 % 4 = 1) : ∃ m : ℕ, (438 + 2 ^ m).Prime :=
  by omega
private theorem exists_439 (hm : 439 % 4 = 1) : ∃ m : ℕ, (439 + 2 ^ m).Prime :=
  by omega
private theorem exists_440 (hm : 440 % 4 = 1) : ∃ m : ℕ, (440 + 2 ^ m).Prime :=
  by omega
private theorem exists_441 (hm : 441 % 4 = 1) : ∃ m : ℕ, (441 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_442 (hm : 442 % 4 = 1) : ∃ m : ℕ, (442 + 2 ^ m).Prime :=
  by omega
private theorem exists_443 (hm : 443 % 4 = 1) : ∃ m : ℕ, (443 + 2 ^ m).Prime :=
  by omega
private theorem exists_444 (hm : 444 % 4 = 1) : ∃ m : ℕ, (444 + 2 ^ m).Prime :=
  by omega
private theorem exists_445 (hm : 445 % 4 = 1) : ∃ m : ℕ, (445 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_446 (hm : 446 % 4 = 1) : ∃ m : ℕ, (446 + 2 ^ m).Prime :=
  by omega
private theorem exists_447 (hm : 447 % 4 = 1) : ∃ m : ℕ, (447 + 2 ^ m).Prime :=
  by omega
private theorem exists_448 (hm : 448 % 4 = 1) : ∃ m : ℕ, (448 + 2 ^ m).Prime :=
  by omega
private theorem exists_449 (hm : 449 % 4 = 1) : ∃ m : ℕ, (449 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_450 (hm : 450 % 4 = 1) : ∃ m : ℕ, (450 + 2 ^ m).Prime :=
  by omega
private theorem exists_451 (hm : 451 % 4 = 1) : ∃ m : ℕ, (451 + 2 ^ m).Prime :=
  by omega
private theorem exists_452 (hm : 452 % 4 = 1) : ∃ m : ℕ, (452 + 2 ^ m).Prime :=
  by omega
private theorem exists_453 (hm : 453 % 4 = 1) : ∃ m : ℕ, (453 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_454 (hm : 454 % 4 = 1) : ∃ m : ℕ, (454 + 2 ^ m).Prime :=
  by omega
private theorem exists_455 (hm : 455 % 4 = 1) : ∃ m : ℕ, (455 + 2 ^ m).Prime :=
  by omega
private theorem exists_456 (hm : 456 % 4 = 1) : ∃ m : ℕ, (456 + 2 ^ m).Prime :=
  by omega
private theorem exists_457 (hm : 457 % 4 = 1) : ∃ m : ℕ, (457 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_458 (hm : 458 % 4 = 1) : ∃ m : ℕ, (458 + 2 ^ m).Prime :=
  by omega
private theorem exists_459 (hm : 459 % 4 = 1) : ∃ m : ℕ, (459 + 2 ^ m).Prime :=
  by omega
private theorem exists_460 (hm : 460 % 4 = 1) : ∃ m : ℕ, (460 + 2 ^ m).Prime :=
  by omega
private theorem exists_461 (hm : 461 % 4 = 1) : ∃ m : ℕ, (461 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_462 (hm : 462 % 4 = 1) : ∃ m : ℕ, (462 + 2 ^ m).Prime :=
  by omega
private theorem exists_463 (hm : 463 % 4 = 1) : ∃ m : ℕ, (463 + 2 ^ m).Prime :=
  by omega
private theorem exists_464 (hm : 464 % 4 = 1) : ∃ m : ℕ, (464 + 2 ^ m).Prime :=
  by omega
private theorem exists_465 (hm : 465 % 4 = 1) : ∃ m : ℕ, (465 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_466 (hm : 466 % 4 = 1) : ∃ m : ℕ, (466 + 2 ^ m).Prime :=
  by omega
private theorem exists_467 (hm : 467 % 4 = 1) : ∃ m : ℕ, (467 + 2 ^ m).Prime :=
  by omega
private theorem exists_468 (hm : 468 % 4 = 1) : ∃ m : ℕ, (468 + 2 ^ m).Prime :=
  by omega
private theorem exists_469 (hm : 469 % 4 = 1) : ∃ m : ℕ, (469 + 2 ^ m).Prime :=
  ⟨10, (by norm_num)⟩
private theorem exists_470 (hm : 470 % 4 = 1) : ∃ m : ℕ, (470 + 2 ^ m).Prime :=
  by omega
private theorem exists_471 (hm : 471 % 4 = 1) : ∃ m : ℕ, (471 + 2 ^ m).Prime :=
  by omega
private theorem exists_472 (hm : 472 % 4 = 1) : ∃ m : ℕ, (472 + 2 ^ m).Prime :=
  by omega
private theorem exists_473 (hm : 473 % 4 = 1) : ∃ m : ℕ, (473 + 2 ^ m).Prime :=
  ⟨7, (by norm_num)⟩
private theorem exists_474 (hm : 474 % 4 = 1) : ∃ m : ℕ, (474 + 2 ^ m).Prime :=
  by omega
private theorem exists_475 (hm : 475 % 4 = 1) : ∃ m : ℕ, (475 + 2 ^ m).Prime :=
  by omega
private theorem exists_476 (hm : 476 % 4 = 1) : ∃ m : ℕ, (476 + 2 ^ m).Prime :=
  by omega
private theorem exists_477 (hm : 477 % 4 = 1) : ∃ m : ℕ, (477 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_478 (hm : 478 % 4 = 1) : ∃ m : ℕ, (478 + 2 ^ m).Prime :=
  by omega
private theorem exists_479 (hm : 479 % 4 = 1) : ∃ m : ℕ, (479 + 2 ^ m).Prime :=
  by omega
private theorem exists_480 (hm : 480 % 4 = 1) : ∃ m : ℕ, (480 + 2 ^ m).Prime :=
  by omega
private theorem exists_481 (hm : 481 % 4 = 1) : ∃ m : ℕ, (481 + 2 ^ m).Prime :=
  ⟨20, (lucas_prime 1049057 3 [2, 2, 2, 2, 2, 32783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_482 (hm : 482 % 4 = 1) : ∃ m : ℕ, (482 + 2 ^ m).Prime :=
  by omega
private theorem exists_483 (hm : 483 % 4 = 1) : ∃ m : ℕ, (483 + 2 ^ m).Prime :=
  by omega
private theorem exists_484 (hm : 484 % 4 = 1) : ∃ m : ℕ, (484 + 2 ^ m).Prime :=
  by omega
private theorem exists_485 (hm : 485 % 4 = 1) : ∃ m : ℕ, (485 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_486 (hm : 486 % 4 = 1) : ∃ m : ℕ, (486 + 2 ^ m).Prime :=
  by omega
private theorem exists_487 (hm : 487 % 4 = 1) : ∃ m : ℕ, (487 + 2 ^ m).Prime :=
  by omega
private theorem exists_488 (hm : 488 % 4 = 1) : ∃ m : ℕ, (488 + 2 ^ m).Prime :=
  by omega
private theorem exists_489 (hm : 489 % 4 = 1) : ∃ m : ℕ, (489 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_490 (hm : 490 % 4 = 1) : ∃ m : ℕ, (490 + 2 ^ m).Prime :=
  by omega
private theorem exists_491 (hm : 491 % 4 = 1) : ∃ m : ℕ, (491 + 2 ^ m).Prime :=
  by omega
private theorem exists_492 (hm : 492 % 4 = 1) : ∃ m : ℕ, (492 + 2 ^ m).Prime :=
  by omega
private theorem exists_493 (hm : 493 % 4 = 1) : ∃ m : ℕ, (493 + 2 ^ m).Prime :=
  ⟨4, (by norm_num)⟩
private theorem exists_494 (hm : 494 % 4 = 1) : ∃ m : ℕ, (494 + 2 ^ m).Prime :=
  by omega
private theorem exists_495 (hm : 495 % 4 = 1) : ∃ m : ℕ, (495 + 2 ^ m).Prime :=
  by omega
private theorem exists_496 (hm : 496 % 4 = 1) : ∃ m : ℕ, (496 + 2 ^ m).Prime :=
  by omega
private theorem exists_497 (hm : 497 % 4 = 1) : ∃ m : ℕ, (497 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_498 (hm : 498 % 4 = 1) : ∃ m : ℕ, (498 + 2 ^ m).Prime :=
  by omega
private theorem exists_499 (hm : 499 % 4 = 1) : ∃ m : ℕ, (499 + 2 ^ m).Prime :=
  by omega
private theorem exists_500 (hm : 500 % 4 = 1) : ∃ m : ℕ, (500 + 2 ^ m).Prime :=
  by omega
private theorem exists_501 (hm : 501 % 4 = 1) : ∃ m : ℕ, (501 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_502 (hm : 502 % 4 = 1) : ∃ m : ℕ, (502 + 2 ^ m).Prime :=
  by omega
private theorem exists_503 (hm : 503 % 4 = 1) : ∃ m : ℕ, (503 + 2 ^ m).Prime :=
  by omega
private theorem exists_504 (hm : 504 % 4 = 1) : ∃ m : ℕ, (504 + 2 ^ m).Prime :=
  by omega
private theorem exists_505 (hm : 505 % 4 = 1) : ∃ m : ℕ, (505 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_506 (hm : 506 % 4 = 1) : ∃ m : ℕ, (506 + 2 ^ m).Prime :=
  by omega
private theorem exists_507 (hm : 507 % 4 = 1) : ∃ m : ℕ, (507 + 2 ^ m).Prime :=
  by omega
private theorem exists_508 (hm : 508 % 4 = 1) : ∃ m : ℕ, (508 + 2 ^ m).Prime :=
  by omega
private theorem exists_509 (hm : 509 % 4 = 1) : ∃ m : ℕ, (509 + 2 ^ m).Prime :=
  ⟨5, (by norm_num)⟩
private theorem exists_510 (hm : 510 % 4 = 1) : ∃ m : ℕ, (510 + 2 ^ m).Prime :=
  by omega
private theorem exists_511 (hm : 511 % 4 = 1) : ∃ m : ℕ, (511 + 2 ^ m).Prime :=
  by omega
private theorem exists_512 (hm : 512 % 4 = 1) : ∃ m : ℕ, (512 + 2 ^ m).Prime :=
  by omega
private theorem exists_513 (hm : 513 % 4 = 1) : ∃ m : ℕ, (513 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_514 (hm : 514 % 4 = 1) : ∃ m : ℕ, (514 + 2 ^ m).Prime :=
  by omega
private theorem exists_515 (hm : 515 % 4 = 1) : ∃ m : ℕ, (515 + 2 ^ m).Prime :=
  by omega
private theorem exists_516 (hm : 516 % 4 = 1) : ∃ m : ℕ, (516 + 2 ^ m).Prime :=
  by omega
private theorem exists_517 (hm : 517 % 4 = 1) : ∃ m : ℕ, (517 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_518 (hm : 518 % 4 = 1) : ∃ m : ℕ, (518 + 2 ^ m).Prime :=
  by omega
private theorem exists_519 (hm : 519 % 4 = 1) : ∃ m : ℕ, (519 + 2 ^ m).Prime :=
  by omega
private theorem exists_520 (hm : 520 % 4 = 1) : ∃ m : ℕ, (520 + 2 ^ m).Prime :=
  by omega
private theorem exists_521 (hm : 521 % 4 = 1) : ∃ m : ℕ, (521 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_522 (hm : 522 % 4 = 1) : ∃ m : ℕ, (522 + 2 ^ m).Prime :=
  by omega
private theorem exists_523 (hm : 523 % 4 = 1) : ∃ m : ℕ, (523 + 2 ^ m).Prime :=
  by omega
private theorem exists_524 (hm : 524 % 4 = 1) : ∃ m : ℕ, (524 + 2 ^ m).Prime :=
  by omega
private theorem exists_525 (hm : 525 % 4 = 1) : ∃ m : ℕ, (525 + 2 ^ m).Prime :=
  ⟨4, (by norm_num)⟩
private theorem exists_526 (hm : 526 % 4 = 1) : ∃ m : ℕ, (526 + 2 ^ m).Prime :=
  by omega
private theorem exists_527 (hm : 527 % 4 = 1) : ∃ m : ℕ, (527 + 2 ^ m).Prime :=
  by omega
private theorem exists_528 (hm : 528 % 4 = 1) : ∃ m : ℕ, (528 + 2 ^ m).Prime :=
  by omega
private theorem exists_529 (hm : 529 % 4 = 1) : ∃ m : ℕ, (529 + 2 ^ m).Prime :=
  ⟨6, (by norm_num)⟩
private theorem exists_530 (hm : 530 % 4 = 1) : ∃ m : ℕ, (530 + 2 ^ m).Prime :=
  by omega
private theorem exists_531 (hm : 531 % 4 = 1) : ∃ m : ℕ, (531 + 2 ^ m).Prime :=
  by omega
private theorem exists_532 (hm : 532 % 4 = 1) : ∃ m : ℕ, (532 + 2 ^ m).Prime :=
  by omega
private theorem exists_533 (hm : 533 % 4 = 1) : ∃ m : ℕ, (533 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_534 (hm : 534 % 4 = 1) : ∃ m : ℕ, (534 + 2 ^ m).Prime :=
  by omega
private theorem exists_535 (hm : 535 % 4 = 1) : ∃ m : ℕ, (535 + 2 ^ m).Prime :=
  by omega
private theorem exists_536 (hm : 536 % 4 = 1) : ∃ m : ℕ, (536 + 2 ^ m).Prime :=
  by omega
private theorem exists_537 (hm : 537 % 4 = 1) : ∃ m : ℕ, (537 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_538 (hm : 538 % 4 = 1) : ∃ m : ℕ, (538 + 2 ^ m).Prime :=
  by omega
private theorem exists_539 (hm : 539 % 4 = 1) : ∃ m : ℕ, (539 + 2 ^ m).Prime :=
  by omega
private theorem exists_540 (hm : 540 % 4 = 1) : ∃ m : ℕ, (540 + 2 ^ m).Prime :=
  by omega
private theorem exists_541 (hm : 541 % 4 = 1) : ∃ m : ℕ, (541 + 2 ^ m).Prime :=
  ⟨4, (by norm_num)⟩
private theorem exists_542 (hm : 542 % 4 = 1) : ∃ m : ℕ, (542 + 2 ^ m).Prime :=
  by omega
private theorem exists_543 (hm : 543 % 4 = 1) : ∃ m : ℕ, (543 + 2 ^ m).Prime :=
  by omega
private theorem exists_544 (hm : 544 % 4 = 1) : ∃ m : ℕ, (544 + 2 ^ m).Prime :=
  by omega
private theorem exists_545 (hm : 545 % 4 = 1) : ∃ m : ℕ, (545 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_546 (hm : 546 % 4 = 1) : ∃ m : ℕ, (546 + 2 ^ m).Prime :=
  by omega
private theorem exists_547 (hm : 547 % 4 = 1) : ∃ m : ℕ, (547 + 2 ^ m).Prime :=
  by omega
private theorem exists_548 (hm : 548 % 4 = 1) : ∃ m : ℕ, (548 + 2 ^ m).Prime :=
  by omega
private theorem exists_549 (hm : 549 % 4 = 1) : ∃ m : ℕ, (549 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_550 (hm : 550 % 4 = 1) : ∃ m : ℕ, (550 + 2 ^ m).Prime :=
  by omega
private theorem exists_551 (hm : 551 % 4 = 1) : ∃ m : ℕ, (551 + 2 ^ m).Prime :=
  by omega
private theorem exists_552 (hm : 552 % 4 = 1) : ∃ m : ℕ, (552 + 2 ^ m).Prime :=
  by omega
private theorem exists_553 (hm : 553 % 4 = 1) : ∃ m : ℕ, (553 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_554 (hm : 554 % 4 = 1) : ∃ m : ℕ, (554 + 2 ^ m).Prime :=
  by omega
private theorem exists_555 (hm : 555 % 4 = 1) : ∃ m : ℕ, (555 + 2 ^ m).Prime :=
  by omega
private theorem exists_556 (hm : 556 % 4 = 1) : ∃ m : ℕ, (556 + 2 ^ m).Prime :=
  by omega
private theorem exists_557 (hm : 557 % 4 = 1) : ∃ m : ℕ, (557 + 2 ^ m).Prime :=
  ⟨9, (by norm_num)⟩
private theorem exists_558 (hm : 558 % 4 = 1) : ∃ m : ℕ, (558 + 2 ^ m).Prime :=
  by omega
private theorem exists_559 (hm : 559 % 4 = 1) : ∃ m : ℕ, (559 + 2 ^ m).Prime :=
  by omega
private theorem exists_560 (hm : 560 % 4 = 1) : ∃ m : ℕ, (560 + 2 ^ m).Prime :=
  by omega
private theorem exists_561 (hm : 561 % 4 = 1) : ∃ m : ℕ, (561 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_562 (hm : 562 % 4 = 1) : ∃ m : ℕ, (562 + 2 ^ m).Prime :=
  by omega
private theorem exists_563 (hm : 563 % 4 = 1) : ∃ m : ℕ, (563 + 2 ^ m).Prime :=
  by omega
private theorem exists_564 (hm : 564 % 4 = 1) : ∃ m : ℕ, (564 + 2 ^ m).Prime :=
  by omega
private theorem exists_565 (hm : 565 % 4 = 1) : ∃ m : ℕ, (565 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_566 (hm : 566 % 4 = 1) : ∃ m : ℕ, (566 + 2 ^ m).Prime :=
  by omega
private theorem exists_567 (hm : 567 % 4 = 1) : ∃ m : ℕ, (567 + 2 ^ m).Prime :=
  by omega
private theorem exists_568 (hm : 568 % 4 = 1) : ∃ m : ℕ, (568 + 2 ^ m).Prime :=
  by omega
private theorem exists_569 (hm : 569 % 4 = 1) : ∃ m : ℕ, (569 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_570 (hm : 570 % 4 = 1) : ∃ m : ℕ, (570 + 2 ^ m).Prime :=
  by omega
private theorem exists_571 (hm : 571 % 4 = 1) : ∃ m : ℕ, (571 + 2 ^ m).Prime :=
  by omega
private theorem exists_572 (hm : 572 % 4 = 1) : ∃ m : ℕ, (572 + 2 ^ m).Prime :=
  by omega
private theorem exists_573 (hm : 573 % 4 = 1) : ∃ m : ℕ, (573 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_574 (hm : 574 % 4 = 1) : ∃ m : ℕ, (574 + 2 ^ m).Prime :=
  by omega
private theorem exists_575 (hm : 575 % 4 = 1) : ∃ m : ℕ, (575 + 2 ^ m).Prime :=
  by omega
private theorem exists_576 (hm : 576 % 4 = 1) : ∃ m : ℕ, (576 + 2 ^ m).Prime :=
  by omega
private theorem exists_577 (hm : 577 % 4 = 1) : ∃ m : ℕ, (577 + 2 ^ m).Prime :=
  ⟨4, (by norm_num)⟩
private theorem exists_578 (hm : 578 % 4 = 1) : ∃ m : ℕ, (578 + 2 ^ m).Prime :=
  by omega
private theorem exists_579 (hm : 579 % 4 = 1) : ∃ m : ℕ, (579 + 2 ^ m).Prime :=
  by omega
private theorem exists_580 (hm : 580 % 4 = 1) : ∃ m : ℕ, (580 + 2 ^ m).Prime :=
  by omega
private theorem exists_581 (hm : 581 % 4 = 1) : ∃ m : ℕ, (581 + 2 ^ m).Prime :=
  ⟨5, (by norm_num)⟩
private theorem exists_582 (hm : 582 % 4 = 1) : ∃ m : ℕ, (582 + 2 ^ m).Prime :=
  by omega
private theorem exists_583 (hm : 583 % 4 = 1) : ∃ m : ℕ, (583 + 2 ^ m).Prime :=
  by omega
private theorem exists_584 (hm : 584 % 4 = 1) : ∃ m : ℕ, (584 + 2 ^ m).Prime :=
  by omega
private theorem exists_585 (hm : 585 % 4 = 1) : ∃ m : ℕ, (585 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_586 (hm : 586 % 4 = 1) : ∃ m : ℕ, (586 + 2 ^ m).Prime :=
  by omega
private theorem exists_587 (hm : 587 % 4 = 1) : ∃ m : ℕ, (587 + 2 ^ m).Prime :=
  by omega
private theorem exists_588 (hm : 588 % 4 = 1) : ∃ m : ℕ, (588 + 2 ^ m).Prime :=
  by omega
private theorem exists_589 (hm : 589 % 4 = 1) : ∃ m : ℕ, (589 + 2 ^ m).Prime :=
  ⟨2, (by norm_num)⟩
private theorem exists_590 (hm : 590 % 4 = 1) : ∃ m : ℕ, (590 + 2 ^ m).Prime :=
  by omega
private theorem exists_591 (hm : 591 % 4 = 1) : ∃ m : ℕ, (591 + 2 ^ m).Prime :=
  by omega
private theorem exists_592 (hm : 592 % 4 = 1) : ∃ m : ℕ, (592 + 2 ^ m).Prime :=
  by omega
private theorem exists_593 (hm : 593 % 4 = 1) : ∃ m : ℕ, (593 + 2 ^ m).Prime :=
  ⟨3, (by norm_num)⟩
private theorem exists_594 (hm : 594 % 4 = 1) : ∃ m : ℕ, (594 + 2 ^ m).Prime :=
  by omega
private theorem exists_595 (hm : 595 % 4 = 1) : ∃ m : ℕ, (595 + 2 ^ m).Prime :=
  by omega
private theorem exists_596 (hm : 596 % 4 = 1) : ∃ m : ℕ, (596 + 2 ^ m).Prime :=
  by omega
private theorem exists_597 (hm : 597 % 4 = 1) : ∃ m : ℕ, (597 + 2 ^ m).Prime :=
  ⟨1, (by norm_num)⟩
private theorem exists_598 (hm : 598 % 4 = 1) : ∃ m : ℕ, (598 + 2 ^ m).Prime :=
  by omega
private theorem exists_599 (hm : 599 % 4 = 1) : ∃ m : ℕ, (599 + 2 ^ m).Prime :=
  by omega
private theorem exists_600 (hm : 600 % 4 = 1) : ∃ m : ℕ, (600 + 2 ^ m).Prime :=
  by omega

private theorem block_401_425 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 425) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (k : ℕ) (hlo : 426 ≤ k) (hhi : k ≤ 450) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
private theorem block_451_475 (k : ℕ) (hlo : 451 ≤ k) (hhi : k ≤ 475) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (k : ℕ) (hlo : 476 ≤ k) (hhi : k ≤ 500) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
private theorem block_501_525 (k : ℕ) (hlo : 501 ≤ k) (hhi : k ≤ 525) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (k : ℕ) (hlo : 526 ≤ k) (hhi : k ≤ 550) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (k : ℕ) (hlo : 551 ≤ k) (hhi : k ≤ 575) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (k : ℕ) (hlo : 576 ≤ k) (hhi : k ≤ 600) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  interval_cases k
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0

private theorem of_range (k : ℕ) (hlo : 401 ≤ k) (hN : k ≤ 600) (h0 : k % 4 = 1) (h1 : k < 30000) :
    ∃ m : ℕ, (k + 2 ^ m).Prime := by
  rcases Nat.lt_or_ge k 426 with h426 | h426
  · exact block_401_425 k hlo (Nat.lt_succ_iff.mp h426) h0 h1
  rcases Nat.lt_or_ge k 451 with h451 | h451
  · exact block_426_450 k h426 (Nat.lt_succ_iff.mp h451) h0 h1
  rcases Nat.lt_or_ge k 476 with h476 | h476
  · exact block_451_475 k h451 (Nat.lt_succ_iff.mp h476) h0 h1
  rcases Nat.lt_or_ge k 501 with h501 | h501
  · exact block_476_500 k h476 (Nat.lt_succ_iff.mp h501) h0 h1
  rcases Nat.lt_or_ge k 526 with h526 | h526
  · exact block_501_525 k h501 (Nat.lt_succ_iff.mp h526) h0 h1
  rcases Nat.lt_or_ge k 551 with h551 | h551
  · exact block_526_550 k h526 (Nat.lt_succ_iff.mp h551) h0 h1
  rcases Nat.lt_or_ge k 576 with h576 | h576
  · exact block_551_575 k h551 (Nat.lt_succ_iff.mp h576) h0 h1
  exact block_576_600 k h576 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 400 < k → k ≤ 600 → k % 4 = 1 → k < 30000 → ∃ m : ℕ, (k + 2 ^ m).Prime

def H2 : Prop := ∀ k : ℕ, 600 < k → k % 4 = 1 → k < 30000 → ∃ m : ℕ, (k + 2 ^ m).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 401 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a033919_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 k a0 hlo a1
  by_cases hle : k ≤ 600
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a033919_R1_H1_R2_H1_R1_H2_R1
