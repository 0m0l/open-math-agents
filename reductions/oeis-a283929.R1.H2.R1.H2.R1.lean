import OMAReductions.R_oeis_a283929_R1_H2_R1
import Mathlib

/-
  Every n with 450 < n ≤ 600: n = t + pq with t a twin prime member and primes p < q.
  The leftover is every n > 600.
-/

namespace OMA.R_oeis_a283929_R1_H2_R1_H2_R1

private theorem exists_451 : (30 < 451 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 451) :=
  fun _ => ⟨197, 2, 127, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : (30 < 452 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 452) :=
  fun _ => ⟨431, 3, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : (30 < 453 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 453) :=
  fun _ => ⟨431, 2, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : (30 < 454 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 454) :=
  fun _ => ⟨433, 3, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : (30 < 455 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 455) :=
  fun _ => ⟨433, 2, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : (30 < 456 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 456) :=
  fun _ => ⟨3, 3, 151, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : (30 < 457 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 457) :=
  fun _ => ⟨431, 2, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : (30 < 458 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 458) :=
  fun _ => ⟨419, 3, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : (30 < 459 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 459) :=
  fun _ => ⟨433, 2, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : (30 < 460 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 460) :=
  fun _ => ⟨421, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : (30 < 461 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 461) :=
  fun _ => ⟨283, 2, 89, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : (30 < 462 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 462) :=
  fun _ => ⟨347, 5, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : (30 < 463 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 463) :=
  fun _ => ⟨269, 2, 97, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : (30 < 464 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 464) :=
  fun _ => ⟨431, 3, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : (30 < 465 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 465) :=
  fun _ => ⟨431, 2, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : (30 < 466 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 466) :=
  fun _ => ⟨433, 3, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : (30 < 467 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 467) :=
  fun _ => ⟨461, 2, 3, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : (30 < 468 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 468) :=
  fun _ => ⟨433, 5, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : (30 < 469 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 469) :=
  fun _ => ⟨463, 2, 3, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : (30 < 470 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 470) :=
  fun _ => ⟨431, 3, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : (30 < 471 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 471) :=
  fun _ => ⟨461, 2, 5, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : (30 < 472 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 472) :=
  fun _ => ⟨433, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : (30 < 473 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 473) :=
  fun _ => ⟨463, 2, 5, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : (30 < 474 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 474) :=
  fun _ => ⟨3, 3, 157, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : (30 < 475 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 475) :=
  fun _ => ⟨461, 2, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : (30 < 476 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 476) :=
  fun _ => ⟨461, 3, 5, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : (30 < 477 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 477) :=
  fun _ => ⟨463, 2, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : (30 < 478 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 478) :=
  fun _ => ⟨463, 3, 5, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : (30 < 479 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 479) :=
  fun _ => ⟨433, 2, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : (30 < 480 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 480) :=
  fun _ => ⟨347, 7, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : (30 < 481 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 481) :=
  fun _ => ⟨419, 2, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : (30 < 482 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 482) :=
  fun _ => ⟨461, 3, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : (30 < 483 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 483) :=
  fun _ => ⟨461, 2, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : (30 < 484 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 484) :=
  fun _ => ⟨463, 3, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : (30 < 485 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 485) :=
  fun _ => ⟨463, 2, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : (30 < 486 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 486) :=
  fun _ => ⟨431, 5, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : (30 < 487 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 487) :=
  fun _ => ⟨461, 2, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : (30 < 488 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 488) :=
  fun _ => ⟨431, 3, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : (30 < 489 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 489) :=
  fun _ => ⟨463, 2, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : (30 < 490 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 490) :=
  fun _ => ⟨433, 3, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : (30 < 491 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 491) :=
  fun _ => ⟨433, 2, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : (30 < 492 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 492) :=
  fun _ => ⟨3, 3, 163, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : (30 < 493 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 493) :=
  fun _ => ⟨431, 2, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : (30 < 494 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 494) :=
  fun _ => ⟨461, 3, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : (30 < 495 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 495) :=
  fun _ => ⟨461, 2, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : (30 < 496 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 496) :=
  fun _ => ⟨463, 3, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : (30 < 497 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 497) :=
  fun _ => ⟨463, 2, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : (30 < 498 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 498) :=
  fun _ => ⟨463, 5, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : (30 < 499 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 499) :=
  fun _ => ⟨461, 2, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : (30 < 500 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 500) :=
  fun _ => ⟨461, 3, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : (30 < 501 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 501) :=
  fun _ => ⟨463, 2, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : (30 < 502 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 502) :=
  fun _ => ⟨463, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : (30 < 503 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 503) :=
  fun _ => ⟨421, 2, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : (30 < 504 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 504) :=
  fun _ => ⟨3, 3, 167, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : (30 < 505 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 505) :=
  fun _ => ⟨431, 2, 37, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : (30 < 506 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 506) :=
  fun _ => ⟨419, 3, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : (30 < 507 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 507) :=
  fun _ => ⟨461, 2, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : (30 < 508 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 508) :=
  fun _ => ⟨421, 3, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : (30 < 509 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 509) :=
  fun _ => ⟨463, 2, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : (30 < 510 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 510) :=
  fun _ => ⟨5, 5, 101, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : (30 < 511 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 511) :=
  fun _ => ⟨197, 2, 157, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : (30 < 512 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 512) :=
  fun _ => ⟨461, 3, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : (30 < 513 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 513) :=
  fun _ => ⟨431, 2, 41, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : (30 < 514 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 514) :=
  fun _ => ⟨463, 3, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : (30 < 515 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 515) :=
  fun _ => ⟨433, 2, 41, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : (30 < 516 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 516) :=
  fun _ => ⟨461, 5, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : (30 < 517 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 517) :=
  fun _ => ⟨431, 2, 43, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : (30 < 518 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 518) :=
  fun _ => ⟨461, 3, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : (30 < 519 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 519) :=
  fun _ => ⟨461, 2, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : (30 < 520 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 520) :=
  fun _ => ⟨463, 3, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : (30 < 521 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 521) :=
  fun _ => ⟨463, 2, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : (30 < 522 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 522) :=
  fun _ => ⟨3, 3, 173, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : (30 < 523 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 523) :=
  fun _ => ⟨461, 2, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : (30 < 524 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 524) :=
  fun _ => ⟨431, 3, 31, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : (30 < 525 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 525) :=
  fun _ => ⟨463, 2, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : (30 < 526 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 526) :=
  fun _ => ⟨433, 3, 31, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : (30 < 527 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 527) :=
  fun _ => ⟨521, 2, 3, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : (30 < 528 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 528) :=
  fun _ => ⟨463, 5, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : (30 < 529 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 529) :=
  fun _ => ⟨523, 2, 3, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : (30 < 530 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 530) :=
  fun _ => ⟨461, 3, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : (30 < 531 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 531) :=
  fun _ => ⟨521, 2, 5, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : (30 < 532 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 532) :=
  fun _ => ⟨463, 3, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : (30 < 533 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 533) :=
  fun _ => ⟨523, 2, 5, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : (30 < 534 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 534) :=
  fun _ => ⟨419, 5, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : (30 < 535 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 535) :=
  fun _ => ⟨521, 2, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : (30 < 536 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 536) :=
  fun _ => ⟨521, 3, 5, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : (30 < 537 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 537) :=
  fun _ => ⟨523, 2, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : (30 < 538 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 538) :=
  fun _ => ⟨523, 3, 5, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : (30 < 539 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 539) :=
  fun _ => ⟨433, 2, 53, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : (30 < 540 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 540) :=
  fun _ => ⟨3, 3, 179, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : (30 < 541 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 541) :=
  fun _ => ⟨419, 2, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : (30 < 542 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 542) :=
  fun _ => ⟨521, 3, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : (30 < 543 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 543) :=
  fun _ => ⟨521, 2, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : (30 < 544 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 544) :=
  fun _ => ⟨523, 3, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : (30 < 545 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 545) :=
  fun _ => ⟨523, 2, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : (30 < 546 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 546) :=
  fun _ => ⟨3, 3, 181, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : (30 < 547 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 547) :=
  fun _ => ⟨521, 2, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : (30 < 548 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 548) :=
  fun _ => ⟨461, 3, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : (30 < 549 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 549) :=
  fun _ => ⟨523, 2, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : (30 < 550 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 550) :=
  fun _ => ⟨463, 3, 29, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : (30 < 551 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 551) :=
  fun _ => ⟨433, 2, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : (30 < 552 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 552) :=
  fun _ => ⟨347, 5, 41, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : (30 < 553 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 553) :=
  fun _ => ⟨431, 2, 61, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : (30 < 554 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 554) :=
  fun _ => ⟨521, 3, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : (30 < 555 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 555) :=
  fun _ => ⟨521, 2, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : (30 < 556 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 556) :=
  fun _ => ⟨523, 3, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : (30 < 557 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 557) :=
  fun _ => ⟨523, 2, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : (30 < 558 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 558) :=
  fun _ => ⟨523, 5, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : (30 < 559 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 559) :=
  fun _ => ⟨521, 2, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : (30 < 560 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 560) :=
  fun _ => ⟨521, 3, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : (30 < 561 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 561) :=
  fun _ => ⟨523, 2, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : (30 < 562 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 562) :=
  fun _ => ⟨523, 3, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : (30 < 563 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 563) :=
  fun _ => ⟨421, 2, 71, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : (30 < 564 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 564) :=
  fun _ => ⟨419, 5, 29, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : (30 < 565 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 565) :=
  fun _ => ⟨431, 2, 67, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : (30 < 566 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 566) :=
  fun _ => ⟨347, 3, 73, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : (30 < 567 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 567) :=
  fun _ => ⟨521, 2, 23, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : (30 < 568 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 568) :=
  fun _ => ⟨349, 3, 73, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : (30 < 569 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 569) :=
  fun _ => ⟨523, 2, 23, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : (30 < 570 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 570) :=
  fun _ => ⟨5, 5, 113, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : (30 < 571 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 571) :=
  fun _ => ⟨269, 2, 151, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : (30 < 572 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 572) :=
  fun _ => ⟨521, 3, 17, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : (30 < 573 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 573) :=
  fun _ => ⟨431, 2, 71, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : (30 < 574 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 574) :=
  fun _ => ⟨523, 3, 17, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : (30 < 575 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 575) :=
  fun _ => ⟨569, 2, 3, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : (30 < 576 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 576) :=
  fun _ => ⟨3, 3, 191, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : (30 < 577 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 577) :=
  fun _ => ⟨571, 2, 3, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : (30 < 578 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 578) :=
  fun _ => ⟨521, 3, 19, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : (30 < 579 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 579) :=
  fun _ => ⟨569, 2, 5, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : (30 < 580 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 580) :=
  fun _ => ⟨523, 3, 19, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : (30 < 581 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 581) :=
  fun _ => ⟨571, 2, 5, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : (30 < 582 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 582) :=
  fun _ => ⟨3, 3, 193, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : (30 < 583 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 583) :=
  fun _ => ⟨569, 2, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : (30 < 584 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 584) :=
  fun _ => ⟨569, 3, 5, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : (30 < 585 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 585) :=
  fun _ => ⟨571, 2, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : (30 < 586 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 586) :=
  fun _ => ⟨571, 3, 5, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : (30 < 587 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 587) :=
  fun _ => ⟨421, 2, 83, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : (30 < 588 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 588) :=
  fun _ => ⟨523, 5, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : (30 < 589 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 589) :=
  fun _ => ⟨431, 2, 79, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : (30 < 590 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 590) :=
  fun _ => ⟨569, 3, 7, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : (30 < 591 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 591) :=
  fun _ => ⟨569, 2, 11, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : (30 < 592 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 592) :=
  fun _ => ⟨571, 3, 7, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : (30 < 593 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 593) :=
  fun _ => ⟨571, 2, 11, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : (30 < 594 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 594) :=
  fun _ => ⟨3, 3, 197, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : (30 < 595 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 595) :=
  fun _ => ⟨569, 2, 13, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : (30 < 596 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 596) :=
  fun _ => ⟨419, 3, 59, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : (30 < 597 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 597) :=
  fun _ => ⟨571, 2, 13, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : (30 < 598 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 598) :=
  fun _ => ⟨421, 3, 59, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : (30 < 599 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 599) :=
  fun _ => ⟨433, 2, 83, by norm_num, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : (30 < 600 → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = 600) :=
  fun _ => ⟨3, 3, 199, by norm_num, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
    (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n) := by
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
  ∀ n : ℕ, 450 < n → n ≤ 600 → (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a283929_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a283929_R1_H2_R1_H2_R1
