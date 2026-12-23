import OMAReductions.R_oeis_a254690_R1_H2_R1
import Mathlib

/-
  Every n with 450 < n ≤ 600: 2n = p₁ + p₂ with primes p₁ < p₂ and a sexy prime pair r, r + 6 with r < p₂ - p₁ < r + 6.
  The leftover is every n > 600.
-/

namespace OMA.R_oeis_a254690_R1_H2_R1_H2_R1

private theorem exists_451 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 451 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨73, 829, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 452 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 881, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 453 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 883, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 454 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨151, 757, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 455 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨89, 821, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 456 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 883, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 457 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨163, 751, 587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 458 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 887, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 459 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 887, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 460 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨151, 769, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 461 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨83, 839, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 462 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨97, 827, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 463 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨97, 829, 727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 464 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨167, 761, 593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 465 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 907, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 466 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨163, 769, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 467 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨53, 881, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 468 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 907, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 469 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨181, 757, 571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 470 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 911, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 471 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 911, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 472 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨61, 883, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 473 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨59, 887, 823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 474 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨61, 887, 821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 475 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 947, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 476 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 947, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 477 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨47, 907, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 478 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 953, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 479 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 953, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 480 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 953, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 481 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨103, 859, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 482 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨11, 953, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 483 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨107, 859, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 484 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨157, 811, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 485 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨107, 863, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 486 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨43, 929, 881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 487 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨163, 811, 647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 488 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨47, 929, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 489 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨59, 919, 857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 490 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 977, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 491 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 977, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 492 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 967, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 493 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 983, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 494 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 983, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 495 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 983, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 496 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨223, 769, 541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 497 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨11, 983, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 498 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨59, 937, 877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 499 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨211, 787, 571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 500 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 997, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 501 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 997, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 502 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨13, 991, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 503 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 977, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 504 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 991, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 505 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨19, 991, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 506 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨419, 593, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 507 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 997, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 508 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨19, 997, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 509 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨131, 887, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 510 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 997, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 511 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1019, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 512 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1021, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 513 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1021, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 514 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 1021, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 515 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 1013, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 516 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨19, 1013, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 517 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨43, 991, 947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 518 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨89, 947, 853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 519 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 1009, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 520 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 1009, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 521 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1039, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 522 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1039, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 523 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨37, 1009, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 524 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 1031, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 525 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 1033, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 526 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨19, 1033, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 527 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨41, 1013, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 528 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨37, 1019, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 529 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨151, 907, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 530 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨11, 1049, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 531 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨13, 1049, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 532 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨13, 1051, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 533 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨47, 1019, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 534 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨17, 1051, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 535 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨37, 1033, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 536 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1069, 1063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 537 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1069, 1063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 538 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨67, 1009, 941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 539 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨251, 827, 571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 540 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 1049, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 541 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨43, 1039, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 542 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 1061, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 543 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨47, 1039, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 544 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨37, 1051, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 545 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨59, 1031, 971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 546 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 1063, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 547 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1091, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 548 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1093, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 549 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1093, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 550 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1097, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 551 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1097, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 552 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 1097, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 553 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1103, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 554 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1103, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 555 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 1103, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 556 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1109, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 557 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1109, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 558 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 1109, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 559 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨181, 937, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 560 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨11, 1109, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 561 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨13, 1109, 1091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 562 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨73, 1051, 977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 563 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1123, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 564 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1123, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 565 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨13, 1117, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 566 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1129, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 567 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1129, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 568 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 1129, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 569 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨191, 947, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 570 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨11, 1129, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 571 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨19, 1123, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 572 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨53, 1091, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 573 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 1123, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 574 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨271, 877, 601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 575 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨41, 1109, 1063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 576 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 1129, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 577 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 1123, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 578 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨59, 1097, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 579 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 1129, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 580 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 1129, 1097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 581 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨389, 773, 383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 582 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨73, 1091, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 583 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨37, 1129, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 584 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨257, 911, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 585 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨41, 1129, 1087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 586 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨79, 1093, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 587 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨23, 1151, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 588 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨79, 1097, 1013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 589 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨211, 967, 751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 590 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 1151, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 591 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨29, 1153, 1123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 592 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨31, 1153, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 593 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨467, 719, 251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 594 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨97, 1091, 991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 595 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1187, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 596 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1187, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 597 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨43, 1151, 1103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 598 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨3, 1193, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 599 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨5, 1193, 1187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 600 ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 :=
  ⟨7, 1193, 1181, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
  ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → 7 ≤ n → ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a254690_R1_H2_R1.H2 := by
  intro h1 h2 n hl h7
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h h7
  · exact h1 n hl h

end OMA.R_oeis_a254690_R1_H2_R1_H2_R1
