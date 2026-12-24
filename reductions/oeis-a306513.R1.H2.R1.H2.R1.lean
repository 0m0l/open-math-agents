import OMAReductions.R_oeis_a306513_R1_H2_R1
import Mathlib

/-
  Every n with 450 < n ≤ 600 satisfies the leftover claim H2 of oeis-a306513.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 600.
-/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_911 : Nat.Prime 911 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_929 : Nat.Prime 929 := by norm_num
private theorem prime_937 : Nat.Prime 937 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_947 : Nat.Prime 947 := by norm_num
private theorem prime_953 : Nat.Prime 953 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_977 : Nat.Prime 977 := by norm_num
private theorem prime_983 : Nat.Prime 983 := by norm_num
private theorem prime_991 : Nat.Prime 991 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1013 : Nat.Prime 1013 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1031 : Nat.Prime 1031 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1039 : Nat.Prime 1039 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1051 : Nat.Prime 1051 := by norm_num
private theorem prime_1061 : Nat.Prime 1061 := by norm_num
private theorem prime_1063 : Nat.Prime 1063 := by norm_num
private theorem prime_1069 : Nat.Prime 1069 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1091 : Nat.Prime 1091 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1097 : Nat.Prime 1097 := by norm_num
private theorem prime_1103 : Nat.Prime 1103 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
private theorem prime_1123 : Nat.Prime 1123 := by norm_num
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
private theorem prime_1151 : Nat.Prime 1151 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1163 : Nat.Prime 1163 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1181 : Nat.Prime 1181 := by norm_num
private theorem prime_1187 : Nat.Prime 1187 := by norm_num
private theorem prime_1193 : Nat.Prime 1193 := by norm_num

private theorem exists_451 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 451 := by
  refine ⟨17, 887, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_887).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_887]
private theorem exists_452 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 452 := by
  refine ⟨19, 887, by norm_num, by norm_num, (Nat.coprime_primes prime_19 prime_887).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_887]
private theorem exists_453 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 453 := by
  refine ⟨31, 877, by norm_num, by norm_num, (Nat.coprime_primes prime_31 prime_877).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_31, Nat.totient_prime prime_877]
private theorem exists_454 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 454 := by
  refine ⟨3, 907, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_907).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_907]
private theorem exists_455 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 455 := by
  refine ⟨5, 907, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_907).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_907]
private theorem exists_456 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 456 := by
  refine ⟨3, 911, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_911).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_911]
private theorem exists_457 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 457 := by
  refine ⟨5, 911, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_911).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_911]
private theorem exists_458 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 458 := by
  refine ⟨7, 911, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_911).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_911]
private theorem exists_459 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 459 := by
  refine ⟨13, 907, by norm_num, by norm_num, (Nat.coprime_primes prime_13 prime_907).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_907]
private theorem exists_460 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 460 := by
  refine ⟨3, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_919]
private theorem exists_461 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 461 := by
  refine ⟨5, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_919]
private theorem exists_462 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 462 := by
  refine ⟨7, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_919]
private theorem exists_463 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 463 := by
  refine ⟨17, 911, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_911).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_911]
private theorem exists_464 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 464 := by
  refine ⟨11, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_919]
private theorem exists_465 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 465 := by
  refine ⟨3, 929, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_929).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_929]
private theorem exists_466 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 466 := by
  refine ⟨5, 929, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_929).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_929]
private theorem exists_467 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 467 := by
  refine ⟨7, 929, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_929).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_929]
private theorem exists_468 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 468 := by
  refine ⟨19, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_19 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_919]
private theorem exists_469 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 469 := by
  refine ⟨3, 937, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_937).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_937]
private theorem exists_470 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 470 := by
  refine ⟨5, 937, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_937).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_937]
private theorem exists_471 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 471 := by
  refine ⟨3, 941, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_941).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_941]
private theorem exists_472 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 472 := by
  refine ⟨5, 941, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_941).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_941]
private theorem exists_473 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 473 := by
  refine ⟨7, 941, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_941).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_941]
private theorem exists_474 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 474 := by
  refine ⟨3, 947, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_947).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_947]
private theorem exists_475 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 475 := by
  refine ⟨5, 947, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_947).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_947]
private theorem exists_476 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 476 := by
  refine ⟨7, 947, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_947).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_947]
private theorem exists_477 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 477 := by
  refine ⟨3, 953, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_953).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_953]
private theorem exists_478 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 478 := by
  refine ⟨5, 953, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_953).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_953]
private theorem exists_479 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 479 := by
  refine ⟨7, 953, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_953).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_953]
private theorem exists_480 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 480 := by
  refine ⟨43, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_43 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_43, Nat.totient_prime prime_919]
private theorem exists_481 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 481 := by
  refine ⟨11, 953, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_953).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_953]
private theorem exists_482 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 482 := by
  refine ⟨13, 953, by norm_num, by norm_num, (Nat.coprime_primes prime_13 prime_953).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_953]
private theorem exists_483 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 483 := by
  refine ⟨31, 937, by norm_num, by norm_num, (Nat.coprime_primes prime_31 prime_937).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_31, Nat.totient_prime prime_937]
private theorem exists_484 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 484 := by
  refine ⟨3, 967, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_967).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_967]
private theorem exists_485 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 485 := by
  refine ⟨5, 967, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_967).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_967]
private theorem exists_486 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 486 := by
  refine ⟨3, 971, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_971).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_971]
private theorem exists_487 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 487 := by
  refine ⟨5, 971, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_971).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_971]
private theorem exists_488 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 488 := by
  refine ⟨7, 971, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_971).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_971]
private theorem exists_489 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 489 := by
  refine ⟨3, 977, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_977).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_977]
private theorem exists_490 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 490 := by
  refine ⟨5, 977, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_977).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_977]
private theorem exists_491 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 491 := by
  refine ⟨7, 977, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_977).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_977]
private theorem exists_492 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 492 := by
  refine ⟨3, 983, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_983).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_983]
private theorem exists_493 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 493 := by
  refine ⟨5, 983, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_983).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_983]
private theorem exists_494 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 494 := by
  refine ⟨7, 983, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_983).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_983]
private theorem exists_495 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 495 := by
  refine ⟨73, 919, by norm_num, by norm_num, (Nat.coprime_primes prime_73 prime_919).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_73, Nat.totient_prime prime_919]
private theorem exists_496 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 496 := by
  refine ⟨3, 991, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_991).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_991]
private theorem exists_497 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 497 := by
  refine ⟨5, 991, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_991).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_991]
private theorem exists_498 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 498 := by
  refine ⟨7, 991, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_991).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_991]
private theorem exists_499 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 499 := by
  refine ⟨3, 997, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_997).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_997]
private theorem exists_500 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 500 := by
  refine ⟨5, 997, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_997).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_997]
private theorem exists_501 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 501 := by
  refine ⟨7, 997, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_997).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_997]
private theorem exists_502 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 502 := by
  refine ⟨23, 983, by norm_num, by norm_num, (Nat.coprime_primes prime_23 prime_983).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_23, Nat.totient_prime prime_983]
private theorem exists_503 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 503 := by
  refine ⟨11, 997, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_997).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_997]
private theorem exists_504 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 504 := by
  refine ⟨13, 997, by norm_num, by norm_num, (Nat.coprime_primes prime_13 prime_997).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_997]
private theorem exists_505 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 505 := by
  refine ⟨3, 1009, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1009).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1009]
private theorem exists_506 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 506 := by
  refine ⟨5, 1009, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1009).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1009]
private theorem exists_507 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 507 := by
  refine ⟨3, 1013, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1013).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1013]
private theorem exists_508 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 508 := by
  refine ⟨5, 1013, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1013).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1013]
private theorem exists_509 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 509 := by
  refine ⟨7, 1013, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1013).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1013]
private theorem exists_510 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 510 := by
  refine ⟨3, 1019, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1019).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1019]
private theorem exists_511 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 511 := by
  refine ⟨3, 1021, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1021).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1021]
private theorem exists_512 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 512 := by
  refine ⟨5, 1021, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1021).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1021]
private theorem exists_513 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 513 := by
  refine ⟨7, 1021, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1021).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1021]
private theorem exists_514 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 514 := by
  refine ⟨11, 1019, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1019).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1019]
private theorem exists_515 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 515 := by
  refine ⟨11, 1021, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1021).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1021]
private theorem exists_516 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 516 := by
  refine ⟨3, 1031, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1031).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1031]
private theorem exists_517 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 517 := by
  refine ⟨3, 1033, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1033).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1033]
private theorem exists_518 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 518 := by
  refine ⟨5, 1033, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1033).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1033]
private theorem exists_519 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 519 := by
  refine ⟨7, 1033, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1033).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1033]
private theorem exists_520 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 520 := by
  refine ⟨3, 1039, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1039).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1039]
private theorem exists_521 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 521 := by
  refine ⟨5, 1039, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1039).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1039]
private theorem exists_522 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 522 := by
  refine ⟨7, 1039, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1039).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1039]
private theorem exists_523 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 523 := by
  refine ⟨17, 1031, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_1031).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_1031]
private theorem exists_524 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 524 := by
  refine ⟨11, 1039, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1039).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1039]
private theorem exists_525 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 525 := by
  refine ⟨3, 1049, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1049).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1049]
private theorem exists_526 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 526 := by
  refine ⟨3, 1051, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1051).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1051]
private theorem exists_527 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 527 := by
  refine ⟨5, 1051, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1051).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1051]
private theorem exists_528 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 528 := by
  refine ⟨7, 1051, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1051).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1051]
private theorem exists_529 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 529 := by
  refine ⟨11, 1049, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1049).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1049]
private theorem exists_530 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 530 := by
  refine ⟨11, 1051, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1051).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1051]
private theorem exists_531 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 531 := by
  refine ⟨3, 1061, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1061).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1061]
private theorem exists_532 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 532 := by
  refine ⟨3, 1063, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1063).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1063]
private theorem exists_533 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 533 := by
  refine ⟨5, 1063, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1063).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1063]
private theorem exists_534 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 534 := by
  refine ⟨7, 1063, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1063).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1063]
private theorem exists_535 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 535 := by
  refine ⟨3, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1069]
private theorem exists_536 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 536 := by
  refine ⟨5, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1069]
private theorem exists_537 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 537 := by
  refine ⟨7, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1069]
private theorem exists_538 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 538 := by
  refine ⟨17, 1061, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_1061).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_1061]
private theorem exists_539 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 539 := by
  refine ⟨11, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1069]
private theorem exists_540 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 540 := by
  refine ⟨13, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_13 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_1069]
private theorem exists_541 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 541 := by
  refine ⟨23, 1061, by norm_num, by norm_num, (Nat.coprime_primes prime_23 prime_1061).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_23, Nat.totient_prime prime_1061]
private theorem exists_542 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 542 := by
  refine ⟨17, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_1069]
private theorem exists_543 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 543 := by
  refine ⟨19, 1069, by norm_num, by norm_num, (Nat.coprime_primes prime_19 prime_1069).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_1069]
private theorem exists_544 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 544 := by
  refine ⟨3, 1087, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1087).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1087]
private theorem exists_545 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 545 := by
  refine ⟨5, 1087, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1087).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1087]
private theorem exists_546 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 546 := by
  refine ⟨3, 1091, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1091).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1091]
private theorem exists_547 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 547 := by
  refine ⟨3, 1093, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1093).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1093]
private theorem exists_548 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 548 := by
  refine ⟨5, 1093, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1093).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1093]
private theorem exists_549 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 549 := by
  refine ⟨3, 1097, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1097).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1097]
private theorem exists_550 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 550 := by
  refine ⟨5, 1097, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1097).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1097]
private theorem exists_551 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 551 := by
  refine ⟨7, 1097, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1097).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1097]
private theorem exists_552 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 552 := by
  refine ⟨3, 1103, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1103).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1103]
private theorem exists_553 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 553 := by
  refine ⟨5, 1103, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1103).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1103]
private theorem exists_554 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 554 := by
  refine ⟨7, 1103, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1103).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1103]
private theorem exists_555 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 555 := by
  refine ⟨3, 1109, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1109).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1109]
private theorem exists_556 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 556 := by
  refine ⟨5, 1109, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1109).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1109]
private theorem exists_557 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 557 := by
  refine ⟨7, 1109, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1109).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1109]
private theorem exists_558 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 558 := by
  refine ⟨31, 1087, by norm_num, by norm_num, (Nat.coprime_primes prime_31 prime_1087).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_31, Nat.totient_prime prime_1087]
private theorem exists_559 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 559 := by
  refine ⟨3, 1117, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1117).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1117]
private theorem exists_560 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 560 := by
  refine ⟨5, 1117, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1117).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1117]
private theorem exists_561 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 561 := by
  refine ⟨7, 1117, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1117).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1117]
private theorem exists_562 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 562 := by
  refine ⟨3, 1123, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1123).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1123]
private theorem exists_563 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 563 := by
  refine ⟨5, 1123, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1123).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1123]
private theorem exists_564 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 564 := by
  refine ⟨7, 1123, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1123).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1123]
private theorem exists_565 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 565 := by
  refine ⟨3, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1129]
private theorem exists_566 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 566 := by
  refine ⟨5, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1129]
private theorem exists_567 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 567 := by
  refine ⟨7, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1129]
private theorem exists_568 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 568 := by
  refine ⟨29, 1109, by norm_num, by norm_num, (Nat.coprime_primes prime_29 prime_1109).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_29, Nat.totient_prime prime_1109]
private theorem exists_569 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 569 := by
  refine ⟨11, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1129]
private theorem exists_570 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 570 := by
  refine ⟨13, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_13 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_13, Nat.totient_prime prime_1129]
private theorem exists_571 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 571 := by
  refine ⟨41, 1103, by norm_num, by norm_num, (Nat.coprime_primes prime_41 prime_1103).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_41, Nat.totient_prime prime_1103]
private theorem exists_572 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 572 := by
  refine ⟨17, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_1129]
private theorem exists_573 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 573 := by
  refine ⟨19, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_19 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_1129]
private theorem exists_574 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 574 := by
  refine ⟨41, 1109, by norm_num, by norm_num, (Nat.coprime_primes prime_41 prime_1109).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_41, Nat.totient_prime prime_1109]
private theorem exists_575 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 575 := by
  refine ⟨23, 1129, by norm_num, by norm_num, (Nat.coprime_primes prime_23 prime_1129).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_23, Nat.totient_prime prime_1129]
private theorem exists_576 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 576 := by
  refine ⟨3, 1151, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1151).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1151]
private theorem exists_577 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 577 := by
  refine ⟨3, 1153, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1153).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1153]
private theorem exists_578 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 578 := by
  refine ⟨5, 1153, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1153).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1153]
private theorem exists_579 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 579 := by
  refine ⟨7, 1153, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1153).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1153]
private theorem exists_580 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 580 := by
  refine ⟨11, 1151, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1151).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1151]
private theorem exists_581 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 581 := by
  refine ⟨11, 1153, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1153).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1153]
private theorem exists_582 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 582 := by
  refine ⟨3, 1163, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1163).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1163]
private theorem exists_583 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 583 := by
  refine ⟨5, 1163, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1163).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1163]
private theorem exists_584 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 584 := by
  refine ⟨7, 1163, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1163).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1163]
private theorem exists_585 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 585 := by
  refine ⟨19, 1153, by norm_num, by norm_num, (Nat.coprime_primes prime_19 prime_1153).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_19, Nat.totient_prime prime_1153]
private theorem exists_586 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 586 := by
  refine ⟨3, 1171, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1171).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1171]
private theorem exists_587 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 587 := by
  refine ⟨5, 1171, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1171).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1171]
private theorem exists_588 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 588 := by
  refine ⟨7, 1171, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1171).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1171]
private theorem exists_589 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 589 := by
  refine ⟨17, 1163, by norm_num, by norm_num, (Nat.coprime_primes prime_17 prime_1163).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_17, Nat.totient_prime prime_1163]
private theorem exists_590 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 590 := by
  refine ⟨11, 1171, by norm_num, by norm_num, (Nat.coprime_primes prime_11 prime_1171).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_11, Nat.totient_prime prime_1171]
private theorem exists_591 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 591 := by
  refine ⟨3, 1181, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1181).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1181]
private theorem exists_592 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 592 := by
  refine ⟨5, 1181, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1181).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1181]
private theorem exists_593 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 593 := by
  refine ⟨7, 1181, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1181).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1181]
private theorem exists_594 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 594 := by
  refine ⟨3, 1187, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1187).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1187]
private theorem exists_595 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 595 := by
  refine ⟨5, 1187, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1187).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1187]
private theorem exists_596 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 596 := by
  refine ⟨7, 1187, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1187).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1187]
private theorem exists_597 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 597 := by
  refine ⟨3, 1193, by norm_num, by norm_num, (Nat.coprime_primes prime_3 prime_1193).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_3, Nat.totient_prime prime_1193]
private theorem exists_598 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 598 := by
  refine ⟨5, 1193, by norm_num, by norm_num, (Nat.coprime_primes prime_5 prime_1193).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_5, Nat.totient_prime prime_1193]
private theorem exists_599 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 599 := by
  refine ⟨7, 1193, by norm_num, by norm_num, (Nat.coprime_primes prime_7 prime_1193).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_7, Nat.totient_prime prime_1193]
private theorem exists_600 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 600 := by
  refine ⟨31, 1171, by norm_num, by norm_num, (Nat.coprime_primes prime_31 prime_1171).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime prime_31, Nat.totient_prime prime_1171]
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1
