import OMAReductions.R_oeis_a254690_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is  (p1+p2)/2 for primes p1 < p2 such that the gap
  p2-p1 sits strictly between a prime pair r and r+6. The leftover is the same
  claim for every n > 450.
-/

namespace OMA.R_oeis_a254690_R1_H2_R1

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
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_701 : Nat.Prime 701 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_839 : Nat.Prime 839 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num

private theorem exists_301 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 301 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 599, 593, prime_3, prime_599, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_302 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 302 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 601, 593, prime_3, prime_601, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_303 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 303 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 601, 593, prime_5, prime_601, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_304 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 304 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 601, 593, prime_7, prime_601, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_305 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 305 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 607, 601, prime_3, prime_607, by decide, by decide,
    prime_601, prime_607, by decide, by decide⟩
private theorem exists_306 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 306 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 607, 601, prime_5, prime_607, by decide, by decide,
    prime_601, prime_607, by decide, by decide⟩
private theorem exists_307 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 307 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 601, 587, prime_13, prime_601, by decide, by decide,
    prime_587, prime_593, by decide, by decide⟩
private theorem exists_308 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 308 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 613, 607, prime_3, prime_613, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_309 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 309 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 613, 607, prime_5, prime_613, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_310 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 310 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 617, 613, prime_3, prime_617, by decide, by decide,
    prime_613, prime_619, by decide, by decide⟩
private theorem exists_311 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 311 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 619, 613, prime_3, prime_619, by decide, by decide,
    prime_613, prime_619, by decide, by decide⟩
private theorem exists_312 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 312 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 619, 613, prime_5, prime_619, by decide, by decide,
    prime_613, prime_619, by decide, by decide⟩
private theorem exists_313 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 313 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 619, 607, prime_7, prime_619, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_314 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 314 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 617, 601, prime_11, prime_617, by decide, by decide,
    prime_601, prime_607, by decide, by decide⟩
private theorem exists_315 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 315 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 619, 607, prime_11, prime_619, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_316 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 316 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 619, 601, prime_13, prime_619, by decide, by decide,
    prime_601, prime_607, by decide, by decide⟩
private theorem exists_317 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 317 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨131, 503, 367, prime_131, prime_503, by decide, by decide,
    prime_367, prime_373, by decide, by decide⟩
private theorem exists_318 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 318 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 619, 601, prime_17, prime_619, by decide, by decide,
    prime_601, prime_607, by decide, by decide⟩
private theorem exists_319 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 319 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨31, 607, 571, prime_31, prime_607, by decide, by decide,
    prime_571, prime_577, by decide, by decide⟩
private theorem exists_320 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 320 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 617, 593, prime_23, prime_617, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_321 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 321 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 619, 593, prime_23, prime_619, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_322 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 322 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 631, 613, prime_13, prime_631, by decide, by decide,
    prime_613, prime_619, by decide, by decide⟩
private theorem exists_323 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 323 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨29, 617, 587, prime_29, prime_617, by decide, by decide,
    prime_587, prime_593, by decide, by decide⟩
private theorem exists_324 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 324 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 631, 613, prime_17, prime_631, by decide, by decide,
    prime_613, prime_619, by decide, by decide⟩
private theorem exists_325 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 325 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 647, 641, prime_3, prime_647, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_326 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 326 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 647, 641, prime_5, prime_647, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_327 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 327 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 631, 607, prime_23, prime_631, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_328 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 328 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 653, 647, prime_3, prime_653, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_329 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 329 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 653, 647, prime_5, prime_653, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_330 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 330 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 653, 641, prime_7, prime_653, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_331 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 331 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 659, 653, prime_3, prime_659, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_332 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 332 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 661, 653, prime_3, prime_661, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_333 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 333 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 661, 653, prime_5, prime_661, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_334 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 334 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 661, 653, prime_7, prime_661, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_335 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 335 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 659, 647, prime_11, prime_659, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_336 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 336 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 661, 647, prime_11, prime_661, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_337 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 337 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 661, 647, prime_13, prime_661, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_338 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 338 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 659, 641, prime_17, prime_659, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_339 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 339 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 661, 641, prime_17, prime_661, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_340 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 340 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 661, 641, prime_19, prime_661, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_341 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 341 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨89, 593, 503, prime_89, prime_593, by decide, by decide,
    prime_503, prime_509, by decide, by decide⟩
private theorem exists_342 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 342 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨37, 647, 607, prime_37, prime_647, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_343 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 343 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 683, 677, prime_3, prime_683, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_344 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 344 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 683, 677, prime_5, prime_683, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_345 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 345 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 673, 653, prime_17, prime_673, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_346 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 346 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 673, 653, prime_19, prime_673, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_347 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 347 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨41, 653, 607, prime_41, prime_653, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_348 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 348 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 677, 653, prime_19, prime_677, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_349 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 349 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨67, 631, 563, prime_67, prime_631, by decide, by decide,
    prime_563, prime_569, by decide, by decide⟩
private theorem exists_350 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 350 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 677, 653, prime_23, prime_677, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_351 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 351 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 691, 677, prime_11, prime_691, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_352 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 352 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 691, 677, prime_13, prime_691, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_353 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 353 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨29, 677, 647, prime_29, prime_677, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_354 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 354 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨31, 677, 641, prime_31, prime_677, by decide, by decide,
    prime_641, prime_647, by decide, by decide⟩
private theorem exists_355 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 355 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨67, 643, 571, prime_67, prime_643, by decide, by decide,
    prime_571, prime_577, by decide, by decide⟩
private theorem exists_356 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 356 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨29, 683, 653, prime_29, prime_683, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_357 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 357 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨31, 683, 647, prime_31, prime_683, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_358 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 358 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨139, 577, 433, prime_139, prime_577, by decide, by decide,
    prime_433, prime_439, by decide, by decide⟩
private theorem exists_359 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 359 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨71, 647, 571, prime_71, prime_647, by decide, by decide,
    prime_571, prime_577, by decide, by decide⟩
private theorem exists_360 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 360 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 701, 677, prime_19, prime_701, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_361 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 361 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨79, 643, 563, prime_79, prime_643, by decide, by decide,
    prime_563, prime_569, by decide, by decide⟩
private theorem exists_362 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 362 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 701, 677, prime_23, prime_701, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_363 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 363 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨67, 659, 587, prime_67, prime_659, by decide, by decide,
    prime_587, prime_593, by decide, by decide⟩
private theorem exists_364 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 364 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨37, 691, 653, prime_37, prime_691, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_365 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 365 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨71, 659, 587, prime_71, prime_659, by decide, by decide,
    prime_587, prime_593, by decide, by decide⟩
private theorem exists_366 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 366 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨41, 691, 647, prime_41, prime_691, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_367 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 367 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨43, 691, 647, prime_43, prime_691, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_368 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 368 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 733, 727, prime_3, prime_733, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_369 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 369 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 733, 727, prime_5, prime_733, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_370 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 370 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨31, 709, 677, prime_31, prime_709, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_371 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 371 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 739, 733, prime_3, prime_739, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_372 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 372 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 739, 733, prime_5, prime_739, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_373 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 373 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 739, 727, prime_7, prime_739, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_374 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 374 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 743, 733, prime_5, prime_743, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_375 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 375 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 743, 733, prime_7, prime_743, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_376 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 376 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨79, 673, 593, prime_79, prime_673, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_377 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 377 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 743, 727, prime_11, prime_743, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_378 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 378 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 743, 727, prime_13, prime_743, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_379 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 379 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨97, 661, 563, prime_97, prime_661, by decide, by decide,
    prime_563, prime_569, by decide, by decide⟩
private theorem exists_380 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 380 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 757, 751, prime_3, prime_757, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_381 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 381 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 757, 751, prime_5, prime_757, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_382 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 382 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 751, 733, prime_13, prime_751, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_383 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 383 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 761, 751, prime_5, prime_761, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_384 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 384 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 761, 751, prime_7, prime_761, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_385 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 385 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 751, 727, prime_19, prime_751, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_386 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 386 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨89, 683, 593, prime_89, prime_683, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_387 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 387 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 751, 727, prime_23, prime_751, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_388 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 388 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 757, 733, prime_19, prime_757, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_389 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 389 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨101, 677, 571, prime_101, prime_677, by decide, by decide,
    prime_571, prime_577, by decide, by decide⟩
private theorem exists_390 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 390 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 757, 733, prime_23, prime_757, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_391 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 391 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 769, 751, prime_13, prime_769, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_392 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 392 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨23, 761, 733, prime_23, prime_761, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_393 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 393 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 769, 751, prime_17, prime_769, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_394 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 394 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨97, 691, 593, prime_97, prime_691, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_395 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 395 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 773, 751, prime_17, prime_773, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_396 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 396 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 773, 751, prime_19, prime_773, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_397 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 397 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨103, 691, 587, prime_103, prime_691, by decide, by decide,
    prime_587, prime_593, by decide, by decide⟩
private theorem exists_398 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 398 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨179, 617, 433, prime_179, prime_617, by decide, by decide,
    prime_433, prime_439, by decide, by decide⟩
private theorem exists_399 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 399 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨59, 739, 677, prime_59, prime_739, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_400 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 400 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨31, 769, 733, prime_31, prime_769, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_401 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 401 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨149, 653, 503, prime_149, prime_653, by decide, by decide,
    prime_503, prime_509, by decide, by decide⟩
private theorem exists_402 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 402 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨61, 743, 677, prime_61, prime_743, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_403 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 403 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨37, 769, 727, prime_37, prime_769, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_404 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 404 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨107, 701, 593, prime_107, prime_701, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_405 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 405 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨37, 773, 733, prime_37, prime_773, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_406 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 406 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨79, 733, 653, prime_79, prime_733, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_407 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 407 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨41, 773, 727, prime_41, prime_773, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_408 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 408 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨43, 773, 727, prime_43, prime_773, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_409 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 409 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨31, 787, 751, prime_31, prime_787, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_410 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 410 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨101, 719, 613, prime_101, prime_719, by decide, by decide,
    prime_613, prime_619, by decide, by decide⟩
private theorem exists_411 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 411 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨71, 751, 677, prime_71, prime_751, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_412 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 412 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨73, 751, 677, prime_73, prime_751, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_413 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 413 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨107, 719, 607, prime_107, prime_719, by decide, by decide,
    prime_607, prime_613, by decide, by decide⟩
private theorem exists_414 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 414 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨89, 739, 647, prime_89, prime_739, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_415 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 415 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 827, 821, prime_3, prime_827, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_416 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 416 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 829, 821, prime_3, prime_829, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_417 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 417 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 829, 821, prime_5, prime_829, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_418 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 418 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 829, 821, prime_7, prime_829, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_419 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 419 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨41, 797, 751, prime_41, prime_797, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_420 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 420 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨43, 797, 751, prime_43, prime_797, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_421 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 421 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨199, 643, 443, prime_199, prime_643, by decide, by decide,
    prime_443, prime_449, by decide, by decide⟩
private theorem exists_422 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 422 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨83, 761, 677, prime_83, prime_761, by decide, by decide,
    prime_677, prime_683, by decide, by decide⟩
private theorem exists_423 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 423 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨59, 787, 727, prime_59, prime_787, by decide, by decide,
    prime_727, prime_733, by decide, by decide⟩
private theorem exists_424 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 424 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨97, 751, 653, prime_97, prime_751, by decide, by decide,
    prime_653, prime_659, by decide, by decide⟩
private theorem exists_425 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 425 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨11, 839, 823, prime_11, prime_839, by decide, by decide,
    prime_823, prime_829, by decide, by decide⟩
private theorem exists_426 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 426 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨13, 839, 821, prime_13, prime_839, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_427 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 427 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨103, 751, 647, prime_103, prime_751, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_428 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 428 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨17, 839, 821, prime_17, prime_839, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_429 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 429 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨61, 797, 733, prime_61, prime_797, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_430 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 430 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 857, 853, prime_3, prime_857, by decide, by decide,
    prime_853, prime_859, by decide, by decide⟩
private theorem exists_431 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 431 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 859, 853, prime_3, prime_859, by decide, by decide,
    prime_853, prime_859, by decide, by decide⟩
private theorem exists_432 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 432 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 859, 853, prime_5, prime_859, by decide, by decide,
    prime_853, prime_859, by decide, by decide⟩
private theorem exists_433 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 433 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 863, 857, prime_3, prime_863, by decide, by decide,
    prime_857, prime_863, by decide, by decide⟩
private theorem exists_434 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 434 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 863, 853, prime_5, prime_863, by decide, by decide,
    prime_853, prime_859, by decide, by decide⟩
private theorem exists_435 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 435 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 863, 853, prime_7, prime_863, by decide, by decide,
    prime_853, prime_859, by decide, by decide⟩
private theorem exists_436 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 436 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨139, 733, 593, prime_139, prime_733, by decide, by decide,
    prime_593, prime_599, by decide, by decide⟩
private theorem exists_437 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 437 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨113, 761, 647, prime_113, prime_761, by decide, by decide,
    prime_647, prime_653, by decide, by decide⟩
private theorem exists_438 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 438 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨137, 739, 601, prime_137, prime_739, by decide, by decide,
    prime_601, prime_607, by decide, by decide⟩
private theorem exists_439 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 439 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨151, 727, 571, prime_151, prime_727, by decide, by decide,
    prime_571, prime_577, by decide, by decide⟩
private theorem exists_440 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 440 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨71, 809, 733, prime_71, prime_809, by decide, by decide,
    prime_733, prime_739, by decide, by decide⟩
private theorem exists_441 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 441 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨29, 853, 821, prime_29, prime_853, by decide, by decide,
    prime_821, prime_827, by decide, by decide⟩
private theorem exists_442 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 442 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 881, 877, prime_3, prime_881, by decide, by decide,
    prime_877, prime_883, by decide, by decide⟩
private theorem exists_443 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 443 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 883, 877, prime_3, prime_883, by decide, by decide,
    prime_877, prime_883, by decide, by decide⟩
private theorem exists_444 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 444 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 883, 877, prime_5, prime_883, by decide, by decide,
    prime_877, prime_883, by decide, by decide⟩
private theorem exists_445 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 445 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨3, 887, 881, prime_3, prime_887, by decide, by decide,
    prime_881, prime_887, by decide, by decide⟩
private theorem exists_446 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 446 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨5, 887, 877, prime_5, prime_887, by decide, by decide,
    prime_877, prime_883, by decide, by decide⟩
private theorem exists_447 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 447 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨7, 887, 877, prime_7, prime_887, by decide, by decide,
    prime_877, prime_883, by decide, by decide⟩
private theorem exists_448 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 448 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 877, 853, prime_19, prime_877, by decide, by decide,
    prime_853, prime_859, by decide, by decide⟩
private theorem exists_449 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 449 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨71, 827, 751, prime_71, prime_827, by decide, by decide,
    prime_751, prime_757, by decide, by decide⟩
private theorem exists_450 :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 450 ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  refine ⟨19, 881, 857, prime_19, prime_881, by decide, by decide,
    prime_857, prime_863, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h7 : 7 ≤ n) :
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6 := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h7
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h7
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h7
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h7
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h7
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h7
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h7
  exact exists_block_441_450 n hcut441 hhi h7

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 7 ≤ n →
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 7 ≤ n →
    ∃ p₁ p₂ r : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧
      Nat.Prime r ∧ Nat.Prime (r + 6) ∧ r < p₂ - p₁ ∧ p₂ - p₁ < r + 6

theorem H1_holds : H1 := by
  intro n hn hN h7
  exact exists_of_range n hn hN h7

theorem main : H1 → H2 → OMA.R_oeis_a254690_R1.H2 := by
  intro h1 h2 n hn h7
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h7
  · exact h1 n hn h h7

end OMA.R_oeis_a254690_R1_H2_R1

