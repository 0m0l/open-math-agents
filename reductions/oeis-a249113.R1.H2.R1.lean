import OMAReductions.R_oeis_a249113_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has three distinct positive triangular offsets making
  n plus the offset prime. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a249113_R1_H2_R1

private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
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
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_709 : Nat.Prime 709 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_797 : Nat.Prime 797 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_937 : Nat.Prime 937 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_947 : Nat.Prime 947 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_991 : Nat.Prime 991 := by norm_num
private theorem prime_997 : Nat.Prime 997 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1039 : Nat.Prime 1039 := by norm_num
private theorem prime_1061 : Nat.Prime 1061 := by norm_num
private theorem prime_1063 : Nat.Prime 1063 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
private theorem prime_1123 : Nat.Prime 1123 := by norm_num
private theorem prime_1129 : Nat.Prime 1129 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1213 : Nat.Prime 1213 := by norm_num
private theorem prime_1237 : Nat.Prime 1237 := by norm_num
private theorem prime_1291 : Nat.Prime 1291 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1381 : Nat.Prime 1381 := by norm_num
private theorem prime_1471 : Nat.Prime 1471 := by norm_num
private theorem prime_1511 : Nat.Prime 1511 := by norm_num
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
private theorem prime_1579 : Nat.Prime 1579 := by norm_num
private theorem prime_1693 : Nat.Prime 1693 := by norm_num
private theorem prime_1747 : Nat.Prime 1747 := by norm_num
private theorem prime_1753 : Nat.Prime 1753 := by norm_num
private theorem prime_1777 : Nat.Prime 1777 := by norm_num
private theorem prime_1879 : Nat.Prime 1879 := by norm_num
private theorem prime_1933 : Nat.Prime 1933 := by norm_num
private theorem prime_1987 : Nat.Prime 1987 := by norm_num
private theorem prime_2251 : Nat.Prime 2251 := by norm_num
private theorem prime_2593 : Nat.Prime 2593 := by norm_num
private theorem prime_2677 : Nat.Prime 2677 := by norm_num
private theorem prime_3301 : Nat.Prime 3301 := by norm_num

private theorem exists_301 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (301 + k₁ * (k₁ + 1) / 2).Prime ∧ (301 + k₂ * (k₂ + 1) / 2).Prime ∧
      (301 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 8, by decide, by decide, by decide, prime_307, prime_311, prime_337⟩
private theorem exists_302 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (302 + k₁ * (k₁ + 1) / 2).Prime ∧ (302 + k₂ * (k₂ + 1) / 2).Prime ∧
      (302 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 9, 26, by decide, by decide, by decide, prime_317, prime_347, prime_653⟩
private theorem exists_303 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (303 + k₁ * (k₁ + 1) / 2).Prime ∧ (303 + k₂ * (k₂ + 1) / 2).Prime ∧
      (303 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 16, by decide, by decide, by decide, prime_313, prime_331, prime_439⟩
private theorem exists_304 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (304 + k₁ * (k₁ + 1) / 2).Prime ∧ (304 + k₂ * (k₂ + 1) / 2).Prime ∧
      (304 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 9, 10, by decide, by decide, by decide, prime_307, prime_349, prime_359⟩
private theorem exists_305 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (305 + k₁ * (k₁ + 1) / 2).Prime ∧ (305 + k₂ * (k₂ + 1) / 2).Prime ∧
      (305 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 12, 27, by decide, by decide, by decide, prime_311, prime_383, prime_683⟩
private theorem exists_306 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (306 + k₁ * (k₁ + 1) / 2).Prime ∧ (306 + k₂ * (k₂ + 1) / 2).Prime ∧
      (306 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 13, 25, by decide, by decide, by decide, prime_307, prime_397, prime_631⟩
private theorem exists_307 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (307 + k₁ * (k₁ + 1) / 2).Prime ∧ (307 + k₂ * (k₂ + 1) / 2).Prime ∧
      (307 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 11, by decide, by decide, by decide, prime_313, prime_317, prime_373⟩
private theorem exists_308 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (308 + k₁ * (k₁ + 1) / 2).Prime ∧ (308 + k₂ * (k₂ + 1) / 2).Prime ∧
      (308 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 9, 17, by decide, by decide, by decide, prime_311, prime_353, prime_461⟩
private theorem exists_309 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (309 + k₁ * (k₁ + 1) / 2).Prime ∧ (309 + k₂ * (k₂ + 1) / 2).Prime ∧
      (309 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 19, 40, by decide, by decide, by decide, prime_337, prime_499, prime_1129⟩
private theorem exists_310 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (310 + k₁ * (k₁ + 1) / 2).Prime ∧ (310 + k₂ * (k₂ + 1) / 2).Prime ∧
      (310 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 2, 6, by decide, by decide, by decide, prime_311, prime_313, prime_331⟩
private theorem exists_311 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (311 + k₁ * (k₁ + 1) / 2).Prime ∧ (311 + k₂ * (k₂ + 1) / 2).Prime ∧
      (311 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 12, by decide, by decide, by decide, prime_317, prime_347, prime_389⟩
private theorem exists_312 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (312 + k₁ * (k₁ + 1) / 2).Prime ∧ (312 + k₂ * (k₂ + 1) / 2).Prime ∧
      (312 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 10, 34, by decide, by decide, by decide, prime_313, prime_367, prime_907⟩
private theorem exists_313 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (313 + k₁ * (k₁ + 1) / 2).Prime ∧ (313 + k₂ * (k₂ + 1) / 2).Prime ∧
      (313 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 11, 15, by decide, by decide, by decide, prime_349, prime_379, prime_433⟩
private theorem exists_314 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (314 + k₁ * (k₁ + 1) / 2).Prime ∧ (314 + k₂ * (k₂ + 1) / 2).Prime ∧
      (314 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 9, 14, by decide, by decide, by decide, prime_317, prime_359, prime_419⟩
private theorem exists_315 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (315 + k₁ * (k₁ + 1) / 2).Prime ∧ (315 + k₂ * (k₂ + 1) / 2).Prime ∧
      (315 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨31, 52, 67, by decide, by decide, by decide, prime_811, prime_1693, prime_2593⟩
private theorem exists_316 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (316 + k₁ * (k₁ + 1) / 2).Prime ∧ (316 + k₂ * (k₂ + 1) / 2).Prime ∧
      (316 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 5, 6, by decide, by decide, by decide, prime_317, prime_331, prime_337⟩
private theorem exists_317 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (317 + k₁ * (k₁ + 1) / 2).Prime ∧ (317 + k₂ * (k₂ + 1) / 2).Prime ∧
      (317 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 11, 23, by decide, by decide, by decide, prime_353, prime_383, prime_593⟩
private theorem exists_318 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (318 + k₁ * (k₁ + 1) / 2).Prime ∧ (318 + k₂ * (k₂ + 1) / 2).Prime ∧
      (318 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 13, 22, by decide, by decide, by decide, prime_373, prime_409, prime_571⟩
private theorem exists_319 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (319 + k₁ * (k₁ + 1) / 2).Prime ∧ (319 + k₂ * (k₂ + 1) / 2).Prime ∧
      (319 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 12, 15, by decide, by decide, by decide, prime_347, prime_397, prime_439⟩
private theorem exists_320 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (320 + k₁ * (k₁ + 1) / 2).Prime ∧ (320 + k₂ * (k₂ + 1) / 2).Prime ∧
      (320 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨18, 33, 38, by decide, by decide, by decide, prime_491, prime_881, prime_1061⟩
private theorem exists_321 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (321 + k₁ * (k₁ + 1) / 2).Prime ∧ (321 + k₂ * (k₂ + 1) / 2).Prime ∧
      (321 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 16, by decide, by decide, by decide, prime_331, prime_349, prime_457⟩
private theorem exists_322 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (322 + k₁ * (k₁ + 1) / 2).Prime ∧ (322 + k₂ * (k₂ + 1) / 2).Prime ∧
      (322 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 9, 25, by decide, by decide, by decide, prime_337, prime_367, prime_647⟩
private theorem exists_323 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (323 + k₁ * (k₁ + 1) / 2).Prime ∧ (323 + k₂ * (k₂ + 1) / 2).Prime ∧
      (323 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 11, 12, by decide, by decide, by decide, prime_359, prime_389, prime_401⟩
private theorem exists_324 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (324 + k₁ * (k₁ + 1) / 2).Prime ∧ (324 + k₂ * (k₂ + 1) / 2).Prime ∧
      (324 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 22, 34, by decide, by decide, by decide, prime_379, prime_577, prime_919⟩
private theorem exists_325 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (325 + k₁ * (k₁ + 1) / 2).Prime ∧ (325 + k₂ * (k₂ + 1) / 2).Prime ∧
      (325 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 7, 16, by decide, by decide, by decide, prime_331, prime_353, prime_461⟩
private theorem exists_326 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (326 + k₁ * (k₁ + 1) / 2).Prime ∧ (326 + k₂ * (k₂ + 1) / 2).Prime ∧
      (326 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨6, 14, 17, by decide, by decide, by decide, prime_347, prime_431, prime_479⟩
private theorem exists_327 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (327 + k₁ * (k₁ + 1) / 2).Prime ∧ (327 + k₂ * (k₂ + 1) / 2).Prime ∧
      (327 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 16, 28, by decide, by decide, by decide, prime_337, prime_463, prime_733⟩
private theorem exists_328 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (328 + k₁ * (k₁ + 1) / 2).Prime ∧ (328 + k₂ * (k₂ + 1) / 2).Prime ∧
      (328 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 9, by decide, by decide, by decide, prime_331, prime_349, prime_373⟩
private theorem exists_329 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (329 + k₁ * (k₁ + 1) / 2).Prime ∧ (329 + k₂ * (k₂ + 1) / 2).Prime ∧
      (329 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨15, 32, 39, by decide, by decide, by decide, prime_449, prime_857, prime_1109⟩
private theorem exists_330 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (330 + k₁ * (k₁ + 1) / 2).Prime ∧ (330 + k₂ * (k₂ + 1) / 2).Prime ∧
      (330 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 13, 37, by decide, by decide, by decide, prime_331, prime_421, prime_1033⟩
private theorem exists_331 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (331 + k₁ * (k₁ + 1) / 2).Prime ∧ (331 + k₂ * (k₂ + 1) / 2).Prime ∧
      (331 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 7, 8, by decide, by decide, by decide, prime_337, prime_359, prime_367⟩
private theorem exists_332 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (332 + k₁ * (k₁ + 1) / 2).Prime ∧ (332 + k₂ * (k₂ + 1) / 2).Prime ∧
      (332 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 6, 18, by decide, by decide, by decide, prime_347, prime_353, prime_503⟩
private theorem exists_333 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (333 + k₁ * (k₁ + 1) / 2).Prime ∧ (333 + k₂ * (k₂ + 1) / 2).Prime ∧
      (333 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨19, 28, 31, by decide, by decide, by decide, prime_523, prime_739, prime_829⟩
private theorem exists_334 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (334 + k₁ * (k₁ + 1) / 2).Prime ∧ (334 + k₂ * (k₂ + 1) / 2).Prime ∧
      (334 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, prime_337, prime_349, prime_379⟩
private theorem exists_335 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (335 + k₁ * (k₁ + 1) / 2).Prime ∧ (335 + k₂ * (k₂ + 1) / 2).Prime ∧
      (335 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨11, 32, 48, by decide, by decide, by decide, prime_401, prime_863, prime_1511⟩
private theorem exists_336 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (336 + k₁ * (k₁ + 1) / 2).Prime ∧ (336 + k₂ * (k₂ + 1) / 2).Prime ∧
      (336 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 25, 37, by decide, by decide, by decide, prime_337, prime_661, prime_1039⟩
private theorem exists_337 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (337 + k₁ * (k₁ + 1) / 2).Prime ∧ (337 + k₂ * (k₂ + 1) / 2).Prime ∧
      (337 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 8, 15, by decide, by decide, by decide, prime_347, prime_373, prime_457⟩
private theorem exists_338 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (338 + k₁ * (k₁ + 1) / 2).Prime ∧ (338 + k₂ * (k₂ + 1) / 2).Prime ∧
      (338 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 6, 9, by decide, by decide, by decide, prime_353, prime_359, prime_383⟩
private theorem exists_339 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (339 + k₁ * (k₁ + 1) / 2).Prime ∧ (339 + k₂ * (k₂ + 1) / 2).Prime ∧
      (339 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 55, by decide, by decide, by decide, prime_349, prime_367, prime_1879⟩
private theorem exists_340 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (340 + k₁ * (k₁ + 1) / 2).Prime ∧ (340 + k₂ * (k₂ + 1) / 2).Prime ∧
      (340 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨13, 21, 22, by decide, by decide, by decide, prime_431, prime_571, prime_593⟩
private theorem exists_341 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (341 + k₁ * (k₁ + 1) / 2).Prime ∧ (341 + k₂ * (k₂ + 1) / 2).Prime ∧
      (341 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 12, 15, by decide, by decide, by decide, prime_347, prime_419, prime_461⟩
private theorem exists_342 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (342 + k₁ * (k₁ + 1) / 2).Prime ∧ (342 + k₂ * (k₂ + 1) / 2).Prime ∧
      (342 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 13, 34, by decide, by decide, by decide, prime_397, prime_433, prime_937⟩
private theorem exists_343 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (343 + k₁ * (k₁ + 1) / 2).Prime ∧ (343 + k₂ * (k₂ + 1) / 2).Prime ∧
      (343 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 8, by decide, by decide, by decide, prime_349, prime_353, prime_379⟩
private theorem exists_344 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (344 + k₁ * (k₁ + 1) / 2).Prime ∧ (344 + k₂ * (k₂ + 1) / 2).Prime ∧
      (344 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, prime_347, prime_359, prime_389⟩
private theorem exists_345 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (345 + k₁ * (k₁ + 1) / 2).Prime ∧ (345 + k₂ * (k₂ + 1) / 2).Prime ∧
      (345 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 28, 43, by decide, by decide, by decide, prime_373, prime_751, prime_1291⟩
private theorem exists_346 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (346 + k₁ * (k₁ + 1) / 2).Prime ∧ (346 + k₂ * (k₂ + 1) / 2).Prime ∧
      (346 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 2, 6, by decide, by decide, by decide, prime_347, prime_349, prime_367⟩
private theorem exists_347 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (347 + k₁ * (k₁ + 1) / 2).Prime ∧ (347 + k₂ * (k₂ + 1) / 2).Prime ∧
      (347 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 15, by decide, by decide, by decide, prime_353, prime_383, prime_467⟩
private theorem exists_348 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (348 + k₁ * (k₁ + 1) / 2).Prime ∧ (348 + k₂ * (k₂ + 1) / 2).Prime ∧
      (348 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 13, 22, by decide, by decide, by decide, prime_349, prime_439, prime_601⟩
private theorem exists_349 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (349 + k₁ * (k₁ + 1) / 2).Prime ∧ (349 + k₂ * (k₂ + 1) / 2).Prime ∧
      (349 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 27, 32, by decide, by decide, by decide, prime_359, prime_727, prime_877⟩
private theorem exists_350 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (350 + k₁ * (k₁ + 1) / 2).Prime ∧ (350 + k₂ * (k₂ + 1) / 2).Prime ∧
      (350 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 17, 18, by decide, by decide, by decide, prime_353, prime_503, prime_521⟩
private theorem exists_351 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (351 + k₁ * (k₁ + 1) / 2).Prime ∧ (351 + k₂ * (k₂ + 1) / 2).Prime ∧
      (351 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 16, 19, by decide, by decide, by decide, prime_379, prime_487, prime_541⟩
private theorem exists_352 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (352 + k₁ * (k₁ + 1) / 2).Prime ∧ (352 + k₂ * (k₂ + 1) / 2).Prime ∧
      (352 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 5, 6, by decide, by decide, by decide, prime_353, prime_367, prime_373⟩
private theorem exists_353 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (353 + k₁ * (k₁ + 1) / 2).Prime ∧ (353 + k₂ * (k₂ + 1) / 2).Prime ∧
      (353 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, prime_359, prime_389, prime_419⟩
private theorem exists_354 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (354 + k₁ * (k₁ + 1) / 2).Prime ∧ (354 + k₂ * (k₂ + 1) / 2).Prime ∧
      (354 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 22, 49, by decide, by decide, by decide, prime_409, prime_607, prime_1579⟩
private theorem exists_355 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (355 + k₁ * (k₁ + 1) / 2).Prime ∧ (355 + k₂ * (k₂ + 1) / 2).Prime ∧
      (355 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 11, 12, by decide, by decide, by decide, prime_383, prime_421, prime_433⟩
private theorem exists_356 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (356 + k₁ * (k₁ + 1) / 2).Prime ∧ (356 + k₂ * (k₂ + 1) / 2).Prime ∧
      (356 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 9, 14, by decide, by decide, by decide, prime_359, prime_401, prime_461⟩
private theorem exists_357 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (357 + k₁ * (k₁ + 1) / 2).Prime ∧ (357 + k₂ * (k₂ + 1) / 2).Prime ∧
      (357 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 19, 31, by decide, by decide, by decide, prime_367, prime_547, prime_853⟩
private theorem exists_358 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (358 + k₁ * (k₁ + 1) / 2).Prime ∧ (358 + k₂ * (k₂ + 1) / 2).Prime ∧
      (358 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 5, 6, by decide, by decide, by decide, prime_359, prime_373, prime_379⟩
private theorem exists_359 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (359 + k₁ * (k₁ + 1) / 2).Prime ∧ (359 + k₂ * (k₂ + 1) / 2).Prime ∧
      (359 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨15, 20, 24, by decide, by decide, by decide, prime_479, prime_569, prime_659⟩
private theorem exists_360 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (360 + k₁ * (k₁ + 1) / 2).Prime ∧ (360 + k₂ * (k₂ + 1) / 2).Prime ∧
      (360 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨22, 37, 61, by decide, by decide, by decide, prime_613, prime_1063, prime_2251⟩
private theorem exists_361 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (361 + k₁ * (k₁ + 1) / 2).Prime ∧ (361 + k₂ * (k₂ + 1) / 2).Prime ∧
      (361 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 7, 8, by decide, by decide, by decide, prime_367, prime_389, prime_397⟩
private theorem exists_362 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (362 + k₁ * (k₁ + 1) / 2).Prime ∧ (362 + k₂ * (k₂ + 1) / 2).Prime ∧
      (362 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨6, 14, 21, by decide, by decide, by decide, prime_383, prime_467, prime_593⟩
private theorem exists_363 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (363 + k₁ * (k₁ + 1) / 2).Prime ∧ (363 + k₂ * (k₂ + 1) / 2).Prime ∧
      (363 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 16, 28, by decide, by decide, by decide, prime_373, prime_499, prime_769⟩
private theorem exists_364 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (364 + k₁ * (k₁ + 1) / 2).Prime ∧ (364 + k₂ * (k₂ + 1) / 2).Prime ∧
      (364 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, prime_367, prime_379, prime_409⟩
private theorem exists_365 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (365 + k₁ * (k₁ + 1) / 2).Prime ∧ (365 + k₂ * (k₂ + 1) / 2).Prime ∧
      (365 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 11, 12, by decide, by decide, by decide, prime_401, prime_431, prime_443⟩
private theorem exists_366 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (366 + k₁ * (k₁ + 1) / 2).Prime ∧ (366 + k₂ * (k₂ + 1) / 2).Prime ∧
      (366 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 10, 13, by decide, by decide, by decide, prime_367, prime_421, prime_457⟩
private theorem exists_367 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (367 + k₁ * (k₁ + 1) / 2).Prime ∧ (367 + k₂ * (k₂ + 1) / 2).Prime ∧
      (367 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 11, 15, by decide, by decide, by decide, prime_373, prime_433, prime_487⟩
private theorem exists_368 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (368 + k₁ * (k₁ + 1) / 2).Prime ∧ (368 + k₂ * (k₂ + 1) / 2).Prime ∧
      (368 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 6, 17, by decide, by decide, by decide, prime_383, prime_389, prime_521⟩
private theorem exists_369 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (369 + k₁ * (k₁ + 1) / 2).Prime ∧ (369 + k₂ * (k₂ + 1) / 2).Prime ∧
      (369 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 52, by decide, by decide, by decide, prime_379, prime_397, prime_1747⟩
private theorem exists_370 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (370 + k₁ * (k₁ + 1) / 2).Prime ∧ (370 + k₂ * (k₂ + 1) / 2).Prime ∧
      (370 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 13, 17, by decide, by decide, by decide, prime_373, prime_461, prime_523⟩
private theorem exists_371 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (371 + k₁ * (k₁ + 1) / 2).Prime ∧ (371 + k₂ * (k₂ + 1) / 2).Prime ∧
      (371 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨12, 15, 23, by decide, by decide, by decide, prime_449, prime_491, prime_647⟩
private theorem exists_372 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (372 + k₁ * (k₁ + 1) / 2).Prime ∧ (372 + k₂ * (k₂ + 1) / 2).Prime ∧
      (372 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 13, 34, by decide, by decide, by decide, prime_373, prime_463, prime_967⟩
private theorem exists_373 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (373 + k₁ * (k₁ + 1) / 2).Prime ∧ (373 + k₂ * (k₂ + 1) / 2).Prime ∧
      (373 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 7, by decide, by decide, by decide, prime_379, prime_383, prime_401⟩
private theorem exists_374 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (374 + k₁ * (k₁ + 1) / 2).Prime ∧ (374 + k₂ * (k₂ + 1) / 2).Prime ∧
      (374 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 9, 14, by decide, by decide, by decide, prime_389, prime_419, prime_479⟩
private theorem exists_375 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (375 + k₁ * (k₁ + 1) / 2).Prime ∧ (375 + k₂ * (k₂ + 1) / 2).Prime ∧
      (375 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨43, 52, 76, by decide, by decide, by decide, prime_1321, prime_1753, prime_3301⟩
private theorem exists_376 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (376 + k₁ * (k₁ + 1) / 2).Prime ∧ (376 + k₂ * (k₂ + 1) / 2).Prime ∧
      (376 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 9, by decide, by decide, by decide, prime_379, prime_397, prime_421⟩
private theorem exists_377 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (377 + k₁ * (k₁ + 1) / 2).Prime ∧ (377 + k₂ * (k₂ + 1) / 2).Prime ∧
      (377 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 11, 20, by decide, by decide, by decide, prime_383, prime_443, prime_587⟩
private theorem exists_378 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (378 + k₁ * (k₁ + 1) / 2).Prime ∧ (378 + k₂ * (k₂ + 1) / 2).Prime ∧
      (378 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 10, 22, by decide, by decide, by decide, prime_379, prime_433, prime_631⟩
private theorem exists_379 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (379 + k₁ * (k₁ + 1) / 2).Prime ∧ (379 + k₂ * (k₂ + 1) / 2).Prime ∧
      (379 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 12, 15, by decide, by decide, by decide, prime_389, prime_457, prime_499⟩
private theorem exists_380 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (380 + k₁ * (k₁ + 1) / 2).Prime ∧ (380 + k₂ * (k₂ + 1) / 2).Prime ∧
      (380 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 33, by decide, by decide, by decide, prime_383, prime_401, prime_941⟩
private theorem exists_381 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (381 + k₁ * (k₁ + 1) / 2).Prime ∧ (381 + k₂ * (k₂ + 1) / 2).Prime ∧
      (381 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 19, 28, by decide, by decide, by decide, prime_409, prime_571, prime_787⟩
private theorem exists_382 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (382 + k₁ * (k₁ + 1) / 2).Prime ∧ (382 + k₂ * (k₂ + 1) / 2).Prime ∧
      (382 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 5, 14, by decide, by decide, by decide, prime_383, prime_397, prime_487⟩
private theorem exists_383 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (383 + k₁ * (k₁ + 1) / 2).Prime ∧ (383 + k₂ * (k₂ + 1) / 2).Prime ∧
      (383 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, prime_389, prime_419, prime_449⟩
private theorem exists_384 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (384 + k₁ * (k₁ + 1) / 2).Prime ∧ (384 + k₂ * (k₂ + 1) / 2).Prime ∧
      (384 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 25, 37, by decide, by decide, by decide, prime_439, prime_709, prime_1087⟩
private theorem exists_385 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (385 + k₁ * (k₁ + 1) / 2).Prime ∧ (385 + k₂ * (k₂ + 1) / 2).Prime ∧
      (385 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 12, 16, by decide, by decide, by decide, prime_421, prime_463, prime_521⟩
private theorem exists_386 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (386 + k₁ * (k₁ + 1) / 2).Prime ∧ (386 + k₂ * (k₂ + 1) / 2).Prime ∧
      (386 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, prime_389, prime_401, prime_431⟩
private theorem exists_387 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (387 + k₁ * (k₁ + 1) / 2).Prime ∧ (387 + k₂ * (k₂ + 1) / 2).Prime ∧
      (387 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 16, 19, by decide, by decide, by decide, prime_397, prime_523, prime_577⟩
private theorem exists_388 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (388 + k₁ * (k₁ + 1) / 2).Prime ∧ (388 + k₂ * (k₂ + 1) / 2).Prime ∧
      (388 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 6, 9, by decide, by decide, by decide, prime_389, prime_409, prime_433⟩
private theorem exists_389 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (389 + k₁ * (k₁ + 1) / 2).Prime ∧ (389 + k₂ * (k₂ + 1) / 2).Prime ∧
      (389 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨12, 15, 20, by decide, by decide, by decide, prime_467, prime_509, prime_599⟩
private theorem exists_390 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (390 + k₁ * (k₁ + 1) / 2).Prime ∧ (390 + k₂ * (k₂ + 1) / 2).Prime ∧
      (390 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨22, 37, 46, by decide, by decide, by decide, prime_643, prime_1093, prime_1471⟩
private theorem exists_391 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (391 + k₁ * (k₁ + 1) / 2).Prime ∧ (391 + k₂ * (k₂ + 1) / 2).Prime ∧
      (391 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 7, by decide, by decide, by decide, prime_397, prime_401, prime_419⟩
private theorem exists_392 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (392 + k₁ * (k₁ + 1) / 2).Prime ∧ (392 + k₂ * (k₂ + 1) / 2).Prime ∧
      (392 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨18, 26, 29, by decide, by decide, by decide, prime_563, prime_743, prime_827⟩
private theorem exists_393 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (393 + k₁ * (k₁ + 1) / 2).Prime ∧ (393 + k₂ * (k₂ + 1) / 2).Prime ∧
      (393 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 40, 55, by decide, by decide, by decide, prime_421, prime_1213, prime_1933⟩
private theorem exists_394 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (394 + k₁ * (k₁ + 1) / 2).Prime ∧ (394 + k₂ * (k₂ + 1) / 2).Prime ∧
      (394 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, prime_397, prime_409, prime_439⟩
private theorem exists_395 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (395 + k₁ * (k₁ + 1) / 2).Prime ∧ (395 + k₂ * (k₂ + 1) / 2).Prime ∧
      (395 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, prime_401, prime_431, prime_461⟩
private theorem exists_396 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (396 + k₁ * (k₁ + 1) / 2).Prime ∧ (396 + k₂ * (k₂ + 1) / 2).Prime ∧
      (396 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 13, 34, by decide, by decide, by decide, prime_397, prime_487, prime_991⟩
private theorem exists_397 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (397 + k₁ * (k₁ + 1) / 2).Prime ∧ (397 + k₂ * (k₂ + 1) / 2).Prime ∧
      (397 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 11, 19, by decide, by decide, by decide, prime_433, prime_463, prime_587⟩
private theorem exists_398 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (398 + k₁ * (k₁ + 1) / 2).Prime ∧ (398 + k₂ * (k₂ + 1) / 2).Prime ∧
      (398 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 9, by decide, by decide, by decide, prime_401, prime_419, prime_443⟩
private theorem exists_399 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (399 + k₁ * (k₁ + 1) / 2).Prime ∧ (399 + k₂ * (k₂ + 1) / 2).Prime ∧
      (399 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 52, 67, by decide, by decide, by decide, prime_409, prime_1777, prime_2677⟩
private theorem exists_400 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (400 + k₁ * (k₁ + 1) / 2).Prime ∧ (400 + k₂ * (k₂ + 1) / 2).Prime ∧
      (400 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 6, 13, by decide, by decide, by decide, prime_401, prime_421, prime_491⟩
private theorem exists_401 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (401 + k₁ * (k₁ + 1) / 2).Prime ∧ (401 + k₂ * (k₂ + 1) / 2).Prime ∧
      (401 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨11, 12, 15, by decide, by decide, by decide, prime_467, prime_479, prime_521⟩
private theorem exists_402 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (402 + k₁ * (k₁ + 1) / 2).Prime ∧ (402 + k₂ * (k₂ + 1) / 2).Prime ∧
      (402 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 25, 34, by decide, by decide, by decide, prime_457, prime_727, prime_997⟩
private theorem exists_403 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (403 + k₁ * (k₁ + 1) / 2).Prime ∧ (403 + k₂ * (k₂ + 1) / 2).Prime ∧
      (403 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 7, 8, by decide, by decide, by decide, prime_409, prime_431, prime_439⟩
private theorem exists_404 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (404 + k₁ * (k₁ + 1) / 2).Prime ∧ (404 + k₂ * (k₂ + 1) / 2).Prime ∧
      (404 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 9, 14, by decide, by decide, by decide, prime_419, prime_449, prime_509⟩
private theorem exists_405 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (405 + k₁ * (k₁ + 1) / 2).Prime ∧ (405 + k₂ * (k₂ + 1) / 2).Prime ∧
      (405 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 16, 28, by decide, by decide, by decide, prime_433, prime_541, prime_811⟩
private theorem exists_406 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (406 + k₁ * (k₁ + 1) / 2).Prime ∧ (406 + k₂ * (k₂ + 1) / 2).Prime ∧
      (406 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 10, by decide, by decide, by decide, prime_409, prime_421, prime_461⟩
private theorem exists_407 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (407 + k₁ * (k₁ + 1) / 2).Prime ∧ (407 + k₂ * (k₂ + 1) / 2).Prime ∧
      (407 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 20, 23, by decide, by decide, by decide, prime_443, prime_617, prime_683⟩
private theorem exists_408 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (408 + k₁ * (k₁ + 1) / 2).Prime ∧ (408 + k₂ * (k₂ + 1) / 2).Prime ∧
      (408 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 10, 13, by decide, by decide, by decide, prime_409, prime_463, prime_499⟩
private theorem exists_409 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (409 + k₁ * (k₁ + 1) / 2).Prime ∧ (409 + k₂ * (k₂ + 1) / 2).Prime ∧
      (409 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 12, 19, by decide, by decide, by decide, prime_419, prime_487, prime_599⟩
private theorem exists_410 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (410 + k₁ * (k₁ + 1) / 2).Prime ∧ (410 + k₂ * (k₂ + 1) / 2).Prime ∧
      (410 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨6, 17, 21, by decide, by decide, by decide, prime_431, prime_563, prime_641⟩
private theorem exists_411 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (411 + k₁ * (k₁ + 1) / 2).Prime ∧ (411 + k₂ * (k₂ + 1) / 2).Prime ∧
      (411 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 16, by decide, by decide, by decide, prime_421, prime_439, prime_547⟩
private theorem exists_412 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (412 + k₁ * (k₁ + 1) / 2).Prime ∧ (412 + k₂ * (k₂ + 1) / 2).Prime ∧
      (412 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨6, 9, 10, by decide, by decide, by decide, prime_433, prime_457, prime_467⟩
private theorem exists_413 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (413 + k₁ * (k₁ + 1) / 2).Prime ∧ (413 + k₂ * (k₂ + 1) / 2).Prime ∧
      (413 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, prime_419, prime_449, prime_479⟩
private theorem exists_414 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (414 + k₁ * (k₁ + 1) / 2).Prime ∧ (414 + k₂ * (k₂ + 1) / 2).Prime ∧
      (414 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨25, 34, 37, by decide, by decide, by decide, prime_739, prime_1009, prime_1117⟩
private theorem exists_415 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (415 + k₁ * (k₁ + 1) / 2).Prime ∧ (415 + k₂ * (k₂ + 1) / 2).Prime ∧
      (415 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 7, 23, by decide, by decide, by decide, prime_421, prime_443, prime_691⟩
private theorem exists_416 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (416 + k₁ * (k₁ + 1) / 2).Prime ∧ (416 + k₂ * (k₂ + 1) / 2).Prime ∧
      (416 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 9, by decide, by decide, by decide, prime_419, prime_431, prime_461⟩
private theorem exists_417 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (417 + k₁ * (k₁ + 1) / 2).Prime ∧ (417 + k₂ * (k₂ + 1) / 2).Prime ∧
      (417 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨19, 28, 40, by decide, by decide, by decide, prime_607, prime_823, prime_1237⟩
private theorem exists_418 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (418 + k₁ * (k₁ + 1) / 2).Prime ∧ (418 + k₂ * (k₂ + 1) / 2).Prime ∧
      (418 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 2, 5, by decide, by decide, by decide, prime_419, prime_421, prime_433⟩
private theorem exists_419 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (419 + k₁ * (k₁ + 1) / 2).Prime ∧ (419 + k₂ * (k₂ + 1) / 2).Prime ∧
      (419 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨24, 27, 32, by decide, by decide, by decide, prime_719, prime_797, prime_947⟩
private theorem exists_420 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (420 + k₁ * (k₁ + 1) / 2).Prime ∧ (420 + k₂ * (k₂ + 1) / 2).Prime ∧
      (420 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 22, 37, by decide, by decide, by decide, prime_421, prime_673, prime_1123⟩
private theorem exists_421 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (421 + k₁ * (k₁ + 1) / 2).Prime ∧ (421 + k₂ * (k₂ + 1) / 2).Prime ∧
      (421 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 8, by decide, by decide, by decide, prime_431, prime_449, prime_457⟩
private theorem exists_422 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (422 + k₁ * (k₁ + 1) / 2).Prime ∧ (422 + k₂ * (k₂ + 1) / 2).Prime ∧
      (422 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨6, 9, 18, by decide, by decide, by decide, prime_443, prime_467, prime_593⟩
private theorem exists_423 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (423 + k₁ * (k₁ + 1) / 2).Prime ∧ (423 + k₂ * (k₂ + 1) / 2).Prime ∧
      (423 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 19, 28, by decide, by decide, by decide, prime_433, prime_613, prime_829⟩
private theorem exists_424 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (424 + k₁ * (k₁ + 1) / 2).Prime ∧ (424 + k₂ * (k₂ + 1) / 2).Prime ∧
      (424 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 10, 17, by decide, by decide, by decide, prime_439, prime_479, prime_577⟩
private theorem exists_425 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (425 + k₁ * (k₁ + 1) / 2).Prime ∧ (425 + k₂ * (k₂ + 1) / 2).Prime ∧
      (425 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, prime_431, prime_461, prime_491⟩
private theorem exists_426 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (426 + k₁ * (k₁ + 1) / 2).Prime ∧ (426 + k₂ * (k₂ + 1) / 2).Prime ∧
      (426 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨25, 34, 37, by decide, by decide, by decide, prime_751, prime_1021, prime_1129⟩
private theorem exists_427 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (427 + k₁ * (k₁ + 1) / 2).Prime ∧ (427 + k₂ * (k₂ + 1) / 2).Prime ∧
      (427 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 15, by decide, by decide, by decide, prime_433, prime_463, prime_547⟩
private theorem exists_428 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (428 + k₁ * (k₁ + 1) / 2).Prime ∧ (428 + k₂ * (k₂ + 1) / 2).Prime ∧
      (428 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 6, by decide, by decide, by decide, prime_431, prime_443, prime_449⟩
private theorem exists_429 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (429 + k₁ * (k₁ + 1) / 2).Prime ∧ (429 + k₂ * (k₂ + 1) / 2).Prime ∧
      (429 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 19, by decide, by decide, by decide, prime_439, prime_457, prime_619⟩
private theorem exists_430 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (430 + k₁ * (k₁ + 1) / 2).Prime ∧ (430 + k₂ * (k₂ + 1) / 2).Prime ∧
      (430 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 2, 13, by decide, by decide, by decide, prime_431, prime_433, prime_521⟩
private theorem exists_431 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (431 + k₁ * (k₁ + 1) / 2).Prime ∧ (431 + k₂ * (k₂ + 1) / 2).Prime ∧
      (431 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨8, 12, 20, by decide, by decide, by decide, prime_467, prime_509, prime_641⟩
private theorem exists_432 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (432 + k₁ * (k₁ + 1) / 2).Prime ∧ (432 + k₂ * (k₂ + 1) / 2).Prime ∧
      (432 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 10, 13, by decide, by decide, by decide, prime_433, prime_487, prime_523⟩
private theorem exists_433 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (433 + k₁ * (k₁ + 1) / 2).Prime ∧ (433 + k₂ * (k₂ + 1) / 2).Prime ∧
      (433 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 4, 7, by decide, by decide, by decide, prime_439, prime_443, prime_461⟩
private theorem exists_434 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (434 + k₁ * (k₁ + 1) / 2).Prime ∧ (434 + k₂ * (k₂ + 1) / 2).Prime ∧
      (434 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨5, 9, 17, by decide, by decide, by decide, prime_449, prime_479, prime_587⟩
private theorem exists_435 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (435 + k₁ * (k₁ + 1) / 2).Prime ∧ (435 + k₂ * (k₂ + 1) / 2).Prime ∧
      (435 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨7, 16, 43, by decide, by decide, by decide, prime_463, prime_571, prime_1381⟩
private theorem exists_436 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (436 + k₁ * (k₁ + 1) / 2).Prime ∧ (436 + k₂ * (k₂ + 1) / 2).Prime ∧
      (436 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 10, by decide, by decide, by decide, prime_439, prime_457, prime_491⟩
private theorem exists_437 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (437 + k₁ * (k₁ + 1) / 2).Prime ∧ (437 + k₂ * (k₂ + 1) / 2).Prime ∧
      (437 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 11, 15, by decide, by decide, by decide, prime_443, prime_503, prime_557⟩
private theorem exists_438 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (438 + k₁ * (k₁ + 1) / 2).Prime ∧ (438 + k₂ * (k₂ + 1) / 2).Prime ∧
      (438 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 22, 34, by decide, by decide, by decide, prime_439, prime_691, prime_1033⟩
private theorem exists_439 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (439 + k₁ * (k₁ + 1) / 2).Prime ∧ (439 + k₂ * (k₂ + 1) / 2).Prime ∧
      (439 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 7, 24, by decide, by decide, by decide, prime_449, prime_467, prime_739⟩
private theorem exists_440 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (440 + k₁ * (k₁ + 1) / 2).Prime ∧ (440 + k₂ * (k₂ + 1) / 2).Prime ∧
      (440 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 6, 17, by decide, by decide, by decide, prime_443, prime_461, prime_593⟩
private theorem exists_441 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (441 + k₁ * (k₁ + 1) / 2).Prime ∧ (441 + k₂ * (k₂ + 1) / 2).Prime ∧
      (441 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨16, 19, 31, by decide, by decide, by decide, prime_577, prime_631, prime_937⟩
private theorem exists_442 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (442 + k₁ * (k₁ + 1) / 2).Prime ∧ (442 + k₂ * (k₂ + 1) / 2).Prime ∧
      (442 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 5, 6, by decide, by decide, by decide, prime_443, prime_457, prime_463⟩
private theorem exists_443 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (443 + k₁ * (k₁ + 1) / 2).Prime ∧ (443 + k₂ * (k₂ + 1) / 2).Prime ∧
      (443 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨3, 8, 11, by decide, by decide, by decide, prime_449, prime_479, prime_509⟩
private theorem exists_444 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (444 + k₁ * (k₁ + 1) / 2).Prime ∧ (444 + k₂ * (k₂ + 1) / 2).Prime ∧
      (444 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨10, 25, 34, by decide, by decide, by decide, prime_499, prime_769, prime_1039⟩
private theorem exists_445 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (445 + k₁ * (k₁ + 1) / 2).Prime ∧ (445 + k₂ * (k₂ + 1) / 2).Prime ∧
      (445 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨12, 27, 31, by decide, by decide, by decide, prime_523, prime_823, prime_941⟩
private theorem exists_446 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (446 + k₁ * (k₁ + 1) / 2).Prime ∧ (446 + k₂ * (k₂ + 1) / 2).Prime ∧
      (446 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨2, 5, 6, by decide, by decide, by decide, prime_449, prime_461, prime_467⟩
private theorem exists_447 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (447 + k₁ * (k₁ + 1) / 2).Prime ∧ (447 + k₂ * (k₂ + 1) / 2).Prime ∧
      (447 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨4, 28, 55, by decide, by decide, by decide, prime_457, prime_853, prime_1987⟩
private theorem exists_448 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (448 + k₁ * (k₁ + 1) / 2).Prime ∧ (448 + k₂ * (k₂ + 1) / 2).Prime ∧
      (448 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨1, 5, 10, by decide, by decide, by decide, prime_449, prime_463, prime_503⟩
private theorem exists_449 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (449 + k₁ * (k₁ + 1) / 2).Prime ∧ (449 + k₂ * (k₂ + 1) / 2).Prime ∧
      (449 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨15, 20, 27, by decide, by decide, by decide, prime_569, prime_659, prime_827⟩
private theorem exists_450 :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (450 + k₁ * (k₁ + 1) / 2).Prime ∧ (450 + k₂ * (k₂ + 1) / 2).Prime ∧
      (450 + k₃ * (k₃ + 1) / 2).Prime := by
  refine ⟨13, 37, 46, by decide, by decide, by decide, prime_541, prime_1153, prime_1531⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h1n : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h1n
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1n
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h1n
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h1n
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h1n
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h1n
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h1n
  exact exists_block_441_450 n hcut441 hhi h1n

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 ≤ n →
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
      (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 ≤ n →
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧
      (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧
      (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN h1n
  exact exists_of_range n hn hN h1n

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a249113_R1_H2_R1

