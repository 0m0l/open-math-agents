import OMAReductions.R_oeis_a400541_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has an explicit Goldbach-style split 2 n = x + y
  in which both parts are primes, hence have odd big-omega. The leftover is the
  same odd-omega split for every n > 450.
-/

namespace OMA.R_oeis_a400541_R1_H2_R1

private theorem odd_omega_prime {p : ℕ} (hp : Nat.Prime p) :
    Odd (ArithmeticFunction.cardFactors p) := by
  rw [ArithmeticFunction.cardFactors_apply_prime hp]
  decide

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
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
private theorem prime_811 : Nat.Prime 811 := by norm_num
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 301 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 599, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_599⟩
private theorem exists_302 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 302 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 601, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_601⟩
private theorem exists_303 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 303 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 601, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_601⟩
private theorem exists_304 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 304 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 601, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_601⟩
private theorem exists_305 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 305 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 607, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_607⟩
private theorem exists_306 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 306 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 607, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_607⟩
private theorem exists_307 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 307 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 607, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_607⟩
private theorem exists_308 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 308 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 613, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_613⟩
private theorem exists_309 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 309 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 613, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_613⟩
private theorem exists_310 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 310 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 617, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_617⟩
private theorem exists_311 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 311 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_619⟩
private theorem exists_312 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 312 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 619, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_619⟩
private theorem exists_313 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 313 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_619⟩
private theorem exists_314 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 314 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 617, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_617⟩
private theorem exists_315 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 315 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 619, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_619⟩
private theorem exists_316 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 316 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 619, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_619⟩
private theorem exists_317 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 317 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 631, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_631⟩
private theorem exists_318 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 318 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 631, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_631⟩
private theorem exists_319 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 319 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 631, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_631⟩
private theorem exists_320 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 320 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨23, 617, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_23, odd_omega_prime prime_617⟩
private theorem exists_321 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 321 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 631, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_631⟩
private theorem exists_322 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 322 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 641, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_641⟩
private theorem exists_323 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 323 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 643, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_643⟩
private theorem exists_324 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 324 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 643, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_643⟩
private theorem exists_325 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 325 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 647, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_647⟩
private theorem exists_326 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 326 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 647, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_647⟩
private theorem exists_327 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 327 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 647, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_647⟩
private theorem exists_328 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 328 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 653, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_653⟩
private theorem exists_329 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 329 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 653, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_653⟩
private theorem exists_330 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 330 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 653, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_653⟩
private theorem exists_331 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 331 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 659, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_659⟩
private theorem exists_332 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 332 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 661, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_661⟩
private theorem exists_333 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 333 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 661, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_661⟩
private theorem exists_334 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 334 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 661, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_661⟩
private theorem exists_335 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 335 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 659, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_659⟩
private theorem exists_336 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 336 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 661, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_661⟩
private theorem exists_337 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 337 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 661, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_661⟩
private theorem exists_338 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 338 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 673, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_673⟩
private theorem exists_339 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 339 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 673, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_673⟩
private theorem exists_340 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 340 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 677, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_677⟩
private theorem exists_341 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 341 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 677, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_677⟩
private theorem exists_342 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 342 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 677, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_677⟩
private theorem exists_343 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 343 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 683, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_683⟩
private theorem exists_344 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 344 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 683, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_683⟩
private theorem exists_345 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 345 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 683, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_683⟩
private theorem exists_346 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 346 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 673, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_673⟩
private theorem exists_347 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 347 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 691, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_691⟩
private theorem exists_348 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 348 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 691, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_691⟩
private theorem exists_349 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 349 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 691, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_691⟩
private theorem exists_350 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 350 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨17, 683, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_17, odd_omega_prime prime_683⟩
private theorem exists_351 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 351 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 691, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_691⟩
private theorem exists_352 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 352 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 701, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_701⟩
private theorem exists_353 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 353 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 701, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_701⟩
private theorem exists_354 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 354 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 701, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_701⟩
private theorem exists_355 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 355 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 691, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_691⟩
private theorem exists_356 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 356 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 709, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_709⟩
private theorem exists_357 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 357 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 709, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_709⟩
private theorem exists_358 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 358 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 709, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_709⟩
private theorem exists_359 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 359 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨17, 701, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_17, odd_omega_prime prime_701⟩
private theorem exists_360 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 360 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 709, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_709⟩
private theorem exists_361 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 361 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 719, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_719⟩
private theorem exists_362 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 362 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 719, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_719⟩
private theorem exists_363 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 363 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 719, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_719⟩
private theorem exists_364 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 364 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 709, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_709⟩
private theorem exists_365 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 365 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 727, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_727⟩
private theorem exists_366 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 366 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 727, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_727⟩
private theorem exists_367 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 367 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 727, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_727⟩
private theorem exists_368 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 368 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 733, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_733⟩
private theorem exists_369 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 369 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 733, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_733⟩
private theorem exists_370 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 370 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 733, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_733⟩
private theorem exists_371 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 371 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 739, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_739⟩
private theorem exists_372 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 372 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 739, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_739⟩
private theorem exists_373 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 373 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 743, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_743⟩
private theorem exists_374 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 374 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 743, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_743⟩
private theorem exists_375 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 375 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 743, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_743⟩
private theorem exists_376 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 376 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 739, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_739⟩
private theorem exists_377 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 377 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 751, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_751⟩
private theorem exists_378 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 378 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 751, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_751⟩
private theorem exists_379 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 379 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 751, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_751⟩
private theorem exists_380 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 380 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 757, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_757⟩
private theorem exists_381 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 381 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 757, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_757⟩
private theorem exists_382 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 382 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 761, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_761⟩
private theorem exists_383 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 383 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 761, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_761⟩
private theorem exists_384 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 384 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 761, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_761⟩
private theorem exists_385 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 385 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 757, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_757⟩
private theorem exists_386 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 386 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 769, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_769⟩
private theorem exists_387 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 387 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 769, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_769⟩
private theorem exists_388 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 388 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 773, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_773⟩
private theorem exists_389 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 389 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 773, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_773⟩
private theorem exists_390 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 390 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 773, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_773⟩
private theorem exists_391 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 391 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 769, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_769⟩
private theorem exists_392 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 392 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 773, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_773⟩
private theorem exists_393 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 393 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 773, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_773⟩
private theorem exists_394 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 394 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 769, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_769⟩
private theorem exists_395 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 395 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 787, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_787⟩
private theorem exists_396 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 396 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 787, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_787⟩
private theorem exists_397 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 397 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 787, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_787⟩
private theorem exists_398 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 398 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨23, 773, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_23, odd_omega_prime prime_773⟩
private theorem exists_399 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 399 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 787, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_787⟩
private theorem exists_400 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 400 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 797, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_797⟩
private theorem exists_401 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 401 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 797, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_797⟩
private theorem exists_402 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 402 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 797, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_797⟩
private theorem exists_403 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 403 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 787, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_787⟩
private theorem exists_404 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 404 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 797, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_797⟩
private theorem exists_405 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 405 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 797, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_797⟩
private theorem exists_406 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 406 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 809, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_809⟩
private theorem exists_407 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 407 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 811, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_811⟩
private theorem exists_408 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 408 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 811, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_811⟩
private theorem exists_409 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 409 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 811, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_811⟩
private theorem exists_410 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 410 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 809, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_809⟩
private theorem exists_411 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 411 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 811, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_811⟩
private theorem exists_412 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 412 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 821, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_821⟩
private theorem exists_413 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 413 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 823, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_823⟩
private theorem exists_414 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 414 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 823, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_823⟩
private theorem exists_415 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 415 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 827, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_827⟩
private theorem exists_416 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 416 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 829, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_829⟩
private theorem exists_417 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 417 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 829, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_829⟩
private theorem exists_418 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 418 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 829, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_829⟩
private theorem exists_419 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 419 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 827, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_827⟩
private theorem exists_420 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 420 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 829, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_829⟩
private theorem exists_421 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 421 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 839, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_839⟩
private theorem exists_422 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 422 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 839, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_839⟩
private theorem exists_423 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 423 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 839, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_839⟩
private theorem exists_424 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 424 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 829, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_829⟩
private theorem exists_425 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 425 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 839, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_839⟩
private theorem exists_426 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 426 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 839, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_839⟩
private theorem exists_427 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 427 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨31, 823, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_31, odd_omega_prime prime_823⟩
private theorem exists_428 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 428 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 853, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_853⟩
private theorem exists_429 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 429 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 853, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_853⟩
private theorem exists_430 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 430 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 857, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_857⟩
private theorem exists_431 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 431 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 859, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_859⟩
private theorem exists_432 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 432 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 859, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_859⟩
private theorem exists_433 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 433 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 863, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_863⟩
private theorem exists_434 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 434 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 863, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_863⟩
private theorem exists_435 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 435 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 863, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_863⟩
private theorem exists_436 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 436 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 859, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_859⟩
private theorem exists_437 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 437 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 863, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_863⟩
private theorem exists_438 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 438 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 863, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_863⟩
private theorem exists_439 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 439 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨19, 859, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_19, odd_omega_prime prime_859⟩
private theorem exists_440 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 440 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 877, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_877⟩
private theorem exists_441 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 441 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 877, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_877⟩
private theorem exists_442 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 442 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 881, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_881⟩
private theorem exists_443 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 443 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 883, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_883⟩
private theorem exists_444 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 444 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 883, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_883⟩
private theorem exists_445 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 445 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨3, 887, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_3, odd_omega_prime prime_887⟩
private theorem exists_446 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 446 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨5, 887, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_5, odd_omega_prime prime_887⟩
private theorem exists_447 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 447 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨7, 887, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_7, odd_omega_prime prime_887⟩
private theorem exists_448 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 448 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 883, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_883⟩
private theorem exists_449 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 449 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨11, 887, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_11, odd_omega_prime prime_887⟩
private theorem exists_450 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * 450 ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) :=
  ⟨13, 887, by norm_num, by norm_num, by norm_num,
    odd_omega_prime prime_13, odd_omega_prime prime_887⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 2 ≤ n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 2 ≤ n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2 * n ∧
      Odd (ArithmeticFunction.cardFactors x) ∧ Odd (ArithmeticFunction.cardFactors y)

theorem H1_holds : H1 := by
  intro n hn hN _h2
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a400541_R1.H2 := by
  intro h1 h2 n hn hn2
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hn2
  · exact h1 n hn h hn2

end OMA.R_oeis_a400541_R1_H2_R1
