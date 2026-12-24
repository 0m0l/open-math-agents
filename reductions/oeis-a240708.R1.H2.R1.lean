import OMAReductions.R_oeis_a240708_R1
import Mathlib

open OMA.S_oeis_a240708

/-
  Every n with 300 < n ≤ 450 is such that 2n is a sum of two A240699 primes.
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a240708_R1_H2_R1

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
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_743 : Nat.Prime 743 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_761 : Nat.Prime 761 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_821 : Nat.Prime 821 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_827 : Nat.Prime 827 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_887 : Nat.Prime 887 := by norm_num

private theorem exists_301 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 301 := by
  refine ⟨3, 599, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_599, ⟨2, by decide, Or.inl prime_601⟩⟩, by decide⟩
private theorem exists_302 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 302 := by
  refine ⟨3, 601, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_601, ⟨2, by decide, Or.inr ⟨by decide, prime_599⟩⟩⟩, by decide⟩
private theorem exists_303 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 303 := by
  refine ⟨5, 601, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_601, ⟨2, by decide, Or.inr ⟨by decide, prime_599⟩⟩⟩, by decide⟩
private theorem exists_304 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 304 := by
  refine ⟨7, 601, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_601, ⟨2, by decide, Or.inr ⟨by decide, prime_599⟩⟩⟩, by decide⟩
private theorem exists_305 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 305 := by
  refine ⟨3, 607, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_607, ⟨6, by decide, Or.inl prime_613⟩⟩, by decide⟩
private theorem exists_306 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 306 := by
  refine ⟨5, 607, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_607, ⟨6, by decide, Or.inl prime_613⟩⟩, by decide⟩
private theorem exists_307 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 307 := by
  refine ⟨7, 607, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_607, ⟨6, by decide, Or.inl prime_613⟩⟩, by decide⟩
private theorem exists_308 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 308 := by
  refine ⟨3, 613, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_613, ⟨4, by decide, Or.inl prime_617⟩⟩, by decide⟩
private theorem exists_309 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 309 := by
  refine ⟨5, 613, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_613, ⟨4, by decide, Or.inl prime_617⟩⟩, by decide⟩
private theorem exists_310 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 310 := by
  refine ⟨3, 617, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_617, ⟨2, by decide, Or.inl prime_619⟩⟩, by decide⟩
private theorem exists_311 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 311 := by
  refine ⟨3, 619, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_312 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 312 := by
  refine ⟨5, 619, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_313 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 313 := by
  refine ⟨7, 619, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_314 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 314 := by
  refine ⟨11, 617, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_617, ⟨2, by decide, Or.inl prime_619⟩⟩, by decide⟩
private theorem exists_315 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 315 := by
  refine ⟨11, 619, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_316 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 316 := by
  refine ⟨13, 619, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_317 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 317 := by
  refine ⟨17, 617, ⟨prime_17, ⟨2, by decide, Or.inl prime_19⟩⟩, ⟨prime_617, ⟨2, by decide, Or.inl prime_619⟩⟩, by decide⟩
private theorem exists_318 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 318 := by
  refine ⟨17, 619, ⟨prime_17, ⟨2, by decide, Or.inl prime_19⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_319 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 319 := by
  refine ⟨19, 619, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_320 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 320 := by
  refine ⟨23, 617, ⟨prime_23, ⟨4, by decide, Or.inr ⟨by decide, prime_19⟩⟩⟩, ⟨prime_617, ⟨2, by decide, Or.inl prime_619⟩⟩, by decide⟩
private theorem exists_321 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 321 := by
  refine ⟨23, 619, ⟨prime_23, ⟨4, by decide, Or.inr ⟨by decide, prime_19⟩⟩⟩, ⟨prime_619, ⟨2, by decide, Or.inr ⟨by decide, prime_617⟩⟩⟩, by decide⟩
private theorem exists_322 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 322 := by
  refine ⟨3, 641, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_641, ⟨2, by decide, Or.inl prime_643⟩⟩, by decide⟩
private theorem exists_323 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 323 := by
  refine ⟨3, 643, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_643, ⟨2, by decide, Or.inr ⟨by decide, prime_641⟩⟩⟩, by decide⟩
private theorem exists_324 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 324 := by
  refine ⟨5, 643, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_643, ⟨2, by decide, Or.inr ⟨by decide, prime_641⟩⟩⟩, by decide⟩
private theorem exists_325 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 325 := by
  refine ⟨3, 647, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_647, ⟨4, by decide, Or.inr ⟨by decide, prime_643⟩⟩⟩, by decide⟩
private theorem exists_326 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 326 := by
  refine ⟨5, 647, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_647, ⟨4, by decide, Or.inr ⟨by decide, prime_643⟩⟩⟩, by decide⟩
private theorem exists_327 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 327 := by
  refine ⟨7, 647, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_647, ⟨4, by decide, Or.inr ⟨by decide, prime_643⟩⟩⟩, by decide⟩
private theorem exists_328 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 328 := by
  refine ⟨3, 653, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_653, ⟨6, by decide, Or.inl prime_659⟩⟩, by decide⟩
private theorem exists_329 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 329 := by
  refine ⟨5, 653, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_653, ⟨6, by decide, Or.inl prime_659⟩⟩, by decide⟩
private theorem exists_330 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 330 := by
  refine ⟨7, 653, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_653, ⟨6, by decide, Or.inl prime_659⟩⟩, by decide⟩
private theorem exists_331 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 331 := by
  refine ⟨3, 659, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_659, ⟨2, by decide, Or.inl prime_661⟩⟩, by decide⟩
private theorem exists_332 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 332 := by
  refine ⟨3, 661, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_333 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 333 := by
  refine ⟨5, 661, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_334 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 334 := by
  refine ⟨7, 661, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_335 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 335 := by
  refine ⟨11, 659, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_659, ⟨2, by decide, Or.inl prime_661⟩⟩, by decide⟩
private theorem exists_336 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 336 := by
  refine ⟨11, 661, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_337 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 337 := by
  refine ⟨13, 661, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_338 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 338 := by
  refine ⟨3, 673, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_673, ⟨4, by decide, Or.inl prime_677⟩⟩, by decide⟩
private theorem exists_339 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 339 := by
  refine ⟨5, 673, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_673, ⟨4, by decide, Or.inl prime_677⟩⟩, by decide⟩
private theorem exists_340 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 340 := by
  refine ⟨3, 677, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_677, ⟨4, by decide, Or.inr ⟨by decide, prime_673⟩⟩⟩, by decide⟩
private theorem exists_341 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 341 := by
  refine ⟨5, 677, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_677, ⟨4, by decide, Or.inr ⟨by decide, prime_673⟩⟩⟩, by decide⟩
private theorem exists_342 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 342 := by
  refine ⟨7, 677, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_677, ⟨4, by decide, Or.inr ⟨by decide, prime_673⟩⟩⟩, by decide⟩
private theorem exists_343 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 343 := by
  refine ⟨3, 683, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_344 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 344 := by
  refine ⟨5, 683, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_345 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 345 := by
  refine ⟨7, 683, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_346 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 346 := by
  refine ⟨19, 673, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_673, ⟨4, by decide, Or.inl prime_677⟩⟩, by decide⟩
private theorem exists_347 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 347 := by
  refine ⟨11, 683, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_348 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 348 := by
  refine ⟨13, 683, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_349 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 349 := by
  refine ⟨37, 661, ⟨prime_37, ⟨4, by decide, Or.inl prime_41⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_350 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 350 := by
  refine ⟨17, 683, ⟨prime_17, ⟨2, by decide, Or.inl prime_19⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_351 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 351 := by
  refine ⟨19, 683, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_352 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 352 := by
  refine ⟨31, 673, ⟨prime_31, ⟨2, by decide, Or.inr ⟨by decide, prime_29⟩⟩⟩, ⟨prime_673, ⟨4, by decide, Or.inl prime_677⟩⟩, by decide⟩
private theorem exists_353 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 353 := by
  refine ⟨23, 683, ⟨prime_23, ⟨4, by decide, Or.inr ⟨by decide, prime_19⟩⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_354 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 354 := by
  refine ⟨31, 677, ⟨prime_31, ⟨2, by decide, Or.inr ⟨by decide, prime_29⟩⟩⟩, ⟨prime_677, ⟨4, by decide, Or.inr ⟨by decide, prime_673⟩⟩⟩, by decide⟩
private theorem exists_355 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 355 := by
  refine ⟨37, 673, ⟨prime_37, ⟨4, by decide, Or.inl prime_41⟩⟩, ⟨prime_673, ⟨4, by decide, Or.inl prime_677⟩⟩, by decide⟩
private theorem exists_356 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 356 := by
  refine ⟨29, 683, ⟨prime_29, ⟨2, by decide, Or.inl prime_31⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_357 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 357 := by
  refine ⟨31, 683, ⟨prime_31, ⟨2, by decide, Or.inr ⟨by decide, prime_29⟩⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_358 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 358 := by
  refine ⟨43, 673, ⟨prime_43, ⟨2, by decide, Or.inr ⟨by decide, prime_41⟩⟩⟩, ⟨prime_673, ⟨4, by decide, Or.inl prime_677⟩⟩, by decide⟩
private theorem exists_359 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 359 := by
  refine ⟨41, 677, ⟨prime_41, ⟨2, by decide, Or.inl prime_43⟩⟩, ⟨prime_677, ⟨4, by decide, Or.inr ⟨by decide, prime_673⟩⟩⟩, by decide⟩
private theorem exists_360 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 360 := by
  refine ⟨37, 683, ⟨prime_37, ⟨4, by decide, Or.inl prime_41⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_361 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 361 := by
  refine ⟨61, 661, ⟨prime_61, ⟨2, by decide, Or.inr ⟨by decide, prime_59⟩⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_362 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 362 := by
  refine ⟨41, 683, ⟨prime_41, ⟨2, by decide, Or.inl prime_43⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_363 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 363 := by
  refine ⟨43, 683, ⟨prime_43, ⟨2, by decide, Or.inr ⟨by decide, prime_41⟩⟩⟩, ⟨prime_683, ⟨6, by decide, Or.inr ⟨by decide, prime_677⟩⟩⟩, by decide⟩
private theorem exists_364 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 364 := by
  refine ⟨67, 661, ⟨prime_67, ⟨4, by decide, Or.inl prime_71⟩⟩, ⟨prime_661, ⟨2, by decide, Or.inr ⟨by decide, prime_659⟩⟩⟩, by decide⟩
private theorem exists_365 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 365 := by
  refine ⟨3, 727, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_727, ⟨6, by decide, Or.inl prime_733⟩⟩, by decide⟩
private theorem exists_366 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 366 := by
  refine ⟨5, 727, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_727, ⟨6, by decide, Or.inl prime_733⟩⟩, by decide⟩
private theorem exists_367 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 367 := by
  refine ⟨7, 727, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_727, ⟨6, by decide, Or.inl prime_733⟩⟩, by decide⟩
private theorem exists_368 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 368 := by
  refine ⟨3, 733, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_733, ⟨6, by decide, Or.inl prime_739⟩⟩, by decide⟩
private theorem exists_369 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 369 := by
  refine ⟨5, 733, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_733, ⟨6, by decide, Or.inl prime_739⟩⟩, by decide⟩
private theorem exists_370 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 370 := by
  refine ⟨7, 733, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_733, ⟨6, by decide, Or.inl prime_739⟩⟩, by decide⟩
private theorem exists_371 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 371 := by
  refine ⟨3, 739, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_739, ⟨4, by decide, Or.inl prime_743⟩⟩, by decide⟩
private theorem exists_372 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 372 := by
  refine ⟨5, 739, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_739, ⟨4, by decide, Or.inl prime_743⟩⟩, by decide⟩
private theorem exists_373 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 373 := by
  refine ⟨3, 743, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_743, ⟨4, by decide, Or.inr ⟨by decide, prime_739⟩⟩⟩, by decide⟩
private theorem exists_374 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 374 := by
  refine ⟨5, 743, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_743, ⟨4, by decide, Or.inr ⟨by decide, prime_739⟩⟩⟩, by decide⟩
private theorem exists_375 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 375 := by
  refine ⟨7, 743, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_743, ⟨4, by decide, Or.inr ⟨by decide, prime_739⟩⟩⟩, by decide⟩
private theorem exists_376 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 376 := by
  refine ⟨13, 739, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_739, ⟨4, by decide, Or.inl prime_743⟩⟩, by decide⟩
private theorem exists_377 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 377 := by
  refine ⟨3, 751, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_751, ⟨6, by decide, Or.inl prime_757⟩⟩, by decide⟩
private theorem exists_378 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 378 := by
  refine ⟨5, 751, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_751, ⟨6, by decide, Or.inl prime_757⟩⟩, by decide⟩
private theorem exists_379 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 379 := by
  refine ⟨7, 751, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_751, ⟨6, by decide, Or.inl prime_757⟩⟩, by decide⟩
private theorem exists_380 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 380 := by
  refine ⟨3, 757, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_757, ⟨4, by decide, Or.inl prime_761⟩⟩, by decide⟩
private theorem exists_381 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 381 := by
  refine ⟨5, 757, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_757, ⟨4, by decide, Or.inl prime_761⟩⟩, by decide⟩
private theorem exists_382 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 382 := by
  refine ⟨3, 761, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_761, ⟨4, by decide, Or.inr ⟨by decide, prime_757⟩⟩⟩, by decide⟩
private theorem exists_383 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 383 := by
  refine ⟨5, 761, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_761, ⟨4, by decide, Or.inr ⟨by decide, prime_757⟩⟩⟩, by decide⟩
private theorem exists_384 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 384 := by
  refine ⟨7, 761, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_761, ⟨4, by decide, Or.inr ⟨by decide, prime_757⟩⟩⟩, by decide⟩
private theorem exists_385 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 385 := by
  refine ⟨13, 757, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_757, ⟨4, by decide, Or.inl prime_761⟩⟩, by decide⟩
private theorem exists_386 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 386 := by
  refine ⟨3, 769, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_387 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 387 := by
  refine ⟨5, 769, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_388 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 388 := by
  refine ⟨3, 773, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_389 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 389 := by
  refine ⟨5, 773, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_390 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 390 := by
  refine ⟨7, 773, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_391 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 391 := by
  refine ⟨13, 769, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_392 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 392 := by
  refine ⟨11, 773, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_393 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 393 := by
  refine ⟨13, 773, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_394 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 394 := by
  refine ⟨19, 769, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_395 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 395 := by
  refine ⟨17, 773, ⟨prime_17, ⟨2, by decide, Or.inl prime_19⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_396 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 396 := by
  refine ⟨19, 773, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_397 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 397 := by
  refine ⟨37, 757, ⟨prime_37, ⟨4, by decide, Or.inl prime_41⟩⟩, ⟨prime_757, ⟨4, by decide, Or.inl prime_761⟩⟩, by decide⟩
private theorem exists_398 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 398 := by
  refine ⟨23, 773, ⟨prime_23, ⟨4, by decide, Or.inr ⟨by decide, prime_19⟩⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_399 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 399 := by
  refine ⟨29, 769, ⟨prime_29, ⟨2, by decide, Or.inl prime_31⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_400 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 400 := by
  refine ⟨31, 769, ⟨prime_31, ⟨2, by decide, Or.inr ⟨by decide, prime_29⟩⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_401 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 401 := by
  refine ⟨29, 773, ⟨prime_29, ⟨2, by decide, Or.inl prime_31⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_402 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 402 := by
  refine ⟨31, 773, ⟨prime_31, ⟨2, by decide, Or.inr ⟨by decide, prime_29⟩⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_403 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 403 := by
  refine ⟨37, 769, ⟨prime_37, ⟨4, by decide, Or.inl prime_41⟩⟩, ⟨prime_769, ⟨4, by decide, Or.inl prime_773⟩⟩, by decide⟩
private theorem exists_404 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 404 := by
  refine ⟨47, 761, ⟨prime_47, ⟨4, by decide, Or.inr ⟨by decide, prime_43⟩⟩⟩, ⟨prime_761, ⟨4, by decide, Or.inr ⟨by decide, prime_757⟩⟩⟩, by decide⟩
private theorem exists_405 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 405 := by
  refine ⟨37, 773, ⟨prime_37, ⟨4, by decide, Or.inl prime_41⟩⟩, ⟨prime_773, ⟨4, by decide, Or.inr ⟨by decide, prime_769⟩⟩⟩, by decide⟩
private theorem exists_406 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 406 := by
  refine ⟨3, 809, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_809, ⟨2, by decide, Or.inl prime_811⟩⟩, by decide⟩
private theorem exists_407 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 407 := by
  refine ⟨3, 811, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_811, ⟨2, by decide, Or.inr ⟨by decide, prime_809⟩⟩⟩, by decide⟩
private theorem exists_408 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 408 := by
  refine ⟨5, 811, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_811, ⟨2, by decide, Or.inr ⟨by decide, prime_809⟩⟩⟩, by decide⟩
private theorem exists_409 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 409 := by
  refine ⟨7, 811, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_811, ⟨2, by decide, Or.inr ⟨by decide, prime_809⟩⟩⟩, by decide⟩
private theorem exists_410 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 410 := by
  refine ⟨11, 809, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_809, ⟨2, by decide, Or.inl prime_811⟩⟩, by decide⟩
private theorem exists_411 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 411 := by
  refine ⟨11, 811, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_811, ⟨2, by decide, Or.inr ⟨by decide, prime_809⟩⟩⟩, by decide⟩
private theorem exists_412 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 412 := by
  refine ⟨3, 821, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_821, ⟨2, by decide, Or.inl prime_823⟩⟩, by decide⟩
private theorem exists_413 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 413 := by
  refine ⟨3, 823, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_823, ⟨2, by decide, Or.inr ⟨by decide, prime_821⟩⟩⟩, by decide⟩
private theorem exists_414 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 414 := by
  refine ⟨5, 823, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_823, ⟨2, by decide, Or.inr ⟨by decide, prime_821⟩⟩⟩, by decide⟩
private theorem exists_415 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 415 := by
  refine ⟨3, 827, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_827, ⟨2, by decide, Or.inl prime_829⟩⟩, by decide⟩
private theorem exists_416 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 416 := by
  refine ⟨3, 829, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_417 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 417 := by
  refine ⟨5, 829, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_418 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 418 := by
  refine ⟨7, 829, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_419 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 419 := by
  refine ⟨11, 827, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_827, ⟨2, by decide, Or.inl prime_829⟩⟩, by decide⟩
private theorem exists_420 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 420 := by
  refine ⟨11, 829, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_421 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 421 := by
  refine ⟨13, 829, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_422 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 422 := by
  refine ⟨17, 827, ⟨prime_17, ⟨2, by decide, Or.inl prime_19⟩⟩, ⟨prime_827, ⟨2, by decide, Or.inl prime_829⟩⟩, by decide⟩
private theorem exists_423 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 423 := by
  refine ⟨17, 829, ⟨prime_17, ⟨2, by decide, Or.inl prime_19⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_424 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 424 := by
  refine ⟨19, 829, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_425 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 425 := by
  refine ⟨23, 827, ⟨prime_23, ⟨4, by decide, Or.inr ⟨by decide, prime_19⟩⟩⟩, ⟨prime_827, ⟨2, by decide, Or.inl prime_829⟩⟩, by decide⟩
private theorem exists_426 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 426 := by
  refine ⟨23, 829, ⟨prime_23, ⟨4, by decide, Or.inr ⟨by decide, prime_19⟩⟩⟩, ⟨prime_829, ⟨2, by decide, Or.inr ⟨by decide, prime_827⟩⟩⟩, by decide⟩
private theorem exists_427 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 427 := by
  refine ⟨31, 823, ⟨prime_31, ⟨2, by decide, Or.inr ⟨by decide, prime_29⟩⟩⟩, ⟨prime_823, ⟨2, by decide, Or.inr ⟨by decide, prime_821⟩⟩⟩, by decide⟩
private theorem exists_428 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 428 := by
  refine ⟨3, 853, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_853, ⟨4, by decide, Or.inl prime_857⟩⟩, by decide⟩
private theorem exists_429 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 429 := by
  refine ⟨5, 853, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_853, ⟨4, by decide, Or.inl prime_857⟩⟩, by decide⟩
private theorem exists_430 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 430 := by
  refine ⟨3, 857, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_857, ⟨2, by decide, Or.inl prime_859⟩⟩, by decide⟩
private theorem exists_431 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 431 := by
  refine ⟨3, 859, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_859, ⟨2, by decide, Or.inr ⟨by decide, prime_857⟩⟩⟩, by decide⟩
private theorem exists_432 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 432 := by
  refine ⟨5, 859, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_859, ⟨2, by decide, Or.inr ⟨by decide, prime_857⟩⟩⟩, by decide⟩
private theorem exists_433 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 433 := by
  refine ⟨3, 863, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_863, ⟨4, by decide, Or.inr ⟨by decide, prime_859⟩⟩⟩, by decide⟩
private theorem exists_434 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 434 := by
  refine ⟨5, 863, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_863, ⟨4, by decide, Or.inr ⟨by decide, prime_859⟩⟩⟩, by decide⟩
private theorem exists_435 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 435 := by
  refine ⟨7, 863, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_863, ⟨4, by decide, Or.inr ⟨by decide, prime_859⟩⟩⟩, by decide⟩
private theorem exists_436 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 436 := by
  refine ⟨13, 859, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_859, ⟨2, by decide, Or.inr ⟨by decide, prime_857⟩⟩⟩, by decide⟩
private theorem exists_437 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 437 := by
  refine ⟨11, 863, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_863, ⟨4, by decide, Or.inr ⟨by decide, prime_859⟩⟩⟩, by decide⟩
private theorem exists_438 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 438 := by
  refine ⟨13, 863, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_863, ⟨4, by decide, Or.inr ⟨by decide, prime_859⟩⟩⟩, by decide⟩
private theorem exists_439 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 439 := by
  refine ⟨19, 859, ⟨prime_19, ⟨2, by decide, Or.inr ⟨by decide, prime_17⟩⟩⟩, ⟨prime_859, ⟨2, by decide, Or.inr ⟨by decide, prime_857⟩⟩⟩, by decide⟩
private theorem exists_440 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 440 := by
  refine ⟨3, 877, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_877, ⟨4, by decide, Or.inl prime_881⟩⟩, by decide⟩
private theorem exists_441 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 441 := by
  refine ⟨5, 877, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_877, ⟨4, by decide, Or.inl prime_881⟩⟩, by decide⟩
private theorem exists_442 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 442 := by
  refine ⟨3, 881, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_881, ⟨2, by decide, Or.inl prime_883⟩⟩, by decide⟩
private theorem exists_443 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 443 := by
  refine ⟨3, 883, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_883, ⟨2, by decide, Or.inr ⟨by decide, prime_881⟩⟩⟩, by decide⟩
private theorem exists_444 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 444 := by
  refine ⟨5, 883, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_883, ⟨2, by decide, Or.inr ⟨by decide, prime_881⟩⟩⟩, by decide⟩
private theorem exists_445 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 445 := by
  refine ⟨3, 887, ⟨prime_3, ⟨2, by decide, Or.inl prime_5⟩⟩, ⟨prime_887, ⟨4, by decide, Or.inr ⟨by decide, prime_883⟩⟩⟩, by decide⟩
private theorem exists_446 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 446 := by
  refine ⟨5, 887, ⟨prime_5, ⟨2, by decide, Or.inl prime_7⟩⟩, ⟨prime_887, ⟨4, by decide, Or.inr ⟨by decide, prime_883⟩⟩⟩, by decide⟩
private theorem exists_447 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 447 := by
  refine ⟨7, 887, ⟨prime_7, ⟨2, by decide, Or.inr ⟨by decide, prime_5⟩⟩⟩, ⟨prime_887, ⟨4, by decide, Or.inr ⟨by decide, prime_883⟩⟩⟩, by decide⟩
private theorem exists_448 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 448 := by
  refine ⟨13, 883, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_883, ⟨2, by decide, Or.inr ⟨by decide, prime_881⟩⟩⟩, by decide⟩
private theorem exists_449 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 449 := by
  refine ⟨11, 887, ⟨prime_11, ⟨2, by decide, Or.inl prime_13⟩⟩, ⟨prime_887, ⟨4, by decide, Or.inr ⟨by decide, prime_883⟩⟩⟩, by decide⟩
private theorem exists_450 :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * 450 := by
  refine ⟨13, 887, ⟨prime_13, ⟨2, by decide, Or.inr ⟨by decide, prime_11⟩⟩⟩, ⟨prime_887, ⟨4, by decide, Or.inr ⟨by decide, prime_883⟩⟩⟩, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h3 : 3 ≤ n) :
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h3
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h3
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h3
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h3
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h3
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h3
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h3
  exact exists_block_441_450 n hcut441 hhi h3

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 3 ≤ n →
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 3 ≤ n →
    ∃ p q : ℕ, IsA240699 p ∧ IsA240699 q ∧ p + q = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN h3
  exact exists_of_range n hn hN h3

theorem main : H1 → H2 → OMA.R_oeis_a240708_R1.H2 := by
  intro h1 h2 n hn h3
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h3
  · exact h1 n hn h h3

end OMA.R_oeis_a240708_R1_H2_R1

