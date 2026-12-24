import OMAReductions.R_oeis_a276717_R1
import Mathlib

/-
  Every n with 300 < n ≤ 400 (automatically n ≠ 1331) has an explicit prime p and
  exponents x, k > 1 such that p + x ^ k = n ^ 2. The leftover is the same claim
  for every n > 400 with n ≠ 1331.
-/

namespace OMA.R_oeis_a276717_R1_H2_R1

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
private theorem prime_7057 : Nat.Prime 7057 := by norm_num
private theorem prime_66137 : Nat.Prime 66137 := by norm_num
private theorem prime_69247 : Nat.Prime 69247 := by norm_num
private theorem prime_91079 : Nat.Prime 91079 := by norm_num
private theorem prime_91801 : Nat.Prime 91801 := by norm_num
private theorem prime_92489 : Nat.Prime 92489 := by norm_num
private theorem prime_92809 : Nat.Prime 92809 := by norm_num
private theorem prime_93139 : Nat.Prime 93139 := by norm_num
private theorem prime_93683 : Nat.Prime 93683 := by norm_num
private theorem prime_94837 : Nat.Prime 94837 := by norm_num
private theorem prime_94993 : Nat.Prime 94993 := by norm_num
private theorem prime_97001 : Nat.Prime 97001 := by norm_num
private theorem prime_97961 : Nat.Prime 97961 := by norm_num
private theorem prime_98323 : Nat.Prime 98323 := by norm_num
private theorem prime_98713 : Nat.Prime 98713 := by norm_num
private theorem prime_99017 : Nat.Prime 99017 := by norm_num
private theorem prime_100999 : Nat.Prime 100999 := by norm_num
private theorem prime_101363 : Nat.Prime 101363 := by norm_num
private theorem prime_102881 : Nat.Prime 102881 := by norm_num
private theorem prime_104113 : Nat.Prime 104113 := by norm_num
private theorem prime_108233 : Nat.Prime 108233 := by norm_num
private theorem prime_108377 : Nat.Prime 108377 := by norm_num
private theorem prime_108893 : Nat.Prime 108893 := by norm_num
private theorem prime_109481 : Nat.Prime 109481 := by norm_num
private theorem prime_109873 : Nat.Prime 109873 := by norm_num
private theorem prime_110881 : Nat.Prime 110881 := by norm_num
private theorem prime_111431 : Nat.Prime 111431 := by norm_num
private theorem prime_112771 : Nat.Prime 112771 := by norm_num
private theorem prime_114217 : Nat.Prime 114217 := by norm_num
private theorem prime_114269 : Nat.Prime 114269 := by norm_num
private theorem prime_114643 : Nat.Prime 114643 := by norm_num
private theorem prime_116273 : Nat.Prime 116273 := by norm_num
private theorem prime_118211 : Nat.Prime 118211 := by norm_num
private theorem prime_118457 : Nat.Prime 118457 := by norm_num
private theorem prime_118903 : Nat.Prime 118903 := by norm_num
private theorem prime_119057 : Nat.Prime 119057 := by norm_num
private theorem prime_119773 : Nat.Prime 119773 := by norm_num
private theorem prime_120401 : Nat.Prime 120401 := by norm_num
private theorem prime_121169 : Nat.Prime 121169 := by norm_num
private theorem prime_124489 : Nat.Prime 124489 := by norm_num
private theorem prime_124601 : Nat.Prime 124601 := by norm_num
private theorem prime_126611 : Nat.Prime 126611 := by norm_num
private theorem prime_127669 : Nat.Prime 127669 := by norm_num
private theorem prime_128873 : Nat.Prime 128873 := by norm_num
private theorem prime_129313 : Nat.Prime 129313 := by norm_num
private theorem prime_130769 : Nat.Prime 130769 := by norm_num
private theorem prime_131497 : Nat.Prime 131497 := by norm_num
private theorem prime_133831 : Nat.Prime 133831 := by norm_num
private theorem prime_134093 : Nat.Prime 134093 := by norm_num
private theorem prime_135649 : Nat.Prime 135649 := by norm_num
private theorem prime_136501 : Nat.Prime 136501 := by norm_num
private theorem prime_137633 : Nat.Prime 137633 := by norm_num
private theorem prime_139121 : Nat.Prime 139121 := by norm_num
private theorem prime_139487 : Nat.Prime 139487 := by norm_num
private theorem prime_140401 : Nat.Prime 140401 := by norm_num
private theorem prime_140617 : Nat.Prime 140617 := by norm_num
private theorem prime_141497 : Nat.Prime 141497 := by norm_num
private theorem prime_142759 : Nat.Prime 142759 := by norm_num
private theorem prime_145897 : Nat.Prime 145897 := by norm_num
private theorem prime_146681 : Nat.Prime 146681 := by norm_num
private theorem prime_147331 : Nat.Prime 147331 := by norm_num
private theorem prime_149143 : Nat.Prime 149143 := by norm_num
private theorem prime_150517 : Nat.Prime 150517 := by norm_num
private theorem prime_150769 : Nat.Prime 150769 := by norm_num
private theorem prime_151153 : Nat.Prime 151153 := by norm_num
private theorem prime_153449 : Nat.Prime 153449 := by norm_num
private theorem prime_155087 : Nat.Prime 155087 := by norm_num
private theorem prime_155809 : Nat.Prime 155809 := by norm_num
private theorem prime_156691 : Nat.Prime 156691 := by norm_num
private theorem prime_157393 : Nat.Prime 157393 := by norm_num

private theorem exists_301 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 301 ^ 2 :=
  ⟨601, 300, 2, prime_601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 302 ^ 2 :=
  ⟨91079, 5, 3, prime_91079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 303 ^ 2 :=
  ⟨91801, 2, 3, prime_91801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 304 ^ 2 :=
  ⟨607, 303, 2, prime_607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 305 ^ 2 :=
  ⟨92809, 6, 3, prime_92809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 306 ^ 2 :=
  ⟨69247, 29, 3, prime_69247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 307 ^ 2 :=
  ⟨613, 306, 2, prime_613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 308 ^ 2 :=
  ⟨94837, 3, 3, prime_94837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 309 ^ 2 :=
  ⟨617, 308, 2, prime_617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 310 ^ 2 :=
  ⟨619, 309, 2, prime_619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 311 ^ 2 :=
  ⟨94993, 12, 3, prime_94993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 312 ^ 2 :=
  ⟨97001, 7, 3, prime_97001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 313 ^ 2 :=
  ⟨97961, 2, 3, prime_97961, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 314 ^ 2 :=
  ⟨93683, 17, 3, prime_93683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 315 ^ 2 :=
  ⟨98713, 8, 3, prime_98713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 316 ^ 2 :=
  ⟨631, 315, 2, prime_631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 317 ^ 2 :=
  ⟨92489, 20, 3, prime_92489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 318 ^ 2 :=
  ⟨100999, 5, 3, prime_100999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 319 ^ 2 :=
  ⟨99017, 14, 3, prime_99017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 320 ^ 2 :=
  ⟨93139, 21, 3, prime_93139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 321 ^ 2 :=
  ⟨641, 320, 2, prime_641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 322 ^ 2 :=
  ⟨643, 321, 2, prime_643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 323 ^ 2 :=
  ⟨104113, 6, 3, prime_104113, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 324 ^ 2 :=
  ⟨647, 323, 2, prime_647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 325 ^ 2 :=
  ⟨102881, 14, 3, prime_102881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 326 ^ 2 :=
  ⟨101363, 17, 3, prime_101363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 327 ^ 2 :=
  ⟨653, 326, 2, prime_653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 328 ^ 2 :=
  ⟨98323, 21, 3, prime_98323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 329 ^ 2 :=
  ⟨108233, 2, 3, prime_108233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 330 ^ 2 :=
  ⟨659, 329, 2, prime_659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 331 ^ 2 :=
  ⟨661, 330, 2, prime_661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 332 ^ 2 :=
  ⟨108893, 11, 3, prime_108893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 333 ^ 2 :=
  ⟨110881, 2, 3, prime_110881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 334 ^ 2 :=
  ⟨111431, 5, 3, prime_111431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 335 ^ 2 :=
  ⟨109481, 14, 3, prime_109481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 336 ^ 2 :=
  ⟨112771, 5, 3, prime_112771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 337 ^ 2 :=
  ⟨673, 336, 2, prime_673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 338 ^ 2 :=
  ⟨114217, 3, 3, prime_114217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 339 ^ 2 :=
  ⟨677, 338, 2, prime_677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 340 ^ 2 :=
  ⟨114269, 11, 3, prime_114269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 341 ^ 2 :=
  ⟨116273, 2, 3, prime_116273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 342 ^ 2 :=
  ⟨683, 341, 2, prime_683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 343 ^ 2 :=
  ⟨7057, 48, 3, prime_7057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 344 ^ 2 :=
  ⟨118211, 5, 3, prime_118211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 345 ^ 2 :=
  ⟨108377, 22, 3, prime_108377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 346 ^ 2 :=
  ⟨691, 345, 2, prime_691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 347 ^ 2 :=
  ⟨120401, 2, 3, prime_120401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 348 ^ 2 :=
  ⟨119773, 11, 3, prime_119773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 349 ^ 2 :=
  ⟨119057, 14, 3, prime_119057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 350 ^ 2 :=
  ⟨121169, 11, 3, prime_121169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 351 ^ 2 :=
  ⟨701, 350, 2, prime_701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 352 ^ 2 :=
  ⟨114643, 21, 3, prime_114643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 353 ^ 2 :=
  ⟨124601, 2, 3, prime_124601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 354 ^ 2 :=
  ⟨118457, 19, 3, prime_118457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 355 ^ 2 :=
  ⟨709, 354, 2, prime_709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 356 ^ 2 :=
  ⟨126611, 5, 3, prime_126611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 357 ^ 2 :=
  ⟨109873, 26, 3, prime_109873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 358 ^ 2 :=
  ⟨118903, 21, 3, prime_118903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 359 ^ 2 :=
  ⟨128873, 2, 3, prime_128873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 360 ^ 2 :=
  ⟨719, 359, 2, prime_719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 361 ^ 2 :=
  ⟨124489, 18, 3, prime_124489, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 362 ^ 2 :=
  ⟨127669, 15, 3, prime_127669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 363 ^ 2 :=
  ⟨130769, 10, 3, prime_130769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 364 ^ 2 :=
  ⟨727, 363, 2, prime_727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 365 ^ 2 :=
  ⟨131497, 12, 3, prime_131497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 366 ^ 2 :=
  ⟨133831, 5, 3, prime_133831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 367 ^ 2 :=
  ⟨733, 366, 2, prime_733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 368 ^ 2 :=
  ⟨134093, 11, 3, prime_134093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 369 ^ 2 :=
  ⟨135649, 8, 3, prime_135649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 370 ^ 2 :=
  ⟨739, 369, 2, prime_739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 371 ^ 2 :=
  ⟨137633, 2, 3, prime_137633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 372 ^ 2 :=
  ⟨743, 371, 2, prime_743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 373 ^ 2 :=
  ⟨139121, 2, 3, prime_139121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 374 ^ 2 :=
  ⟨136501, 15, 3, prime_136501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 375 ^ 2 :=
  ⟨140617, 2, 3, prime_140617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 376 ^ 2 :=
  ⟨751, 375, 2, prime_751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 377 ^ 2 :=
  ⟨140401, 12, 3, prime_140401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 378 ^ 2 :=
  ⟨142759, 5, 3, prime_142759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 379 ^ 2 :=
  ⟨757, 378, 2, prime_757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 380 ^ 2 :=
  ⟨139487, 17, 3, prime_139487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 381 ^ 2 :=
  ⟨761, 380, 2, prime_761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 382 ^ 2 :=
  ⟨145897, 3, 3, prime_145897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 383 ^ 2 :=
  ⟨146681, 2, 3, prime_146681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 384 ^ 2 :=
  ⟨147331, 5, 3, prime_147331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 385 ^ 2 :=
  ⟨769, 384, 2, prime_769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 386 ^ 2 :=
  ⟨129313, 27, 3, prime_129313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 387 ^ 2 :=
  ⟨773, 386, 2, prime_773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 388 ^ 2 :=
  ⟨150517, 3, 3, prime_150517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 389 ^ 2 :=
  ⟨66137, 44, 3, prime_66137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 390 ^ 2 :=
  ⟨150769, 11, 3, prime_150769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 391 ^ 2 :=
  ⟨151153, 12, 3, prime_151153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 392 ^ 2 :=
  ⟨141497, 23, 3, prime_141497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 393 ^ 2 :=
  ⟨153449, 10, 3, prime_153449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 394 ^ 2 :=
  ⟨787, 393, 2, prime_787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 395 ^ 2 :=
  ⟨155809, 6, 3, prime_155809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 396 ^ 2 :=
  ⟨156691, 5, 3, prime_156691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 397 ^ 2 :=
  ⟨157393, 6, 3, prime_157393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 398 ^ 2 :=
  ⟨149143, 21, 3, prime_149143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 399 ^ 2 :=
  ⟨797, 398, 2, prime_797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 400 ^ 2 :=
  ⟨155087, 17, 3, prime_155087, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 400) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  exact exists_block_381_400 n hcut381 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 400 → 2 < n → n ≠ 1331 →
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 2 < n → n ≠ 1331 →
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hn hN _h2 _hne
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1.H2 := by
  intro h1 h2 n hn hn2 hne
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hn2 hne
  · exact h1 n hn h hn2 hne

end OMA.R_oeis_a276717_R1_H2_R1
