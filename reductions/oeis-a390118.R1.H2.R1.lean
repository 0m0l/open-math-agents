import OMAReductions.R_oeis_a390118_R1
import Mathlib

/-
  Every n with 300 < n ≤ 400 has an explicit prime p and coefficient m in the
  allowed range such that m n + 1 = p ^ 2. The leftover is the same claim for
  every n > 400.
-/

namespace OMA.R_oeis_a390118_R1_H2_R1

private theorem prime_19 : Nat.Prime 19 := by norm_num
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
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1373 : Nat.Prime 1373 := by norm_num
private theorem prime_1493 : Nat.Prime 1493 := by norm_num
private theorem prime_1531 : Nat.Prime 1531 := by norm_num
private theorem prime_1669 : Nat.Prime 1669 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_1867 : Nat.Prime 1867 := by norm_num
private theorem prime_1877 : Nat.Prime 1877 := by norm_num
private theorem prime_1901 : Nat.Prime 1901 := by norm_num
private theorem prime_2081 : Nat.Prime 2081 := by norm_num
private theorem prime_2333 : Nat.Prime 2333 := by norm_num
private theorem prime_2381 : Nat.Prime 2381 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2887 : Nat.Prime 2887 := by norm_num
private theorem prime_3529 : Nat.Prime 3529 := by norm_num

private theorem exists_301 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (301 + 5) * (301 - 1) ∧ Nat.Prime p ∧ m * 301 + 1 = p ^ 2 :=
  ⟨1200, 601, by norm_num, by norm_num, prime_601, by norm_num⟩
private theorem exists_302 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (302 + 5) * (302 - 1) ∧ Nat.Prime p ∧ m * 302 + 1 = p ^ 2 :=
  ⟨2724, 907, by norm_num, by norm_num, prime_907, by norm_num⟩
private theorem exists_303 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (303 + 5) * (303 - 1) ∧ Nat.Prime p ∧ m * 303 + 1 = p ^ 2 :=
  ⟨1216, 607, by norm_num, by norm_num, prime_607, by norm_num⟩
private theorem exists_304 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (304 + 5) * (304 - 1) ∧ Nat.Prime p ∧ m * 304 + 1 = p ^ 2 :=
  ⟨42, 113, by norm_num, by norm_num, prime_113, by norm_num⟩
private theorem exists_305 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (305 + 5) * (305 - 1) ∧ Nat.Prime p ∧ m * 305 + 1 = p ^ 2 :=
  ⟨9576, 1709, by norm_num, by norm_num, prime_1709, by norm_num⟩
private theorem exists_306 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (306 + 5) * (306 - 1) ∧ Nat.Prime p ∧ m * 306 + 1 = p ^ 2 :=
  ⟨240, 271, by norm_num, by norm_num, prime_271, by norm_num⟩
private theorem exists_307 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (307 + 5) * (307 - 1) ∧ Nat.Prime p ∧ m * 307 + 1 = p ^ 2 :=
  ⟨1224, 613, by norm_num, by norm_num, prime_613, by norm_num⟩
private theorem exists_308 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (308 + 5) * (308 - 1) ∧ Nat.Prime p ∧ m * 308 + 1 = p ^ 2 :=
  ⟨6, 43, by norm_num, by norm_num, prime_43, by norm_num⟩
private theorem exists_309 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (309 + 5) * (309 - 1) ∧ Nat.Prime p ∧ m * 309 + 1 = p ^ 2 :=
  ⟨1232, 617, by norm_num, by norm_num, prime_617, by norm_num⟩
private theorem exists_310 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (310 + 5) * (310 - 1) ∧ Nat.Prime p ∧ m * 310 + 1 = p ^ 2 :=
  ⟨12, 61, by norm_num, by norm_num, prime_61, by norm_num⟩
private theorem exists_311 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (311 + 5) * (311 - 1) ∧ Nat.Prime p ∧ m * 311 + 1 = p ^ 2 :=
  ⟨11208, 1867, by norm_num, by norm_num, prime_1867, by norm_num⟩
private theorem exists_312 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (312 + 5) * (312 - 1) ∧ Nat.Prime p ∧ m * 312 + 1 = p ^ 2 :=
  ⟨9, 53, by norm_num, by norm_num, prime_53, by norm_num⟩
private theorem exists_313 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (313 + 5) * (313 - 1) ∧ Nat.Prime p ∧ m * 313 + 1 = p ^ 2 :=
  ⟨11256, 1877, by norm_num, by norm_num, prime_1877, by norm_num⟩
private theorem exists_314 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (314 + 5) * (314 - 1) ∧ Nat.Prime p ∧ m * 314 + 1 = p ^ 2 :=
  ⟨312, 313, by norm_num, by norm_num, prime_313, by norm_num⟩
private theorem exists_315 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (315 + 5) * (315 - 1) ∧ Nat.Prime p ∧ m * 315 + 1 = p ^ 2 :=
  ⟨16, 71, by norm_num, by norm_num, prime_71, by norm_num⟩
private theorem exists_316 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (316 + 5) * (316 - 1) ∧ Nat.Prime p ∧ m * 316 + 1 = p ^ 2 :=
  ⟨78, 157, by norm_num, by norm_num, prime_157, by norm_num⟩
private theorem exists_317 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (317 + 5) * (317 - 1) ∧ Nat.Prime p ∧ m * 317 + 1 = p ^ 2 :=
  ⟨11400, 1901, by norm_num, by norm_num, prime_1901, by norm_num⟩
private theorem exists_318 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (318 + 5) * (318 - 1) ∧ Nat.Prime p ∧ m * 318 + 1 = p ^ 2 :=
  ⟨36, 107, by norm_num, by norm_num, prime_107, by norm_num⟩
private theorem exists_319 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (319 + 5) * (319 - 1) ∧ Nat.Prime p ∧ m * 319 + 1 = p ^ 2 :=
  ⟨672, 463, by norm_num, by norm_num, prime_463, by norm_num⟩
private theorem exists_320 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (320 + 5) * (320 - 1) ∧ Nat.Prime p ∧ m * 320 + 1 = p ^ 2 :=
  ⟨3, 31, by norm_num, by norm_num, prime_31, by norm_num⟩
private theorem exists_321 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (321 + 5) * (321 - 1) ∧ Nat.Prime p ∧ m * 321 + 1 = p ^ 2 :=
  ⟨1280, 641, by norm_num, by norm_num, prime_641, by norm_num⟩
private theorem exists_322 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (322 + 5) * (322 - 1) ∧ Nat.Prime p ∧ m * 322 + 1 = p ^ 2 :=
  ⟨60, 139, by norm_num, by norm_num, prime_139, by norm_num⟩
private theorem exists_323 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (323 + 5) * (323 - 1) ∧ Nat.Prime p ∧ m * 323 + 1 = p ^ 2 :=
  ⟨1296, 647, by norm_num, by norm_num, prime_647, by norm_num⟩
private theorem exists_324 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (324 + 5) * (324 - 1) ∧ Nat.Prime p ∧ m * 324 + 1 = p ^ 2 :=
  ⟨82, 163, by norm_num, by norm_num, prime_163, by norm_num⟩
private theorem exists_325 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (325 + 5) * (325 - 1) ∧ Nat.Prime p ∧ m * 325 + 1 = p ^ 2 :=
  ⟨1104, 599, by norm_num, by norm_num, prime_599, by norm_num⟩
private theorem exists_326 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (326 + 5) * (326 - 1) ∧ Nat.Prime p ∧ m * 326 + 1 = p ^ 2 :=
  ⟨1308, 653, by norm_num, by norm_num, prime_653, by norm_num⟩
private theorem exists_327 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (327 + 5) * (327 - 1) ∧ Nat.Prime p ∧ m * 327 + 1 = p ^ 2 :=
  ⟨1304, 653, by norm_num, by norm_num, prime_653, by norm_num⟩
private theorem exists_328 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (328 + 5) * (328 - 1) ∧ Nat.Prime p ∧ m * 328 + 1 = p ^ 2 :=
  ⟨21, 83, by norm_num, by norm_num, prime_83, by norm_num⟩
private theorem exists_329 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (329 + 5) * (329 - 1) ∧ Nat.Prime p ∧ m * 329 + 1 = p ^ 2 :=
  ⟨240, 281, by norm_num, by norm_num, prime_281, by norm_num⟩
private theorem exists_330 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (330 + 5) * (330 - 1) ∧ Nat.Prime p ∧ m * 330 + 1 = p ^ 2 :=
  ⟨24, 89, by norm_num, by norm_num, prime_89, by norm_num⟩
private theorem exists_331 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (331 + 5) * (331 - 1) ∧ Nat.Prime p ∧ m * 331 + 1 = p ^ 2 :=
  ⟨1320, 661, by norm_num, by norm_num, prime_661, by norm_num⟩
private theorem exists_332 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (332 + 5) * (332 - 1) ∧ Nat.Prime p ∧ m * 332 + 1 = p ^ 2 :=
  ⟨84, 167, by norm_num, by norm_num, prime_167, by norm_num⟩
private theorem exists_333 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (333 + 5) * (333 - 1) ∧ Nat.Prime p ∧ m * 333 + 1 = p ^ 2 :=
  ⟨16, 73, by norm_num, by norm_num, prime_73, by norm_num⟩
private theorem exists_334 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (334 + 5) * (334 - 1) ∧ Nat.Prime p ∧ m * 334 + 1 = p ^ 2 :=
  ⟨8340, 1669, by norm_num, by norm_num, prime_1669, by norm_num⟩
private theorem exists_335 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (335 + 5) * (335 - 1) ∧ Nat.Prime p ∧ m * 335 + 1 = p ^ 2 :=
  ⟨216, 269, by norm_num, by norm_num, prime_269, by norm_num⟩
private theorem exists_336 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (336 + 5) * (336 - 1) ∧ Nat.Prime p ∧ m * 336 + 1 = p ^ 2 :=
  ⟨5, 41, by norm_num, by norm_num, prime_41, by norm_num⟩
private theorem exists_337 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (337 + 5) * (337 - 1) ∧ Nat.Prime p ∧ m * 337 + 1 = p ^ 2 :=
  ⟨1344, 673, by norm_num, by norm_num, prime_673, by norm_num⟩
private theorem exists_338 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (338 + 5) * (338 - 1) ∧ Nat.Prime p ∧ m * 338 + 1 = p ^ 2 :=
  ⟨336, 337, by norm_num, by norm_num, prime_337, by norm_num⟩
private theorem exists_339 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (339 + 5) * (339 - 1) ∧ Nat.Prime p ∧ m * 339 + 1 = p ^ 2 :=
  ⟨152, 227, by norm_num, by norm_num, prime_227, by norm_num⟩
private theorem exists_340 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (340 + 5) * (340 - 1) ∧ Nat.Prime p ∧ m * 340 + 1 = p ^ 2 :=
  ⟨30, 101, by norm_num, by norm_num, prime_101, by norm_num⟩
private theorem exists_341 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (341 + 5) * (341 - 1) ∧ Nat.Prime p ∧ m * 341 + 1 = p ^ 2 :=
  ⟨408, 373, by norm_num, by norm_num, prime_373, by norm_num⟩
private theorem exists_342 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (342 + 5) * (342 - 1) ∧ Nat.Prime p ∧ m * 342 + 1 = p ^ 2 :=
  ⟨4, 37, by norm_num, by norm_num, prime_37, by norm_num⟩
private theorem exists_343 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (343 + 5) * (343 - 1) ∧ Nat.Prime p ∧ m * 343 + 1 = p ^ 2 :=
  ⟨5496, 1373, by norm_num, by norm_num, prime_1373, by norm_num⟩
private theorem exists_344 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (344 + 5) * (344 - 1) ∧ Nat.Prime p ∧ m * 344 + 1 = p ^ 2 :=
  ⟨87, 173, by norm_num, by norm_num, prime_173, by norm_num⟩
private theorem exists_345 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (345 + 5) * (345 - 1) ∧ Nat.Prime p ∧ m * 345 + 1 = p ^ 2 :=
  ⟨56, 139, by norm_num, by norm_num, prime_139, by norm_num⟩
private theorem exists_346 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (346 + 5) * (346 - 1) ∧ Nat.Prime p ∧ m * 346 + 1 = p ^ 2 :=
  ⟨348, 347, by norm_num, by norm_num, prime_347, by norm_num⟩
private theorem exists_347 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (347 + 5) * (347 - 1) ∧ Nat.Prime p ∧ m * 347 + 1 = p ^ 2 :=
  ⟨12480, 2081, by norm_num, by norm_num, prime_2081, by norm_num⟩
private theorem exists_348 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (348 + 5) * (348 - 1) ∧ Nat.Prime p ∧ m * 348 + 1 = p ^ 2 :=
  ⟨10, 59, by norm_num, by norm_num, prime_59, by norm_num⟩
private theorem exists_349 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (349 + 5) * (349 - 1) ∧ Nat.Prime p ∧ m * 349 + 1 = p ^ 2 :=
  ⟨22320, 2791, by norm_num, by norm_num, prime_2791, by norm_num⟩
private theorem exists_350 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (350 + 5) * (350 - 1) ∧ Nat.Prime p ∧ m * 350 + 1 = p ^ 2 :=
  ⟨180, 251, by norm_num, by norm_num, prime_251, by norm_num⟩
private theorem exists_351 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (351 + 5) * (351 - 1) ∧ Nat.Prime p ∧ m * 351 + 1 = p ^ 2 :=
  ⟨8, 53, by norm_num, by norm_num, prime_53, by norm_num⟩
private theorem exists_352 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (352 + 5) * (352 - 1) ∧ Nat.Prime p ∧ m * 352 + 1 = p ^ 2 :=
  ⟨165, 241, by norm_num, by norm_num, prime_241, by norm_num⟩
private theorem exists_353 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (353 + 5) * (353 - 1) ∧ Nat.Prime p ∧ m * 353 + 1 = p ^ 2 :=
  ⟨35280, 3529, by norm_num, by norm_num, prime_3529, by norm_num⟩
private theorem exists_354 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (354 + 5) * (354 - 1) ∧ Nat.Prime p ∧ m * 354 + 1 = p ^ 2 :=
  ⟨352, 353, by norm_num, by norm_num, prime_353, by norm_num⟩
private theorem exists_355 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (355 + 5) * (355 - 1) ∧ Nat.Prime p ∧ m * 355 + 1 = p ^ 2 :=
  ⟨912, 569, by norm_num, by norm_num, prime_569, by norm_num⟩
private theorem exists_356 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (356 + 5) * (356 - 1) ∧ Nat.Prime p ∧ m * 356 + 1 = p ^ 2 :=
  ⟨90, 179, by norm_num, by norm_num, prime_179, by norm_num⟩
private theorem exists_357 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (357 + 5) * (357 - 1) ∧ Nat.Prime p ∧ m * 357 + 1 = p ^ 2 :=
  ⟨160, 239, by norm_num, by norm_num, prime_239, by norm_num⟩
private theorem exists_358 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (358 + 5) * (358 - 1) ∧ Nat.Prime p ∧ m * 358 + 1 = p ^ 2 :=
  ⟨360, 359, by norm_num, by norm_num, prime_359, by norm_num⟩
private theorem exists_359 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (359 + 5) * (359 - 1) ∧ Nat.Prime p ∧ m * 359 + 1 = p ^ 2 :=
  ⟨1440, 719, by norm_num, by norm_num, prime_719, by norm_num⟩
private theorem exists_360 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (360 + 5) * (360 - 1) ∧ Nat.Prime p ∧ m * 360 + 1 = p ^ 2 :=
  ⟨1, 19, by norm_num, by norm_num, prime_19, by norm_num⟩
private theorem exists_361 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (361 + 5) * (361 - 1) ∧ Nat.Prime p ∧ m * 361 + 1 = p ^ 2 :=
  ⟨23088, 2887, by norm_num, by norm_num, prime_2887, by norm_num⟩
private theorem exists_362 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (362 + 5) * (362 - 1) ∧ Nat.Prime p ∧ m * 362 + 1 = p ^ 2 :=
  ⟨3264, 1087, by norm_num, by norm_num, prime_1087, by norm_num⟩
private theorem exists_363 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (363 + 5) * (363 - 1) ∧ Nat.Prime p ∧ m * 363 + 1 = p ^ 2 :=
  ⟨160, 241, by norm_num, by norm_num, prime_241, by norm_num⟩
private theorem exists_364 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (364 + 5) * (364 - 1) ∧ Nat.Prime p ∧ m * 364 + 1 = p ^ 2 :=
  ⟨90, 181, by norm_num, by norm_num, prime_181, by norm_num⟩
private theorem exists_365 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (365 + 5) * (365 - 1) ∧ Nat.Prime p ∧ m * 365 + 1 = p ^ 2 :=
  ⟨528, 439, by norm_num, by norm_num, prime_439, by norm_num⟩
private theorem exists_366 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (366 + 5) * (366 - 1) ∧ Nat.Prime p ∧ m * 366 + 1 = p ^ 2 :=
  ⟨368, 367, by norm_num, by norm_num, prime_367, by norm_num⟩
private theorem exists_367 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (367 + 5) * (367 - 1) ∧ Nat.Prime p ∧ m * 367 + 1 = p ^ 2 :=
  ⟨1464, 733, by norm_num, by norm_num, prime_733, by norm_num⟩
private theorem exists_368 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (368 + 5) * (368 - 1) ∧ Nat.Prime p ∧ m * 368 + 1 = p ^ 2 :=
  ⟨6, 47, by norm_num, by norm_num, prime_47, by norm_num⟩
private theorem exists_369 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (369 + 5) * (369 - 1) ∧ Nat.Prime p ∧ m * 369 + 1 = p ^ 2 :=
  ⟨72, 163, by norm_num, by norm_num, prime_163, by norm_num⟩
private theorem exists_370 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (370 + 5) * (370 - 1) ∧ Nat.Prime p ∧ m * 370 + 1 = p ^ 2 :=
  ⟨60, 149, by norm_num, by norm_num, prime_149, by norm_num⟩
private theorem exists_371 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (371 + 5) * (371 - 1) ∧ Nat.Prime p ∧ m * 371 + 1 = p ^ 2 :=
  ⟨120, 211, by norm_num, by norm_num, prime_211, by norm_num⟩
private theorem exists_372 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (372 + 5) * (372 - 1) ∧ Nat.Prime p ∧ m * 372 + 1 = p ^ 2 :=
  ⟨10, 61, by norm_num, by norm_num, prime_61, by norm_num⟩
private theorem exists_373 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (373 + 5) * (373 - 1) ∧ Nat.Prime p ∧ m * 373 + 1 = p ^ 2 :=
  ⟨5976, 1493, by norm_num, by norm_num, prime_1493, by norm_num⟩
private theorem exists_374 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (374 + 5) * (374 - 1) ∧ Nat.Prime p ∧ m * 374 + 1 = p ^ 2 :=
  ⟨12, 67, by norm_num, by norm_num, prime_67, by norm_num⟩
private theorem exists_375 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (375 + 5) * (375 - 1) ∧ Nat.Prime p ∧ m * 375 + 1 = p ^ 2 :=
  ⟨168, 251, by norm_num, by norm_num, prime_251, by norm_num⟩
private theorem exists_376 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (376 + 5) * (376 - 1) ∧ Nat.Prime p ∧ m * 376 + 1 = p ^ 2 :=
  ⟨210, 281, by norm_num, by norm_num, prime_281, by norm_num⟩
private theorem exists_377 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (377 + 5) * (377 - 1) ∧ Nat.Prime p ∧ m * 377 + 1 = p ^ 2 :=
  ⟨144, 233, by norm_num, by norm_num, prime_233, by norm_num⟩
private theorem exists_378 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (378 + 5) * (378 - 1) ∧ Nat.Prime p ∧ m * 378 + 1 = p ^ 2 :=
  ⟨380, 379, by norm_num, by norm_num, prime_379, by norm_num⟩
private theorem exists_379 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (379 + 5) * (379 - 1) ∧ Nat.Prime p ∧ m * 379 + 1 = p ^ 2 :=
  ⟨1512, 757, by norm_num, by norm_num, prime_757, by norm_num⟩
private theorem exists_380 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (380 + 5) * (380 - 1) ∧ Nat.Prime p ∧ m * 380 + 1 = p ^ 2 :=
  ⟨60, 151, by norm_num, by norm_num, prime_151, by norm_num⟩
private theorem exists_381 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (381 + 5) * (381 - 1) ∧ Nat.Prime p ∧ m * 381 + 1 = p ^ 2 :=
  ⟨680, 509, by norm_num, by norm_num, prime_509, by norm_num⟩
private theorem exists_382 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (382 + 5) * (382 - 1) ∧ Nat.Prime p ∧ m * 382 + 1 = p ^ 2 :=
  ⟨384, 383, by norm_num, by norm_num, prime_383, by norm_num⟩
private theorem exists_383 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (383 + 5) * (383 - 1) ∧ Nat.Prime p ∧ m * 383 + 1 = p ^ 2 :=
  ⟨6120, 1531, by norm_num, by norm_num, prime_1531, by norm_num⟩
private theorem exists_384 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (384 + 5) * (384 - 1) ∧ Nat.Prime p ∧ m * 384 + 1 = p ^ 2 :=
  ⟨42, 127, by norm_num, by norm_num, prime_127, by norm_num⟩
private theorem exists_385 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (385 + 5) * (385 - 1) ∧ Nat.Prime p ∧ m * 385 + 1 = p ^ 2 :=
  ⟨456, 419, by norm_num, by norm_num, prime_419, by norm_num⟩
private theorem exists_386 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (386 + 5) * (386 - 1) ∧ Nat.Prime p ∧ m * 386 + 1 = p ^ 2 :=
  ⟨1548, 773, by norm_num, by norm_num, prime_773, by norm_num⟩
private theorem exists_387 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (387 + 5) * (387 - 1) ∧ Nat.Prime p ∧ m * 387 + 1 = p ^ 2 :=
  ⟨480, 431, by norm_num, by norm_num, prime_431, by norm_num⟩
private theorem exists_388 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (388 + 5) * (388 - 1) ∧ Nat.Prime p ∧ m * 388 + 1 = p ^ 2 :=
  ⟨96, 193, by norm_num, by norm_num, prime_193, by norm_num⟩
private theorem exists_389 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (389 + 5) * (389 - 1) ∧ Nat.Prime p ∧ m * 389 + 1 = p ^ 2 :=
  ⟨13992, 2333, by norm_num, by norm_num, prime_2333, by norm_num⟩
private theorem exists_390 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (390 + 5) * (390 - 1) ∧ Nat.Prime p ∧ m * 390 + 1 = p ^ 2 :=
  ⟨16, 79, by norm_num, by norm_num, prime_79, by norm_num⟩
private theorem exists_391 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (391 + 5) * (391 - 1) ∧ Nat.Prime p ∧ m * 391 + 1 = p ^ 2 :=
  ⟨48, 137, by norm_num, by norm_num, prime_137, by norm_num⟩
private theorem exists_392 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (392 + 5) * (392 - 1) ∧ Nat.Prime p ∧ m * 392 + 1 = p ^ 2 :=
  ⟨24, 97, by norm_num, by norm_num, prime_97, by norm_num⟩
private theorem exists_393 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (393 + 5) * (393 - 1) ∧ Nat.Prime p ∧ m * 393 + 1 = p ^ 2 :=
  ⟨176, 263, by norm_num, by norm_num, prime_263, by norm_num⟩
private theorem exists_394 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (394 + 5) * (394 - 1) ∧ Nat.Prime p ∧ m * 394 + 1 = p ^ 2 :=
  ⟨1572, 787, by norm_num, by norm_num, prime_787, by norm_num⟩
private theorem exists_395 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (395 + 5) * (395 - 1) ∧ Nat.Prime p ∧ m * 395 + 1 = p ^ 2 :=
  ⟨1008, 631, by norm_num, by norm_num, prime_631, by norm_num⟩
private theorem exists_396 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (396 + 5) * (396 - 1) ∧ Nat.Prime p ∧ m * 396 + 1 = p ^ 2 :=
  ⟨20, 89, by norm_num, by norm_num, prime_89, by norm_num⟩
private theorem exists_397 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (397 + 5) * (397 - 1) ∧ Nat.Prime p ∧ m * 397 + 1 = p ^ 2 :=
  ⟨14280, 2381, by norm_num, by norm_num, prime_2381, by norm_num⟩
private theorem exists_398 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (398 + 5) * (398 - 1) ∧ Nat.Prime p ∧ m * 398 + 1 = p ^ 2 :=
  ⟨396, 397, by norm_num, by norm_num, prime_397, by norm_num⟩
private theorem exists_399 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (399 + 5) * (399 - 1) ∧ Nat.Prime p ∧ m * 399 + 1 = p ^ 2 :=
  ⟨32, 113, by norm_num, by norm_num, prime_113, by norm_num⟩
private theorem exists_400 :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (400 + 5) * (400 - 1) ∧ Nat.Prime p ∧ m * 400 + 1 = p ^ 2 :=
  ⟨57, 151, by norm_num, by norm_num, prime_151, by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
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
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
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
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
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
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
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
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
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
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2 := by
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
  ∀ n : ℕ, 300 < n → n ≤ 400 → 1 < n →
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 1 < n →
    ∃ m p : ℕ, 0 < m ∧ m ≤ (n + 5) * (n - 1) ∧ Nat.Prime p ∧ m * n + 1 = p ^ 2

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a390118_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hn1
  · exact h1 n hn h hn1

end OMA.R_oeis_a390118_R1_H2_R1
