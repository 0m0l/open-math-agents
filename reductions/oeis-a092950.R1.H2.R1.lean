import OMAReductions.R_oeis_a092950_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has an explicit index j ≤ 2 (n - 1) at which
  seqVal n j is prime. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a092950_R1_H2_R1

open OMA.S_oeis_a092950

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
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_877 : Nat.Prime 877 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_883 : Nat.Prime 883 := by norm_num
private theorem prime_919 : Nat.Prime 919 := by norm_num
private theorem prime_929 : Nat.Prime 929 := by norm_num
private theorem prime_937 : Nat.Prime 937 := by norm_num
private theorem prime_941 : Nat.Prime 941 := by norm_num
private theorem prime_977 : Nat.Prime 977 := by norm_num
private theorem prime_1009 : Nat.Prime 1009 := by norm_num
private theorem prime_1021 : Nat.Prime 1021 := by norm_num
private theorem prime_1033 : Nat.Prime 1033 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1061 : Nat.Prime 1061 := by norm_num
private theorem prime_1109 : Nat.Prime 1109 := by norm_num
private theorem prime_1153 : Nat.Prime 1153 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num

private theorem exists_301 :
    ∃ j : ℕ, j ≤ 2 * (301 - 1) ∧ Nat.Prime (seqVal 301 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_307⟩
private theorem exists_302 :
    ∃ j : ℕ, j ≤ 2 * (302 - 1) ∧ Nat.Prime (seqVal 302 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_613⟩
private theorem exists_303 :
    ∃ j : ℕ, j ≤ 2 * (303 - 1) ∧ Nat.Prime (seqVal 303 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_607⟩
private theorem exists_304 :
    ∃ j : ℕ, j ≤ 2 * (304 - 1) ∧ Nat.Prime (seqVal 304 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_617⟩
private theorem exists_305 :
    ∃ j : ℕ, j ≤ 2 * (305 - 1) ∧ Nat.Prime (seqVal 305 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_307⟩
private theorem exists_306 :
    ∃ j : ℕ, j ≤ 2 * (306 - 1) ∧ Nat.Prime (seqVal 306 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_613⟩
private theorem exists_307 :
    ∃ j : ℕ, j ≤ 2 * (307 - 1) ∧ Nat.Prime (seqVal 307 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_307⟩
private theorem exists_308 :
    ∃ j : ℕ, j ≤ 2 * (308 - 1) ∧ Nat.Prime (seqVal 308 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_617⟩
private theorem exists_309 :
    ∃ j : ℕ, j ≤ 2 * (309 - 1) ∧ Nat.Prime (seqVal 309 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_619⟩
private theorem exists_310 :
    ∃ j : ℕ, j ≤ 2 * (310 - 1) ∧ Nat.Prime (seqVal 310 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_701⟩
private theorem exists_311 :
    ∃ j : ℕ, j ≤ 2 * (311 - 1) ∧ Nat.Prime (seqVal 311 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_311⟩
private theorem exists_312 :
    ∃ j : ℕ, j ≤ 2 * (312 - 1) ∧ Nat.Prime (seqVal 312 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_673⟩
private theorem exists_313 :
    ∃ j : ℕ, j ≤ 2 * (313 - 1) ∧ Nat.Prime (seqVal 313 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_313⟩
private theorem exists_314 :
    ∃ j : ℕ, j ≤ 2 * (314 - 1) ∧ Nat.Prime (seqVal 314 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_653⟩
private theorem exists_315 :
    ∃ j : ℕ, j ≤ 2 * (315 - 1) ∧ Nat.Prime (seqVal 315 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_631⟩
private theorem exists_316 :
    ∃ j : ℕ, j ≤ 2 * (316 - 1) ∧ Nat.Prime (seqVal 316 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_641⟩
private theorem exists_317 :
    ∃ j : ℕ, j ≤ 2 * (317 - 1) ∧ Nat.Prime (seqVal 317 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_317⟩
private theorem exists_318 :
    ∃ j : ℕ, j ≤ 2 * (318 - 1) ∧ Nat.Prime (seqVal 318 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_661⟩
private theorem exists_319 :
    ∃ j : ℕ, j ≤ 2 * (319 - 1) ∧ Nat.Prime (seqVal 319 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_647⟩
private theorem exists_320 :
    ∃ j : ℕ, j ≤ 2 * (320 - 1) ∧ Nat.Prime (seqVal 320 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_641⟩
private theorem exists_321 :
    ∃ j : ℕ, j ≤ 2 * (321 - 1) ∧ Nat.Prime (seqVal 321 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_643⟩
private theorem exists_322 :
    ∃ j : ℕ, j ≤ 2 * (322 - 1) ∧ Nat.Prime (seqVal 322 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_653⟩
private theorem exists_323 :
    ∃ j : ℕ, j ≤ 2 * (323 - 1) ∧ Nat.Prime (seqVal 323 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_647⟩
private theorem exists_324 :
    ∃ j : ℕ, j ≤ 2 * (324 - 1) ∧ Nat.Prime (seqVal 324 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_673⟩
private theorem exists_325 :
    ∃ j : ℕ, j ≤ 2 * (325 - 1) ∧ Nat.Prime (seqVal 325 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_331⟩
private theorem exists_326 :
    ∃ j : ℕ, j ≤ 2 * (326 - 1) ∧ Nat.Prime (seqVal 326 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_653⟩
private theorem exists_327 :
    ∃ j : ℕ, j ≤ 2 * (327 - 1) ∧ Nat.Prime (seqVal 327 j) :=
  ⟨8, by norm_num, by unfold seqVal; simpa using prime_347⟩
private theorem exists_328 :
    ∃ j : ℕ, j ≤ 2 * (328 - 1) ∧ Nat.Prime (seqVal 328 j) :=
  ⟨29, by norm_num, by unfold seqVal; simpa using prime_881⟩
private theorem exists_329 :
    ∃ j : ℕ, j ≤ 2 * (329 - 1) ∧ Nat.Prime (seqVal 329 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_659⟩
private theorem exists_330 :
    ∃ j : ℕ, j ≤ 2 * (330 - 1) ∧ Nat.Prime (seqVal 330 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_661⟩
private theorem exists_331 :
    ∃ j : ℕ, j ≤ 2 * (331 - 1) ∧ Nat.Prime (seqVal 331 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_331⟩
private theorem exists_332 :
    ∃ j : ℕ, j ≤ 2 * (332 - 1) ∧ Nat.Prime (seqVal 332 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_673⟩
private theorem exists_333 :
    ∃ j : ℕ, j ≤ 2 * (333 - 1) ∧ Nat.Prime (seqVal 333 j) :=
  ⟨8, by norm_num, by unfold seqVal; simpa using prime_353⟩
private theorem exists_334 :
    ∃ j : ℕ, j ≤ 2 * (334 - 1) ∧ Nat.Prime (seqVal 334 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_677⟩
private theorem exists_335 :
    ∃ j : ℕ, j ≤ 2 * (335 - 1) ∧ Nat.Prime (seqVal 335 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_337⟩
private theorem exists_336 :
    ∃ j : ℕ, j ≤ 2 * (336 - 1) ∧ Nat.Prime (seqVal 336 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_673⟩
private theorem exists_337 :
    ∃ j : ℕ, j ≤ 2 * (337 - 1) ∧ Nat.Prime (seqVal 337 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_337⟩
private theorem exists_338 :
    ∃ j : ℕ, j ≤ 2 * (338 - 1) ∧ Nat.Prime (seqVal 338 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_677⟩
private theorem exists_339 :
    ∃ j : ℕ, j ≤ 2 * (339 - 1) ∧ Nat.Prime (seqVal 339 j) :=
  ⟨8, by norm_num, by unfold seqVal; simpa using prime_359⟩
private theorem exists_340 :
    ∃ j : ℕ, j ≤ 2 * (340 - 1) ∧ Nat.Prime (seqVal 340 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_761⟩
private theorem exists_341 :
    ∃ j : ℕ, j ≤ 2 * (341 - 1) ∧ Nat.Prime (seqVal 341 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_683⟩
private theorem exists_342 :
    ∃ j : ℕ, j ≤ 2 * (342 - 1) ∧ Nat.Prime (seqVal 342 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_709⟩
private theorem exists_343 :
    ∃ j : ℕ, j ≤ 2 * (343 - 1) ∧ Nat.Prime (seqVal 343 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_349⟩
private theorem exists_344 :
    ∃ j : ℕ, j ≤ 2 * (344 - 1) ∧ Nat.Prime (seqVal 344 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_769⟩
private theorem exists_345 :
    ∃ j : ℕ, j ≤ 2 * (345 - 1) ∧ Nat.Prime (seqVal 345 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_691⟩
private theorem exists_346 :
    ∃ j : ℕ, j ≤ 2 * (346 - 1) ∧ Nat.Prime (seqVal 346 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_701⟩
private theorem exists_347 :
    ∃ j : ℕ, j ≤ 2 * (347 - 1) ∧ Nat.Prime (seqVal 347 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_347⟩
private theorem exists_348 :
    ∃ j : ℕ, j ≤ 2 * (348 - 1) ∧ Nat.Prime (seqVal 348 j) :=
  ⟨49, by norm_num, by unfold seqVal; simpa using prime_1321⟩
private theorem exists_349 :
    ∃ j : ℕ, j ≤ 2 * (349 - 1) ∧ Nat.Prime (seqVal 349 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_349⟩
private theorem exists_350 :
    ∃ j : ℕ, j ≤ 2 * (350 - 1) ∧ Nat.Prime (seqVal 350 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_701⟩
private theorem exists_351 :
    ∃ j : ℕ, j ≤ 2 * (351 - 1) ∧ Nat.Prime (seqVal 351 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_353⟩
private theorem exists_352 :
    ∃ j : ℕ, j ≤ 2 * (352 - 1) ∧ Nat.Prime (seqVal 352 j) :=
  ⟨29, by norm_num, by unfold seqVal; simpa using prime_929⟩
private theorem exists_353 :
    ∃ j : ℕ, j ≤ 2 * (353 - 1) ∧ Nat.Prime (seqVal 353 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_353⟩
private theorem exists_354 :
    ∃ j : ℕ, j ≤ 2 * (354 - 1) ∧ Nat.Prime (seqVal 354 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_709⟩
private theorem exists_355 :
    ∃ j : ℕ, j ≤ 2 * (355 - 1) ∧ Nat.Prime (seqVal 355 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_719⟩
private theorem exists_356 :
    ∃ j : ℕ, j ≤ 2 * (356 - 1) ∧ Nat.Prime (seqVal 356 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_761⟩
private theorem exists_357 :
    ∃ j : ℕ, j ≤ 2 * (357 - 1) ∧ Nat.Prime (seqVal 357 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_359⟩
private theorem exists_358 :
    ∃ j : ℕ, j ≤ 2 * (358 - 1) ∧ Nat.Prime (seqVal 358 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_797⟩
private theorem exists_359 :
    ∃ j : ℕ, j ≤ 2 * (359 - 1) ∧ Nat.Prime (seqVal 359 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_359⟩
private theorem exists_360 :
    ∃ j : ℕ, j ≤ 2 * (360 - 1) ∧ Nat.Prime (seqVal 360 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_769⟩
private theorem exists_361 :
    ∃ j : ℕ, j ≤ 2 * (361 - 1) ∧ Nat.Prime (seqVal 361 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_367⟩
private theorem exists_362 :
    ∃ j : ℕ, j ≤ 2 * (362 - 1) ∧ Nat.Prime (seqVal 362 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_733⟩
private theorem exists_363 :
    ∃ j : ℕ, j ≤ 2 * (363 - 1) ∧ Nat.Prime (seqVal 363 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_727⟩
private theorem exists_364 :
    ∃ j : ℕ, j ≤ 2 * (364 - 1) ∧ Nat.Prime (seqVal 364 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_809⟩
private theorem exists_365 :
    ∃ j : ℕ, j ≤ 2 * (365 - 1) ∧ Nat.Prime (seqVal 365 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_367⟩
private theorem exists_366 :
    ∃ j : ℕ, j ≤ 2 * (366 - 1) ∧ Nat.Prime (seqVal 366 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_733⟩
private theorem exists_367 :
    ∃ j : ℕ, j ≤ 2 * (367 - 1) ∧ Nat.Prime (seqVal 367 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_367⟩
private theorem exists_368 :
    ∃ j : ℕ, j ≤ 2 * (368 - 1) ∧ Nat.Prime (seqVal 368 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_761⟩
private theorem exists_369 :
    ∃ j : ℕ, j ≤ 2 * (369 - 1) ∧ Nat.Prime (seqVal 369 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_739⟩
private theorem exists_370 :
    ∃ j : ℕ, j ≤ 2 * (370 - 1) ∧ Nat.Prime (seqVal 370 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_821⟩
private theorem exists_371 :
    ∃ j : ℕ, j ≤ 2 * (371 - 1) ∧ Nat.Prime (seqVal 371 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_743⟩
private theorem exists_372 :
    ∃ j : ℕ, j ≤ 2 * (372 - 1) ∧ Nat.Prime (seqVal 372 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_769⟩
private theorem exists_373 :
    ∃ j : ℕ, j ≤ 2 * (373 - 1) ∧ Nat.Prime (seqVal 373 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_373⟩
private theorem exists_374 :
    ∃ j : ℕ, j ≤ 2 * (374 - 1) ∧ Nat.Prime (seqVal 374 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_757⟩
private theorem exists_375 :
    ∃ j : ℕ, j ≤ 2 * (375 - 1) ∧ Nat.Prime (seqVal 375 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_751⟩
private theorem exists_376 :
    ∃ j : ℕ, j ≤ 2 * (376 - 1) ∧ Nat.Prime (seqVal 376 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_761⟩
private theorem exists_377 :
    ∃ j : ℕ, j ≤ 2 * (377 - 1) ∧ Nat.Prime (seqVal 377 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_379⟩
private theorem exists_378 :
    ∃ j : ℕ, j ≤ 2 * (378 - 1) ∧ Nat.Prime (seqVal 378 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_757⟩
private theorem exists_379 :
    ∃ j : ℕ, j ≤ 2 * (379 - 1) ∧ Nat.Prime (seqVal 379 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_379⟩
private theorem exists_380 :
    ∃ j : ℕ, j ≤ 2 * (380 - 1) ∧ Nat.Prime (seqVal 380 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_761⟩
private theorem exists_381 :
    ∃ j : ℕ, j ≤ 2 * (381 - 1) ∧ Nat.Prime (seqVal 381 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_383⟩
private theorem exists_382 :
    ∃ j : ℕ, j ≤ 2 * (382 - 1) ∧ Nat.Prime (seqVal 382 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_773⟩
private theorem exists_383 :
    ∃ j : ℕ, j ≤ 2 * (383 - 1) ∧ Nat.Prime (seqVal 383 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_383⟩
private theorem exists_384 :
    ∃ j : ℕ, j ≤ 2 * (384 - 1) ∧ Nat.Prime (seqVal 384 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_769⟩
private theorem exists_385 :
    ∃ j : ℕ, j ≤ 2 * (385 - 1) ∧ Nat.Prime (seqVal 385 j) :=
  ⟨6, by norm_num, by unfold seqVal; simpa using prime_397⟩
private theorem exists_386 :
    ∃ j : ℕ, j ≤ 2 * (386 - 1) ∧ Nat.Prime (seqVal 386 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_773⟩
private theorem exists_387 :
    ∃ j : ℕ, j ≤ 2 * (387 - 1) ∧ Nat.Prime (seqVal 387 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_389⟩
private theorem exists_388 :
    ∃ j : ℕ, j ≤ 2 * (388 - 1) ∧ Nat.Prime (seqVal 388 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_857⟩
private theorem exists_389 :
    ∃ j : ℕ, j ≤ 2 * (389 - 1) ∧ Nat.Prime (seqVal 389 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_389⟩
private theorem exists_390 :
    ∃ j : ℕ, j ≤ 2 * (390 - 1) ∧ Nat.Prime (seqVal 390 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_829⟩
private theorem exists_391 :
    ∃ j : ℕ, j ≤ 2 * (391 - 1) ∧ Nat.Prime (seqVal 391 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_397⟩
private theorem exists_392 :
    ∃ j : ℕ, j ≤ 2 * (392 - 1) ∧ Nat.Prime (seqVal 392 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_809⟩
private theorem exists_393 :
    ∃ j : ℕ, j ≤ 2 * (393 - 1) ∧ Nat.Prime (seqVal 393 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_787⟩
private theorem exists_394 :
    ∃ j : ℕ, j ≤ 2 * (394 - 1) ∧ Nat.Prime (seqVal 394 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_797⟩
private theorem exists_395 :
    ∃ j : ℕ, j ≤ 2 * (395 - 1) ∧ Nat.Prime (seqVal 395 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_397⟩
private theorem exists_396 :
    ∃ j : ℕ, j ≤ 2 * (396 - 1) ∧ Nat.Prime (seqVal 396 j) :=
  ⟨37, by norm_num, by unfold seqVal; simpa using prime_1153⟩
private theorem exists_397 :
    ∃ j : ℕ, j ≤ 2 * (397 - 1) ∧ Nat.Prime (seqVal 397 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_397⟩
private theorem exists_398 :
    ∃ j : ℕ, j ≤ 2 * (398 - 1) ∧ Nat.Prime (seqVal 398 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_797⟩
private theorem exists_399 :
    ∃ j : ℕ, j ≤ 2 * (399 - 1) ∧ Nat.Prime (seqVal 399 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_401⟩
private theorem exists_400 :
    ∃ j : ℕ, j ≤ 2 * (400 - 1) ∧ Nat.Prime (seqVal 400 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_809⟩
private theorem exists_401 :
    ∃ j : ℕ, j ≤ 2 * (401 - 1) ∧ Nat.Prime (seqVal 401 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_401⟩
private theorem exists_402 :
    ∃ j : ℕ, j ≤ 2 * (402 - 1) ∧ Nat.Prime (seqVal 402 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_829⟩
private theorem exists_403 :
    ∃ j : ℕ, j ≤ 2 * (403 - 1) ∧ Nat.Prime (seqVal 403 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_409⟩
private theorem exists_404 :
    ∃ j : ℕ, j ≤ 2 * (404 - 1) ∧ Nat.Prime (seqVal 404 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_809⟩
private theorem exists_405 :
    ∃ j : ℕ, j ≤ 2 * (405 - 1) ∧ Nat.Prime (seqVal 405 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_811⟩
private theorem exists_406 :
    ∃ j : ℕ, j ≤ 2 * (406 - 1) ∧ Nat.Prime (seqVal 406 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_821⟩
private theorem exists_407 :
    ∃ j : ℕ, j ≤ 2 * (407 - 1) ∧ Nat.Prime (seqVal 407 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_409⟩
private theorem exists_408 :
    ∃ j : ℕ, j ≤ 2 * (408 - 1) ∧ Nat.Prime (seqVal 408 j) :=
  ⟨21, by norm_num, by unfold seqVal; simpa using prime_937⟩
private theorem exists_409 :
    ∃ j : ℕ, j ≤ 2 * (409 - 1) ∧ Nat.Prime (seqVal 409 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_409⟩
private theorem exists_410 :
    ∃ j : ℕ, j ≤ 2 * (410 - 1) ∧ Nat.Prime (seqVal 410 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_821⟩
private theorem exists_411 :
    ∃ j : ℕ, j ≤ 2 * (411 - 1) ∧ Nat.Prime (seqVal 411 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_823⟩
private theorem exists_412 :
    ∃ j : ℕ, j ≤ 2 * (412 - 1) ∧ Nat.Prime (seqVal 412 j) :=
  ⟨29, by norm_num, by unfold seqVal; simpa using prime_1049⟩
private theorem exists_413 :
    ∃ j : ℕ, j ≤ 2 * (413 - 1) ∧ Nat.Prime (seqVal 413 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_827⟩
private theorem exists_414 :
    ∃ j : ℕ, j ≤ 2 * (414 - 1) ∧ Nat.Prime (seqVal 414 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_829⟩
private theorem exists_415 :
    ∃ j : ℕ, j ≤ 2 * (415 - 1) ∧ Nat.Prime (seqVal 415 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_421⟩
private theorem exists_416 :
    ∃ j : ℕ, j ≤ 2 * (416 - 1) ∧ Nat.Prime (seqVal 416 j) :=
  ⟨9, by norm_num, by unfold seqVal; simpa using prime_857⟩
private theorem exists_417 :
    ∃ j : ℕ, j ≤ 2 * (417 - 1) ∧ Nat.Prime (seqVal 417 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_419⟩
private theorem exists_418 :
    ∃ j : ℕ, j ≤ 2 * (418 - 1) ∧ Nat.Prime (seqVal 418 j) :=
  ⟨29, by norm_num, by unfold seqVal; simpa using prime_1061⟩
private theorem exists_419 :
    ∃ j : ℕ, j ≤ 2 * (419 - 1) ∧ Nat.Prime (seqVal 419 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_419⟩
private theorem exists_420 :
    ∃ j : ℕ, j ≤ 2 * (420 - 1) ∧ Nat.Prime (seqVal 420 j) :=
  ⟨25, by norm_num, by unfold seqVal; simpa using prime_1009⟩
private theorem exists_421 :
    ∃ j : ℕ, j ≤ 2 * (421 - 1) ∧ Nat.Prime (seqVal 421 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_421⟩
private theorem exists_422 :
    ∃ j : ℕ, j ≤ 2 * (422 - 1) ∧ Nat.Prime (seqVal 422 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_853⟩
private theorem exists_423 :
    ∃ j : ℕ, j ≤ 2 * (423 - 1) ∧ Nat.Prime (seqVal 423 j) :=
  ⟨8, by norm_num, by unfold seqVal; simpa using prime_443⟩
private theorem exists_424 :
    ∃ j : ℕ, j ≤ 2 * (424 - 1) ∧ Nat.Prime (seqVal 424 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_857⟩
private theorem exists_425 :
    ∃ j : ℕ, j ≤ 2 * (425 - 1) ∧ Nat.Prime (seqVal 425 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_431⟩
private theorem exists_426 :
    ∃ j : ℕ, j ≤ 2 * (426 - 1) ∧ Nat.Prime (seqVal 426 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_853⟩
private theorem exists_427 :
    ∃ j : ℕ, j ≤ 2 * (427 - 1) ∧ Nat.Prime (seqVal 427 j) :=
  ⟨4, by norm_num, by unfold seqVal; simpa using prime_433⟩
private theorem exists_428 :
    ∃ j : ℕ, j ≤ 2 * (428 - 1) ∧ Nat.Prime (seqVal 428 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_857⟩
private theorem exists_429 :
    ∃ j : ℕ, j ≤ 2 * (429 - 1) ∧ Nat.Prime (seqVal 429 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_859⟩
private theorem exists_430 :
    ∃ j : ℕ, j ≤ 2 * (430 - 1) ∧ Nat.Prime (seqVal 430 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_941⟩
private theorem exists_431 :
    ∃ j : ℕ, j ≤ 2 * (431 - 1) ∧ Nat.Prime (seqVal 431 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_431⟩
private theorem exists_432 :
    ∃ j : ℕ, j ≤ 2 * (432 - 1) ∧ Nat.Prime (seqVal 432 j) :=
  ⟨25, by norm_num, by unfold seqVal; simpa using prime_1033⟩
private theorem exists_433 :
    ∃ j : ℕ, j ≤ 2 * (433 - 1) ∧ Nat.Prime (seqVal 433 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_433⟩
private theorem exists_434 :
    ∃ j : ℕ, j ≤ 2 * (434 - 1) ∧ Nat.Prime (seqVal 434 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_877⟩
private theorem exists_435 :
    ∃ j : ℕ, j ≤ 2 * (435 - 1) ∧ Nat.Prime (seqVal 435 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_919⟩
private theorem exists_436 :
    ∃ j : ℕ, j ≤ 2 * (436 - 1) ∧ Nat.Prime (seqVal 436 j) :=
  ⟨5, by norm_num, by unfold seqVal; simpa using prime_881⟩
private theorem exists_437 :
    ∃ j : ℕ, j ≤ 2 * (437 - 1) ∧ Nat.Prime (seqVal 437 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_439⟩
private theorem exists_438 :
    ∃ j : ℕ, j ≤ 2 * (438 - 1) ∧ Nat.Prime (seqVal 438 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_877⟩
private theorem exists_439 :
    ∃ j : ℕ, j ≤ 2 * (439 - 1) ∧ Nat.Prime (seqVal 439 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_439⟩
private theorem exists_440 :
    ∃ j : ℕ, j ≤ 2 * (440 - 1) ∧ Nat.Prime (seqVal 440 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_881⟩
private theorem exists_441 :
    ∃ j : ℕ, j ≤ 2 * (441 - 1) ∧ Nat.Prime (seqVal 441 j) :=
  ⟨1, by norm_num, by unfold seqVal; simpa using prime_883⟩
private theorem exists_442 :
    ∃ j : ℕ, j ≤ 2 * (442 - 1) ∧ Nat.Prime (seqVal 442 j) :=
  ⟨29, by norm_num, by unfold seqVal; simpa using prime_1109⟩
private theorem exists_443 :
    ∃ j : ℕ, j ≤ 2 * (443 - 1) ∧ Nat.Prime (seqVal 443 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_443⟩
private theorem exists_444 :
    ∃ j : ℕ, j ≤ 2 * (444 - 1) ∧ Nat.Prime (seqVal 444 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_937⟩
private theorem exists_445 :
    ∃ j : ℕ, j ≤ 2 * (445 - 1) ∧ Nat.Prime (seqVal 445 j) :=
  ⟨6, by norm_num, by unfold seqVal; simpa using prime_457⟩
private theorem exists_446 :
    ∃ j : ℕ, j ≤ 2 * (446 - 1) ∧ Nat.Prime (seqVal 446 j) :=
  ⟨13, by norm_num, by unfold seqVal; simpa using prime_941⟩
private theorem exists_447 :
    ∃ j : ℕ, j ≤ 2 * (447 - 1) ∧ Nat.Prime (seqVal 447 j) :=
  ⟨2, by norm_num, by unfold seqVal; simpa using prime_449⟩
private theorem exists_448 :
    ∃ j : ℕ, j ≤ 2 * (448 - 1) ∧ Nat.Prime (seqVal 448 j) :=
  ⟨17, by norm_num, by unfold seqVal; simpa using prime_977⟩
private theorem exists_449 :
    ∃ j : ℕ, j ≤ 2 * (449 - 1) ∧ Nat.Prime (seqVal 449 j) :=
  ⟨0, by norm_num, by unfold seqVal; simpa using prime_449⟩
private theorem exists_450 :
    ∃ j : ℕ, j ≤ 2 * (450 - 1) ∧ Nat.Prime (seqVal 450 j) :=
  ⟨21, by norm_num, by unfold seqVal; simpa using prime_1021⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j) := by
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
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 2 ≤ n →
    ∃ j : ℕ, j ≤ 2 * (n - 1) ∧ Nat.Prime (seqVal n j)

theorem H1_holds : H1 := by
  intro n hn hN _h2
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a092950_R1.H2 := by
  intro h1 h2 n hn hn2
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hn2
  · exact h1 n hn h hn2

end OMA.R_oeis_a092950_R1_H2_R1
