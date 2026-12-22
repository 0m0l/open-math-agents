import OMAReductions.R_oeis_a304943_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a positive tribonacci number plus a positive odd
  squarefree number. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a304943_R1_H2_R1

open OMA.S_oeis_a304943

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
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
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

private theorem squarefree_295 : Squarefree 295 := by
  have h0 : 295 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 59] = 295) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_59
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_299 : Squarefree 299 := by
  have h0 : 299 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [13, 23] = 299) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_13
    · exact prime_23
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_301 : Squarefree 301 := by
  have h0 : 301 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7, 43] = 301) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_7
    · exact prime_43
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_303 : Squarefree 303 := by
  have h0 : 303 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 101] = 303) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_101
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_305 : Squarefree 305 := by
  have h0 : 305 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 61] = 305) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_61
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_307 : Squarefree 307 := by
  have h0 : 307 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [307] = 307) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_307
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_309 : Squarefree 309 := by
  have h0 : 309 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 103] = 309) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_103
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_311 : Squarefree 311 := by
  have h0 : 311 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [311] = 311) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_311
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_313 : Squarefree 313 := by
  have h0 : 313 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [313] = 313) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_313
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_317 : Squarefree 317 := by
  have h0 : 317 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [317] = 317) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_317
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_319 : Squarefree 319 := by
  have h0 : 319 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [11, 29] = 319) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_11
    · exact prime_29
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_321 : Squarefree 321 := by
  have h0 : 321 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 107] = 321) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_107
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_323 : Squarefree 323 := by
  have h0 : 323 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [17, 19] = 323) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_17
    · exact prime_19
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_327 : Squarefree 327 := by
  have h0 : 327 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 109] = 327) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_109
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_329 : Squarefree 329 := by
  have h0 : 329 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7, 47] = 329) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_7
    · exact prime_47
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_331 : Squarefree 331 := by
  have h0 : 331 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [331] = 331) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_331
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_335 : Squarefree 335 := by
  have h0 : 335 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 67] = 335) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_67
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_337 : Squarefree 337 := by
  have h0 : 337 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [337] = 337) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_337
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_339 : Squarefree 339 := by
  have h0 : 339 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 113] = 339) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_113
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_341 : Squarefree 341 := by
  have h0 : 341 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [11, 31] = 341) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_11
    · exact prime_31
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_345 : Squarefree 345 := by
  have h0 : 345 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 5, 23] = 345) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_3
    · exact prime_5
    · exact prime_23
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_347 : Squarefree 347 := by
  have h0 : 347 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [347] = 347) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_347
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_349 : Squarefree 349 := by
  have h0 : 349 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [349] = 349) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_349
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_353 : Squarefree 353 := by
  have h0 : 353 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [353] = 353) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_353
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_355 : Squarefree 355 := by
  have h0 : 355 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 71] = 355) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_71
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_357 : Squarefree 357 := by
  have h0 : 357 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 7, 17] = 357) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_3
    · exact prime_7
    · exact prime_17
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_359 : Squarefree 359 := by
  have h0 : 359 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [359] = 359) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_359
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_365 : Squarefree 365 := by
  have h0 : 365 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 73] = 365) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_73
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_367 : Squarefree 367 := by
  have h0 : 367 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [367] = 367) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_367
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_371 : Squarefree 371 := by
  have h0 : 371 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7, 53] = 371) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_7
    · exact prime_53
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_373 : Squarefree 373 := by
  have h0 : 373 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [373] = 373) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_373
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_377 : Squarefree 377 := by
  have h0 : 377 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [13, 29] = 377) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_13
    · exact prime_29
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_379 : Squarefree 379 := by
  have h0 : 379 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [379] = 379) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_379
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_381 : Squarefree 381 := by
  have h0 : 381 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 127] = 381) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_127
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_383 : Squarefree 383 := by
  have h0 : 383 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [383] = 383) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_383
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_385 : Squarefree 385 := by
  have h0 : 385 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 7, 11] = 385) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_5
    · exact prime_7
    · exact prime_11
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_389 : Squarefree 389 := by
  have h0 : 389 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [389] = 389) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_389
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_391 : Squarefree 391 := by
  have h0 : 391 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [17, 23] = 391) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_17
    · exact prime_23
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_393 : Squarefree 393 := by
  have h0 : 393 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 131] = 393) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_131
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_395 : Squarefree 395 := by
  have h0 : 395 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 79] = 395) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_79
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_397 : Squarefree 397 := by
  have h0 : 397 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [397] = 397) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_397
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_399 : Squarefree 399 := by
  have h0 : 399 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 7, 19] = 399) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_3
    · exact prime_7
    · exact prime_19
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_401 : Squarefree 401 := by
  have h0 : 401 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [401] = 401) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_401
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_403 : Squarefree 403 := by
  have h0 : 403 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [13, 31] = 403) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_13
    · exact prime_31
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_407 : Squarefree 407 := by
  have h0 : 407 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [11, 37] = 407) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_11
    · exact prime_37
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_409 : Squarefree 409 := by
  have h0 : 409 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [409] = 409) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_409
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_411 : Squarefree 411 := by
  have h0 : 411 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 137] = 411) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_137
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_413 : Squarefree 413 := by
  have h0 : 413 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7, 59] = 413) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_7
    · exact prime_59
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_415 : Squarefree 415 := by
  have h0 : 415 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 83] = 415) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_83
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_417 : Squarefree 417 := by
  have h0 : 417 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 139] = 417) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_139
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_419 : Squarefree 419 := by
  have h0 : 419 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [419] = 419) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_419
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_421 : Squarefree 421 := by
  have h0 : 421 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [421] = 421) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_421
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_427 : Squarefree 427 := by
  have h0 : 427 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [7, 61] = 427) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_7
    · exact prime_61
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_429 : Squarefree 429 := by
  have h0 : 429 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 11, 13] = 429) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_3
    · exact prime_11
    · exact prime_13
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_431 : Squarefree 431 := by
  have h0 : 431 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [431] = 431) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_431
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_433 : Squarefree 433 := by
  have h0 : 433 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [433] = 433) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_433
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_435 : Squarefree 435 := by
  have h0 : 435 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 5, 29] = 435) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact prime_3
    · exact prime_5
    · exact prime_29
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_437 : Squarefree 437 := by
  have h0 : 437 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [19, 23] = 437) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_19
    · exact prime_23
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_439 : Squarefree 439 := by
  have h0 : 439 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [439] = 439) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_439
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_443 : Squarefree 443 := by
  have h0 : 443 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [443] = 443) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_443
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_445 : Squarefree 445 := by
  have h0 : 445 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [5, 89] = 445) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5
    · exact prime_89
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_447 : Squarefree 447 := by
  have h0 : 447 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [3, 149] = 447) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_3
    · exact prime_149
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem squarefree_449 : Squarefree 449 := by
  have h0 : 449 ≠ 0 := by decide
  have hperm := Nat.primeFactorsList_unique (by decide : List.prod [449] = 449) (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_449
    )
  exact (Nat.squarefree_iff_nodup_primeFactorsList h0).2 (hperm.nodup_iff.mp (by decide))

private theorem exists_301 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 301 ∧ Odd (301 - trib k) ∧ Squarefree (301 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_299⟩
private theorem exists_302 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 302 ∧ Odd (302 - trib k) ∧ Squarefree (302 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_301⟩
private theorem exists_303 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 303 ∧ Odd (303 - trib k) ∧ Squarefree (303 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_301⟩
private theorem exists_304 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 304 ∧ Odd (304 - trib k) ∧ Squarefree (304 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_303⟩
private theorem exists_305 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 305 ∧ Odd (305 - trib k) ∧ Squarefree (305 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_303⟩
private theorem exists_306 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 306 ∧ Odd (306 - trib k) ∧ Squarefree (306 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_305⟩
private theorem exists_307 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 307 ∧ Odd (307 - trib k) ∧ Squarefree (307 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_305⟩
private theorem exists_308 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 308 ∧ Odd (308 - trib k) ∧ Squarefree (308 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_307⟩
private theorem exists_309 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 309 ∧ Odd (309 - trib k) ∧ Squarefree (309 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_307⟩
private theorem exists_310 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 310 ∧ Odd (310 - trib k) ∧ Squarefree (310 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_309⟩
private theorem exists_311 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 311 ∧ Odd (311 - trib k) ∧ Squarefree (311 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_309⟩
private theorem exists_312 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 312 ∧ Odd (312 - trib k) ∧ Squarefree (312 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_311⟩
private theorem exists_313 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 313 ∧ Odd (313 - trib k) ∧ Squarefree (313 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_311⟩
private theorem exists_314 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 314 ∧ Odd (314 - trib k) ∧ Squarefree (314 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_313⟩
private theorem exists_315 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 315 ∧ Odd (315 - trib k) ∧ Squarefree (315 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_313⟩
private theorem exists_316 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 316 ∧ Odd (316 - trib k) ∧ Squarefree (316 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_309⟩
private theorem exists_317 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 317 ∧ Odd (317 - trib k) ∧ Squarefree (317 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_313⟩
private theorem exists_318 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 318 ∧ Odd (318 - trib k) ∧ Squarefree (318 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_317⟩
private theorem exists_319 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 319 ∧ Odd (319 - trib k) ∧ Squarefree (319 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_317⟩
private theorem exists_320 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 320 ∧ Odd (320 - trib k) ∧ Squarefree (320 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_319⟩
private theorem exists_321 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 321 ∧ Odd (321 - trib k) ∧ Squarefree (321 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_319⟩
private theorem exists_322 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 322 ∧ Odd (322 - trib k) ∧ Squarefree (322 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_321⟩
private theorem exists_323 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 323 ∧ Odd (323 - trib k) ∧ Squarefree (323 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_321⟩
private theorem exists_324 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 324 ∧ Odd (324 - trib k) ∧ Squarefree (324 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_323⟩
private theorem exists_325 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 325 ∧ Odd (325 - trib k) ∧ Squarefree (325 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_323⟩
private theorem exists_326 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 326 ∧ Odd (326 - trib k) ∧ Squarefree (326 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_319⟩
private theorem exists_327 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 327 ∧ Odd (327 - trib k) ∧ Squarefree (327 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_323⟩
private theorem exists_328 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 328 ∧ Odd (328 - trib k) ∧ Squarefree (328 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_327⟩
private theorem exists_329 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 329 ∧ Odd (329 - trib k) ∧ Squarefree (329 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_327⟩
private theorem exists_330 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 330 ∧ Odd (330 - trib k) ∧ Squarefree (330 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_329⟩
private theorem exists_331 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 331 ∧ Odd (331 - trib k) ∧ Squarefree (331 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_329⟩
private theorem exists_332 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 332 ∧ Odd (332 - trib k) ∧ Squarefree (332 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_331⟩
private theorem exists_333 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 333 ∧ Odd (333 - trib k) ∧ Squarefree (333 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_331⟩
private theorem exists_334 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 334 ∧ Odd (334 - trib k) ∧ Squarefree (334 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_327⟩
private theorem exists_335 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 335 ∧ Odd (335 - trib k) ∧ Squarefree (335 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_331⟩
private theorem exists_336 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 336 ∧ Odd (336 - trib k) ∧ Squarefree (336 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_335⟩
private theorem exists_337 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 337 ∧ Odd (337 - trib k) ∧ Squarefree (337 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_335⟩
private theorem exists_338 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 338 ∧ Odd (338 - trib k) ∧ Squarefree (338 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_337⟩
private theorem exists_339 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 339 ∧ Odd (339 - trib k) ∧ Squarefree (339 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_337⟩
private theorem exists_340 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 340 ∧ Odd (340 - trib k) ∧ Squarefree (340 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_339⟩
private theorem exists_341 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 341 ∧ Odd (341 - trib k) ∧ Squarefree (341 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_339⟩
private theorem exists_342 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 342 ∧ Odd (342 - trib k) ∧ Squarefree (342 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_341⟩
private theorem exists_343 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 343 ∧ Odd (343 - trib k) ∧ Squarefree (343 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_341⟩
private theorem exists_344 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 344 ∧ Odd (344 - trib k) ∧ Squarefree (344 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_337⟩
private theorem exists_345 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 345 ∧ Odd (345 - trib k) ∧ Squarefree (345 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_341⟩
private theorem exists_346 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 346 ∧ Odd (346 - trib k) ∧ Squarefree (346 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_345⟩
private theorem exists_347 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 347 ∧ Odd (347 - trib k) ∧ Squarefree (347 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_345⟩
private theorem exists_348 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 348 ∧ Odd (348 - trib k) ∧ Squarefree (348 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_347⟩
private theorem exists_349 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 349 ∧ Odd (349 - trib k) ∧ Squarefree (349 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_347⟩
private theorem exists_350 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 350 ∧ Odd (350 - trib k) ∧ Squarefree (350 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_349⟩
private theorem exists_351 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 351 ∧ Odd (351 - trib k) ∧ Squarefree (351 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_349⟩
private theorem exists_352 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 352 ∧ Odd (352 - trib k) ∧ Squarefree (352 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_345⟩
private theorem exists_353 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 353 ∧ Odd (353 - trib k) ∧ Squarefree (353 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_349⟩
private theorem exists_354 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 354 ∧ Odd (354 - trib k) ∧ Squarefree (354 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_353⟩
private theorem exists_355 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 355 ∧ Odd (355 - trib k) ∧ Squarefree (355 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_353⟩
private theorem exists_356 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 356 ∧ Odd (356 - trib k) ∧ Squarefree (356 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_355⟩
private theorem exists_357 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 357 ∧ Odd (357 - trib k) ∧ Squarefree (357 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_355⟩
private theorem exists_358 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 358 ∧ Odd (358 - trib k) ∧ Squarefree (358 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_357⟩
private theorem exists_359 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 359 ∧ Odd (359 - trib k) ∧ Squarefree (359 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_357⟩
private theorem exists_360 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 360 ∧ Odd (360 - trib k) ∧ Squarefree (360 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_359⟩
private theorem exists_361 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 361 ∧ Odd (361 - trib k) ∧ Squarefree (361 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_359⟩
private theorem exists_362 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 362 ∧ Odd (362 - trib k) ∧ Squarefree (362 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_355⟩
private theorem exists_363 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 363 ∧ Odd (363 - trib k) ∧ Squarefree (363 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_359⟩
private theorem exists_364 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 364 ∧ Odd (364 - trib k) ∧ Squarefree (364 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_357⟩
private theorem exists_365 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 365 ∧ Odd (365 - trib k) ∧ Squarefree (365 - trib k) := by
  refine ⟨8, by decide, by decide, by decide, squarefree_341⟩
private theorem exists_366 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 366 ∧ Odd (366 - trib k) ∧ Squarefree (366 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_365⟩
private theorem exists_367 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 367 ∧ Odd (367 - trib k) ∧ Squarefree (367 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_365⟩
private theorem exists_368 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 368 ∧ Odd (368 - trib k) ∧ Squarefree (368 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_367⟩
private theorem exists_369 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 369 ∧ Odd (369 - trib k) ∧ Squarefree (369 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_367⟩
private theorem exists_370 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 370 ∧ Odd (370 - trib k) ∧ Squarefree (370 - trib k) := by
  refine ⟨7, by decide, by decide, by decide, squarefree_357⟩
private theorem exists_371 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 371 ∧ Odd (371 - trib k) ∧ Squarefree (371 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_367⟩
private theorem exists_372 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 372 ∧ Odd (372 - trib k) ∧ Squarefree (372 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_371⟩
private theorem exists_373 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 373 ∧ Odd (373 - trib k) ∧ Squarefree (373 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_371⟩
private theorem exists_374 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 374 ∧ Odd (374 - trib k) ∧ Squarefree (374 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_373⟩
private theorem exists_375 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 375 ∧ Odd (375 - trib k) ∧ Squarefree (375 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_373⟩
private theorem exists_376 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 376 ∧ Odd (376 - trib k) ∧ Squarefree (376 - trib k) := by
  refine ⟨10, by decide, by decide, by decide, squarefree_295⟩
private theorem exists_377 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 377 ∧ Odd (377 - trib k) ∧ Squarefree (377 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_373⟩
private theorem exists_378 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 378 ∧ Odd (378 - trib k) ∧ Squarefree (378 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_377⟩
private theorem exists_379 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 379 ∧ Odd (379 - trib k) ∧ Squarefree (379 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_377⟩
private theorem exists_380 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 380 ∧ Odd (380 - trib k) ∧ Squarefree (380 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_379⟩
private theorem exists_381 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 381 ∧ Odd (381 - trib k) ∧ Squarefree (381 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_379⟩
private theorem exists_382 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 382 ∧ Odd (382 - trib k) ∧ Squarefree (382 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_381⟩
private theorem exists_383 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 383 ∧ Odd (383 - trib k) ∧ Squarefree (383 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_381⟩
private theorem exists_384 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 384 ∧ Odd (384 - trib k) ∧ Squarefree (384 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_383⟩
private theorem exists_385 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 385 ∧ Odd (385 - trib k) ∧ Squarefree (385 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_383⟩
private theorem exists_386 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 386 ∧ Odd (386 - trib k) ∧ Squarefree (386 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_385⟩
private theorem exists_387 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 387 ∧ Odd (387 - trib k) ∧ Squarefree (387 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_385⟩
private theorem exists_388 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 388 ∧ Odd (388 - trib k) ∧ Squarefree (388 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_381⟩
private theorem exists_389 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 389 ∧ Odd (389 - trib k) ∧ Squarefree (389 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_385⟩
private theorem exists_390 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 390 ∧ Odd (390 - trib k) ∧ Squarefree (390 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_389⟩
private theorem exists_391 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 391 ∧ Odd (391 - trib k) ∧ Squarefree (391 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_389⟩
private theorem exists_392 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 392 ∧ Odd (392 - trib k) ∧ Squarefree (392 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_391⟩
private theorem exists_393 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 393 ∧ Odd (393 - trib k) ∧ Squarefree (393 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_391⟩
private theorem exists_394 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 394 ∧ Odd (394 - trib k) ∧ Squarefree (394 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_393⟩
private theorem exists_395 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 395 ∧ Odd (395 - trib k) ∧ Squarefree (395 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_393⟩
private theorem exists_396 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 396 ∧ Odd (396 - trib k) ∧ Squarefree (396 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_395⟩
private theorem exists_397 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 397 ∧ Odd (397 - trib k) ∧ Squarefree (397 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_395⟩
private theorem exists_398 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 398 ∧ Odd (398 - trib k) ∧ Squarefree (398 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_397⟩
private theorem exists_399 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 399 ∧ Odd (399 - trib k) ∧ Squarefree (399 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_397⟩
private theorem exists_400 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 400 ∧ Odd (400 - trib k) ∧ Squarefree (400 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_399⟩
private theorem exists_401 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 401 ∧ Odd (401 - trib k) ∧ Squarefree (401 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_399⟩
private theorem exists_402 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 402 ∧ Odd (402 - trib k) ∧ Squarefree (402 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_401⟩
private theorem exists_403 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 403 ∧ Odd (403 - trib k) ∧ Squarefree (403 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_401⟩
private theorem exists_404 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 404 ∧ Odd (404 - trib k) ∧ Squarefree (404 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_403⟩
private theorem exists_405 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 405 ∧ Odd (405 - trib k) ∧ Squarefree (405 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_403⟩
private theorem exists_406 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 406 ∧ Odd (406 - trib k) ∧ Squarefree (406 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_399⟩
private theorem exists_407 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 407 ∧ Odd (407 - trib k) ∧ Squarefree (407 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_403⟩
private theorem exists_408 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 408 ∧ Odd (408 - trib k) ∧ Squarefree (408 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_407⟩
private theorem exists_409 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 409 ∧ Odd (409 - trib k) ∧ Squarefree (409 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_407⟩
private theorem exists_410 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 410 ∧ Odd (410 - trib k) ∧ Squarefree (410 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_409⟩
private theorem exists_411 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 411 ∧ Odd (411 - trib k) ∧ Squarefree (411 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_409⟩
private theorem exists_412 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 412 ∧ Odd (412 - trib k) ∧ Squarefree (412 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_411⟩
private theorem exists_413 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 413 ∧ Odd (413 - trib k) ∧ Squarefree (413 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_411⟩
private theorem exists_414 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 414 ∧ Odd (414 - trib k) ∧ Squarefree (414 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_413⟩
private theorem exists_415 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 415 ∧ Odd (415 - trib k) ∧ Squarefree (415 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_413⟩
private theorem exists_416 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 416 ∧ Odd (416 - trib k) ∧ Squarefree (416 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_415⟩
private theorem exists_417 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 417 ∧ Odd (417 - trib k) ∧ Squarefree (417 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_415⟩
private theorem exists_418 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 418 ∧ Odd (418 - trib k) ∧ Squarefree (418 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_417⟩
private theorem exists_419 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 419 ∧ Odd (419 - trib k) ∧ Squarefree (419 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_417⟩
private theorem exists_420 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 420 ∧ Odd (420 - trib k) ∧ Squarefree (420 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_419⟩
private theorem exists_421 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 421 ∧ Odd (421 - trib k) ∧ Squarefree (421 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_419⟩
private theorem exists_422 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 422 ∧ Odd (422 - trib k) ∧ Squarefree (422 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_421⟩
private theorem exists_423 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 423 ∧ Odd (423 - trib k) ∧ Squarefree (423 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_421⟩
private theorem exists_424 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 424 ∧ Odd (424 - trib k) ∧ Squarefree (424 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_417⟩
private theorem exists_425 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 425 ∧ Odd (425 - trib k) ∧ Squarefree (425 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_421⟩
private theorem exists_426 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 426 ∧ Odd (426 - trib k) ∧ Squarefree (426 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_419⟩
private theorem exists_427 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 427 ∧ Odd (427 - trib k) ∧ Squarefree (427 - trib k) := by
  refine ⟨8, by decide, by decide, by decide, squarefree_403⟩
private theorem exists_428 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 428 ∧ Odd (428 - trib k) ∧ Squarefree (428 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_427⟩
private theorem exists_429 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 429 ∧ Odd (429 - trib k) ∧ Squarefree (429 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_427⟩
private theorem exists_430 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 430 ∧ Odd (430 - trib k) ∧ Squarefree (430 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_429⟩
private theorem exists_431 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 431 ∧ Odd (431 - trib k) ∧ Squarefree (431 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_429⟩
private theorem exists_432 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 432 ∧ Odd (432 - trib k) ∧ Squarefree (432 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_431⟩
private theorem exists_433 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 433 ∧ Odd (433 - trib k) ∧ Squarefree (433 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_431⟩
private theorem exists_434 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 434 ∧ Odd (434 - trib k) ∧ Squarefree (434 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_433⟩
private theorem exists_435 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 435 ∧ Odd (435 - trib k) ∧ Squarefree (435 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_433⟩
private theorem exists_436 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 436 ∧ Odd (436 - trib k) ∧ Squarefree (436 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_435⟩
private theorem exists_437 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 437 ∧ Odd (437 - trib k) ∧ Squarefree (437 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_435⟩
private theorem exists_438 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 438 ∧ Odd (438 - trib k) ∧ Squarefree (438 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_437⟩
private theorem exists_439 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 439 ∧ Odd (439 - trib k) ∧ Squarefree (439 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_437⟩
private theorem exists_440 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 440 ∧ Odd (440 - trib k) ∧ Squarefree (440 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_439⟩
private theorem exists_441 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 441 ∧ Odd (441 - trib k) ∧ Squarefree (441 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_439⟩
private theorem exists_442 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 442 ∧ Odd (442 - trib k) ∧ Squarefree (442 - trib k) := by
  refine ⟨6, by decide, by decide, by decide, squarefree_435⟩
private theorem exists_443 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 443 ∧ Odd (443 - trib k) ∧ Squarefree (443 - trib k) := by
  refine ⟨5, by decide, by decide, by decide, squarefree_439⟩
private theorem exists_444 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 444 ∧ Odd (444 - trib k) ∧ Squarefree (444 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_443⟩
private theorem exists_445 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 445 ∧ Odd (445 - trib k) ∧ Squarefree (445 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_443⟩
private theorem exists_446 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 446 ∧ Odd (446 - trib k) ∧ Squarefree (446 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_445⟩
private theorem exists_447 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 447 ∧ Odd (447 - trib k) ∧ Squarefree (447 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_445⟩
private theorem exists_448 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 448 ∧ Odd (448 - trib k) ∧ Squarefree (448 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_447⟩
private theorem exists_449 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 449 ∧ Odd (449 - trib k) ∧ Squarefree (449 - trib k) := by
  refine ⟨4, by decide, by decide, by decide, squarefree_447⟩
private theorem exists_450 :
    ∃ k : ℕ, 0 < trib k ∧ trib k < 450 ∧ Odd (450 - trib k) ∧ Squarefree (450 - trib k) := by
  refine ⟨2, by decide, by decide, by decide, squarefree_449⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h1 : 1 < n) :
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h1
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h1
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h1
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h1
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h1
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h1
  exact exists_block_441_450 n hcut441 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 < n →
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 < n →
    ∃ k : ℕ, 0 < trib k ∧ trib k < n ∧ Odd (n - trib k) ∧ Squarefree (n - trib k)

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a304943_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a304943_R1_H2_R1

