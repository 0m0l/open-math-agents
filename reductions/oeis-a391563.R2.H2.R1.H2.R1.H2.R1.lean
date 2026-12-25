import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1 at n = 470 (cases in [321, 470]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1

private theorem exists_321 (hc1 : Odd 321) (hc2 : ¬ (321 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 321 :=
  by exact ⟨229, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_322 (hc1 : Odd 322) (hc2 : ¬ (322 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 322 :=
  by exact absurd hc1 (by decide)
private theorem exists_323 (hc1 : Odd 323) (hc2 : ¬ (323 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 323 :=
  by exact ⟨307, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_324 (hc1 : Odd 324) (hc2 : ¬ (324 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 324 :=
  by exact absurd hc1 (by decide)
private theorem exists_325 (hc1 : Odd 325) (hc2 : ¬ (325 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 325 :=
  by exact ⟨293, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_326 (hc1 : Odd 326) (hc2 : ¬ (326 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 326 :=
  by exact absurd hc1 (by decide)
private theorem exists_327 (hc1 : Odd 327) (hc2 : ¬ (327 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 327 :=
  by exact ⟨313, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_328 (hc1 : Odd 328) (hc2 : ¬ (328 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 328 :=
  by exact absurd hc1 (by decide)
private theorem exists_329 (hc1 : Odd 329) (hc2 : ¬ (329 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 329 :=
  by exact ⟨313, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_330 (hc1 : Odd 330) (hc2 : ¬ (330 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 330 :=
  by exact absurd hc1 (by decide)
private theorem exists_331 (hc1 : Odd 331) (hc2 : ¬ (331 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 331 :=
  by exact ⟨239, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_332 (hc1 : Odd 332) (hc2 : ¬ (332 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 332 :=
  by exact absurd hc1 (by decide)
private theorem exists_333 (hc1 : Odd 333) (hc2 : ¬ (333 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 333 :=
  by exact absurd (by norm_num) hc2
private theorem exists_334 (hc1 : Odd 334) (hc2 : ¬ (334 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 334 :=
  by exact absurd hc1 (by decide)
private theorem exists_335 (hc1 : Odd 335) (hc2 : ¬ (335 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 335 :=
  by exact ⟨223, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_336 (hc1 : Odd 336) (hc2 : ¬ (336 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 336 :=
  by exact absurd hc1 (by decide)
private theorem exists_337 (hc1 : Odd 337) (hc2 : ¬ (337 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 337 :=
  by exact ⟨263, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_338 (hc1 : Odd 338) (hc2 : ¬ (338 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 338 :=
  by exact absurd hc1 (by decide)
private theorem exists_339 (hc1 : Odd 339) (hc2 : ¬ (339 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 339 :=
  by exact absurd (by norm_num) hc2
private theorem exists_340 (hc1 : Odd 340) (hc2 : ¬ (340 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 340 :=
  by exact absurd hc1 (by decide)
private theorem exists_341 (hc1 : Odd 341) (hc2 : ¬ (341 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 341 :=
  by exact ⟨307, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_342 (hc1 : Odd 342) (hc2 : ¬ (342 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 342 :=
  by exact absurd hc1 (by decide)
private theorem exists_343 (hc1 : Odd 343) (hc2 : ¬ (343 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 343 :=
  by exact ⟨311, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_344 (hc1 : Odd 344) (hc2 : ¬ (344 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 344 :=
  by exact absurd hc1 (by decide)
private theorem exists_345 (hc1 : Odd 345) (hc2 : ¬ (345 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 345 :=
  by exact ⟨313, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_346 (hc1 : Odd 346) (hc2 : ¬ (346 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 346 :=
  by exact absurd hc1 (by decide)
private theorem exists_347 (hc1 : Odd 347) (hc2 : ¬ (347 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 347 :=
  by exact ⟨313, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_348 (hc1 : Odd 348) (hc2 : ¬ (348 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 348 :=
  by exact absurd hc1 (by decide)
private theorem exists_349 (hc1 : Odd 349) (hc2 : ¬ (349 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 349 :=
  by exact absurd (by norm_num) hc2
private theorem exists_350 (hc1 : Odd 350) (hc2 : ¬ (350 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 350 :=
  by exact absurd hc1 (by decide)
private theorem exists_351 (hc1 : Odd 351) (hc2 : ¬ (351 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 351 :=
  by exact absurd (by norm_num) hc2
private theorem exists_352 (hc1 : Odd 352) (hc2 : ¬ (352 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 352 :=
  by exact absurd hc1 (by decide)
private theorem exists_353 (hc1 : Odd 353) (hc2 : ¬ (353 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 353 :=
  by exact ⟨337, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_354 (hc1 : Odd 354) (hc2 : ¬ (354 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 354 :=
  by exact absurd hc1 (by decide)
private theorem exists_355 (hc1 : Odd 355) (hc2 : ¬ (355 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 355 :=
  by exact absurd (by norm_num) hc2
private theorem exists_356 (hc1 : Odd 356) (hc2 : ¬ (356 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 356 :=
  by exact absurd hc1 (by decide)
private theorem exists_357 (hc1 : Odd 357) (hc2 : ¬ (357 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 357 :=
  by exact ⟨283, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_358 (hc1 : Odd 358) (hc2 : ¬ (358 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 358 :=
  by exact absurd hc1 (by decide)
private theorem exists_359 (hc1 : Odd 359) (hc2 : ¬ (359 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 359 :=
  by exact ⟨283, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_360 (hc1 : Odd 360) (hc2 : ¬ (360 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 360 :=
  by exact absurd hc1 (by decide)
private theorem exists_361 (hc1 : Odd 361) (hc2 : ¬ (361 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 361 :=
  by exact absurd (by norm_num) hc2
private theorem exists_362 (hc1 : Odd 362) (hc2 : ¬ (362 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 362 :=
  by exact absurd hc1 (by decide)
private theorem exists_363 (hc1 : Odd 363) (hc2 : ¬ (363 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 363 :=
  by exact ⟨331, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_364 (hc1 : Odd 364) (hc2 : ¬ (364 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 364 :=
  by exact absurd hc1 (by decide)
private theorem exists_365 (hc1 : Odd 365) (hc2 : ¬ (365 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 365 :=
  by exact ⟨331, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_366 (hc1 : Odd 366) (hc2 : ¬ (366 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 366 :=
  by exact absurd hc1 (by decide)
private theorem exists_367 (hc1 : Odd 367) (hc2 : ¬ (367 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 367 :=
  by exact ⟨353, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_368 (hc1 : Odd 368) (hc2 : ¬ (368 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 368 :=
  by exact absurd hc1 (by decide)
private theorem exists_369 (hc1 : Odd 369) (hc2 : ¬ (369 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 369 :=
  by exact absurd (by norm_num) hc2
private theorem exists_370 (hc1 : Odd 370) (hc2 : ¬ (370 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 370 :=
  by exact absurd hc1 (by decide)
private theorem exists_371 (hc1 : Odd 371) (hc2 : ¬ (371 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 371 :=
  by exact ⟨337, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_372 (hc1 : Odd 372) (hc2 : ¬ (372 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 372 :=
  by exact absurd hc1 (by decide)
private theorem exists_373 (hc1 : Odd 373) (hc2 : ¬ (373 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 373 :=
  by exact ⟨281, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_374 (hc1 : Odd 374) (hc2 : ¬ (374 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 374 :=
  by exact absurd hc1 (by decide)
private theorem exists_375 (hc1 : Odd 375) (hc2 : ¬ (375 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 375 :=
  by exact absurd (by norm_num) hc2
private theorem exists_376 (hc1 : Odd 376) (hc2 : ¬ (376 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 376 :=
  by exact absurd hc1 (by decide)
private theorem exists_377 (hc1 : Odd 377) (hc2 : ¬ (377 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 377 :=
  by exact ⟨43, 433, by norm_num, by norm_num, by decide⟩
private theorem exists_378 (hc1 : Odd 378) (hc2 : ¬ (378 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 378 :=
  by exact absurd hc1 (by decide)
private theorem exists_379 (hc1 : Odd 379) (hc2 : ¬ (379 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 379 :=
  by exact ⟨347, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_380 (hc1 : Odd 380) (hc2 : ¬ (380 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 380 :=
  by exact absurd hc1 (by decide)
private theorem exists_381 (hc1 : Odd 381) (hc2 : ¬ (381 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 381 :=
  by exact absurd (by norm_num) hc2
private theorem exists_382 (hc1 : Odd 382) (hc2 : ¬ (382 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 382 :=
  by exact absurd hc1 (by decide)
private theorem exists_383 (hc1 : Odd 383) (hc2 : ¬ (383 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 383 :=
  by exact ⟨349, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_384 (hc1 : Odd 384) (hc2 : ¬ (384 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 384 :=
  by exact absurd hc1 (by decide)
private theorem exists_385 (hc1 : Odd 385) (hc2 : ¬ (385 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 385 :=
  by exact absurd (by norm_num) hc2
private theorem exists_386 (hc1 : Odd 386) (hc2 : ¬ (386 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 386 :=
  by exact absurd hc1 (by decide)
private theorem exists_387 (hc1 : Odd 387) (hc2 : ¬ (387 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 387 :=
  by exact ⟨373, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_388 (hc1 : Odd 388) (hc2 : ¬ (388 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 388 :=
  by exact absurd hc1 (by decide)
private theorem exists_389 (hc1 : Odd 389) (hc2 : ¬ (389 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 389 :=
  by exact ⟨373, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_390 (hc1 : Odd 390) (hc2 : ¬ (390 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 390 :=
  by exact absurd hc1 (by decide)
private theorem exists_391 (hc1 : Odd 391) (hc2 : ¬ (391 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 391 :=
  by exact absurd (by norm_num) hc2
private theorem exists_392 (hc1 : Odd 392) (hc2 : ¬ (392 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 392 :=
  by exact absurd hc1 (by decide)
private theorem exists_393 (hc1 : Odd 393) (hc2 : ¬ (393 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 393 :=
  by exact ⟨379, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_394 (hc1 : Odd 394) (hc2 : ¬ (394 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 394 :=
  by exact absurd hc1 (by decide)
private theorem exists_395 (hc1 : Odd 395) (hc2 : ¬ (395 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 395 :=
  by exact ⟨379, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_396 (hc1 : Odd 396) (hc2 : ¬ (396 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 396 :=
  by exact absurd hc1 (by decide)
private theorem exists_397 (hc1 : Odd 397) (hc2 : ¬ (397 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 397 :=
  by exact ⟨383, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_398 (hc1 : Odd 398) (hc2 : ¬ (398 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 398 :=
  by exact absurd hc1 (by decide)
private theorem exists_399 (hc1 : Odd 399) (hc2 : ¬ (399 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 399 :=
  by exact absurd (by norm_num) hc2
private theorem exists_400 (hc1 : Odd 400) (hc2 : ¬ (400 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 400 :=
  by exact absurd hc1 (by decide)
private theorem exists_401 (hc1 : Odd 401) (hc2 : ¬ (401 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 401 :=
  by exact ⟨367, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_402 (hc1 : Odd 402) (hc2 : ¬ (402 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 402 :=
  by exact absurd hc1 (by decide)
private theorem exists_403 (hc1 : Odd 403) (hc2 : ¬ (403 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 403 :=
  by exact absurd (by norm_num) hc2
private theorem exists_404 (hc1 : Odd 404) (hc2 : ¬ (404 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 404 :=
  by exact absurd hc1 (by decide)
private theorem exists_405 (hc1 : Odd 405) (hc2 : ¬ (405 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 405 :=
  by exact ⟨373, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_406 (hc1 : Odd 406) (hc2 : ¬ (406 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 406 :=
  by exact absurd hc1 (by decide)
private theorem exists_407 (hc1 : Odd 407) (hc2 : ¬ (407 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 407 :=
  by exact ⟨373, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_408 (hc1 : Odd 408) (hc2 : ¬ (408 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 408 :=
  by exact absurd hc1 (by decide)
private theorem exists_409 (hc1 : Odd 409) (hc2 : ¬ (409 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 409 :=
  by exact ⟨317, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_410 (hc1 : Odd 410) (hc2 : ¬ (410 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 410 :=
  by exact absurd hc1 (by decide)
private theorem exists_411 (hc1 : Odd 411) (hc2 : ¬ (411 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 411 :=
  by exact absurd (by norm_num) hc2
private theorem exists_412 (hc1 : Odd 412) (hc2 : ¬ (412 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 412 :=
  by exact absurd hc1 (by decide)
private theorem exists_413 (hc1 : Odd 413) (hc2 : ¬ (413 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 413 :=
  by exact ⟨379, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_414 (hc1 : Odd 414) (hc2 : ¬ (414 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 414 :=
  by exact absurd hc1 (by decide)
private theorem exists_415 (hc1 : Odd 415) (hc2 : ¬ (415 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 415 :=
  by exact ⟨383, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_416 (hc1 : Odd 416) (hc2 : ¬ (416 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 416 :=
  by exact absurd hc1 (by decide)
private theorem exists_417 (hc1 : Odd 417) (hc2 : ¬ (417 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 417 :=
  by exact ⟨383, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_418 (hc1 : Odd 418) (hc2 : ¬ (418 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 418 :=
  by exact absurd hc1 (by decide)
private theorem exists_419 (hc1 : Odd 419) (hc2 : ¬ (419 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 419 :=
  by exact ⟨307, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_420 (hc1 : Odd 420) (hc2 : ¬ (420 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 420 :=
  by exact absurd hc1 (by decide)
private theorem exists_421 (hc1 : Odd 421) (hc2 : ¬ (421 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 421 :=
  by exact absurd (by norm_num) hc2
private theorem exists_422 (hc1 : Odd 422) (hc2 : ¬ (422 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 422 :=
  by exact absurd hc1 (by decide)
private theorem exists_423 (hc1 : Odd 423) (hc2 : ¬ (423 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 423 :=
  by exact absurd (by norm_num) hc2
private theorem exists_424 (hc1 : Odd 424) (hc2 : ¬ (424 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 424 :=
  by exact absurd hc1 (by decide)
private theorem exists_425 (hc1 : Odd 425) (hc2 : ¬ (425 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 425 :=
  by exact ⟨409, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_426 (hc1 : Odd 426) (hc2 : ¬ (426 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 426 :=
  by exact absurd hc1 (by decide)
private theorem exists_427 (hc1 : Odd 427) (hc2 : ¬ (427 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 427 :=
  by exact ⟨353, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_428 (hc1 : Odd 428) (hc2 : ¬ (428 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 428 :=
  by exact absurd hc1 (by decide)
private theorem exists_429 (hc1 : Odd 429) (hc2 : ¬ (429 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 429 :=
  by exact ⟨397, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_430 (hc1 : Odd 430) (hc2 : ¬ (430 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 430 :=
  by exact absurd hc1 (by decide)
private theorem exists_431 (hc1 : Odd 431) (hc2 : ¬ (431 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 431 :=
  by exact ⟨397, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_432 (hc1 : Odd 432) (hc2 : ¬ (432 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 432 :=
  by exact absurd hc1 (by decide)
private theorem exists_433 (hc1 : Odd 433) (hc2 : ¬ (433 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 433 :=
  by exact absurd (by norm_num) hc2
private theorem exists_434 (hc1 : Odd 434) (hc2 : ¬ (434 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 434 :=
  by exact absurd hc1 (by decide)
private theorem exists_435 (hc1 : Odd 435) (hc2 : ¬ (435 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 435 :=
  by exact absurd (by norm_num) hc2
private theorem exists_436 (hc1 : Odd 436) (hc2 : ¬ (436 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 436 :=
  by exact absurd hc1 (by decide)
private theorem exists_437 (hc1 : Odd 437) (hc2 : ¬ (437 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 437 :=
  by exact ⟨421, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_438 (hc1 : Odd 438) (hc2 : ¬ (438 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 438 :=
  by exact absurd hc1 (by decide)
private theorem exists_439 (hc1 : Odd 439) (hc2 : ¬ (439 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 439 :=
  by exact ⟨347, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_440 (hc1 : Odd 440) (hc2 : ¬ (440 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 440 :=
  by exact absurd hc1 (by decide)
private theorem exists_441 (hc1 : Odd 441) (hc2 : ¬ (441 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 441 :=
  by exact absurd (by norm_num) hc2
private theorem exists_442 (hc1 : Odd 442) (hc2 : ¬ (442 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 442 :=
  by exact absurd hc1 (by decide)
private theorem exists_443 (hc1 : Odd 443) (hc2 : ¬ (443 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 443 :=
  by exact ⟨409, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_444 (hc1 : Odd 444) (hc2 : ¬ (444 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 444 :=
  by exact absurd hc1 (by decide)
private theorem exists_445 (hc1 : Odd 445) (hc2 : ¬ (445 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 445 :=
  by exact absurd (by norm_num) hc2
private theorem exists_446 (hc1 : Odd 446) (hc2 : ¬ (446 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 446 :=
  by exact absurd hc1 (by decide)
private theorem exists_447 (hc1 : Odd 447) (hc2 : ¬ (447 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 447 :=
  by exact ⟨433, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_448 (hc1 : Odd 448) (hc2 : ¬ (448 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 448 :=
  by exact absurd hc1 (by decide)
private theorem exists_449 (hc1 : Odd 449) (hc2 : ¬ (449 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 449 :=
  by exact ⟨433, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_450 (hc1 : Odd 450) (hc2 : ¬ (450 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 450 :=
  by exact absurd hc1 (by decide)
private theorem exists_451 (hc1 : Odd 451) (hc2 : ¬ (451 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 451 :=
  by exact absurd (by norm_num) hc2
private theorem exists_452 (hc1 : Odd 452) (hc2 : ¬ (452 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 452 :=
  by exact absurd hc1 (by decide)
private theorem exists_453 (hc1 : Odd 453) (hc2 : ¬ (453 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 453 :=
  by exact ⟨421, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_454 (hc1 : Odd 454) (hc2 : ¬ (454 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 454 :=
  by exact absurd hc1 (by decide)
private theorem exists_455 (hc1 : Odd 455) (hc2 : ¬ (455 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 455 :=
  by exact ⟨421, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_456 (hc1 : Odd 456) (hc2 : ¬ (456 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 456 :=
  by exact absurd hc1 (by decide)
private theorem exists_457 (hc1 : Odd 457) (hc2 : ¬ (457 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 457 :=
  by exact ⟨443, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_458 (hc1 : Odd 458) (hc2 : ¬ (458 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 458 :=
  by exact absurd hc1 (by decide)
private theorem exists_459 (hc1 : Odd 459) (hc2 : ¬ (459 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 459 :=
  by exact absurd (by norm_num) hc2
private theorem exists_460 (hc1 : Odd 460) (hc2 : ¬ (460 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 460 :=
  by exact absurd hc1 (by decide)
private theorem exists_461 (hc1 : Odd 461) (hc2 : ¬ (461 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 461 :=
  by exact ⟨349, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_462 (hc1 : Odd 462) (hc2 : ¬ (462 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 462 :=
  by exact absurd hc1 (by decide)
private theorem exists_463 (hc1 : Odd 463) (hc2 : ¬ (463 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 463 :=
  by exact absurd (by norm_num) hc2
private theorem exists_464 (hc1 : Odd 464) (hc2 : ¬ (464 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 464 :=
  by exact absurd hc1 (by decide)
private theorem exists_465 (hc1 : Odd 465) (hc2 : ¬ (465 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 465 :=
  by exact absurd (by norm_num) hc2
private theorem exists_466 (hc1 : Odd 466) (hc2 : ¬ (466 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 466 :=
  by exact absurd hc1 (by decide)
private theorem exists_467 (hc1 : Odd 467) (hc2 : ¬ (467 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 467 :=
  by exact ⟨433, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_468 (hc1 : Odd 468) (hc2 : ¬ (468 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 468 :=
  by exact absurd hc1 (by decide)
private theorem exists_469 (hc1 : Odd 469) (hc2 : ¬ (469 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 469 :=
  by exact absurd (by norm_num) hc2
private theorem exists_470 (hc1 : Odd 470) (hc2 : ¬ (470 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 470 :=
  by exact absurd hc1 (by decide)

private theorem block_321_345 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 345) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_321 h0 h1
  · exact exists_322 h0 h1
  · exact exists_323 h0 h1
  · exact exists_324 h0 h1
  · exact exists_325 h0 h1
  · exact exists_326 h0 h1
  · exact exists_327 h0 h1
  · exact exists_328 h0 h1
  · exact exists_329 h0 h1
  · exact exists_330 h0 h1
  · exact exists_331 h0 h1
  · exact exists_332 h0 h1
  · exact exists_333 h0 h1
  · exact exists_334 h0 h1
  · exact exists_335 h0 h1
  · exact exists_336 h0 h1
  · exact exists_337 h0 h1
  · exact exists_338 h0 h1
  · exact exists_339 h0 h1
  · exact exists_340 h0 h1
  · exact exists_341 h0 h1
  · exact exists_342 h0 h1
  · exact exists_343 h0 h1
  · exact exists_344 h0 h1
  · exact exists_345 h0 h1
private theorem block_346_370 (n : ℕ) (hlo : 346 ≤ n) (hhi : n ≤ 370) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_346 h0 h1
  · exact exists_347 h0 h1
  · exact exists_348 h0 h1
  · exact exists_349 h0 h1
  · exact exists_350 h0 h1
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
private theorem block_371_395 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 395) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
private theorem block_396_420 (n : ℕ) (hlo : 396 ≤ n) (hhi : n ≤ 420) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
private theorem block_421_445 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 445) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
private theorem block_446_470 (n : ℕ) (hlo : 446 ≤ n) (hhi : n ≤ 470) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1

private theorem of_range (n : ℕ) (hlo : 321 ≤ n) (hN : n ≤ 470) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 346 with h346 | h346
  · exact block_321_345 n hlo (Nat.lt_succ_iff.mp h346) h0 h1
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact block_346_370 n h346 (Nat.lt_succ_iff.mp h371) h0 h1
  rcases Nat.lt_or_ge n 396 with h396 | h396
  · exact block_371_395 n h371 (Nat.lt_succ_iff.mp h396) h0 h1
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact block_396_420 n h396 (Nat.lt_succ_iff.mp h421) h0 h1
  rcases Nat.lt_or_ge n 446 with h446 | h446
  · exact block_421_445 n h421 (Nat.lt_succ_iff.mp h446) h0 h1
  exact block_446_470 n h446 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 320 < n → n ≤ 470 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 470 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 321 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 470
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1
