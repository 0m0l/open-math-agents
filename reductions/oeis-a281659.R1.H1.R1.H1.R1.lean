import OMAReductions.R_oeis_a281659_R1_H1_R1
import Mathlib

/-
  Explicit witnesses for 340 < core ≤ 640 of H1 of oeis-a281659.R1.H1.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for core > 640.
-/

open OMA.S_oeis_a281659

namespace OMA.R_oeis_a281659_R1_H1_R1_H1_R1

private theorem exists_341 (hp1 : Even 341) (hp2 : Squarefree 341) (hp3 : (∀ first second : ℕ, 341 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 341 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_342 (hp1 : Even 342) (hp2 : Squarefree 342) (hp3 : (∀ first second : ℕ, 342 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 342 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_343 (hp1 : Even 343) (hp2 : Squarefree 343) (hp3 : (∀ first second : ℕ, 343 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 343 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_344 (hp1 : Even 344) (hp2 : Squarefree 344) (hp3 : (∀ first second : ℕ, 344 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 344 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_345 (hp1 : Even 345) (hp2 : Squarefree 345) (hp3 : (∀ first second : ℕ, 345 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 345 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_346 (hp1 : Even 346) (hp2 : Squarefree 346) (hp3 : (∀ first second : ℕ, 346 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 346 x y z w :=
  by exact ⟨2, 9, 6, 15, ⟨114, by decide⟩, by decide⟩
private theorem exists_347 (hp1 : Even 347) (hp2 : Squarefree 347) (hp3 : (∀ first second : ℕ, 347 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 347 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_348 (hp1 : Even 348) (hp2 : Squarefree 348) (hp3 : (∀ first second : ℕ, 348 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 348 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_349 (hp1 : Even 349) (hp2 : Squarefree 349) (hp3 : (∀ first second : ℕ, 349 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 349 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_350 (hp1 : Even 350) (hp2 : Squarefree 350) (hp3 : (∀ first second : ℕ, 350 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 350 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_351 (hp1 : Even 351) (hp2 : Squarefree 351) (hp3 : (∀ first second : ℕ, 351 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 351 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_352 (hp1 : Even 352) (hp2 : Squarefree 352) (hp3 : (∀ first second : ℕ, 352 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 352 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_353 (hp1 : Even 353) (hp2 : Squarefree 353) (hp3 : (∀ first second : ℕ, 353 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 353 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_354 (hp1 : Even 354) (hp2 : Squarefree 354) (hp3 : (∀ first second : ℕ, 354 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 354 x y z w :=
  by exact ⟨2, 17, 6, 5, ⟨82, by decide⟩, by decide⟩
private theorem exists_355 (hp1 : Even 355) (hp2 : Squarefree 355) (hp3 : (∀ first second : ℕ, 355 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 355 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_356 (hp1 : Even 356) (hp2 : Squarefree 356) (hp3 : (∀ first second : ℕ, 356 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 356 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_357 (hp1 : Even 357) (hp2 : Squarefree 357) (hp3 : (∀ first second : ℕ, 357 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 357 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_358 (hp1 : Even 358) (hp2 : Squarefree 358) (hp3 : (∀ first second : ℕ, 358 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 358 x y z w :=
  by exact ⟨2, 13, 4, 13, ⟨106, by decide⟩, by decide⟩
private theorem exists_359 (hp1 : Even 359) (hp2 : Squarefree 359) (hp3 : (∀ first second : ℕ, 359 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 359 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_360 (hp1 : Even 360) (hp2 : Squarefree 360) (hp3 : (∀ first second : ℕ, 360 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 360 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_361 (hp1 : Even 361) (hp2 : Squarefree 361) (hp3 : (∀ first second : ℕ, 361 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 361 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_362 (hp1 : Even 362) (hp2 : Squarefree 362) (hp3 : (∀ first second : ℕ, 362 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 362 x y z w :=
  by exact ⟨1, 17, 6, 6, ⟨85, by decide⟩, by decide⟩
private theorem exists_363 (hp1 : Even 363) (hp2 : Squarefree 363) (hp3 : (∀ first second : ℕ, 363 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 363 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_364 (hp1 : Even 364) (hp2 : Squarefree 364) (hp3 : (∀ first second : ℕ, 364 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 364 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_365 (hp1 : Even 365) (hp2 : Squarefree 365) (hp3 : (∀ first second : ℕ, 365 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 365 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_366 (hp1 : Even 366) (hp2 : Squarefree 366) (hp3 : (∀ first second : ℕ, 366 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 366 x y z w :=
  by exact ⟨1, 11, 12, 10, ⟨101, by decide⟩, by decide⟩
private theorem exists_367 (hp1 : Even 367) (hp2 : Squarefree 367) (hp3 : (∀ first second : ℕ, 367 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 367 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_368 (hp1 : Even 368) (hp2 : Squarefree 368) (hp3 : (∀ first second : ℕ, 368 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 368 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_369 (hp1 : Even 369) (hp2 : Squarefree 369) (hp3 : (∀ first second : ℕ, 369 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 369 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_370 (hp1 : Even 370) (hp2 : Squarefree 370) (hp3 : (∀ first second : ℕ, 370 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 370 x y z w :=
  by exact ⟨1, 0, 15, 12, ⟨111, by decide⟩, by decide⟩
private theorem exists_371 (hp1 : Even 371) (hp2 : Squarefree 371) (hp3 : (∀ first second : ℕ, 371 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 371 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_372 (hp1 : Even 372) (hp2 : Squarefree 372) (hp3 : (∀ first second : ℕ, 372 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 372 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_373 (hp1 : Even 373) (hp2 : Squarefree 373) (hp3 : (∀ first second : ℕ, 373 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 373 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_374 (hp1 : Even 374) (hp2 : Squarefree 374) (hp3 : (∀ first second : ℕ, 374 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 374 x y z w :=
  by exact ⟨3, 5, 18, 4, ⟨95, by decide⟩, by decide⟩
private theorem exists_375 (hp1 : Even 375) (hp2 : Squarefree 375) (hp3 : (∀ first second : ℕ, 375 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 375 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_376 (hp1 : Even 376) (hp2 : Squarefree 376) (hp3 : (∀ first second : ℕ, 376 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 376 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_377 (hp1 : Even 377) (hp2 : Squarefree 377) (hp3 : (∀ first second : ℕ, 377 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 377 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_378 (hp1 : Even 378) (hp2 : Squarefree 378) (hp3 : (∀ first second : ℕ, 378 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 378 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_379 (hp1 : Even 379) (hp2 : Squarefree 379) (hp3 : (∀ first second : ℕ, 379 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 379 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_380 (hp1 : Even 380) (hp2 : Squarefree 380) (hp3 : (∀ first second : ℕ, 380 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 380 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_381 (hp1 : Even 381) (hp2 : Squarefree 381) (hp3 : (∀ first second : ℕ, 381 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 381 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_382 (hp1 : Even 382) (hp2 : Squarefree 382) (hp3 : (∀ first second : ℕ, 382 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 382 x y z w :=
  by exact ⟨1, 4, 2, 19, ⟨133, by decide⟩, by decide⟩
private theorem exists_383 (hp1 : Even 383) (hp2 : Squarefree 383) (hp3 : (∀ first second : ℕ, 383 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 383 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_384 (hp1 : Even 384) (hp2 : Squarefree 384) (hp3 : (∀ first second : ℕ, 384 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 384 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_385 (hp1 : Even 385) (hp2 : Squarefree 385) (hp3 : (∀ first second : ℕ, 385 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 385 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_386 (hp1 : Even 386) (hp2 : Squarefree 386) (hp3 : (∀ first second : ℕ, 386 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 386 x y z w :=
  by exact ⟨0, 7, 16, 9, ⟨104, by decide⟩, by decide⟩
private theorem exists_387 (hp1 : Even 387) (hp2 : Squarefree 387) (hp3 : (∀ first second : ℕ, 387 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 387 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_388 (hp1 : Even 388) (hp2 : Squarefree 388) (hp3 : (∀ first second : ℕ, 388 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 388 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_389 (hp1 : Even 389) (hp2 : Squarefree 389) (hp3 : (∀ first second : ℕ, 389 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 389 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_390 (hp1 : Even 390) (hp2 : Squarefree 390) (hp3 : (∀ first second : ℕ, 390 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 390 x y z w :=
  by exact ⟨2, 11, 12, 11, ⟨106, by decide⟩, by decide⟩
private theorem exists_391 (hp1 : Even 391) (hp2 : Squarefree 391) (hp3 : (∀ first second : ℕ, 391 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 391 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_392 (hp1 : Even 392) (hp2 : Squarefree 392) (hp3 : (∀ first second : ℕ, 392 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 392 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_393 (hp1 : Even 393) (hp2 : Squarefree 393) (hp3 : (∀ first second : ℕ, 393 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 393 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_394 (hp1 : Even 394) (hp2 : Squarefree 394) (hp3 : (∀ first second : ℕ, 394 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 394 x y z w :=
  by exact ⟨1, 17, 10, 2, ⟨85, by decide⟩, by decide⟩
private theorem exists_395 (hp1 : Even 395) (hp2 : Squarefree 395) (hp3 : (∀ first second : ℕ, 395 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 395 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_396 (hp1 : Even 396) (hp2 : Squarefree 396) (hp3 : (∀ first second : ℕ, 396 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 396 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_397 (hp1 : Even 397) (hp2 : Squarefree 397) (hp3 : (∀ first second : ℕ, 397 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 397 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_398 (hp1 : Even 398) (hp2 : Squarefree 398) (hp3 : (∀ first second : ℕ, 398 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 398 x y z w :=
  by exact ⟨3, 7, 18, 4, ⟨97, by decide⟩, by decide⟩
private theorem exists_399 (hp1 : Even 399) (hp2 : Squarefree 399) (hp3 : (∀ first second : ℕ, 399 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 399 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_400 (hp1 : Even 400) (hp2 : Squarefree 400) (hp3 : (∀ first second : ℕ, 400 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 400 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_401 (hp1 : Even 401) (hp2 : Squarefree 401) (hp3 : (∀ first second : ℕ, 401 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 401 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_402 (hp1 : Even 402) (hp2 : Squarefree 402) (hp3 : (∀ first second : ℕ, 402 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 402 x y z w :=
  by exact ⟨1, 9, 8, 16, ⟨123, by decide⟩, by decide⟩
private theorem exists_403 (hp1 : Even 403) (hp2 : Squarefree 403) (hp3 : (∀ first second : ℕ, 403 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 403 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_404 (hp1 : Even 404) (hp2 : Squarefree 404) (hp3 : (∀ first second : ℕ, 404 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 404 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_405 (hp1 : Even 405) (hp2 : Squarefree 405) (hp3 : (∀ first second : ℕ, 405 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 405 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_406 (hp1 : Even 406) (hp2 : Squarefree 406) (hp3 : (∀ first second : ℕ, 406 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 406 x y z w :=
  by exact ⟨1, 1, 2, 20, ⟨139, by decide⟩, by decide⟩
private theorem exists_407 (hp1 : Even 407) (hp2 : Squarefree 407) (hp3 : (∀ first second : ℕ, 407 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 407 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_408 (hp1 : Even 408) (hp2 : Squarefree 408) (hp3 : (∀ first second : ℕ, 408 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 408 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_409 (hp1 : Even 409) (hp2 : Squarefree 409) (hp3 : (∀ first second : ℕ, 409 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 409 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_410 (hp1 : Even 410) (hp2 : Squarefree 410) (hp3 : (∀ first second : ℕ, 410 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 410 x y z w :=
  by exact ⟨9, 10, 2, 15, ⟨115, by decide⟩, by decide⟩
private theorem exists_411 (hp1 : Even 411) (hp2 : Squarefree 411) (hp3 : (∀ first second : ℕ, 411 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 411 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_412 (hp1 : Even 412) (hp2 : Squarefree 412) (hp3 : (∀ first second : ℕ, 412 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 412 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_413 (hp1 : Even 413) (hp2 : Squarefree 413) (hp3 : (∀ first second : ℕ, 413 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 413 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_414 (hp1 : Even 414) (hp2 : Squarefree 414) (hp3 : (∀ first second : ℕ, 414 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 414 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_415 (hp1 : Even 415) (hp2 : Squarefree 415) (hp3 : (∀ first second : ℕ, 415 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 415 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_416 (hp1 : Even 416) (hp2 : Squarefree 416) (hp3 : (∀ first second : ℕ, 416 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 416 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_417 (hp1 : Even 417) (hp2 : Squarefree 417) (hp3 : (∀ first second : ℕ, 417 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 417 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_418 (hp1 : Even 418) (hp2 : Squarefree 418) (hp3 : (∀ first second : ℕ, 418 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 418 x y z w :=
  by exact ⟨1, 11, 14, 10, ⟨107, by decide⟩, by decide⟩
private theorem exists_419 (hp1 : Even 419) (hp2 : Squarefree 419) (hp3 : (∀ first second : ℕ, 419 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 419 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_420 (hp1 : Even 420) (hp2 : Squarefree 420) (hp3 : (∀ first second : ℕ, 420 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 420 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_421 (hp1 : Even 421) (hp2 : Squarefree 421) (hp3 : (∀ first second : ℕ, 421 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 421 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_422 (hp1 : Even 422) (hp2 : Squarefree 422) (hp3 : (∀ first second : ℕ, 422 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 422 x y z w :=
  by exact ⟨3, 20, 3, 2, ⟨83, by decide⟩, by decide⟩
private theorem exists_423 (hp1 : Even 423) (hp2 : Squarefree 423) (hp3 : (∀ first second : ℕ, 423 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 423 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_424 (hp1 : Even 424) (hp2 : Squarefree 424) (hp3 : (∀ first second : ℕ, 424 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 424 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_425 (hp1 : Even 425) (hp2 : Squarefree 425) (hp3 : (∀ first second : ℕ, 425 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 425 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_426 (hp1 : Even 426) (hp2 : Squarefree 426) (hp3 : (∀ first second : ℕ, 426 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 426 x y z w :=
  by exact ⟨0, 1, 20, 5, ⟨104, by decide⟩, by decide⟩
private theorem exists_427 (hp1 : Even 427) (hp2 : Squarefree 427) (hp3 : (∀ first second : ℕ, 427 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 427 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_428 (hp1 : Even 428) (hp2 : Squarefree 428) (hp3 : (∀ first second : ℕ, 428 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 428 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_429 (hp1 : Even 429) (hp2 : Squarefree 429) (hp3 : (∀ first second : ℕ, 429 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 429 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_430 (hp1 : Even 430) (hp2 : Squarefree 430) (hp3 : (∀ first second : ℕ, 430 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 430 x y z w :=
  by exact ⟨1, 5, 20, 2, ⟨101, by decide⟩, by decide⟩
private theorem exists_431 (hp1 : Even 431) (hp2 : Squarefree 431) (hp3 : (∀ first second : ℕ, 431 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 431 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_432 (hp1 : Even 432) (hp2 : Squarefree 432) (hp3 : (∀ first second : ℕ, 432 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 432 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_433 (hp1 : Even 433) (hp2 : Squarefree 433) (hp3 : (∀ first second : ℕ, 433 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 433 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_434 (hp1 : Even 434) (hp2 : Squarefree 434) (hp3 : (∀ first second : ℕ, 434 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 434 x y z w :=
  by exact ⟨0, 3, 16, 13, ⟨120, by decide⟩, by decide⟩
private theorem exists_435 (hp1 : Even 435) (hp2 : Squarefree 435) (hp3 : (∀ first second : ℕ, 435 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 435 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_436 (hp1 : Even 436) (hp2 : Squarefree 436) (hp3 : (∀ first second : ℕ, 436 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 436 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_437 (hp1 : Even 437) (hp2 : Squarefree 437) (hp3 : (∀ first second : ℕ, 437 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 437 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_438 (hp1 : Even 438) (hp2 : Squarefree 438) (hp3 : (∀ first second : ℕ, 438 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 438 x y z w :=
  by exact ⟨1, 17, 12, 2, ⟨91, by decide⟩, by decide⟩
private theorem exists_439 (hp1 : Even 439) (hp2 : Squarefree 439) (hp3 : (∀ first second : ℕ, 439 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 439 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_440 (hp1 : Even 440) (hp2 : Squarefree 440) (hp3 : (∀ first second : ℕ, 440 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 440 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_441 (hp1 : Even 441) (hp2 : Squarefree 441) (hp3 : (∀ first second : ℕ, 441 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 441 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_442 (hp1 : Even 442) (hp2 : Squarefree 442) (hp3 : (∀ first second : ℕ, 442 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 442 x y z w :=
  by exact ⟨1, 14, 14, 7, ⟨101, by decide⟩, by decide⟩
private theorem exists_443 (hp1 : Even 443) (hp2 : Squarefree 443) (hp3 : (∀ first second : ℕ, 443 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 443 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_444 (hp1 : Even 444) (hp2 : Squarefree 444) (hp3 : (∀ first second : ℕ, 444 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 444 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_445 (hp1 : Even 445) (hp2 : Squarefree 445) (hp3 : (∀ first second : ℕ, 445 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 445 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_446 (hp1 : Even 446) (hp2 : Squarefree 446) (hp3 : (∀ first second : ℕ, 446 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 446 x y z w :=
  by exact ⟨3, 6, 1, 20, ⟨141, by decide⟩, by decide⟩
private theorem exists_447 (hp1 : Even 447) (hp2 : Squarefree 447) (hp3 : (∀ first second : ℕ, 447 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 447 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_448 (hp1 : Even 448) (hp2 : Squarefree 448) (hp3 : (∀ first second : ℕ, 448 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 448 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_449 (hp1 : Even 449) (hp2 : Squarefree 449) (hp3 : (∀ first second : ℕ, 449 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 449 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_450 (hp1 : Even 450) (hp2 : Squarefree 450) (hp3 : (∀ first second : ℕ, 450 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 450 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_451 (hp1 : Even 451) (hp2 : Squarefree 451) (hp3 : (∀ first second : ℕ, 451 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 451 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_452 (hp1 : Even 452) (hp2 : Squarefree 452) (hp3 : (∀ first second : ℕ, 452 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 452 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_453 (hp1 : Even 453) (hp2 : Squarefree 453) (hp3 : (∀ first second : ℕ, 453 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 453 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_454 (hp1 : Even 454) (hp2 : Squarefree 454) (hp3 : (∀ first second : ℕ, 454 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 454 x y z w :=
  by exact ⟨1, 2, 7, 20, ⟨143, by decide⟩, by decide⟩
private theorem exists_455 (hp1 : Even 455) (hp2 : Squarefree 455) (hp3 : (∀ first second : ℕ, 455 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 455 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_456 (hp1 : Even 456) (hp2 : Squarefree 456) (hp3 : (∀ first second : ℕ, 456 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 456 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_457 (hp1 : Even 457) (hp2 : Squarefree 457) (hp3 : (∀ first second : ℕ, 457 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 457 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_458 (hp1 : Even 458) (hp2 : Squarefree 458) (hp3 : (∀ first second : ℕ, 458 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 458 x y z w :=
  by exact ⟨0, 7, 20, 3, ⟨104, by decide⟩, by decide⟩
private theorem exists_459 (hp1 : Even 459) (hp2 : Squarefree 459) (hp3 : (∀ first second : ℕ, 459 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 459 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_460 (hp1 : Even 460) (hp2 : Squarefree 460) (hp3 : (∀ first second : ℕ, 460 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 460 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_461 (hp1 : Even 461) (hp2 : Squarefree 461) (hp3 : (∀ first second : ℕ, 461 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 461 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_462 (hp1 : Even 462) (hp2 : Squarefree 462) (hp3 : (∀ first second : ℕ, 462 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 462 x y z w :=
  by exact ⟨1, 6, 19, 8, ⟨111, by decide⟩, by decide⟩
private theorem exists_463 (hp1 : Even 463) (hp2 : Squarefree 463) (hp3 : (∀ first second : ℕ, 463 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 463 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_464 (hp1 : Even 464) (hp2 : Squarefree 464) (hp3 : (∀ first second : ℕ, 464 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 464 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_465 (hp1 : Even 465) (hp2 : Squarefree 465) (hp3 : (∀ first second : ℕ, 465 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 465 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_466 (hp1 : Even 466) (hp2 : Squarefree 466) (hp3 : (∀ first second : ℕ, 466 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 466 x y z w :=
  by exact ⟨5, 9, 18, 6, ⟨105, by decide⟩, by decide⟩
private theorem exists_467 (hp1 : Even 467) (hp2 : Squarefree 467) (hp3 : (∀ first second : ℕ, 467 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 467 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_468 (hp1 : Even 468) (hp2 : Squarefree 468) (hp3 : (∀ first second : ℕ, 468 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 468 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_469 (hp1 : Even 469) (hp2 : Squarefree 469) (hp3 : (∀ first second : ℕ, 469 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 469 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_470 (hp1 : Even 470) (hp2 : Squarefree 470) (hp3 : (∀ first second : ℕ, 470 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 470 x y z w :=
  by exact ⟨5, 20, 6, 3, ⟨89, by decide⟩, by decide⟩
private theorem exists_471 (hp1 : Even 471) (hp2 : Squarefree 471) (hp3 : (∀ first second : ℕ, 471 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 471 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_472 (hp1 : Even 472) (hp2 : Squarefree 472) (hp3 : (∀ first second : ℕ, 472 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 472 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_473 (hp1 : Even 473) (hp2 : Squarefree 473) (hp3 : (∀ first second : ℕ, 473 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 473 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_474 (hp1 : Even 474) (hp2 : Squarefree 474) (hp3 : (∀ first second : ℕ, 474 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 474 x y z w :=
  by exact ⟨1, 8, 3, 20, ⟨143, by decide⟩, by decide⟩
private theorem exists_475 (hp1 : Even 475) (hp2 : Squarefree 475) (hp3 : (∀ first second : ℕ, 475 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 475 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_476 (hp1 : Even 476) (hp2 : Squarefree 476) (hp3 : (∀ first second : ℕ, 476 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 476 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_477 (hp1 : Even 477) (hp2 : Squarefree 477) (hp3 : (∀ first second : ℕ, 477 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 477 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_478 (hp1 : Even 478) (hp2 : Squarefree 478) (hp3 : (∀ first second : ℕ, 478 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 478 x y z w :=
  by exact ⟨1, 0, 21, 6, ⟨111, by decide⟩, by decide⟩
private theorem exists_479 (hp1 : Even 479) (hp2 : Squarefree 479) (hp3 : (∀ first second : ℕ, 479 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 479 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_480 (hp1 : Even 480) (hp2 : Squarefree 480) (hp3 : (∀ first second : ℕ, 480 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 480 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_481 (hp1 : Even 481) (hp2 : Squarefree 481) (hp3 : (∀ first second : ℕ, 481 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 481 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_482 (hp1 : Even 482) (hp2 : Squarefree 482) (hp3 : (∀ first second : ℕ, 482 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 482 x y z w :=
  by exact ⟨1, 11, 18, 6, ⟨107, by decide⟩, by decide⟩
private theorem exists_483 (hp1 : Even 483) (hp2 : Squarefree 483) (hp3 : (∀ first second : ℕ, 483 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 483 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_484 (hp1 : Even 484) (hp2 : Squarefree 484) (hp3 : (∀ first second : ℕ, 484 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 484 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_485 (hp1 : Even 485) (hp2 : Squarefree 485) (hp3 : (∀ first second : ℕ, 485 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 485 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_486 (hp1 : Even 486) (hp2 : Squarefree 486) (hp3 : (∀ first second : ℕ, 486 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 486 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_487 (hp1 : Even 487) (hp2 : Squarefree 487) (hp3 : (∀ first second : ℕ, 487 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 487 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_488 (hp1 : Even 488) (hp2 : Squarefree 488) (hp3 : (∀ first second : ℕ, 488 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 488 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_489 (hp1 : Even 489) (hp2 : Squarefree 489) (hp3 : (∀ first second : ℕ, 489 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 489 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_490 (hp1 : Even 490) (hp2 : Squarefree 490) (hp3 : (∀ first second : ℕ, 490 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 490 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_491 (hp1 : Even 491) (hp2 : Squarefree 491) (hp3 : (∀ first second : ℕ, 491 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 491 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_492 (hp1 : Even 492) (hp2 : Squarefree 492) (hp3 : (∀ first second : ℕ, 492 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 492 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_493 (hp1 : Even 493) (hp2 : Squarefree 493) (hp3 : (∀ first second : ℕ, 493 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 493 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_494 (hp1 : Even 494) (hp2 : Squarefree 494) (hp3 : (∀ first second : ℕ, 494 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 494 x y z w :=
  by exact ⟨3, 17, 14, 0, ⟨97, by decide⟩, by decide⟩
private theorem exists_495 (hp1 : Even 495) (hp2 : Squarefree 495) (hp3 : (∀ first second : ℕ, 495 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 495 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_496 (hp1 : Even 496) (hp2 : Squarefree 496) (hp3 : (∀ first second : ℕ, 496 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 496 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_497 (hp1 : Even 497) (hp2 : Squarefree 497) (hp3 : (∀ first second : ℕ, 497 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 497 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_498 (hp1 : Even 498) (hp2 : Squarefree 498) (hp3 : (∀ first second : ℕ, 498 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 498 x y z w :=
  by exact ⟨1, 12, 17, 8, ⟨111, by decide⟩, by decide⟩
private theorem exists_499 (hp1 : Even 499) (hp2 : Squarefree 499) (hp3 : (∀ first second : ℕ, 499 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 499 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_500 (hp1 : Even 500) (hp2 : Squarefree 500) (hp3 : (∀ first second : ℕ, 500 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 500 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_501 (hp1 : Even 501) (hp2 : Squarefree 501) (hp3 : (∀ first second : ℕ, 501 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 501 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_502 (hp1 : Even 502) (hp2 : Squarefree 502) (hp3 : (∀ first second : ℕ, 502 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 502 x y z w :=
  by exact ⟨2, 11, 16, 11, ⟨118, by decide⟩, by decide⟩
private theorem exists_503 (hp1 : Even 503) (hp2 : Squarefree 503) (hp3 : (∀ first second : ℕ, 503 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 503 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_504 (hp1 : Even 504) (hp2 : Squarefree 504) (hp3 : (∀ first second : ℕ, 504 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 504 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_505 (hp1 : Even 505) (hp2 : Squarefree 505) (hp3 : (∀ first second : ℕ, 505 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 505 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_506 (hp1 : Even 506) (hp2 : Squarefree 506) (hp3 : (∀ first second : ℕ, 506 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 506 x y z w :=
  by exact ⟨1, 8, 0, 21, ⟨149, by decide⟩, by decide⟩
private theorem exists_507 (hp1 : Even 507) (hp2 : Squarefree 507) (hp3 : (∀ first second : ℕ, 507 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 507 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_508 (hp1 : Even 508) (hp2 : Squarefree 508) (hp3 : (∀ first second : ℕ, 508 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 508 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_509 (hp1 : Even 509) (hp2 : Squarefree 509) (hp3 : (∀ first second : ℕ, 509 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 509 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_510 (hp1 : Even 510) (hp2 : Squarefree 510) (hp3 : (∀ first second : ℕ, 510 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 510 x y z w :=
  by exact ⟨1, 10, 3, 20, ⟨145, by decide⟩, by decide⟩
private theorem exists_511 (hp1 : Even 511) (hp2 : Squarefree 511) (hp3 : (∀ first second : ℕ, 511 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 511 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_512 (hp1 : Even 512) (hp2 : Squarefree 512) (hp3 : (∀ first second : ℕ, 512 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 512 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_513 (hp1 : Even 513) (hp2 : Squarefree 513) (hp3 : (∀ first second : ℕ, 513 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 513 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_514 (hp1 : Even 514) (hp2 : Squarefree 514) (hp3 : (∀ first second : ℕ, 514 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 514 x y z w :=
  by exact ⟨2, 5, 22, 1, ⟨110, by decide⟩, by decide⟩
private theorem exists_515 (hp1 : Even 515) (hp2 : Squarefree 515) (hp3 : (∀ first second : ℕ, 515 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 515 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_516 (hp1 : Even 516) (hp2 : Squarefree 516) (hp3 : (∀ first second : ℕ, 516 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 516 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_517 (hp1 : Even 517) (hp2 : Squarefree 517) (hp3 : (∀ first second : ℕ, 517 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 517 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_518 (hp1 : Even 518) (hp2 : Squarefree 518) (hp3 : (∀ first second : ℕ, 518 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 518 x y z w :=
  by exact ⟨3, 8, 21, 2, ⟨109, by decide⟩, by decide⟩
private theorem exists_519 (hp1 : Even 519) (hp2 : Squarefree 519) (hp3 : (∀ first second : ℕ, 519 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 519 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_520 (hp1 : Even 520) (hp2 : Squarefree 520) (hp3 : (∀ first second : ℕ, 520 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 520 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_521 (hp1 : Even 521) (hp2 : Squarefree 521) (hp3 : (∀ first second : ℕ, 521 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 521 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_522 (hp1 : Even 522) (hp2 : Squarefree 522) (hp3 : (∀ first second : ℕ, 522 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 522 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_523 (hp1 : Even 523) (hp2 : Squarefree 523) (hp3 : (∀ first second : ℕ, 523 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 523 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_524 (hp1 : Even 524) (hp2 : Squarefree 524) (hp3 : (∀ first second : ℕ, 524 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 524 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_525 (hp1 : Even 525) (hp2 : Squarefree 525) (hp3 : (∀ first second : ℕ, 525 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 525 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_526 (hp1 : Even 526) (hp2 : Squarefree 526) (hp3 : (∀ first second : ℕ, 526 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 526 x y z w :=
  by exact ⟨1, 5, 4, 22, ⟨155, by decide⟩, by decide⟩
private theorem exists_527 (hp1 : Even 527) (hp2 : Squarefree 527) (hp3 : (∀ first second : ℕ, 527 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 527 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_528 (hp1 : Even 528) (hp2 : Squarefree 528) (hp3 : (∀ first second : ℕ, 528 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 528 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_529 (hp1 : Even 529) (hp2 : Squarefree 529) (hp3 : (∀ first second : ℕ, 529 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 529 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_530 (hp1 : Even 530) (hp2 : Squarefree 530) (hp3 : (∀ first second : ℕ, 530 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 530 x y z w :=
  by exact ⟨0, 5, 8, 21, ⟨152, by decide⟩, by decide⟩
private theorem exists_531 (hp1 : Even 531) (hp2 : Squarefree 531) (hp3 : (∀ first second : ℕ, 531 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 531 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_532 (hp1 : Even 532) (hp2 : Squarefree 532) (hp3 : (∀ first second : ℕ, 532 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 532 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_533 (hp1 : Even 533) (hp2 : Squarefree 533) (hp3 : (∀ first second : ℕ, 533 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 533 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_534 (hp1 : Even 534) (hp2 : Squarefree 534) (hp3 : (∀ first second : ℕ, 534 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 534 x y z w :=
  by exact ⟨1, 2, 23, 0, ⟨113, by decide⟩, by decide⟩
private theorem exists_535 (hp1 : Even 535) (hp2 : Squarefree 535) (hp3 : (∀ first second : ℕ, 535 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 535 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_536 (hp1 : Even 536) (hp2 : Squarefree 536) (hp3 : (∀ first second : ℕ, 536 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 536 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_537 (hp1 : Even 537) (hp2 : Squarefree 537) (hp3 : (∀ first second : ℕ, 537 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 537 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_538 (hp1 : Even 538) (hp2 : Squarefree 538) (hp3 : (∀ first second : ℕ, 538 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 538 x y z w :=
  by exact ⟨1, 16, 16, 5, ⟨107, by decide⟩, by decide⟩
private theorem exists_539 (hp1 : Even 539) (hp2 : Squarefree 539) (hp3 : (∀ first second : ℕ, 539 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 539 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_540 (hp1 : Even 540) (hp2 : Squarefree 540) (hp3 : (∀ first second : ℕ, 540 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 540 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_541 (hp1 : Even 541) (hp2 : Squarefree 541) (hp3 : (∀ first second : ℕ, 541 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 541 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_542 (hp1 : Even 542) (hp2 : Squarefree 542) (hp3 : (∀ first second : ℕ, 542 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 542 x y z w :=
  by exact ⟨3, 16, 14, 9, ⟨113, by decide⟩, by decide⟩
private theorem exists_543 (hp1 : Even 543) (hp2 : Squarefree 543) (hp3 : (∀ first second : ℕ, 543 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 543 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_544 (hp1 : Even 544) (hp2 : Squarefree 544) (hp3 : (∀ first second : ℕ, 544 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 544 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_545 (hp1 : Even 545) (hp2 : Squarefree 545) (hp3 : (∀ first second : ℕ, 545 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 545 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_546 (hp1 : Even 546) (hp2 : Squarefree 546) (hp3 : (∀ first second : ℕ, 546 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 546 x y z w :=
  by exact ⟨0, 17, 16, 1, ⟨104, by decide⟩, by decide⟩
private theorem exists_547 (hp1 : Even 547) (hp2 : Squarefree 547) (hp3 : (∀ first second : ℕ, 547 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 547 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_548 (hp1 : Even 548) (hp2 : Squarefree 548) (hp3 : (∀ first second : ℕ, 548 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 548 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_549 (hp1 : Even 549) (hp2 : Squarefree 549) (hp3 : (∀ first second : ℕ, 549 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 549 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_550 (hp1 : Even 550) (hp2 : Squarefree 550) (hp3 : (∀ first second : ℕ, 550 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 550 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_551 (hp1 : Even 551) (hp2 : Squarefree 551) (hp3 : (∀ first second : ℕ, 551 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 551 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_552 (hp1 : Even 552) (hp2 : Squarefree 552) (hp3 : (∀ first second : ℕ, 552 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 552 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_553 (hp1 : Even 553) (hp2 : Squarefree 553) (hp3 : (∀ first second : ℕ, 553 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 553 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_554 (hp1 : Even 554) (hp2 : Squarefree 554) (hp3 : (∀ first second : ℕ, 554 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 554 x y z w :=
  by exact ⟨1, 2, 15, 18, ⟨145, by decide⟩, by decide⟩
private theorem exists_555 (hp1 : Even 555) (hp2 : Squarefree 555) (hp3 : (∀ first second : ℕ, 555 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 555 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_556 (hp1 : Even 556) (hp2 : Squarefree 556) (hp3 : (∀ first second : ℕ, 556 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 556 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_557 (hp1 : Even 557) (hp2 : Squarefree 557) (hp3 : (∀ first second : ℕ, 557 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 557 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_558 (hp1 : Even 558) (hp2 : Squarefree 558) (hp3 : (∀ first second : ℕ, 558 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 558 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_559 (hp1 : Even 559) (hp2 : Squarefree 559) (hp3 : (∀ first second : ℕ, 559 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 559 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_560 (hp1 : Even 560) (hp2 : Squarefree 560) (hp3 : (∀ first second : ℕ, 560 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 560 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_561 (hp1 : Even 561) (hp2 : Squarefree 561) (hp3 : (∀ first second : ℕ, 561 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 561 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_562 (hp1 : Even 562) (hp2 : Squarefree 562) (hp3 : (∀ first second : ℕ, 562 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 562 x y z w :=
  by exact ⟨0, 11, 0, 21, ⟨152, by decide⟩, by decide⟩
private theorem exists_563 (hp1 : Even 563) (hp2 : Squarefree 563) (hp3 : (∀ first second : ℕ, 563 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 563 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_564 (hp1 : Even 564) (hp2 : Squarefree 564) (hp3 : (∀ first second : ℕ, 564 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 564 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_565 (hp1 : Even 565) (hp2 : Squarefree 565) (hp3 : (∀ first second : ℕ, 565 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 565 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_566 (hp1 : Even 566) (hp2 : Squarefree 566) (hp3 : (∀ first second : ℕ, 566 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 566 x y z w :=
  by exact ⟨1, 23, 0, 6, ⟨101, by decide⟩, by decide⟩
private theorem exists_567 (hp1 : Even 567) (hp2 : Squarefree 567) (hp3 : (∀ first second : ℕ, 567 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 567 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_568 (hp1 : Even 568) (hp2 : Squarefree 568) (hp3 : (∀ first second : ℕ, 568 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 568 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_569 (hp1 : Even 569) (hp2 : Squarefree 569) (hp3 : (∀ first second : ℕ, 569 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 569 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_570 (hp1 : Even 570) (hp2 : Squarefree 570) (hp3 : (∀ first second : ℕ, 570 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 570 x y z w :=
  by exact ⟨2, 9, 22, 1, ⟨114, by decide⟩, by decide⟩
private theorem exists_571 (hp1 : Even 571) (hp2 : Squarefree 571) (hp3 : (∀ first second : ℕ, 571 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 571 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_572 (hp1 : Even 572) (hp2 : Squarefree 572) (hp3 : (∀ first second : ℕ, 572 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 572 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_573 (hp1 : Even 573) (hp2 : Squarefree 573) (hp3 : (∀ first second : ℕ, 573 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 573 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_574 (hp1 : Even 574) (hp2 : Squarefree 574) (hp3 : (∀ first second : ℕ, 574 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 574 x y z w :=
  by exact ⟨2, 11, 20, 7, ⟨118, by decide⟩, by decide⟩
private theorem exists_575 (hp1 : Even 575) (hp2 : Squarefree 575) (hp3 : (∀ first second : ℕ, 575 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 575 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_576 (hp1 : Even 576) (hp2 : Squarefree 576) (hp3 : (∀ first second : ℕ, 576 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 576 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_577 (hp1 : Even 577) (hp2 : Squarefree 577) (hp3 : (∀ first second : ℕ, 577 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 577 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_578 (hp1 : Even 578) (hp2 : Squarefree 578) (hp3 : (∀ first second : ℕ, 578 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 578 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 17 (by decide))
private theorem exists_579 (hp1 : Even 579) (hp2 : Squarefree 579) (hp3 : (∀ first second : ℕ, 579 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 579 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_580 (hp1 : Even 580) (hp2 : Squarefree 580) (hp3 : (∀ first second : ℕ, 580 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 580 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_581 (hp1 : Even 581) (hp2 : Squarefree 581) (hp3 : (∀ first second : ℕ, 581 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 581 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_582 (hp1 : Even 582) (hp2 : Squarefree 582) (hp3 : (∀ first second : ℕ, 582 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 582 x y z w :=
  by exact ⟨1, 9, 22, 4, ⟨117, by decide⟩, by decide⟩
private theorem exists_583 (hp1 : Even 583) (hp2 : Squarefree 583) (hp3 : (∀ first second : ℕ, 583 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 583 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_584 (hp1 : Even 584) (hp2 : Squarefree 584) (hp3 : (∀ first second : ℕ, 584 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 584 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_585 (hp1 : Even 585) (hp2 : Squarefree 585) (hp3 : (∀ first second : ℕ, 585 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 585 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_586 (hp1 : Even 586) (hp2 : Squarefree 586) (hp3 : (∀ first second : ℕ, 586 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 586 x y z w :=
  by exact ⟨1, 18, 15, 6, ⟨111, by decide⟩, by decide⟩
private theorem exists_587 (hp1 : Even 587) (hp2 : Squarefree 587) (hp3 : (∀ first second : ℕ, 587 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 587 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_588 (hp1 : Even 588) (hp2 : Squarefree 588) (hp3 : (∀ first second : ℕ, 588 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 588 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_589 (hp1 : Even 589) (hp2 : Squarefree 589) (hp3 : (∀ first second : ℕ, 589 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 589 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_590 (hp1 : Even 590) (hp2 : Squarefree 590) (hp3 : (∀ first second : ℕ, 590 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 590 x y z w :=
  by exact ⟨3, 6, 17, 16, ⟨141, by decide⟩, by decide⟩
private theorem exists_591 (hp1 : Even 591) (hp2 : Squarefree 591) (hp3 : (∀ first second : ℕ, 591 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 591 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_592 (hp1 : Even 592) (hp2 : Squarefree 592) (hp3 : (∀ first second : ℕ, 592 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 592 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_593 (hp1 : Even 593) (hp2 : Squarefree 593) (hp3 : (∀ first second : ℕ, 593 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 593 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_594 (hp1 : Even 594) (hp2 : Squarefree 594) (hp3 : (∀ first second : ℕ, 594 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 594 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_595 (hp1 : Even 595) (hp2 : Squarefree 595) (hp3 : (∀ first second : ℕ, 595 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 595 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_596 (hp1 : Even 596) (hp2 : Squarefree 596) (hp3 : (∀ first second : ℕ, 596 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 596 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_597 (hp1 : Even 597) (hp2 : Squarefree 597) (hp3 : (∀ first second : ℕ, 597 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 597 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_598 (hp1 : Even 598) (hp2 : Squarefree 598) (hp3 : (∀ first second : ℕ, 598 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 598 x y z w :=
  by exact ⟨1, 23, 8, 2, ⟨101, by decide⟩, by decide⟩
private theorem exists_599 (hp1 : Even 599) (hp2 : Squarefree 599) (hp3 : (∀ first second : ℕ, 599 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 599 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_600 (hp1 : Even 600) (hp2 : Squarefree 600) (hp3 : (∀ first second : ℕ, 600 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 600 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_601 (hp1 : Even 601) (hp2 : Squarefree 601) (hp3 : (∀ first second : ℕ, 601 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 601 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_602 (hp1 : Even 602) (hp2 : Squarefree 602) (hp3 : (∀ first second : ℕ, 602 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 602 x y z w :=
  by exact ⟨3, 3, 22, 10, ⟨129, by decide⟩, by decide⟩
private theorem exists_603 (hp1 : Even 603) (hp2 : Squarefree 603) (hp3 : (∀ first second : ℕ, 603 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 603 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_604 (hp1 : Even 604) (hp2 : Squarefree 604) (hp3 : (∀ first second : ℕ, 604 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 604 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_605 (hp1 : Even 605) (hp2 : Squarefree 605) (hp3 : (∀ first second : ℕ, 605 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 605 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_606 (hp1 : Even 606) (hp2 : Squarefree 606) (hp3 : (∀ first second : ℕ, 606 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 606 x y z w :=
  by exact ⟨5, 2, 24, 1, ⟨119, by decide⟩, by decide⟩
private theorem exists_607 (hp1 : Even 607) (hp2 : Squarefree 607) (hp3 : (∀ first second : ℕ, 607 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 607 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_608 (hp1 : Even 608) (hp2 : Squarefree 608) (hp3 : (∀ first second : ℕ, 608 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 608 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_609 (hp1 : Even 609) (hp2 : Squarefree 609) (hp3 : (∀ first second : ℕ, 609 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 609 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_610 (hp1 : Even 610) (hp2 : Squarefree 610) (hp3 : (∀ first second : ℕ, 610 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 610 x y z w :=
  by exact ⟨5, 20, 13, 4, ⟨107, by decide⟩, by decide⟩
private theorem exists_611 (hp1 : Even 611) (hp2 : Squarefree 611) (hp3 : (∀ first second : ℕ, 611 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 611 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_612 (hp1 : Even 612) (hp2 : Squarefree 612) (hp3 : (∀ first second : ℕ, 612 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 612 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_613 (hp1 : Even 613) (hp2 : Squarefree 613) (hp3 : (∀ first second : ℕ, 613 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 613 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_614 (hp1 : Even 614) (hp2 : Squarefree 614) (hp3 : (∀ first second : ℕ, 614 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 614 x y z w :=
  by exact ⟨15, 17, 0, 10, ⟨107, by decide⟩, by decide⟩
private theorem exists_615 (hp1 : Even 615) (hp2 : Squarefree 615) (hp3 : (∀ first second : ℕ, 615 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 615 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_616 (hp1 : Even 616) (hp2 : Squarefree 616) (hp3 : (∀ first second : ℕ, 616 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 616 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_617 (hp1 : Even 617) (hp2 : Squarefree 617) (hp3 : (∀ first second : ℕ, 617 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 617 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_618 (hp1 : Even 618) (hp2 : Squarefree 618) (hp3 : (∀ first second : ℕ, 618 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 618 x y z w :=
  by exact ⟨0, 7, 20, 13, ⟨136, by decide⟩, by decide⟩
private theorem exists_619 (hp1 : Even 619) (hp2 : Squarefree 619) (hp3 : (∀ first second : ℕ, 619 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 619 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_620 (hp1 : Even 620) (hp2 : Squarefree 620) (hp3 : (∀ first second : ℕ, 620 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 620 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_621 (hp1 : Even 621) (hp2 : Squarefree 621) (hp3 : (∀ first second : ℕ, 621 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 621 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_622 (hp1 : Even 622) (hp2 : Squarefree 622) (hp3 : (∀ first second : ℕ, 622 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 622 x y z w :=
  by exact ⟨1, 2, 19, 16, ⟨145, by decide⟩, by decide⟩
private theorem exists_623 (hp1 : Even 623) (hp2 : Squarefree 623) (hp3 : (∀ first second : ℕ, 623 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 623 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_624 (hp1 : Even 624) (hp2 : Squarefree 624) (hp3 : (∀ first second : ℕ, 624 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 624 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_625 (hp1 : Even 625) (hp2 : Squarefree 625) (hp3 : (∀ first second : ℕ, 625 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 625 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_626 (hp1 : Even 626) (hp2 : Squarefree 626) (hp3 : (∀ first second : ℕ, 626 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 626 x y z w :=
  by exact ⟨0, 21, 8, 11, ⟨120, by decide⟩, by decide⟩
private theorem exists_627 (hp1 : Even 627) (hp2 : Squarefree 627) (hp3 : (∀ first second : ℕ, 627 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 627 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_628 (hp1 : Even 628) (hp2 : Squarefree 628) (hp3 : (∀ first second : ℕ, 628 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 628 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_629 (hp1 : Even 629) (hp2 : Squarefree 629) (hp3 : (∀ first second : ℕ, 629 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 629 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_630 (hp1 : Even 630) (hp2 : Squarefree 630) (hp3 : (∀ first second : ℕ, 630 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 630 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_631 (hp1 : Even 631) (hp2 : Squarefree 631) (hp3 : (∀ first second : ℕ, 631 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 631 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_632 (hp1 : Even 632) (hp2 : Squarefree 632) (hp3 : (∀ first second : ℕ, 632 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 632 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_633 (hp1 : Even 633) (hp2 : Squarefree 633) (hp3 : (∀ first second : ℕ, 633 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 633 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_634 (hp1 : Even 634) (hp2 : Squarefree 634) (hp3 : (∀ first second : ℕ, 634 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 634 x y z w :=
  by exact ⟨3, 20, 15, 0, ⟨109, by decide⟩, by decide⟩
private theorem exists_635 (hp1 : Even 635) (hp2 : Squarefree 635) (hp3 : (∀ first second : ℕ, 635 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 635 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_636 (hp1 : Even 636) (hp2 : Squarefree 636) (hp3 : (∀ first second : ℕ, 636 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 636 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_637 (hp1 : Even 637) (hp2 : Squarefree 637) (hp3 : (∀ first second : ℕ, 637 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 637 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_638 (hp1 : Even 638) (hp2 : Squarefree 638) (hp3 : (∀ first second : ℕ, 638 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 638 x y z w :=
  by exact ⟨5, 8, 15, 18, ⟨149, by decide⟩, by decide⟩
private theorem exists_639 (hp1 : Even 639) (hp2 : Squarefree 639) (hp3 : (∀ first second : ℕ, 639 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 639 x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_640 (hp1 : Even 640) (hp2 : Squarefree 640) (hp3 : (∀ first second : ℕ, 640 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P 640 x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 2 (by decide))
private theorem exists_block_341_360 (core : ℕ) (hlo : 341 ≤ core) (hhi : core ≤ 360) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_341 hp1 hp2 hp3
  · exact exists_342 hp1 hp2 hp3
  · exact exists_343 hp1 hp2 hp3
  · exact exists_344 hp1 hp2 hp3
  · exact exists_345 hp1 hp2 hp3
  · exact exists_346 hp1 hp2 hp3
  · exact exists_347 hp1 hp2 hp3
  · exact exists_348 hp1 hp2 hp3
  · exact exists_349 hp1 hp2 hp3
  · exact exists_350 hp1 hp2 hp3
  · exact exists_351 hp1 hp2 hp3
  · exact exists_352 hp1 hp2 hp3
  · exact exists_353 hp1 hp2 hp3
  · exact exists_354 hp1 hp2 hp3
  · exact exists_355 hp1 hp2 hp3
  · exact exists_356 hp1 hp2 hp3
  · exact exists_357 hp1 hp2 hp3
  · exact exists_358 hp1 hp2 hp3
  · exact exists_359 hp1 hp2 hp3
  · exact exists_360 hp1 hp2 hp3
private theorem exists_block_361_380 (core : ℕ) (hlo : 361 ≤ core) (hhi : core ≤ 380) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_361 hp1 hp2 hp3
  · exact exists_362 hp1 hp2 hp3
  · exact exists_363 hp1 hp2 hp3
  · exact exists_364 hp1 hp2 hp3
  · exact exists_365 hp1 hp2 hp3
  · exact exists_366 hp1 hp2 hp3
  · exact exists_367 hp1 hp2 hp3
  · exact exists_368 hp1 hp2 hp3
  · exact exists_369 hp1 hp2 hp3
  · exact exists_370 hp1 hp2 hp3
  · exact exists_371 hp1 hp2 hp3
  · exact exists_372 hp1 hp2 hp3
  · exact exists_373 hp1 hp2 hp3
  · exact exists_374 hp1 hp2 hp3
  · exact exists_375 hp1 hp2 hp3
  · exact exists_376 hp1 hp2 hp3
  · exact exists_377 hp1 hp2 hp3
  · exact exists_378 hp1 hp2 hp3
  · exact exists_379 hp1 hp2 hp3
  · exact exists_380 hp1 hp2 hp3
private theorem exists_block_381_400 (core : ℕ) (hlo : 381 ≤ core) (hhi : core ≤ 400) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_381 hp1 hp2 hp3
  · exact exists_382 hp1 hp2 hp3
  · exact exists_383 hp1 hp2 hp3
  · exact exists_384 hp1 hp2 hp3
  · exact exists_385 hp1 hp2 hp3
  · exact exists_386 hp1 hp2 hp3
  · exact exists_387 hp1 hp2 hp3
  · exact exists_388 hp1 hp2 hp3
  · exact exists_389 hp1 hp2 hp3
  · exact exists_390 hp1 hp2 hp3
  · exact exists_391 hp1 hp2 hp3
  · exact exists_392 hp1 hp2 hp3
  · exact exists_393 hp1 hp2 hp3
  · exact exists_394 hp1 hp2 hp3
  · exact exists_395 hp1 hp2 hp3
  · exact exists_396 hp1 hp2 hp3
  · exact exists_397 hp1 hp2 hp3
  · exact exists_398 hp1 hp2 hp3
  · exact exists_399 hp1 hp2 hp3
  · exact exists_400 hp1 hp2 hp3
private theorem exists_block_401_420 (core : ℕ) (hlo : 401 ≤ core) (hhi : core ≤ 420) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_401 hp1 hp2 hp3
  · exact exists_402 hp1 hp2 hp3
  · exact exists_403 hp1 hp2 hp3
  · exact exists_404 hp1 hp2 hp3
  · exact exists_405 hp1 hp2 hp3
  · exact exists_406 hp1 hp2 hp3
  · exact exists_407 hp1 hp2 hp3
  · exact exists_408 hp1 hp2 hp3
  · exact exists_409 hp1 hp2 hp3
  · exact exists_410 hp1 hp2 hp3
  · exact exists_411 hp1 hp2 hp3
  · exact exists_412 hp1 hp2 hp3
  · exact exists_413 hp1 hp2 hp3
  · exact exists_414 hp1 hp2 hp3
  · exact exists_415 hp1 hp2 hp3
  · exact exists_416 hp1 hp2 hp3
  · exact exists_417 hp1 hp2 hp3
  · exact exists_418 hp1 hp2 hp3
  · exact exists_419 hp1 hp2 hp3
  · exact exists_420 hp1 hp2 hp3
private theorem exists_block_421_440 (core : ℕ) (hlo : 421 ≤ core) (hhi : core ≤ 440) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_421 hp1 hp2 hp3
  · exact exists_422 hp1 hp2 hp3
  · exact exists_423 hp1 hp2 hp3
  · exact exists_424 hp1 hp2 hp3
  · exact exists_425 hp1 hp2 hp3
  · exact exists_426 hp1 hp2 hp3
  · exact exists_427 hp1 hp2 hp3
  · exact exists_428 hp1 hp2 hp3
  · exact exists_429 hp1 hp2 hp3
  · exact exists_430 hp1 hp2 hp3
  · exact exists_431 hp1 hp2 hp3
  · exact exists_432 hp1 hp2 hp3
  · exact exists_433 hp1 hp2 hp3
  · exact exists_434 hp1 hp2 hp3
  · exact exists_435 hp1 hp2 hp3
  · exact exists_436 hp1 hp2 hp3
  · exact exists_437 hp1 hp2 hp3
  · exact exists_438 hp1 hp2 hp3
  · exact exists_439 hp1 hp2 hp3
  · exact exists_440 hp1 hp2 hp3
private theorem exists_block_441_460 (core : ℕ) (hlo : 441 ≤ core) (hhi : core ≤ 460) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_441 hp1 hp2 hp3
  · exact exists_442 hp1 hp2 hp3
  · exact exists_443 hp1 hp2 hp3
  · exact exists_444 hp1 hp2 hp3
  · exact exists_445 hp1 hp2 hp3
  · exact exists_446 hp1 hp2 hp3
  · exact exists_447 hp1 hp2 hp3
  · exact exists_448 hp1 hp2 hp3
  · exact exists_449 hp1 hp2 hp3
  · exact exists_450 hp1 hp2 hp3
  · exact exists_451 hp1 hp2 hp3
  · exact exists_452 hp1 hp2 hp3
  · exact exists_453 hp1 hp2 hp3
  · exact exists_454 hp1 hp2 hp3
  · exact exists_455 hp1 hp2 hp3
  · exact exists_456 hp1 hp2 hp3
  · exact exists_457 hp1 hp2 hp3
  · exact exists_458 hp1 hp2 hp3
  · exact exists_459 hp1 hp2 hp3
  · exact exists_460 hp1 hp2 hp3
private theorem exists_block_461_480 (core : ℕ) (hlo : 461 ≤ core) (hhi : core ≤ 480) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_461 hp1 hp2 hp3
  · exact exists_462 hp1 hp2 hp3
  · exact exists_463 hp1 hp2 hp3
  · exact exists_464 hp1 hp2 hp3
  · exact exists_465 hp1 hp2 hp3
  · exact exists_466 hp1 hp2 hp3
  · exact exists_467 hp1 hp2 hp3
  · exact exists_468 hp1 hp2 hp3
  · exact exists_469 hp1 hp2 hp3
  · exact exists_470 hp1 hp2 hp3
  · exact exists_471 hp1 hp2 hp3
  · exact exists_472 hp1 hp2 hp3
  · exact exists_473 hp1 hp2 hp3
  · exact exists_474 hp1 hp2 hp3
  · exact exists_475 hp1 hp2 hp3
  · exact exists_476 hp1 hp2 hp3
  · exact exists_477 hp1 hp2 hp3
  · exact exists_478 hp1 hp2 hp3
  · exact exists_479 hp1 hp2 hp3
  · exact exists_480 hp1 hp2 hp3
private theorem exists_block_481_500 (core : ℕ) (hlo : 481 ≤ core) (hhi : core ≤ 500) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_481 hp1 hp2 hp3
  · exact exists_482 hp1 hp2 hp3
  · exact exists_483 hp1 hp2 hp3
  · exact exists_484 hp1 hp2 hp3
  · exact exists_485 hp1 hp2 hp3
  · exact exists_486 hp1 hp2 hp3
  · exact exists_487 hp1 hp2 hp3
  · exact exists_488 hp1 hp2 hp3
  · exact exists_489 hp1 hp2 hp3
  · exact exists_490 hp1 hp2 hp3
  · exact exists_491 hp1 hp2 hp3
  · exact exists_492 hp1 hp2 hp3
  · exact exists_493 hp1 hp2 hp3
  · exact exists_494 hp1 hp2 hp3
  · exact exists_495 hp1 hp2 hp3
  · exact exists_496 hp1 hp2 hp3
  · exact exists_497 hp1 hp2 hp3
  · exact exists_498 hp1 hp2 hp3
  · exact exists_499 hp1 hp2 hp3
  · exact exists_500 hp1 hp2 hp3
private theorem exists_block_501_520 (core : ℕ) (hlo : 501 ≤ core) (hhi : core ≤ 520) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_501 hp1 hp2 hp3
  · exact exists_502 hp1 hp2 hp3
  · exact exists_503 hp1 hp2 hp3
  · exact exists_504 hp1 hp2 hp3
  · exact exists_505 hp1 hp2 hp3
  · exact exists_506 hp1 hp2 hp3
  · exact exists_507 hp1 hp2 hp3
  · exact exists_508 hp1 hp2 hp3
  · exact exists_509 hp1 hp2 hp3
  · exact exists_510 hp1 hp2 hp3
  · exact exists_511 hp1 hp2 hp3
  · exact exists_512 hp1 hp2 hp3
  · exact exists_513 hp1 hp2 hp3
  · exact exists_514 hp1 hp2 hp3
  · exact exists_515 hp1 hp2 hp3
  · exact exists_516 hp1 hp2 hp3
  · exact exists_517 hp1 hp2 hp3
  · exact exists_518 hp1 hp2 hp3
  · exact exists_519 hp1 hp2 hp3
  · exact exists_520 hp1 hp2 hp3
private theorem exists_block_521_540 (core : ℕ) (hlo : 521 ≤ core) (hhi : core ≤ 540) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_521 hp1 hp2 hp3
  · exact exists_522 hp1 hp2 hp3
  · exact exists_523 hp1 hp2 hp3
  · exact exists_524 hp1 hp2 hp3
  · exact exists_525 hp1 hp2 hp3
  · exact exists_526 hp1 hp2 hp3
  · exact exists_527 hp1 hp2 hp3
  · exact exists_528 hp1 hp2 hp3
  · exact exists_529 hp1 hp2 hp3
  · exact exists_530 hp1 hp2 hp3
  · exact exists_531 hp1 hp2 hp3
  · exact exists_532 hp1 hp2 hp3
  · exact exists_533 hp1 hp2 hp3
  · exact exists_534 hp1 hp2 hp3
  · exact exists_535 hp1 hp2 hp3
  · exact exists_536 hp1 hp2 hp3
  · exact exists_537 hp1 hp2 hp3
  · exact exists_538 hp1 hp2 hp3
  · exact exists_539 hp1 hp2 hp3
  · exact exists_540 hp1 hp2 hp3
private theorem exists_block_541_560 (core : ℕ) (hlo : 541 ≤ core) (hhi : core ≤ 560) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_541 hp1 hp2 hp3
  · exact exists_542 hp1 hp2 hp3
  · exact exists_543 hp1 hp2 hp3
  · exact exists_544 hp1 hp2 hp3
  · exact exists_545 hp1 hp2 hp3
  · exact exists_546 hp1 hp2 hp3
  · exact exists_547 hp1 hp2 hp3
  · exact exists_548 hp1 hp2 hp3
  · exact exists_549 hp1 hp2 hp3
  · exact exists_550 hp1 hp2 hp3
  · exact exists_551 hp1 hp2 hp3
  · exact exists_552 hp1 hp2 hp3
  · exact exists_553 hp1 hp2 hp3
  · exact exists_554 hp1 hp2 hp3
  · exact exists_555 hp1 hp2 hp3
  · exact exists_556 hp1 hp2 hp3
  · exact exists_557 hp1 hp2 hp3
  · exact exists_558 hp1 hp2 hp3
  · exact exists_559 hp1 hp2 hp3
  · exact exists_560 hp1 hp2 hp3
private theorem exists_block_561_580 (core : ℕ) (hlo : 561 ≤ core) (hhi : core ≤ 580) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_561 hp1 hp2 hp3
  · exact exists_562 hp1 hp2 hp3
  · exact exists_563 hp1 hp2 hp3
  · exact exists_564 hp1 hp2 hp3
  · exact exists_565 hp1 hp2 hp3
  · exact exists_566 hp1 hp2 hp3
  · exact exists_567 hp1 hp2 hp3
  · exact exists_568 hp1 hp2 hp3
  · exact exists_569 hp1 hp2 hp3
  · exact exists_570 hp1 hp2 hp3
  · exact exists_571 hp1 hp2 hp3
  · exact exists_572 hp1 hp2 hp3
  · exact exists_573 hp1 hp2 hp3
  · exact exists_574 hp1 hp2 hp3
  · exact exists_575 hp1 hp2 hp3
  · exact exists_576 hp1 hp2 hp3
  · exact exists_577 hp1 hp2 hp3
  · exact exists_578 hp1 hp2 hp3
  · exact exists_579 hp1 hp2 hp3
  · exact exists_580 hp1 hp2 hp3
private theorem exists_block_581_600 (core : ℕ) (hlo : 581 ≤ core) (hhi : core ≤ 600) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_581 hp1 hp2 hp3
  · exact exists_582 hp1 hp2 hp3
  · exact exists_583 hp1 hp2 hp3
  · exact exists_584 hp1 hp2 hp3
  · exact exists_585 hp1 hp2 hp3
  · exact exists_586 hp1 hp2 hp3
  · exact exists_587 hp1 hp2 hp3
  · exact exists_588 hp1 hp2 hp3
  · exact exists_589 hp1 hp2 hp3
  · exact exists_590 hp1 hp2 hp3
  · exact exists_591 hp1 hp2 hp3
  · exact exists_592 hp1 hp2 hp3
  · exact exists_593 hp1 hp2 hp3
  · exact exists_594 hp1 hp2 hp3
  · exact exists_595 hp1 hp2 hp3
  · exact exists_596 hp1 hp2 hp3
  · exact exists_597 hp1 hp2 hp3
  · exact exists_598 hp1 hp2 hp3
  · exact exists_599 hp1 hp2 hp3
  · exact exists_600 hp1 hp2 hp3
private theorem exists_block_601_620 (core : ℕ) (hlo : 601 ≤ core) (hhi : core ≤ 620) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_601 hp1 hp2 hp3
  · exact exists_602 hp1 hp2 hp3
  · exact exists_603 hp1 hp2 hp3
  · exact exists_604 hp1 hp2 hp3
  · exact exists_605 hp1 hp2 hp3
  · exact exists_606 hp1 hp2 hp3
  · exact exists_607 hp1 hp2 hp3
  · exact exists_608 hp1 hp2 hp3
  · exact exists_609 hp1 hp2 hp3
  · exact exists_610 hp1 hp2 hp3
  · exact exists_611 hp1 hp2 hp3
  · exact exists_612 hp1 hp2 hp3
  · exact exists_613 hp1 hp2 hp3
  · exact exists_614 hp1 hp2 hp3
  · exact exists_615 hp1 hp2 hp3
  · exact exists_616 hp1 hp2 hp3
  · exact exists_617 hp1 hp2 hp3
  · exact exists_618 hp1 hp2 hp3
  · exact exists_619 hp1 hp2 hp3
  · exact exists_620 hp1 hp2 hp3
private theorem exists_block_621_640 (core : ℕ) (hlo : 621 ≤ core) (hhi : core ≤ 640) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  interval_cases core
  · exact exists_621 hp1 hp2 hp3
  · exact exists_622 hp1 hp2 hp3
  · exact exists_623 hp1 hp2 hp3
  · exact exists_624 hp1 hp2 hp3
  · exact exists_625 hp1 hp2 hp3
  · exact exists_626 hp1 hp2 hp3
  · exact exists_627 hp1 hp2 hp3
  · exact exists_628 hp1 hp2 hp3
  · exact exists_629 hp1 hp2 hp3
  · exact exists_630 hp1 hp2 hp3
  · exact exists_631 hp1 hp2 hp3
  · exact exists_632 hp1 hp2 hp3
  · exact exists_633 hp1 hp2 hp3
  · exact exists_634 hp1 hp2 hp3
  · exact exists_635 hp1 hp2 hp3
  · exact exists_636 hp1 hp2 hp3
  · exact exists_637 hp1 hp2 hp3
  · exact exists_638 hp1 hp2 hp3
  · exact exists_639 hp1 hp2 hp3
  · exact exists_640 hp1 hp2 hp3

private theorem exists_of_range (core : ℕ) (hn : 340 < core) (hN : core ≤ 640) (hp1 : Even core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P core x y z w := by
  rcases Nat.lt_or_ge core 361 with h361 | h361
  · exact exists_block_341_360 core (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h361) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 381 with h381 | h381
  · exact exists_block_361_380 core h361 (Nat.lt_succ_iff.mp h381) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 401 with h401 | h401
  · exact exists_block_381_400 core h381 (Nat.lt_succ_iff.mp h401) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 421 with h421 | h421
  · exact exists_block_401_420 core h401 (Nat.lt_succ_iff.mp h421) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 441 with h441 | h441
  · exact exists_block_421_440 core h421 (Nat.lt_succ_iff.mp h441) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 461 with h461 | h461
  · exact exists_block_441_460 core h441 (Nat.lt_succ_iff.mp h461) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 481 with h481 | h481
  · exact exists_block_461_480 core h461 (Nat.lt_succ_iff.mp h481) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 501 with h501 | h501
  · exact exists_block_481_500 core h481 (Nat.lt_succ_iff.mp h501) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 521 with h521 | h521
  · exact exists_block_501_520 core h501 (Nat.lt_succ_iff.mp h521) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 541 with h541 | h541
  · exact exists_block_521_540 core h521 (Nat.lt_succ_iff.mp h541) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 561 with h561 | h561
  · exact exists_block_541_560 core h541 (Nat.lt_succ_iff.mp h561) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 581 with h581 | h581
  · exact exists_block_561_580 core h561 (Nat.lt_succ_iff.mp h581) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 601 with h601 | h601
  · exact exists_block_581_600 core h581 (Nat.lt_succ_iff.mp h601) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 621 with h621 | h621
  · exact exists_block_601_620 core h601 (Nat.lt_succ_iff.mp h621) hp1 hp2 hp3
  exact exists_block_621_640 core h621 hN hp1 hp2 hp3

def H1 : Prop :=
  ∀ core : ℕ, 340 < core → core ≤ 640 → Even core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P core x y z w

def H2 : Prop :=
  ∀ core : ℕ, 640 < core → Even core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P core x y z w

theorem H1_holds : H1 := by
  intro core hn hN hp1 hp2 hp3
  exact exists_of_range core hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1.H1 := by
  intro h1 h2 core hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 640 core with h | h
  · exact h2 core h hp1 hp2 hp3
  · exact h1 core hn h hp1 hp2 hp3

end OMA.R_oeis_a281659_R1_H1_R1_H1_R1
