import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072341.R1.H2.R1.H2.R1.H2.R1 at n = 530 (cases in [381, 530]). -/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_381 (_h1 : 1 ≤ 381) :
    ∃ k : ℕ, k ≤ 381 ∧ Nat.Prime (k * sigma 381 + 1) := by
  refine ⟨15, by norm_num, ?_⟩
  have hs : sigma 381 = 512 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_382 (_h1 : 1 ≤ 382) :
    ∃ k : ℕ, k ≤ 382 ∧ Nat.Prime (k * sigma 382 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 382 = 576 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_383 (_h1 : 1 ≤ 383) :
    ∃ k : ℕ, k ≤ 383 ∧ Nat.Prime (k * sigma 383 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 383 = 384 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_384 (_h1 : 1 ≤ 384) :
    ∃ k : ℕ, k ≤ 384 ∧ Nat.Prime (k * sigma 384 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 384 = 1020 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_385 (_h1 : 1 ≤ 385) :
    ∃ k : ℕ, k ≤ 385 ∧ Nat.Prime (k * sigma 385 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 385 = 576 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_386 (_h1 : 1 ≤ 386) :
    ∃ k : ℕ, k ≤ 386 ∧ Nat.Prime (k * sigma 386 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 386 = 582 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_387 (_h1 : 1 ≤ 387) :
    ∃ k : ℕ, k ≤ 387 ∧ Nat.Prime (k * sigma 387 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 387 = 572 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_388 (_h1 : 1 ≤ 388) :
    ∃ k : ℕ, k ≤ 388 ∧ Nat.Prime (k * sigma 388 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 388 = 686 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_389 (_h1 : 1 ≤ 389) :
    ∃ k : ℕ, k ≤ 389 ∧ Nat.Prime (k * sigma 389 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 389 = 390 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_390 (_h1 : 1 ≤ 390) :
    ∃ k : ℕ, k ≤ 390 ∧ Nat.Prime (k * sigma 390 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 390 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_391 (_h1 : 1 ≤ 391) :
    ∃ k : ℕ, k ≤ 391 ∧ Nat.Prime (k * sigma 391 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 391 = 432 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_392 (_h1 : 1 ≤ 392) :
    ∃ k : ℕ, k ≤ 392 ∧ Nat.Prime (k * sigma 392 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 392 = 855 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_393 (_h1 : 1 ≤ 393) :
    ∃ k : ℕ, k ≤ 393 ∧ Nat.Prime (k * sigma 393 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 393 = 528 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_394 (_h1 : 1 ≤ 394) :
    ∃ k : ℕ, k ≤ 394 ∧ Nat.Prime (k * sigma 394 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 394 = 594 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_395 (_h1 : 1 ≤ 395) :
    ∃ k : ℕ, k ≤ 395 ∧ Nat.Prime (k * sigma 395 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 395 = 480 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_396 (_h1 : 1 ≤ 396) :
    ∃ k : ℕ, k ≤ 396 ∧ Nat.Prime (k * sigma 396 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 396 = 1092 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_397 (_h1 : 1 ≤ 397) :
    ∃ k : ℕ, k ≤ 397 ∧ Nat.Prime (k * sigma 397 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 397 = 398 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_398 (_h1 : 1 ≤ 398) :
    ∃ k : ℕ, k ≤ 398 ∧ Nat.Prime (k * sigma 398 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 398 = 600 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_399 (_h1 : 1 ≤ 399) :
    ∃ k : ℕ, k ≤ 399 ∧ Nat.Prime (k * sigma 399 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 399 = 640 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_400 (_h1 : 1 ≤ 400) :
    ∃ k : ℕ, k ≤ 400 ∧ Nat.Prime (k * sigma 400 + 1) := by
  refine ⟨16, by norm_num, ?_⟩
  have hs : sigma 400 = 961 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_401 (_h1 : 1 ≤ 401) :
    ∃ k : ℕ, k ≤ 401 ∧ Nat.Prime (k * sigma 401 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 401 = 402 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_402 (_h1 : 1 ≤ 402) :
    ∃ k : ℕ, k ≤ 402 ∧ Nat.Prime (k * sigma 402 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 402 = 816 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_403 (_h1 : 1 ≤ 403) :
    ∃ k : ℕ, k ≤ 403 ∧ Nat.Prime (k * sigma 403 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 403 = 448 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_404 (_h1 : 1 ≤ 404) :
    ∃ k : ℕ, k ≤ 404 ∧ Nat.Prime (k * sigma 404 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 404 = 714 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_405 (_h1 : 1 ≤ 405) :
    ∃ k : ℕ, k ≤ 405 ∧ Nat.Prime (k * sigma 405 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 405 = 726 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_406 (_h1 : 1 ≤ 406) :
    ∃ k : ℕ, k ≤ 406 ∧ Nat.Prime (k * sigma 406 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 406 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_407 (_h1 : 1 ≤ 407) :
    ∃ k : ℕ, k ≤ 407 ∧ Nat.Prime (k * sigma 407 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 407 = 456 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_408 (_h1 : 1 ≤ 408) :
    ∃ k : ℕ, k ≤ 408 ∧ Nat.Prime (k * sigma 408 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 408 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_409 (_h1 : 1 ≤ 409) :
    ∃ k : ℕ, k ≤ 409 ∧ Nat.Prime (k * sigma 409 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 409 = 410 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_410 (_h1 : 1 ≤ 410) :
    ∃ k : ℕ, k ≤ 410 ∧ Nat.Prime (k * sigma 410 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 410 = 756 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_411 (_h1 : 1 ≤ 411) :
    ∃ k : ℕ, k ≤ 411 ∧ Nat.Prime (k * sigma 411 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 411 = 552 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_412 (_h1 : 1 ≤ 412) :
    ∃ k : ℕ, k ≤ 412 ∧ Nat.Prime (k * sigma 412 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 412 = 728 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_413 (_h1 : 1 ≤ 413) :
    ∃ k : ℕ, k ≤ 413 ∧ Nat.Prime (k * sigma 413 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 413 = 480 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_414 (_h1 : 1 ≤ 414) :
    ∃ k : ℕ, k ≤ 414 ∧ Nat.Prime (k * sigma 414 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 414 = 936 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_415 (_h1 : 1 ≤ 415) :
    ∃ k : ℕ, k ≤ 415 ∧ Nat.Prime (k * sigma 415 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 415 = 504 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_416 (_h1 : 1 ≤ 416) :
    ∃ k : ℕ, k ≤ 416 ∧ Nat.Prime (k * sigma 416 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 416 = 882 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_417 (_h1 : 1 ≤ 417) :
    ∃ k : ℕ, k ≤ 417 ∧ Nat.Prime (k * sigma 417 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 417 = 560 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_418 (_h1 : 1 ≤ 418) :
    ∃ k : ℕ, k ≤ 418 ∧ Nat.Prime (k * sigma 418 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 418 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_419 (_h1 : 1 ≤ 419) :
    ∃ k : ℕ, k ≤ 419 ∧ Nat.Prime (k * sigma 419 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 419 = 420 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_420 (_h1 : 1 ≤ 420) :
    ∃ k : ℕ, k ≤ 420 ∧ Nat.Prime (k * sigma 420 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 420 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_421 (_h1 : 1 ≤ 421) :
    ∃ k : ℕ, k ≤ 421 ∧ Nat.Prime (k * sigma 421 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 421 = 422 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_422 (_h1 : 1 ≤ 422) :
    ∃ k : ℕ, k ≤ 422 ∧ Nat.Prime (k * sigma 422 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 422 = 636 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_423 (_h1 : 1 ≤ 423) :
    ∃ k : ℕ, k ≤ 423 ∧ Nat.Prime (k * sigma 423 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 423 = 624 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_424 (_h1 : 1 ≤ 424) :
    ∃ k : ℕ, k ≤ 424 ∧ Nat.Prime (k * sigma 424 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 424 = 810 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_425 (_h1 : 1 ≤ 425) :
    ∃ k : ℕ, k ≤ 425 ∧ Nat.Prime (k * sigma 425 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 425 = 558 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_426 (_h1 : 1 ≤ 426) :
    ∃ k : ℕ, k ≤ 426 ∧ Nat.Prime (k * sigma 426 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 426 = 864 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_427 (_h1 : 1 ≤ 427) :
    ∃ k : ℕ, k ≤ 427 ∧ Nat.Prime (k * sigma 427 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 427 = 496 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_428 (_h1 : 1 ≤ 428) :
    ∃ k : ℕ, k ≤ 428 ∧ Nat.Prime (k * sigma 428 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 428 = 756 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_429 (_h1 : 1 ≤ 429) :
    ∃ k : ℕ, k ≤ 429 ∧ Nat.Prime (k * sigma 429 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 429 = 672 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_430 (_h1 : 1 ≤ 430) :
    ∃ k : ℕ, k ≤ 430 ∧ Nat.Prime (k * sigma 430 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 430 = 792 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_431 (_h1 : 1 ≤ 431) :
    ∃ k : ℕ, k ≤ 431 ∧ Nat.Prime (k * sigma 431 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 431 = 432 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_432 (_h1 : 1 ≤ 432) :
    ∃ k : ℕ, k ≤ 432 ∧ Nat.Prime (k * sigma 432 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 432 = 1240 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_433 (_h1 : 1 ≤ 433) :
    ∃ k : ℕ, k ≤ 433 ∧ Nat.Prime (k * sigma 433 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 433 = 434 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_434 (_h1 : 1 ≤ 434) :
    ∃ k : ℕ, k ≤ 434 ∧ Nat.Prime (k * sigma 434 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 434 = 768 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_435 (_h1 : 1 ≤ 435) :
    ∃ k : ℕ, k ≤ 435 ∧ Nat.Prime (k * sigma 435 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 435 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_436 (_h1 : 1 ≤ 436) :
    ∃ k : ℕ, k ≤ 436 ∧ Nat.Prime (k * sigma 436 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 436 = 770 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_437 (_h1 : 1 ≤ 437) :
    ∃ k : ℕ, k ≤ 437 ∧ Nat.Prime (k * sigma 437 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 437 = 480 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_438 (_h1 : 1 ≤ 438) :
    ∃ k : ℕ, k ≤ 438 ∧ Nat.Prime (k * sigma 438 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 438 = 888 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_439 (_h1 : 1 ≤ 439) :
    ∃ k : ℕ, k ≤ 439 ∧ Nat.Prime (k * sigma 439 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 439 = 440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_440 (_h1 : 1 ≤ 440) :
    ∃ k : ℕ, k ≤ 440 ∧ Nat.Prime (k * sigma 440 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 440 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_441 (_h1 : 1 ≤ 441) :
    ∃ k : ℕ, k ≤ 441 ∧ Nat.Prime (k * sigma 441 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 441 = 741 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_442 (_h1 : 1 ≤ 442) :
    ∃ k : ℕ, k ≤ 442 ∧ Nat.Prime (k * sigma 442 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 442 = 756 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_443 (_h1 : 1 ≤ 443) :
    ∃ k : ℕ, k ≤ 443 ∧ Nat.Prime (k * sigma 443 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 443 = 444 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_444 (_h1 : 1 ≤ 444) :
    ∃ k : ℕ, k ≤ 444 ∧ Nat.Prime (k * sigma 444 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 444 = 1064 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_445 (_h1 : 1 ≤ 445) :
    ∃ k : ℕ, k ≤ 445 ∧ Nat.Prime (k * sigma 445 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 445 = 540 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_446 (_h1 : 1 ≤ 446) :
    ∃ k : ℕ, k ≤ 446 ∧ Nat.Prime (k * sigma 446 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 446 = 672 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_447 (_h1 : 1 ≤ 447) :
    ∃ k : ℕ, k ≤ 447 ∧ Nat.Prime (k * sigma 447 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 447 = 600 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_448 (_h1 : 1 ≤ 448) :
    ∃ k : ℕ, k ≤ 448 ∧ Nat.Prime (k * sigma 448 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 448 = 1016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_449 (_h1 : 1 ≤ 449) :
    ∃ k : ℕ, k ≤ 449 ∧ Nat.Prime (k * sigma 449 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 449 = 450 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_450 (_h1 : 1 ≤ 450) :
    ∃ k : ℕ, k ≤ 450 ∧ Nat.Prime (k * sigma 450 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  have hs : sigma 450 = 1209 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_451 (_h1 : 1 ≤ 451) :
    ∃ k : ℕ, k ≤ 451 ∧ Nat.Prime (k * sigma 451 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 451 = 504 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_452 (_h1 : 1 ≤ 452) :
    ∃ k : ℕ, k ≤ 452 ∧ Nat.Prime (k * sigma 452 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 452 = 798 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_453 (_h1 : 1 ≤ 453) :
    ∃ k : ℕ, k ≤ 453 ∧ Nat.Prime (k * sigma 453 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 453 = 608 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_454 (_h1 : 1 ≤ 454) :
    ∃ k : ℕ, k ≤ 454 ∧ Nat.Prime (k * sigma 454 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 454 = 684 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_455 (_h1 : 1 ≤ 455) :
    ∃ k : ℕ, k ≤ 455 ∧ Nat.Prime (k * sigma 455 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 455 = 672 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_456 (_h1 : 1 ≤ 456) :
    ∃ k : ℕ, k ≤ 456 ∧ Nat.Prime (k * sigma 456 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 456 = 1200 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_457 (_h1 : 1 ≤ 457) :
    ∃ k : ℕ, k ≤ 457 ∧ Nat.Prime (k * sigma 457 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 457 = 458 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_458 (_h1 : 1 ≤ 458) :
    ∃ k : ℕ, k ≤ 458 ∧ Nat.Prime (k * sigma 458 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 458 = 690 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_459 (_h1 : 1 ≤ 459) :
    ∃ k : ℕ, k ≤ 459 ∧ Nat.Prime (k * sigma 459 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 459 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_460 (_h1 : 1 ≤ 460) :
    ∃ k : ℕ, k ≤ 460 ∧ Nat.Prime (k * sigma 460 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 460 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_461 (_h1 : 1 ≤ 461) :
    ∃ k : ℕ, k ≤ 461 ∧ Nat.Prime (k * sigma 461 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 461 = 462 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_462 (_h1 : 1 ≤ 462) :
    ∃ k : ℕ, k ≤ 462 ∧ Nat.Prime (k * sigma 462 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 462 = 1152 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_463 (_h1 : 1 ≤ 463) :
    ∃ k : ℕ, k ≤ 463 ∧ Nat.Prime (k * sigma 463 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 463 = 464 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_464 (_h1 : 1 ≤ 464) :
    ∃ k : ℕ, k ≤ 464 ∧ Nat.Prime (k * sigma 464 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 464 = 930 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_465 (_h1 : 1 ≤ 465) :
    ∃ k : ℕ, k ≤ 465 ∧ Nat.Prime (k * sigma 465 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 465 = 768 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_466 (_h1 : 1 ≤ 466) :
    ∃ k : ℕ, k ≤ 466 ∧ Nat.Prime (k * sigma 466 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 466 = 702 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_467 (_h1 : 1 ≤ 467) :
    ∃ k : ℕ, k ≤ 467 ∧ Nat.Prime (k * sigma 467 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 467 = 468 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_468 (_h1 : 1 ≤ 468) :
    ∃ k : ℕ, k ≤ 468 ∧ Nat.Prime (k * sigma 468 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 468 = 1274 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_469 (_h1 : 1 ≤ 469) :
    ∃ k : ℕ, k ≤ 469 ∧ Nat.Prime (k * sigma 469 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  have hs : sigma 469 = 544 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_470 (_h1 : 1 ≤ 470) :
    ∃ k : ℕ, k ≤ 470 ∧ Nat.Prime (k * sigma 470 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 470 = 864 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_471 (_h1 : 1 ≤ 471) :
    ∃ k : ℕ, k ≤ 471 ∧ Nat.Prime (k * sigma 471 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 471 = 632 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_472 (_h1 : 1 ≤ 472) :
    ∃ k : ℕ, k ≤ 472 ∧ Nat.Prime (k * sigma 472 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 472 = 900 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_473 (_h1 : 1 ≤ 473) :
    ∃ k : ℕ, k ≤ 473 ∧ Nat.Prime (k * sigma 473 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 473 = 528 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_474 (_h1 : 1 ≤ 474) :
    ∃ k : ℕ, k ≤ 474 ∧ Nat.Prime (k * sigma 474 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 474 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_475 (_h1 : 1 ≤ 475) :
    ∃ k : ℕ, k ≤ 475 ∧ Nat.Prime (k * sigma 475 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 475 = 620 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_476 (_h1 : 1 ≤ 476) :
    ∃ k : ℕ, k ≤ 476 ∧ Nat.Prime (k * sigma 476 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 476 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_477 (_h1 : 1 ≤ 477) :
    ∃ k : ℕ, k ≤ 477 ∧ Nat.Prime (k * sigma 477 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 477 = 702 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_478 (_h1 : 1 ≤ 478) :
    ∃ k : ℕ, k ≤ 478 ∧ Nat.Prime (k * sigma 478 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 478 = 720 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_479 (_h1 : 1 ≤ 479) :
    ∃ k : ℕ, k ≤ 479 ∧ Nat.Prime (k * sigma 479 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 479 = 480 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_480 (_h1 : 1 ≤ 480) :
    ∃ k : ℕ, k ≤ 480 ∧ Nat.Prime (k * sigma 480 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 480 = 1512 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_481 (_h1 : 1 ≤ 481) :
    ∃ k : ℕ, k ≤ 481 ∧ Nat.Prime (k * sigma 481 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 481 = 532 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_482 (_h1 : 1 ≤ 482) :
    ∃ k : ℕ, k ≤ 482 ∧ Nat.Prime (k * sigma 482 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 482 = 726 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_483 (_h1 : 1 ≤ 483) :
    ∃ k : ℕ, k ≤ 483 ∧ Nat.Prime (k * sigma 483 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 483 = 768 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_484 (_h1 : 1 ≤ 484) :
    ∃ k : ℕ, k ≤ 484 ∧ Nat.Prime (k * sigma 484 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  have hs : sigma 484 = 931 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_485 (_h1 : 1 ≤ 485) :
    ∃ k : ℕ, k ≤ 485 ∧ Nat.Prime (k * sigma 485 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 485 = 588 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_486 (_h1 : 1 ≤ 486) :
    ∃ k : ℕ, k ≤ 486 ∧ Nat.Prime (k * sigma 486 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 486 = 1092 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_487 (_h1 : 1 ≤ 487) :
    ∃ k : ℕ, k ≤ 487 ∧ Nat.Prime (k * sigma 487 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 487 = 488 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_488 (_h1 : 1 ≤ 488) :
    ∃ k : ℕ, k ≤ 488 ∧ Nat.Prime (k * sigma 488 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 488 = 930 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_489 (_h1 : 1 ≤ 489) :
    ∃ k : ℕ, k ≤ 489 ∧ Nat.Prime (k * sigma 489 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  have hs : sigma 489 = 656 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_490 (_h1 : 1 ≤ 490) :
    ∃ k : ℕ, k ≤ 490 ∧ Nat.Prime (k * sigma 490 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 490 = 1026 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_491 (_h1 : 1 ≤ 491) :
    ∃ k : ℕ, k ≤ 491 ∧ Nat.Prime (k * sigma 491 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 491 = 492 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_492 (_h1 : 1 ≤ 492) :
    ∃ k : ℕ, k ≤ 492 ∧ Nat.Prime (k * sigma 492 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 492 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_493 (_h1 : 1 ≤ 493) :
    ∃ k : ℕ, k ≤ 493 ∧ Nat.Prime (k * sigma 493 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 493 = 540 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_494 (_h1 : 1 ≤ 494) :
    ∃ k : ℕ, k ≤ 494 ∧ Nat.Prime (k * sigma 494 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 494 = 840 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_495 (_h1 : 1 ≤ 495) :
    ∃ k : ℕ, k ≤ 495 ∧ Nat.Prime (k * sigma 495 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 495 = 936 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_496 (_h1 : 1 ≤ 496) :
    ∃ k : ℕ, k ≤ 496 ∧ Nat.Prime (k * sigma 496 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 496 = 992 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_497 (_h1 : 1 ≤ 497) :
    ∃ k : ℕ, k ≤ 497 ∧ Nat.Prime (k * sigma 497 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 497 = 576 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_498 (_h1 : 1 ≤ 498) :
    ∃ k : ℕ, k ≤ 498 ∧ Nat.Prime (k * sigma 498 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 498 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_499 (_h1 : 1 ≤ 499) :
    ∃ k : ℕ, k ≤ 499 ∧ Nat.Prime (k * sigma 499 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 499 = 500 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_500 (_h1 : 1 ≤ 500) :
    ∃ k : ℕ, k ≤ 500 ∧ Nat.Prime (k * sigma 500 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 500 = 1092 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_501 (_h1 : 1 ≤ 501) :
    ∃ k : ℕ, k ≤ 501 ∧ Nat.Prime (k * sigma 501 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 501 = 672 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_502 (_h1 : 1 ≤ 502) :
    ∃ k : ℕ, k ≤ 502 ∧ Nat.Prime (k * sigma 502 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 502 = 756 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_503 (_h1 : 1 ≤ 503) :
    ∃ k : ℕ, k ≤ 503 ∧ Nat.Prime (k * sigma 503 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 503 = 504 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_504 (_h1 : 1 ≤ 504) :
    ∃ k : ℕ, k ≤ 504 ∧ Nat.Prime (k * sigma 504 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 504 = 1560 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_505 (_h1 : 1 ≤ 505) :
    ∃ k : ℕ, k ≤ 505 ∧ Nat.Prime (k * sigma 505 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 505 = 612 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_506 (_h1 : 1 ≤ 506) :
    ∃ k : ℕ, k ≤ 506 ∧ Nat.Prime (k * sigma 506 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 506 = 864 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_507 (_h1 : 1 ≤ 507) :
    ∃ k : ℕ, k ≤ 507 ∧ Nat.Prime (k * sigma 507 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 507 = 732 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_508 (_h1 : 1 ≤ 508) :
    ∃ k : ℕ, k ≤ 508 ∧ Nat.Prime (k * sigma 508 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 508 = 896 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_509 (_h1 : 1 ≤ 509) :
    ∃ k : ℕ, k ≤ 509 ∧ Nat.Prime (k * sigma 509 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 509 = 510 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_510 (_h1 : 1 ≤ 510) :
    ∃ k : ℕ, k ≤ 510 ∧ Nat.Prime (k * sigma 510 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 510 = 1296 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_511 (_h1 : 1 ≤ 511) :
    ∃ k : ℕ, k ≤ 511 ∧ Nat.Prime (k * sigma 511 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 511 = 592 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_512 (_h1 : 1 ≤ 512) :
    ∃ k : ℕ, k ≤ 512 ∧ Nat.Prime (k * sigma 512 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 512 = 1023 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_513 (_h1 : 1 ≤ 513) :
    ∃ k : ℕ, k ≤ 513 ∧ Nat.Prime (k * sigma 513 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 513 = 800 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_514 (_h1 : 1 ≤ 514) :
    ∃ k : ℕ, k ≤ 514 ∧ Nat.Prime (k * sigma 514 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 514 = 774 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_515 (_h1 : 1 ≤ 515) :
    ∃ k : ℕ, k ≤ 515 ∧ Nat.Prime (k * sigma 515 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 515 = 624 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_516 (_h1 : 1 ≤ 516) :
    ∃ k : ℕ, k ≤ 516 ∧ Nat.Prime (k * sigma 516 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 516 = 1232 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_517 (_h1 : 1 ≤ 517) :
    ∃ k : ℕ, k ≤ 517 ∧ Nat.Prime (k * sigma 517 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 517 = 576 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_518 (_h1 : 1 ≤ 518) :
    ∃ k : ℕ, k ≤ 518 ∧ Nat.Prime (k * sigma 518 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 518 = 912 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_519 (_h1 : 1 ≤ 519) :
    ∃ k : ℕ, k ≤ 519 ∧ Nat.Prime (k * sigma 519 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 519 = 696 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_520 (_h1 : 1 ≤ 520) :
    ∃ k : ℕ, k ≤ 520 ∧ Nat.Prime (k * sigma 520 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 520 = 1260 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_521 (_h1 : 1 ≤ 521) :
    ∃ k : ℕ, k ≤ 521 ∧ Nat.Prime (k * sigma 521 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 521 = 522 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_522 (_h1 : 1 ≤ 522) :
    ∃ k : ℕ, k ≤ 522 ∧ Nat.Prime (k * sigma 522 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 522 = 1170 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_523 (_h1 : 1 ≤ 523) :
    ∃ k : ℕ, k ≤ 523 ∧ Nat.Prime (k * sigma 523 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 523 = 524 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_524 (_h1 : 1 ≤ 524) :
    ∃ k : ℕ, k ≤ 524 ∧ Nat.Prime (k * sigma 524 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 524 = 924 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_525 (_h1 : 1 ≤ 525) :
    ∃ k : ℕ, k ≤ 525 ∧ Nat.Prime (k * sigma 525 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 525 = 992 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_526 (_h1 : 1 ≤ 526) :
    ∃ k : ℕ, k ≤ 526 ∧ Nat.Prime (k * sigma 526 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 526 = 792 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_527 (_h1 : 1 ≤ 527) :
    ∃ k : ℕ, k ≤ 527 ∧ Nat.Prime (k * sigma 527 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 527 = 576 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_528 (_h1 : 1 ≤ 528) :
    ∃ k : ℕ, k ≤ 528 ∧ Nat.Prime (k * sigma 528 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 528 = 1488 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_529 (_h1 : 1 ≤ 529) :
    ∃ k : ℕ, k ≤ 529 ∧ Nat.Prime (k * sigma 529 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 529 = 553 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_530 (_h1 : 1 ≤ 530) :
    ∃ k : ℕ, k ≤ 530 ∧ Nat.Prime (k * sigma 530 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 530 = 972 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num

private theorem block_381_405 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 405) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
private theorem block_406_430 (n : ℕ) (hlo : 406 ≤ n) (hhi : n ≤ 430) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
private theorem block_431_455 (n : ℕ) (hlo : 431 ≤ n) (hhi : n ≤ 455) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
private theorem block_456_480 (n : ℕ) (hlo : 456 ≤ n) (hhi : n ≤ 480) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
private theorem block_481_505 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 505) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
private theorem block_506_530 (n : ℕ) (hlo : 506 ≤ n) (hhi : n ≤ 530) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0

private theorem of_range (n : ℕ) (hlo : 381 ≤ n) (hN : n ≤ 530) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  rcases Nat.lt_or_ge n 406 with h406 | h406
  · exact block_381_405 n hlo (Nat.lt_succ_iff.mp h406) h0
  rcases Nat.lt_or_ge n 431 with h431 | h431
  · exact block_406_430 n h406 (Nat.lt_succ_iff.mp h431) h0
  rcases Nat.lt_or_ge n 456 with h456 | h456
  · exact block_431_455 n h431 (Nat.lt_succ_iff.mp h456) h0
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact block_456_480 n h456 (Nat.lt_succ_iff.mp h481) h0
  rcases Nat.lt_or_ge n 506 with h506 | h506
  · exact block_481_505 n h481 (Nat.lt_succ_iff.mp h506) h0
  exact block_506_530 n h506 hN h0

def H1 : Prop := ∀ n : ℕ, 380 < n → n ≤ 530 → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop := ∀ n : ℕ, 530 < n → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 381 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 530
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1
