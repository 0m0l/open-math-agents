import OMAReductions.R_oeis_a195901_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a195901.R1.H2.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a195901

private theorem exists_451 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 451 ∧ Nat.Coprime k 451 ∧ (quots 451 k).foldr max 0 ≤ 5 := by
  refine ⟨78, by decide, by decide, by decide, by decide⟩
private theorem exists_452 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 452 ∧ Nat.Coprime k 452 ∧ (quots 452 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_453 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 453 ∧ Nat.Coprime k 453 ∧ (quots 453 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_454 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 454 ∧ Nat.Coprime k 454 ∧ (quots 454 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_455 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 455 ∧ Nat.Coprime k 455 ∧ (quots 455 k).foldr max 0 ≤ 5 := by
  refine ⟨81, by decide, by decide, by decide, by decide⟩
private theorem exists_456 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 456 ∧ Nat.Coprime k 456 ∧ (quots 456 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_457 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 457 ∧ Nat.Coprime k 457 ∧ (quots 457 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_458 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 458 ∧ Nat.Coprime k 458 ∧ (quots 458 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_459 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 459 ∧ Nat.Coprime k 459 ∧ (quots 459 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_460 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 460 ∧ Nat.Coprime k 460 ∧ (quots 460 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_461 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 461 ∧ Nat.Coprime k 461 ∧ (quots 461 k).foldr max 0 ≤ 5 := by
  refine ⟨80, by decide, by decide, by decide, by decide⟩
private theorem exists_462 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 462 ∧ Nat.Coprime k 462 ∧ (quots 462 k).foldr max 0 ≤ 5 := by
  refine ⟨79, by decide, by decide, by decide, by decide⟩
private theorem exists_463 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 463 ∧ Nat.Coprime k 463 ∧ (quots 463 k).foldr max 0 ≤ 5 := by
  refine ⟨80, by decide, by decide, by decide, by decide⟩
private theorem exists_464 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 464 ∧ Nat.Coprime k 464 ∧ (quots 464 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_465 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 465 ∧ Nat.Coprime k 465 ∧ (quots 465 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_466 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 466 ∧ Nat.Coprime k 466 ∧ (quots 466 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_467 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 467 ∧ Nat.Coprime k 467 ∧ (quots 467 k).foldr max 0 ≤ 5 := by
  refine ⟨81, by decide, by decide, by decide, by decide⟩
private theorem exists_468 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 468 ∧ Nat.Coprime k 468 ∧ (quots 468 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_469 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 469 ∧ Nat.Coprime k 469 ∧ (quots 469 k).foldr max 0 ≤ 5 := by
  refine ⟨81, by decide, by decide, by decide, by decide⟩
private theorem exists_470 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 470 ∧ Nat.Coprime k 470 ∧ (quots 470 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_471 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 471 ∧ Nat.Coprime k 471 ∧ (quots 471 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_472 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 472 ∧ Nat.Coprime k 472 ∧ (quots 472 k).foldr max 0 ≤ 5 := by
  refine ⟨81, by decide, by decide, by decide, by decide⟩
private theorem exists_473 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 473 ∧ Nat.Coprime k 473 ∧ (quots 473 k).foldr max 0 ≤ 5 := by
  refine ⟨81, by decide, by decide, by decide, by decide⟩
private theorem exists_474 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 474 ∧ Nat.Coprime k 474 ∧ (quots 474 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_475 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 475 ∧ Nat.Coprime k 475 ∧ (quots 475 k).foldr max 0 ≤ 5 := by
  refine ⟨82, by decide, by decide, by decide, by decide⟩
private theorem exists_476 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 476 ∧ Nat.Coprime k 476 ∧ (quots 476 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_477 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 477 ∧ Nat.Coprime k 477 ∧ (quots 477 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_478 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 478 ∧ Nat.Coprime k 478 ∧ (quots 478 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_479 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 479 ∧ Nat.Coprime k 479 ∧ (quots 479 k).foldr max 0 ≤ 5 := by
  refine ⟨82, by decide, by decide, by decide, by decide⟩
private theorem exists_480 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 480 ∧ Nat.Coprime k 480 ∧ (quots 480 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_481 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 481 ∧ Nat.Coprime k 481 ∧ (quots 481 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_482 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 482 ∧ Nat.Coprime k 482 ∧ (quots 482 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_483 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 483 ∧ Nat.Coprime k 483 ∧ (quots 483 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_484 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 484 ∧ Nat.Coprime k 484 ∧ (quots 484 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_485 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 485 ∧ Nat.Coprime k 485 ∧ (quots 485 k).foldr max 0 ≤ 5 := by
  refine ⟨83, by decide, by decide, by decide, by decide⟩
private theorem exists_486 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 486 ∧ Nat.Coprime k 486 ∧ (quots 486 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_487 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 487 ∧ Nat.Coprime k 487 ∧ (quots 487 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_488 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 488 ∧ Nat.Coprime k 488 ∧ (quots 488 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_489 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 489 ∧ Nat.Coprime k 489 ∧ (quots 489 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_490 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 490 ∧ Nat.Coprime k 490 ∧ (quots 490 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_491 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 491 ∧ Nat.Coprime k 491 ∧ (quots 491 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_492 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 492 ∧ Nat.Coprime k 492 ∧ (quots 492 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_493 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 493 ∧ Nat.Coprime k 493 ∧ (quots 493 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_494 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 494 ∧ Nat.Coprime k 494 ∧ (quots 494 k).foldr max 0 ≤ 5 := by
  refine ⟨85, by decide, by decide, by decide, by decide⟩
private theorem exists_495 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 495 ∧ Nat.Coprime k 495 ∧ (quots 495 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_496 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 496 ∧ Nat.Coprime k 496 ∧ (quots 496 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_497 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 497 ∧ Nat.Coprime k 497 ∧ (quots 497 k).foldr max 0 ≤ 5 := by
  refine ⟨88, by decide, by decide, by decide, by decide⟩
private theorem exists_498 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 498 ∧ Nat.Coprime k 498 ∧ (quots 498 k).foldr max 0 ≤ 5 := by
  refine ⟨113, by decide, by decide, by decide, by decide⟩
private theorem exists_499 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 499 ∧ Nat.Coprime k 499 ∧ (quots 499 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_500 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 500 ∧ Nat.Coprime k 500 ∧ (quots 500 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_501 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 501 ∧ Nat.Coprime k 501 ∧ (quots 501 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_502 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 502 ∧ Nat.Coprime k 502 ∧ (quots 502 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_503 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 503 ∧ Nat.Coprime k 503 ∧ (quots 503 k).foldr max 0 ≤ 5 := by
  refine ⟨86, by decide, by decide, by decide, by decide⟩
private theorem exists_504 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 504 ∧ Nat.Coprime k 504 ∧ (quots 504 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_505 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 505 ∧ Nat.Coprime k 505 ∧ (quots 505 k).foldr max 0 ≤ 5 := by
  refine ⟨88, by decide, by decide, by decide, by decide⟩
private theorem exists_506 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 506 ∧ Nat.Coprime k 506 ∧ (quots 506 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_507 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 507 ∧ Nat.Coprime k 507 ∧ (quots 507 k).foldr max 0 ≤ 5 := by
  refine ⟨88, by decide, by decide, by decide, by decide⟩
private theorem exists_508 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 508 ∧ Nat.Coprime k 508 ∧ (quots 508 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_509 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 509 ∧ Nat.Coprime k 509 ∧ (quots 509 k).foldr max 0 ≤ 5 := by
  refine ⟨87, by decide, by decide, by decide, by decide⟩
private theorem exists_510 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 510 ∧ Nat.Coprime k 510 ∧ (quots 510 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_511 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 511 ∧ Nat.Coprime k 511 ∧ (quots 511 k).foldr max 0 ≤ 5 := by
  refine ⟨88, by decide, by decide, by decide, by decide⟩
private theorem exists_512 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 512 ∧ Nat.Coprime k 512 ∧ (quots 512 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_513 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 513 ∧ Nat.Coprime k 513 ∧ (quots 513 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_514 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 514 ∧ Nat.Coprime k 514 ∧ (quots 514 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_515 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 515 ∧ Nat.Coprime k 515 ∧ (quots 515 k).foldr max 0 ≤ 5 := by
  refine ⟨88, by decide, by decide, by decide, by decide⟩
private theorem exists_516 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 516 ∧ Nat.Coprime k 516 ∧ (quots 516 k).foldr max 0 ≤ 5 := by
  refine ⟨107, by decide, by decide, by decide, by decide⟩
private theorem exists_517 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 517 ∧ Nat.Coprime k 517 ∧ (quots 517 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_518 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 518 ∧ Nat.Coprime k 518 ∧ (quots 518 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_519 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 519 ∧ Nat.Coprime k 519 ∧ (quots 519 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_520 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 520 ∧ Nat.Coprime k 520 ∧ (quots 520 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_521 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 521 ∧ Nat.Coprime k 521 ∧ (quots 521 k).foldr max 0 ≤ 5 := by
  refine ⟨89, by decide, by decide, by decide, by decide⟩
private theorem exists_522 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 522 ∧ Nat.Coprime k 522 ∧ (quots 522 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_523 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 523 ∧ Nat.Coprime k 523 ∧ (quots 523 k).foldr max 0 ≤ 5 := by
  refine ⟨90, by decide, by decide, by decide, by decide⟩
private theorem exists_524 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 524 ∧ Nat.Coprime k 524 ∧ (quots 524 k).foldr max 0 ≤ 5 := by
  refine ⟨93, by decide, by decide, by decide, by decide⟩
private theorem exists_525 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 525 ∧ Nat.Coprime k 525 ∧ (quots 525 k).foldr max 0 ≤ 5 := by
  refine ⟨92, by decide, by decide, by decide, by decide⟩
private theorem exists_526 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 526 ∧ Nat.Coprime k 526 ∧ (quots 526 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_527 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 527 ∧ Nat.Coprime k 527 ∧ (quots 527 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_528 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 528 ∧ Nat.Coprime k 528 ∧ (quots 528 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_529 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 529 ∧ Nat.Coprime k 529 ∧ (quots 529 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_530 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 530 ∧ Nat.Coprime k 530 ∧ (quots 530 k).foldr max 0 ≤ 5 := by
  refine ⟨91, by decide, by decide, by decide, by decide⟩
private theorem exists_531 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 531 ∧ Nat.Coprime k 531 ∧ (quots 531 k).foldr max 0 ≤ 5 := by
  refine ⟨92, by decide, by decide, by decide, by decide⟩
private theorem exists_532 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 532 ∧ Nat.Coprime k 532 ∧ (quots 532 k).foldr max 0 ≤ 5 := by
  refine ⟨93, by decide, by decide, by decide, by decide⟩
private theorem exists_533 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 533 ∧ Nat.Coprime k 533 ∧ (quots 533 k).foldr max 0 ≤ 5 := by
  refine ⟨92, by decide, by decide, by decide, by decide⟩
private theorem exists_534 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 534 ∧ Nat.Coprime k 534 ∧ (quots 534 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_535 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 535 ∧ Nat.Coprime k 535 ∧ (quots 535 k).foldr max 0 ≤ 5 := by
  refine ⟨92, by decide, by decide, by decide, by decide⟩
private theorem exists_536 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 536 ∧ Nat.Coprime k 536 ∧ (quots 536 k).foldr max 0 ≤ 5 := by
  refine ⟨93, by decide, by decide, by decide, by decide⟩
private theorem exists_537 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 537 ∧ Nat.Coprime k 537 ∧ (quots 537 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_538 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 538 ∧ Nat.Coprime k 538 ∧ (quots 538 k).foldr max 0 ≤ 5 := by
  refine ⟨99, by decide, by decide, by decide, by decide⟩
private theorem exists_539 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 539 ∧ Nat.Coprime k 539 ∧ (quots 539 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_540 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 540 ∧ Nat.Coprime k 540 ∧ (quots 540 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_541 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 541 ∧ Nat.Coprime k 541 ∧ (quots 541 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_542 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 542 ∧ Nat.Coprime k 542 ∧ (quots 542 k).foldr max 0 ≤ 5 := by
  refine ⟨93, by decide, by decide, by decide, by decide⟩
private theorem exists_543 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 543 ∧ Nat.Coprime k 543 ∧ (quots 543 k).foldr max 0 ≤ 5 := by
  refine ⟨98, by decide, by decide, by decide, by decide⟩
private theorem exists_544 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 544 ∧ Nat.Coprime k 544 ∧ (quots 544 k).foldr max 0 ≤ 5 := by
  refine ⟨93, by decide, by decide, by decide, by decide⟩
private theorem exists_545 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 545 ∧ Nat.Coprime k 545 ∧ (quots 545 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_546 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 546 ∧ Nat.Coprime k 546 ∧ (quots 546 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_547 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 547 ∧ Nat.Coprime k 547 ∧ (quots 547 k).foldr max 0 ≤ 5 := by
  refine ⟨96, by decide, by decide, by decide, by decide⟩
private theorem exists_548 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 548 ∧ Nat.Coprime k 548 ∧ (quots 548 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_549 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 549 ∧ Nat.Coprime k 549 ∧ (quots 549 k).foldr max 0 ≤ 5 := by
  refine ⟨94, by decide, by decide, by decide, by decide⟩
private theorem exists_550 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 550 ∧ Nat.Coprime k 550 ∧ (quots 550 k).foldr max 0 ≤ 5 := by
  refine ⟨119, by decide, by decide, by decide, by decide⟩
private theorem exists_551 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 551 ∧ Nat.Coprime k 551 ∧ (quots 551 k).foldr max 0 ≤ 5 := by
  refine ⟨96, by decide, by decide, by decide, by decide⟩
private theorem exists_552 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 552 ∧ Nat.Coprime k 552 ∧ (quots 552 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_553 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 553 ∧ Nat.Coprime k 553 ∧ (quots 553 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_554 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 554 ∧ Nat.Coprime k 554 ∧ (quots 554 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_555 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 555 ∧ Nat.Coprime k 555 ∧ (quots 555 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_556 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 556 ∧ Nat.Coprime k 556 ∧ (quots 556 k).foldr max 0 ≤ 5 := by
  refine ⟨95, by decide, by decide, by decide, by decide⟩
private theorem exists_557 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 557 ∧ Nat.Coprime k 557 ∧ (quots 557 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_558 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 558 ∧ Nat.Coprime k 558 ∧ (quots 558 k).foldr max 0 ≤ 5 := by
  refine ⟨115, by decide, by decide, by decide, by decide⟩
private theorem exists_559 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 559 ∧ Nat.Coprime k 559 ∧ (quots 559 k).foldr max 0 ≤ 5 := by
  refine ⟨96, by decide, by decide, by decide, by decide⟩
private theorem exists_560 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 560 ∧ Nat.Coprime k 560 ∧ (quots 560 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_561 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 561 ∧ Nat.Coprime k 561 ∧ (quots 561 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_562 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 562 ∧ Nat.Coprime k 562 ∧ (quots 562 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_563 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 563 ∧ Nat.Coprime k 563 ∧ (quots 563 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_564 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 564 ∧ Nat.Coprime k 564 ∧ (quots 564 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_565 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 565 ∧ Nat.Coprime k 565 ∧ (quots 565 k).foldr max 0 ≤ 5 := by
  refine ⟨97, by decide, by decide, by decide, by decide⟩
private theorem exists_566 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 566 ∧ Nat.Coprime k 566 ∧ (quots 566 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_567 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 567 ∧ Nat.Coprime k 567 ∧ (quots 567 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_568 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 568 ∧ Nat.Coprime k 568 ∧ (quots 568 k).foldr max 0 ≤ 5 := by
  refine ⟨99, by decide, by decide, by decide, by decide⟩
private theorem exists_569 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 569 ∧ Nat.Coprime k 569 ∧ (quots 569 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_570 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 570 ∧ Nat.Coprime k 570 ∧ (quots 570 k).foldr max 0 ≤ 5 := by
  refine ⟨109, by decide, by decide, by decide, by decide⟩
private theorem exists_571 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 571 ∧ Nat.Coprime k 571 ∧ (quots 571 k).foldr max 0 ≤ 5 := by
  refine ⟨98, by decide, by decide, by decide, by decide⟩
private theorem exists_572 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 572 ∧ Nat.Coprime k 572 ∧ (quots 572 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_573 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 573 ∧ Nat.Coprime k 573 ∧ (quots 573 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_574 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 574 ∧ Nat.Coprime k 574 ∧ (quots 574 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_575 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 575 ∧ Nat.Coprime k 575 ∧ (quots 575 k).foldr max 0 ≤ 5 := by
  refine ⟨99, by decide, by decide, by decide, by decide⟩
private theorem exists_576 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 576 ∧ Nat.Coprime k 576 ∧ (quots 576 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_577 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 577 ∧ Nat.Coprime k 577 ∧ (quots 577 k).foldr max 0 ≤ 5 := by
  refine ⟨99, by decide, by decide, by decide, by decide⟩
private theorem exists_578 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 578 ∧ Nat.Coprime k 578 ∧ (quots 578 k).foldr max 0 ≤ 5 := by
  refine ⟨99, by decide, by decide, by decide, by decide⟩
private theorem exists_579 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 579 ∧ Nat.Coprime k 579 ∧ (quots 579 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_580 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 580 ∧ Nat.Coprime k 580 ∧ (quots 580 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_581 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 581 ∧ Nat.Coprime k 581 ∧ (quots 581 k).foldr max 0 ≤ 5 := by
  refine ⟨100, by decide, by decide, by decide, by decide⟩
private theorem exists_582 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 582 ∧ Nat.Coprime k 582 ∧ (quots 582 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_583 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 583 ∧ Nat.Coprime k 583 ∧ (quots 583 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_584 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 584 ∧ Nat.Coprime k 584 ∧ (quots 584 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_585 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 585 ∧ Nat.Coprime k 585 ∧ (quots 585 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_586 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 586 ∧ Nat.Coprime k 586 ∧ (quots 586 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_587 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 587 ∧ Nat.Coprime k 587 ∧ (quots 587 k).foldr max 0 ≤ 5 := by
  refine ⟨104, by decide, by decide, by decide, by decide⟩
private theorem exists_588 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 588 ∧ Nat.Coprime k 588 ∧ (quots 588 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_589 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 589 ∧ Nat.Coprime k 589 ∧ (quots 589 k).foldr max 0 ≤ 5 := by
  refine ⟨102, by decide, by decide, by decide, by decide⟩
private theorem exists_590 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 590 ∧ Nat.Coprime k 590 ∧ (quots 590 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_591 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 591 ∧ Nat.Coprime k 591 ∧ (quots 591 k).foldr max 0 ≤ 5 := by
  refine ⟨101, by decide, by decide, by decide, by decide⟩
private theorem exists_592 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 592 ∧ Nat.Coprime k 592 ∧ (quots 592 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_593 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 593 ∧ Nat.Coprime k 593 ∧ (quots 593 k).foldr max 0 ≤ 5 := by
  refine ⟨102, by decide, by decide, by decide, by decide⟩
private theorem exists_594 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 594 ∧ Nat.Coprime k 594 ∧ (quots 594 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_595 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 595 ∧ Nat.Coprime k 595 ∧ (quots 595 k).foldr max 0 ≤ 5 := by
  refine ⟨104, by decide, by decide, by decide, by decide⟩
private theorem exists_596 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 596 ∧ Nat.Coprime k 596 ∧ (quots 596 k).foldr max 0 ≤ 5 := by
  refine ⟨111, by decide, by decide, by decide, by decide⟩
private theorem exists_597 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 597 ∧ Nat.Coprime k 597 ∧ (quots 597 k).foldr max 0 ≤ 5 := by
  refine ⟨104, by decide, by decide, by decide, by decide⟩
private theorem exists_598 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 598 ∧ Nat.Coprime k 598 ∧ (quots 598 k).foldr max 0 ≤ 5 := by
  refine ⟨105, by decide, by decide, by decide, by decide⟩
private theorem exists_599 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 599 ∧ Nat.Coprime k 599 ∧ (quots 599 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩
private theorem exists_600 :
    ∃ k : ℕ, 1 ≤ k ∧ k < 600 ∧ Nat.Coprime k 600 ∧ (quots 600 k).foldr max 0 ≤ 5 := by
  refine ⟨103, by decide, by decide, by decide, by decide⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  interval_cases n
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 n h576 hN

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

def H2 : Prop := ∀ n : ℕ, 600 < n → ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a195901_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a195901_R1_H2_R1_H2_R1_H2_R1
