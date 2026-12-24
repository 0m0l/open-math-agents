import OMAReductions.R_oeis_a258139_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 420 < n ≤ 570 satisfies the leftover claim H2 of oeis-a258139.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 570.
-/

namespace OMA.R_oeis_a258139_R1_H2_R1_H2_R1_H2_R1

private theorem exists_421 (hnex : 421 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 421 + 2 := by
  exact ⟨5, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hnex : 422 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 422 + 2 := by
  exact ⟨29, 1693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hnex : 423 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 423 + 2 := by
  exact ⟨3, 2531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hnex : 424 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 424 + 2 := by
  exact ⟨5, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hnex : 425 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 425 + 2 := by
  exact ⟨3, 2543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hnex : 426 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 426 + 2 := by
  exact ⟨3, 2549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hnex : 427 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 427 + 2 := by
  exact ⟨5, 2539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hnex : 428 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 428 + 2 := by
  exact ⟨7, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hnex : 429 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 429 + 2 := by
  exact ⟨5, 2551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hnex : 430 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 430 + 2 := by
  exact ⟨5, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hnex : 431 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 431 + 2 := by
  exact ⟨3, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hnex : 432 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 432 + 2 := by
  exact ⟨11, 2473, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (hnex : 433 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 433 + 2 := by
  exact ⟨3, 2591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hnex : 434 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 434 + 2 := by
  exact ⟨7, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hnex : 435 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 435 + 2 := by
  exact ⟨19, 2251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (hnex : 436 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 436 + 2 := by
  exact ⟨3, 2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hnex : 437 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 437 + 2 := by
  exact ⟨11, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (hnex : 438 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 438 + 2 := by
  exact ⟨3, 2621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hnex : 439 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 439 + 2 := by
  exact ⟨13, 2467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hnex : 440 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 440 + 2 := by
  exact ⟨3, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hnex : 441 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 441 + 2 := by
  exact ⟨19, 2287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hnex : 442 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 442 + 2 := by
  exact ⟨19, 2293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hnex : 443 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 443 + 2 := by
  exact ⟨11, 2539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hnex : 444 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 444 + 2 := by
  exact ⟨3, 2657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hnex : 445 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 445 + 2 := by
  exact ⟨3, 2663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hnex : 446 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 446 + 2 := by
  exact ⟨11, 2557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hnex : 447 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 447 + 2 := by
  exact ⟨5, 2659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hnex : 448 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 448 + 2 := by
  exact ⟨13, 2521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hnex : 449 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 449 + 2 := by
  exact ⟨3, 2687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hnex : 450 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 450 + 2 := by
  exact ⟨3, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (hnex : 451 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 451 + 2 := by
  exact ⟨3, 2699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (hnex : 452 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 452 + 2 := by
  exact ⟨5, 2689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hnex : 453 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 453 + 2 := by
  exact ⟨3, 2711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (hnex : 454 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 454 + 2 := by
  exact ⟨7, 2677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hnex : 455 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 455 + 2 := by
  exact ⟨5, 2707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hnex : 456 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 456 + 2 := by
  exact ⟨3, 2729, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (hnex : 457 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 457 + 2 := by
  exact ⟨5, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (hnex : 458 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 458 + 2 := by
  exact ⟨3, 2741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hnex : 459 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 459 + 2 := by
  exact ⟨5, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (hnex : 460 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 460 + 2 := by
  exact ⟨3, 2753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hnex : 461 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 461 + 2 := by
  exact ⟨7, 2719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (hnex : 462 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 462 + 2 := by
  exact ⟨5, 2749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (hnex : 463 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 463 + 2 := by
  exact ⟨7, 2731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hnex : 464 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 464 + 2 := by
  exact ⟨3, 2777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (hnex : 465 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 465 + 2 := by
  exact ⟨5, 2767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (hnex : 466 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 466 + 2 := by
  exact ⟨3, 2789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hnex : 467 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 467 + 2 := by
  exact ⟨11, 2683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hnex : 468 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 468 + 2 := by
  exact ⟨3, 2801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (hnex : 469 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 469 + 2 := by
  exact ⟨5, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (hnex : 470 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 470 + 2 := by
  exact ⟨5, 2797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hnex : 471 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 471 + 2 := by
  exact ⟨3, 2819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (hnex : 472 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 472 + 2 := by
  exact ⟨11, 2713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hnex : 473 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 473 + 2 := by
  exact ⟨7, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hnex : 474 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 474 + 2 := by
  exact ⟨3, 2837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (hnex : 475 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 475 + 2 := by
  exact ⟨3, 2843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hnex : 476 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 476 + 2 := by
  exact ⟨5, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hnex : 477 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 477 + 2 := by
  exact ⟨19, 2503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hnex : 478 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 478 + 2 := by
  exact ⟨3, 2861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hnex : 479 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 479 + 2 := by
  exact ⟨5, 2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hnex : 480 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 480 + 2 := by
  exact ⟨5, 2857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (hnex : 481 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 481 + 2 := by
  exact ⟨3, 2879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hnex : 482 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 482 + 2 := by
  exact ⟨29, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hnex : 483 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 483 + 2 := by
  exact ⟨7, 2851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hnex : 484 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 484 + 2 := by
  exact ⟨3, 2897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hnex : 485 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 485 + 2 := by
  exact ⟨3, 2903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hnex : 486 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 486 + 2 := by
  exact ⟨3, 2909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (hnex : 487 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 487 + 2 := by
  exact ⟨11, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hnex : 488 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 488 + 2 := by
  exact ⟨29, 2089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hnex : 489 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 489 + 2 := by
  exact ⟨3, 2927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hnex : 490 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 490 + 2 := by
  exact ⟨5, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hnex : 491 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 491 + 2 := by
  exact ⟨3, 2939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hnex : 492 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 492 + 2 := by
  exact ⟨11, 2833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (hnex : 493 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 493 + 2 := by
  exact ⟨13, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hnex : 494 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 494 + 2 := by
  exact ⟨3, 2957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hnex : 495 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 495 + 2 := by
  exact ⟨3, 2963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hnex : 496 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 496 + 2 := by
  exact ⟨3, 2969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (hnex : 497 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 497 + 2 := by
  exact ⟨29, 2143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hnex : 498 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 498 + 2 := by
  exact ⟨31, 2029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (hnex : 499 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 499 + 2 := by
  exact ⟨5, 2971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hnex : 500 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 500 + 2 := by
  exact ⟨7, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hnex : 501 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 501 + 2 := by
  exact ⟨3, 2999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hnex : 502 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 502 + 2 := by
  exact ⟨31, 2053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hnex : 503 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 503 + 2 := by
  exact ⟨3, 3011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hnex : 504 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 504 + 2 := by
  exact ⟨5, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (hnex : 505 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 505 + 2 := by
  exact ⟨3, 3023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hnex : 506 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 506 + 2 := by
  exact ⟨11, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hnex : 507 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 507 + 2 := by
  exact ⟨5, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hnex : 508 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 508 + 2 := by
  exact ⟨3, 3041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hnex : 509 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 509 + 2 := by
  exact ⟨13, 2887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hnex : 510 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 510 + 2 := by
  exact ⟨5, 3037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (hnex : 511 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 511 + 2 := by
  exact ⟨7, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hnex : 512 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 512 + 2 := by
  exact ⟨5, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (hnex : 513 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 513 + 2 := by
  exact ⟨17, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hnex : 514 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 514 + 2 := by
  exact ⟨5, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (hnex : 515 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 515 + 2 := by
  exact ⟨3, 3083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hnex : 516 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 516 + 2 := by
  exact ⟨3, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (hnex : 517 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 517 + 2 := by
  exact ⟨5, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hnex : 518 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 518 + 2 := by
  exact ⟨7, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (hnex : 519 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 519 + 2 := by
  exact ⟨7, 3067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hnex : 520 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 520 + 2 := by
  exact ⟨11, 3001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (hnex : 521 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 521 + 2 := by
  exact ⟨3, 3119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hnex : 522 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 522 + 2 := by
  exact ⟨5, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (hnex : 523 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 523 + 2 := by
  exact ⟨11, 3019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hnex : 524 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 524 + 2 := by
  exact ⟨3, 3137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (hnex : 525 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 525 + 2 := by
  exact ⟨19, 2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hnex : 526 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 526 + 2 := by
  exact ⟨7, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (hnex : 527 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 527 + 2 := by
  exact ⟨19, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hnex : 528 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 528 + 2 := by
  exact ⟨7, 3121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (hnex : 529 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 529 + 2 := by
  exact ⟨3, 3167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hnex : 530 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 530 + 2 := by
  exact ⟨11, 3061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (hnex : 531 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 531 + 2 := by
  exact ⟨5, 3163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hnex : 532 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 532 + 2 := by
  exact ⟨5, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (hnex : 533 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 533 + 2 := by
  exact ⟨3, 3191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hnex : 534 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 534 + 2 := by
  exact ⟨5, 3181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (hnex : 535 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 535 + 2 := by
  exact ⟨3, 3203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hnex : 536 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 536 + 2 := by
  exact ⟨3, 3209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (hnex : 537 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 537 + 2 := by
  exact ⟨29, 2383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hnex : 538 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 538 + 2 := by
  exact ⟨3, 3221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (hnex : 539 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 539 + 2 := by
  exact ⟨7, 3187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hnex : 540 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 540 + 2 := by
  exact ⟨5, 3217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (hnex : 541 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 541 + 2 := by
  exact ⟨13, 3079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hnex : 542 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 542 + 2 := by
  exact ⟨5, 3229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (hnex : 543 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 543 + 2 := by
  exact ⟨3, 3251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hnex : 544 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 544 + 2 := by
  exact ⟨3, 3257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (hnex : 545 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 545 + 2 := by
  exact ⟨31, 2311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hnex : 546 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 546 + 2 := by
  exact ⟨5, 3253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (hnex : 547 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 547 + 2 := by
  exact ⟨5, 3259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hnex : 548 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 548 + 2 := by
  exact ⟨11, 3169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (hnex : 549 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 549 + 2 := by
  exact ⟨5, 3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hnex : 550 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 550 + 2 := by
  exact ⟨7, 3253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (hnex : 551 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 551 + 2 := by
  exact ⟨3, 3299, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hnex : 552 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 552 + 2 := by
  exact ⟨19, 2953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (hnex : 553 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 553 + 2 := by
  exact ⟨7, 3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hnex : 554 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 554 + 2 := by
  exact ⟨5, 3301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (hnex : 555 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 555 + 2 := by
  exact ⟨3, 3323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hnex : 556 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 556 + 2 := by
  exact ⟨3, 3329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (hnex : 557 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 557 + 2 := by
  exact ⟨5, 3319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hnex : 558 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 558 + 2 := by
  exact ⟨7, 3301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (hnex : 559 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 559 + 2 := by
  exact ⟨3, 3347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hnex : 560 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 560 + 2 := by
  exact ⟨7, 3313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (hnex : 561 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 561 + 2 := by
  exact ⟨3, 3359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hnex : 562 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 562 + 2 := by
  exact ⟨11, 3253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (hnex : 563 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 563 + 2 := by
  exact ⟨3, 3371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hnex : 564 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 564 + 2 := by
  exact ⟨5, 3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (hnex : 565 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 565 + 2 := by
  exact ⟨7, 3343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hnex : 566 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 566 + 2 := by
  exact ⟨3, 3389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (hnex : 567 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 567 + 2 := by
  exact ⟨41, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hnex : 568 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 568 + 2 := by
  exact ⟨7, 3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (hnex : 569 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 569 + 2 := by
  exact ⟨3, 3407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hnex : 570 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * 570 + 2 := by
  exact ⟨3, 3413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_421 hnex
  · exact exists_422 hnex
  · exact exists_423 hnex
  · exact exists_424 hnex
  · exact exists_425 hnex
  · exact exists_426 hnex
  · exact exists_427 hnex
  · exact exists_428 hnex
  · exact exists_429 hnex
  · exact exists_430 hnex
  · exact exists_431 hnex
  · exact exists_432 hnex
  · exact exists_433 hnex
  · exact exists_434 hnex
  · exact exists_435 hnex
  · exact exists_436 hnex
  · exact exists_437 hnex
  · exact exists_438 hnex
  · exact exists_439 hnex
  · exact exists_440 hnex
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_441 hnex
  · exact exists_442 hnex
  · exact exists_443 hnex
  · exact exists_444 hnex
  · exact exists_445 hnex
  · exact exists_446 hnex
  · exact exists_447 hnex
  · exact exists_448 hnex
  · exact exists_449 hnex
  · exact exists_450 hnex
  · exact exists_451 hnex
  · exact exists_452 hnex
  · exact exists_453 hnex
  · exact exists_454 hnex
  · exact exists_455 hnex
  · exact exists_456 hnex
  · exact exists_457 hnex
  · exact exists_458 hnex
  · exact exists_459 hnex
  · exact exists_460 hnex
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_461 hnex
  · exact exists_462 hnex
  · exact exists_463 hnex
  · exact exists_464 hnex
  · exact exists_465 hnex
  · exact exists_466 hnex
  · exact exists_467 hnex
  · exact exists_468 hnex
  · exact exists_469 hnex
  · exact exists_470 hnex
  · exact exists_471 hnex
  · exact exists_472 hnex
  · exact exists_473 hnex
  · exact exists_474 hnex
  · exact exists_475 hnex
  · exact exists_476 hnex
  · exact exists_477 hnex
  · exact exists_478 hnex
  · exact exists_479 hnex
  · exact exists_480 hnex
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_481 hnex
  · exact exists_482 hnex
  · exact exists_483 hnex
  · exact exists_484 hnex
  · exact exists_485 hnex
  · exact exists_486 hnex
  · exact exists_487 hnex
  · exact exists_488 hnex
  · exact exists_489 hnex
  · exact exists_490 hnex
  · exact exists_491 hnex
  · exact exists_492 hnex
  · exact exists_493 hnex
  · exact exists_494 hnex
  · exact exists_495 hnex
  · exact exists_496 hnex
  · exact exists_497 hnex
  · exact exists_498 hnex
  · exact exists_499 hnex
  · exact exists_500 hnex
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_501 hnex
  · exact exists_502 hnex
  · exact exists_503 hnex
  · exact exists_504 hnex
  · exact exists_505 hnex
  · exact exists_506 hnex
  · exact exists_507 hnex
  · exact exists_508 hnex
  · exact exists_509 hnex
  · exact exists_510 hnex
  · exact exists_511 hnex
  · exact exists_512 hnex
  · exact exists_513 hnex
  · exact exists_514 hnex
  · exact exists_515 hnex
  · exact exists_516 hnex
  · exact exists_517 hnex
  · exact exists_518 hnex
  · exact exists_519 hnex
  · exact exists_520 hnex
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_521 hnex
  · exact exists_522 hnex
  · exact exists_523 hnex
  · exact exists_524 hnex
  · exact exists_525 hnex
  · exact exists_526 hnex
  · exact exists_527 hnex
  · exact exists_528 hnex
  · exact exists_529 hnex
  · exact exists_530 hnex
  · exact exists_531 hnex
  · exact exists_532 hnex
  · exact exists_533 hnex
  · exact exists_534 hnex
  · exact exists_535 hnex
  · exact exists_536 hnex
  · exact exists_537 hnex
  · exact exists_538 hnex
  · exact exists_539 hnex
  · exact exists_540 hnex
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_541 hnex
  · exact exists_542 hnex
  · exact exists_543 hnex
  · exact exists_544 hnex
  · exact exists_545 hnex
  · exact exists_546 hnex
  · exact exists_547 hnex
  · exact exists_548 hnex
  · exact exists_549 hnex
  · exact exists_550 hnex
  · exact exists_551 hnex
  · exact exists_552 hnex
  · exact exists_553 hnex
  · exact exists_554 hnex
  · exact exists_555 hnex
  · exact exists_556 hnex
  · exact exists_557 hnex
  · exact exists_558 hnex
  · exact exists_559 hnex
  · exact exists_560 hnex
private theorem exists_block_561_570 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 570) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  interval_cases n
  · exact exists_561 hnex
  · exact exists_562 hnex
  · exact exists_563 hnex
  · exact exists_564 hnex
  · exact exists_565 hnex
  · exact exists_566 hnex
  · exact exists_567 hnex
  · exact exists_568 hnex
  · exact exists_569 hnex
  · exact exists_570 hnex

private theorem exists_of_range (n : ℕ) (hn : 420 < n) (hN : n ≤ 570) (hnex : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h441) hnex
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hnex
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hnex
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) hnex
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) hnex
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) hnex
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561) hnex
  exact exists_block_561_570 n h561 hN hnex

def H1 : Prop :=
  ∀ n : ℕ, 420 < n → n ≤ 570 → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, 570 < n → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2

theorem H1_holds : H1 := by
  intro n hn hN hnex
  exact exists_of_range n hn hN hnex

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hnex hn
  rcases Nat.lt_or_ge 570 n with h | h
  · exact h2 n h hnex
  · exact h1 n hn h hnex

end OMA.R_oeis_a258139_R1_H2_R1_H2_R1_H2_R1
