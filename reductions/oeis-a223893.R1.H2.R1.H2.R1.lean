import OMAReductions.R_oeis_a223893_R1_H2_R1
import Mathlib

/-
  Every n with 400 < n ≤ 550 is a sum of at most three distinct primes.
  The leftover is the same claim for every n > 550.
-/

namespace OMA.R_oeis_a223893_R1_H2_R1_H2_R1

private theorem exists_401 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 401 := by
  refine ⟨({3, 19, 379} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_402 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 402 := by
  refine ⟨({5, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_403 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 403 := by
  refine ⟨({2, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_404 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 404 := by
  refine ⟨({3, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_405 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 405 := by
  refine ⟨({3, 5, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_406 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 406 := by
  refine ⟨({5, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_407 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 407 := by
  refine ⟨({3, 7, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_408 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 408 := by
  refine ⟨({7, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_409 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 409 := by
  refine ⟨({3, 5, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_410 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 410 := by
  refine ⟨({13, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_411 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 411 := by
  refine ⟨({2, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_412 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 412 := by
  refine ⟨({3, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_413 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 413 := by
  refine ⟨({3, 13, 397} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_414 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 414 := by
  refine ⟨({5, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_415 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 415 := by
  refine ⟨({3, 11, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_416 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 416 := by
  refine ⟨({7, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_417 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 417 := by
  refine ⟨({3, 5, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_418 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 418 := by
  refine ⟨({17, 401} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_419 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 419 := by
  refine ⟨({3, 7, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_420 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 420 := by
  refine ⟨({11, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_421 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 421 := by
  refine ⟨({2, 419} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_422 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 422 := by
  refine ⟨({3, 419} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_423 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 423 := by
  refine ⟨({2, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_424 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 424 := by
  refine ⟨({3, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_425 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 425 := by
  refine ⟨({3, 13, 409} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_426 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 426 := by
  refine ⟨({5, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_427 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 427 := by
  refine ⟨({3, 5, 419} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_428 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 428 := by
  refine ⟨({7, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_429 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 429 := by
  refine ⟨({3, 5, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_430 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 430 := by
  refine ⟨({11, 419} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_431 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 431 := by
  refine ⟨({3, 7, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_432 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 432 := by
  refine ⟨({11, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_433 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 433 := by
  refine ⟨({2, 431} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_434 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 434 := by
  refine ⟨({3, 431} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_435 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 435 := by
  refine ⟨({2, 433} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_436 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 436 := by
  refine ⟨({3, 433} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_437 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 437 := by
  refine ⟨({3, 13, 421} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_438 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 438 := by
  refine ⟨({5, 433} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_439 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 439 := by
  refine ⟨({3, 5, 431} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_440 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 440 := by
  refine ⟨({7, 433} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_441 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 441 := by
  refine ⟨({2, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_442 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 442 := by
  refine ⟨({3, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_443 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 443 := by
  refine ⟨({3, 7, 433} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_444 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 444 := by
  refine ⟨({5, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_445 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 445 := by
  refine ⟨({2, 443} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_446 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 446 := by
  refine ⟨({3, 443} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_447 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 447 := by
  refine ⟨({3, 5, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_448 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 448 := by
  refine ⟨({5, 443} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_449 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 449 := by
  refine ⟨({3, 7, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_450 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 450 := by
  refine ⟨({7, 443} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_451 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 451 := by
  refine ⟨({2, 449} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_452 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 452 := by
  refine ⟨({3, 449} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_453 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 453 := by
  refine ⟨({3, 7, 443} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_454 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 454 := by
  refine ⟨({5, 449} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_455 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 455 := by
  refine ⟨({3, 13, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_456 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 456 := by
  refine ⟨({7, 449} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_457 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 457 := by
  refine ⟨({3, 5, 449} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_458 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 458 := by
  refine ⟨({19, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_459 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 459 := by
  refine ⟨({2, 457} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_460 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 460 := by
  refine ⟨({3, 457} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_461 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 461 := by
  refine ⟨({3, 19, 439} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_462 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 462 := by
  refine ⟨({5, 457} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_463 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 463 := by
  refine ⟨({2, 461} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_464 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 464 := by
  refine ⟨({3, 461} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_465 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 465 := by
  refine ⟨({2, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_466 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 466 := by
  refine ⟨({3, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_467 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 467 := by
  refine ⟨({3, 7, 457} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_468 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 468 := by
  refine ⟨({5, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_469 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 469 := by
  refine ⟨({2, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_470 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 470 := by
  refine ⟨({3, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_471 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 471 := by
  refine ⟨({3, 5, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_472 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 472 := by
  refine ⟨({5, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_473 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 473 := by
  refine ⟨({3, 7, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_474 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 474 := by
  refine ⟨({7, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_475 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 475 := by
  refine ⟨({3, 5, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_476 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 476 := by
  refine ⟨({13, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_477 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 477 := by
  refine ⟨({3, 7, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_478 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 478 := by
  refine ⟨({11, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_479 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 479 := by
  refine ⟨({3, 13, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_480 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 480 := by
  refine ⟨({13, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_481 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 481 := by
  refine ⟨({2, 479} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_482 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 482 := by
  refine ⟨({3, 479} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_483 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 483 := by
  refine ⟨({3, 13, 467} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_484 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 484 := by
  refine ⟨({5, 479} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_485 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 485 := by
  refine ⟨({3, 19, 463} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_486 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 486 := by
  refine ⟨({7, 479} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_487 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 487 := by
  refine ⟨({3, 5, 479} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_488 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 488 := by
  refine ⟨({31, 457} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_489 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 489 := by
  refine ⟨({2, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_490 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 490 := by
  refine ⟨({3, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_491 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 491 := by
  refine ⟨({3, 31, 457} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_492 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 492 := by
  refine ⟨({5, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_493 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 493 := by
  refine ⟨({2, 491} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_494 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 494 := by
  refine ⟨({3, 491} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_495 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 495 := by
  refine ⟨({3, 5, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_496 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 496 := by
  refine ⟨({5, 491} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_497 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 497 := by
  refine ⟨({3, 7, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_498 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 498 := by
  refine ⟨({7, 491} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_499 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 499 := by
  refine ⟨({3, 5, 491} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_500 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 500 := by
  refine ⟨({13, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_501 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 501 := by
  refine ⟨({2, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_502 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 502 := by
  refine ⟨({3, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_503 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 503 := by
  refine ⟨({3, 13, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_504 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 504 := by
  refine ⟨({5, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_505 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 505 := by
  refine ⟨({2, 503} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_506 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 506 := by
  refine ⟨({3, 503} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_507 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 507 := by
  refine ⟨({3, 5, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_508 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 508 := by
  refine ⟨({5, 503} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_509 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 509 := by
  refine ⟨({3, 7, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_510 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 510 := by
  refine ⟨({7, 503} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_511 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 511 := by
  refine ⟨({2, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_512 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 512 := by
  refine ⟨({3, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_513 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 513 := by
  refine ⟨({3, 7, 503} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_514 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 514 := by
  refine ⟨({5, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_515 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 515 := by
  refine ⟨({3, 13, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_516 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 516 := by
  refine ⟨({7, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_517 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 517 := by
  refine ⟨({3, 5, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_518 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 518 := by
  refine ⟨({19, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_519 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 519 := by
  refine ⟨({3, 7, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_520 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 520 := by
  refine ⟨({11, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_521 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 521 := by
  refine ⟨({3, 19, 499} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_522 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 522 := by
  refine ⟨({13, 509} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_523 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 523 := by
  refine ⟨({2, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_524 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 524 := by
  refine ⟨({3, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_525 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 525 := by
  refine ⟨({2, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_526 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 526 := by
  refine ⟨({3, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_527 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 527 := by
  refine ⟨({3, 37, 487} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_528 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 528 := by
  refine ⟨({5, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_529 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 529 := by
  refine ⟨({3, 5, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_530 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 530 := by
  refine ⟨({7, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_531 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 531 := by
  refine ⟨({3, 5, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_532 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 532 := by
  refine ⟨({11, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_533 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 533 := by
  refine ⟨({3, 7, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_534 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 534 := by
  refine ⟨({11, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_535 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 535 := by
  refine ⟨({3, 11, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_536 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 536 := by
  refine ⟨({13, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_537 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 537 := by
  refine ⟨({3, 11, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_538 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 538 := by
  refine ⟨({17, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_539 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 539 := by
  refine ⟨({3, 13, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_540 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 540 := by
  refine ⟨({17, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_541 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 541 := by
  refine ⟨({3, 17, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_542 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 542 := by
  refine ⟨({19, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_543 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 543 := by
  refine ⟨({2, 541} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_544 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 544 := by
  refine ⟨({3, 541} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_545 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 545 := by
  refine ⟨({3, 19, 523} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_546 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 546 := by
  refine ⟨({5, 541} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_547 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 547 := by
  refine ⟨({3, 23, 521} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_548 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 548 := by
  refine ⟨({7, 541} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_549 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 549 := by
  refine ⟨({2, 547} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_550 :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = 550 := by
  refine ⟨({3, 547} : Finset ℕ), by decide, ?_, by decide⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with hp | hp
  · subst hp; norm_num
  · subst hp; norm_num
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  interval_cases n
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
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  interval_cases n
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
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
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
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  interval_cases n
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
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
private theorem exists_block_541_550 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 550) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 550) :
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461)
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541)
  exact exists_block_541_550 n h541 hN

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 550 → 6 < n →
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → 6 < n →
    ∃ s : Finset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, p.Prime) ∧ ∑ p ∈ s, p = n

theorem H1_holds : H1 := by
  intro n hn hN _h6
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a223893_R1_H2_R1.H2 := by
  intro h1 h2 n hn hn6
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h hn6
  · exact h1 n hn h hn6

end OMA.R_oeis_a223893_R1_H2_R1_H2_R1
