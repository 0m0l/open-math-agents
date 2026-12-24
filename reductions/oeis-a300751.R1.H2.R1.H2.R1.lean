import OMAReductions.R_oeis_a300751_R1_H2_R1
import Mathlib

/-
  Next 150 values of the leftover of oeis-a300751.R1.H2.R1.
-/

namespace OMA.R_oeis_a300751_R1_H2_R1_H2_R1

private theorem exists_401 (_hpos : 0 < 401) :
    ∃ x y z w : ℕ, 401 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 1, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_402 (_hpos : 0 < 402) :
    ∃ x y z w : ℕ, 402 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 0, 20, by decide, by decide, ⟨2, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_403 (_hpos : 0 < 403) :
    ∃ x y z w : ℕ, 403 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 20, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_404 (_hpos : 0 < 404) :
    ∃ x y z w : ℕ, 404 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 2, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_405 (_hpos : 0 < 405) :
    ∃ x y z w : ℕ, 405 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 14, 14, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_406 (_hpos : 0 < 406) :
    ∃ x y z w : ℕ, 406 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 9, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_407 (_hpos : 0 < 407) :
    ∃ x y z w : ℕ, 407 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 18, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_408 (_hpos : 0 < 408) :
    ∃ x y z w : ℕ, 408 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 20, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_409 (_hpos : 0 < 409) :
    ∃ x y z w : ℕ, 409 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_410 (_hpos : 0 < 410) :
    ∃ x y z w : ℕ, 410 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_411 (_hpos : 0 < 411) :
    ∃ x y z w : ℕ, 411 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 7, 19, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_412 (_hpos : 0 < 412) :
    ∃ x y z w : ℕ, 412 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 4, 14, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_413 (_hpos : 0 < 413) :
    ∃ x y z w : ℕ, 413 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 18, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_414 (_hpos : 0 < 414) :
    ∃ x y z w : ℕ, 414 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 10, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_415 (_hpos : 0 < 415) :
    ∃ x y z w : ℕ, 415 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 3, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_416 (_hpos : 0 < 416) :
    ∃ x y z w : ℕ, 416 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_417 (_hpos : 0 < 417) :
    ∃ x y z w : ℕ, 417 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 17, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_418 (_hpos : 0 < 418) :
    ∃ x y z w : ℕ, 418 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 15, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_419 (_hpos : 0 < 419) :
    ∃ x y z w : ℕ, 419 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 17, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_420 (_hpos : 0 < 420) :
    ∃ x y z w : ℕ, 420 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 20, 0, 2, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_421 (_hpos : 0 < 421) :
    ∃ x y z w : ℕ, 421 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 14, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_422 (_hpos : 0 < 422) :
    ∃ x y z w : ℕ, 422 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 4, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_423 (_hpos : 0 < 423) :
    ∃ x y z w : ℕ, 423 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 7, 17, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_424 (_hpos : 0 < 424) :
    ∃ x y z w : ℕ, 424 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 16, 10, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_425 (_hpos : 0 < 425) :
    ∃ x y z w : ℕ, 425 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 20, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_426 (_hpos : 0 < 426) :
    ∃ x y z w : ℕ, 426 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 16, 13, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_427 (_hpos : 0 < 427) :
    ∃ x y z w : ℕ, 427 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_428 (_hpos : 0 < 428) :
    ∃ x y z w : ℕ, 428 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 10, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_429 (_hpos : 0 < 429) :
    ∃ x y z w : ℕ, 429 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 20, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_430 (_hpos : 0 < 430) :
    ∃ x y z w : ℕ, 430 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_431 (_hpos : 0 < 431) :
    ∃ x y z w : ℕ, 431 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 5, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_432 (_hpos : 0 < 432) :
    ∃ x y z w : ℕ, 432 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 4, 0, 20, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_433 (_hpos : 0 < 433) :
    ∃ x y z w : ℕ, 433 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 17, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_434 (_hpos : 0 < 434) :
    ∃ x y z w : ℕ, 434 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 19, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_435 (_hpos : 0 < 435) :
    ∃ x y z w : ℕ, 435 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 11, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_436 (_hpos : 0 < 436) :
    ∃ x y z w : ℕ, 436 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 6, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_437 (_hpos : 0 < 437) :
    ∃ x y z w : ℕ, 437 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 2, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_438 (_hpos : 0 < 438) :
    ∃ x y z w : ℕ, 438 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 20, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_439 (_hpos : 0 < 439) :
    ∃ x y z w : ℕ, 439 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨9, 9, 9, 14, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_440 (_hpos : 0 < 440) :
    ∃ x y z w : ℕ, 440 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 20, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_441 (_hpos : 0 < 441) :
    ∃ x y z w : ℕ, 441 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 6, 1, 20, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_442 (_hpos : 0 < 442) :
    ∃ x y z w : ℕ, 442 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 3, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_443 (_hpos : 0 < 443) :
    ∃ x y z w : ℕ, 443 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 0, 21, by decide, by decide, ⟨2, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_444 (_hpos : 0 < 444) :
    ∃ x y z w : ℕ, 444 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 21, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_445 (_hpos : 0 < 445) :
    ∃ x y z w : ℕ, 445 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 11, 16, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_446 (_hpos : 0 < 446) :
    ∃ x y z w : ℕ, 446 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 10, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_447 (_hpos : 0 < 447) :
    ∃ x y z w : ℕ, 447 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_448 (_hpos : 0 < 448) :
    ∃ x y z w : ℕ, 448 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 4, 4, 20, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_449 (_hpos : 0 < 449) :
    ∃ x y z w : ℕ, 449 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 7, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_450 (_hpos : 0 < 450) :
    ∃ x y z w : ℕ, 450 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 21, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_451 (_hpos : 0 < 451) :
    ∃ x y z w : ℕ, 451 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 3, 21, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_452 (_hpos : 0 < 452) :
    ∃ x y z w : ℕ, 452 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 18, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_453 (_hpos : 0 < 453) :
    ∃ x y z w : ℕ, 453 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 2, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_454 (_hpos : 0 < 454) :
    ∃ x y z w : ℕ, 454 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 15, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_455 (_hpos : 0 < 455) :
    ∃ x y z w : ℕ, 455 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 7, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_456 (_hpos : 0 < 456) :
    ∃ x y z w : ℕ, 456 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨14, 2, 16, 0, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨4, by decide⟩)⟩
private theorem exists_457 (_hpos : 0 < 457) :
    ∃ x y z w : ℕ, 457 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 1, 16, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_458 (_hpos : 0 < 458) :
    ∃ x y z w : ℕ, 458 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 12, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_459 (_hpos : 0 < 459) :
    ∃ x y z w : ℕ, 459 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 9, 1, 19, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_460 (_hpos : 0 < 460) :
    ∃ x y z w : ℕ, 460 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 16, 10, 10, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_461 (_hpos : 0 < 461) :
    ∃ x y z w : ℕ, 461 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 16, 14, 0, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_462 (_hpos : 0 < 462) :
    ∃ x y z w : ℕ, 462 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 17, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_463 (_hpos : 0 < 463) :
    ∃ x y z w : ℕ, 463 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 19, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_464 (_hpos : 0 < 464) :
    ∃ x y z w : ℕ, 464 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_465 (_hpos : 0 < 465) :
    ∃ x y z w : ℕ, 465 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 4, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_466 (_hpos : 0 < 466) :
    ∃ x y z w : ℕ, 466 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 21, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_467 (_hpos : 0 < 467) :
    ∃ x y z w : ℕ, 467 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 11, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_468 (_hpos : 0 < 468) :
    ∃ x y z w : ℕ, 468 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 18, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_469 (_hpos : 0 < 469) :
    ∃ x y z w : ℕ, 469 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 6, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_470 (_hpos : 0 < 470) :
    ∃ x y z w : ℕ, 470 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 21, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_471 (_hpos : 0 < 471) :
    ∃ x y z w : ℕ, 471 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 2, 1, 21, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_472 (_hpos : 0 < 472) :
    ∃ x y z w : ℕ, 472 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 12, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_473 (_hpos : 0 < 473) :
    ∃ x y z w : ℕ, 473 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 20, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_474 (_hpos : 0 < 474) :
    ∃ x y z w : ℕ, 474 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 5, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_475 (_hpos : 0 < 475) :
    ∃ x y z w : ℕ, 475 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 5, 16, 13, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨4, by decide⟩)⟩
private theorem exists_476 (_hpos : 0 < 476) :
    ∃ x y z w : ℕ, 476 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨9, 9, 17, 5, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_477 (_hpos : 0 < 477) :
    ∃ x y z w : ℕ, 477 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 16, 14, 4, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_478 (_hpos : 0 < 478) :
    ∃ x y z w : ℕ, 478 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 21, 0, 6, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_479 (_hpos : 0 < 479) :
    ∃ x y z w : ℕ, 479 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 19, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_480 (_hpos : 0 < 480) :
    ∃ x y z w : ℕ, 480 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_481 (_hpos : 0 < 481) :
    ∃ x y z w : ℕ, 481 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_482 (_hpos : 0 < 482) :
    ∃ x y z w : ℕ, 482 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 17, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_483 (_hpos : 0 < 483) :
    ∃ x y z w : ℕ, 483 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 13, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_484 (_hpos : 0 < 484) :
    ∃ x y z w : ℕ, 484 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 12, 18, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_485 (_hpos : 0 < 485) :
    ∃ x y z w : ℕ, 485 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 16, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_486 (_hpos : 0 < 486) :
    ∃ x y z w : ℕ, 486 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 1, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_487 (_hpos : 0 < 487) :
    ∃ x y z w : ℕ, 487 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 22, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_488 (_hpos : 0 < 488) :
    ∃ x y z w : ℕ, 488 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨10, 0, 18, 8, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_489 (_hpos : 0 < 489) :
    ∃ x y z w : ℕ, 489 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 20, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_490 (_hpos : 0 < 490) :
    ∃ x y z w : ℕ, 490 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 12, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_491 (_hpos : 0 < 491) :
    ∃ x y z w : ℕ, 491 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 19, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_492 (_hpos : 0 < 492) :
    ∃ x y z w : ℕ, 492 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 22, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_493 (_hpos : 0 < 493) :
    ∃ x y z w : ℕ, 493 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 22, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_494 (_hpos : 0 < 494) :
    ∃ x y z w : ℕ, 494 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 13, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_495 (_hpos : 0 < 495) :
    ∃ x y z w : ℕ, 495 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 7, 19, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_496 (_hpos : 0 < 496) :
    ∃ x y z w : ℕ, 496 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨20, 8, 4, 4, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_497 (_hpos : 0 < 497) :
    ∃ x y z w : ℕ, 497 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 17, 8, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_498 (_hpos : 0 < 498) :
    ∃ x y z w : ℕ, 498 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 20, 7, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_499 (_hpos : 0 < 499) :
    ∃ x y z w : ℕ, 499 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 21, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_500 (_hpos : 0 < 500) :
    ∃ x y z w : ℕ, 500 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 10, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_501 (_hpos : 0 < 501) :
    ∃ x y z w : ℕ, 501 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 14, 4, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_502 (_hpos : 0 < 502) :
    ∃ x y z w : ℕ, 502 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 3, 3, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_503 (_hpos : 0 < 503) :
    ∃ x y z w : ℕ, 503 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 21, 7, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_504 (_hpos : 0 < 504) :
    ∃ x y z w : ℕ, 504 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 16, 10, 12, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_505 (_hpos : 0 < 505) :
    ∃ x y z w : ℕ, 505 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 19, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_506 (_hpos : 0 < 506) :
    ∃ x y z w : ℕ, 506 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 8, 0, 21, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_507 (_hpos : 0 < 507) :
    ∃ x y z w : ℕ, 507 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 12, 19, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_508 (_hpos : 0 < 508) :
    ∃ x y z w : ℕ, 508 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨13, 1, 13, 13, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_509 (_hpos : 0 < 509) :
    ∃ x y z w : ℕ, 509 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 22, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_510 (_hpos : 0 < 510) :
    ∃ x y z w : ℕ, 510 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 14, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_511 (_hpos : 0 < 511) :
    ∃ x y z w : ℕ, 511 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 9, 14, 15, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_512 (_hpos : 0 < 512) :
    ∃ x y z w : ℕ, 512 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 0, 0, 16, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_513 (_hpos : 0 < 513) :
    ∃ x y z w : ℕ, 513 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 22, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_514 (_hpos : 0 < 514) :
    ∃ x y z w : ℕ, 514 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 21, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_515 (_hpos : 0 < 515) :
    ∃ x y z w : ℕ, 515 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 13, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_516 (_hpos : 0 < 516) :
    ∃ x y z w : ℕ, 516 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 4, 0, 22, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_517 (_hpos : 0 < 517) :
    ∃ x y z w : ℕ, 517 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 18, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_518 (_hpos : 0 < 518) :
    ∃ x y z w : ℕ, 518 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 17, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_519 (_hpos : 0 < 519) :
    ∃ x y z w : ℕ, 519 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 11, 13, 15, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_520 (_hpos : 0 < 520) :
    ∃ x y z w : ℕ, 520 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 20, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_521 (_hpos : 0 < 521) :
    ∃ x y z w : ℕ, 521 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 11, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_522 (_hpos : 0 < 522) :
    ∃ x y z w : ℕ, 522 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 3, 16, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_523 (_hpos : 0 < 523) :
    ∃ x y z w : ℕ, 523 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 21, 0, 9, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_524 (_hpos : 0 < 524) :
    ∃ x y z w : ℕ, 524 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 22, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_525 (_hpos : 0 < 525) :
    ∃ x y z w : ℕ, 525 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 6, 1, 22, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_526 (_hpos : 0 < 526) :
    ∃ x y z w : ℕ, 526 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 22, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_527 (_hpos : 0 < 527) :
    ∃ x y z w : ℕ, 527 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 18, 9, 11, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_528 (_hpos : 0 < 528) :
    ∃ x y z w : ℕ, 528 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 20, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_529 (_hpos : 0 < 529) :
    ∃ x y z w : ℕ, 529 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 22, 3, 6, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_530 (_hpos : 0 < 530) :
    ∃ x y z w : ℕ, 530 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 20, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_531 (_hpos : 0 < 531) :
    ∃ x y z w : ℕ, 531 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 0, 23, by decide, by decide, ⟨2, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_532 (_hpos : 0 < 532) :
    ∃ x y z w : ℕ, 532 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 23, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_533 (_hpos : 0 < 533) :
    ∃ x y z w : ℕ, 533 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 0, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_534 (_hpos : 0 < 534) :
    ∃ x y z w : ℕ, 534 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 1, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_535 (_hpos : 0 < 535) :
    ∃ x y z w : ℕ, 535 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 13, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_536 (_hpos : 0 < 536) :
    ∃ x y z w : ℕ, 536 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 10, 0, 20, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_537 (_hpos : 0 < 537) :
    ∃ x y z w : ℕ, 537 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 23, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_538 (_hpos : 0 < 538) :
    ∃ x y z w : ℕ, 538 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 23, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_539 (_hpos : 0 < 539) :
    ∃ x y z w : ℕ, 539 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 15, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_540 (_hpos : 0 < 540) :
    ∃ x y z w : ℕ, 540 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 4, 18, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_541 (_hpos : 0 < 541) :
    ∃ x y z w : ℕ, 541 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 23, 2, 2, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_542 (_hpos : 0 < 542) :
    ∃ x y z w : ℕ, 542 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 3, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_543 (_hpos : 0 < 543) :
    ∃ x y z w : ℕ, 543 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 21, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_544 (_hpos : 0 < 544) :
    ∃ x y z w : ℕ, 544 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 12, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_545 (_hpos : 0 < 545) :
    ∃ x y z w : ℕ, 545 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 20, 8, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_546 (_hpos : 0 < 546) :
    ∃ x y z w : ℕ, 546 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 16, 17, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_547 (_hpos : 0 < 547) :
    ∃ x y z w : ℕ, 547 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨9, 4, 3, 21, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨2, by decide⟩)⟩
private theorem exists_548 (_hpos : 0 < 548) :
    ∃ x y z w : ℕ, 548 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 23, 3, by decide, by decide, ⟨11, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_549 (_hpos : 0 < 549) :
    ∃ x y z w : ℕ, 549 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 23, 4, by decide, by decide, ⟨11, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_550 (_hpos : 0 < 550) :
    ∃ x y z w : ℕ, 550 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 15, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_401 hpos
  · exact exists_402 hpos
  · exact exists_403 hpos
  · exact exists_404 hpos
  · exact exists_405 hpos
  · exact exists_406 hpos
  · exact exists_407 hpos
  · exact exists_408 hpos
  · exact exists_409 hpos
  · exact exists_410 hpos
  · exact exists_411 hpos
  · exact exists_412 hpos
  · exact exists_413 hpos
  · exact exists_414 hpos
  · exact exists_415 hpos
  · exact exists_416 hpos
  · exact exists_417 hpos
  · exact exists_418 hpos
  · exact exists_419 hpos
  · exact exists_420 hpos
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_421 hpos
  · exact exists_422 hpos
  · exact exists_423 hpos
  · exact exists_424 hpos
  · exact exists_425 hpos
  · exact exists_426 hpos
  · exact exists_427 hpos
  · exact exists_428 hpos
  · exact exists_429 hpos
  · exact exists_430 hpos
  · exact exists_431 hpos
  · exact exists_432 hpos
  · exact exists_433 hpos
  · exact exists_434 hpos
  · exact exists_435 hpos
  · exact exists_436 hpos
  · exact exists_437 hpos
  · exact exists_438 hpos
  · exact exists_439 hpos
  · exact exists_440 hpos
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_441 hpos
  · exact exists_442 hpos
  · exact exists_443 hpos
  · exact exists_444 hpos
  · exact exists_445 hpos
  · exact exists_446 hpos
  · exact exists_447 hpos
  · exact exists_448 hpos
  · exact exists_449 hpos
  · exact exists_450 hpos
  · exact exists_451 hpos
  · exact exists_452 hpos
  · exact exists_453 hpos
  · exact exists_454 hpos
  · exact exists_455 hpos
  · exact exists_456 hpos
  · exact exists_457 hpos
  · exact exists_458 hpos
  · exact exists_459 hpos
  · exact exists_460 hpos
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_461 hpos
  · exact exists_462 hpos
  · exact exists_463 hpos
  · exact exists_464 hpos
  · exact exists_465 hpos
  · exact exists_466 hpos
  · exact exists_467 hpos
  · exact exists_468 hpos
  · exact exists_469 hpos
  · exact exists_470 hpos
  · exact exists_471 hpos
  · exact exists_472 hpos
  · exact exists_473 hpos
  · exact exists_474 hpos
  · exact exists_475 hpos
  · exact exists_476 hpos
  · exact exists_477 hpos
  · exact exists_478 hpos
  · exact exists_479 hpos
  · exact exists_480 hpos
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_481 hpos
  · exact exists_482 hpos
  · exact exists_483 hpos
  · exact exists_484 hpos
  · exact exists_485 hpos
  · exact exists_486 hpos
  · exact exists_487 hpos
  · exact exists_488 hpos
  · exact exists_489 hpos
  · exact exists_490 hpos
  · exact exists_491 hpos
  · exact exists_492 hpos
  · exact exists_493 hpos
  · exact exists_494 hpos
  · exact exists_495 hpos
  · exact exists_496 hpos
  · exact exists_497 hpos
  · exact exists_498 hpos
  · exact exists_499 hpos
  · exact exists_500 hpos
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_501 hpos
  · exact exists_502 hpos
  · exact exists_503 hpos
  · exact exists_504 hpos
  · exact exists_505 hpos
  · exact exists_506 hpos
  · exact exists_507 hpos
  · exact exists_508 hpos
  · exact exists_509 hpos
  · exact exists_510 hpos
  · exact exists_511 hpos
  · exact exists_512 hpos
  · exact exists_513 hpos
  · exact exists_514 hpos
  · exact exists_515 hpos
  · exact exists_516 hpos
  · exact exists_517 hpos
  · exact exists_518 hpos
  · exact exists_519 hpos
  · exact exists_520 hpos
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_521 hpos
  · exact exists_522 hpos
  · exact exists_523 hpos
  · exact exists_524 hpos
  · exact exists_525 hpos
  · exact exists_526 hpos
  · exact exists_527 hpos
  · exact exists_528 hpos
  · exact exists_529 hpos
  · exact exists_530 hpos
  · exact exists_531 hpos
  · exact exists_532 hpos
  · exact exists_533 hpos
  · exact exists_534 hpos
  · exact exists_535 hpos
  · exact exists_536 hpos
  · exact exists_537 hpos
  · exact exists_538 hpos
  · exact exists_539 hpos
  · exact exists_540 hpos
private theorem exists_block_541_550 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 550) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  interval_cases n
  · exact exists_541 hpos
  · exact exists_542 hpos
  · exact exists_543 hpos
  · exact exists_544 hpos
  · exact exists_545 hpos
  · exact exists_546 hpos
  · exact exists_547 hpos
  · exact exists_548 hpos
  · exact exists_549 hpos
  · exact exists_550 hpos

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 550) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hpos
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hpos
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hpos
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hpos
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) hpos
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) hpos
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) hpos
  exact exists_block_541_550 n h541 hN hpos

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 550 → 0 < n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → 0 < n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a300751_R1_H2_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a300751_R1_H2_R1_H2_R1
