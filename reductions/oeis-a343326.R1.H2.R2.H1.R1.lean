import OMAReductions.R_oeis_a343326_R1_H2_R2
import Mathlib

/-
  Every prime n with 401 ≤ n ≤ 800 satisfies oeis-a343326.R1.H2.R2.H1.
  The leftover is every prime n > 800.
-/

namespace OMA.R_oeis_a343326_R1_H2_R2_H1_R1

private theorem exists_401 (_ : Nat.Prime 401) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 401 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 401 + 4 * (C % 3) + 12) :=
  ⟨4, 18, 2, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 402 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 402 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 403 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 403 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 404 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 404 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 405 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 405 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 406 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 406 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 407 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 407 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 408 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 408 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_409 (_ : Nat.Prime 409) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 409 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 409 + 4 * (C % 3) + 12) :=
  ⟨5, 17, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 410 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 410 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 411 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 411 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 412 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 412 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 413 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 413 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 414 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 414 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 415 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 415 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 416 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 416 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 417 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 417 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 418 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 418 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_419 (_ : Nat.Prime 419) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 419 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 419 + 4 * (C % 3) + 12) :=
  ⟨4, 18, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 420 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 420 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_421 (_ : Nat.Prime 421) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 421 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 421 + 4 * (C % 3) + 12) :=
  ⟨5, 21, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 422 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 422 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 423 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 423 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 424 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 424 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 425 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 425 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 426 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 426 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 427 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 427 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 428 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 428 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 429 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 429 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 430 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 430 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_431 (_ : Nat.Prime 431) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 431 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 431 + 4 * (C % 3) + 12) :=
  ⟨4, 20, 0, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 432 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 432 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_433 (_ : Nat.Prime 433) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 433 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 433 + 4 * (C % 3) + 12) :=
  ⟨5, 16, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 434 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 434 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 435 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 435 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 436 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 436 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 437 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 437 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 438 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 438 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_439 (_ : Nat.Prime 439) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 439 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 439 + 4 * (C % 3) + 12) :=
  ⟨5, 17, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 440 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 440 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 441 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 441 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 442 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 442 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_443 (_ : Nat.Prime 443) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 443 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 443 + 4 * (C % 3) + 12) :=
  ⟨7, 17, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 444 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 444 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 445 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 445 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 446 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 446 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 447 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 447 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 448 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 448 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_449 (_ : Nat.Prime 449) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 449 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 449 + 4 * (C % 3) + 12) :=
  ⟨5, 18, 5, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 450 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 450 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 451 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 451 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 452 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 452 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 453 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 453 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 454 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 454 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 455 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 455 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 456 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 456 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_457 (_ : Nat.Prime 457) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 457 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 457 + 4 * (C % 3) + 12) :=
  ⟨1, 14, 1, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 458 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 458 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 459 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 459 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 460 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 460 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_461 (_ : Nat.Prime 461) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 461 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 461 + 4 * (C % 3) + 12) :=
  ⟨2, 14, 2, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 462 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 462 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_463 (_ : Nat.Prime 463) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 463 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 463 + 4 * (C % 3) + 12) :=
  ⟨3, 16, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 464 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 464 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 465 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 465 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 466 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 466 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_467 (_ : Nat.Prime 467) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 467 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 467 + 4 * (C % 3) + 12) :=
  ⟨9, 20, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 468 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 468 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 469 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 469 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 470 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 470 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 471 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 471 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 472 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 472 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 473 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 473 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 474 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 474 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 475 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 475 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 476 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 476 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 477 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 477 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 478 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 478 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_479 (_ : Nat.Prime 479) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 479 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 479 + 4 * (C % 3) + 12) :=
  ⟨2, 19, 0, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 480 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 480 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 481 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 481 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 482 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 482 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 483 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 483 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 484 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 484 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 485 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 485 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 486 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 486 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_487 (_ : Nat.Prime 487) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 487 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 487 + 4 * (C % 3) + 12) :=
  ⟨5, 22, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 488 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 488 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 489 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 489 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 490 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 490 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_491 (_ : Nat.Prime 491) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 491 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 491 + 4 * (C % 3) + 12) :=
  ⟨2, 22, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 492 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 492 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 493 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 493 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 494 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 494 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 495 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 495 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 496 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 496 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 497 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 497 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 498 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 498 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_499 (_ : Nat.Prime 499) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 499 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 499 + 4 * (C % 3) + 12) :=
  ⟨8, 18, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 500 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 500 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 501 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 501 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 502 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 502 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_503 (_ : Nat.Prime 503) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 503 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 503 + 4 * (C % 3) + 12) :=
  ⟨7, 15, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 504 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 504 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 505 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 505 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 506 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 506 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 507 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 507 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 508 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 508 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_509 (_ : Nat.Prime 509) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 509 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 509 + 4 * (C % 3) + 12) :=
  ⟨10, 6, 10, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 510 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 510 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 511 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 511 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 512 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 512 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 513 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 513 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 514 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 514 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 515 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 515 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 516 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 516 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 517 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 517 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 518 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 518 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 519 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 519 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 520 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 520 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_521 (_ : Nat.Prime 521) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 521 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 521 + 4 * (C % 3) + 12) :=
  ⟨5, 16, 5, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 522 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 522 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_523 (_ : Nat.Prime 523) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 523 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 523 + 4 * (C % 3) + 12) :=
  ⟨3, 23, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 524 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 524 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 525 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 525 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 526 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 526 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 527 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 527 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 528 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 528 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 529 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 529 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 530 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 530 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 531 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 531 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 532 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 532 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 533 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 533 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 534 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 534 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 535 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 535 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 536 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 536 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 537 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 537 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 538 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 538 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 539 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 539 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 540 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 540 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_541 (_ : Nat.Prime 541) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 541 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 541 + 4 * (C % 3) + 12) :=
  ⟨4, 23, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 542 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 542 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 543 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 543 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 544 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 544 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 545 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 545 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 546 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 546 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_547 (_ : Nat.Prime 547) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 547 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 547 + 4 * (C % 3) + 12) :=
  ⟨3, 22, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 548 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 548 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 549 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 549 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 550 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 550 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 551 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 551 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 552 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 552 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 553 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 553 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 554 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 554 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 555 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 555 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 556 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 556 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_557 (_ : Nat.Prime 557) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 557 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 557 + 4 * (C % 3) + 12) :=
  ⟨8, 20, 0, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 558 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 558 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 559 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 559 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 560 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 560 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 561 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 561 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 562 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 562 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_563 (_ : Nat.Prime 563) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 563 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 563 + 4 * (C % 3) + 12) :=
  ⟨1, 15, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 564 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 564 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 565 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 565 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 566 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 566 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 567 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 567 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 568 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 568 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_569 (_ : Nat.Prime 569) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 569 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 569 + 4 * (C % 3) + 12) :=
  ⟨6, 17, 6, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 570 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 570 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_571 (_ : Nat.Prime 571) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 571 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 571 + 4 * (C % 3) + 12) :=
  ⟨2, 18, 2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 572 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 572 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 573 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 573 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 574 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 574 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 575 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 575 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 576 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 576 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_577 (_ : Nat.Prime 577) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 577 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 577 + 4 * (C % 3) + 12) :=
  ⟨2, 19, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 578 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 578 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 579 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 579 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 580 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 580 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 581 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 581 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 582 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 582 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 583 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 583 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 584 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 584 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 585 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 585 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 586 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 586 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_587 (_ : Nat.Prime 587) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 587 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 587 + 4 * (C % 3) + 12) :=
  ⟨2, 20, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 588 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 588 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 589 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 589 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 590 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 590 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 591 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 591 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 592 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 592 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_593 (_ : Nat.Prime 593) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 593 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 593 + 4 * (C % 3) + 12) :=
  ⟨5, 24, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 594 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 594 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 595 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 595 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 596 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 596 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 597 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 597 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 598 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 598 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_599 (_ : Nat.Prime 599) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 599 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 599 + 4 * (C % 3) + 12) :=
  ⟨1, 21, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 600 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 600 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_601 (_ : Nat.Prime 601) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 601 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 601 + 4 * (C % 3) + 12) :=
  ⟨3, 24, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 602 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 602 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 603 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 603 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 604 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 604 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 605 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 605 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 606 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 606 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_607 (_ : Nat.Prime 607) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 607 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 607 + 4 * (C % 3) + 12) :=
  ⟨9, 16, 9, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 608 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 608 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 609 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 609 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 610 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 610 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 611 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 611 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 612 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 612 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_613 (_ : Nat.Prime 613) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 613 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 613 + 4 * (C % 3) + 12) :=
  ⟨11, 21, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 614 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 614 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 615 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 615 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 616 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 616 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_617 (_ : Nat.Prime 617) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 617 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 617 + 4 * (C % 3) + 12) :=
  ⟨6, 23, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 618 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 618 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_619 (_ : Nat.Prime 619) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 619 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 619 + 4 * (C % 3) + 12) :=
  ⟨6, 20, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 620 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 620 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 621 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 621 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 622 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 622 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 623 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 623 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 624 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 624 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 625 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 625 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 626 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 626 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 627 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 627 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 628 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 628 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 629 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 629 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 630 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 630 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_631 (_ : Nat.Prime 631) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 631 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 631 + 4 * (C % 3) + 12) :=
  ⟨5, 21, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 632 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 632 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 633 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 633 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 634 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 634 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 635 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 635 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 636 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 636 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 637 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 637 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 638 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 638 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 639 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 639 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 640 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 640 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_641 (_ : Nat.Prime 641) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 641 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 641 + 4 * (C % 3) + 12) :=
  ⟨5, 23, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 642 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 642 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_643 (_ : Nat.Prime 643) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 643 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 643 + 4 * (C % 3) + 12) :=
  ⟨8, 18, 2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 644 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 644 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 645 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 645 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 646 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 646 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_647 (_ : Nat.Prime 647) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 647 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 647 + 4 * (C % 3) + 12) :=
  ⟨8, 20, 0, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 648 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 648 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 649 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 649 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 650 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 650 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 651 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 651 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 652 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 652 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_653 (_ : Nat.Prime 653) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 653 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 653 + 4 * (C % 3) + 12) :=
  ⟨9, 14, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_654 (hp : Nat.Prime 654) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 654 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 654 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 655 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 655 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 656 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 656 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 657 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 657 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 658 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 658 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_659 (_ : Nat.Prime 659) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 659 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 659 + 4 * (C % 3) + 12) :=
  ⟨7, 22, 7, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_660 (hp : Nat.Prime 660) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 660 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 660 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_661 (_ : Nat.Prime 661) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 661 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 661 + 4 * (C % 3) + 12) :=
  ⟨3, 23, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_662 (hp : Nat.Prime 662) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 662 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 662 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 663 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 663 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 664 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 664 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 665 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 665 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 666 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 666 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 667 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 667 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 668 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 668 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 669 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 669 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 670 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 670 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 671 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 671 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 672 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 672 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_673 (_ : Nat.Prime 673) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 673 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 673 + 4 * (C % 3) + 12) :=
  ⟨9, 17, 9, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_674 (hp : Nat.Prime 674) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 674 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 674 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 675 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 675 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 676 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 676 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_677 (_ : Nat.Prime 677) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 677 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 677 + 4 * (C % 3) + 12) :=
  ⟨9, 20, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_678 (hp : Nat.Prime 678) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 678 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 678 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 679 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 679 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 680 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 680 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 681 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 681 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 682 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 682 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_683 (_ : Nat.Prime 683) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 683 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 683 + 4 * (C % 3) + 12) :=
  ⟨1, 16, 1, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_684 (hp : Nat.Prime 684) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 684 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 684 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 685 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 685 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 686 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 686 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 687 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 687 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 688 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 688 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 689 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 689 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 690 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 690 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_691 (_ : Nat.Prime 691) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 691 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 691 + 4 * (C % 3) + 12) :=
  ⟨2, 19, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_692 (hp : Nat.Prime 692) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 692 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 692 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 693 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 693 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 694 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 694 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 695 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 695 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 696 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 696 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 697 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 697 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 698 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 698 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 699 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 699 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 700 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 700 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_701 (_ : Nat.Prime 701) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 701 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 701 + 4 * (C % 3) + 12) :=
  ⟨4, 19, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_702 (hp : Nat.Prime 702) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 702 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 702 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 703 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 703 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 704 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 704 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 705 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 705 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 706 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 706 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 707 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 707 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 708 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 708 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_709 (_ : Nat.Prime 709) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 709 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 709 + 4 * (C % 3) + 12) :=
  ⟨6, 16, 0, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_710 (hp : Nat.Prime 710) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 710 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 710 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 711 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 711 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 712 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 712 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 713 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 713 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 714 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 714 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 715 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 715 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 716 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 716 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 717 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 717 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 718 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 718 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_719 (_ : Nat.Prime 719) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 719 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 719 + 4 * (C % 3) + 12) :=
  ⟨1, 22, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_720 (hp : Nat.Prime 720) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 720 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 720 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 721 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 721 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 722 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 722 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 723 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 723 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 724 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 724 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 725 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 725 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 726 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 726 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_727 (_ : Nat.Prime 727) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 727 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 727 + 4 * (C % 3) + 12) :=
  ⟨6, 22, 6, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_728 (hp : Nat.Prime 728) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 728 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 728 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 729 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 729 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 730 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 730 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 731 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 731 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 732 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 732 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_733 (_ : Nat.Prime 733) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 733 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 733 + 4 * (C % 3) + 12) :=
  ⟨2, 25, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_734 (hp : Nat.Prime 734) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 734 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 734 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 735 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 735 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 736 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 736 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 737 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 737 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 738 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 738 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_739 (_ : Nat.Prime 739) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 739 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 739 + 4 * (C % 3) + 12) :=
  ⟨6, 21, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_740 (hp : Nat.Prime 740) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 740 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 740 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 741 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 741 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 742 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 742 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_743 (_ : Nat.Prime 743) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 743 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 743 + 4 * (C % 3) + 12) :=
  ⟨2, 23, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_744 (hp : Nat.Prime 744) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 744 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 744 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 745 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 745 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 746 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 746 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 747 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 747 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 748 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 748 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 749 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 749 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 750 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 750 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_751 (_ : Nat.Prime 751) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 751 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 751 + 4 * (C % 3) + 12) :=
  ⟨5, 22, 3, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_752 (hp : Nat.Prime 752) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 752 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 752 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 753 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 753 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 754 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 754 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime 755) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 755 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 755 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 756 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 756 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_757 (_ : Nat.Prime 757) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 757 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 757 + 4 * (C % 3) + 12) :=
  ⟨5, 23, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_758 (hp : Nat.Prime 758) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 758 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 758 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 759 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 759 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 760 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 760 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_761 (_ : Nat.Prime 761) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 761 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 761 + 4 * (C % 3) + 12) :=
  ⟨4, 25, 4, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_762 (hp : Nat.Prime 762) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 762 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 762 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 763 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 763 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 764 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 764 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 765 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 765 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 766 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 766 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 767 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 767 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 768 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 768 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_769 (_ : Nat.Prime 769) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 769 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 769 + 4 * (C % 3) + 12) :=
  ⟨2, 24, 0, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_770 (hp : Nat.Prime 770) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 770 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 770 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 771 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 771 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 772 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 772 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_773 (_ : Nat.Prime 773) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 773 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 773 + 4 * (C % 3) + 12) :=
  ⟨9, 25, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_774 (hp : Nat.Prime 774) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 774 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 774 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 775 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 775 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 776 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 776 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 777 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 777 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 778 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 778 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 779 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 779 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 780 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 780 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 781 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 781 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 782 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 782 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 783 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 783 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 784 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 784 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 785 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 785 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 786 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 786 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_787 (_ : Nat.Prime 787) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 787 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 787 + 4 * (C % 3) + 12) :=
  ⟨6, 25, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_788 (hp : Nat.Prime 788) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 788 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 788 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 789 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 789 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 790 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 790 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 791 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 791 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 792 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 792 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 793 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 793 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 794 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 794 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 795 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 795 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 796 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 796 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_797 (_ : Nat.Prime 797) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 797 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 797 + 4 * (C % 3) + 12) :=
  ⟨3, 26, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_798 (hp : Nat.Prime 798) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 798 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 798 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 799 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 799 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) : ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 800 + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * 800 + 4 * (C % 3) + 12) :=
  absurd hp (by norm_num)
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
  · exact exists_451 hp
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
  · exact exists_471 hp
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
  · exact exists_491 hp
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
  · exact exists_511 hp
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
  · exact exists_531 hp
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp
  · exact exists_551 hp
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
  · exact exists_571 hp
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
  · exact exists_591 hp
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_601 hp
  · exact exists_602 hp
  · exact exists_603 hp
  · exact exists_604 hp
  · exact exists_605 hp
  · exact exists_606 hp
  · exact exists_607 hp
  · exact exists_608 hp
  · exact exists_609 hp
  · exact exists_610 hp
  · exact exists_611 hp
  · exact exists_612 hp
  · exact exists_613 hp
  · exact exists_614 hp
  · exact exists_615 hp
  · exact exists_616 hp
  · exact exists_617 hp
  · exact exists_618 hp
  · exact exists_619 hp
  · exact exists_620 hp
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_621 hp
  · exact exists_622 hp
  · exact exists_623 hp
  · exact exists_624 hp
  · exact exists_625 hp
  · exact exists_626 hp
  · exact exists_627 hp
  · exact exists_628 hp
  · exact exists_629 hp
  · exact exists_630 hp
  · exact exists_631 hp
  · exact exists_632 hp
  · exact exists_633 hp
  · exact exists_634 hp
  · exact exists_635 hp
  · exact exists_636 hp
  · exact exists_637 hp
  · exact exists_638 hp
  · exact exists_639 hp
  · exact exists_640 hp
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_641 hp
  · exact exists_642 hp
  · exact exists_643 hp
  · exact exists_644 hp
  · exact exists_645 hp
  · exact exists_646 hp
  · exact exists_647 hp
  · exact exists_648 hp
  · exact exists_649 hp
  · exact exists_650 hp
  · exact exists_651 hp
  · exact exists_652 hp
  · exact exists_653 hp
  · exact exists_654 hp
  · exact exists_655 hp
  · exact exists_656 hp
  · exact exists_657 hp
  · exact exists_658 hp
  · exact exists_659 hp
  · exact exists_660 hp
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_661 hp
  · exact exists_662 hp
  · exact exists_663 hp
  · exact exists_664 hp
  · exact exists_665 hp
  · exact exists_666 hp
  · exact exists_667 hp
  · exact exists_668 hp
  · exact exists_669 hp
  · exact exists_670 hp
  · exact exists_671 hp
  · exact exists_672 hp
  · exact exists_673 hp
  · exact exists_674 hp
  · exact exists_675 hp
  · exact exists_676 hp
  · exact exists_677 hp
  · exact exists_678 hp
  · exact exists_679 hp
  · exact exists_680 hp
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_681 hp
  · exact exists_682 hp
  · exact exists_683 hp
  · exact exists_684 hp
  · exact exists_685 hp
  · exact exists_686 hp
  · exact exists_687 hp
  · exact exists_688 hp
  · exact exists_689 hp
  · exact exists_690 hp
  · exact exists_691 hp
  · exact exists_692 hp
  · exact exists_693 hp
  · exact exists_694 hp
  · exact exists_695 hp
  · exact exists_696 hp
  · exact exists_697 hp
  · exact exists_698 hp
  · exact exists_699 hp
  · exact exists_700 hp
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_701 hp
  · exact exists_702 hp
  · exact exists_703 hp
  · exact exists_704 hp
  · exact exists_705 hp
  · exact exists_706 hp
  · exact exists_707 hp
  · exact exists_708 hp
  · exact exists_709 hp
  · exact exists_710 hp
  · exact exists_711 hp
  · exact exists_712 hp
  · exact exists_713 hp
  · exact exists_714 hp
  · exact exists_715 hp
  · exact exists_716 hp
  · exact exists_717 hp
  · exact exists_718 hp
  · exact exists_719 hp
  · exact exists_720 hp
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_721 hp
  · exact exists_722 hp
  · exact exists_723 hp
  · exact exists_724 hp
  · exact exists_725 hp
  · exact exists_726 hp
  · exact exists_727 hp
  · exact exists_728 hp
  · exact exists_729 hp
  · exact exists_730 hp
  · exact exists_731 hp
  · exact exists_732 hp
  · exact exists_733 hp
  · exact exists_734 hp
  · exact exists_735 hp
  · exact exists_736 hp
  · exact exists_737 hp
  · exact exists_738 hp
  · exact exists_739 hp
  · exact exists_740 hp
private theorem exists_block_741_760 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 760) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_741 hp
  · exact exists_742 hp
  · exact exists_743 hp
  · exact exists_744 hp
  · exact exists_745 hp
  · exact exists_746 hp
  · exact exists_747 hp
  · exact exists_748 hp
  · exact exists_749 hp
  · exact exists_750 hp
  · exact exists_751 hp
  · exact exists_752 hp
  · exact exists_753 hp
  · exact exists_754 hp
  · exact exists_755 hp
  · exact exists_756 hp
  · exact exists_757 hp
  · exact exists_758 hp
  · exact exists_759 hp
  · exact exists_760 hp
private theorem exists_block_761_780 (n : ℕ) (hlo : 761 ≤ n) (hhi : n ≤ 780) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_761 hp
  · exact exists_762 hp
  · exact exists_763 hp
  · exact exists_764 hp
  · exact exists_765 hp
  · exact exists_766 hp
  · exact exists_767 hp
  · exact exists_768 hp
  · exact exists_769 hp
  · exact exists_770 hp
  · exact exists_771 hp
  · exact exists_772 hp
  · exact exists_773 hp
  · exact exists_774 hp
  · exact exists_775 hp
  · exact exists_776 hp
  · exact exists_777 hp
  · exact exists_778 hp
  · exact exists_779 hp
  · exact exists_780 hp
private theorem exists_block_781_800 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 800) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  interval_cases n
  · exact exists_781 hp
  · exact exists_782 hp
  · exact exists_783 hp
  · exact exists_784 hp
  · exact exists_785 hp
  · exact exists_786 hp
  · exact exists_787 hp
  · exact exists_788 hp
  · exact exists_789 hp
  · exact exists_790 hp
  · exact exists_791 hp
  · exact exists_792 hp
  · exact exists_793 hp
  · exact exists_794 hp
  · exact exists_795 hp
  · exact exists_796 hp
  · exact exists_797 hp
  · exact exists_798 hp
  · exact exists_799 hp
  · exact exists_800 hp

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 800) (hp : n.Prime) :
    ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12) := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) hp
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hp
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) hp
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) hp
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) hp
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) hp
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) hp
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561) hp
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581) hp
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_581_600 n h581 (Nat.lt_succ_iff.mp h601) hp
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n h601 (Nat.lt_succ_iff.mp h621) hp
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) hp
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) hp
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) hp
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) hp
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) hp
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) hp
  rcases Nat.lt_or_ge n 761 with h761 | h761
  · exact exists_block_741_760 n h741 (Nat.lt_succ_iff.mp h761) hp
  rcases Nat.lt_or_ge n 781 with h781 | h781
  · exact exists_block_761_780 n h761 (Nat.lt_succ_iff.mp h781) hp
  exact exists_block_781_800 n h781 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 800 → n.Prime → ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12)

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → n.Prime → ∃ A C u v : ℕ, C ≠ 3 * A ∧ 0 < A ∧ 0 < C ∧ u ≤ A ∧ v ≤ C ∧ u % 2 = A % 2 ∧ v % 2 = C % 2 ∧ ((3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) ∨ (3 * A ^ 3 + C ^ 3 + 9 * A * u ^ 2 + 3 * C * v ^ 2) = 24 * n + 4 * (C % 3) + 12)

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a343326_R1_H2_R2.H1 := by
  intro h1 h2 n hn hp
  rcases Nat.lt_or_ge 800 n with h | h
  · exact h2 n h hp
  · exact h1 n hn h hp

end OMA.R_oeis_a343326_R1_H2_R2_H1_R1
