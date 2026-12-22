import OMAReductions.R_oeis_a351206_R1_H2_R1
import Mathlib

/-
Every n with 400 < n <= 420 has an explicit representation
m^4 * n = m^4 * x^4 + y^4 + z^4 + 7 * w^2 with 0 < m and y <= z.
The leftover is the same claim for every n > 420.
-/

namespace OMA.R_oeis_a351206_R1_H2_R1_H2_R1

private theorem exists_401 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 401 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 4, 3, by decide, by decide, by norm_num⟩
private theorem exists_402 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 402 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 4, 1, 5, 40, by decide, by decide, by norm_num⟩
private theorem exists_403 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 403 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 7, 8, 115, by decide, by decide, by norm_num⟩
private theorem exists_404 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 404 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 3, 10, 25, 363, by decide, by decide, by norm_num⟩
private theorem exists_405 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 405 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 6, 27, by decide, by decide, by norm_num⟩
private theorem exists_406 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 406 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 6, 27, by decide, by decide, by norm_num⟩
private theorem exists_407 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 407 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 5, 29, by decide, by decide, by norm_num⟩
private theorem exists_408 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 408 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 5, 29, by decide, by decide, by norm_num⟩
private theorem exists_409 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 409 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 5, 29, by decide, by decide, by norm_num⟩
private theorem exists_410 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 410 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 8, 3, by decide, by decide, by norm_num⟩
private theorem exists_411 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 411 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 7, 8, 3, by decide, by decide, by norm_num⟩
private theorem exists_412 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 412 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 4, 2, 2, 118, by decide, by decide, by norm_num⟩
private theorem exists_413 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 413 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 2, 11, 50, by decide, by decide, by norm_num⟩
private theorem exists_414 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 414 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 3, 6, by decide, by decide, by norm_num⟩
private theorem exists_415 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 415 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 3, 6, by decide, by decide, by norm_num⟩
private theorem exists_416 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 416 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 4, 3, by decide, by decide, by norm_num⟩
private theorem exists_417 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 417 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 8, 5, by decide, by decide, by norm_num⟩
private theorem exists_418 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 418 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 3, 5, by decide, by decide, by norm_num⟩
private theorem exists_419 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 419 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 8, 19, by decide, by decide, by norm_num⟩
private theorem exists_420 :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 420 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 8, 19, by decide, by decide, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 420) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
  have h0 : 401 ≤ n := Nat.succ_le_of_lt hn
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

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 420 →
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 420 < n →
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a351206_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 420
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a351206_R1_H2_R1_H2_R1
