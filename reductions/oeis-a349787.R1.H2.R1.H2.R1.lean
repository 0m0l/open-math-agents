import OMAReductions.R_oeis_a349787_R1_H2_R1
import Mathlib

/-
Every n with 400 < n <= 420 is an explicit sum x^2 + y^k + 2^a + 2^b
with y <= x, b <= a and k in {2, 3}. The leftover is the same claim for every n > 420.
-/

namespace OMA.R_oeis_a349787_R1_H2_R1_H2_R1

private theorem exists_401 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 401 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 2, 8, 7, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_402 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 402 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 3, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_403 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 403 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨9, 4, 8, 1, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_404 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 404 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 2, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_405 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 405 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨7, 6, 8, 6, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_406 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 406 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 5, 7, 7, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_407 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 407 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 5, 8, 0, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_408 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 408 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 2, 8, 7, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_409 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 409 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 3, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_410 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 410 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 1, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_411 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 411 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 3, 8, 6, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_412 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 412 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 6, 7, 5, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_413 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 413 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 2, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_414 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 414 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 5, 8, 3, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_415 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 415 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨8, 7, 2, 2, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_416 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 416 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨4, 4, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_417 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 417 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 2, 8, 7, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_418 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 418 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨5, 3, 8, 7, 2, by decide, by decide, Or.inl rfl, by decide⟩
private theorem exists_419 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 419 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨6, 5, 8, 1, 3, by decide, by decide, Or.inr rfl, by decide⟩
private theorem exists_420 :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ 420 = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b :=
  ⟨3, 3, 8, 7, 3, by decide, by decide, Or.inr rfl, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 420) :
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b := by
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
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b

def H2 : Prop :=
  ∀ n : ℕ, 420 < n →
    ∃ x y a b k : ℕ, y ≤ x ∧ b ≤ a ∧ (k = 2 ∨ k = 3) ∧ n = x ^ 2 + y ^ k + 2 ^ a + 2 ^ b

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a349787_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 420
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a349787_R1_H2_R1_H2_R1
