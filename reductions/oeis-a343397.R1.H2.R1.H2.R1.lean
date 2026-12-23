import OMAReductions.R_oeis_a343397_R1_H2_R1
import Mathlib

/-
Every n with 350 < n <= 370 is 2^x + y^2/3 + z^2/4 for positive x, y, z.
The leftover is every n > 370.
-/

namespace OMA.R_oeis_a343397_R1_H2_R1_H2_R1

private theorem exists_351 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 351 := by
  refine ⟨1, 30, 14, by decide, by decide, by decide, by decide⟩
private theorem exists_352 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 352 := by
  refine ⟨1, 5, 37, by decide, by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 353 := by
  refine ⟨1, 9, 36, by decide, by decide, by decide, by decide⟩
private theorem exists_354 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 354 := by
  refine ⟨1, 17, 32, by decide, by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 355 := by
  refine ⟨1, 27, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_356 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 356 := by
  refine ⟨1, 6, 37, by decide, by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 357 := by
  refine ⟨2, 27, 21, by decide, by decide, by decide, by decide⟩
private theorem exists_358 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 358 := by
  refine ⟨1, 30, 15, by decide, by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 359 := by
  refine ⟨1, 10, 36, by decide, by decide, by decide, by decide⟩
private theorem exists_360 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 360 := by
  refine ⟨1, 7, 37, by decide, by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 361 := by
  refine ⟨2, 10, 36, by decide, by decide, by decide, by decide⟩
private theorem exists_362 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 362 := by
  refine ⟨1, 19, 31, by decide, by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 363 := by
  refine ⟨1, 1, 38, by decide, by decide, by decide, by decide⟩
private theorem exists_364 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 364 := by
  refine ⟨1, 2, 38, by decide, by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 365 := by
  refine ⟨1, 8, 37, by decide, by decide, by decide, by decide⟩
private theorem exists_366 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 366 := by
  refine ⟨1, 3, 38, by decide, by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 367 := by
  refine ⟨1, 33, 3, by decide, by decide, by decide, by decide⟩
private theorem exists_368 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 368 := by
  refine ⟨1, 4, 38, by decide, by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 369 := by
  refine ⟨1, 33, 4, by decide, by decide, by decide, by decide⟩
private theorem exists_370 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = 370 := by
  refine ⟨1, 17, 33, by decide, by decide, by decide, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 350 < n) (hN : n ≤ 370) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = n := by
  have h0 : 351 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370

def H1 : Prop :=
  ∀ n : ℕ, 350 < n → n ≤ 370 → 1 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = n

def H2 : Prop :=
  ∀ n : ℕ, 370 < n → 1 < n →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 = n

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a343397_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h1n
  by_cases hle : n ≤ 370
  · exact h1 n hgt hle h1n
  · exact h2 n (Nat.lt_of_not_ge hle) h1n

end OMA.R_oeis_a343397_R1_H2_R1_H2_R1
