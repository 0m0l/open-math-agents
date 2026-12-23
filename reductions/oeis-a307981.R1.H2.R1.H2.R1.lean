import OMAReductions.R_oeis_a307981_R1_H2_R1
import Mathlib

/-
Every n with 350 < n <= 370 is x^3 + 2*y^3 + 3*z^3 plus a tetrahedral number.
The leftover is every n > 370.
-/

namespace OMA.R_oeis_a307981_R1_H2_R1_H2_R1

private theorem exists_351 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 351 := by
  refine ⟨0, 4, 1, 10, by decide⟩
private theorem exists_352 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 352 := by
  refine ⟨1, 4, 1, 10, by decide⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 353 := by
  refine ⟨3, 2, 2, 11, by decide⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 354 := by
  refine ⟨5, 1, 4, 5, by decide⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 355 := by
  refine ⟨0, 3, 3, 10, by decide⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 356 := by
  refine ⟨1, 3, 3, 10, by decide⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 357 := by
  refine ⟨0, 0, 4, 9, by decide⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 358 := by
  refine ⟨0, 5, 2, 7, by decide⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 359 := by
  refine ⟨0, 1, 4, 9, by decide⟩
private theorem exists_360 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 360 := by
  refine ⟨1, 1, 4, 9, by decide⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 361 := by
  refine ⟨3, 5, 0, 7, by decide⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 362 := by
  refine ⟨3, 5, 3, 2, by decide⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 363 := by
  refine ⟨2, 3, 3, 10, by decide⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 364 := by
  refine ⟨0, 0, 0, 12, by decide⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 365 := by
  refine ⟨1, 0, 0, 12, by decide⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 366 := by
  refine ⟨0, 1, 0, 12, by decide⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 367 := by
  refine ⟨0, 0, 1, 12, by decide⟩
private theorem exists_368 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 368 := by
  refine ⟨1, 0, 1, 12, by decide⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 369 := by
  refine ⟨0, 1, 1, 12, by decide⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = 370 := by
  refine ⟨0, 5, 0, 8, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 350 < n) (hN : n ≤ 370) :
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = n := by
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
  ∀ n : ℕ, 350 < n → n ≤ 370 →
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = n

def H2 : Prop :=
  ∀ n : ℕ, 370 < n →
    ∃ x y z w : ℕ, x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3 + w * (w + 1) * (w + 2) / 6 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a307981_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 370
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a307981_R1_H2_R1_H2_R1
