import OMAReductions.R_oeis_a309121_R1_H2_R1
import Mathlib

/-
Every j with 350 < j <= 370 has a prime p with (j^2 + 3*j - 2)/2 <= p <= j*(j + 5)/2.
The leftover is every j > 370.
-/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1

private theorem exists_351 :
    ∃ p : ℕ, Nat.Prime p ∧ (351 ^ 2 + 3 * 351 - 2) / 2 ≤ p ∧ p ≤ 351 * (351 + 5) / 2 :=
  ⟨62129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ p : ℕ, Nat.Prime p ∧ (352 ^ 2 + 3 * 352 - 2) / 2 ≤ p ∧ p ≤ 352 * (352 + 5) / 2 :=
  ⟨62483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ p : ℕ, Nat.Prime p ∧ (353 ^ 2 + 3 * 353 - 2) / 2 ≤ p ∧ p ≤ 353 * (353 + 5) / 2 :=
  ⟨62851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ p : ℕ, Nat.Prime p ∧ (354 ^ 2 + 3 * 354 - 2) / 2 ≤ p ∧ p ≤ 354 * (354 + 5) / 2 :=
  ⟨63197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ p : ℕ, Nat.Prime p ∧ (355 ^ 2 + 3 * 355 - 2) / 2 ≤ p ∧ p ≤ 355 * (355 + 5) / 2 :=
  ⟨63559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ p : ℕ, Nat.Prime p ∧ (356 ^ 2 + 3 * 356 - 2) / 2 ≤ p ∧ p ≤ 356 * (356 + 5) / 2 :=
  ⟨63901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ p : ℕ, Nat.Prime p ∧ (357 ^ 2 + 3 * 357 - 2) / 2 ≤ p ∧ p ≤ 357 * (357 + 5) / 2 :=
  ⟨64271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ p : ℕ, Nat.Prime p ∧ (358 ^ 2 + 3 * 358 - 2) / 2 ≤ p ∧ p ≤ 358 * (358 + 5) / 2 :=
  ⟨64621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ p : ℕ, Nat.Prime p ∧ (359 ^ 2 + 3 * 359 - 2) / 2 ≤ p ∧ p ≤ 359 * (359 + 5) / 2 :=
  ⟨64997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ p : ℕ, Nat.Prime p ∧ (360 ^ 2 + 3 * 360 - 2) / 2 ≤ p ∧ p ≤ 360 * (360 + 5) / 2 :=
  ⟨65353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ p : ℕ, Nat.Prime p ∧ (361 ^ 2 + 3 * 361 - 2) / 2 ≤ p ∧ p ≤ 361 * (361 + 5) / 2 :=
  ⟨65701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ p : ℕ, Nat.Prime p ∧ (362 ^ 2 + 3 * 362 - 2) / 2 ≤ p ∧ p ≤ 362 * (362 + 5) / 2 :=
  ⟨66067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ p : ℕ, Nat.Prime p ∧ (363 ^ 2 + 3 * 363 - 2) / 2 ≤ p ∧ p ≤ 363 * (363 + 5) / 2 :=
  ⟨66431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ p : ℕ, Nat.Prime p ∧ (364 ^ 2 + 3 * 364 - 2) / 2 ≤ p ∧ p ≤ 364 * (364 + 5) / 2 :=
  ⟨66797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ p : ℕ, Nat.Prime p ∧ (365 ^ 2 + 3 * 365 - 2) / 2 ≤ p ∧ p ≤ 365 * (365 + 5) / 2 :=
  ⟨67169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ p : ℕ, Nat.Prime p ∧ (366 ^ 2 + 3 * 366 - 2) / 2 ≤ p ∧ p ≤ 366 * (366 + 5) / 2 :=
  ⟨67531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ p : ℕ, Nat.Prime p ∧ (367 ^ 2 + 3 * 367 - 2) / 2 ≤ p ∧ p ≤ 367 * (367 + 5) / 2 :=
  ⟨67901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ p : ℕ, Nat.Prime p ∧ (368 ^ 2 + 3 * 368 - 2) / 2 ≤ p ∧ p ≤ 368 * (368 + 5) / 2 :=
  ⟨68279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ p : ℕ, Nat.Prime p ∧ (369 ^ 2 + 3 * 369 - 2) / 2 ≤ p ∧ p ≤ 369 * (369 + 5) / 2 :=
  ⟨68633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ p : ℕ, Nat.Prime p ∧ (370 ^ 2 + 3 * 370 - 2) / 2 ≤ p ∧ p ≤ 370 * (370 + 5) / 2 :=
  ⟨69011, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (j : ℕ) (hn : 350 < j) (hN : j ≤ 370) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  have h0 : 351 ≤ j := Nat.succ_le_of_lt hn
  interval_cases j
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
  ∀ j : ℕ, 350 < j → j ≤ 370 →
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop :=
  ∀ j : ℕ, 370 < j →
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hn hN
  exact exists_of_range j hn hN

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1.H2 := by
  intro h1 h2 j hgt
  by_cases hle : j ≤ 370
  · exact h1 j hgt hle
  · exact h2 j (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1
