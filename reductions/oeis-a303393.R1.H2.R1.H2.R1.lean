import OMAReductions.R_oeis_a303393_R1_H2_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a303393.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1

open OMA.S_oeis_a303393
private theorem exists_301 (_h5 : ¬ 5 ∣ 4 * 301 + 1) :
    ∃ i j m : ℕ, 301 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_302 (_h5 : ¬ 5 ∣ 4 * 302 + 1) :
    ∃ i j m : ℕ, 302 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 300, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨24, 25, by norm_num⟩
private theorem exists_303 (_h5 : ¬ 5 ∣ 4 * 303 + 1) :
    ∃ i j m : ℕ, 303 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 301, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 34, by norm_num⟩
private theorem exists_304 (_h5 : ¬ 5 ∣ 4 * 304 + 1) :
    ∃ i j m : ℕ, 304 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 298, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 32, by norm_num⟩
private theorem exists_305 (_h5 : ¬ 5 ∣ 4 * 305 + 1) :
    ∃ i j m : ℕ, 305 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 303, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 27, by norm_num⟩
private theorem exists_306 (_h5 : ¬ 5 ∣ 4 * 306 + 1) :
    ∃ i j m : ℕ, 306 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_307 (_h5 : ¬ 5 ∣ 4 * 307 + 1) :
    ∃ i j m : ℕ, 307 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 301, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 34, by norm_num⟩
private theorem exists_308 (_h5 : ¬ 5 ∣ 4 * 308 + 1) :
    ∃ i j m : ℕ, 308 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 306, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 35, by norm_num⟩
private theorem exists_309 (_h5 : ¬ 5 ∣ 4 * 309 + 1) :
    ∃ i j m : ℕ, 309 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 307, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 35, by norm_num⟩
private theorem exists_310 (_h5 : ¬ 5 ∣ 4 * 310 + 1) :
    ∃ i j m : ℕ, 310 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 308, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 33, by norm_num⟩
private theorem exists_311 (_h5 : ¬ 5 ∣ 4 * 311 + 1) :
    ∃ i j m : ℕ, 311 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_312 (_h5 : ¬ 5 ∣ 4 * 312 + 1) :
    ∃ i j m : ℕ, 312 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 310, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 35, by norm_num⟩
private theorem exists_313 (_h5 : ¬ 5 ∣ 4 * 313 + 1) :
    ∃ i j m : ℕ, 313 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 307, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 35, by norm_num⟩
private theorem exists_314 (_h5 : ¬ 5 ∣ 4 * 314 + 1) :
    ∃ i j m : ℕ, 314 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 312, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 32, by norm_num⟩
private theorem exists_315 (_h5 : ¬ 5 ∣ 4 * 315 + 1) :
    ∃ i j m : ℕ, 315 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 309, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 34, by norm_num⟩
private theorem exists_316 (_h5 : ¬ 5 ∣ 4 * 316 + 1) :
    ∃ i j m : ℕ, 316 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_317 (_h5 : ¬ 5 ∣ 4 * 317 + 1) :
    ∃ i j m : ℕ, 317 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 315, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 35, by norm_num⟩
private theorem exists_318 (_h5 : ¬ 5 ∣ 4 * 318 + 1) :
    ∃ i j m : ℕ, 318 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 312, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 32, by norm_num⟩
private theorem exists_319 (_h5 : ¬ 5 ∣ 4 * 319 + 1) :
    ∃ i j m : ℕ, 319 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 193, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 22, by norm_num⟩
private theorem exists_320 (_h5 : ¬ 5 ∣ 4 * 320 + 1) :
    ∃ i j m : ℕ, 320 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨1, 1, 310, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 35, by norm_num⟩
private theorem exists_321 (_h5 : ¬ 5 ∣ 4 * 321 + 1) :
    ∃ i j m : ℕ, 321 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_322 (_h5 : ¬ 5 ∣ 4 * 322 + 1) :
    ∃ i j m : ℕ, 322 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 196, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 28, by norm_num⟩
private theorem exists_323 (_h5 : ¬ 5 ∣ 4 * 323 + 1) :
    ∃ i j m : ℕ, 323 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 321, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 33, by norm_num⟩
private theorem exists_324 (_h5 : ¬ 5 ∣ 4 * 324 + 1) :
    ∃ i j m : ℕ, 324 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 322, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 35, by norm_num⟩
private theorem exists_325 (_h5 : ¬ 5 ∣ 4 * 325 + 1) :
    ∃ i j m : ℕ, 325 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 319, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 34, by norm_num⟩
private theorem exists_326 (_h5 : ¬ 5 ∣ 4 * 326 + 1) :
    ∃ i j m : ℕ, 326 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_327 (_h5 : ¬ 5 ∣ 4 * 327 + 1) :
    ∃ i j m : ℕ, 327 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 325, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 26, by norm_num⟩
private theorem exists_328 (_h5 : ¬ 5 ∣ 4 * 328 + 1) :
    ∃ i j m : ℕ, 328 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 326, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 36, by norm_num⟩
private theorem exists_329 (_h5 : ¬ 5 ∣ 4 * 329 + 1) :
    ∃ i j m : ℕ, 329 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 303, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 27, by norm_num⟩
private theorem exists_330 (_h5 : ¬ 5 ∣ 4 * 330 + 1) :
    ∃ i j m : ℕ, 330 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 328, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 32, by norm_num⟩
private theorem exists_331 (_h5 : ¬ 5 ∣ 4 * 331 + 1) :
    ∃ i j m : ℕ, 331 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_332 (_h5 : ¬ 5 ∣ 4 * 332 + 1) :
    ∃ i j m : ℕ, 332 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 330, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 36, by norm_num⟩
private theorem exists_333 (_h5 : ¬ 5 ∣ 4 * 333 + 1) :
    ∃ i j m : ℕ, 333 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 331, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 35, by norm_num⟩
private theorem exists_334 (_h5 : ¬ 5 ∣ 4 * 334 + 1) :
    ∃ i j m : ℕ, 334 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 328, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 32, by norm_num⟩
private theorem exists_335 (_h5 : ¬ 5 ∣ 4 * 335 + 1) :
    ∃ i j m : ℕ, 335 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 309, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 34, by norm_num⟩
private theorem exists_336 (_h5 : ¬ 5 ∣ 4 * 336 + 1) :
    ∃ i j m : ℕ, 336 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_337 (_h5 : ¬ 5 ∣ 4 * 337 + 1) :
    ∃ i j m : ℕ, 337 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 335, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 30, by norm_num⟩
private theorem exists_338 (_h5 : ¬ 5 ∣ 4 * 338 + 1) :
    ∃ i j m : ℕ, 338 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 336, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 36, by norm_num⟩
private theorem exists_339 (_h5 : ¬ 5 ∣ 4 * 339 + 1) :
    ∃ i j m : ℕ, 339 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 213, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 23, by norm_num⟩
private theorem exists_340 (_h5 : ¬ 5 ∣ 4 * 340 + 1) :
    ∃ i j m : ℕ, 340 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 214, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 29, by norm_num⟩
private theorem exists_341 (_h5 : ¬ 5 ∣ 4 * 341 + 1) :
    ∃ i j m : ℕ, 341 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_342 (_h5 : ¬ 5 ∣ 4 * 342 + 1) :
    ∃ i j m : ℕ, 342 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 340, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 31, by norm_num⟩
private theorem exists_343 (_h5 : ¬ 5 ∣ 4 * 343 + 1) :
    ∃ i j m : ℕ, 343 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨1, 3, 213, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 23, by norm_num⟩
private theorem exists_344 (_h5 : ¬ 5 ∣ 4 * 344 + 1) :
    ∃ i j m : ℕ, 344 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 342, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 37, by norm_num⟩
private theorem exists_345 (_h5 : ¬ 5 ∣ 4 * 345 + 1) :
    ∃ i j m : ℕ, 345 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 343, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 37, by norm_num⟩
private theorem exists_346 (_h5 : ¬ 5 ∣ 4 * 346 + 1) :
    ∃ i j m : ℕ, 346 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_347 (_h5 : ¬ 5 ∣ 4 * 347 + 1) :
    ∃ i j m : ℕ, 347 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 345, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 34, by norm_num⟩
private theorem exists_348 (_h5 : ¬ 5 ∣ 4 * 348 + 1) :
    ∃ i j m : ℕ, 348 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 346, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 37, by norm_num⟩
private theorem exists_349 (_h5 : ¬ 5 ∣ 4 * 349 + 1) :
    ∃ i j m : ℕ, 349 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 343, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 37, by norm_num⟩
private theorem exists_350 (_h5 : ¬ 5 ∣ 4 * 350 + 1) :
    ∃ i j m : ℕ, 350 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 344, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 36, by norm_num⟩
private theorem exists_351 (_h5 : ¬ 5 ∣ 4 * 351 + 1) :
    ∃ i j m : ℕ, 351 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_352 (_h5 : ¬ 5 ∣ 4 * 352 + 1) :
    ∃ i j m : ℕ, 352 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 346, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 37, by norm_num⟩
private theorem exists_353 (_h5 : ¬ 5 ∣ 4 * 353 + 1) :
    ∃ i j m : ℕ, 353 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 351, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 37, by norm_num⟩
private theorem exists_354 (_h5 : ¬ 5 ∣ 4 * 354 + 1) :
    ∃ i j m : ℕ, 354 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 352, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 28, by norm_num⟩
private theorem exists_355 (_h5 : ¬ 5 ∣ 4 * 355 + 1) :
    ∃ i j m : ℕ, 355 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 353, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 33, by norm_num⟩
private theorem exists_356 (_h5 : ¬ 5 ∣ 4 * 356 + 1) :
    ∃ i j m : ℕ, 356 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_357 (_h5 : ¬ 5 ∣ 4 * 357 + 1) :
    ∃ i j m : ℕ, 357 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 355, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 35, by norm_num⟩
private theorem exists_358 (_h5 : ¬ 5 ∣ 4 * 358 + 1) :
    ∃ i j m : ℕ, 358 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 352, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 28, by norm_num⟩
private theorem exists_359 (_h5 : ¬ 5 ∣ 4 * 359 + 1) :
    ∃ i j m : ℕ, 359 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 357, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 30, by norm_num⟩
private theorem exists_360 (_h5 : ¬ 5 ∣ 4 * 360 + 1) :
    ∃ i j m : ℕ, 360 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 358, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 37, by norm_num⟩
private theorem exists_361 (_h5 : ¬ 5 ∣ 4 * 361 + 1) :
    ∃ i j m : ℕ, 361 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_362 (_h5 : ¬ 5 ∣ 4 * 362 + 1) :
    ∃ i j m : ℕ, 362 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 336, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 36, by norm_num⟩
private theorem exists_363 (_h5 : ¬ 5 ∣ 4 * 363 + 1) :
    ∃ i j m : ℕ, 363 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 361, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 38, by norm_num⟩
private theorem exists_364 (_h5 : ¬ 5 ∣ 4 * 364 + 1) :
    ∃ i j m : ℕ, 364 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 358, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 37, by norm_num⟩
private theorem exists_365 (_h5 : ¬ 5 ∣ 4 * 365 + 1) :
    ∃ i j m : ℕ, 365 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 363, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 38, by norm_num⟩
private theorem exists_366 (_h5 : ¬ 5 ∣ 4 * 366 + 1) :
    ∃ i j m : ℕ, 366 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_367 (_h5 : ¬ 5 ∣ 4 * 367 + 1) :
    ∃ i j m : ℕ, 367 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 361, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 38, by norm_num⟩
private theorem exists_368 (_h5 : ¬ 5 ∣ 4 * 368 + 1) :
    ∃ i j m : ℕ, 368 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 366, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 36, by norm_num⟩
private theorem exists_369 (_h5 : ¬ 5 ∣ 4 * 369 + 1) :
    ∃ i j m : ℕ, 369 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 367, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 38, by norm_num⟩
private theorem exists_370 (_h5 : ¬ 5 ∣ 4 * 370 + 1) :
    ∃ i j m : ℕ, 370 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 344, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 36, by norm_num⟩
private theorem exists_371 (_h5 : ¬ 5 ∣ 4 * 371 + 1) :
    ∃ i j m : ℕ, 371 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_372 (_h5 : ¬ 5 ∣ 4 * 372 + 1) :
    ∃ i j m : ℕ, 372 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 370, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 35, by norm_num⟩
private theorem exists_373 (_h5 : ¬ 5 ∣ 4 * 373 + 1) :
    ∃ i j m : ℕ, 373 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 367, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 38, by norm_num⟩
private theorem exists_374 (_h5 : ¬ 5 ∣ 4 * 374 + 1) :
    ∃ i j m : ℕ, 374 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 372, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 33, by norm_num⟩
private theorem exists_375 (_h5 : ¬ 5 ∣ 4 * 375 + 1) :
    ∃ i j m : ℕ, 375 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 373, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 38, by norm_num⟩
private theorem exists_376 (_h5 : ¬ 5 ∣ 4 * 376 + 1) :
    ∃ i j m : ℕ, 376 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_377 (_h5 : ¬ 5 ∣ 4 * 377 + 1) :
    ∃ i j m : ℕ, 377 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 351, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 37, by norm_num⟩
private theorem exists_378 (_h5 : ¬ 5 ∣ 4 * 378 + 1) :
    ∃ i j m : ℕ, 378 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 372, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 33, by norm_num⟩
private theorem exists_379 (_h5 : ¬ 5 ∣ 4 * 379 + 1) :
    ∃ i j m : ℕ, 379 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 373, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 38, by norm_num⟩
private theorem exists_380 (_h5 : ¬ 5 ∣ 4 * 380 + 1) :
    ∃ i j m : ℕ, 380 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 378, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 37, by norm_num⟩
private theorem exists_381 (_h5 : ¬ 5 ∣ 4 * 381 + 1) :
    ∃ i j m : ℕ, 381 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_382 (_h5 : ¬ 5 ∣ 4 * 382 + 1) :
    ∃ i j m : ℕ, 382 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 380, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 39, by norm_num⟩
private theorem exists_383 (_h5 : ¬ 5 ∣ 4 * 383 + 1) :
    ∃ i j m : ℕ, 383 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 381, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 39, by norm_num⟩
private theorem exists_384 (_h5 : ¬ 5 ∣ 4 * 384 + 1) :
    ∃ i j m : ℕ, 384 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 378, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 37, by norm_num⟩
private theorem exists_385 (_h5 : ¬ 5 ∣ 4 * 385 + 1) :
    ∃ i j m : ℕ, 385 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 379, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 34, by norm_num⟩
private theorem exists_386 (_h5 : ¬ 5 ∣ 4 * 386 + 1) :
    ∃ i j m : ℕ, 386 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_387 (_h5 : ¬ 5 ∣ 4 * 387 + 1) :
    ∃ i j m : ℕ, 387 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 381, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 39, by norm_num⟩
private theorem exists_388 (_h5 : ¬ 5 ∣ 4 * 388 + 1) :
    ∃ i j m : ℕ, 388 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 262, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 32, by norm_num⟩
private theorem exists_389 (_h5 : ¬ 5 ∣ 4 * 389 + 1) :
    ∃ i j m : ℕ, 389 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 387, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 35, by norm_num⟩
private theorem exists_390 (_h5 : ¬ 5 ∣ 4 * 390 + 1) :
    ∃ i j m : ℕ, 390 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 388, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 32, by norm_num⟩
private theorem exists_391 (_h5 : ¬ 5 ∣ 4 * 391 + 1) :
    ∃ i j m : ℕ, 391 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_392 (_h5 : ¬ 5 ∣ 4 * 392 + 1) :
    ∃ i j m : ℕ, 392 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 366, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 36, by norm_num⟩
private theorem exists_393 (_h5 : ¬ 5 ∣ 4 * 393 + 1) :
    ∃ i j m : ℕ, 393 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 391, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 38, by norm_num⟩
private theorem exists_394 (_h5 : ¬ 5 ∣ 4 * 394 + 1) :
    ∃ i j m : ℕ, 394 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 388, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 32, by norm_num⟩
private theorem exists_395 (_h5 : ¬ 5 ∣ 4 * 395 + 1) :
    ∃ i j m : ℕ, 395 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 393, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 33, by norm_num⟩
private theorem exists_396 (_h5 : ¬ 5 ∣ 4 * 396 + 1) :
    ∃ i j m : ℕ, 396 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_397 (_h5 : ¬ 5 ∣ 4 * 397 + 1) :
    ∃ i j m : ℕ, 397 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 391, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 38, by norm_num⟩
private theorem exists_398 (_h5 : ¬ 5 ∣ 4 * 398 + 1) :
    ∃ i j m : ℕ, 398 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 396, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 39, by norm_num⟩
private theorem exists_399 (_h5 : ¬ 5 ∣ 4 * 399 + 1) :
    ∃ i j m : ℕ, 399 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 393, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 33, by norm_num⟩
private theorem exists_400 (_h5 : ¬ 5 ∣ 4 * 400 + 1) :
    ∃ i j m : ℕ, 400 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 274, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 29, by norm_num⟩
private theorem exists_401 (_h5 : ¬ 5 ∣ 4 * 401 + 1) :
    ∃ i j m : ℕ, 401 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_402 (_h5 : ¬ 5 ∣ 4 * 402 + 1) :
    ∃ i j m : ℕ, 402 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 400, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 40, by norm_num⟩
private theorem exists_403 (_h5 : ¬ 5 ∣ 4 * 403 + 1) :
    ∃ i j m : ℕ, 403 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 277, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 25, by norm_num⟩
private theorem exists_404 (_h5 : ¬ 5 ∣ 4 * 404 + 1) :
    ∃ i j m : ℕ, 404 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 402, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 40, by norm_num⟩
private theorem exists_405 (_h5 : ¬ 5 ∣ 4 * 405 + 1) :
    ∃ i j m : ℕ, 405 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 403, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 38, by norm_num⟩
private theorem exists_406 (_h5 : ¬ 5 ∣ 4 * 406 + 1) :
    ∃ i j m : ℕ, 406 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_407 (_h5 : ¬ 5 ∣ 4 * 407 + 1) :
    ∃ i j m : ℕ, 407 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 405, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 39, by norm_num⟩
private theorem exists_408 (_h5 : ¬ 5 ∣ 4 * 408 + 1) :
    ∃ i j m : ℕ, 408 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 406, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 40, by norm_num⟩
private theorem exists_409 (_h5 : ¬ 5 ∣ 4 * 409 + 1) :
    ∃ i j m : ℕ, 409 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 407, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 30, by norm_num⟩
private theorem exists_410 (_h5 : ¬ 5 ∣ 4 * 410 + 1) :
    ∃ i j m : ℕ, 410 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 384, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 39, by norm_num⟩
private theorem exists_411 (_h5 : ¬ 5 ∣ 4 * 411 + 1) :
    ∃ i j m : ℕ, 411 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_412 (_h5 : ¬ 5 ∣ 4 * 412 + 1) :
    ∃ i j m : ℕ, 412 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 406, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 40, by norm_num⟩
private theorem exists_413 (_h5 : ¬ 5 ∣ 4 * 413 + 1) :
    ∃ i j m : ℕ, 413 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 407, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 30, by norm_num⟩
private theorem exists_414 (_h5 : ¬ 5 ∣ 4 * 414 + 1) :
    ∃ i j m : ℕ, 414 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 412, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 40, by norm_num⟩
private theorem exists_415 (_h5 : ¬ 5 ∣ 4 * 415 + 1) :
    ∃ i j m : ℕ, 415 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 409, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨26, 31, by norm_num⟩
private theorem exists_416 (_h5 : ¬ 5 ∣ 4 * 416 + 1) :
    ∃ i j m : ℕ, 416 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_417 (_h5 : ¬ 5 ∣ 4 * 417 + 1) :
    ∃ i j m : ℕ, 417 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 391, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 38, by norm_num⟩
private theorem exists_418 (_h5 : ¬ 5 ∣ 4 * 418 + 1) :
    ∃ i j m : ℕ, 418 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 416, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 39, by norm_num⟩
private theorem exists_419 (_h5 : ¬ 5 ∣ 4 * 419 + 1) :
    ∃ i j m : ℕ, 419 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 417, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 38, by norm_num⟩
private theorem exists_420 (_h5 : ¬ 5 ∣ 4 * 420 + 1) :
    ∃ i j m : ℕ, 420 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 414, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 36, by norm_num⟩
private theorem exists_421 (_h5 : ¬ 5 ∣ 4 * 421 + 1) :
    ∃ i j m : ℕ, 421 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_422 (_h5 : ¬ 5 ∣ 4 * 422 + 1) :
    ∃ i j m : ℕ, 422 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 420, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 41, by norm_num⟩
private theorem exists_423 (_h5 : ¬ 5 ∣ 4 * 423 + 1) :
    ∃ i j m : ℕ, 423 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 421, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 41, by norm_num⟩
private theorem exists_424 (_h5 : ¬ 5 ∣ 4 * 424 + 1) :
    ∃ i j m : ℕ, 424 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 298, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 32, by norm_num⟩
private theorem exists_425 (_h5 : ¬ 5 ∣ 4 * 425 + 1) :
    ∃ i j m : ℕ, 425 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 423, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 37, by norm_num⟩
private theorem exists_426 (_h5 : ¬ 5 ∣ 4 * 426 + 1) :
    ∃ i j m : ℕ, 426 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_427 (_h5 : ¬ 5 ∣ 4 * 427 + 1) :
    ∃ i j m : ℕ, 427 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 421, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 41, by norm_num⟩
private theorem exists_428 (_h5 : ¬ 5 ∣ 4 * 428 + 1) :
    ∃ i j m : ℕ, 428 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 2, 402, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 40, by norm_num⟩
private theorem exists_429 (_h5 : ¬ 5 ∣ 4 * 429 + 1) :
    ∃ i j m : ℕ, 429 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 427, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 35, by norm_num⟩
private theorem exists_430 (_h5 : ¬ 5 ∣ 4 * 430 + 1) :
    ∃ i j m : ℕ, 430 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 424, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 41, by norm_num⟩
private theorem exists_431 (_h5 : ¬ 5 ∣ 4 * 431 + 1) :
    ∃ i j m : ℕ, 431 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_432 (_h5 : ¬ 5 ∣ 4 * 432 + 1) :
    ∃ i j m : ℕ, 432 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 430, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 40, by norm_num⟩
private theorem exists_433 (_h5 : ¬ 5 ∣ 4 * 433 + 1) :
    ∃ i j m : ℕ, 433 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 427, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 35, by norm_num⟩
private theorem exists_434 (_h5 : ¬ 5 ∣ 4 * 434 + 1) :
    ∃ i j m : ℕ, 434 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 3, 308, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 33, by norm_num⟩
private theorem exists_435 (_h5 : ¬ 5 ∣ 4 * 435 + 1) :
    ∃ i j m : ℕ, 435 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 433, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 38, by norm_num⟩
private theorem exists_436 (_h5 : ¬ 5 ∣ 4 * 436 + 1) :
    ∃ i j m : ℕ, 436 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_437 (_h5 : ¬ 5 ∣ 4 * 437 + 1) :
    ∃ i j m : ℕ, 437 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 435, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 30, by norm_num⟩
private theorem exists_438 (_h5 : ¬ 5 ∣ 4 * 438 + 1) :
    ∃ i j m : ℕ, 438 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 436, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 41, by norm_num⟩
private theorem exists_439 (_h5 : ¬ 5 ∣ 4 * 439 + 1) :
    ∃ i j m : ℕ, 439 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 433, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 38, by norm_num⟩
private theorem exists_440 (_h5 : ¬ 5 ∣ 4 * 440 + 1) :
    ∃ i j m : ℕ, 440 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 438, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 32, by norm_num⟩
private theorem exists_441 (_h5 : ¬ 5 ∣ 4 * 441 + 1) :
    ∃ i j m : ℕ, 441 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_442 (_h5 : ¬ 5 ∣ 4 * 442 + 1) :
    ∃ i j m : ℕ, 442 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 436, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 41, by norm_num⟩
private theorem exists_443 (_h5 : ¬ 5 ∣ 4 * 443 + 1) :
    ∃ i j m : ℕ, 443 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 441, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 42, by norm_num⟩
private theorem exists_444 (_h5 : ¬ 5 ∣ 4 * 444 + 1) :
    ∃ i j m : ℕ, 444 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 442, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 40, by norm_num⟩
private theorem exists_445 (_h5 : ¬ 5 ∣ 4 * 445 + 1) :
    ∃ i j m : ℕ, 445 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 443, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 42, by norm_num⟩
private theorem exists_446 (_h5 : ¬ 5 ∣ 4 * 446 + 1) :
    ∃ i j m : ℕ, 446 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_447 (_h5 : ¬ 5 ∣ 4 * 447 + 1) :
    ∃ i j m : ℕ, 447 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 445, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 41, by norm_num⟩
private theorem exists_448 (_h5 : ¬ 5 ∣ 4 * 448 + 1) :
    ∃ i j m : ℕ, 448 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 442, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 40, by norm_num⟩
private theorem exists_449 (_h5 : ¬ 5 ∣ 4 * 449 + 1) :
    ∃ i j m : ℕ, 449 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 0, 447, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 42, by norm_num⟩
private theorem exists_450 (_h5 : ¬ 5 ∣ 4 * 450 + 1) :
    ∃ i j m : ℕ, 450 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  refine ⟨0, 1, 444, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 39, by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_301 _h5
  · exact exists_302 _h5
  · exact exists_303 _h5
  · exact exists_304 _h5
  · exact exists_305 _h5
  · exact exists_306 _h5
  · exact exists_307 _h5
  · exact exists_308 _h5
  · exact exists_309 _h5
  · exact exists_310 _h5
  · exact exists_311 _h5
  · exact exists_312 _h5
  · exact exists_313 _h5
  · exact exists_314 _h5
  · exact exists_315 _h5
  · exact exists_316 _h5
  · exact exists_317 _h5
  · exact exists_318 _h5
  · exact exists_319 _h5
  · exact exists_320 _h5
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_321 _h5
  · exact exists_322 _h5
  · exact exists_323 _h5
  · exact exists_324 _h5
  · exact exists_325 _h5
  · exact exists_326 _h5
  · exact exists_327 _h5
  · exact exists_328 _h5
  · exact exists_329 _h5
  · exact exists_330 _h5
  · exact exists_331 _h5
  · exact exists_332 _h5
  · exact exists_333 _h5
  · exact exists_334 _h5
  · exact exists_335 _h5
  · exact exists_336 _h5
  · exact exists_337 _h5
  · exact exists_338 _h5
  · exact exists_339 _h5
  · exact exists_340 _h5
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_341 _h5
  · exact exists_342 _h5
  · exact exists_343 _h5
  · exact exists_344 _h5
  · exact exists_345 _h5
  · exact exists_346 _h5
  · exact exists_347 _h5
  · exact exists_348 _h5
  · exact exists_349 _h5
  · exact exists_350 _h5
  · exact exists_351 _h5
  · exact exists_352 _h5
  · exact exists_353 _h5
  · exact exists_354 _h5
  · exact exists_355 _h5
  · exact exists_356 _h5
  · exact exists_357 _h5
  · exact exists_358 _h5
  · exact exists_359 _h5
  · exact exists_360 _h5
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_361 _h5
  · exact exists_362 _h5
  · exact exists_363 _h5
  · exact exists_364 _h5
  · exact exists_365 _h5
  · exact exists_366 _h5
  · exact exists_367 _h5
  · exact exists_368 _h5
  · exact exists_369 _h5
  · exact exists_370 _h5
  · exact exists_371 _h5
  · exact exists_372 _h5
  · exact exists_373 _h5
  · exact exists_374 _h5
  · exact exists_375 _h5
  · exact exists_376 _h5
  · exact exists_377 _h5
  · exact exists_378 _h5
  · exact exists_379 _h5
  · exact exists_380 _h5
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_381 _h5
  · exact exists_382 _h5
  · exact exists_383 _h5
  · exact exists_384 _h5
  · exact exists_385 _h5
  · exact exists_386 _h5
  · exact exists_387 _h5
  · exact exists_388 _h5
  · exact exists_389 _h5
  · exact exists_390 _h5
  · exact exists_391 _h5
  · exact exists_392 _h5
  · exact exists_393 _h5
  · exact exists_394 _h5
  · exact exists_395 _h5
  · exact exists_396 _h5
  · exact exists_397 _h5
  · exact exists_398 _h5
  · exact exists_399 _h5
  · exact exists_400 _h5
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_401 _h5
  · exact exists_402 _h5
  · exact exists_403 _h5
  · exact exists_404 _h5
  · exact exists_405 _h5
  · exact exists_406 _h5
  · exact exists_407 _h5
  · exact exists_408 _h5
  · exact exists_409 _h5
  · exact exists_410 _h5
  · exact exists_411 _h5
  · exact exists_412 _h5
  · exact exists_413 _h5
  · exact exists_414 _h5
  · exact exists_415 _h5
  · exact exists_416 _h5
  · exact exists_417 _h5
  · exact exists_418 _h5
  · exact exists_419 _h5
  · exact exists_420 _h5
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_421 _h5
  · exact exists_422 _h5
  · exact exists_423 _h5
  · exact exists_424 _h5
  · exact exists_425 _h5
  · exact exists_426 _h5
  · exact exists_427 _h5
  · exact exists_428 _h5
  · exact exists_429 _h5
  · exact exists_430 _h5
  · exact exists_431 _h5
  · exact exists_432 _h5
  · exact exists_433 _h5
  · exact exists_434 _h5
  · exact exists_435 _h5
  · exact exists_436 _h5
  · exact exists_437 _h5
  · exact exists_438 _h5
  · exact exists_439 _h5
  · exact exists_440 _h5
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  interval_cases n
  · exact exists_441 _h5
  · exact exists_442 _h5
  · exact exists_443 _h5
  · exact exists_444 _h5
  · exact exists_445 _h5
  · exact exists_446 _h5
  · exact exists_447 _h5
  · exact exists_448 _h5
  · exact exists_449 _h5
  · exact exists_450 _h5

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (_h5 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) _h5
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) _h5
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) _h5
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) _h5
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) _h5
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) _h5
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) _h5
  exact exists_block_441_450 n h441 hN _h5

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → ¬ 5 ∣ 4 * n + 1 →
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ¬ 5 ∣ 4 * n + 1 →
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hn hN _h5
  exact exists_of_range n hn hN _h5

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1.H2 := by
  intro h1 h2 n hn _h5
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h _h5
  · exact h1 n hn h _h5

end OMA.R_oeis_a303393_R1_H2_R1_H2_R1
