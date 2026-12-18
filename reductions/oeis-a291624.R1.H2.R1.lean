import OMAReductions.R_oeis_a291624_R1
import Mathlib

/-
  Every n with 300 < n ≤ 400, 1 < n and not divisible by 4 is a sum of four squares
  x^2+y^2+z^2+w^2 such that p = x+2y+5z, p-2 and p+4 are all prime. The leftover is
  the same claim for every n > 400.
-/

namespace OMA.R_oeis_a291624_R1_H2_R1

private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num

private theorem exists_301 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨10, 2, 1, 14, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 2, 3, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 1, 3, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 14, 3, 10, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 1, 17, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 9, 0, 15, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨6, 4, 1, 16, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 4, 2, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 3, 2, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨4, 12, 3, 12, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨4, 0, 3, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨4, 7, 5, 15, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨8, 10, 3, 12, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 3, 7, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 15, 2, 9, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 7, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 1, 8, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 5, 0, 17, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 16, 2, 8, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 1, 1, 18, by decide, prime_7, prime_5, prime_11⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨6, 1, 1, 17, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 6, 6, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 1, 2, 18, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 9, 5, 15, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 18, 1, 2, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 3, 0, 18, by decide, prime_7, prime_5, prime_11⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨6, 11, 3, 13, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 2, 3, 18, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 9, 0, 16, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 7, 1, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 1, 18, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 16, 2, 9, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨7, 1, 2, 17, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 4, 2, 18, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 3, 2, 18, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨5, 9, 4, 15, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 14, 3, 12, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 10, 4, 15, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 3, 7, 17, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨6, 6, 5, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 7, 17, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 1, 8, 17, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 8, 17, 0, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 8, 17, 1, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 5, 6, 17, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 6, 0, 18, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 9, 5, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 1, 1, 19, by decide, prime_7, prime_5, prime_11⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 6, 18, 2, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 19, 1, 2, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 1, 2, 19, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨3, 10, 16, 2, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 9, 17, 0, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 9, 17, 1, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 8, 17, 4, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 2, 3, 19, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 1, 3, 19, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 19, 0, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 1, 19, by decide, prime_13, prime_11, prime_17⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 9, 17, 3, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 19, 2, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 4, 2, 19, by decide, prime_19, prime_17, prime_23⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 3, 19, 3, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨4, 2, 19, 2, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 19, 3, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 19, 1, 5, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 7, 18, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 1, 8, 18, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨6, 11, 3, 15, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 4, 19, 4, by decide, prime_103, prime_101, prime_107⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 11, 4, 16, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 9, 5, 17, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨1, 6, 6, 18, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨0, 19, 1, 6, by decide, prime_43, prime_41, prime_47⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧
      Nat.Prime (x + 2 * y + 5 * z + 4) := by
  refine ⟨2, 3, 19, 5, by decide, prime_103, prime_101, prime_107⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hn1 : 1 < n) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact (h4 (by decide)).elim
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact (h4 (by decide)).elim
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact (h4 (by decide)).elim
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact (h4 (by decide)).elim
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact (h4 (by decide)).elim
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hn1 : 1 < n) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact (h4 (by decide)).elim
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact (h4 (by decide)).elim
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact (h4 (by decide)).elim
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact (h4 (by decide)).elim
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact (h4 (by decide)).elim
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hn1 : 1 < n) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact (h4 (by decide)).elim
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact (h4 (by decide)).elim
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact (h4 (by decide)).elim
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact (h4 (by decide)).elim
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact (h4 (by decide)).elim
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hn1 : 1 < n) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact (h4 (by decide)).elim
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact (h4 (by decide)).elim
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact (h4 (by decide)).elim
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact (h4 (by decide)).elim
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact (h4 (by decide)).elim
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hn1 : 1 < n) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact (h4 (by decide)).elim
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact (h4 (by decide)).elim
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact (h4 (by decide)).elim
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact (h4 (by decide)).elim
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact (h4 (by decide)).elim

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 400) (hn1 : 1 < n) (h4 : ¬ 4 ∣ n) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧ Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) hn1 h4
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hn1 h4
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) hn1 h4
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) hn1 h4
  exact exists_block_381_400 n hcut381 hhi hn1 h4

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 400 → 1 < n → ¬ 4 ∣ n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 1 < n → ¬ 4 ∣ n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ Nat.Prime (x + 2 * y + 5 * z) ∧
      Nat.Prime (x + 2 * y + 5 * z - 2) ∧ Nat.Prime (x + 2 * y + 5 * z + 4)

theorem H1_holds : H1 := by
  intro n hn hN hn1 h4
  exact exists_of_range n hn hN hn1 h4

theorem main : H1 → H2 → OMA.R_oeis_a291624_R1.H2 := by
  intro h1 h2 n hn hn1 h4
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hn1 h4
  · exact h1 n hn h hn1 h4

end OMA.R_oeis_a291624_R1_H2_R1

