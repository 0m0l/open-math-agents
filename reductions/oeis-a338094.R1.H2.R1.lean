import OMAReductions.R_oeis_a338094_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has an explicit representation of 2 n + 1 as a sum of
  four squares whose first two coordinates sum to a power of two. The leftover is
  the same existence claim for every n > 450.
-/

namespace OMA.R_oeis_a338094_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 301 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 5, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 302 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 5, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 303 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 11, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 304 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 11, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 305 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 5, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 306 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 11, 22, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 307 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 17, 18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 308 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 17, 18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 309 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 16, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 310 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 16, 19, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 311 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 17, 18, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 312 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 16, 19, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 313 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 0, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 314 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 0, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 315 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 2, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 316 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 2, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 317 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 0, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 318 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 2, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 319 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 14, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 320 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 14, 21, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 321 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 4, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 322 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 4, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 323 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 14, 21, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 324 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 4, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 325 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 4, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 326 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 14, 21, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 327 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 13, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 328 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 13, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 329 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 9, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 330 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 9, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 331 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 6, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 332 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 6, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 333 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 9, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 334 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 13, 22, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 335 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 6, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 336 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 9, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 337 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 12, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 338 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 12, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 339 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 1, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 340 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 1, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 341 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 12, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 342 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 1, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 343 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 3, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 344 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 3, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 345 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 8, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 346 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 8, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 347 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 3, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 348 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 8, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 349 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 11, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 350 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 11, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 351 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 5, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 352 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 5, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 353 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 11, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 354 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 5, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 355 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 15, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 356 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 15, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 357 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨5, 11, 13, 20, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 358 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 5, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 359 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 15, 22, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 360 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 8, 9, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 361 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 7, 12, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 362 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 15, 22, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 363 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 7, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 364 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 7, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 365 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 0, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 366 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 0, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 367 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 2, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 368 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 2, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 369 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 0, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 370 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 7, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 371 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 2, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 372 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 0, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 373 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 4, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 374 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 4, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 375 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 7, 5, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 376 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 4, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 377 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 4, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 378 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨4, 4, 7, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 379 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 9, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 380 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 9, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 381 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 19, 20, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 382 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 19, 20, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 383 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 6, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 384 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 6, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 385 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 12, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 386 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 12, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 387 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 17, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 388 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 17, 22, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 389 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 12, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 390 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 6, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 391 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 17, 22, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 392 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 12, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 393 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 1, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 394 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 1, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 395 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨3, 5, 9, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 396 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 1, 28, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 397 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 3, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 398 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 3, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 399 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 11, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 400 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 11, 26, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 401 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 15, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 402 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 15, 24, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 403 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 11, 26, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 404 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 3, 28, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 405 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 5, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 406 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 5, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 407 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 7, 6, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 408 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 15, 24, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 409 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 5, 28, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 410 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 8, 9, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 411 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 14, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 412 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 14, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 413 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨3, 5, 3, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 414 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 14, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 415 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 10, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 416 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 10, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 417 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 7, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 418 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 7, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 419 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 10, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 420 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 7, 28, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 421 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 0, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 422 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 0, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 423 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 2, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 424 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 2, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 425 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 0, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 426 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 2, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 427 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 18, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 428 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 18, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 429 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 4, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 430 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 4, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 431 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 18, 23, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 432 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 2, 4, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 433 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 9, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 434 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 9, 28, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 435 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 7, 14, 25, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 436 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 4, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 437 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 12, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 438 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 12, 27, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 439 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 6, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 440 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 6, 29, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 441 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 1, 16, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 442 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 2, 16, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 443 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 6, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 444 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 12, 27, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 445 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 3, 16, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 446 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 6, 29, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 447 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨1, 7, 2, 29, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 448 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨0, 4, 16, 25, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 449 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨3, 5, 9, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * 450 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 :=
  ⟨2, 14, 5, 26, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  interval_cases n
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
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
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
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ x y z w k : ℕ, x ≤ y ∧ z ≤ w ∧ 1 ≤ k ∧ x + y = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a338094_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a338094_R1_H2_R1
