import OMAReductions.R_oeis_a338019_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 not divisible by 8 is an explicit sum of four squares
  whose linear form 3 x + 10 y + 36 z is a positive square. The leftover is the
  same claim for every such n > 450.
-/

namespace OMA.R_oeis_a338019_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w : ℕ, 301 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 0, 6, 16, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, 302 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 0, 17, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, 303 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 7, 5, 15, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, 305 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 4, 17, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, 306 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 9, 15, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, 307 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 17, 4, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_308 :
    ∃ x y z w : ℕ, 308 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 4, 6, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, 309 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨14, 3, 2, 10, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, 310 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 8, 14, by norm_num, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, 311 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 6, 15, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, 313 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨8, 10, 10, 7, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, 314 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 4, 0, 17, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, 315 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 13, 1, 12, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_316 :
    ∃ x y z w : ℕ, 316 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 17, 5, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, 317 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 4, 16, 6, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, 318 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 1, 13, 12, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, 319 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 1, 5, 17, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, 321 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 1, 8, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, 322 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 0, 12, 13, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, 323 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨7, 16, 3, 3, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_324 :
    ∃ x y z w : ℕ, 324 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨4, 10, 8, 12, by norm_num, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, 325 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 1, 18, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, 326 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 8, 6, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, 327 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 1, 18, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, 329 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 1, 0, 18, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, 330 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 2, 10, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, 331 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨5, 1, 4, 17, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_332 :
    ∃ x y z w : ℕ, 332 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨9, 1, 9, 13, by norm_num, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, 333 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 8, 16, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, 334 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 7, 5, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, 335 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 3, 18, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, 337 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 9, 16, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, 338 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 1, 9, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, 339 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 8, 15, by norm_num, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_340 :
    ∃ x y z w : ℕ, 340 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 4, 18, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, 341 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 4, 6, 17, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, 342 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 6, 16, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, 343 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 1, 13, 13, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, 345 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 4, 16, 8, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, 346 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 9, 3, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, 347 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨13, 13, 0, 3, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_348 :
    ∃ x y z w : ℕ, 348 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨4, 6, 14, 10, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, 349 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 18, 4, 3, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, 350 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 18, 1, 4, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, 351 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 2, 11, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, 353 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 9, 4, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, 354 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 8, 8, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, 355 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 17, 8, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, 356 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 16, 10, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, 357 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 10, 16, 1, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, 358 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨6, 13, 3, 12, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, 359 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 15, 11, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, 361 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨6, 1, 18, 0, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, 362 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 1, 19, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, 363 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨5, 7, 15, 8, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, 364 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 1, 19, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, 365 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 10, 16, 3, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, 366 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 1, 0, 19, by norm_num, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, 367 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 13, 1, 14, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, 369 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 19, 0, 2, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, 370 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 9, 17, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, 371 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 8, 9, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_372 :
    ∃ x y z w : ℕ, 372 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 4, 10, 16, by norm_num, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, 373 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 9, 6, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, 374 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 2, 12, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, 375 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 6, 17, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, 377 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 4, 19, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, 378 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 1, 11, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, 379 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨5, 13, 4, 13, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_380 :
    ∃ x y z w : ℕ, 380 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨4, 6, 2, 18, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, 381 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 10, 16, 5, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, 382 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 15, 12, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, 383 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 3, 19, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, 385 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨8, 4, 17, 4, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, 386 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 9, 7, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, 387 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨5, 1, 0, 19, by norm_num, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_388 :
    ∃ x y z w : ℕ, 388 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨4, 10, 4, 16, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, 389 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 10, 0, 17, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, 390 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 8, 10, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, 391 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 17, 10, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, 393 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨8, 10, 2, 15, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, 394 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨7, 10, 14, 7, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, 395 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨5, 3, 19, 0, by norm_num, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_396 :
    ∃ x y z w : ℕ, 396 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 13, 1, 15, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, 397 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨6, 1, 18, 6, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, 398 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 13, 15, 0, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, 399 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 2, 13, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_401 :
    ∃ x y z w : ℕ, 401 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 1, 20, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_402 :
    ∃ x y z w : ℕ, 402 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 7, 5, 18, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_403 :
    ∃ x y z w : ℕ, 403 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 1, 20, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_404 :
    ∃ x y z w : ℕ, 404 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 18, 4, 8, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_405 :
    ∃ x y z w : ℕ, 405 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 9, 18, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_406 :
    ∃ x y z w : ℕ, 406 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 0, 6, 19, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_407 :
    ∃ x y z w : ℕ, 407 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 15, 13, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_409 :
    ∃ x y z w : ℕ, 409 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 0, 0, 20, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_410 :
    ∃ x y z w : ℕ, 410 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 6, 18, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_411 :
    ∃ x y z w : ℕ, 411 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 3, 20, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_412 :
    ∃ x y z w : ℕ, 412 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 17, 11, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_413 :
    ∃ x y z w : ℕ, 413 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 4, 6, 19, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_414 :
    ∃ x y z w : ℕ, 414 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 13, 15, 4, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_415 :
    ∃ x y z w : ℕ, 415 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 18, 1, 9, by norm_num, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_417 :
    ∃ x y z w : ℕ, 417 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨4, 6, 2, 19, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_418 :
    ∃ x y z w : ℕ, 418 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 9, 9, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_419 :
    ∃ x y z w : ℕ, 419 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨9, 1, 9, 16, by norm_num, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_420 :
    ∃ x y z w : ℕ, 420 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 10, 16, 8, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_421 :
    ∃ x y z w : ℕ, 421 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 18, 4, 9, by norm_num, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_422 :
    ∃ x y z w : ℕ, 422 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 3, 3, 20, by norm_num, by norm_num, ⟨12, by norm_num⟩⟩
private theorem exists_423 :
    ∃ x y z w : ℕ, 423 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 7, 9, 17, by norm_num, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_425 :
    ∃ x y z w : ℕ, 425 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 16, 13, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_426 :
    ∃ x y z w : ℕ, 426 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 16, 1, 13, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_427 :
    ∃ x y z w : ℕ, 427 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 13, 1, 16, by norm_num, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_428 :
    ∃ x y z w : ℕ, 428 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨9, 13, 13, 3, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_429 :
    ∃ x y z w : ℕ, 429 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 19, 0, 8, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_430 :
    ∃ x y z w : ℕ, 430 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 1, 5, 20, by norm_num, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_431 :
    ∃ x y z w : ℕ, 431 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 18, 7, 7, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_433 :
    ∃ x y z w : ℕ, 433 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 19, 8, 2, by norm_num, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_434 :
    ∃ x y z w : ℕ, 434 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 15, 8, 12, by norm_num, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_435 :
    ∃ x y z w : ℕ, 435 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 17, 12, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_436 :
    ∃ x y z w : ℕ, 436 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨4, 10, 8, 16, by norm_num, by norm_num, ⟨20, by norm_num⟩⟩
private theorem exists_437 :
    ∃ x y z w : ℕ, 437 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 10, 16, 9, by norm_num, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_438 :
    ∃ x y z w : ℕ, 438 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 8, 18, by norm_num, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_439 :
    ∃ x y z w : ℕ, 439 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨2, 7, 5, 19, by norm_num, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_441 :
    ∃ x y z w : ℕ, 441 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨6, 1, 2, 20, by norm_num, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_442 :
    ∃ x y z w : ℕ, 442 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 0, 1, 21, by norm_num, by norm_num, ⟨6, by norm_num⟩⟩
private theorem exists_443 :
    ∃ x y z w : ℕ, 443 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨5, 7, 15, 12, by norm_num, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_444 :
    ∃ x y z w : ℕ, 444 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 1, 1, 21, by norm_num, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_445 :
    ∃ x y z w : ℕ, 445 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 18, 11, 0, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_446 :
    ∃ x y z w : ℕ, 446 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 18, 11, 1, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_447 :
    ∃ x y z w : ℕ, 447 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨1, 7, 6, 19, by norm_num, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_449 :
    ∃ x y z w : ℕ, 449 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨0, 18, 11, 2, by norm_num, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_450 :
    ∃ x y z w : ℕ, 450 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) :=
  ⟨3, 0, 0, 21, by norm_num, by norm_num, ⟨3, by norm_num⟩⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact (h8 (by decide)).elim
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact (h8 (by decide)).elim
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact (h8 (by decide)).elim
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact (h8 (by decide)).elim
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact (h8 (by decide)).elim
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact (h8 (by decide)).elim
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
  · exact exists_351
  · exact (h8 (by decide)).elim
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact (h8 (by decide)).elim
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact (h8 (by decide)).elim
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact (h8 (by decide)).elim
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact (h8 (by decide)).elim
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact (h8 (by decide)).elim
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact (h8 (by decide)).elim
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact (h8 (by decide)).elim
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact (h8 (by decide)).elim
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact (h8 (by decide)).elim
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact (h8 (by decide)).elim
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact (h8 (by decide)).elim
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact (h8 (by decide)).elim
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h8 : ¬ 8 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h8
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h8
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h8
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h8
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h8
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h8
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h8
  exact exists_block_441_450 n hcut441 hhi h8

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → ¬ 8 ∣ n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ¬ 8 ∣ n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z)

theorem H1_holds : H1 := by
  intro n hn hN h8
  exact exists_of_range n hn hN h8

theorem main : H1 → H2 → OMA.R_oeis_a338019_R1.H2 := by
  intro h1 h2 n hn h8
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h8
  · exact h1 n hn h h8

end OMA.R_oeis_a338019_R1_H2_R1
