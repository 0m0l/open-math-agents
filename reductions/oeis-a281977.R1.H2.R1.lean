import OMAReductions.R_oeis_a281977_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies the leftover claim H2 of oeis-a281977.R1, by explicit witnesses.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a281977_R1_H2_R1

private theorem exists_301 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 8, 14, 5, by norm_num, ⟨2, by norm_num⟩, ⟨10, by norm_num⟩⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 3, 17, 2, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 9, 11, 10, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_304 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 12, 12, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 10, 3, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 5, 16, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 1, 15, 9, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_308 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 16, 4, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 2, 17, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 2, 7, 16, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 2, 9, 15, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_312 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 6, 2, 16, by norm_num, ⟨2, by norm_num⟩, ⟨14, by norm_num⟩⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 10, 4, 14, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 0, 13, 12, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 11, 13, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_316 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 10, 14, 2, by norm_num, ⟨2, by norm_num⟩, ⟨6, by norm_num⟩⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 0, 11, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 11, 1, 14, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 2, 5, 17, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_320 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 0, 16, 8, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 4, 7, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 15, 9, 4, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 3, 17, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_324 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 0, 18, 0, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 8, 15, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 0, 1, 18, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 6, 1, 17, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_328 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 6, 16, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 2, 18, 1, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 1, 2, 18, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 15, 5, 9, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_332 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 10, 14, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 14, 11, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 3, 15, 10, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 3, 6, 17, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_336 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 8, 4, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 0, 9, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 13, 12, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 13, 13, 1, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_340 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 0, 18, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 2, 16, 9, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 9, 15, 6, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 2, 13, 13, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_344 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 18, 2, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 8, 16, 5, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 8, 5, 16, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 15, 1, 11, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_348 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 7, 17, 3, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 12, 13, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 1, 18, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 13, 9, 10, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
private theorem exists_352 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 4, 16, 8, by norm_num, ⟨2, by norm_num⟩, ⟨14, by norm_num⟩⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 12, 12, 8, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 1, 17, 8, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 9, 15, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 11, 3, 15, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 10, 16, 1, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 17, 2, 8, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨9, 1, 9, 14, by norm_num, ⟨3, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_360 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨16, 0, 2, 10, by norm_num, ⟨4, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨9, 10, 12, 6, by norm_num, ⟨3, by norm_num⟩, ⟨7, by norm_num⟩⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 1, 19, 0, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 5, 17, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 2, 18, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 12, 5, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 11, 14, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 1, 19, 2, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_368 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 8, 12, 12, by norm_num, ⟨2, by norm_num⟩, ⟨14, by norm_num⟩⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 18, 3, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 9, 17, 0, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 3, 19, 1, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_372 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 16, 10, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 0, 18, 7, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 13, 3, 14, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 3, 2, 19, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_376 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 14, 12, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 12, 6, 14, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 8, 13, 12, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 3, 17, 9, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_380 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 3, 19, 3, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 2, 11, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 3, 18, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 3, 18, 7, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_384 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 8, 8, 16, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨9, 12, 12, 4, by norm_num, ⟨3, by norm_num⟩, ⟨1, by norm_num⟩⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 17, 9, 4, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 13, 13, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_388 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 5, 19, 1, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 8, 6, 17, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 19, 2, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 11, 13, 10, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_392 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 2, 18, 8, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 14, 1, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 13, 15, 0, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 9, 17, 5, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_396 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 18, 6, 6, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 0, 19, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 15, 13, 2, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 15, 13, 2, by norm_num, ⟨1, by norm_num⟩, ⟨3, by norm_num⟩⟩
private theorem exists_400 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 0, 12, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_401 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 6, 13, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_402 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 0, 20, 1, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_403 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 13, 15, 3, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_404 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 2, 20, 0, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_405 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 10, 7, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_406 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 7, 16, 10, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_407 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 6, 9, 17, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_408 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 4, 14, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_409 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 16, 12, 3, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_410 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 3, 0, 20, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_411 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 1, 19, 7, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_412 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 10, 10, 14, by norm_num, ⟨2, by norm_num⟩, ⟨14, by norm_num⟩⟩
private theorem exists_413 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 16, 11, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_414 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 5, 17, 10, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_415 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 2, 17, 11, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_416 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 0, 12, 16, by norm_num, ⟨2, by norm_num⟩, ⟨18, by norm_num⟩⟩
private theorem exists_417 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 20, 1, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_418 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 15, 12, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_419 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 7, 19, 3, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_420 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 9, 17, 7, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_421 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 4, 18, 9, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_422 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 9, 14, 12, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_423 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 6, 5, 19, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_424 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 10, 18, 0, by norm_num, ⟨0, by norm_num⟩, ⟨8, by norm_num⟩⟩
private theorem exists_425 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 14, 2, 15, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_426 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 17, 11, 4, by norm_num, ⟨0, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_427 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 9, 11, 15, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_428 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 11, 15, 9, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
private theorem exists_429 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 8, 2, 19, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_430 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 9, 5, 18, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_431 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 6, 13, 15, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_432 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 0, 4, 20, by norm_num, ⟨2, by norm_num⟩, ⟨18, by norm_num⟩⟩
private theorem exists_433 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨16, 8, 8, 7, by norm_num, ⟨4, by norm_num⟩, ⟨0, by norm_num⟩⟩
private theorem exists_434 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 3, 19, 8, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_435 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 19, 5, 7, by norm_num, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
private theorem exists_436 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 0, 20, 6, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_437 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 0, 6, 20, by norm_num, ⟨1, by norm_num⟩, ⟨19, by norm_num⟩⟩
private theorem exists_438 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 6, 20, 1, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
private theorem exists_439 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 7, 10, 17, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
private theorem exists_440 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 6, 20, 2, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_441 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 10, 18, 4, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
private theorem exists_442 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 11, 8, 16, by norm_num, ⟨1, by norm_num⟩, ⟨15, by norm_num⟩⟩
private theorem exists_443 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 15, 7, 13, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_444 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 1, 9, 19, by norm_num, ⟨1, by norm_num⟩, ⟨19, by norm_num⟩⟩
private theorem exists_445 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨4, 2, 8, 19, by norm_num, ⟨2, by norm_num⟩, ⟨18, by norm_num⟩⟩
private theorem exists_446 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 9, 13, 14, by norm_num, ⟨0, by norm_num⟩, ⟨16, by norm_num⟩⟩
private theorem exists_447 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨1, 1, 11, 18, by norm_num, ⟨1, by norm_num⟩, ⟨19, by norm_num⟩⟩
private theorem exists_448 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨16, 8, 8, 8, by norm_num, ⟨4, by norm_num⟩, ⟨4, by norm_num⟩⟩
private theorem exists_449 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 10, 18, 5, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_450 :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) :=
  ⟨0, 3, 21, 0, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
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
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 n h441 hN

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ))

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧ IsSquare x ∧
    IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ))

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a281977_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a281977_R1_H2_R1
