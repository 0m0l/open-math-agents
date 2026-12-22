import OMAReductions.R_oeis_a270920_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is an explicit positive triangular number plus a
  positive square plus a fifth power of absolute value at most n. The leftover
  is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a270920_R1_H2_R1

private theorem exists_301 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 301 ∧ (301 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨9, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 302 ∧ (302 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 7, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 303 ∧ (303 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨12, 15, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 304 ∧ (304 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 305 ∧ (305 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 13, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 306 ∧ (306 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 13, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 307 ∧ (307 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 18, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 308 ∧ (308 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨24, 3, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 309 ∧ (309 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨24, 3, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 310 ∧ (310 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨6, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 311 ∧ (311 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨10, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 312 ∧ (312 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨21, 9, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 313 ∧ (313 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨21, 9, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 314 ∧ (314 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨18, 12, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 315 ∧ (315 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨18, 12, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 316 ∧ (316 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨13, 15, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 317 ∧ (317 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 318 ∧ (318 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 17, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 319 ∧ (319 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨13, 14, (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 320 ∧ (320 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 18, (-2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 321 ∧ (321 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 16, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 322 ∧ (322 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 323 ∧ (323 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 16, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 324 ∧ (324 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 18, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 325 ∧ (325 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 326 ∧ (326 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨25, 1, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 327 ∧ (327 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 328 ∧ (328 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 18, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 329 ∧ (329 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨25, 2, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 330 ∧ (330 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 331 ∧ (331 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨20, 11, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 332 ∧ (332 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 14, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 333 ∧ (333 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 14, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 334 ∧ (334 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨4, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 335 ∧ (335 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨4, 18, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 336 ∧ (336 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨24, 6, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 337 ∧ (337 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨24, 6, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 338 ∧ (338 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 18, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 339 ∧ (339 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 340 ∧ (340 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨18, 13, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 341 ∧ (341 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨25, 4, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 342 ∧ (342 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨25, 4, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 343 ∧ (343 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨10, 17, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 344 ∧ (344 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨10, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 345 ∧ (345 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨6, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 346 ∧ (346 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨6, 18, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 347 ∧ (347 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨13, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 348 ∧ (348 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨13, 16, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 349 ∧ (349 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨17, 14, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 350 ∧ (350 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨25, 5, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 351 ∧ (351 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨25, 5, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 352 ∧ (352 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 353 ∧ (353 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 10, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 354 ∧ (354 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨20, 12, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 355 ∧ (355 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 356 ∧ (356 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 17, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 357 ∧ (357 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨23, 9, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 358 ∧ (358 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨23, 9, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 359 ∧ (359 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨19, 13, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 360 ∧ (360 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨8, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 361 ∧ (361 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨14, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 362 ∧ (362 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 363 ∧ (363 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 364 ∧ (364 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 365 ∧ (365 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 366 ∧ (366 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 19, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 367 ∧ (367 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 368 ∧ (368 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 369 ∧ (369 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨9, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 370 ∧ (370 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨9, 18, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 371 ∧ (371 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨4, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 372 ∧ (372 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨4, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 373 ∧ (373 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 11, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 374 ∧ (374 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 11, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 375 ∧ (375 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨21, 12, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 376 ∧ (376 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 377 ∧ (377 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 378 ∧ (378 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨17, 15, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 379 ∧ (379 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨10, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 380 ∧ (380 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨13, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 381 ∧ (381 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨24, 9, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 382 ∧ (382 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨6, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 383 ∧ (383 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨6, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 384 ∧ (384 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 18, (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 385 ∧ (385 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨19, 14, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 386 ∧ (386 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨19, 14, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 387 ∧ (387 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨26, 6, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 388 ∧ (388 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨26, 6, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 389 ∧ (389 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 390 ∧ (390 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 391 ∧ (391 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 18, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 392 ∧ (392 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 393 ∧ (393 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 16, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 394 ∧ (394 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨14, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 395 ∧ (395 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨14, 17, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 396 ∧ (396 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨18, 15, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 397 ∧ (397 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨8, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 398 ∧ (398 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨8, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 399 ∧ (399 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨21, 13, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 400 ∧ (400 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨21, 13, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 401 ∧ (401 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 402 ∧ (402 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨12, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 403 ∧ (403 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 404 ∧ (404 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 20, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 405 ∧ (405 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 20, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 406 ∧ (406 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 407 ∧ (407 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨28, 1, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 408 ∧ (408 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨28, 1, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 409 ∧ (409 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨15, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 410 ∧ (410 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨4, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 411 ∧ (411 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨4, 20, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 412 ∧ (412 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨13, 17, (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 413 ∧ (413 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨27, 6, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 414 ∧ (414 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨27, 6, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 415 ∧ (415 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨5, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 416 ∧ (416 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨10, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 417 ∧ (417 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨10, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 418 ∧ (418 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨19, 14, (2 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 419 ∧ (419 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨23, 12, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 420 ∧ (420 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨23, 12, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 421 ∧ (421 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨6, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 422 ∧ (422 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 13, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 423 ∧ (423 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 13, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 424 ∧ (424 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 17, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 425 ∧ (425 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 17, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 426 ∧ (426 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨16, 17, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 427 ∧ (427 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨11, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 428 ∧ (428 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨7, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 429 ∧ (429 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨14, 18, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 430 ∧ (430 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨14, 18, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 431 ∧ (431 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨28, 5, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 432 ∧ (432 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨26, 9, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 433 ∧ (433 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨26, 9, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 434 ∧ (434 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨20, 15, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 435 ∧ (435 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨20, 15, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 436 ∧ (436 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨8, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 437 ∧ (437 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨8, 20, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 438 ∧ (438 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨12, 19, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 439 ∧ (439 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨12, 19, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 440 ∧ (440 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨12, 19, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 441 ∧ (441 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 21, (-1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 442 ∧ (442 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 21, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 443 ∧ (443 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨1, 21, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 444 ∧ (444 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨2, 21, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 445 ∧ (445 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨9, 20, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 446 ∧ (446 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨19, 16, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 447 ∧ (447 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 21, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 448 ∧ (448 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨3, 21, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 449 ∧ (449 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 14, (0 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ 450 ∧ (450 : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 :=
  ⟨22, 14, (1 : ℤ), by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5 := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < n →
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ x y : ℕ, ∃ z : ℤ, 0 < x ∧ 0 < y ∧ |z ^ 5| ≤ n ∧ (n : ℤ) = ((x * (x + 1) / 2 : ℕ) : ℤ) + (y : ℤ) ^ 2 + z ^ 5

theorem H1_holds : H1 := by
  intro n hn hN _h0
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a270920_R1.H2 := by
  intro h1 h2 n hn hn0
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hn0
  · exact h1 n hn h hn0

end OMA.R_oeis_a270920_R1_H2_R1
