import OMAReductions.R_oeis_a228428_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is x + y with x, y positive and
  polygonal 99 x + polygonal 100 y prime. The leftover is the same claim
  for every n > 450.
-/

namespace OMA.R_oeis_a228428_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_301 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 301 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 297, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 297 = 4308571 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_302 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 302 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 295, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 295 = 4252109 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_303 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 303 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 302, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 302 = 4454501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_304 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 304 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 302, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 302 = 4454599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_305 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 305 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 304, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 304 = 4513793 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_306 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 306 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 299, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 299 = 4368341 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_307 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 307 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 299, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 299 = 4369021 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_308 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 308 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 290, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 290 = 4121839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_309 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 309 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 308, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 308 = 4633553 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_310 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 310 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 307, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 307 = 4603759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_311 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 311 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 302, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 302 = 4458001 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_312 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 312 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 281, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 281 = 3900737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_313 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 313 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 309, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 309 = 4664323 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_314 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 314 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 307, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 307 = 4605509 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_315 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 315 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 311, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 311 = 4724987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_316 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 316 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 305, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 305 = 4548931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_317 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 317 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 301, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 301 = 4436657 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_318 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 318 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 304, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 304 = 4522633 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_319 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 319 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 318, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 318 = 4939813 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_320 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 320 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 302, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 302 = 4469359 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_321 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 321 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 320, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 320 = 5002241 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_322 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 322 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 319 = 4971271 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_323 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 323 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 322, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 322 = 5065061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_324 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 324 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 302, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 302 = 4476929 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_325 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 325 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 316, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 316 = 4881277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_326 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 326 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 323, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 323 = 5096911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_327 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 327 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 311, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 311 = 4736057 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_328 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 328 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 325, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 325 = 5160319 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_329 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 329 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 292, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 292 = 4228559 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_330 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 330 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 323, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 323 = 5098661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_331 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 331 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 315, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 315 = 4858561 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_332 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 332 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨67, 265, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 67 + polygonal 100 265 = 3642839 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_333 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 333 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 329, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 329 = 5288603 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_334 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 334 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 300, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 300 = 4450051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_335 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 335 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 334 = 5450213 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_336 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 336 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 334 = 5450311 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_337 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 337 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 333, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 333 = 5418163 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_338 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 338 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 328, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 328 = 5260247 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_339 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 339 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 338, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 338 = 5581733 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_340 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 340 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 337, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 337 = 5548999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_341 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 341 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 328, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 328 = 5263451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_342 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 342 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 319 = 4995541 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_343 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 343 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 334 = 5453713 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_344 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 344 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 325, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 325 = 5176631 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_345 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 345 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨49, 296, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 49 + polygonal 100 296 = 4393097 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_346 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 346 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 324, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 324 = 5150701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_347 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 347 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 343, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 343 = 5748923 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_348 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 348 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 314, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 314 = 4870583 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_349 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 349 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 348, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 348 = 5917393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_350 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 350 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 347, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 347 = 5883679 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_351 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 351 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 347, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 347 = 5883971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_352 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 352 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 350, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 350 = 5985799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_353 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 353 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 349, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 349 = 5952083 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_354 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 354 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 344, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 344 = 5786327 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_355 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 355 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 354, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 354 = 6123493 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_356 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 356 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 341, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 341 = 5691601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_357 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 357 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 353, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 353 = 6089483 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_358 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 358 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 344, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 344 = 5790793 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_359 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 359 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 355, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 355 = 6158771 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_360 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 360 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 353, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 353 = 6090941 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_361 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 361 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 360, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 360 = 6333121 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_362 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 362 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 359, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 359 = 6298231 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_363 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 363 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 358, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 358 = 6263827 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_364 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 364 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨47, 317, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 47 + polygonal 100 317 = 5013649 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_365 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 365 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 364, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 364 = 6474833 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_366 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 366 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 364, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 364 = 6474931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_367 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 367 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 351, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 351 = 6031657 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_368 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 368 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 365, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 365 = 6510799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_369 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 369 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 368, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 368 = 6618113 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_370 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 370 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 364, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 364 = 6476293 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_371 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 371 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 367, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 367 = 6582731 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_372 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 372 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 361, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 361 = 6373747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_373 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 373 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 365, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 365 = 6513229 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_374 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 374 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 347, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 347 = 5917459 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_375 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 375 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 371, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 371 = 6727187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_376 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 376 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 370, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 370 = 6691801 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_377 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 377 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 365, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 365 = 6516919 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_378 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 378 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 367, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 367 = 6587491 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_379 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 379 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 375, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 375 = 6873211 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_380 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 380 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 353, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 353 = 6122971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_381 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 381 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 380, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 380 = 7057361 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_382 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 382 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 380, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 380 = 7057459 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_383 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 383 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 355, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 355 = 6194879 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_384 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 384 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨50, 334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 50 + polygonal 100 334 = 5569087 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_385 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 385 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 368, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 368 = 6631321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_386 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 386 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 383, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 383 = 7169671 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_387 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 387 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 379, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 379 = 7022941 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_388 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 388 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 374, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 374 = 6844813 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_389 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 389 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 380, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 380 = 7060861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_390 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 390 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 379, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 379 = 7025563 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_391 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 391 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 382, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 382 = 7135441 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_392 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 392 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 365, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 365 = 6544579 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_393 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 393 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 388, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 388 = 7359007 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_394 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 394 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 384, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 384 = 7211287 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_395 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 395 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 382, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 382 = 7139519 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_396 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 396 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 394, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 394 = 7587751 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_397 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 397 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨32, 365, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 32 + polygonal 100 365 = 6558649 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_398 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 398 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 395, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 395 = 7626559 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_399 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 399 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 395, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 395 = 7626851 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_400 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 400 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 389, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 389 = 7401403 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_401 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 401 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 389, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 389 = 7402471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_402 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 402 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 388, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 388 = 7366873 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_403 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 403 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 402, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 402 = 7899301 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_404 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 404 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨46, 358, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 46 + polygonal 100 358 = 6363293 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_405 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 405 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 404, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 404 = 7978193 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_406 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 406 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 403, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 403 = 7938991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_407 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 407 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 395, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 395 = 7632679 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_408 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 408 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 397, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 397 = 7709131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_409 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 409 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨36, 373, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 36 + polygonal 100 373 = 6860563 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_410 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 410 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 392, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 392 = 7525579 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_411 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 411 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 410, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 410 = 8217221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_412 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 412 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 409, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 409 = 8177431 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_413 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 413 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 409, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 409 = 8177723 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_414 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 414 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 404, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 404 = 7982567 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_415 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 415 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 411, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 411 = 8257987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_416 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 416 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 410, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 410 = 8218681 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_417 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 417 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 413, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 413 = 8338643 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_418 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 418 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 415, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 415 = 8419399 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_419 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 419 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 398, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 398 = 7763083 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_420 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 420 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 401, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 401 = 7876607 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_421 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 421 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 413, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 413 = 8340781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_422 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 422 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 400, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 400 = 7843229 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_423 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 423 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 422, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 422 = 8705861 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_424 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 424 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 422, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 422 = 8705959 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_425 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 425 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 424, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 424 = 8788673 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_426 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 426 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 424, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 424 = 8788771 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_427 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 427 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 423, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 423 = 8747803 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_428 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 428 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 418, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 418 = 8545787 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_429 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 429 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 409, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 409 = 8195587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_430 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 430 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 419, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 419 = 8587723 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_431 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 431 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 422, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 422 = 8709361 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_432 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 432 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 430, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 430 = 9039559 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_433 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 433 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 432, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 432 = 9123841 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_434 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 434 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 428, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 428 = 8956933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_435 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 435 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 434, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 434 = 9208613 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_436 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 436 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 429, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 429 = 8999461 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_437 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 437 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 433, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 433 = 9166763 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_438 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 438 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 419, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 419 = 8598983 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_439 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 439 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 438, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 438 = 9379333 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_440 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 440 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 437, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 437 = 9336799 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_441 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 441 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 425, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 425 = 8841881 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_442 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 442 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 428, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 428 = 8964313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_443 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 443 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 442, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 442 = 9551621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_444 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 444 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 422, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 422 = 8728289 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_445 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 445 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 433, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 433 = 9172591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_446 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 446 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 428, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 428 = 8970331 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_447 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 447 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 439, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 439 = 9424981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_448 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 448 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 442, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 442 = 9553081 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_449 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 449 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 448, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 448 = 9812993 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_450 :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 450 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 443, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 443 = 9596981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h1
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h1
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h1
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h1
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h1
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h1
  exact exists_block_441_450 n hcut441 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a228428_R1_H2_R1
