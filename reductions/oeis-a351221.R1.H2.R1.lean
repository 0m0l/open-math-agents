import OMAReductions.R_oeis_a351221_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 satisfies m^6 n = x^6 + y^3 + z^2 with m > 0.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a351221_R1_H2_R1

private theorem exists_301 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 301 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨17, 35, 1139, 62845, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 302 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 11, 321, 826, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 303 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 23, 85, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 304 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 23, 85, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 305 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 5, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 306 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 11, 70, 1633, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 307 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 6, 639, 6785, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 308 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 13, 423, 476, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 309 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 59, 141, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 310 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 11, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 311 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 279, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 312 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 55, 247, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 313 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 14, 352, 10733, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 314 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 1, 99, 562, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 315 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 7, 223, 1868, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 316 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 17, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 317 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 17, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 318 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 288, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 319 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 2, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 320 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 16, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 321 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 14, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 322 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 14, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 323 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 140, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 324 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 18, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 325 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 18, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 326 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 18, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 327 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 0, 191, 2879, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 328 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 16, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 329 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 7, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 330 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 20, 339, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 331 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 0, 327, 1994, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 332 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 18, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 333 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 18, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 334 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨14, 32, 1119, 6321, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 335 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 19, 709, 13785, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 336 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 0, 164, 916, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 337 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 11, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 338 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 11, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 339 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 16, 415, 785, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 340 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 0, 339, 1021, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 341 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 10, 63, 383, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 342 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 23, 75, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 343 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 0, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 344 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 1, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 345 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 1, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 346 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 15, 137, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 347 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 2, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 348 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 2, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 349 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 11, 344, 11958, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 350 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 15, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 351 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 18, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 352 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 3, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 353 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 17, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 354 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 17, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 355 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 0, 39, 1181, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 356 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 4, 39, 1181, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 357 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 7, 83, 13749, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 358 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 13, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 359 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 4, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 360 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 12, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 361 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 19, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 362 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 19, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 363 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 19, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 364 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 6, 234, 5474, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 365 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 0, 79, 1001, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 366 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 4, 79, 1001, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 367 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 23, 85, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 368 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 5, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 369 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 19, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 370 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 19, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 371 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 154, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 372 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨18, 23, 1267, 102326, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 373 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 6, 87, 907, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 374 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 29, 449, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 375 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 18, 695, 2299, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 376 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 14, 96, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 377 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 38, 469, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 378 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 38, 469, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 379 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 6, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 380 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 6, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 381 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 16, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 382 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 16, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 383 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨31, 56, 4323, 477790, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 384 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 16, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 385 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 13, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 386 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 13, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 387 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 66, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 388 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 19, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 389 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 19, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 390 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 1, 97, 6706, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 391 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 369, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 392 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 7, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 393 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 7, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 394 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 10, 535, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 395 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 148, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 396 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 18, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 397 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 156, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 398 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨13, 1, 361, 43290, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 399 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨16, 7, 1231, 69488, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 400 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 20, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 401 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 20, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 402 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 20, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 403 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 94, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 404 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 23, 117, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 405 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 23, 117, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 406 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 3, 181, 6468, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 407 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 8, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 408 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 20, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 409 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 20, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 410 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 15, 151, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 411 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 2, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 412 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 14, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 413 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 14, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 414 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 17, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 415 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 17, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 416 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 3, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 417 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 17, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 418 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 1, 182, 709, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 419 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 67, 68, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 420 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 20, 546, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 421 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 2, 47, 1273, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 422 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 61, 284, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 423 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 4, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 424 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 9, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 425 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 19, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 426 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 19, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 427 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 20, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 428 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 20, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 429 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 13, 220, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 430 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 9, 329, 13870, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 431 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 166, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 432 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 5, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 433 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 19, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 434 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 68, 35, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 435 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 7, 145, 6929, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 436 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 19, 221, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 437 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 164, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 438 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 29, 543, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 439 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨19, 43, 2429, 761, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 440 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 47, 3591, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 441 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 21, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 442 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 21, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 443 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 10, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 444 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 10, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 445 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 16, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 446 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨21, 16, 1189, 191191, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 447 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 24, 683, 16798, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 448 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨19, 42, 1935, 91337, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 449 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 21, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 450 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 21, by norm_num, by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a351221_R1_H2_R1
