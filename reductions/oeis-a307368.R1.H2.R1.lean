import OMAReductions.R_oeis_a307368_R1
import Mathlib

/-
  Every a with 301 ≤ a ≤ 450: some primes p, q have 2ap = q + 1.
  The leftover is every a > 450.
-/

namespace OMA.R_oeis_a307368_R1_H2_R1

private theorem exists_301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 301 * p = q + 1 :=
  ⟨19, 11437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 302 * p = q + 1 :=
  ⟨3, 1811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 303 * p = q + 1 :=
  ⟨7, 4241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 304 * p = q + 1 :=
  ⟨3, 1823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 305 * p = q + 1 :=
  ⟨5, 3049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 306 * p = q + 1 :=
  ⟨2, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 307 * p = q + 1 :=
  ⟨7, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 308 * p = q + 1 :=
  ⟨2, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 309 * p = q + 1 :=
  ⟨5, 3089, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 310 * p = q + 1 :=
  ⟨7, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 311 * p = q + 1 :=
  ⟨5, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 312 * p = q + 1 :=
  ⟨3, 1871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 313 * p = q + 1 :=
  ⟨3, 1877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 314 * p = q + 1 :=
  ⟨11, 6907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 315 * p = q + 1 :=
  ⟨2, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 316 * p = q + 1 :=
  ⟨7, 4423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 317 * p = q + 1 :=
  ⟨3, 1901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 318 * p = q + 1 :=
  ⟨3, 1907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 319 * p = q + 1 :=
  ⟨3, 1913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 320 * p = q + 1 :=
  ⟨2, 1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 321 * p = q + 1 :=
  ⟨2, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 322 * p = q + 1 :=
  ⟨3, 1931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 323 * p = q + 1 :=
  ⟨2, 1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 324 * p = q + 1 :=
  ⟨11, 7127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 325 * p = q + 1 :=
  ⟨3, 1949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 326 * p = q + 1 :=
  ⟨2, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 327 * p = q + 1 :=
  ⟨2, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 328 * p = q + 1 :=
  ⟨7, 4591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 329 * p = q + 1 :=
  ⟨3, 1973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 330 * p = q + 1 :=
  ⟨2, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 331 * p = q + 1 :=
  ⟨19, 12577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 332 * p = q + 1 :=
  ⟨2, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 333 * p = q + 1 :=
  ⟨3, 1997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 334 * p = q + 1 :=
  ⟨3, 2003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 335 * p = q + 1 :=
  ⟨11, 7369, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 336 * p = q + 1 :=
  ⟨5, 3359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 337 * p = q + 1 :=
  ⟨13, 8761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 338 * p = q + 1 :=
  ⟨3, 2027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 339 * p = q + 1 :=
  ⟨5, 3389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 340 * p = q + 1 :=
  ⟨3, 2039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 341 * p = q + 1 :=
  ⟨17, 11593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 342 * p = q + 1 :=
  ⟨2, 1367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 343 * p = q + 1 :=
  ⟨7, 4801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 344 * p = q + 1 :=
  ⟨3, 2063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 345 * p = q + 1 :=
  ⟨3, 2069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 346 * p = q + 1 :=
  ⟨19, 13147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 347 * p = q + 1 :=
  ⟨3, 2081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 348 * p = q + 1 :=
  ⟨3, 2087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 349 * p = q + 1 :=
  ⟨43, 30013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 350 * p = q + 1 :=
  ⟨2, 1399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 351 * p = q + 1 :=
  ⟨17, 11933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 352 * p = q + 1 :=
  ⟨3, 2111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 353 * p = q + 1 :=
  ⟨5, 3529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 354 * p = q + 1 :=
  ⟨5, 3539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 355 * p = q + 1 :=
  ⟨3, 2129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 356 * p = q + 1 :=
  ⟨2, 1423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 357 * p = q + 1 :=
  ⟨2, 1427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 358 * p = q + 1 :=
  ⟨7, 5011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 359 * p = q + 1 :=
  ⟨3, 2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 360 * p = q + 1 :=
  ⟨2, 1439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 361 * p = q + 1 :=
  ⟨31, 22381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 362 * p = q + 1 :=
  ⟨2, 1447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 363 * p = q + 1 :=
  ⟨2, 1451, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 364 * p = q + 1 :=
  ⟨13, 9463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 365 * p = q + 1 :=
  ⟨2, 1459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 366 * p = q + 1 :=
  ⟨5, 3659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 367 * p = q + 1 :=
  ⟨61, 44773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 368 * p = q + 1 :=
  ⟨2, 1471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 369 * p = q + 1 :=
  ⟨3, 2213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 370 * p = q + 1 :=
  ⟨7, 5179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 371 * p = q + 1 :=
  ⟨2, 1483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 372 * p = q + 1 :=
  ⟨2, 1487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 373 * p = q + 1 :=
  ⟨3, 2237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 374 * p = q + 1 :=
  ⟨3, 2243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 375 * p = q + 1 :=
  ⟨2, 1499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 376 * p = q + 1 :=
  ⟨31, 23311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 377 * p = q + 1 :=
  ⟨5, 3769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 378 * p = q + 1 :=
  ⟨2, 1511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 379 * p = q + 1 :=
  ⟨3, 2273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 380 * p = q + 1 :=
  ⟨17, 12919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 381 * p = q + 1 :=
  ⟨2, 1523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 382 * p = q + 1 :=
  ⟨7, 5347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 383 * p = q + 1 :=
  ⟨2, 1531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 384 * p = q + 1 :=
  ⟨11, 8447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 385 * p = q + 1 :=
  ⟨3, 2309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 386 * p = q + 1 :=
  ⟨2, 1543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 387 * p = q + 1 :=
  ⟨7, 5417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 388 * p = q + 1 :=
  ⟨7, 5431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 389 * p = q + 1 :=
  ⟨3, 2333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 390 * p = q + 1 :=
  ⟨2, 1559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 391 * p = q + 1 :=
  ⟨37, 28933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 392 * p = q + 1 :=
  ⟨2, 1567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 393 * p = q + 1 :=
  ⟨2, 1571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 394 * p = q + 1 :=
  ⟨13, 10243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 395 * p = q + 1 :=
  ⟨2, 1579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 396 * p = q + 1 :=
  ⟨2, 1583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 397 * p = q + 1 :=
  ⟨3, 2381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 398 * p = q + 1 :=
  ⟨23, 18307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 399 * p = q + 1 :=
  ⟨3, 2393, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 400 * p = q + 1 :=
  ⟨3, 2399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 401 * p = q + 1 :=
  ⟨11, 8821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 402 * p = q + 1 :=
  ⟨2, 1607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 403 * p = q + 1 :=
  ⟨3, 2417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 404 * p = q + 1 :=
  ⟨3, 2423, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 405 * p = q + 1 :=
  ⟨2, 1619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 406 * p = q + 1 :=
  ⟨7, 5683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 407 * p = q + 1 :=
  ⟨2, 1627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 408 * p = q + 1 :=
  ⟨3, 2447, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 409 * p = q + 1 :=
  ⟨19, 15541, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 410 * p = q + 1 :=
  ⟨3, 2459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 411 * p = q + 1 :=
  ⟨11, 9041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 412 * p = q + 1 :=
  ⟨13, 10711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 413 * p = q + 1 :=
  ⟨3, 2477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 414 * p = q + 1 :=
  ⟨5, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 415 * p = q + 1 :=
  ⟨13, 10789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 416 * p = q + 1 :=
  ⟨2, 1663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 417 * p = q + 1 :=
  ⟨2, 1667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 418 * p = q + 1 :=
  ⟨7, 5851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 419 * p = q + 1 :=
  ⟨23, 19273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 420 * p = q + 1 :=
  ⟨7, 5879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 421 * p = q + 1 :=
  ⟨37, 31153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 422 * p = q + 1 :=
  ⟨3, 2531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 423 * p = q + 1 :=
  ⟨5, 4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 424 * p = q + 1 :=
  ⟨3, 2543, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 425 * p = q + 1 :=
  ⟨2, 1699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 426 * p = q + 1 :=
  ⟨5, 4259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 427 * p = q + 1 :=
  ⟨43, 36721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 428 * p = q + 1 :=
  ⟨17, 14551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 429 * p = q + 1 :=
  ⟨5, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 430 * p = q + 1 :=
  ⟨3, 2579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 431 * p = q + 1 :=
  ⟨2, 1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 432 * p = q + 1 :=
  ⟨3, 2591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 433 * p = q + 1 :=
  ⟨13, 11257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 434 * p = q + 1 :=
  ⟨5, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 435 * p = q + 1 :=
  ⟨3, 2609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 436 * p = q + 1 :=
  ⟨19, 16567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 437 * p = q + 1 :=
  ⟨2, 1747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 438 * p = q + 1 :=
  ⟨7, 6131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 439 * p = q + 1 :=
  ⟨3, 2633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 440 * p = q + 1 :=
  ⟨2, 1759, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 441 * p = q + 1 :=
  ⟨5, 4409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 442 * p = q + 1 :=
  ⟨13, 11491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 443 * p = q + 1 :=
  ⟨3, 2657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 444 * p = q + 1 :=
  ⟨3, 2663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 445 * p = q + 1 :=
  ⟨7, 6229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 446 * p = q + 1 :=
  ⟨2, 1783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 447 * p = q + 1 :=
  ⟨2, 1787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 448 * p = q + 1 :=
  ⟨3, 2687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 449 * p = q + 1 :=
  ⟨3, 2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 450 * p = q + 1 :=
  ⟨3, 2699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_301_320 (a : ℕ) (hlo : 301 ≤ a) (hhi : a ≤ 320) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_321_340 (a : ℕ) (hlo : 321 ≤ a) (hhi : a ≤ 340) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_341_360 (a : ℕ) (hlo : 341 ≤ a) (hhi : a ≤ 360) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_361_380 (a : ℕ) (hlo : 361 ≤ a) (hhi : a ≤ 380) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_381_400 (a : ℕ) (hlo : 381 ≤ a) (hhi : a ≤ 400) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_401_420 (a : ℕ) (hlo : 401 ≤ a) (hhi : a ≤ 420) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_421_440 (a : ℕ) (hlo : 421 ≤ a) (hhi : a ≤ 440) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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
private theorem exists_block_441_450 (a : ℕ) (hlo : 441 ≤ a) (hhi : a ≤ 450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  interval_cases a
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

private theorem exists_of_range (a : ℕ) (hn : 300 < a) (hN : a ≤ 450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1 := by
  rcases Nat.lt_or_ge a 321 with h321 | h321
  · exact exists_block_301_320 a (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge a 341 with h341 | h341
  · exact exists_block_321_340 a h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge a 361 with h361 | h361
  · exact exists_block_341_360 a h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge a 381 with h381 | h381
  · exact exists_block_361_380 a h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge a 401 with h401 | h401
  · exact exists_block_381_400 a h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge a 421 with h421 | h421
  · exact exists_block_401_420 a h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge a 441 with h441 | h441
  · exact exists_block_421_440 a h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 a h441 hN

def H1 : Prop :=
  ∀ a : ℕ, 300 < a → a ≤ 450 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1

def H2 : Prop :=
  ∀ a : ℕ, 450 < a → 0 < a → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * a * p = q + 1

theorem H1_holds : H1 := by
  intro a hn hN
  exact exists_of_range a hn hN

theorem main : H1 → H2 → OMA.R_oeis_a307368_R1.H2 := by
  intro h1 h2 a hl h0
  rcases Nat.lt_or_ge 450 a with h | h
  · exact h2 a h h0
  · exact h1 a hl h

end OMA.R_oeis_a307368_R1_H2_R1
