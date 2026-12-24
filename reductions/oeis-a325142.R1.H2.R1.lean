import OMAReductions.R_oeis_a325142_R1
import Mathlib

/-
  Every n with 300 < n ≤ 500 has an explicit centered Goldbach partition of 2n:
  both n - k and n + k are prime for a concrete k recorded below (k = 0 when n itself
  is prime). The leftover is the same existence claim for every n > 500.
-/

namespace OMA.R_oeis_a325142_R1_H2_R1

private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num

private theorem exists_301 : ∃ k : ℕ, (301 - k).Prime ∧ (301 + k).Prime :=
  ⟨30, prime_271, prime_331⟩
private theorem exists_302 : ∃ k : ℕ, (302 - k).Prime ∧ (302 + k).Prime :=
  ⟨9, prime_293, prime_311⟩
private theorem exists_303 : ∃ k : ℕ, (303 - k).Prime ∧ (303 + k).Prime :=
  ⟨10, prime_293, prime_313⟩
private theorem exists_304 : ∃ k : ℕ, (304 - k).Prime ∧ (304 + k).Prime :=
  ⟨27, prime_277, prime_331⟩
private theorem exists_305 : ∃ k : ℕ, (305 - k).Prime ∧ (305 + k).Prime :=
  ⟨12, prime_293, prime_317⟩
private theorem exists_306 : ∃ k : ℕ, (306 - k).Prime ∧ (306 + k).Prime :=
  ⟨25, prime_281, prime_331⟩
private theorem exists_307 : ∃ k : ℕ, (307 - k).Prime ∧ (307 + k).Prime :=
  ⟨0, prime_307, prime_307⟩
private theorem exists_308 : ∃ k : ℕ, (308 - k).Prime ∧ (308 + k).Prime :=
  ⟨39, prime_269, prime_347⟩
private theorem exists_309 : ∃ k : ℕ, (309 - k).Prime ∧ (309 + k).Prime :=
  ⟨2, prime_307, prime_311⟩
private theorem exists_310 : ∃ k : ℕ, (310 - k).Prime ∧ (310 + k).Prime :=
  ⟨3, prime_307, prime_313⟩
private theorem exists_311 : ∃ k : ℕ, (311 - k).Prime ∧ (311 + k).Prime :=
  ⟨0, prime_311, prime_311⟩
private theorem exists_312 : ∃ k : ℕ, (312 - k).Prime ∧ (312 + k).Prime :=
  ⟨1, prime_311, prime_313⟩
private theorem exists_313 : ∃ k : ℕ, (313 - k).Prime ∧ (313 + k).Prime :=
  ⟨0, prime_313, prime_313⟩
private theorem exists_314 : ∃ k : ℕ, (314 - k).Prime ∧ (314 + k).Prime :=
  ⟨3, prime_311, prime_317⟩
private theorem exists_315 : ∃ k : ℕ, (315 - k).Prime ∧ (315 + k).Prime :=
  ⟨2, prime_313, prime_317⟩
private theorem exists_316 : ∃ k : ℕ, (316 - k).Prime ∧ (316 + k).Prime :=
  ⟨33, prime_283, prime_349⟩
private theorem exists_317 : ∃ k : ℕ, (317 - k).Prime ∧ (317 + k).Prime :=
  ⟨0, prime_317, prime_317⟩
private theorem exists_318 : ∃ k : ℕ, (318 - k).Prime ∧ (318 + k).Prime :=
  ⟨35, prime_283, prime_353⟩
private theorem exists_319 : ∃ k : ℕ, (319 - k).Prime ∧ (319 + k).Prime :=
  ⟨12, prime_307, prime_331⟩
private theorem exists_320 : ∃ k : ℕ, (320 - k).Prime ∧ (320 + k).Prime :=
  ⟨27, prime_293, prime_347⟩
private theorem exists_321 : ∃ k : ℕ, (321 - k).Prime ∧ (321 + k).Prime :=
  ⟨10, prime_311, prime_331⟩
private theorem exists_322 : ∃ k : ℕ, (322 - k).Prime ∧ (322 + k).Prime :=
  ⟨9, prime_313, prime_331⟩
private theorem exists_323 : ∃ k : ℕ, (323 - k).Prime ∧ (323 + k).Prime :=
  ⟨30, prime_293, prime_353⟩
private theorem exists_324 : ∃ k : ℕ, (324 - k).Prime ∧ (324 + k).Prime :=
  ⟨7, prime_317, prime_331⟩
private theorem exists_325 : ∃ k : ℕ, (325 - k).Prime ∧ (325 + k).Prime :=
  ⟨12, prime_313, prime_337⟩
private theorem exists_326 : ∃ k : ℕ, (326 - k).Prime ∧ (326 + k).Prime :=
  ⟨33, prime_293, prime_359⟩
private theorem exists_327 : ∃ k : ℕ, (327 - k).Prime ∧ (327 + k).Prime :=
  ⟨10, prime_317, prime_337⟩
private theorem exists_328 : ∃ k : ℕ, (328 - k).Prime ∧ (328 + k).Prime :=
  ⟨21, prime_307, prime_349⟩
private theorem exists_329 : ∃ k : ℕ, (329 - k).Prime ∧ (329 + k).Prime :=
  ⟨18, prime_311, prime_347⟩
private theorem exists_330 : ∃ k : ℕ, (330 - k).Prime ∧ (330 + k).Prime :=
  ⟨17, prime_313, prime_347⟩
private theorem exists_331 : ∃ k : ℕ, (331 - k).Prime ∧ (331 + k).Prime :=
  ⟨0, prime_331, prime_331⟩
private theorem exists_332 : ∃ k : ℕ, (332 - k).Prime ∧ (332 + k).Prime :=
  ⟨15, prime_317, prime_347⟩
private theorem exists_333 : ∃ k : ℕ, (333 - k).Prime ∧ (333 + k).Prime :=
  ⟨16, prime_317, prime_349⟩
private theorem exists_334 : ∃ k : ℕ, (334 - k).Prime ∧ (334 + k).Prime :=
  ⟨3, prime_331, prime_337⟩
private theorem exists_335 : ∃ k : ℕ, (335 - k).Prime ∧ (335 + k).Prime :=
  ⟨18, prime_317, prime_353⟩
private theorem exists_336 : ∃ k : ℕ, (336 - k).Prime ∧ (336 + k).Prime :=
  ⟨23, prime_313, prime_359⟩
private theorem exists_337 : ∃ k : ℕ, (337 - k).Prime ∧ (337 + k).Prime :=
  ⟨0, prime_337, prime_337⟩
private theorem exists_338 : ∃ k : ℕ, (338 - k).Prime ∧ (338 + k).Prime :=
  ⟨21, prime_317, prime_359⟩
private theorem exists_339 : ∃ k : ℕ, (339 - k).Prime ∧ (339 + k).Prime :=
  ⟨8, prime_331, prime_347⟩
private theorem exists_340 : ∃ k : ℕ, (340 - k).Prime ∧ (340 + k).Prime :=
  ⟨9, prime_331, prime_349⟩
private theorem exists_341 : ∃ k : ℕ, (341 - k).Prime ∧ (341 + k).Prime :=
  ⟨48, prime_293, prime_389⟩
private theorem exists_342 : ∃ k : ℕ, (342 - k).Prime ∧ (342 + k).Prime :=
  ⟨5, prime_337, prime_347⟩
private theorem exists_343 : ∃ k : ℕ, (343 - k).Prime ∧ (343 + k).Prime :=
  ⟨6, prime_337, prime_349⟩
private theorem exists_344 : ∃ k : ℕ, (344 - k).Prime ∧ (344 + k).Prime :=
  ⟨75, prime_269, prime_419⟩
private theorem exists_345 : ∃ k : ℕ, (345 - k).Prime ∧ (345 + k).Prime :=
  ⟨8, prime_337, prime_353⟩
private theorem exists_346 : ∃ k : ℕ, (346 - k).Prime ∧ (346 + k).Prime :=
  ⟨33, prime_313, prime_379⟩
private theorem exists_347 : ∃ k : ℕ, (347 - k).Prime ∧ (347 + k).Prime :=
  ⟨0, prime_347, prime_347⟩
private theorem exists_348 : ∃ k : ℕ, (348 - k).Prime ∧ (348 + k).Prime :=
  ⟨1, prime_347, prime_349⟩
private theorem exists_349 : ∃ k : ℕ, (349 - k).Prime ∧ (349 + k).Prime :=
  ⟨0, prime_349, prime_349⟩
private theorem exists_350 : ∃ k : ℕ, (350 - k).Prime ∧ (350 + k).Prime :=
  ⟨3, prime_347, prime_353⟩
private theorem exists_351 : ∃ k : ℕ, (351 - k).Prime ∧ (351 + k).Prime :=
  ⟨2, prime_349, prime_353⟩
private theorem exists_352 : ∃ k : ℕ, (352 - k).Prime ∧ (352 + k).Prime :=
  ⟨15, prime_337, prime_367⟩
private theorem exists_353 : ∃ k : ℕ, (353 - k).Prime ∧ (353 + k).Prime :=
  ⟨0, prime_353, prime_353⟩
private theorem exists_354 : ∃ k : ℕ, (354 - k).Prime ∧ (354 + k).Prime :=
  ⟨5, prime_349, prime_359⟩
private theorem exists_355 : ∃ k : ℕ, (355 - k).Prime ∧ (355 + k).Prime :=
  ⟨18, prime_337, prime_373⟩
private theorem exists_356 : ∃ k : ℕ, (356 - k).Prime ∧ (356 + k).Prime :=
  ⟨3, prime_353, prime_359⟩
private theorem exists_357 : ∃ k : ℕ, (357 - k).Prime ∧ (357 + k).Prime :=
  ⟨10, prime_347, prime_367⟩
private theorem exists_358 : ∃ k : ℕ, (358 - k).Prime ∧ (358 + k).Prime :=
  ⟨9, prime_349, prime_367⟩
private theorem exists_359 : ∃ k : ℕ, (359 - k).Prime ∧ (359 + k).Prime :=
  ⟨0, prime_359, prime_359⟩
private theorem exists_360 : ∃ k : ℕ, (360 - k).Prime ∧ (360 + k).Prime :=
  ⟨7, prime_353, prime_367⟩
private theorem exists_361 : ∃ k : ℕ, (361 - k).Prime ∧ (361 + k).Prime :=
  ⟨12, prime_349, prime_373⟩
private theorem exists_362 : ∃ k : ℕ, (362 - k).Prime ∧ (362 + k).Prime :=
  ⟨69, prime_293, prime_431⟩
private theorem exists_363 : ∃ k : ℕ, (363 - k).Prime ∧ (363 + k).Prime :=
  ⟨4, prime_359, prime_367⟩
private theorem exists_364 : ∃ k : ℕ, (364 - k).Prime ∧ (364 + k).Prime :=
  ⟨15, prime_349, prime_379⟩
private theorem exists_365 : ∃ k : ℕ, (365 - k).Prime ∧ (365 + k).Prime :=
  ⟨18, prime_347, prime_383⟩
private theorem exists_366 : ∃ k : ℕ, (366 - k).Prime ∧ (366 + k).Prime :=
  ⟨7, prime_359, prime_373⟩
private theorem exists_367 : ∃ k : ℕ, (367 - k).Prime ∧ (367 + k).Prime :=
  ⟨0, prime_367, prime_367⟩
private theorem exists_368 : ∃ k : ℕ, (368 - k).Prime ∧ (368 + k).Prime :=
  ⟨15, prime_353, prime_383⟩
private theorem exists_369 : ∃ k : ℕ, (369 - k).Prime ∧ (369 + k).Prime :=
  ⟨10, prime_359, prime_379⟩
private theorem exists_370 : ∃ k : ℕ, (370 - k).Prime ∧ (370 + k).Prime :=
  ⟨3, prime_367, prime_373⟩
private theorem exists_371 : ∃ k : ℕ, (371 - k).Prime ∧ (371 + k).Prime :=
  ⟨12, prime_359, prime_383⟩
private theorem exists_372 : ∃ k : ℕ, (372 - k).Prime ∧ (372 + k).Prime :=
  ⟨25, prime_347, prime_397⟩
private theorem exists_373 : ∃ k : ℕ, (373 - k).Prime ∧ (373 + k).Prime :=
  ⟨0, prime_373, prime_373⟩
private theorem exists_374 : ∃ k : ℕ, (374 - k).Prime ∧ (374 + k).Prime :=
  ⟨15, prime_359, prime_389⟩
private theorem exists_375 : ∃ k : ℕ, (375 - k).Prime ∧ (375 + k).Prime :=
  ⟨8, prime_367, prime_383⟩
private theorem exists_376 : ∃ k : ℕ, (376 - k).Prime ∧ (376 + k).Prime :=
  ⟨3, prime_373, prime_379⟩
private theorem exists_377 : ∃ k : ℕ, (377 - k).Prime ∧ (377 + k).Prime :=
  ⟨24, prime_353, prime_401⟩
private theorem exists_378 : ∃ k : ℕ, (378 - k).Prime ∧ (378 + k).Prime :=
  ⟨5, prime_373, prime_383⟩
private theorem exists_379 : ∃ k : ℕ, (379 - k).Prime ∧ (379 + k).Prime :=
  ⟨0, prime_379, prime_379⟩
private theorem exists_380 : ∃ k : ℕ, (380 - k).Prime ∧ (380 + k).Prime :=
  ⟨21, prime_359, prime_401⟩
private theorem exists_381 : ∃ k : ℕ, (381 - k).Prime ∧ (381 + k).Prime :=
  ⟨2, prime_379, prime_383⟩
private theorem exists_382 : ∃ k : ℕ, (382 - k).Prime ∧ (382 + k).Prime :=
  ⟨15, prime_367, prime_397⟩
private theorem exists_383 : ∃ k : ℕ, (383 - k).Prime ∧ (383 + k).Prime :=
  ⟨0, prime_383, prime_383⟩
private theorem exists_384 : ∃ k : ℕ, (384 - k).Prime ∧ (384 + k).Prime :=
  ⟨5, prime_379, prime_389⟩
private theorem exists_385 : ∃ k : ℕ, (385 - k).Prime ∧ (385 + k).Prime :=
  ⟨12, prime_373, prime_397⟩
private theorem exists_386 : ∃ k : ℕ, (386 - k).Prime ∧ (386 + k).Prime :=
  ⟨3, prime_383, prime_389⟩
private theorem exists_387 : ∃ k : ℕ, (387 - k).Prime ∧ (387 + k).Prime :=
  ⟨14, prime_373, prime_401⟩
private theorem exists_388 : ∃ k : ℕ, (388 - k).Prime ∧ (388 + k).Prime :=
  ⟨9, prime_379, prime_397⟩
private theorem exists_389 : ∃ k : ℕ, (389 - k).Prime ∧ (389 + k).Prime :=
  ⟨0, prime_389, prime_389⟩
private theorem exists_390 : ∃ k : ℕ, (390 - k).Prime ∧ (390 + k).Prime :=
  ⟨7, prime_383, prime_397⟩
private theorem exists_391 : ∃ k : ℕ, (391 - k).Prime ∧ (391 + k).Prime :=
  ⟨18, prime_373, prime_409⟩
private theorem exists_392 : ∃ k : ℕ, (392 - k).Prime ∧ (392 + k).Prime :=
  ⟨9, prime_383, prime_401⟩
private theorem exists_393 : ∃ k : ℕ, (393 - k).Prime ∧ (393 + k).Prime :=
  ⟨4, prime_389, prime_397⟩
private theorem exists_394 : ∃ k : ℕ, (394 - k).Prime ∧ (394 + k).Prime :=
  ⟨15, prime_379, prime_409⟩
private theorem exists_395 : ∃ k : ℕ, (395 - k).Prime ∧ (395 + k).Prime :=
  ⟨6, prime_389, prime_401⟩
private theorem exists_396 : ∃ k : ℕ, (396 - k).Prime ∧ (396 + k).Prime :=
  ⟨13, prime_383, prime_409⟩
private theorem exists_397 : ∃ k : ℕ, (397 - k).Prime ∧ (397 + k).Prime :=
  ⟨0, prime_397, prime_397⟩
private theorem exists_398 : ∃ k : ℕ, (398 - k).Prime ∧ (398 + k).Prime :=
  ⟨45, prime_353, prime_443⟩
private theorem exists_399 : ∃ k : ℕ, (399 - k).Prime ∧ (399 + k).Prime :=
  ⟨2, prime_397, prime_401⟩
private theorem exists_400 : ∃ k : ℕ, (400 - k).Prime ∧ (400 + k).Prime :=
  ⟨21, prime_379, prime_421⟩
private theorem exists_401 : ∃ k : ℕ, (401 - k).Prime ∧ (401 + k).Prime :=
  ⟨0, prime_401, prime_401⟩
private theorem exists_402 : ∃ k : ℕ, (402 - k).Prime ∧ (402 + k).Prime :=
  ⟨19, prime_383, prime_421⟩
private theorem exists_403 : ∃ k : ℕ, (403 - k).Prime ∧ (403 + k).Prime :=
  ⟨6, prime_397, prime_409⟩
private theorem exists_404 : ∃ k : ℕ, (404 - k).Prime ∧ (404 + k).Prime :=
  ⟨15, prime_389, prime_419⟩
private theorem exists_405 : ∃ k : ℕ, (405 - k).Prime ∧ (405 + k).Prime :=
  ⟨4, prime_401, prime_409⟩
private theorem exists_406 : ∃ k : ℕ, (406 - k).Prime ∧ (406 + k).Prime :=
  ⟨27, prime_379, prime_433⟩
private theorem exists_407 : ∃ k : ℕ, (407 - k).Prime ∧ (407 + k).Prime :=
  ⟨24, prime_383, prime_431⟩
private theorem exists_408 : ∃ k : ℕ, (408 - k).Prime ∧ (408 + k).Prime :=
  ⟨11, prime_397, prime_419⟩
private theorem exists_409 : ∃ k : ℕ, (409 - k).Prime ∧ (409 + k).Prime :=
  ⟨0, prime_409, prime_409⟩
private theorem exists_410 : ∃ k : ℕ, (410 - k).Prime ∧ (410 + k).Prime :=
  ⟨9, prime_401, prime_419⟩
private theorem exists_411 : ∃ k : ℕ, (411 - k).Prime ∧ (411 + k).Prime :=
  ⟨10, prime_401, prime_421⟩
private theorem exists_412 : ∃ k : ℕ, (412 - k).Prime ∧ (412 + k).Prime :=
  ⟨45, prime_367, prime_457⟩
private theorem exists_413 : ∃ k : ℕ, (413 - k).Prime ∧ (413 + k).Prime :=
  ⟨30, prime_383, prime_443⟩
private theorem exists_414 : ∃ k : ℕ, (414 - k).Prime ∧ (414 + k).Prime :=
  ⟨5, prime_409, prime_419⟩
private theorem exists_415 : ∃ k : ℕ, (415 - k).Prime ∧ (415 + k).Prime :=
  ⟨6, prime_409, prime_421⟩
private theorem exists_416 : ∃ k : ℕ, (416 - k).Prime ∧ (416 + k).Prime :=
  ⟨15, prime_401, prime_431⟩
private theorem exists_417 : ∃ k : ℕ, (417 - k).Prime ∧ (417 + k).Prime :=
  ⟨16, prime_401, prime_433⟩
private theorem exists_418 : ∃ k : ℕ, (418 - k).Prime ∧ (418 + k).Prime :=
  ⟨21, prime_397, prime_439⟩
private theorem exists_419 : ∃ k : ℕ, (419 - k).Prime ∧ (419 + k).Prime :=
  ⟨0, prime_419, prime_419⟩
private theorem exists_420 : ∃ k : ℕ, (420 - k).Prime ∧ (420 + k).Prime :=
  ⟨1, prime_419, prime_421⟩
private theorem exists_421 : ∃ k : ℕ, (421 - k).Prime ∧ (421 + k).Prime :=
  ⟨0, prime_421, prime_421⟩
private theorem exists_422 : ∃ k : ℕ, (422 - k).Prime ∧ (422 + k).Prime :=
  ⟨21, prime_401, prime_443⟩
private theorem exists_423 : ∃ k : ℕ, (423 - k).Prime ∧ (423 + k).Prime :=
  ⟨26, prime_397, prime_449⟩
private theorem exists_424 : ∃ k : ℕ, (424 - k).Prime ∧ (424 + k).Prime :=
  ⟨15, prime_409, prime_439⟩
private theorem exists_425 : ∃ k : ℕ, (425 - k).Prime ∧ (425 + k).Prime :=
  ⟨6, prime_419, prime_431⟩
private theorem exists_426 : ∃ k : ℕ, (426 - k).Prime ∧ (426 + k).Prime :=
  ⟨5, prime_421, prime_431⟩
private theorem exists_427 : ∃ k : ℕ, (427 - k).Prime ∧ (427 + k).Prime :=
  ⟨6, prime_421, prime_433⟩
private theorem exists_428 : ∃ k : ℕ, (428 - k).Prime ∧ (428 + k).Prime :=
  ⟨39, prime_389, prime_467⟩
private theorem exists_429 : ∃ k : ℕ, (429 - k).Prime ∧ (429 + k).Prime :=
  ⟨10, prime_419, prime_439⟩
private theorem exists_430 : ∃ k : ℕ, (430 - k).Prime ∧ (430 + k).Prime :=
  ⟨9, prime_421, prime_439⟩
private theorem exists_431 : ∃ k : ℕ, (431 - k).Prime ∧ (431 + k).Prime :=
  ⟨0, prime_431, prime_431⟩
private theorem exists_432 : ∃ k : ℕ, (432 - k).Prime ∧ (432 + k).Prime :=
  ⟨1, prime_431, prime_433⟩
private theorem exists_433 : ∃ k : ℕ, (433 - k).Prime ∧ (433 + k).Prime :=
  ⟨0, prime_433, prime_433⟩
private theorem exists_434 : ∃ k : ℕ, (434 - k).Prime ∧ (434 + k).Prime :=
  ⟨15, prime_419, prime_449⟩
private theorem exists_435 : ∃ k : ℕ, (435 - k).Prime ∧ (435 + k).Prime :=
  ⟨4, prime_431, prime_439⟩
private theorem exists_436 : ∃ k : ℕ, (436 - k).Prime ∧ (436 + k).Prime :=
  ⟨3, prime_433, prime_439⟩
private theorem exists_437 : ∃ k : ℕ, (437 - k).Prime ∧ (437 + k).Prime :=
  ⟨6, prime_431, prime_443⟩
private theorem exists_438 : ∃ k : ℕ, (438 - k).Prime ∧ (438 + k).Prime :=
  ⟨5, prime_433, prime_443⟩
private theorem exists_439 : ∃ k : ℕ, (439 - k).Prime ∧ (439 + k).Prime :=
  ⟨0, prime_439, prime_439⟩
private theorem exists_440 : ∃ k : ℕ, (440 - k).Prime ∧ (440 + k).Prime :=
  ⟨9, prime_431, prime_449⟩
private theorem exists_441 : ∃ k : ℕ, (441 - k).Prime ∧ (441 + k).Prime :=
  ⟨2, prime_439, prime_443⟩
private theorem exists_442 : ∃ k : ℕ, (442 - k).Prime ∧ (442 + k).Prime :=
  ⟨21, prime_421, prime_463⟩
private theorem exists_443 : ∃ k : ℕ, (443 - k).Prime ∧ (443 + k).Prime :=
  ⟨0, prime_443, prime_443⟩
private theorem exists_444 : ∃ k : ℕ, (444 - k).Prime ∧ (444 + k).Prime :=
  ⟨5, prime_439, prime_449⟩
private theorem exists_445 : ∃ k : ℕ, (445 - k).Prime ∧ (445 + k).Prime :=
  ⟨12, prime_433, prime_457⟩
private theorem exists_446 : ∃ k : ℕ, (446 - k).Prime ∧ (446 + k).Prime :=
  ⟨3, prime_443, prime_449⟩
private theorem exists_447 : ∃ k : ℕ, (447 - k).Prime ∧ (447 + k).Prime :=
  ⟨14, prime_433, prime_461⟩
private theorem exists_448 : ∃ k : ℕ, (448 - k).Prime ∧ (448 + k).Prime :=
  ⟨9, prime_439, prime_457⟩
private theorem exists_449 : ∃ k : ℕ, (449 - k).Prime ∧ (449 + k).Prime :=
  ⟨0, prime_449, prime_449⟩
private theorem exists_450 : ∃ k : ℕ, (450 - k).Prime ∧ (450 + k).Prime :=
  ⟨7, prime_443, prime_457⟩
private theorem exists_451 : ∃ k : ℕ, (451 - k).Prime ∧ (451 + k).Prime :=
  ⟨12, prime_439, prime_463⟩
private theorem exists_452 : ∃ k : ℕ, (452 - k).Prime ∧ (452 + k).Prime :=
  ⟨9, prime_443, prime_461⟩
private theorem exists_453 : ∃ k : ℕ, (453 - k).Prime ∧ (453 + k).Prime :=
  ⟨4, prime_449, prime_457⟩
private theorem exists_454 : ∃ k : ℕ, (454 - k).Prime ∧ (454 + k).Prime :=
  ⟨33, prime_421, prime_487⟩
private theorem exists_455 : ∃ k : ℕ, (455 - k).Prime ∧ (455 + k).Prime :=
  ⟨6, prime_449, prime_461⟩
private theorem exists_456 : ∃ k : ℕ, (456 - k).Prime ∧ (456 + k).Prime :=
  ⟨7, prime_449, prime_463⟩
private theorem exists_457 : ∃ k : ℕ, (457 - k).Prime ∧ (457 + k).Prime :=
  ⟨0, prime_457, prime_457⟩
private theorem exists_458 : ∃ k : ℕ, (458 - k).Prime ∧ (458 + k).Prime :=
  ⟨9, prime_449, prime_467⟩
private theorem exists_459 : ∃ k : ℕ, (459 - k).Prime ∧ (459 + k).Prime :=
  ⟨2, prime_457, prime_461⟩
private theorem exists_460 : ∃ k : ℕ, (460 - k).Prime ∧ (460 + k).Prime :=
  ⟨3, prime_457, prime_463⟩
private theorem exists_461 : ∃ k : ℕ, (461 - k).Prime ∧ (461 + k).Prime :=
  ⟨0, prime_461, prime_461⟩
private theorem exists_462 : ∃ k : ℕ, (462 - k).Prime ∧ (462 + k).Prime :=
  ⟨1, prime_461, prime_463⟩
private theorem exists_463 : ∃ k : ℕ, (463 - k).Prime ∧ (463 + k).Prime :=
  ⟨0, prime_463, prime_463⟩
private theorem exists_464 : ∃ k : ℕ, (464 - k).Prime ∧ (464 + k).Prime :=
  ⟨3, prime_461, prime_467⟩
private theorem exists_465 : ∃ k : ℕ, (465 - k).Prime ∧ (465 + k).Prime :=
  ⟨2, prime_463, prime_467⟩
private theorem exists_466 : ∃ k : ℕ, (466 - k).Prime ∧ (466 + k).Prime :=
  ⟨33, prime_433, prime_499⟩
private theorem exists_467 : ∃ k : ℕ, (467 - k).Prime ∧ (467 + k).Prime :=
  ⟨0, prime_467, prime_467⟩
private theorem exists_468 : ∃ k : ℕ, (468 - k).Prime ∧ (468 + k).Prime :=
  ⟨11, prime_457, prime_479⟩
private theorem exists_469 : ∃ k : ℕ, (469 - k).Prime ∧ (469 + k).Prime :=
  ⟨30, prime_439, prime_499⟩
private theorem exists_470 : ∃ k : ℕ, (470 - k).Prime ∧ (470 + k).Prime :=
  ⟨9, prime_461, prime_479⟩
private theorem exists_471 : ∃ k : ℕ, (471 - k).Prime ∧ (471 + k).Prime :=
  ⟨8, prime_463, prime_479⟩
private theorem exists_472 : ∃ k : ℕ, (472 - k).Prime ∧ (472 + k).Prime :=
  ⟨15, prime_457, prime_487⟩
private theorem exists_473 : ∃ k : ℕ, (473 - k).Prime ∧ (473 + k).Prime :=
  ⟨6, prime_467, prime_479⟩
private theorem exists_474 : ∃ k : ℕ, (474 - k).Prime ∧ (474 + k).Prime :=
  ⟨13, prime_461, prime_487⟩
private theorem exists_475 : ∃ k : ℕ, (475 - k).Prime ∧ (475 + k).Prime :=
  ⟨12, prime_463, prime_487⟩
private theorem exists_476 : ∃ k : ℕ, (476 - k).Prime ∧ (476 + k).Prime :=
  ⟨15, prime_461, prime_491⟩
private theorem exists_477 : ∃ k : ℕ, (477 - k).Prime ∧ (477 + k).Prime :=
  ⟨10, prime_467, prime_487⟩
private theorem exists_478 : ∃ k : ℕ, (478 - k).Prime ∧ (478 + k).Prime :=
  ⟨21, prime_457, prime_499⟩
private theorem exists_479 : ∃ k : ℕ, (479 - k).Prime ∧ (479 + k).Prime :=
  ⟨0, prime_479, prime_479⟩
private theorem exists_480 : ∃ k : ℕ, (480 - k).Prime ∧ (480 + k).Prime :=
  ⟨19, prime_461, prime_499⟩
private theorem exists_481 : ∃ k : ℕ, (481 - k).Prime ∧ (481 + k).Prime :=
  ⟨18, prime_463, prime_499⟩
private theorem exists_482 : ∃ k : ℕ, (482 - k).Prime ∧ (482 + k).Prime :=
  ⟨21, prime_461, prime_503⟩
private theorem exists_483 : ∃ k : ℕ, (483 - k).Prime ∧ (483 + k).Prime :=
  ⟨4, prime_479, prime_487⟩
private theorem exists_484 : ∃ k : ℕ, (484 - k).Prime ∧ (484 + k).Prime :=
  ⟨63, prime_421, prime_547⟩
private theorem exists_485 : ∃ k : ℕ, (485 - k).Prime ∧ (485 + k).Prime :=
  ⟨6, prime_479, prime_491⟩
private theorem exists_486 : ∃ k : ℕ, (486 - k).Prime ∧ (486 + k).Prime :=
  ⟨23, prime_463, prime_509⟩
private theorem exists_487 : ∃ k : ℕ, (487 - k).Prime ∧ (487 + k).Prime :=
  ⟨0, prime_487, prime_487⟩
private theorem exists_488 : ∃ k : ℕ, (488 - k).Prime ∧ (488 + k).Prime :=
  ⟨21, prime_467, prime_509⟩
private theorem exists_489 : ∃ k : ℕ, (489 - k).Prime ∧ (489 + k).Prime :=
  ⟨2, prime_487, prime_491⟩
private theorem exists_490 : ∃ k : ℕ, (490 - k).Prime ∧ (490 + k).Prime :=
  ⟨33, prime_457, prime_523⟩
private theorem exists_491 : ∃ k : ℕ, (491 - k).Prime ∧ (491 + k).Prime :=
  ⟨0, prime_491, prime_491⟩
private theorem exists_492 : ∃ k : ℕ, (492 - k).Prime ∧ (492 + k).Prime :=
  ⟨29, prime_463, prime_521⟩
private theorem exists_493 : ∃ k : ℕ, (493 - k).Prime ∧ (493 + k).Prime :=
  ⟨6, prime_487, prime_499⟩
private theorem exists_494 : ∃ k : ℕ, (494 - k).Prime ∧ (494 + k).Prime :=
  ⟨15, prime_479, prime_509⟩
private theorem exists_495 : ∃ k : ℕ, (495 - k).Prime ∧ (495 + k).Prime :=
  ⟨4, prime_491, prime_499⟩
private theorem exists_496 : ∃ k : ℕ, (496 - k).Prime ∧ (496 + k).Prime :=
  ⟨75, prime_421, prime_571⟩
private theorem exists_497 : ∃ k : ℕ, (497 - k).Prime ∧ (497 + k).Prime :=
  ⟨6, prime_491, prime_503⟩
private theorem exists_498 : ∃ k : ℕ, (498 - k).Prime ∧ (498 + k).Prime :=
  ⟨11, prime_487, prime_509⟩
private theorem exists_499 : ∃ k : ℕ, (499 - k).Prime ∧ (499 + k).Prime :=
  ⟨0, prime_499, prime_499⟩
private theorem exists_500 : ∃ k : ℕ, (500 - k).Prime ∧ (500 + k).Prime :=
  ⟨9, prime_491, prime_509⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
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
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  interval_cases n
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500

private theorem exists_of_range {n : ℕ} (hn : 300 < n) (hN : n ≤ 500) :
    ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 500 := hN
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
  rcases Nat.lt_or_ge n 461 with hcut461 | hcut461
  · exact exists_block_441_460 n hcut441 (Nat.lt_succ_iff.mp hcut461)
  rcases Nat.lt_or_ge n 481 with hcut481 | hcut481
  · exact exists_block_461_480 n hcut461 (Nat.lt_succ_iff.mp hcut481)
  exact exists_block_481_500 n hcut481 hhi

/-- Centered Goldbach partitions exist for every n in (300, 500]. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 500 → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

/-- Centered Goldbach partitions exist for every n > 500. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → 2 ≤ n → ∃ k : ℕ, (n - k).Prime ∧ (n + k).Prime

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a325142_R1.H2 := by
  intro h1 h2 n hn hn2
  rcases le_or_gt n 500 with hN | hN
  · exact h1 n hn hN hn2
  · exact h2 n hN hn2

end OMA.R_oeis_a325142_R1_H2_R1
