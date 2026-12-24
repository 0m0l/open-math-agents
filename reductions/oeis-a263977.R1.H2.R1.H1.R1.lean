import OMAReductions.R_oeis_a263977_R1_H2_R1
import Mathlib

/-
  Every even d with 300 < d ≤ 600 has t > 1 and prime p with (d*t)^2 + p^2 prime.
  The leftover is every even d > 600.
-/

namespace OMA.R_oeis_a263977_R1_H2_R1_H1_R1

private theorem exists_301 (he : Even 301) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((301 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_302 (_ : Even 302) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((302 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((303 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_304 (_ : Even 304) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((304 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((305 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_306 (_ : Even 306) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((306 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((307 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_308 (_ : Even 308) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((308 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((309 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_310 (_ : Even 310) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((310 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((311 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_312 (_ : Even 312) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((312 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((313 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_314 (_ : Even 314) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((314 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((315 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_316 (_ : Even 316) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((316 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((317 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_318 (_ : Even 318) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((318 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((319 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_320 (_ : Even 320) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((320 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((321 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_322 (_ : Even 322) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((322 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((323 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_324 (_ : Even 324) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((324 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((325 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_326 (_ : Even 326) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((326 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((327 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_328 (_ : Even 328) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((328 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((329 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_330 (_ : Even 330) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((330 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((331 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_332 (_ : Even 332) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((332 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((333 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_334 (_ : Even 334) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((334 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((335 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_336 (_ : Even 336) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((336 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((337 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_338 (_ : Even 338) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((338 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((339 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_340 (_ : Even 340) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((340 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((341 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_342 (_ : Even 342) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((342 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((343 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_344 (_ : Even 344) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((344 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((345 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_346 (_ : Even 346) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((346 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((347 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_348 (_ : Even 348) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((348 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((349 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_350 (_ : Even 350) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((350 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (he : Even 351) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((351 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_352 (_ : Even 352) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((352 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : Even 353) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((353 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_354 (_ : Even 354) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((354 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (he : Even 355) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((355 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_356 (_ : Even 356) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((356 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : Even 357) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((357 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_358 (_ : Even 358) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((358 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : Even 359) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((359 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_360 (_ : Even 360) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((360 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (he : Even 361) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((361 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_362 (_ : Even 362) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((362 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : Even 363) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((363 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_364 (_ : Even 364) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((364 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (he : Even 365) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((365 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_366 (_ : Even 366) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((366 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (he : Even 367) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((367 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_368 (_ : Even 368) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((368 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (he : Even 369) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((369 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_370 (_ : Even 370) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((370 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (he : Even 371) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((371 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_372 (_ : Even 372) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((372 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (he : Even 373) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((373 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_374 (_ : Even 374) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((374 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (he : Even 375) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((375 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_376 (_ : Even 376) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((376 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (he : Even 377) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((377 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_378 (_ : Even 378) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((378 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (he : Even 379) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((379 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_380 (_ : Even 380) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((380 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (he : Even 381) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((381 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_382 (_ : Even 382) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((382 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (he : Even 383) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((383 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_384 (_ : Even 384) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((384 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (he : Even 385) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((385 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_386 (_ : Even 386) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((386 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (he : Even 387) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((387 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_388 (_ : Even 388) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((388 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (he : Even 389) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((389 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_390 (_ : Even 390) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((390 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (he : Even 391) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((391 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_392 (_ : Even 392) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((392 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (he : Even 393) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((393 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_394 (_ : Even 394) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((394 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (he : Even 395) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((395 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_396 (_ : Even 396) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((396 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (he : Even 397) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((397 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_398 (_ : Even 398) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((398 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (he : Even 399) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((399 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_400 (_ : Even 400) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((400 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (he : Even 401) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((401 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_402 (_ : Even 402) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((402 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : Even 403) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((403 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_404 (_ : Even 404) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((404 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (he : Even 405) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((405 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_406 (_ : Even 406) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((406 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (he : Even 407) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((407 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_408 (_ : Even 408) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((408 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : Even 409) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((409 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_410 (_ : Even 410) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((410 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (he : Even 411) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((411 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_412 (_ : Even 412) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((412 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (he : Even 413) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((413 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_414 (_ : Even 414) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((414 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (he : Even 415) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((415 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_416 (_ : Even 416) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((416 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : Even 417) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((417 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_418 (_ : Even 418) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((418 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : Even 419) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((419 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_420 (_ : Even 420) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((420 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (he : Even 421) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((421 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_422 (_ : Even 422) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((422 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : Even 423) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((423 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_424 (_ : Even 424) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((424 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : Even 425) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((425 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_426 (_ : Even 426) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((426 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (he : Even 427) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((427 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_428 (_ : Even 428) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((428 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (he : Even 429) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((429 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_430 (_ : Even 430) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((430 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (he : Even 431) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((431 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_432 (_ : Even 432) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((432 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (he : Even 433) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((433 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_434 (_ : Even 434) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((434 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : Even 435) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((435 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_436 (_ : Even 436) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((436 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : Even 437) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((437 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_438 (_ : Even 438) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((438 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (he : Even 439) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((439 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_440 (_ : Even 440) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((440 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (he : Even 441) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((441 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_442 (_ : Even 442) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((442 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (he : Even 443) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((443 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_444 (_ : Even 444) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((444 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (he : Even 445) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((445 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_446 (_ : Even 446) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((446 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : Even 447) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((447 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_448 (_ : Even 448) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((448 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : Even 449) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((449 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_450 (_ : Even 450) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((450 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : Even 451) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((451 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_452 (_ : Even 452) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((452 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : Even 453) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((453 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_454 (_ : Even 454) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((454 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (he : Even 455) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((455 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_456 (_ : Even 456) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((456 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (he : Even 457) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((457 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_458 (_ : Even 458) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((458 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : Even 459) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((459 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_460 (_ : Even 460) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((460 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (he : Even 461) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((461 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_462 (_ : Even 462) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((462 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : Even 463) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((463 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_464 (_ : Even 464) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((464 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (he : Even 465) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((465 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_466 (_ : Even 466) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((466 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (he : Even 467) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((467 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_468 (_ : Even 468) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((468 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (he : Even 469) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((469 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_470 (_ : Even 470) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((470 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (he : Even 471) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((471 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_472 (_ : Even 472) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((472 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : Even 473) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((473 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_474 (_ : Even 474) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((474 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (he : Even 475) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((475 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_476 (_ : Even 476) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((476 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (he : Even 477) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((477 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_478 (_ : Even 478) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((478 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : Even 479) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((479 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_480 (_ : Even 480) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((480 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : Even 481) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((481 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_482 (_ : Even 482) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((482 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : Even 483) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((483 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_484 (_ : Even 484) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((484 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (he : Even 485) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((485 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_486 (_ : Even 486) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((486 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (he : Even 487) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((487 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_488 (_ : Even 488) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((488 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (he : Even 489) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((489 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_490 (_ : Even 490) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((490 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : Even 491) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((491 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_492 (_ : Even 492) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((492 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (he : Even 493) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((493 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_494 (_ : Even 494) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((494 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : Even 495) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((495 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_496 (_ : Even 496) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((496 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (he : Even 497) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((497 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_498 (_ : Even 498) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((498 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (he : Even 499) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((499 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_500 (_ : Even 500) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((500 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (he : Even 501) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((501 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_502 (_ : Even 502) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((502 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : Even 503) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((503 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_504 (_ : Even 504) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((504 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : Even 505) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((505 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_506 (_ : Even 506) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((506 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : Even 507) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((507 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_508 (_ : Even 508) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((508 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : Even 509) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((509 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_510 (_ : Even 510) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((510 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (he : Even 511) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((511 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_512 (_ : Even 512) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((512 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : Even 513) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((513 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_514 (_ : Even 514) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((514 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((515 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_516 (_ : Even 516) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((516 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (he : Even 517) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((517 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_518 (_ : Even 518) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((518 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((519 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_520 (_ : Even 520) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((520 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (he : Even 521) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((521 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_522 (_ : Even 522) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((522 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((523 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_524 (_ : Even 524) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((524 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((525 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_526 (_ : Even 526) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((526 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : Even 527) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((527 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_528 (_ : Even 528) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((528 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((529 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_530 (_ : Even 530) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((530 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((531 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_532 (_ : Even 532) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((532 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (he : Even 533) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((533 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_534 (_ : Even 534) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((534 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((535 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_536 (_ : Even 536) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((536 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((537 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_538 (_ : Even 538) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((538 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((539 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_540 (_ : Even 540) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((540 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((541 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_542 (_ : Even 542) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((542 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((543 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_544 (_ : Even 544) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((544 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : Even 545) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((545 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_546 (_ : Even 546) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((546 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (he : Even 547) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((547 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_548 (_ : Even 548) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((548 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((549 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_550 (_ : Even 550) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((550 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((551 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_552 (_ : Even 552) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((552 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : Even 553) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((553 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_554 (_ : Even 554) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((554 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((555 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_556 (_ : Even 556) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((556 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((557 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_558 (_ : Even 558) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((558 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((559 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_560 (_ : Even 560) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((560 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((561 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_562 (_ : Even 562) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((562 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : Even 563) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((563 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_564 (_ : Even 564) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((564 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((565 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_566 (_ : Even 566) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((566 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((567 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_568 (_ : Even 568) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((568 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((569 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_570 (_ : Even 570) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((570 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((571 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_572 (_ : Even 572) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((572 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((573 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_574 (_ : Even 574) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((574 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((575 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_576 (_ : Even 576) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((576 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (he : Even 577) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((577 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_578 (_ : Even 578) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((578 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((579 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_580 (_ : Even 580) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((580 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((581 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_582 (_ : Even 582) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((582 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (he : Even 583) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((583 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_584 (_ : Even 584) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((584 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((585 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_586 (_ : Even 586) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((586 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (he : Even 587) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((587 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_588 (_ : Even 588) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((588 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((589 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_590 (_ : Even 590) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((590 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((591 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_592 (_ : Even 592) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((592 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((593 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_594 (_ : Even 594) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((594 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (he : Even 595) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((595 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_596 (_ : Even 596) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((596 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((597 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_598 (_ : Even 598) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((598 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((599 * t) ^ 2 + p ^ 2).Prime := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_600 (_ : Even 600) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((600 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_301_320 (d : ℕ) (hlo : 301 ≤ d) (hhi : d ≤ 320) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
private theorem exists_block_321_340 (d : ℕ) (hlo : 321 ≤ d) (hhi : d ≤ 340) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
private theorem exists_block_341_360 (d : ℕ) (hlo : 341 ≤ d) (hhi : d ≤ 360) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he
  · exact exists_351 he
  · exact exists_352 he
  · exact exists_353 he
  · exact exists_354 he
  · exact exists_355 he
  · exact exists_356 he
  · exact exists_357 he
  · exact exists_358 he
  · exact exists_359 he
  · exact exists_360 he
private theorem exists_block_361_380 (d : ℕ) (hlo : 361 ≤ d) (hhi : d ≤ 380) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_361 he
  · exact exists_362 he
  · exact exists_363 he
  · exact exists_364 he
  · exact exists_365 he
  · exact exists_366 he
  · exact exists_367 he
  · exact exists_368 he
  · exact exists_369 he
  · exact exists_370 he
  · exact exists_371 he
  · exact exists_372 he
  · exact exists_373 he
  · exact exists_374 he
  · exact exists_375 he
  · exact exists_376 he
  · exact exists_377 he
  · exact exists_378 he
  · exact exists_379 he
  · exact exists_380 he
private theorem exists_block_381_400 (d : ℕ) (hlo : 381 ≤ d) (hhi : d ≤ 400) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_381 he
  · exact exists_382 he
  · exact exists_383 he
  · exact exists_384 he
  · exact exists_385 he
  · exact exists_386 he
  · exact exists_387 he
  · exact exists_388 he
  · exact exists_389 he
  · exact exists_390 he
  · exact exists_391 he
  · exact exists_392 he
  · exact exists_393 he
  · exact exists_394 he
  · exact exists_395 he
  · exact exists_396 he
  · exact exists_397 he
  · exact exists_398 he
  · exact exists_399 he
  · exact exists_400 he
private theorem exists_block_401_420 (d : ℕ) (hlo : 401 ≤ d) (hhi : d ≤ 420) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_401 he
  · exact exists_402 he
  · exact exists_403 he
  · exact exists_404 he
  · exact exists_405 he
  · exact exists_406 he
  · exact exists_407 he
  · exact exists_408 he
  · exact exists_409 he
  · exact exists_410 he
  · exact exists_411 he
  · exact exists_412 he
  · exact exists_413 he
  · exact exists_414 he
  · exact exists_415 he
  · exact exists_416 he
  · exact exists_417 he
  · exact exists_418 he
  · exact exists_419 he
  · exact exists_420 he
private theorem exists_block_421_440 (d : ℕ) (hlo : 421 ≤ d) (hhi : d ≤ 440) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_421 he
  · exact exists_422 he
  · exact exists_423 he
  · exact exists_424 he
  · exact exists_425 he
  · exact exists_426 he
  · exact exists_427 he
  · exact exists_428 he
  · exact exists_429 he
  · exact exists_430 he
  · exact exists_431 he
  · exact exists_432 he
  · exact exists_433 he
  · exact exists_434 he
  · exact exists_435 he
  · exact exists_436 he
  · exact exists_437 he
  · exact exists_438 he
  · exact exists_439 he
  · exact exists_440 he
private theorem exists_block_441_460 (d : ℕ) (hlo : 441 ≤ d) (hhi : d ≤ 460) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_441 he
  · exact exists_442 he
  · exact exists_443 he
  · exact exists_444 he
  · exact exists_445 he
  · exact exists_446 he
  · exact exists_447 he
  · exact exists_448 he
  · exact exists_449 he
  · exact exists_450 he
  · exact exists_451 he
  · exact exists_452 he
  · exact exists_453 he
  · exact exists_454 he
  · exact exists_455 he
  · exact exists_456 he
  · exact exists_457 he
  · exact exists_458 he
  · exact exists_459 he
  · exact exists_460 he
private theorem exists_block_461_480 (d : ℕ) (hlo : 461 ≤ d) (hhi : d ≤ 480) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_461 he
  · exact exists_462 he
  · exact exists_463 he
  · exact exists_464 he
  · exact exists_465 he
  · exact exists_466 he
  · exact exists_467 he
  · exact exists_468 he
  · exact exists_469 he
  · exact exists_470 he
  · exact exists_471 he
  · exact exists_472 he
  · exact exists_473 he
  · exact exists_474 he
  · exact exists_475 he
  · exact exists_476 he
  · exact exists_477 he
  · exact exists_478 he
  · exact exists_479 he
  · exact exists_480 he
private theorem exists_block_481_500 (d : ℕ) (hlo : 481 ≤ d) (hhi : d ≤ 500) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_481 he
  · exact exists_482 he
  · exact exists_483 he
  · exact exists_484 he
  · exact exists_485 he
  · exact exists_486 he
  · exact exists_487 he
  · exact exists_488 he
  · exact exists_489 he
  · exact exists_490 he
  · exact exists_491 he
  · exact exists_492 he
  · exact exists_493 he
  · exact exists_494 he
  · exact exists_495 he
  · exact exists_496 he
  · exact exists_497 he
  · exact exists_498 he
  · exact exists_499 he
  · exact exists_500 he
private theorem exists_block_501_520 (d : ℕ) (hlo : 501 ≤ d) (hhi : d ≤ 520) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_501 he
  · exact exists_502 he
  · exact exists_503 he
  · exact exists_504 he
  · exact exists_505 he
  · exact exists_506 he
  · exact exists_507 he
  · exact exists_508 he
  · exact exists_509 he
  · exact exists_510 he
  · exact exists_511 he
  · exact exists_512 he
  · exact exists_513 he
  · exact exists_514 he
  · exact exists_515 he
  · exact exists_516 he
  · exact exists_517 he
  · exact exists_518 he
  · exact exists_519 he
  · exact exists_520 he
private theorem exists_block_521_540 (d : ℕ) (hlo : 521 ≤ d) (hhi : d ≤ 540) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_521 he
  · exact exists_522 he
  · exact exists_523 he
  · exact exists_524 he
  · exact exists_525 he
  · exact exists_526 he
  · exact exists_527 he
  · exact exists_528 he
  · exact exists_529 he
  · exact exists_530 he
  · exact exists_531 he
  · exact exists_532 he
  · exact exists_533 he
  · exact exists_534 he
  · exact exists_535 he
  · exact exists_536 he
  · exact exists_537 he
  · exact exists_538 he
  · exact exists_539 he
  · exact exists_540 he
private theorem exists_block_541_560 (d : ℕ) (hlo : 541 ≤ d) (hhi : d ≤ 560) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_541 he
  · exact exists_542 he
  · exact exists_543 he
  · exact exists_544 he
  · exact exists_545 he
  · exact exists_546 he
  · exact exists_547 he
  · exact exists_548 he
  · exact exists_549 he
  · exact exists_550 he
  · exact exists_551 he
  · exact exists_552 he
  · exact exists_553 he
  · exact exists_554 he
  · exact exists_555 he
  · exact exists_556 he
  · exact exists_557 he
  · exact exists_558 he
  · exact exists_559 he
  · exact exists_560 he
private theorem exists_block_561_580 (d : ℕ) (hlo : 561 ≤ d) (hhi : d ≤ 580) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_561 he
  · exact exists_562 he
  · exact exists_563 he
  · exact exists_564 he
  · exact exists_565 he
  · exact exists_566 he
  · exact exists_567 he
  · exact exists_568 he
  · exact exists_569 he
  · exact exists_570 he
  · exact exists_571 he
  · exact exists_572 he
  · exact exists_573 he
  · exact exists_574 he
  · exact exists_575 he
  · exact exists_576 he
  · exact exists_577 he
  · exact exists_578 he
  · exact exists_579 he
  · exact exists_580 he
private theorem exists_block_581_600 (d : ℕ) (hlo : 581 ≤ d) (hhi : d ≤ 600) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_581 he
  · exact exists_582 he
  · exact exists_583 he
  · exact exists_584 he
  · exact exists_585 he
  · exact exists_586 he
  · exact exists_587 he
  · exact exists_588 he
  · exact exists_589 he
  · exact exists_590 he
  · exact exists_591 he
  · exact exists_592 he
  · exact exists_593 he
  · exact exists_594 he
  · exact exists_595 he
  · exact exists_596 he
  · exact exists_597 he
  · exact exists_598 he
  · exact exists_599 he
  · exact exists_600 he

private theorem exists_of_range (d : ℕ) (hn : 300 < d) (hN : d ≤ 600) (he : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  rcases Nat.lt_or_ge d 321 with h321 | h321
  · exact exists_block_301_320 d (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) he
  rcases Nat.lt_or_ge d 341 with h341 | h341
  · exact exists_block_321_340 d h321 (Nat.lt_succ_iff.mp h341) he
  rcases Nat.lt_or_ge d 361 with h361 | h361
  · exact exists_block_341_360 d h341 (Nat.lt_succ_iff.mp h361) he
  rcases Nat.lt_or_ge d 381 with h381 | h381
  · exact exists_block_361_380 d h361 (Nat.lt_succ_iff.mp h381) he
  rcases Nat.lt_or_ge d 401 with h401 | h401
  · exact exists_block_381_400 d h381 (Nat.lt_succ_iff.mp h401) he
  rcases Nat.lt_or_ge d 421 with h421 | h421
  · exact exists_block_401_420 d h401 (Nat.lt_succ_iff.mp h421) he
  rcases Nat.lt_or_ge d 441 with h441 | h441
  · exact exists_block_421_440 d h421 (Nat.lt_succ_iff.mp h441) he
  rcases Nat.lt_or_ge d 461 with h461 | h461
  · exact exists_block_441_460 d h441 (Nat.lt_succ_iff.mp h461) he
  rcases Nat.lt_or_ge d 481 with h481 | h481
  · exact exists_block_461_480 d h461 (Nat.lt_succ_iff.mp h481) he
  rcases Nat.lt_or_ge d 501 with h501 | h501
  · exact exists_block_481_500 d h481 (Nat.lt_succ_iff.mp h501) he
  rcases Nat.lt_or_ge d 521 with h521 | h521
  · exact exists_block_501_520 d h501 (Nat.lt_succ_iff.mp h521) he
  rcases Nat.lt_or_ge d 541 with h541 | h541
  · exact exists_block_521_540 d h521 (Nat.lt_succ_iff.mp h541) he
  rcases Nat.lt_or_ge d 561 with h561 | h561
  · exact exists_block_541_560 d h541 (Nat.lt_succ_iff.mp h561) he
  rcases Nat.lt_or_ge d 581 with h581 | h581
  · exact exists_block_561_580 d h561 (Nat.lt_succ_iff.mp h581) he
  exact exists_block_581_600 d h581 hN he

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 600 → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

def H2 : Prop :=
  ∀ d : ℕ, 600 < d → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

theorem H1_holds : H1 := by
  intro d hd hN he
  exact exists_of_range d hd hN he

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1_H2_R1.H1 := by
  intro h1 h2 d hd he
  rcases Nat.lt_or_ge 600 d with h | h
  · exact h2 d h he
  · exact h1 d hd h he

end OMA.R_oeis_a263977_R1_H2_R1_H1_R1
