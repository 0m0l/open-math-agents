import OMAReductions.R_oeis_a087243_R1_H2_R1_H1_R1
import Mathlib

/-
  Every k with 316 < k ≤ 466 satisfies the leftover claim of oeis-a087243.R1.H2.R1.H1.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (166 < k ≤ 316).
  The leftover is every k > 466.
-/

namespace OMA.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1

private theorem exists_317 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 317) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 318) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 319) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 320) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 321) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 322) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 323) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 324) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 325) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 326) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 327) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 328) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 329) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 330) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 331) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 332) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 333) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 334) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 335) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 336) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 337) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 338) + r).Prime :=
  ⟨10, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 339) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 340) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 341) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 342) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 343) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 344) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 345) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 346) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 347) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 348) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 349) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 350) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 351) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 352) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 353) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 354) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 355) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 356) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 357) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 358) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 359) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 360) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 361) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 362) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 363) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 364) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 365) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 366) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 367) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 368) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 369) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 370) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 371) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 372) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 373) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 374) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 375) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 376) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 377) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 378) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 379) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 380) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 381) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 382) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 383) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 384) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 385) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 386) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 387) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 388) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 389) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 390) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 391) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 392) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 393) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 394) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 395) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 396) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 397) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 398) + r).Prime :=
  ⟨13, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 399) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 400) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 401) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 402) + r).Prime :=
  ⟨10, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 403) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 404) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 405) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 406) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 407) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 408) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 409) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 410) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 411) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 412) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 413) + r).Prime :=
  ⟨7, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 414) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 415) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 416) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 417) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 418) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 419) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 420) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 421) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 422) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 423) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 424) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 425) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 426) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 427) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 428) + r).Prime :=
  ⟨13, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 429) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 430) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 431) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 432) + r).Prime :=
  ⟨11, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 433) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 434) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 435) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 436) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 437) + r).Prime :=
  ⟨6, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 438) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 439) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 440) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 441) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 442) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 443) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 444) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 445) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 446) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 447) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 448) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 449) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 450) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 451) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 452) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 453) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 454) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 455) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 456) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 457) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 458) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 459) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 460) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 461) + r).Prime :=
  ⟨5, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 462) + r).Prime :=
  ⟨3, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 463) + r).Prime :=
  ⟨2, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 464) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 465) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + 466) + r).Prime :=
  ⟨1, 1, Or.inl rfl, by norm_num, by norm_num⟩
private theorem exists_block_317_336 (k : ℕ) (hlo : 317 ≤ k) (hhi : k ≤ 336) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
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
private theorem exists_block_337_356 (k : ℕ) (hlo : 337 ≤ k) (hhi : k ≤ 356) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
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
private theorem exists_block_357_376 (k : ℕ) (hlo : 357 ≤ k) (hhi : k ≤ 376) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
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
private theorem exists_block_377_396 (k : ℕ) (hlo : 377 ≤ k) (hhi : k ≤ 396) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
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
private theorem exists_block_397_416 (k : ℕ) (hlo : 397 ≤ k) (hhi : k ≤ 416) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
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
private theorem exists_block_417_436 (k : ℕ) (hlo : 417 ≤ k) (hhi : k ≤ 436) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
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
private theorem exists_block_437_456 (k : ℕ) (hlo : 437 ≤ k) (hhi : k ≤ 456) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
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
private theorem exists_block_457_466 (k : ℕ) (hlo : 457 ≤ k) (hhi : k ≤ 466) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  interval_cases k
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466

private theorem exists_of_range (k : ℕ) (hn : 316 < k) (hN : k ≤ 466) :
    ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime := by
  rcases Nat.lt_or_ge k 337 with h337 | h337
  · exact exists_block_317_336 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h337)
  rcases Nat.lt_or_ge k 357 with h357 | h357
  · exact exists_block_337_356 k h337 (Nat.lt_succ_iff.mp h357)
  rcases Nat.lt_or_ge k 377 with h377 | h377
  · exact exists_block_357_376 k h357 (Nat.lt_succ_iff.mp h377)
  rcases Nat.lt_or_ge k 397 with h397 | h397
  · exact exists_block_377_396 k h377 (Nat.lt_succ_iff.mp h397)
  rcases Nat.lt_or_ge k 417 with h417 | h417
  · exact exists_block_397_416 k h397 (Nat.lt_succ_iff.mp h417)
  rcases Nat.lt_or_ge k 437 with h437 | h437
  · exact exists_block_417_436 k h417 (Nat.lt_succ_iff.mp h437)
  rcases Nat.lt_or_ge k 457 with h457 | h457
  · exact exists_block_437_456 k h437 (Nat.lt_succ_iff.mp h457)
  exact exists_block_457_466 k h457 hN

def H1 : Prop :=
  ∀ k : ℕ, 316 < k → k ≤ 466 → ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

def H2 : Prop :=
  ∀ k : ℕ, 466 < k → ∃ a r : ℕ, (r = 1 ∨ r = 5) ∧ (6 * a + r).Prime ∧ (6 * (a + k) + r).Prime

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087243_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hl
  rcases Nat.lt_or_ge 466 k with h | h
  · exact h2 k h
  · exact h1 k hl h

end OMA.R_oeis_a087243_R1_H2_R1_H1_R1_H2_R1
