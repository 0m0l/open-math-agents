import OMAReductions.R_oeis_a090530_R1
import Mathlib

/-
  Every prime p with 300 < p ≤ 450 has a multiple k of p with k - 1 and k + 1 prime.
  The leftover is every prime p > 450.
-/

namespace OMA.R_oeis_a090530_R1_H2_R1

private theorem exists_301 (hp : Nat.Prime 301) : ∃ k : ℕ, 0 < k ∧ 301 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ k : ℕ, 0 < k ∧ 302 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ k : ℕ, 0 < k ∧ 303 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ k : ℕ, 0 < k ∧ 304 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ k : ℕ, 0 < k ∧ 305 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ k : ℕ, 0 < k ∧ 306 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) : ∃ k : ℕ, 0 < k ∧ 307 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨46050, by norm_num, ⟨150, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ k : ℕ, 0 < k ∧ 308 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ k : ℕ, 0 < k ∧ 309 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ k : ℕ, 0 < k ∧ 310 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) : ∃ k : ℕ, 0 < k ∧ 311 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨31722, by norm_num, ⟨102, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ k : ℕ, 0 < k ∧ 312 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) : ∃ k : ℕ, 0 < k ∧ 313 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨1878, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ k : ℕ, 0 < k ∧ 314 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ k : ℕ, 0 < k ∧ 315 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ k : ℕ, 0 < k ∧ 316 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) : ∃ k : ℕ, 0 < k ∧ 317 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨66570, by norm_num, ⟨210, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ k : ℕ, 0 < k ∧ 318 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ k : ℕ, 0 < k ∧ 319 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ k : ℕ, 0 < k ∧ 320 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ k : ℕ, 0 < k ∧ 321 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ k : ℕ, 0 < k ∧ 322 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ k : ℕ, 0 < k ∧ 323 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ k : ℕ, 0 < k ∧ 324 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ k : ℕ, 0 < k ∧ 325 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ k : ℕ, 0 < k ∧ 326 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ k : ℕ, 0 < k ∧ 327 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ k : ℕ, 0 < k ∧ 328 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ k : ℕ, 0 < k ∧ 329 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ k : ℕ, 0 < k ∧ 330 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) : ∃ k : ℕ, 0 < k ∧ 331 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨9930, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ k : ℕ, 0 < k ∧ 332 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ k : ℕ, 0 < k ∧ 333 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ k : ℕ, 0 < k ∧ 334 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ k : ℕ, 0 < k ∧ 335 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ k : ℕ, 0 < k ∧ 336 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) : ∃ k : ℕ, 0 < k ∧ 337 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨8088, by norm_num, ⟨24, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ k : ℕ, 0 < k ∧ 338 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ k : ℕ, 0 < k ∧ 339 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ k : ℕ, 0 < k ∧ 340 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ k : ℕ, 0 < k ∧ 341 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ k : ℕ, 0 < k ∧ 342 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ k : ℕ, 0 < k ∧ 343 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ k : ℕ, 0 < k ∧ 344 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ k : ℕ, 0 < k ∧ 345 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ k : ℕ, 0 < k ∧ 346 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) : ∃ k : ℕ, 0 < k ∧ 347 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨2082, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ k : ℕ, 0 < k ∧ 348 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) : ∃ k : ℕ, 0 < k ∧ 349 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨37692, by norm_num, ⟨108, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ k : ℕ, 0 < k ∧ 350 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ k : ℕ, 0 < k ∧ 351 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ k : ℕ, 0 < k ∧ 352 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) : ∃ k : ℕ, 0 < k ∧ 353 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨31770, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ k : ℕ, 0 < k ∧ 354 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ k : ℕ, 0 < k ∧ 355 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ k : ℕ, 0 < k ∧ 356 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ k : ℕ, 0 < k ∧ 357 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ k : ℕ, 0 < k ∧ 358 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) : ∃ k : ℕ, 0 < k ∧ 359 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨25848, by norm_num, ⟨72, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ k : ℕ, 0 < k ∧ 360 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ k : ℕ, 0 < k ∧ 361 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ k : ℕ, 0 < k ∧ 362 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ k : ℕ, 0 < k ∧ 363 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ k : ℕ, 0 < k ∧ 364 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ k : ℕ, 0 < k ∧ 365 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ k : ℕ, 0 < k ∧ 366 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) : ∃ k : ℕ, 0 < k ∧ 367 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨55050, by norm_num, ⟨150, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ k : ℕ, 0 < k ∧ 368 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ k : ℕ, 0 < k ∧ 369 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ k : ℕ, 0 < k ∧ 370 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ k : ℕ, 0 < k ∧ 371 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ k : ℕ, 0 < k ∧ 372 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) : ∃ k : ℕ, 0 < k ∧ 373 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨2238, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ k : ℕ, 0 < k ∧ 374 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ k : ℕ, 0 < k ∧ 375 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ k : ℕ, 0 < k ∧ 376 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ k : ℕ, 0 < k ∧ 377 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ k : ℕ, 0 < k ∧ 378 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) : ∃ k : ℕ, 0 < k ∧ 379 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨4548, by norm_num, ⟨12, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ k : ℕ, 0 < k ∧ 380 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ k : ℕ, 0 < k ∧ 381 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ k : ℕ, 0 < k ∧ 382 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) : ∃ k : ℕ, 0 < k ∧ 383 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨11490, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ k : ℕ, 0 < k ∧ 384 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ k : ℕ, 0 < k ∧ 385 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ k : ℕ, 0 < k ∧ 386 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ k : ℕ, 0 < k ∧ 387 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ k : ℕ, 0 < k ∧ 388 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) : ∃ k : ℕ, 0 < k ∧ 389 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨46680, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ k : ℕ, 0 < k ∧ 390 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ k : ℕ, 0 < k ∧ 391 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ k : ℕ, 0 < k ∧ 392 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ k : ℕ, 0 < k ∧ 393 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ k : ℕ, 0 < k ∧ 394 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ k : ℕ, 0 < k ∧ 395 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ k : ℕ, 0 < k ∧ 396 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) : ∃ k : ℕ, 0 < k ∧ 397 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨2382, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ k : ℕ, 0 < k ∧ 398 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ k : ℕ, 0 < k ∧ 399 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ k : ℕ, 0 < k ∧ 400 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) : ∃ k : ℕ, 0 < k ∧ 401 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨48120, by norm_num, ⟨120, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ k : ℕ, 0 < k ∧ 402 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ k : ℕ, 0 < k ∧ 403 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ k : ℕ, 0 < k ∧ 404 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ k : ℕ, 0 < k ∧ 405 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ k : ℕ, 0 < k ∧ 406 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ k : ℕ, 0 < k ∧ 407 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ k : ℕ, 0 < k ∧ 408 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ k : ℕ, 0 < k ∧ 409 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨68712, by norm_num, ⟨168, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ k : ℕ, 0 < k ∧ 410 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ k : ℕ, 0 < k ∧ 411 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ k : ℕ, 0 < k ∧ 412 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ k : ℕ, 0 < k ∧ 413 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ k : ℕ, 0 < k ∧ 414 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ k : ℕ, 0 < k ∧ 415 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ k : ℕ, 0 < k ∧ 416 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ k : ℕ, 0 < k ∧ 417 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ k : ℕ, 0 < k ∧ 418 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ k : ℕ, 0 < k ∧ 419 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨17598, by norm_num, ⟨42, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ k : ℕ, 0 < k ∧ 420 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ k : ℕ, 0 < k ∧ 421 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨17682, by norm_num, ⟨42, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ k : ℕ, 0 < k ∧ 422 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ k : ℕ, 0 < k ∧ 423 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ k : ℕ, 0 < k ∧ 424 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ k : ℕ, 0 < k ∧ 425 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ k : ℕ, 0 < k ∧ 426 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ k : ℕ, 0 < k ∧ 427 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ k : ℕ, 0 < k ∧ 428 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ k : ℕ, 0 < k ∧ 429 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ k : ℕ, 0 < k ∧ 430 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ k : ℕ, 0 < k ∧ 431 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨7758, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ k : ℕ, 0 < k ∧ 432 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ k : ℕ, 0 < k ∧ 433 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨171468, by norm_num, ⟨396, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ k : ℕ, 0 < k ∧ 434 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ k : ℕ, 0 < k ∧ 435 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ k : ℕ, 0 < k ∧ 436 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ k : ℕ, 0 < k ∧ 437 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ k : ℕ, 0 < k ∧ 438 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ k : ℕ, 0 < k ∧ 439 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨39510, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ k : ℕ, 0 < k ∧ 440 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ k : ℕ, 0 < k ∧ 441 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ k : ℕ, 0 < k ∧ 442 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ k : ℕ, 0 < k ∧ 443 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨2658, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ k : ℕ, 0 < k ∧ 444 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ k : ℕ, 0 < k ∧ 445 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ k : ℕ, 0 < k ∧ 446 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ k : ℕ, 0 < k ∧ 447 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ k : ℕ, 0 < k ∧ 448 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ k : ℕ, 0 < k ∧ 449 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  ⟨113148, by norm_num, ⟨252, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ k : ℕ, 0 < k ∧ 450 ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_301_320 (p : ℕ) (hlo : 301 ≤ p) (hhi : p ≤ 320) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_301 hp
  · exact exists_302 hp
  · exact exists_303 hp
  · exact exists_304 hp
  · exact exists_305 hp
  · exact exists_306 hp
  · exact exists_307 hp
  · exact exists_308 hp
  · exact exists_309 hp
  · exact exists_310 hp
  · exact exists_311 hp
  · exact exists_312 hp
  · exact exists_313 hp
  · exact exists_314 hp
  · exact exists_315 hp
  · exact exists_316 hp
  · exact exists_317 hp
  · exact exists_318 hp
  · exact exists_319 hp
  · exact exists_320 hp
private theorem exists_block_321_340 (p : ℕ) (hlo : 321 ≤ p) (hhi : p ≤ 340) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_321 hp
  · exact exists_322 hp
  · exact exists_323 hp
  · exact exists_324 hp
  · exact exists_325 hp
  · exact exists_326 hp
  · exact exists_327 hp
  · exact exists_328 hp
  · exact exists_329 hp
  · exact exists_330 hp
  · exact exists_331 hp
  · exact exists_332 hp
  · exact exists_333 hp
  · exact exists_334 hp
  · exact exists_335 hp
  · exact exists_336 hp
  · exact exists_337 hp
  · exact exists_338 hp
  · exact exists_339 hp
  · exact exists_340 hp
private theorem exists_block_341_360 (p : ℕ) (hlo : 341 ≤ p) (hhi : p ≤ 360) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_341 hp
  · exact exists_342 hp
  · exact exists_343 hp
  · exact exists_344 hp
  · exact exists_345 hp
  · exact exists_346 hp
  · exact exists_347 hp
  · exact exists_348 hp
  · exact exists_349 hp
  · exact exists_350 hp
  · exact exists_351 hp
  · exact exists_352 hp
  · exact exists_353 hp
  · exact exists_354 hp
  · exact exists_355 hp
  · exact exists_356 hp
  · exact exists_357 hp
  · exact exists_358 hp
  · exact exists_359 hp
  · exact exists_360 hp
private theorem exists_block_361_380 (p : ℕ) (hlo : 361 ≤ p) (hhi : p ≤ 380) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_361 hp
  · exact exists_362 hp
  · exact exists_363 hp
  · exact exists_364 hp
  · exact exists_365 hp
  · exact exists_366 hp
  · exact exists_367 hp
  · exact exists_368 hp
  · exact exists_369 hp
  · exact exists_370 hp
  · exact exists_371 hp
  · exact exists_372 hp
  · exact exists_373 hp
  · exact exists_374 hp
  · exact exists_375 hp
  · exact exists_376 hp
  · exact exists_377 hp
  · exact exists_378 hp
  · exact exists_379 hp
  · exact exists_380 hp
private theorem exists_block_381_400 (p : ℕ) (hlo : 381 ≤ p) (hhi : p ≤ 400) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_381 hp
  · exact exists_382 hp
  · exact exists_383 hp
  · exact exists_384 hp
  · exact exists_385 hp
  · exact exists_386 hp
  · exact exists_387 hp
  · exact exists_388 hp
  · exact exists_389 hp
  · exact exists_390 hp
  · exact exists_391 hp
  · exact exists_392 hp
  · exact exists_393 hp
  · exact exists_394 hp
  · exact exists_395 hp
  · exact exists_396 hp
  · exact exists_397 hp
  · exact exists_398 hp
  · exact exists_399 hp
  · exact exists_400 hp
private theorem exists_block_401_420 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 420) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
private theorem exists_block_421_440 (p : ℕ) (hlo : 421 ≤ p) (hhi : p ≤ 440) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
private theorem exists_block_441_450 (p : ℕ) (hlo : 441 ≤ p) (hhi : p ≤ 450) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  interval_cases p
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp

private theorem exists_of_range (p : ℕ) (hn : 300 < p) (hN : p ≤ 450) (hp : Nat.Prime p) :
    ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime := by
  rcases Nat.lt_or_ge p 321 with h321 | h321
  · exact exists_block_301_320 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hp
  rcases Nat.lt_or_ge p 341 with h341 | h341
  · exact exists_block_321_340 p h321 (Nat.lt_succ_iff.mp h341) hp
  rcases Nat.lt_or_ge p 361 with h361 | h361
  · exact exists_block_341_360 p h341 (Nat.lt_succ_iff.mp h361) hp
  rcases Nat.lt_or_ge p 381 with h381 | h381
  · exact exists_block_361_380 p h361 (Nat.lt_succ_iff.mp h381) hp
  rcases Nat.lt_or_ge p 401 with h401 | h401
  · exact exists_block_381_400 p h381 (Nat.lt_succ_iff.mp h401) hp
  rcases Nat.lt_or_ge p 421 with h421 | h421
  · exact exists_block_401_420 p h401 (Nat.lt_succ_iff.mp h421) hp
  rcases Nat.lt_or_ge p 441 with h441 | h441
  · exact exists_block_421_440 p h421 (Nat.lt_succ_iff.mp h441) hp
  exact exists_block_441_450 p h441 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 450 → Nat.Prime p → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

def H2 : Prop :=
  ∀ p : ℕ, 450 < p → p.Prime → ∃ k : ℕ, 0 < k ∧ p ∣ k ∧ (k - 1).Prime ∧ (k + 1).Prime

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a090530_R1.H2 := by
  intro h1 h2 p hp hpr
  rcases Nat.lt_or_ge 450 p with h | h
  · exact h2 p h hpr
  · exact h1 p hp h hpr

end OMA.R_oeis_a090530_R1_H2_R1
