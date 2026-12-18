import OMAReductions.R_oeis_a032448_R1
import Mathlib

/-
  Every prime p with 300 < p ≤ 450 has a prime q ≤ p^2 - 1 with p dividing q + 1.
  The leftover is every prime p > 450.
-/

namespace OMA.R_oeis_a032448_R1_H2_R1

private theorem exists_301 (hp : Nat.Prime 301) : ∃ q : ℕ, Nat.Prime q ∧ 301 ∣ (q + 1) ∧ q ≤ 301 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ q : ℕ, Nat.Prime q ∧ 302 ∣ (q + 1) ∧ q ≤ 302 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ q : ℕ, Nat.Prime q ∧ 303 ∣ (q + 1) ∧ q ≤ 303 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ q : ℕ, Nat.Prime q ∧ 304 ∣ (q + 1) ∧ q ≤ 304 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ q : ℕ, Nat.Prime q ∧ 305 ∣ (q + 1) ∧ q ≤ 305 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ q : ℕ, Nat.Prime q ∧ 306 ∣ (q + 1) ∧ q ≤ 306 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) : ∃ q : ℕ, Nat.Prime q ∧ 307 ∣ (q + 1) ∧ q ≤ 307 ^ 2 - 1 :=
  ⟨613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ q : ℕ, Nat.Prime q ∧ 308 ∣ (q + 1) ∧ q ≤ 308 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ q : ℕ, Nat.Prime q ∧ 309 ∣ (q + 1) ∧ q ≤ 309 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ q : ℕ, Nat.Prime q ∧ 310 ∣ (q + 1) ∧ q ≤ 310 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) : ∃ q : ℕ, Nat.Prime q ∧ 311 ∣ (q + 1) ∧ q ≤ 311 ^ 2 - 1 :=
  ⟨3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ q : ℕ, Nat.Prime q ∧ 312 ∣ (q + 1) ∧ q ≤ 312 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) : ∃ q : ℕ, Nat.Prime q ∧ 313 ∣ (q + 1) ∧ q ≤ 313 ^ 2 - 1 :=
  ⟨1877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ q : ℕ, Nat.Prime q ∧ 314 ∣ (q + 1) ∧ q ≤ 314 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ q : ℕ, Nat.Prime q ∧ 315 ∣ (q + 1) ∧ q ≤ 315 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ q : ℕ, Nat.Prime q ∧ 316 ∣ (q + 1) ∧ q ≤ 316 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) : ∃ q : ℕ, Nat.Prime q ∧ 317 ∣ (q + 1) ∧ q ≤ 317 ^ 2 - 1 :=
  ⟨1901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ q : ℕ, Nat.Prime q ∧ 318 ∣ (q + 1) ∧ q ≤ 318 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ q : ℕ, Nat.Prime q ∧ 319 ∣ (q + 1) ∧ q ≤ 319 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ q : ℕ, Nat.Prime q ∧ 320 ∣ (q + 1) ∧ q ≤ 320 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ q : ℕ, Nat.Prime q ∧ 321 ∣ (q + 1) ∧ q ≤ 321 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ q : ℕ, Nat.Prime q ∧ 322 ∣ (q + 1) ∧ q ≤ 322 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ q : ℕ, Nat.Prime q ∧ 323 ∣ (q + 1) ∧ q ≤ 323 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ q : ℕ, Nat.Prime q ∧ 324 ∣ (q + 1) ∧ q ≤ 324 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ q : ℕ, Nat.Prime q ∧ 325 ∣ (q + 1) ∧ q ≤ 325 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ q : ℕ, Nat.Prime q ∧ 326 ∣ (q + 1) ∧ q ≤ 326 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ q : ℕ, Nat.Prime q ∧ 327 ∣ (q + 1) ∧ q ≤ 327 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ q : ℕ, Nat.Prime q ∧ 328 ∣ (q + 1) ∧ q ≤ 328 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ q : ℕ, Nat.Prime q ∧ 329 ∣ (q + 1) ∧ q ≤ 329 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ q : ℕ, Nat.Prime q ∧ 330 ∣ (q + 1) ∧ q ≤ 330 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) : ∃ q : ℕ, Nat.Prime q ∧ 331 ∣ (q + 1) ∧ q ≤ 331 ^ 2 - 1 :=
  ⟨661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ q : ℕ, Nat.Prime q ∧ 332 ∣ (q + 1) ∧ q ≤ 332 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ q : ℕ, Nat.Prime q ∧ 333 ∣ (q + 1) ∧ q ≤ 333 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ q : ℕ, Nat.Prime q ∧ 334 ∣ (q + 1) ∧ q ≤ 334 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ q : ℕ, Nat.Prime q ∧ 335 ∣ (q + 1) ∧ q ≤ 335 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ q : ℕ, Nat.Prime q ∧ 336 ∣ (q + 1) ∧ q ≤ 336 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) : ∃ q : ℕ, Nat.Prime q ∧ 337 ∣ (q + 1) ∧ q ≤ 337 ^ 2 - 1 :=
  ⟨673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ q : ℕ, Nat.Prime q ∧ 338 ∣ (q + 1) ∧ q ≤ 338 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ q : ℕ, Nat.Prime q ∧ 339 ∣ (q + 1) ∧ q ≤ 339 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ q : ℕ, Nat.Prime q ∧ 340 ∣ (q + 1) ∧ q ≤ 340 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ q : ℕ, Nat.Prime q ∧ 341 ∣ (q + 1) ∧ q ≤ 341 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ q : ℕ, Nat.Prime q ∧ 342 ∣ (q + 1) ∧ q ≤ 342 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ q : ℕ, Nat.Prime q ∧ 343 ∣ (q + 1) ∧ q ≤ 343 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ q : ℕ, Nat.Prime q ∧ 344 ∣ (q + 1) ∧ q ≤ 344 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ q : ℕ, Nat.Prime q ∧ 345 ∣ (q + 1) ∧ q ≤ 345 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ q : ℕ, Nat.Prime q ∧ 346 ∣ (q + 1) ∧ q ≤ 346 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) : ∃ q : ℕ, Nat.Prime q ∧ 347 ∣ (q + 1) ∧ q ≤ 347 ^ 2 - 1 :=
  ⟨2081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ q : ℕ, Nat.Prime q ∧ 348 ∣ (q + 1) ∧ q ≤ 348 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) : ∃ q : ℕ, Nat.Prime q ∧ 349 ∣ (q + 1) ∧ q ≤ 349 ^ 2 - 1 :=
  ⟨2791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ q : ℕ, Nat.Prime q ∧ 350 ∣ (q + 1) ∧ q ≤ 350 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ q : ℕ, Nat.Prime q ∧ 351 ∣ (q + 1) ∧ q ≤ 351 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ q : ℕ, Nat.Prime q ∧ 352 ∣ (q + 1) ∧ q ≤ 352 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) : ∃ q : ℕ, Nat.Prime q ∧ 353 ∣ (q + 1) ∧ q ≤ 353 ^ 2 - 1 :=
  ⟨3529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ q : ℕ, Nat.Prime q ∧ 354 ∣ (q + 1) ∧ q ≤ 354 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ q : ℕ, Nat.Prime q ∧ 355 ∣ (q + 1) ∧ q ≤ 355 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ q : ℕ, Nat.Prime q ∧ 356 ∣ (q + 1) ∧ q ≤ 356 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ q : ℕ, Nat.Prime q ∧ 357 ∣ (q + 1) ∧ q ≤ 357 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ q : ℕ, Nat.Prime q ∧ 358 ∣ (q + 1) ∧ q ≤ 358 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) : ∃ q : ℕ, Nat.Prime q ∧ 359 ∣ (q + 1) ∧ q ≤ 359 ^ 2 - 1 :=
  ⟨2153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ q : ℕ, Nat.Prime q ∧ 360 ∣ (q + 1) ∧ q ≤ 360 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ q : ℕ, Nat.Prime q ∧ 361 ∣ (q + 1) ∧ q ≤ 361 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ q : ℕ, Nat.Prime q ∧ 362 ∣ (q + 1) ∧ q ≤ 362 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ q : ℕ, Nat.Prime q ∧ 363 ∣ (q + 1) ∧ q ≤ 363 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ q : ℕ, Nat.Prime q ∧ 364 ∣ (q + 1) ∧ q ≤ 364 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ q : ℕ, Nat.Prime q ∧ 365 ∣ (q + 1) ∧ q ≤ 365 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ q : ℕ, Nat.Prime q ∧ 366 ∣ (q + 1) ∧ q ≤ 366 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) : ∃ q : ℕ, Nat.Prime q ∧ 367 ∣ (q + 1) ∧ q ≤ 367 ^ 2 - 1 :=
  ⟨733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ q : ℕ, Nat.Prime q ∧ 368 ∣ (q + 1) ∧ q ≤ 368 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ q : ℕ, Nat.Prime q ∧ 369 ∣ (q + 1) ∧ q ≤ 369 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ q : ℕ, Nat.Prime q ∧ 370 ∣ (q + 1) ∧ q ≤ 370 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ q : ℕ, Nat.Prime q ∧ 371 ∣ (q + 1) ∧ q ≤ 371 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ q : ℕ, Nat.Prime q ∧ 372 ∣ (q + 1) ∧ q ≤ 372 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) : ∃ q : ℕ, Nat.Prime q ∧ 373 ∣ (q + 1) ∧ q ≤ 373 ^ 2 - 1 :=
  ⟨2237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ q : ℕ, Nat.Prime q ∧ 374 ∣ (q + 1) ∧ q ≤ 374 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ q : ℕ, Nat.Prime q ∧ 375 ∣ (q + 1) ∧ q ≤ 375 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ q : ℕ, Nat.Prime q ∧ 376 ∣ (q + 1) ∧ q ≤ 376 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ q : ℕ, Nat.Prime q ∧ 377 ∣ (q + 1) ∧ q ≤ 377 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ q : ℕ, Nat.Prime q ∧ 378 ∣ (q + 1) ∧ q ≤ 378 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) : ∃ q : ℕ, Nat.Prime q ∧ 379 ∣ (q + 1) ∧ q ≤ 379 ^ 2 - 1 :=
  ⟨757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ q : ℕ, Nat.Prime q ∧ 380 ∣ (q + 1) ∧ q ≤ 380 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ q : ℕ, Nat.Prime q ∧ 381 ∣ (q + 1) ∧ q ≤ 381 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ q : ℕ, Nat.Prime q ∧ 382 ∣ (q + 1) ∧ q ≤ 382 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) : ∃ q : ℕ, Nat.Prime q ∧ 383 ∣ (q + 1) ∧ q ≤ 383 ^ 2 - 1 :=
  ⟨1531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ q : ℕ, Nat.Prime q ∧ 384 ∣ (q + 1) ∧ q ≤ 384 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ q : ℕ, Nat.Prime q ∧ 385 ∣ (q + 1) ∧ q ≤ 385 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ q : ℕ, Nat.Prime q ∧ 386 ∣ (q + 1) ∧ q ≤ 386 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ q : ℕ, Nat.Prime q ∧ 387 ∣ (q + 1) ∧ q ≤ 387 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ q : ℕ, Nat.Prime q ∧ 388 ∣ (q + 1) ∧ q ≤ 388 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) : ∃ q : ℕ, Nat.Prime q ∧ 389 ∣ (q + 1) ∧ q ≤ 389 ^ 2 - 1 :=
  ⟨2333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ q : ℕ, Nat.Prime q ∧ 390 ∣ (q + 1) ∧ q ≤ 390 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ q : ℕ, Nat.Prime q ∧ 391 ∣ (q + 1) ∧ q ≤ 391 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ q : ℕ, Nat.Prime q ∧ 392 ∣ (q + 1) ∧ q ≤ 392 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ q : ℕ, Nat.Prime q ∧ 393 ∣ (q + 1) ∧ q ≤ 393 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ q : ℕ, Nat.Prime q ∧ 394 ∣ (q + 1) ∧ q ≤ 394 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ q : ℕ, Nat.Prime q ∧ 395 ∣ (q + 1) ∧ q ≤ 395 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ q : ℕ, Nat.Prime q ∧ 396 ∣ (q + 1) ∧ q ≤ 396 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) : ∃ q : ℕ, Nat.Prime q ∧ 397 ∣ (q + 1) ∧ q ≤ 397 ^ 2 - 1 :=
  ⟨2381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ q : ℕ, Nat.Prime q ∧ 398 ∣ (q + 1) ∧ q ≤ 398 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ q : ℕ, Nat.Prime q ∧ 399 ∣ (q + 1) ∧ q ≤ 399 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ q : ℕ, Nat.Prime q ∧ 400 ∣ (q + 1) ∧ q ≤ 400 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) : ∃ q : ℕ, Nat.Prime q ∧ 401 ∣ (q + 1) ∧ q ≤ 401 ^ 2 - 1 :=
  ⟨8821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ q : ℕ, Nat.Prime q ∧ 402 ∣ (q + 1) ∧ q ≤ 402 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ q : ℕ, Nat.Prime q ∧ 403 ∣ (q + 1) ∧ q ≤ 403 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ q : ℕ, Nat.Prime q ∧ 404 ∣ (q + 1) ∧ q ≤ 404 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ q : ℕ, Nat.Prime q ∧ 405 ∣ (q + 1) ∧ q ≤ 405 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ q : ℕ, Nat.Prime q ∧ 406 ∣ (q + 1) ∧ q ≤ 406 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ q : ℕ, Nat.Prime q ∧ 407 ∣ (q + 1) ∧ q ≤ 407 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ q : ℕ, Nat.Prime q ∧ 408 ∣ (q + 1) ∧ q ≤ 408 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ q : ℕ, Nat.Prime q ∧ 409 ∣ (q + 1) ∧ q ≤ 409 ^ 2 - 1 :=
  ⟨3271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ q : ℕ, Nat.Prime q ∧ 410 ∣ (q + 1) ∧ q ≤ 410 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ q : ℕ, Nat.Prime q ∧ 411 ∣ (q + 1) ∧ q ≤ 411 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ q : ℕ, Nat.Prime q ∧ 412 ∣ (q + 1) ∧ q ≤ 412 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ q : ℕ, Nat.Prime q ∧ 413 ∣ (q + 1) ∧ q ≤ 413 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ q : ℕ, Nat.Prime q ∧ 414 ∣ (q + 1) ∧ q ≤ 414 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ q : ℕ, Nat.Prime q ∧ 415 ∣ (q + 1) ∧ q ≤ 415 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ q : ℕ, Nat.Prime q ∧ 416 ∣ (q + 1) ∧ q ≤ 416 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ q : ℕ, Nat.Prime q ∧ 417 ∣ (q + 1) ∧ q ≤ 417 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ q : ℕ, Nat.Prime q ∧ 418 ∣ (q + 1) ∧ q ≤ 418 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ q : ℕ, Nat.Prime q ∧ 419 ∣ (q + 1) ∧ q ≤ 419 ^ 2 - 1 :=
  ⟨6703, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ q : ℕ, Nat.Prime q ∧ 420 ∣ (q + 1) ∧ q ≤ 420 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ q : ℕ, Nat.Prime q ∧ 421 ∣ (q + 1) ∧ q ≤ 421 ^ 2 - 1 :=
  ⟨5051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ q : ℕ, Nat.Prime q ∧ 422 ∣ (q + 1) ∧ q ≤ 422 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ q : ℕ, Nat.Prime q ∧ 423 ∣ (q + 1) ∧ q ≤ 423 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ q : ℕ, Nat.Prime q ∧ 424 ∣ (q + 1) ∧ q ≤ 424 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ q : ℕ, Nat.Prime q ∧ 425 ∣ (q + 1) ∧ q ≤ 425 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ q : ℕ, Nat.Prime q ∧ 426 ∣ (q + 1) ∧ q ≤ 426 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ q : ℕ, Nat.Prime q ∧ 427 ∣ (q + 1) ∧ q ≤ 427 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ q : ℕ, Nat.Prime q ∧ 428 ∣ (q + 1) ∧ q ≤ 428 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ q : ℕ, Nat.Prime q ∧ 429 ∣ (q + 1) ∧ q ≤ 429 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ q : ℕ, Nat.Prime q ∧ 430 ∣ (q + 1) ∧ q ≤ 430 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ q : ℕ, Nat.Prime q ∧ 431 ∣ (q + 1) ∧ q ≤ 431 ^ 2 - 1 :=
  ⟨1723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ q : ℕ, Nat.Prime q ∧ 432 ∣ (q + 1) ∧ q ≤ 432 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ q : ℕ, Nat.Prime q ∧ 433 ∣ (q + 1) ∧ q ≤ 433 ^ 2 - 1 :=
  ⟨3463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ q : ℕ, Nat.Prime q ∧ 434 ∣ (q + 1) ∧ q ≤ 434 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ q : ℕ, Nat.Prime q ∧ 435 ∣ (q + 1) ∧ q ≤ 435 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ q : ℕ, Nat.Prime q ∧ 436 ∣ (q + 1) ∧ q ≤ 436 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ q : ℕ, Nat.Prime q ∧ 437 ∣ (q + 1) ∧ q ≤ 437 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ q : ℕ, Nat.Prime q ∧ 438 ∣ (q + 1) ∧ q ≤ 438 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ q : ℕ, Nat.Prime q ∧ 439 ∣ (q + 1) ∧ q ≤ 439 ^ 2 - 1 :=
  ⟨877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ q : ℕ, Nat.Prime q ∧ 440 ∣ (q + 1) ∧ q ≤ 440 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ q : ℕ, Nat.Prime q ∧ 441 ∣ (q + 1) ∧ q ≤ 441 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ q : ℕ, Nat.Prime q ∧ 442 ∣ (q + 1) ∧ q ≤ 442 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ q : ℕ, Nat.Prime q ∧ 443 ∣ (q + 1) ∧ q ≤ 443 ^ 2 - 1 :=
  ⟨2657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ q : ℕ, Nat.Prime q ∧ 444 ∣ (q + 1) ∧ q ≤ 444 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ q : ℕ, Nat.Prime q ∧ 445 ∣ (q + 1) ∧ q ≤ 445 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ q : ℕ, Nat.Prime q ∧ 446 ∣ (q + 1) ∧ q ≤ 446 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ q : ℕ, Nat.Prime q ∧ 447 ∣ (q + 1) ∧ q ≤ 447 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ q : ℕ, Nat.Prime q ∧ 448 ∣ (q + 1) ∧ q ≤ 448 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ q : ℕ, Nat.Prime q ∧ 449 ∣ (q + 1) ∧ q ≤ 449 ^ 2 - 1 :=
  ⟨2693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ q : ℕ, Nat.Prime q ∧ 450 ∣ (q + 1) ∧ q ≤ 450 ^ 2 - 1 :=
  absurd hp (by norm_num)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (hp : Nat.Prime n) :
    ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1 := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) hp
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) hp
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) hp
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) hp
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) hp
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) hp
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) hp
  exact exists_block_441_450 n h441 hN hp

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Nat.Prime n → ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → Nat.Prime n → ∃ q : ℕ, Nat.Prime q ∧ n ∣ (q + 1) ∧ q ≤ n ^ 2 - 1

theorem H1_holds : H1 := by
  intro n hn hN hp
  exact exists_of_range n hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a032448_R1.H2 := by
  intro h1 h2 n hn hp
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hp
  · exact h1 n hn h hp

end OMA.R_oeis_a032448_R1_H2_R1
