import OMAReductions.R_oeis_a306513_R1_H2_R2
import Mathlib

/-
  Every odd n with 301 ≤ n ≤ 500 satisfies A306513 H1.
  The leftover is every odd n > 500.
-/

namespace OMA.R_oeis_a306513_R1_H2_R2_H1_R1

private theorem exists_301 (_ : Odd 301) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 301 + 2 :=
  ⟨3, 601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 302 + 2 :=
  absurd ho (by decide)
private theorem exists_303 (_ : Odd 303) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 303 + 2 :=
  ⟨7, 601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 304 + 2 :=
  absurd ho (by decide)
private theorem exists_305 (_ : Odd 305) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 305 + 2 :=
  ⟨5, 607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 306 + 2 :=
  absurd ho (by decide)
private theorem exists_307 (_ : Odd 307) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 307 + 2 :=
  ⟨3, 613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 308 + 2 :=
  absurd ho (by decide)
private theorem exists_309 (_ : Odd 309) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 309 + 2 :=
  ⟨3, 617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 310 + 2 :=
  absurd ho (by decide)
private theorem exists_311 (_ : Odd 311) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 311 + 2 :=
  ⟨5, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (ho : Odd 312) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 312 + 2 :=
  absurd ho (by decide)
private theorem exists_313 (_ : Odd 313) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 313 + 2 :=
  ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (ho : Odd 314) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 314 + 2 :=
  absurd ho (by decide)
private theorem exists_315 (_ : Odd 315) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 315 + 2 :=
  ⟨13, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (ho : Odd 316) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 316 + 2 :=
  absurd ho (by decide)
private theorem exists_317 (_ : Odd 317) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 317 + 2 :=
  ⟨5, 631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (ho : Odd 318) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 318 + 2 :=
  absurd ho (by decide)
private theorem exists_319 (_ : Odd 319) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 319 + 2 :=
  ⟨23, 617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (ho : Odd 320) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 320 + 2 :=
  absurd ho (by decide)
private theorem exists_321 (_ : Odd 321) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 321 + 2 :=
  ⟨3, 641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (ho : Odd 322) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 322 + 2 :=
  absurd ho (by decide)
private theorem exists_323 (_ : Odd 323) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 323 + 2 :=
  ⟨5, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (ho : Odd 324) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 324 + 2 :=
  absurd ho (by decide)
private theorem exists_325 (_ : Odd 325) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 325 + 2 :=
  ⟨5, 647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (ho : Odd 326) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 326 + 2 :=
  absurd ho (by decide)
private theorem exists_327 (_ : Odd 327) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 327 + 2 :=
  ⟨3, 653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (ho : Odd 328) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 328 + 2 :=
  absurd ho (by decide)
private theorem exists_329 (_ : Odd 329) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 329 + 2 :=
  ⟨7, 653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (ho : Odd 330) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 330 + 2 :=
  absurd ho (by decide)
private theorem exists_331 (_ : Odd 331) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 331 + 2 :=
  ⟨3, 661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (ho : Odd 332) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 332 + 2 :=
  absurd ho (by decide)
private theorem exists_333 (_ : Odd 333) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 333 + 2 :=
  ⟨7, 661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (ho : Odd 334) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 334 + 2 :=
  absurd ho (by decide)
private theorem exists_335 (_ : Odd 335) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 335 + 2 :=
  ⟨11, 661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (ho : Odd 336) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 336 + 2 :=
  absurd ho (by decide)
private theorem exists_337 (_ : Odd 337) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 337 + 2 :=
  ⟨3, 673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (ho : Odd 338) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 338 + 2 :=
  absurd ho (by decide)
private theorem exists_339 (_ : Odd 339) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 339 + 2 :=
  ⟨3, 677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (ho : Odd 340) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 340 + 2 :=
  absurd ho (by decide)
private theorem exists_341 (_ : Odd 341) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 341 + 2 :=
  ⟨7, 677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (ho : Odd 342) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 342 + 2 :=
  absurd ho (by decide)
private theorem exists_343 (_ : Odd 343) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 343 + 2 :=
  ⟨5, 683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (ho : Odd 344) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 344 + 2 :=
  absurd ho (by decide)
private theorem exists_345 (_ : Odd 345) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 345 + 2 :=
  ⟨19, 673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (ho : Odd 346) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 346 + 2 :=
  absurd ho (by decide)
private theorem exists_347 (_ : Odd 347) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 347 + 2 :=
  ⟨5, 691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (ho : Odd 348) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 348 + 2 :=
  absurd ho (by decide)
private theorem exists_349 (_ : Odd 349) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 349 + 2 :=
  ⟨17, 683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (ho : Odd 350) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 350 + 2 :=
  absurd ho (by decide)
private theorem exists_351 (_ : Odd 351) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 351 + 2 :=
  ⟨3, 701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 352 + 2 :=
  absurd ho (by decide)
private theorem exists_353 (_ : Odd 353) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 353 + 2 :=
  ⟨7, 701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 354 + 2 :=
  absurd ho (by decide)
private theorem exists_355 (_ : Odd 355) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 355 + 2 :=
  ⟨3, 709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 356 + 2 :=
  absurd ho (by decide)
private theorem exists_357 (_ : Odd 357) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 357 + 2 :=
  ⟨7, 709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 358 + 2 :=
  absurd ho (by decide)
private theorem exists_359 (_ : Odd 359) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 359 + 2 :=
  ⟨11, 709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 360 + 2 :=
  absurd ho (by decide)
private theorem exists_361 (_ : Odd 361) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 361 + 2 :=
  ⟨5, 719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 362 + 2 :=
  absurd ho (by decide)
private theorem exists_363 (_ : Odd 363) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 363 + 2 :=
  ⟨19, 709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 364 + 2 :=
  absurd ho (by decide)
private theorem exists_365 (_ : Odd 365) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 365 + 2 :=
  ⟨5, 727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 366 + 2 :=
  absurd ho (by decide)
private theorem exists_367 (_ : Odd 367) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 367 + 2 :=
  ⟨3, 733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 368 + 2 :=
  absurd ho (by decide)
private theorem exists_369 (_ : Odd 369) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 369 + 2 :=
  ⟨7, 733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 370 + 2 :=
  absurd ho (by decide)
private theorem exists_371 (_ : Odd 371) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 371 + 2 :=
  ⟨5, 739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 372 + 2 :=
  absurd ho (by decide)
private theorem exists_373 (_ : Odd 373) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 373 + 2 :=
  ⟨5, 743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 374 + 2 :=
  absurd ho (by decide)
private theorem exists_375 (_ : Odd 375) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 375 + 2 :=
  ⟨13, 739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 376 + 2 :=
  absurd ho (by decide)
private theorem exists_377 (_ : Odd 377) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 377 + 2 :=
  ⟨5, 751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 378 + 2 :=
  absurd ho (by decide)
private theorem exists_379 (_ : Odd 379) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 379 + 2 :=
  ⟨3, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 380 + 2 :=
  absurd ho (by decide)
private theorem exists_381 (_ : Odd 381) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 381 + 2 :=
  ⟨3, 761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 382 + 2 :=
  absurd ho (by decide)
private theorem exists_383 (_ : Odd 383) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 383 + 2 :=
  ⟨7, 761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 384 + 2 :=
  absurd ho (by decide)
private theorem exists_385 (_ : Odd 385) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 385 + 2 :=
  ⟨3, 769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 386 + 2 :=
  absurd ho (by decide)
private theorem exists_387 (_ : Odd 387) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 387 + 2 :=
  ⟨3, 773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 388 + 2 :=
  absurd ho (by decide)
private theorem exists_389 (_ : Odd 389) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 389 + 2 :=
  ⟨7, 773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 390 + 2 :=
  absurd ho (by decide)
private theorem exists_391 (_ : Odd 391) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 391 + 2 :=
  ⟨11, 773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 392 + 2 :=
  absurd ho (by decide)
private theorem exists_393 (_ : Odd 393) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 393 + 2 :=
  ⟨19, 769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 394 + 2 :=
  absurd ho (by decide)
private theorem exists_395 (_ : Odd 395) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 395 + 2 :=
  ⟨5, 787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 396 + 2 :=
  absurd ho (by decide)
private theorem exists_397 (_ : Odd 397) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 397 + 2 :=
  ⟨23, 773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 398 + 2 :=
  absurd ho (by decide)
private theorem exists_399 (_ : Odd 399) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 399 + 2 :=
  ⟨3, 797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 400 + 2 :=
  absurd ho (by decide)
private theorem exists_401 (_ : Odd 401) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 401 + 2 :=
  ⟨7, 797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 402 + 2 :=
  absurd ho (by decide)
private theorem exists_403 (_ : Odd 403) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 403 + 2 :=
  ⟨11, 797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 404 + 2 :=
  absurd ho (by decide)
private theorem exists_405 (_ : Odd 405) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 405 + 2 :=
  ⟨3, 809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 406 + 2 :=
  absurd ho (by decide)
private theorem exists_407 (_ : Odd 407) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 407 + 2 :=
  ⟨5, 811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 408 + 2 :=
  absurd ho (by decide)
private theorem exists_409 (_ : Odd 409) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 409 + 2 :=
  ⟨11, 809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 410 + 2 :=
  absurd ho (by decide)
private theorem exists_411 (_ : Odd 411) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 411 + 2 :=
  ⟨3, 821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 412 + 2 :=
  absurd ho (by decide)
private theorem exists_413 (_ : Odd 413) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 413 + 2 :=
  ⟨5, 823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 414 + 2 :=
  absurd ho (by decide)
private theorem exists_415 (_ : Odd 415) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 415 + 2 :=
  ⟨3, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 416 + 2 :=
  absurd ho (by decide)
private theorem exists_417 (_ : Odd 417) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 417 + 2 :=
  ⟨7, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 418 + 2 :=
  absurd ho (by decide)
private theorem exists_419 (_ : Odd 419) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 419 + 2 :=
  ⟨11, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 420 + 2 :=
  absurd ho (by decide)
private theorem exists_421 (_ : Odd 421) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 421 + 2 :=
  ⟨5, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (ho : Odd 422) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 422 + 2 :=
  absurd ho (by decide)
private theorem exists_423 (_ : Odd 423) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 423 + 2 :=
  ⟨19, 829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 424 + 2 :=
  absurd ho (by decide)
private theorem exists_425 (_ : Odd 425) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 425 + 2 :=
  ⟨13, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 426 + 2 :=
  absurd ho (by decide)
private theorem exists_427 (_ : Odd 427) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 427 + 2 :=
  ⟨3, 853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 428 + 2 :=
  absurd ho (by decide)
private theorem exists_429 (_ : Odd 429) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 429 + 2 :=
  ⟨3, 857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 430 + 2 :=
  absurd ho (by decide)
private theorem exists_431 (_ : Odd 431) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 431 + 2 :=
  ⟨5, 859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 432 + 2 :=
  absurd ho (by decide)
private theorem exists_433 (_ : Odd 433) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 433 + 2 :=
  ⟨5, 863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 434 + 2 :=
  absurd ho (by decide)
private theorem exists_435 (_ : Odd 435) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 435 + 2 :=
  ⟨13, 859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 436 + 2 :=
  absurd ho (by decide)
private theorem exists_437 (_ : Odd 437) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 437 + 2 :=
  ⟨13, 863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 438 + 2 :=
  absurd ho (by decide)
private theorem exists_439 (_ : Odd 439) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 439 + 2 :=
  ⟨3, 877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 440 + 2 :=
  absurd ho (by decide)
private theorem exists_441 (_ : Odd 441) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 441 + 2 :=
  ⟨3, 881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 442 + 2 :=
  absurd ho (by decide)
private theorem exists_443 (_ : Odd 443) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 443 + 2 :=
  ⟨5, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 444 + 2 :=
  absurd ho (by decide)
private theorem exists_445 (_ : Odd 445) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 445 + 2 :=
  ⟨5, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 446 + 2 :=
  absurd ho (by decide)
private theorem exists_447 (_ : Odd 447) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 447 + 2 :=
  ⟨13, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 448 + 2 :=
  absurd ho (by decide)
private theorem exists_449 (_ : Odd 449) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 449 + 2 :=
  ⟨13, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 450 + 2 :=
  absurd ho (by decide)
private theorem exists_451 (_ : Odd 451) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 451 + 2 :=
  ⟨17, 887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 452 + 2 :=
  absurd ho (by decide)
private theorem exists_453 (_ : Odd 453) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 453 + 2 :=
  ⟨31, 877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 454 + 2 :=
  absurd ho (by decide)
private theorem exists_455 (_ : Odd 455) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 455 + 2 :=
  ⟨5, 907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 456 + 2 :=
  absurd ho (by decide)
private theorem exists_457 (_ : Odd 457) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 457 + 2 :=
  ⟨5, 911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 458 + 2 :=
  absurd ho (by decide)
private theorem exists_459 (_ : Odd 459) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 459 + 2 :=
  ⟨13, 907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 460 + 2 :=
  absurd ho (by decide)
private theorem exists_461 (_ : Odd 461) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 461 + 2 :=
  ⟨5, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (ho : Odd 462) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 462 + 2 :=
  absurd ho (by decide)
private theorem exists_463 (_ : Odd 463) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 463 + 2 :=
  ⟨17, 911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (ho : Odd 464) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 464 + 2 :=
  absurd ho (by decide)
private theorem exists_465 (_ : Odd 465) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 465 + 2 :=
  ⟨3, 929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 466 + 2 :=
  absurd ho (by decide)
private theorem exists_467 (_ : Odd 467) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 467 + 2 :=
  ⟨7, 929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (ho : Odd 468) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 468 + 2 :=
  absurd ho (by decide)
private theorem exists_469 (_ : Odd 469) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 469 + 2 :=
  ⟨3, 937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 470 + 2 :=
  absurd ho (by decide)
private theorem exists_471 (_ : Odd 471) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 471 + 2 :=
  ⟨3, 941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 472 + 2 :=
  absurd ho (by decide)
private theorem exists_473 (_ : Odd 473) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 473 + 2 :=
  ⟨7, 941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 474 + 2 :=
  absurd ho (by decide)
private theorem exists_475 (_ : Odd 475) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 475 + 2 :=
  ⟨5, 947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 476 + 2 :=
  absurd ho (by decide)
private theorem exists_477 (_ : Odd 477) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 477 + 2 :=
  ⟨3, 953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 478 + 2 :=
  absurd ho (by decide)
private theorem exists_479 (_ : Odd 479) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 479 + 2 :=
  ⟨7, 953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (ho : Odd 480) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 480 + 2 :=
  absurd ho (by decide)
private theorem exists_481 (_ : Odd 481) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 481 + 2 :=
  ⟨11, 953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 482 + 2 :=
  absurd ho (by decide)
private theorem exists_483 (_ : Odd 483) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 483 + 2 :=
  ⟨31, 937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (ho : Odd 484) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 484 + 2 :=
  absurd ho (by decide)
private theorem exists_485 (_ : Odd 485) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 485 + 2 :=
  ⟨5, 967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (ho : Odd 486) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 486 + 2 :=
  absurd ho (by decide)
private theorem exists_487 (_ : Odd 487) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 487 + 2 :=
  ⟨5, 971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (ho : Odd 488) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 488 + 2 :=
  absurd ho (by decide)
private theorem exists_489 (_ : Odd 489) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 489 + 2 :=
  ⟨3, 977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 490 + 2 :=
  absurd ho (by decide)
private theorem exists_491 (_ : Odd 491) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 491 + 2 :=
  ⟨7, 977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (ho : Odd 492) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 492 + 2 :=
  absurd ho (by decide)
private theorem exists_493 (_ : Odd 493) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 493 + 2 :=
  ⟨5, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 494 + 2 :=
  absurd ho (by decide)
private theorem exists_495 (_ : Odd 495) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 495 + 2 :=
  ⟨73, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 496 + 2 :=
  absurd ho (by decide)
private theorem exists_497 (_ : Odd 497) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 497 + 2 :=
  ⟨5, 991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 498 + 2 :=
  absurd ho (by decide)
private theorem exists_499 (_ : Odd 499) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 499 + 2 :=
  ⟨3, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (ho : Odd 500) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * 500 + 2 :=
  absurd ho (by decide)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
  · exact exists_354 ho
  · exact exists_355 ho
  · exact exists_356 ho
  · exact exists_357 ho
  · exact exists_358 ho
  · exact exists_359 ho
  · exact exists_360 ho
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_361 ho
  · exact exists_362 ho
  · exact exists_363 ho
  · exact exists_364 ho
  · exact exists_365 ho
  · exact exists_366 ho
  · exact exists_367 ho
  · exact exists_368 ho
  · exact exists_369 ho
  · exact exists_370 ho
  · exact exists_371 ho
  · exact exists_372 ho
  · exact exists_373 ho
  · exact exists_374 ho
  · exact exists_375 ho
  · exact exists_376 ho
  · exact exists_377 ho
  · exact exists_378 ho
  · exact exists_379 ho
  · exact exists_380 ho
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_381 ho
  · exact exists_382 ho
  · exact exists_383 ho
  · exact exists_384 ho
  · exact exists_385 ho
  · exact exists_386 ho
  · exact exists_387 ho
  · exact exists_388 ho
  · exact exists_389 ho
  · exact exists_390 ho
  · exact exists_391 ho
  · exact exists_392 ho
  · exact exists_393 ho
  · exact exists_394 ho
  · exact exists_395 ho
  · exact exists_396 ho
  · exact exists_397 ho
  · exact exists_398 ho
  · exact exists_399 ho
  · exact exists_400 ho
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_401 ho
  · exact exists_402 ho
  · exact exists_403 ho
  · exact exists_404 ho
  · exact exists_405 ho
  · exact exists_406 ho
  · exact exists_407 ho
  · exact exists_408 ho
  · exact exists_409 ho
  · exact exists_410 ho
  · exact exists_411 ho
  · exact exists_412 ho
  · exact exists_413 ho
  · exact exists_414 ho
  · exact exists_415 ho
  · exact exists_416 ho
  · exact exists_417 ho
  · exact exists_418 ho
  · exact exists_419 ho
  · exact exists_420 ho
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_421 ho
  · exact exists_422 ho
  · exact exists_423 ho
  · exact exists_424 ho
  · exact exists_425 ho
  · exact exists_426 ho
  · exact exists_427 ho
  · exact exists_428 ho
  · exact exists_429 ho
  · exact exists_430 ho
  · exact exists_431 ho
  · exact exists_432 ho
  · exact exists_433 ho
  · exact exists_434 ho
  · exact exists_435 ho
  · exact exists_436 ho
  · exact exists_437 ho
  · exact exists_438 ho
  · exact exists_439 ho
  · exact exists_440 ho
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_441 ho
  · exact exists_442 ho
  · exact exists_443 ho
  · exact exists_444 ho
  · exact exists_445 ho
  · exact exists_446 ho
  · exact exists_447 ho
  · exact exists_448 ho
  · exact exists_449 ho
  · exact exists_450 ho
  · exact exists_451 ho
  · exact exists_452 ho
  · exact exists_453 ho
  · exact exists_454 ho
  · exact exists_455 ho
  · exact exists_456 ho
  · exact exists_457 ho
  · exact exists_458 ho
  · exact exists_459 ho
  · exact exists_460 ho
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_461 ho
  · exact exists_462 ho
  · exact exists_463 ho
  · exact exists_464 ho
  · exact exists_465 ho
  · exact exists_466 ho
  · exact exists_467 ho
  · exact exists_468 ho
  · exact exists_469 ho
  · exact exists_470 ho
  · exact exists_471 ho
  · exact exists_472 ho
  · exact exists_473 ho
  · exact exists_474 ho
  · exact exists_475 ho
  · exact exists_476 ho
  · exact exists_477 ho
  · exact exists_478 ho
  · exact exists_479 ho
  · exact exists_480 ho
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  interval_cases n
  · exact exists_481 ho
  · exact exists_482 ho
  · exact exists_483 ho
  · exact exists_484 ho
  · exact exists_485 ho
  · exact exists_486 ho
  · exact exists_487 ho
  · exact exists_488 ho
  · exact exists_489 ho
  · exact exists_490 ho
  · exact exists_491 ho
  · exact exists_492 ho
  · exact exists_493 ho
  · exact exists_494 ho
  · exact exists_495 ho
  · exact exists_496 ho
  · exact exists_497 ho
  · exact exists_498 ho
  · exact exists_499 ho
  · exact exists_500 ho

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 500) (ho : Odd n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) ho
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) ho
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) ho
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) ho
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) ho
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) ho
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) ho
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) ho
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) ho
  exact exists_block_481_500 n h481 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 500 → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2.H1 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a306513_R1_H2_R2_H1_R1
