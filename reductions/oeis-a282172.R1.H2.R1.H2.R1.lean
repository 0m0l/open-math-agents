import OMAReductions.R_oeis_a282172_R1_H2_R1
import Mathlib

/-
  Every odd n with 301 ≤ n ≤ 450 is a sum of five tetrahedral numbers.
  The leftover is every odd n > 450.
-/

namespace OMA.R_oeis_a282172_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_301 (_ : Odd 301) : ∃ a b c d e : ℕ, 301 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 3, 11, by norm_num [tet]⟩
private theorem exists_302 (ho : Odd 302) : ∃ a b c d e : ℕ, 302 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_303 (_ : Odd 303) : ∃ a b c d e : ℕ, 303 = tet a + tet b + tet c + tet d + tet e :=
  ⟨2, 2, 3, 8, 9, by norm_num [tet]⟩
private theorem exists_304 (ho : Odd 304) : ∃ a b c d e : ℕ, 304 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_305 (_ : Odd 305) : ∃ a b c d e : ℕ, 305 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 10, by norm_num [tet]⟩
private theorem exists_306 (ho : Odd 306) : ∃ a b c d e : ℕ, 306 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_307 (_ : Odd 307) : ∃ a b c d e : ℕ, 307 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 4, 11, by norm_num [tet]⟩
private theorem exists_308 (ho : Odd 308) : ∃ a b c d e : ℕ, 308 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_309 (_ : Odd 309) : ∃ a b c d e : ℕ, 309 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 7, 10, by norm_num [tet]⟩
private theorem exists_310 (ho : Odd 310) : ∃ a b c d e : ℕ, 310 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_311 (_ : Odd 311) : ∃ a b c d e : ℕ, 311 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 10, by norm_num [tet]⟩
private theorem exists_312 (ho : Odd 312) : ∃ a b c d e : ℕ, 312 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_313 (_ : Odd 313) : ∃ a b c d e : ℕ, 313 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 5, 6, 10, by norm_num [tet]⟩
private theorem exists_314 (ho : Odd 314) : ∃ a b c d e : ℕ, 314 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_315 (_ : Odd 315) : ∃ a b c d e : ℕ, 315 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 7, 10, by norm_num [tet]⟩
private theorem exists_316 (ho : Odd 316) : ∃ a b c d e : ℕ, 316 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_317 (_ : Odd 317) : ∃ a b c d e : ℕ, 317 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 4, 11, by norm_num [tet]⟩
private theorem exists_318 (ho : Odd 318) : ∃ a b c d e : ℕ, 318 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_319 (_ : Odd 319) : ∃ a b c d e : ℕ, 319 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 7, 9, by norm_num [tet]⟩
private theorem exists_320 (ho : Odd 320) : ∃ a b c d e : ℕ, 320 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_321 (_ : Odd 321) : ∃ a b c d e : ℕ, 321 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 5, 11, by norm_num [tet]⟩
private theorem exists_322 (ho : Odd 322) : ∃ a b c d e : ℕ, 322 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_323 (_ : Odd 323) : ∃ a b c d e : ℕ, 323 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 5, 11, by norm_num [tet]⟩
private theorem exists_324 (ho : Odd 324) : ∃ a b c d e : ℕ, 324 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_325 (_ : Odd 325) : ∃ a b c d e : ℕ, 325 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 5, 11, by norm_num [tet]⟩
private theorem exists_326 (ho : Odd 326) : ∃ a b c d e : ℕ, 326 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_327 (_ : Odd 327) : ∃ a b c d e : ℕ, 327 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 4, 11, by norm_num [tet]⟩
private theorem exists_328 (ho : Odd 328) : ∃ a b c d e : ℕ, 328 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_329 (_ : Odd 329) : ∃ a b c d e : ℕ, 329 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 5, 11, by norm_num [tet]⟩
private theorem exists_330 (ho : Odd 330) : ∃ a b c d e : ℕ, 330 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_331 (_ : Odd 331) : ∃ a b c d e : ℕ, 331 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 9, 9, by norm_num [tet]⟩
private theorem exists_332 (ho : Odd 332) : ∃ a b c d e : ℕ, 332 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_333 (_ : Odd 333) : ∃ a b c d e : ℕ, 333 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 7, 9, by norm_num [tet]⟩
private theorem exists_334 (ho : Odd 334) : ∃ a b c d e : ℕ, 334 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_335 (_ : Odd 335) : ∃ a b c d e : ℕ, 335 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 9, 9, by norm_num [tet]⟩
private theorem exists_336 (ho : Odd 336) : ∃ a b c d e : ℕ, 336 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_337 (_ : Odd 337) : ∃ a b c d e : ℕ, 337 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 7, 9, by norm_num [tet]⟩
private theorem exists_338 (ho : Odd 338) : ∃ a b c d e : ℕ, 338 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_339 (_ : Odd 339) : ∃ a b c d e : ℕ, 339 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 7, 10, by norm_num [tet]⟩
private theorem exists_340 (ho : Odd 340) : ∃ a b c d e : ℕ, 340 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_341 (_ : Odd 341) : ∃ a b c d e : ℕ, 341 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 10, by norm_num [tet]⟩
private theorem exists_342 (ho : Odd 342) : ∃ a b c d e : ℕ, 342 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_343 (_ : Odd 343) : ∃ a b c d e : ℕ, 343 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 6, 11, by norm_num [tet]⟩
private theorem exists_344 (ho : Odd 344) : ∃ a b c d e : ℕ, 344 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_345 (_ : Odd 345) : ∃ a b c d e : ℕ, 345 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 8, 10, by norm_num [tet]⟩
private theorem exists_346 (ho : Odd 346) : ∃ a b c d e : ℕ, 346 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_347 (_ : Odd 347) : ∃ a b c d e : ℕ, 347 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 6, 11, by norm_num [tet]⟩
private theorem exists_348 (ho : Odd 348) : ∃ a b c d e : ℕ, 348 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_349 (_ : Odd 349) : ∃ a b c d e : ℕ, 349 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 5, 7, 10, by norm_num [tet]⟩
private theorem exists_350 (ho : Odd 350) : ∃ a b c d e : ℕ, 350 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_351 (_ : Odd 351) : ∃ a b c d e : ℕ, 351 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 8, 10, by norm_num [tet]⟩
private theorem exists_352 (ho : Odd 352) : ∃ a b c d e : ℕ, 352 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_353 (_ : Odd 353) : ∃ a b c d e : ℕ, 353 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 11, by norm_num [tet]⟩
private theorem exists_354 (ho : Odd 354) : ∃ a b c d e : ℕ, 354 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_355 (_ : Odd 355) : ∃ a b c d e : ℕ, 355 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 8, 9, by norm_num [tet]⟩
private theorem exists_356 (ho : Odd 356) : ∃ a b c d e : ℕ, 356 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_357 (_ : Odd 357) : ∃ a b c d e : ℕ, 357 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 5, 11, by norm_num [tet]⟩
private theorem exists_358 (ho : Odd 358) : ∃ a b c d e : ℕ, 358 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_359 (_ : Odd 359) : ∃ a b c d e : ℕ, 359 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 5, 7, 10, by norm_num [tet]⟩
private theorem exists_360 (ho : Odd 360) : ∃ a b c d e : ℕ, 360 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_361 (_ : Odd 361) : ∃ a b c d e : ℕ, 361 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 8, 10, by norm_num [tet]⟩
private theorem exists_362 (ho : Odd 362) : ∃ a b c d e : ℕ, 362 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_363 (_ : Odd 363) : ∃ a b c d e : ℕ, 363 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 6, 11, by norm_num [tet]⟩
private theorem exists_364 (ho : Odd 364) : ∃ a b c d e : ℕ, 364 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_365 (_ : Odd 365) : ∃ a b c d e : ℕ, 365 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 1, 12, by norm_num [tet]⟩
private theorem exists_366 (ho : Odd 366) : ∃ a b c d e : ℕ, 366 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_367 (_ : Odd 367) : ∃ a b c d e : ℕ, 367 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 1, 12, by norm_num [tet]⟩
private theorem exists_368 (ho : Odd 368) : ∃ a b c d e : ℕ, 368 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_369 (_ : Odd 369) : ∃ a b c d e : ℕ, 369 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 2, 12, by norm_num [tet]⟩
private theorem exists_370 (ho : Odd 370) : ∃ a b c d e : ℕ, 370 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_371 (_ : Odd 371) : ∃ a b c d e : ℕ, 371 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 11, by norm_num [tet]⟩
private theorem exists_372 (ho : Odd 372) : ∃ a b c d e : ℕ, 372 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_373 (_ : Odd 373) : ∃ a b c d e : ℕ, 373 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 2, 12, by norm_num [tet]⟩
private theorem exists_374 (ho : Odd 374) : ∃ a b c d e : ℕ, 374 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_375 (_ : Odd 375) : ∃ a b c d e : ℕ, 375 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 3, 12, by norm_num [tet]⟩
private theorem exists_376 (ho : Odd 376) : ∃ a b c d e : ℕ, 376 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_377 (_ : Odd 377) : ∃ a b c d e : ℕ, 377 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 11, by norm_num [tet]⟩
private theorem exists_378 (ho : Odd 378) : ∃ a b c d e : ℕ, 378 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_379 (_ : Odd 379) : ∃ a b c d e : ℕ, 379 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 3, 12, by norm_num [tet]⟩
private theorem exists_380 (ho : Odd 380) : ∃ a b c d e : ℕ, 380 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_381 (_ : Odd 381) : ∃ a b c d e : ℕ, 381 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 7, 11, by norm_num [tet]⟩
private theorem exists_382 (ho : Odd 382) : ∃ a b c d e : ℕ, 382 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_383 (_ : Odd 383) : ∃ a b c d e : ℕ, 383 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 2, 2, 3, 12, by norm_num [tet]⟩
private theorem exists_384 (ho : Odd 384) : ∃ a b c d e : ℕ, 384 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_385 (_ : Odd 385) : ∃ a b c d e : ℕ, 385 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 10, by norm_num [tet]⟩
private theorem exists_386 (ho : Odd 386) : ∃ a b c d e : ℕ, 386 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_387 (_ : Odd 387) : ∃ a b c d e : ℕ, 387 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 9, 10, by norm_num [tet]⟩
private theorem exists_388 (ho : Odd 388) : ∃ a b c d e : ℕ, 388 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_389 (_ : Odd 389) : ∃ a b c d e : ℕ, 389 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 9, 10, by norm_num [tet]⟩
private theorem exists_390 (ho : Odd 390) : ∃ a b c d e : ℕ, 390 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_391 (_ : Odd 391) : ∃ a b c d e : ℕ, 391 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 7, 11, by norm_num [tet]⟩
private theorem exists_392 (ho : Odd 392) : ∃ a b c d e : ℕ, 392 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_393 (_ : Odd 393) : ∃ a b c d e : ℕ, 393 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 9, 10, by norm_num [tet]⟩
private theorem exists_394 (ho : Odd 394) : ∃ a b c d e : ℕ, 394 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_395 (_ : Odd 395) : ∃ a b c d e : ℕ, 395 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 9, 10, by norm_num [tet]⟩
private theorem exists_396 (ho : Odd 396) : ∃ a b c d e : ℕ, 396 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_397 (_ : Odd 397) : ∃ a b c d e : ℕ, 397 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 8, 10, by norm_num [tet]⟩
private theorem exists_398 (ho : Odd 398) : ∃ a b c d e : ℕ, 398 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_399 (_ : Odd 399) : ∃ a b c d e : ℕ, 399 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 5, 12, by norm_num [tet]⟩
private theorem exists_400 (ho : Odd 400) : ∃ a b c d e : ℕ, 400 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_401 (_ : Odd 401) : ∃ a b c d e : ℕ, 401 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 5, 12, by norm_num [tet]⟩
private theorem exists_402 (ho : Odd 402) : ∃ a b c d e : ℕ, 402 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_403 (_ : Odd 403) : ∃ a b c d e : ℕ, 403 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 5, 12, by norm_num [tet]⟩
private theorem exists_404 (ho : Odd 404) : ∃ a b c d e : ℕ, 404 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_405 (_ : Odd 405) : ∃ a b c d e : ℕ, 405 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 9, 10, by norm_num [tet]⟩
private theorem exists_406 (ho : Odd 406) : ∃ a b c d e : ℕ, 406 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_407 (_ : Odd 407) : ∃ a b c d e : ℕ, 407 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 11, by norm_num [tet]⟩
private theorem exists_408 (ho : Odd 408) : ∃ a b c d e : ℕ, 408 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_409 (_ : Odd 409) : ∃ a b c d e : ℕ, 409 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 5, 12, by norm_num [tet]⟩
private theorem exists_410 (ho : Odd 410) : ∃ a b c d e : ℕ, 410 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_411 (_ : Odd 411) : ∃ a b c d e : ℕ, 411 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 8, 11, by norm_num [tet]⟩
private theorem exists_412 (ho : Odd 412) : ∃ a b c d e : ℕ, 412 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_413 (_ : Odd 413) : ∃ a b c d e : ℕ, 413 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 5, 12, by norm_num [tet]⟩
private theorem exists_414 (ho : Odd 414) : ∃ a b c d e : ℕ, 414 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_415 (_ : Odd 415) : ∃ a b c d e : ℕ, 415 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 9, 9, by norm_num [tet]⟩
private theorem exists_416 (ho : Odd 416) : ∃ a b c d e : ℕ, 416 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_417 (_ : Odd 417) : ∃ a b c d e : ℕ, 417 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 8, 11, by norm_num [tet]⟩
private theorem exists_418 (ho : Odd 418) : ∃ a b c d e : ℕ, 418 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_419 (_ : Odd 419) : ∃ a b c d e : ℕ, 419 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 5, 12, by norm_num [tet]⟩
private theorem exists_420 (ho : Odd 420) : ∃ a b c d e : ℕ, 420 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_421 (_ : Odd 421) : ∃ a b c d e : ℕ, 421 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 6, 12, by norm_num [tet]⟩
private theorem exists_422 (ho : Odd 422) : ∃ a b c d e : ℕ, 422 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_423 (_ : Odd 423) : ∃ a b c d e : ℕ, 423 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 5, 12, by norm_num [tet]⟩
private theorem exists_424 (ho : Odd 424) : ∃ a b c d e : ℕ, 424 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_425 (_ : Odd 425) : ∃ a b c d e : ℕ, 425 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 6, 12, by norm_num [tet]⟩
private theorem exists_426 (ho : Odd 426) : ∃ a b c d e : ℕ, 426 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_427 (_ : Odd 427) : ∃ a b c d e : ℕ, 427 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 8, 11, by norm_num [tet]⟩
private theorem exists_428 (ho : Odd 428) : ∃ a b c d e : ℕ, 428 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_429 (_ : Odd 429) : ∃ a b c d e : ℕ, 429 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 4, 5, 12, by norm_num [tet]⟩
private theorem exists_430 (ho : Odd 430) : ∃ a b c d e : ℕ, 430 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_431 (_ : Odd 431) : ∃ a b c d e : ℕ, 431 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 12, by norm_num [tet]⟩
private theorem exists_432 (ho : Odd 432) : ∃ a b c d e : ℕ, 432 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_433 (_ : Odd 433) : ∃ a b c d e : ℕ, 433 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 6, 6, 11, by norm_num [tet]⟩
private theorem exists_434 (ho : Odd 434) : ∃ a b c d e : ℕ, 434 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_435 (_ : Odd 435) : ∃ a b c d e : ℕ, 435 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 5, 12, by norm_num [tet]⟩
private theorem exists_436 (ho : Odd 436) : ∃ a b c d e : ℕ, 436 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_437 (_ : Odd 437) : ∃ a b c d e : ℕ, 437 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 3, 4, 8, 11, by norm_num [tet]⟩
private theorem exists_438 (ho : Odd 438) : ∃ a b c d e : ℕ, 438 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_439 (_ : Odd 439) : ∃ a b c d e : ℕ, 439 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 4, 5, 12, by norm_num [tet]⟩
private theorem exists_440 (ho : Odd 440) : ∃ a b c d e : ℕ, 440 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_441 (_ : Odd 441) : ∃ a b c d e : ℕ, 441 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 10, 10, by norm_num [tet]⟩
private theorem exists_442 (ho : Odd 442) : ∃ a b c d e : ℕ, 442 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_443 (_ : Odd 443) : ∃ a b c d e : ℕ, 443 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 1, 10, 10, by norm_num [tet]⟩
private theorem exists_444 (ho : Odd 444) : ∃ a b c d e : ℕ, 444 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_445 (_ : Odd 445) : ∃ a b c d e : ℕ, 445 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 10, 10, by norm_num [tet]⟩
private theorem exists_446 (ho : Odd 446) : ∃ a b c d e : ℕ, 446 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_447 (_ : Odd 447) : ∃ a b c d e : ℕ, 447 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 4, 4, 8, 11, by norm_num [tet]⟩
private theorem exists_448 (ho : Odd 448) : ∃ a b c d e : ℕ, 448 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_449 (_ : Odd 449) : ∃ a b c d e : ℕ, 449 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 12, by norm_num [tet]⟩
private theorem exists_450 (ho : Odd 450) : ∃ a b c d e : ℕ, 450 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (ho : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (ho : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (ho : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
  exact exists_block_441_450 n h441 hN ho

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 300 < n → n ≤ 450 → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 450 < n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n ho hn hN
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1.H2 := by
  intro h1 h2 n ho hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n ho h
  · exact h1 n ho hn h

end OMA.R_oeis_a282172_R1_H2_R1_H2_R1
