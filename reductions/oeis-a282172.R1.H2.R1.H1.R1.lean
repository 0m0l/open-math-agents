import OMAReductions.R_oeis_a282172_R1_H2_R1
import Mathlib

/-
  Every even n with 301 ≤ n ≤ 450 is a sum of five tetrahedral numbers.
  The leftover is every even n > 450.
-/

namespace OMA.R_oeis_a282172_R1_H2_R1_H1_R1

open OMA.S_oeis_a282172

private theorem exists_301 (he : Even 301) : ∃ a b c d e : ℕ, 301 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_302 (_ : Even 302) : ∃ a b c d e : ℕ, 302 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 2, 3, 11, by norm_num [tet]⟩
private theorem exists_303 (he : Even 303) : ∃ a b c d e : ℕ, 303 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_304 (_ : Even 304) : ∃ a b c d e : ℕ, 304 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 7, 10, by norm_num [tet]⟩
private theorem exists_305 (he : Even 305) : ∃ a b c d e : ℕ, 305 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_306 (_ : Even 306) : ∃ a b c d e : ℕ, 306 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 4, 11, by norm_num [tet]⟩
private theorem exists_307 (he : Even 307) : ∃ a b c d e : ℕ, 307 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_308 (_ : Even 308) : ∃ a b c d e : ℕ, 308 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 7, 10, by norm_num [tet]⟩
private theorem exists_309 (he : Even 309) : ∃ a b c d e : ℕ, 309 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_310 (_ : Even 310) : ∃ a b c d e : ℕ, 310 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 4, 11, by norm_num [tet]⟩
private theorem exists_311 (he : Even 311) : ∃ a b c d e : ℕ, 311 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_312 (_ : Even 312) : ∃ a b c d e : ℕ, 312 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 6, 10, by norm_num [tet]⟩
private theorem exists_313 (he : Even 313) : ∃ a b c d e : ℕ, 313 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_314 (_ : Even 314) : ∃ a b c d e : ℕ, 314 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 7, 10, by norm_num [tet]⟩
private theorem exists_315 (he : Even 315) : ∃ a b c d e : ℕ, 315 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_316 (_ : Even 316) : ∃ a b c d e : ℕ, 316 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 4, 11, by norm_num [tet]⟩
private theorem exists_317 (he : Even 317) : ∃ a b c d e : ℕ, 317 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_318 (_ : Even 318) : ∃ a b c d e : ℕ, 318 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 7, 10, by norm_num [tet]⟩
private theorem exists_319 (he : Even 319) : ∃ a b c d e : ℕ, 319 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_320 (_ : Even 320) : ∃ a b c d e : ℕ, 320 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 8, 9, by norm_num [tet]⟩
private theorem exists_321 (he : Even 321) : ∃ a b c d e : ℕ, 321 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_322 (_ : Even 322) : ∃ a b c d e : ℕ, 322 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 5, 11, by norm_num [tet]⟩
private theorem exists_323 (he : Even 323) : ∃ a b c d e : ℕ, 323 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_324 (_ : Even 324) : ∃ a b c d e : ℕ, 324 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 7, 10, by norm_num [tet]⟩
private theorem exists_325 (he : Even 325) : ∃ a b c d e : ℕ, 325 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_326 (_ : Even 326) : ∃ a b c d e : ℕ, 326 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 4, 11, by norm_num [tet]⟩
private theorem exists_327 (he : Even 327) : ∃ a b c d e : ℕ, 327 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_328 (_ : Even 328) : ∃ a b c d e : ℕ, 328 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 7, 10, by norm_num [tet]⟩
private theorem exists_329 (he : Even 329) : ∃ a b c d e : ℕ, 329 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_330 (_ : Even 330) : ∃ a b c d e : ℕ, 330 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 9, by norm_num [tet]⟩
private theorem exists_331 (he : Even 331) : ∃ a b c d e : ℕ, 331 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_332 (_ : Even 332) : ∃ a b c d e : ℕ, 332 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 6, 10, by norm_num [tet]⟩
private theorem exists_333 (he : Even 333) : ∃ a b c d e : ℕ, 333 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_334 (_ : Even 334) : ∃ a b c d e : ℕ, 334 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 9, 9, by norm_num [tet]⟩
private theorem exists_335 (he : Even 335) : ∃ a b c d e : ℕ, 335 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_336 (_ : Even 336) : ∃ a b c d e : ℕ, 336 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 6, 10, by norm_num [tet]⟩
private theorem exists_337 (he : Even 337) : ∃ a b c d e : ℕ, 337 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_338 (_ : Even 338) : ∃ a b c d e : ℕ, 338 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 9, 9, by norm_num [tet]⟩
private theorem exists_339 (he : Even 339) : ∃ a b c d e : ℕ, 339 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_340 (_ : Even 340) : ∃ a b c d e : ℕ, 340 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 8, 10, by norm_num [tet]⟩
private theorem exists_341 (he : Even 341) : ∃ a b c d e : ℕ, 341 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_342 (_ : Even 342) : ∃ a b c d e : ℕ, 342 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 6, 11, by norm_num [tet]⟩
private theorem exists_343 (he : Even 343) : ∃ a b c d e : ℕ, 343 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_344 (_ : Even 344) : ∃ a b c d e : ℕ, 344 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 8, 10, by norm_num [tet]⟩
private theorem exists_345 (he : Even 345) : ∃ a b c d e : ℕ, 345 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_346 (_ : Even 346) : ∃ a b c d e : ℕ, 346 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 6, 11, by norm_num [tet]⟩
private theorem exists_347 (he : Even 347) : ∃ a b c d e : ℕ, 347 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_348 (_ : Even 348) : ∃ a b c d e : ℕ, 348 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 8, 10, by norm_num [tet]⟩
private theorem exists_349 (he : Even 349) : ∃ a b c d e : ℕ, 349 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_350 (_ : Even 350) : ∃ a b c d e : ℕ, 350 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 8, 10, by norm_num [tet]⟩
private theorem exists_351 (he : Even 351) : ∃ a b c d e : ℕ, 351 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_352 (_ : Even 352) : ∃ a b c d e : ℕ, 352 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 6, 11, by norm_num [tet]⟩
private theorem exists_353 (he : Even 353) : ∃ a b c d e : ℕ, 353 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_354 (_ : Even 354) : ∃ a b c d e : ℕ, 354 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 8, 10, by norm_num [tet]⟩
private theorem exists_355 (he : Even 355) : ∃ a b c d e : ℕ, 355 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_356 (_ : Even 356) : ∃ a b c d e : ℕ, 356 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 5, 11, by norm_num [tet]⟩
private theorem exists_357 (he : Even 357) : ∃ a b c d e : ℕ, 357 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_358 (_ : Even 358) : ∃ a b c d e : ℕ, 358 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 5, 5, 11, by norm_num [tet]⟩
private theorem exists_359 (he : Even 359) : ∃ a b c d e : ℕ, 359 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_360 (_ : Even 360) : ∃ a b c d e : ℕ, 360 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 8, 10, by norm_num [tet]⟩
private theorem exists_361 (he : Even 361) : ∃ a b c d e : ℕ, 361 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_362 (_ : Even 362) : ∃ a b c d e : ℕ, 362 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 6, 11, by norm_num [tet]⟩
private theorem exists_363 (he : Even 363) : ∃ a b c d e : ℕ, 363 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_364 (_ : Even 364) : ∃ a b c d e : ℕ, 364 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 0, 12, by norm_num [tet]⟩
private theorem exists_365 (he : Even 365) : ∃ a b c d e : ℕ, 365 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_366 (_ : Even 366) : ∃ a b c d e : ℕ, 366 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 1, 12, by norm_num [tet]⟩
private theorem exists_367 (he : Even 367) : ∃ a b c d e : ℕ, 367 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_368 (_ : Even 368) : ∃ a b c d e : ℕ, 368 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 2, 12, by norm_num [tet]⟩
private theorem exists_369 (he : Even 369) : ∃ a b c d e : ℕ, 369 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_370 (_ : Even 370) : ∃ a b c d e : ℕ, 370 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 7, 11, by norm_num [tet]⟩
private theorem exists_371 (he : Even 371) : ∃ a b c d e : ℕ, 371 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_372 (_ : Even 372) : ∃ a b c d e : ℕ, 372 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 2, 12, by norm_num [tet]⟩
private theorem exists_373 (he : Even 373) : ∃ a b c d e : ℕ, 373 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_374 (_ : Even 374) : ∃ a b c d e : ℕ, 374 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 3, 12, by norm_num [tet]⟩
private theorem exists_375 (he : Even 375) : ∃ a b c d e : ℕ, 375 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_376 (_ : Even 376) : ∃ a b c d e : ℕ, 376 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 3, 12, by norm_num [tet]⟩
private theorem exists_377 (he : Even 377) : ∃ a b c d e : ℕ, 377 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_378 (_ : Even 378) : ∃ a b c d e : ℕ, 378 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 3, 12, by norm_num [tet]⟩
private theorem exists_379 (he : Even 379) : ∃ a b c d e : ℕ, 379 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_380 (_ : Even 380) : ∃ a b c d e : ℕ, 380 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 7, 11, by norm_num [tet]⟩
private theorem exists_381 (he : Even 381) : ∃ a b c d e : ℕ, 381 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_382 (_ : Even 382) : ∃ a b c d e : ℕ, 382 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 3, 12, by norm_num [tet]⟩
private theorem exists_383 (he : Even 383) : ∃ a b c d e : ℕ, 383 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_384 (_ : Even 384) : ∃ a b c d e : ℕ, 384 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 4, 12, by norm_num [tet]⟩
private theorem exists_385 (he : Even 385) : ∃ a b c d e : ℕ, 385 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_386 (_ : Even 386) : ∃ a b c d e : ℕ, 386 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 9, 10, by norm_num [tet]⟩
private theorem exists_387 (he : Even 387) : ∃ a b c d e : ℕ, 387 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_388 (_ : Even 388) : ∃ a b c d e : ℕ, 388 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 4, 12, by norm_num [tet]⟩
private theorem exists_389 (he : Even 389) : ∃ a b c d e : ℕ, 389 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_390 (_ : Even 390) : ∃ a b c d e : ℕ, 390 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 7, 11, by norm_num [tet]⟩
private theorem exists_391 (he : Even 391) : ∃ a b c d e : ℕ, 391 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_392 (_ : Even 392) : ∃ a b c d e : ℕ, 392 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 4, 12, by norm_num [tet]⟩
private theorem exists_393 (he : Even 393) : ∃ a b c d e : ℕ, 393 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_394 (_ : Even 394) : ∃ a b c d e : ℕ, 394 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 4, 12, by norm_num [tet]⟩
private theorem exists_395 (he : Even 395) : ∃ a b c d e : ℕ, 395 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_396 (_ : Even 396) : ∃ a b c d e : ℕ, 396 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 8, 10, by norm_num [tet]⟩
private theorem exists_397 (he : Even 397) : ∃ a b c d e : ℕ, 397 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_398 (_ : Even 398) : ∃ a b c d e : ℕ, 398 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 6, 11, by norm_num [tet]⟩
private theorem exists_399 (he : Even 399) : ∃ a b c d e : ℕ, 399 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_400 (_ : Even 400) : ∃ a b c d e : ℕ, 400 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 5, 12, by norm_num [tet]⟩
private theorem exists_401 (he : Even 401) : ∃ a b c d e : ℕ, 401 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_402 (_ : Even 402) : ∃ a b c d e : ℕ, 402 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 6, 11, by norm_num [tet]⟩
private theorem exists_403 (he : Even 403) : ∃ a b c d e : ℕ, 403 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_404 (_ : Even 404) : ∃ a b c d e : ℕ, 404 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 4, 12, by norm_num [tet]⟩
private theorem exists_405 (he : Even 405) : ∃ a b c d e : ℕ, 405 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_406 (_ : Even 406) : ∃ a b c d e : ℕ, 406 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 8, 11, by norm_num [tet]⟩
private theorem exists_407 (he : Even 407) : ∃ a b c d e : ℕ, 407 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_408 (_ : Even 408) : ∃ a b c d e : ℕ, 408 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 8, 11, by norm_num [tet]⟩
private theorem exists_409 (he : Even 409) : ∃ a b c d e : ℕ, 409 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_410 (_ : Even 410) : ∃ a b c d e : ℕ, 410 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 8, 11, by norm_num [tet]⟩
private theorem exists_411 (he : Even 411) : ∃ a b c d e : ℕ, 411 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_412 (_ : Even 412) : ∃ a b c d e : ℕ, 412 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 6, 11, by norm_num [tet]⟩
private theorem exists_413 (he : Even 413) : ∃ a b c d e : ℕ, 413 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_414 (_ : Even 414) : ∃ a b c d e : ℕ, 414 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 9, 9, by norm_num [tet]⟩
private theorem exists_415 (he : Even 415) : ∃ a b c d e : ℕ, 415 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_416 (_ : Even 416) : ∃ a b c d e : ℕ, 416 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 8, 11, by norm_num [tet]⟩
private theorem exists_417 (he : Even 417) : ∃ a b c d e : ℕ, 417 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_418 (_ : Even 418) : ∃ a b c d e : ℕ, 418 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 9, 9, by norm_num [tet]⟩
private theorem exists_419 (he : Even 419) : ∃ a b c d e : ℕ, 419 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_420 (_ : Even 420) : ∃ a b c d e : ℕ, 420 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 6, 12, by norm_num [tet]⟩
private theorem exists_421 (he : Even 421) : ∃ a b c d e : ℕ, 421 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_422 (_ : Even 422) : ∃ a b c d e : ℕ, 422 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 6, 12, by norm_num [tet]⟩
private theorem exists_423 (he : Even 423) : ∃ a b c d e : ℕ, 423 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_424 (_ : Even 424) : ∃ a b c d e : ℕ, 424 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 6, 12, by norm_num [tet]⟩
private theorem exists_425 (he : Even 425) : ∃ a b c d e : ℕ, 425 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_426 (_ : Even 426) : ∃ a b c d e : ℕ, 426 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 8, 11, by norm_num [tet]⟩
private theorem exists_427 (he : Even 427) : ∃ a b c d e : ℕ, 427 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_428 (_ : Even 428) : ∃ a b c d e : ℕ, 428 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 6, 12, by norm_num [tet]⟩
private theorem exists_429 (he : Even 429) : ∃ a b c d e : ℕ, 429 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_430 (_ : Even 430) : ∃ a b c d e : ℕ, 430 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 6, 12, by norm_num [tet]⟩
private theorem exists_431 (he : Even 431) : ∃ a b c d e : ℕ, 431 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_432 (_ : Even 432) : ∃ a b c d e : ℕ, 432 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 3, 6, 12, by norm_num [tet]⟩
private theorem exists_433 (he : Even 433) : ∃ a b c d e : ℕ, 433 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_434 (_ : Even 434) : ∃ a b c d e : ℕ, 434 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 5, 12, by norm_num [tet]⟩
private theorem exists_435 (he : Even 435) : ∃ a b c d e : ℕ, 435 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_436 (_ : Even 436) : ∃ a b c d e : ℕ, 436 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 4, 8, 11, by norm_num [tet]⟩
private theorem exists_437 (he : Even 437) : ∃ a b c d e : ℕ, 437 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_438 (_ : Even 438) : ∃ a b c d e : ℕ, 438 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 5, 12, by norm_num [tet]⟩
private theorem exists_439 (he : Even 439) : ∃ a b c d e : ℕ, 439 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_440 (_ : Even 440) : ∃ a b c d e : ℕ, 440 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 10, 10, by norm_num [tet]⟩
private theorem exists_441 (he : Even 441) : ∃ a b c d e : ℕ, 441 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_442 (_ : Even 442) : ∃ a b c d e : ℕ, 442 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 10, 10, by norm_num [tet]⟩
private theorem exists_443 (he : Even 443) : ∃ a b c d e : ℕ, 443 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_444 (_ : Even 444) : ∃ a b c d e : ℕ, 444 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 10, 10, by norm_num [tet]⟩
private theorem exists_445 (he : Even 445) : ∃ a b c d e : ℕ, 445 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_446 (_ : Even 446) : ∃ a b c d e : ℕ, 446 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 4, 8, 11, by norm_num [tet]⟩
private theorem exists_447 (he : Even 447) : ∃ a b c d e : ℕ, 447 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_448 (_ : Even 448) : ∃ a b c d e : ℕ, 448 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 7, 12, by norm_num [tet]⟩
private theorem exists_449 (he : Even 449) : ∃ a b c d e : ℕ, 449 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_450 (_ : Even 450) : ∃ a b c d e : ℕ, 450 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 10, 10, by norm_num [tet]⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (he : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321) he
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341) he
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361) he
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381) he
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401) he
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421) he
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) he
  exact exists_block_441_450 n h441 hN he

def H1 : Prop :=
  ∀ n : ℕ, Even n → 300 < n → n ≤ 450 → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop :=
  ∀ n : ℕ, Even n → 450 < n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n he hn hN
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1.H1 := by
  intro h1 h2 n he hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n he h
  · exact h1 n he hn h

end OMA.R_oeis_a282172_R1_H2_R1_H1_R1
