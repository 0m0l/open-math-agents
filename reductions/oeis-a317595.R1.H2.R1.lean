import OMAReductions.R_oeis_a317595_R1
import Mathlib

/-
  Every n with 300 < n ≤ 500 has an explicit Goldbach partition of 2n, so DefinedAt n.
  The leftover is the same existence claim for every n > 500.
-/

namespace OMA.R_oeis_a317595_R1_H2_R1

open OMA.S_oeis_a317595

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

private theorem exists_301 : DefinedAt 301 :=
  ⟨271, 331, prime_271, prime_331, by norm_num⟩
private theorem exists_302 : DefinedAt 302 :=
  ⟨293, 311, prime_293, prime_311, by norm_num⟩
private theorem exists_303 : DefinedAt 303 :=
  ⟨293, 313, prime_293, prime_313, by norm_num⟩
private theorem exists_304 : DefinedAt 304 :=
  ⟨277, 331, prime_277, prime_331, by norm_num⟩
private theorem exists_305 : DefinedAt 305 :=
  ⟨293, 317, prime_293, prime_317, by norm_num⟩
private theorem exists_306 : DefinedAt 306 :=
  ⟨281, 331, prime_281, prime_331, by norm_num⟩
private theorem exists_307 : DefinedAt 307 :=
  ⟨307, 307, prime_307, prime_307, by norm_num⟩
private theorem exists_308 : DefinedAt 308 :=
  ⟨269, 347, prime_269, prime_347, by norm_num⟩
private theorem exists_309 : DefinedAt 309 :=
  ⟨307, 311, prime_307, prime_311, by norm_num⟩
private theorem exists_310 : DefinedAt 310 :=
  ⟨307, 313, prime_307, prime_313, by norm_num⟩
private theorem exists_311 : DefinedAt 311 :=
  ⟨311, 311, prime_311, prime_311, by norm_num⟩
private theorem exists_312 : DefinedAt 312 :=
  ⟨311, 313, prime_311, prime_313, by norm_num⟩
private theorem exists_313 : DefinedAt 313 :=
  ⟨313, 313, prime_313, prime_313, by norm_num⟩
private theorem exists_314 : DefinedAt 314 :=
  ⟨311, 317, prime_311, prime_317, by norm_num⟩
private theorem exists_315 : DefinedAt 315 :=
  ⟨313, 317, prime_313, prime_317, by norm_num⟩
private theorem exists_316 : DefinedAt 316 :=
  ⟨283, 349, prime_283, prime_349, by norm_num⟩
private theorem exists_317 : DefinedAt 317 :=
  ⟨317, 317, prime_317, prime_317, by norm_num⟩
private theorem exists_318 : DefinedAt 318 :=
  ⟨283, 353, prime_283, prime_353, by norm_num⟩
private theorem exists_319 : DefinedAt 319 :=
  ⟨307, 331, prime_307, prime_331, by norm_num⟩
private theorem exists_320 : DefinedAt 320 :=
  ⟨293, 347, prime_293, prime_347, by norm_num⟩
private theorem exists_321 : DefinedAt 321 :=
  ⟨311, 331, prime_311, prime_331, by norm_num⟩
private theorem exists_322 : DefinedAt 322 :=
  ⟨313, 331, prime_313, prime_331, by norm_num⟩
private theorem exists_323 : DefinedAt 323 :=
  ⟨293, 353, prime_293, prime_353, by norm_num⟩
private theorem exists_324 : DefinedAt 324 :=
  ⟨317, 331, prime_317, prime_331, by norm_num⟩
private theorem exists_325 : DefinedAt 325 :=
  ⟨313, 337, prime_313, prime_337, by norm_num⟩
private theorem exists_326 : DefinedAt 326 :=
  ⟨293, 359, prime_293, prime_359, by norm_num⟩
private theorem exists_327 : DefinedAt 327 :=
  ⟨317, 337, prime_317, prime_337, by norm_num⟩
private theorem exists_328 : DefinedAt 328 :=
  ⟨307, 349, prime_307, prime_349, by norm_num⟩
private theorem exists_329 : DefinedAt 329 :=
  ⟨311, 347, prime_311, prime_347, by norm_num⟩
private theorem exists_330 : DefinedAt 330 :=
  ⟨313, 347, prime_313, prime_347, by norm_num⟩
private theorem exists_331 : DefinedAt 331 :=
  ⟨331, 331, prime_331, prime_331, by norm_num⟩
private theorem exists_332 : DefinedAt 332 :=
  ⟨317, 347, prime_317, prime_347, by norm_num⟩
private theorem exists_333 : DefinedAt 333 :=
  ⟨317, 349, prime_317, prime_349, by norm_num⟩
private theorem exists_334 : DefinedAt 334 :=
  ⟨331, 337, prime_331, prime_337, by norm_num⟩
private theorem exists_335 : DefinedAt 335 :=
  ⟨317, 353, prime_317, prime_353, by norm_num⟩
private theorem exists_336 : DefinedAt 336 :=
  ⟨313, 359, prime_313, prime_359, by norm_num⟩
private theorem exists_337 : DefinedAt 337 :=
  ⟨337, 337, prime_337, prime_337, by norm_num⟩
private theorem exists_338 : DefinedAt 338 :=
  ⟨317, 359, prime_317, prime_359, by norm_num⟩
private theorem exists_339 : DefinedAt 339 :=
  ⟨331, 347, prime_331, prime_347, by norm_num⟩
private theorem exists_340 : DefinedAt 340 :=
  ⟨331, 349, prime_331, prime_349, by norm_num⟩
private theorem exists_341 : DefinedAt 341 :=
  ⟨293, 389, prime_293, prime_389, by norm_num⟩
private theorem exists_342 : DefinedAt 342 :=
  ⟨337, 347, prime_337, prime_347, by norm_num⟩
private theorem exists_343 : DefinedAt 343 :=
  ⟨337, 349, prime_337, prime_349, by norm_num⟩
private theorem exists_344 : DefinedAt 344 :=
  ⟨269, 419, prime_269, prime_419, by norm_num⟩
private theorem exists_345 : DefinedAt 345 :=
  ⟨337, 353, prime_337, prime_353, by norm_num⟩
private theorem exists_346 : DefinedAt 346 :=
  ⟨313, 379, prime_313, prime_379, by norm_num⟩
private theorem exists_347 : DefinedAt 347 :=
  ⟨347, 347, prime_347, prime_347, by norm_num⟩
private theorem exists_348 : DefinedAt 348 :=
  ⟨347, 349, prime_347, prime_349, by norm_num⟩
private theorem exists_349 : DefinedAt 349 :=
  ⟨349, 349, prime_349, prime_349, by norm_num⟩
private theorem exists_350 : DefinedAt 350 :=
  ⟨347, 353, prime_347, prime_353, by norm_num⟩
private theorem exists_351 : DefinedAt 351 :=
  ⟨349, 353, prime_349, prime_353, by norm_num⟩
private theorem exists_352 : DefinedAt 352 :=
  ⟨337, 367, prime_337, prime_367, by norm_num⟩
private theorem exists_353 : DefinedAt 353 :=
  ⟨353, 353, prime_353, prime_353, by norm_num⟩
private theorem exists_354 : DefinedAt 354 :=
  ⟨349, 359, prime_349, prime_359, by norm_num⟩
private theorem exists_355 : DefinedAt 355 :=
  ⟨337, 373, prime_337, prime_373, by norm_num⟩
private theorem exists_356 : DefinedAt 356 :=
  ⟨353, 359, prime_353, prime_359, by norm_num⟩
private theorem exists_357 : DefinedAt 357 :=
  ⟨347, 367, prime_347, prime_367, by norm_num⟩
private theorem exists_358 : DefinedAt 358 :=
  ⟨349, 367, prime_349, prime_367, by norm_num⟩
private theorem exists_359 : DefinedAt 359 :=
  ⟨359, 359, prime_359, prime_359, by norm_num⟩
private theorem exists_360 : DefinedAt 360 :=
  ⟨353, 367, prime_353, prime_367, by norm_num⟩
private theorem exists_361 : DefinedAt 361 :=
  ⟨349, 373, prime_349, prime_373, by norm_num⟩
private theorem exists_362 : DefinedAt 362 :=
  ⟨293, 431, prime_293, prime_431, by norm_num⟩
private theorem exists_363 : DefinedAt 363 :=
  ⟨359, 367, prime_359, prime_367, by norm_num⟩
private theorem exists_364 : DefinedAt 364 :=
  ⟨349, 379, prime_349, prime_379, by norm_num⟩
private theorem exists_365 : DefinedAt 365 :=
  ⟨347, 383, prime_347, prime_383, by norm_num⟩
private theorem exists_366 : DefinedAt 366 :=
  ⟨359, 373, prime_359, prime_373, by norm_num⟩
private theorem exists_367 : DefinedAt 367 :=
  ⟨367, 367, prime_367, prime_367, by norm_num⟩
private theorem exists_368 : DefinedAt 368 :=
  ⟨353, 383, prime_353, prime_383, by norm_num⟩
private theorem exists_369 : DefinedAt 369 :=
  ⟨359, 379, prime_359, prime_379, by norm_num⟩
private theorem exists_370 : DefinedAt 370 :=
  ⟨367, 373, prime_367, prime_373, by norm_num⟩
private theorem exists_371 : DefinedAt 371 :=
  ⟨359, 383, prime_359, prime_383, by norm_num⟩
private theorem exists_372 : DefinedAt 372 :=
  ⟨347, 397, prime_347, prime_397, by norm_num⟩
private theorem exists_373 : DefinedAt 373 :=
  ⟨373, 373, prime_373, prime_373, by norm_num⟩
private theorem exists_374 : DefinedAt 374 :=
  ⟨359, 389, prime_359, prime_389, by norm_num⟩
private theorem exists_375 : DefinedAt 375 :=
  ⟨367, 383, prime_367, prime_383, by norm_num⟩
private theorem exists_376 : DefinedAt 376 :=
  ⟨373, 379, prime_373, prime_379, by norm_num⟩
private theorem exists_377 : DefinedAt 377 :=
  ⟨353, 401, prime_353, prime_401, by norm_num⟩
private theorem exists_378 : DefinedAt 378 :=
  ⟨373, 383, prime_373, prime_383, by norm_num⟩
private theorem exists_379 : DefinedAt 379 :=
  ⟨379, 379, prime_379, prime_379, by norm_num⟩
private theorem exists_380 : DefinedAt 380 :=
  ⟨359, 401, prime_359, prime_401, by norm_num⟩
private theorem exists_381 : DefinedAt 381 :=
  ⟨379, 383, prime_379, prime_383, by norm_num⟩
private theorem exists_382 : DefinedAt 382 :=
  ⟨367, 397, prime_367, prime_397, by norm_num⟩
private theorem exists_383 : DefinedAt 383 :=
  ⟨383, 383, prime_383, prime_383, by norm_num⟩
private theorem exists_384 : DefinedAt 384 :=
  ⟨379, 389, prime_379, prime_389, by norm_num⟩
private theorem exists_385 : DefinedAt 385 :=
  ⟨373, 397, prime_373, prime_397, by norm_num⟩
private theorem exists_386 : DefinedAt 386 :=
  ⟨383, 389, prime_383, prime_389, by norm_num⟩
private theorem exists_387 : DefinedAt 387 :=
  ⟨373, 401, prime_373, prime_401, by norm_num⟩
private theorem exists_388 : DefinedAt 388 :=
  ⟨379, 397, prime_379, prime_397, by norm_num⟩
private theorem exists_389 : DefinedAt 389 :=
  ⟨389, 389, prime_389, prime_389, by norm_num⟩
private theorem exists_390 : DefinedAt 390 :=
  ⟨383, 397, prime_383, prime_397, by norm_num⟩
private theorem exists_391 : DefinedAt 391 :=
  ⟨373, 409, prime_373, prime_409, by norm_num⟩
private theorem exists_392 : DefinedAt 392 :=
  ⟨383, 401, prime_383, prime_401, by norm_num⟩
private theorem exists_393 : DefinedAt 393 :=
  ⟨389, 397, prime_389, prime_397, by norm_num⟩
private theorem exists_394 : DefinedAt 394 :=
  ⟨379, 409, prime_379, prime_409, by norm_num⟩
private theorem exists_395 : DefinedAt 395 :=
  ⟨389, 401, prime_389, prime_401, by norm_num⟩
private theorem exists_396 : DefinedAt 396 :=
  ⟨383, 409, prime_383, prime_409, by norm_num⟩
private theorem exists_397 : DefinedAt 397 :=
  ⟨397, 397, prime_397, prime_397, by norm_num⟩
private theorem exists_398 : DefinedAt 398 :=
  ⟨353, 443, prime_353, prime_443, by norm_num⟩
private theorem exists_399 : DefinedAt 399 :=
  ⟨397, 401, prime_397, prime_401, by norm_num⟩
private theorem exists_400 : DefinedAt 400 :=
  ⟨379, 421, prime_379, prime_421, by norm_num⟩
private theorem exists_401 : DefinedAt 401 :=
  ⟨401, 401, prime_401, prime_401, by norm_num⟩
private theorem exists_402 : DefinedAt 402 :=
  ⟨383, 421, prime_383, prime_421, by norm_num⟩
private theorem exists_403 : DefinedAt 403 :=
  ⟨397, 409, prime_397, prime_409, by norm_num⟩
private theorem exists_404 : DefinedAt 404 :=
  ⟨389, 419, prime_389, prime_419, by norm_num⟩
private theorem exists_405 : DefinedAt 405 :=
  ⟨401, 409, prime_401, prime_409, by norm_num⟩
private theorem exists_406 : DefinedAt 406 :=
  ⟨379, 433, prime_379, prime_433, by norm_num⟩
private theorem exists_407 : DefinedAt 407 :=
  ⟨383, 431, prime_383, prime_431, by norm_num⟩
private theorem exists_408 : DefinedAt 408 :=
  ⟨397, 419, prime_397, prime_419, by norm_num⟩
private theorem exists_409 : DefinedAt 409 :=
  ⟨409, 409, prime_409, prime_409, by norm_num⟩
private theorem exists_410 : DefinedAt 410 :=
  ⟨401, 419, prime_401, prime_419, by norm_num⟩
private theorem exists_411 : DefinedAt 411 :=
  ⟨401, 421, prime_401, prime_421, by norm_num⟩
private theorem exists_412 : DefinedAt 412 :=
  ⟨367, 457, prime_367, prime_457, by norm_num⟩
private theorem exists_413 : DefinedAt 413 :=
  ⟨383, 443, prime_383, prime_443, by norm_num⟩
private theorem exists_414 : DefinedAt 414 :=
  ⟨409, 419, prime_409, prime_419, by norm_num⟩
private theorem exists_415 : DefinedAt 415 :=
  ⟨409, 421, prime_409, prime_421, by norm_num⟩
private theorem exists_416 : DefinedAt 416 :=
  ⟨401, 431, prime_401, prime_431, by norm_num⟩
private theorem exists_417 : DefinedAt 417 :=
  ⟨401, 433, prime_401, prime_433, by norm_num⟩
private theorem exists_418 : DefinedAt 418 :=
  ⟨397, 439, prime_397, prime_439, by norm_num⟩
private theorem exists_419 : DefinedAt 419 :=
  ⟨419, 419, prime_419, prime_419, by norm_num⟩
private theorem exists_420 : DefinedAt 420 :=
  ⟨419, 421, prime_419, prime_421, by norm_num⟩
private theorem exists_421 : DefinedAt 421 :=
  ⟨421, 421, prime_421, prime_421, by norm_num⟩
private theorem exists_422 : DefinedAt 422 :=
  ⟨401, 443, prime_401, prime_443, by norm_num⟩
private theorem exists_423 : DefinedAt 423 :=
  ⟨397, 449, prime_397, prime_449, by norm_num⟩
private theorem exists_424 : DefinedAt 424 :=
  ⟨409, 439, prime_409, prime_439, by norm_num⟩
private theorem exists_425 : DefinedAt 425 :=
  ⟨419, 431, prime_419, prime_431, by norm_num⟩
private theorem exists_426 : DefinedAt 426 :=
  ⟨421, 431, prime_421, prime_431, by norm_num⟩
private theorem exists_427 : DefinedAt 427 :=
  ⟨421, 433, prime_421, prime_433, by norm_num⟩
private theorem exists_428 : DefinedAt 428 :=
  ⟨389, 467, prime_389, prime_467, by norm_num⟩
private theorem exists_429 : DefinedAt 429 :=
  ⟨419, 439, prime_419, prime_439, by norm_num⟩
private theorem exists_430 : DefinedAt 430 :=
  ⟨421, 439, prime_421, prime_439, by norm_num⟩
private theorem exists_431 : DefinedAt 431 :=
  ⟨431, 431, prime_431, prime_431, by norm_num⟩
private theorem exists_432 : DefinedAt 432 :=
  ⟨431, 433, prime_431, prime_433, by norm_num⟩
private theorem exists_433 : DefinedAt 433 :=
  ⟨433, 433, prime_433, prime_433, by norm_num⟩
private theorem exists_434 : DefinedAt 434 :=
  ⟨419, 449, prime_419, prime_449, by norm_num⟩
private theorem exists_435 : DefinedAt 435 :=
  ⟨431, 439, prime_431, prime_439, by norm_num⟩
private theorem exists_436 : DefinedAt 436 :=
  ⟨433, 439, prime_433, prime_439, by norm_num⟩
private theorem exists_437 : DefinedAt 437 :=
  ⟨431, 443, prime_431, prime_443, by norm_num⟩
private theorem exists_438 : DefinedAt 438 :=
  ⟨433, 443, prime_433, prime_443, by norm_num⟩
private theorem exists_439 : DefinedAt 439 :=
  ⟨439, 439, prime_439, prime_439, by norm_num⟩
private theorem exists_440 : DefinedAt 440 :=
  ⟨431, 449, prime_431, prime_449, by norm_num⟩
private theorem exists_441 : DefinedAt 441 :=
  ⟨439, 443, prime_439, prime_443, by norm_num⟩
private theorem exists_442 : DefinedAt 442 :=
  ⟨421, 463, prime_421, prime_463, by norm_num⟩
private theorem exists_443 : DefinedAt 443 :=
  ⟨443, 443, prime_443, prime_443, by norm_num⟩
private theorem exists_444 : DefinedAt 444 :=
  ⟨439, 449, prime_439, prime_449, by norm_num⟩
private theorem exists_445 : DefinedAt 445 :=
  ⟨433, 457, prime_433, prime_457, by norm_num⟩
private theorem exists_446 : DefinedAt 446 :=
  ⟨443, 449, prime_443, prime_449, by norm_num⟩
private theorem exists_447 : DefinedAt 447 :=
  ⟨433, 461, prime_433, prime_461, by norm_num⟩
private theorem exists_448 : DefinedAt 448 :=
  ⟨439, 457, prime_439, prime_457, by norm_num⟩
private theorem exists_449 : DefinedAt 449 :=
  ⟨449, 449, prime_449, prime_449, by norm_num⟩
private theorem exists_450 : DefinedAt 450 :=
  ⟨443, 457, prime_443, prime_457, by norm_num⟩
private theorem exists_451 : DefinedAt 451 :=
  ⟨439, 463, prime_439, prime_463, by norm_num⟩
private theorem exists_452 : DefinedAt 452 :=
  ⟨443, 461, prime_443, prime_461, by norm_num⟩
private theorem exists_453 : DefinedAt 453 :=
  ⟨449, 457, prime_449, prime_457, by norm_num⟩
private theorem exists_454 : DefinedAt 454 :=
  ⟨421, 487, prime_421, prime_487, by norm_num⟩
private theorem exists_455 : DefinedAt 455 :=
  ⟨449, 461, prime_449, prime_461, by norm_num⟩
private theorem exists_456 : DefinedAt 456 :=
  ⟨449, 463, prime_449, prime_463, by norm_num⟩
private theorem exists_457 : DefinedAt 457 :=
  ⟨457, 457, prime_457, prime_457, by norm_num⟩
private theorem exists_458 : DefinedAt 458 :=
  ⟨449, 467, prime_449, prime_467, by norm_num⟩
private theorem exists_459 : DefinedAt 459 :=
  ⟨457, 461, prime_457, prime_461, by norm_num⟩
private theorem exists_460 : DefinedAt 460 :=
  ⟨457, 463, prime_457, prime_463, by norm_num⟩
private theorem exists_461 : DefinedAt 461 :=
  ⟨461, 461, prime_461, prime_461, by norm_num⟩
private theorem exists_462 : DefinedAt 462 :=
  ⟨461, 463, prime_461, prime_463, by norm_num⟩
private theorem exists_463 : DefinedAt 463 :=
  ⟨463, 463, prime_463, prime_463, by norm_num⟩
private theorem exists_464 : DefinedAt 464 :=
  ⟨461, 467, prime_461, prime_467, by norm_num⟩
private theorem exists_465 : DefinedAt 465 :=
  ⟨463, 467, prime_463, prime_467, by norm_num⟩
private theorem exists_466 : DefinedAt 466 :=
  ⟨433, 499, prime_433, prime_499, by norm_num⟩
private theorem exists_467 : DefinedAt 467 :=
  ⟨467, 467, prime_467, prime_467, by norm_num⟩
private theorem exists_468 : DefinedAt 468 :=
  ⟨457, 479, prime_457, prime_479, by norm_num⟩
private theorem exists_469 : DefinedAt 469 :=
  ⟨439, 499, prime_439, prime_499, by norm_num⟩
private theorem exists_470 : DefinedAt 470 :=
  ⟨461, 479, prime_461, prime_479, by norm_num⟩
private theorem exists_471 : DefinedAt 471 :=
  ⟨463, 479, prime_463, prime_479, by norm_num⟩
private theorem exists_472 : DefinedAt 472 :=
  ⟨457, 487, prime_457, prime_487, by norm_num⟩
private theorem exists_473 : DefinedAt 473 :=
  ⟨467, 479, prime_467, prime_479, by norm_num⟩
private theorem exists_474 : DefinedAt 474 :=
  ⟨461, 487, prime_461, prime_487, by norm_num⟩
private theorem exists_475 : DefinedAt 475 :=
  ⟨463, 487, prime_463, prime_487, by norm_num⟩
private theorem exists_476 : DefinedAt 476 :=
  ⟨461, 491, prime_461, prime_491, by norm_num⟩
private theorem exists_477 : DefinedAt 477 :=
  ⟨467, 487, prime_467, prime_487, by norm_num⟩
private theorem exists_478 : DefinedAt 478 :=
  ⟨457, 499, prime_457, prime_499, by norm_num⟩
private theorem exists_479 : DefinedAt 479 :=
  ⟨479, 479, prime_479, prime_479, by norm_num⟩
private theorem exists_480 : DefinedAt 480 :=
  ⟨461, 499, prime_461, prime_499, by norm_num⟩
private theorem exists_481 : DefinedAt 481 :=
  ⟨463, 499, prime_463, prime_499, by norm_num⟩
private theorem exists_482 : DefinedAt 482 :=
  ⟨461, 503, prime_461, prime_503, by norm_num⟩
private theorem exists_483 : DefinedAt 483 :=
  ⟨479, 487, prime_479, prime_487, by norm_num⟩
private theorem exists_484 : DefinedAt 484 :=
  ⟨421, 547, prime_421, prime_547, by norm_num⟩
private theorem exists_485 : DefinedAt 485 :=
  ⟨479, 491, prime_479, prime_491, by norm_num⟩
private theorem exists_486 : DefinedAt 486 :=
  ⟨463, 509, prime_463, prime_509, by norm_num⟩
private theorem exists_487 : DefinedAt 487 :=
  ⟨487, 487, prime_487, prime_487, by norm_num⟩
private theorem exists_488 : DefinedAt 488 :=
  ⟨467, 509, prime_467, prime_509, by norm_num⟩
private theorem exists_489 : DefinedAt 489 :=
  ⟨487, 491, prime_487, prime_491, by norm_num⟩
private theorem exists_490 : DefinedAt 490 :=
  ⟨457, 523, prime_457, prime_523, by norm_num⟩
private theorem exists_491 : DefinedAt 491 :=
  ⟨491, 491, prime_491, prime_491, by norm_num⟩
private theorem exists_492 : DefinedAt 492 :=
  ⟨463, 521, prime_463, prime_521, by norm_num⟩
private theorem exists_493 : DefinedAt 493 :=
  ⟨487, 499, prime_487, prime_499, by norm_num⟩
private theorem exists_494 : DefinedAt 494 :=
  ⟨479, 509, prime_479, prime_509, by norm_num⟩
private theorem exists_495 : DefinedAt 495 :=
  ⟨491, 499, prime_491, prime_499, by norm_num⟩
private theorem exists_496 : DefinedAt 496 :=
  ⟨421, 571, prime_421, prime_571, by norm_num⟩
private theorem exists_497 : DefinedAt 497 :=
  ⟨491, 503, prime_491, prime_503, by norm_num⟩
private theorem exists_498 : DefinedAt 498 :=
  ⟨487, 509, prime_487, prime_509, by norm_num⟩
private theorem exists_499 : DefinedAt 499 :=
  ⟨499, 499, prime_499, prime_499, by norm_num⟩
private theorem exists_500 : DefinedAt 500 :=
  ⟨491, 509, prime_491, prime_509, by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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
    DefinedAt n := by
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

/-- DefinedAt n holds for every n in (300, 500]. -/
def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 500 → 2 ≤ n → DefinedAt n

/-- DefinedAt n holds for every n > 500. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → 2 ≤ n → DefinedAt n

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range hn hN

theorem main : H1 → H2 → OMA.R_oeis_a317595_R1.H2 := by
  intro h1 h2 n hn hn2
  rcases le_or_gt n 500 with hN | hN
  · exact h1 n hn hN hn2
  · exact h2 n hN hn2

end OMA.R_oeis_a317595_R1_H2_R1
