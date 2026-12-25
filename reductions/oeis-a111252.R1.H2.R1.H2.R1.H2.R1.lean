import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1.H2.R1 at k = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1

private theorem exists_351 (hm : 351 % 3 = 2) (hp : (2 * 351 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 351 ^ 2 < p ∧ p < (351 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_352 (hm : 352 % 3 = 2) (hp : (2 * 352 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 352 ^ 2 < p ∧ p < (352 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_353 (hm : 353 % 3 = 2) (hp : (2 * 353 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 353 ^ 2 < p ∧ p < (353 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_354 (hm : 354 % 3 = 2) (hp : (2 * 354 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 354 ^ 2 < p ∧ p < (354 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_355 (hm : 355 % 3 = 2) (hp : (2 * 355 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 355 ^ 2 < p ∧ p < (355 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_356 (hm : 356 % 3 = 2) (hp : (2 * 356 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 356 ^ 2 < p ∧ p < (356 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_357 (hm : 357 % 3 = 2) (hp : (2 * 357 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 357 ^ 2 < p ∧ p < (357 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_358 (hm : 358 % 3 = 2) (hp : (2 * 358 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 358 ^ 2 < p ∧ p < (358 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_359 (hm : 359 % 3 = 2) (hp : (2 * 359 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 359 ^ 2 < p ∧ p < (359 + 1) ^ 2 :=
  ⟨128903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hm : 360 % 3 = 2) (hp : (2 * 360 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 360 ^ 2 < p ∧ p < (360 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_361 (hm : 361 % 3 = 2) (hp : (2 * 361 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 361 ^ 2 < p ∧ p < (361 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_362 (hm : 362 % 3 = 2) (hp : (2 * 362 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 362 ^ 2 < p ∧ p < (362 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_363 (hm : 363 % 3 = 2) (hp : (2 * 363 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 363 ^ 2 < p ∧ p < (363 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_364 (hm : 364 % 3 = 2) (hp : (2 * 364 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 364 ^ 2 < p ∧ p < (364 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_365 (hm : 365 % 3 = 2) (hp : (2 * 365 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 365 ^ 2 < p ∧ p < (365 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_366 (hm : 366 % 3 = 2) (hp : (2 * 366 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 366 ^ 2 < p ∧ p < (366 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_367 (hm : 367 % 3 = 2) (hp : (2 * 367 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 367 ^ 2 < p ∧ p < (367 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_368 (hm : 368 % 3 = 2) (hp : (2 * 368 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 368 ^ 2 < p ∧ p < (368 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_369 (hm : 369 % 3 = 2) (hp : (2 * 369 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 369 ^ 2 < p ∧ p < (369 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_370 (hm : 370 % 3 = 2) (hp : (2 * 370 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 370 ^ 2 < p ∧ p < (370 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_371 (hm : 371 % 3 = 2) (hp : (2 * 371 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 371 ^ 2 < p ∧ p < (371 + 1) ^ 2 :=
  ⟨137653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hm : 372 % 3 = 2) (hp : (2 * 372 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 372 ^ 2 < p ∧ p < (372 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_373 (hm : 373 % 3 = 2) (hp : (2 * 373 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 373 ^ 2 < p ∧ p < (373 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_374 (hm : 374 % 3 = 2) (hp : (2 * 374 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 374 ^ 2 < p ∧ p < (374 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_375 (hm : 375 % 3 = 2) (hp : (2 * 375 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 375 ^ 2 < p ∧ p < (375 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_376 (hm : 376 % 3 = 2) (hp : (2 * 376 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 376 ^ 2 < p ∧ p < (376 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_377 (hm : 377 % 3 = 2) (hp : (2 * 377 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 377 ^ 2 < p ∧ p < (377 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_378 (hm : 378 % 3 = 2) (hp : (2 * 378 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 378 ^ 2 < p ∧ p < (378 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_379 (hm : 379 % 3 = 2) (hp : (2 * 379 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 379 ^ 2 < p ∧ p < (379 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_380 (hm : 380 % 3 = 2) (hp : (2 * 380 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 380 ^ 2 < p ∧ p < (380 + 1) ^ 2 :=
  ⟨144407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hm : 381 % 3 = 2) (hp : (2 * 381 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 381 ^ 2 < p ∧ p < (381 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_382 (hm : 382 % 3 = 2) (hp : (2 * 382 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 382 ^ 2 < p ∧ p < (382 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_383 (hm : 383 % 3 = 2) (hp : (2 * 383 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 383 ^ 2 < p ∧ p < (383 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_384 (hm : 384 % 3 = 2) (hp : (2 * 384 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 384 ^ 2 < p ∧ p < (384 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_385 (hm : 385 % 3 = 2) (hp : (2 * 385 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 385 ^ 2 < p ∧ p < (385 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_386 (hm : 386 % 3 = 2) (hp : (2 * 386 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 386 ^ 2 < p ∧ p < (386 + 1) ^ 2 :=
  ⟨148997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hm : 387 % 3 = 2) (hp : (2 * 387 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 387 ^ 2 < p ∧ p < (387 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_388 (hm : 388 % 3 = 2) (hp : (2 * 388 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 388 ^ 2 < p ∧ p < (388 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_389 (hm : 389 % 3 = 2) (hp : (2 * 389 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 389 ^ 2 < p ∧ p < (389 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_390 (hm : 390 % 3 = 2) (hp : (2 * 390 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 390 ^ 2 < p ∧ p < (390 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_391 (hm : 391 % 3 = 2) (hp : (2 * 391 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 391 ^ 2 < p ∧ p < (391 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_392 (hm : 392 % 3 = 2) (hp : (2 * 392 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 392 ^ 2 < p ∧ p < (392 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_393 (hm : 393 % 3 = 2) (hp : (2 * 393 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 393 ^ 2 < p ∧ p < (393 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_394 (hm : 394 % 3 = 2) (hp : (2 * 394 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 394 ^ 2 < p ∧ p < (394 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_395 (hm : 395 % 3 = 2) (hp : (2 * 395 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 395 ^ 2 < p ∧ p < (395 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_396 (hm : 396 % 3 = 2) (hp : (2 * 396 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 396 ^ 2 < p ∧ p < (396 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_397 (hm : 397 % 3 = 2) (hp : (2 * 397 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 397 ^ 2 < p ∧ p < (397 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_398 (hm : 398 % 3 = 2) (hp : (2 * 398 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 398 ^ 2 < p ∧ p < (398 + 1) ^ 2 :=
  ⟨158407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hm : 399 % 3 = 2) (hp : (2 * 399 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 399 ^ 2 < p ∧ p < (399 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_400 (hm : 400 % 3 = 2) (hp : (2 * 400 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 400 ^ 2 < p ∧ p < (400 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_401 (hm : 401 % 3 = 2) (hp : (2 * 401 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 401 ^ 2 < p ∧ p < (401 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_402 (hm : 402 % 3 = 2) (hp : (2 * 402 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 402 ^ 2 < p ∧ p < (402 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_403 (hm : 403 % 3 = 2) (hp : (2 * 403 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 403 ^ 2 < p ∧ p < (403 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_404 (hm : 404 % 3 = 2) (hp : (2 * 404 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 404 ^ 2 < p ∧ p < (404 + 1) ^ 2 :=
  ⟨163223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hm : 405 % 3 = 2) (hp : (2 * 405 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 405 ^ 2 < p ∧ p < (405 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_406 (hm : 406 % 3 = 2) (hp : (2 * 406 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 406 ^ 2 < p ∧ p < (406 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_407 (hm : 407 % 3 = 2) (hp : (2 * 407 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 407 ^ 2 < p ∧ p < (407 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_408 (hm : 408 % 3 = 2) (hp : (2 * 408 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 408 ^ 2 < p ∧ p < (408 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_409 (hm : 409 % 3 = 2) (hp : (2 * 409 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 409 ^ 2 < p ∧ p < (409 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_410 (hm : 410 % 3 = 2) (hp : (2 * 410 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 410 ^ 2 < p ∧ p < (410 + 1) ^ 2 :=
  ⟨168109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hm : 411 % 3 = 2) (hp : (2 * 411 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 411 ^ 2 < p ∧ p < (411 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_412 (hm : 412 % 3 = 2) (hp : (2 * 412 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 412 ^ 2 < p ∧ p < (412 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_413 (hm : 413 % 3 = 2) (hp : (2 * 413 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 413 ^ 2 < p ∧ p < (413 + 1) ^ 2 :=
  ⟨170579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hm : 414 % 3 = 2) (hp : (2 * 414 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 414 ^ 2 < p ∧ p < (414 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_415 (hm : 415 % 3 = 2) (hp : (2 * 415 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 415 ^ 2 < p ∧ p < (415 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_416 (hm : 416 % 3 = 2) (hp : (2 * 416 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 416 ^ 2 < p ∧ p < (416 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_417 (hm : 417 % 3 = 2) (hp : (2 * 417 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 417 ^ 2 < p ∧ p < (417 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_418 (hm : 418 % 3 = 2) (hp : (2 * 418 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 418 ^ 2 < p ∧ p < (418 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_419 (hm : 419 % 3 = 2) (hp : (2 * 419 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 419 ^ 2 < p ∧ p < (419 + 1) ^ 2 :=
  ⟨175573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hm : 420 % 3 = 2) (hp : (2 * 420 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 420 ^ 2 < p ∧ p < (420 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_421 (hm : 421 % 3 = 2) (hp : (2 * 421 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 421 ^ 2 < p ∧ p < (421 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_422 (hm : 422 % 3 = 2) (hp : (2 * 422 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 422 ^ 2 < p ∧ p < (422 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_423 (hm : 423 % 3 = 2) (hp : (2 * 423 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 423 ^ 2 < p ∧ p < (423 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_424 (hm : 424 % 3 = 2) (hp : (2 * 424 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 424 ^ 2 < p ∧ p < (424 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_425 (hm : 425 % 3 = 2) (hp : (2 * 425 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 425 ^ 2 < p ∧ p < (425 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_426 (hm : 426 % 3 = 2) (hp : (2 * 426 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 426 ^ 2 < p ∧ p < (426 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_427 (hm : 427 % 3 = 2) (hp : (2 * 427 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 427 ^ 2 < p ∧ p < (427 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_428 (hm : 428 % 3 = 2) (hp : (2 * 428 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 428 ^ 2 < p ∧ p < (428 + 1) ^ 2 :=
  ⟨183191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hm : 429 % 3 = 2) (hp : (2 * 429 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 429 ^ 2 < p ∧ p < (429 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_430 (hm : 430 % 3 = 2) (hp : (2 * 430 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 430 ^ 2 < p ∧ p < (430 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_431 (hm : 431 % 3 = 2) (hp : (2 * 431 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 431 ^ 2 < p ∧ p < (431 + 1) ^ 2 :=
  ⟨185767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hm : 432 % 3 = 2) (hp : (2 * 432 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 432 ^ 2 < p ∧ p < (432 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_433 (hm : 433 % 3 = 2) (hp : (2 * 433 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 433 ^ 2 < p ∧ p < (433 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_434 (hm : 434 % 3 = 2) (hp : (2 * 434 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 434 ^ 2 < p ∧ p < (434 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_435 (hm : 435 % 3 = 2) (hp : (2 * 435 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 435 ^ 2 < p ∧ p < (435 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_436 (hm : 436 % 3 = 2) (hp : (2 * 436 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 436 ^ 2 < p ∧ p < (436 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_437 (hm : 437 % 3 = 2) (hp : (2 * 437 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 437 ^ 2 < p ∧ p < (437 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_438 (hm : 438 % 3 = 2) (hp : (2 * 438 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 438 ^ 2 < p ∧ p < (438 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_439 (hm : 439 % 3 = 2) (hp : (2 * 439 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 439 ^ 2 < p ∧ p < (439 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_440 (hm : 440 % 3 = 2) (hp : (2 * 440 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 440 ^ 2 < p ∧ p < (440 + 1) ^ 2 :=
  ⟨193601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hm : 441 % 3 = 2) (hp : (2 * 441 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 441 ^ 2 < p ∧ p < (441 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_442 (hm : 442 % 3 = 2) (hp : (2 * 442 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 442 ^ 2 < p ∧ p < (442 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_443 (hm : 443 % 3 = 2) (hp : (2 * 443 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 443 ^ 2 < p ∧ p < (443 + 1) ^ 2 :=
  ⟨196271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hm : 444 % 3 = 2) (hp : (2 * 444 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 444 ^ 2 < p ∧ p < (444 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_445 (hm : 445 % 3 = 2) (hp : (2 * 445 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 445 ^ 2 < p ∧ p < (445 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_446 (hm : 446 % 3 = 2) (hp : (2 * 446 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 446 ^ 2 < p ∧ p < (446 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_447 (hm : 447 % 3 = 2) (hp : (2 * 447 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 447 ^ 2 < p ∧ p < (447 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_448 (hm : 448 % 3 = 2) (hp : (2 * 448 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 448 ^ 2 < p ∧ p < (448 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_449 (hm : 449 % 3 = 2) (hp : (2 * 449 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 449 ^ 2 < p ∧ p < (449 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_450 (hm : 450 % 3 = 2) (hp : (2 * 450 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 450 ^ 2 < p ∧ p < (450 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_451 (hm : 451 % 3 = 2) (hp : (2 * 451 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 451 ^ 2 < p ∧ p < (451 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_452 (hm : 452 % 3 = 2) (hp : (2 * 452 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 452 ^ 2 < p ∧ p < (452 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_453 (hm : 453 % 3 = 2) (hp : (2 * 453 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 453 ^ 2 < p ∧ p < (453 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_454 (hm : 454 % 3 = 2) (hp : (2 * 454 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 454 ^ 2 < p ∧ p < (454 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_455 (hm : 455 % 3 = 2) (hp : (2 * 455 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 455 ^ 2 < p ∧ p < (455 + 1) ^ 2 :=
  ⟨207029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (hm : 456 % 3 = 2) (hp : (2 * 456 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 456 ^ 2 < p ∧ p < (456 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_457 (hm : 457 % 3 = 2) (hp : (2 * 457 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 457 ^ 2 < p ∧ p < (457 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_458 (hm : 458 % 3 = 2) (hp : (2 * 458 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 458 ^ 2 < p ∧ p < (458 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_459 (hm : 459 % 3 = 2) (hp : (2 * 459 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 459 ^ 2 < p ∧ p < (459 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_460 (hm : 460 % 3 = 2) (hp : (2 * 460 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 460 ^ 2 < p ∧ p < (460 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_461 (hm : 461 % 3 = 2) (hp : (2 * 461 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 461 ^ 2 < p ∧ p < (461 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_462 (hm : 462 % 3 = 2) (hp : (2 * 462 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 462 ^ 2 < p ∧ p < (462 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_463 (hm : 463 % 3 = 2) (hp : (2 * 463 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 463 ^ 2 < p ∧ p < (463 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_464 (hm : 464 % 3 = 2) (hp : (2 * 464 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 464 ^ 2 < p ∧ p < (464 + 1) ^ 2 :=
  ⟨215297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (hm : 465 % 3 = 2) (hp : (2 * 465 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 465 ^ 2 < p ∧ p < (465 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_466 (hm : 466 % 3 = 2) (hp : (2 * 466 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 466 ^ 2 < p ∧ p < (466 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_467 (hm : 467 % 3 = 2) (hp : (2 * 467 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 467 ^ 2 < p ∧ p < (467 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_468 (hm : 468 % 3 = 2) (hp : (2 * 468 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 468 ^ 2 < p ∧ p < (468 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_469 (hm : 469 % 3 = 2) (hp : (2 * 469 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 469 ^ 2 < p ∧ p < (469 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_470 (hm : 470 % 3 = 2) (hp : (2 * 470 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 470 ^ 2 < p ∧ p < (470 + 1) ^ 2 :=
  ⟨220901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hm : 471 % 3 = 2) (hp : (2 * 471 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 471 ^ 2 < p ∧ p < (471 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_472 (hm : 472 % 3 = 2) (hp : (2 * 472 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 472 ^ 2 < p ∧ p < (472 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_473 (hm : 473 % 3 = 2) (hp : (2 * 473 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 473 ^ 2 < p ∧ p < (473 + 1) ^ 2 :=
  ⟨223747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hm : 474 % 3 = 2) (hp : (2 * 474 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 474 ^ 2 < p ∧ p < (474 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_475 (hm : 475 % 3 = 2) (hp : (2 * 475 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 475 ^ 2 < p ∧ p < (475 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_476 (hm : 476 % 3 = 2) (hp : (2 * 476 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 476 ^ 2 < p ∧ p < (476 + 1) ^ 2 :=
  ⟨226601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hm : 477 % 3 = 2) (hp : (2 * 477 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 477 ^ 2 < p ∧ p < (477 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_478 (hm : 478 % 3 = 2) (hp : (2 * 478 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 478 ^ 2 < p ∧ p < (478 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_479 (hm : 479 % 3 = 2) (hp : (2 * 479 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 479 ^ 2 < p ∧ p < (479 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_480 (hm : 480 % 3 = 2) (hp : (2 * 480 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 480 ^ 2 < p ∧ p < (480 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_481 (hm : 481 % 3 = 2) (hp : (2 * 481 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 481 ^ 2 < p ∧ p < (481 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_482 (hm : 482 % 3 = 2) (hp : (2 * 482 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 482 ^ 2 < p ∧ p < (482 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_483 (hm : 483 % 3 = 2) (hp : (2 * 483 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 483 ^ 2 < p ∧ p < (483 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_484 (hm : 484 % 3 = 2) (hp : (2 * 484 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 484 ^ 2 < p ∧ p < (484 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_485 (hm : 485 % 3 = 2) (hp : (2 * 485 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 485 ^ 2 < p ∧ p < (485 + 1) ^ 2 :=
  ⟨235231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hm : 486 % 3 = 2) (hp : (2 * 486 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 486 ^ 2 < p ∧ p < (486 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_487 (hm : 487 % 3 = 2) (hp : (2 * 487 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 487 ^ 2 < p ∧ p < (487 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_488 (hm : 488 % 3 = 2) (hp : (2 * 488 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 488 ^ 2 < p ∧ p < (488 + 1) ^ 2 :=
  ⟨238151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hm : 489 % 3 = 2) (hp : (2 * 489 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 489 ^ 2 < p ∧ p < (489 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_490 (hm : 490 % 3 = 2) (hp : (2 * 490 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 490 ^ 2 < p ∧ p < (490 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_491 (hm : 491 % 3 = 2) (hp : (2 * 491 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 491 ^ 2 < p ∧ p < (491 + 1) ^ 2 :=
  ⟨241093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hm : 492 % 3 = 2) (hp : (2 * 492 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 492 ^ 2 < p ∧ p < (492 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_493 (hm : 493 % 3 = 2) (hp : (2 * 493 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 493 ^ 2 < p ∧ p < (493 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_494 (hm : 494 % 3 = 2) (hp : (2 * 494 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 494 ^ 2 < p ∧ p < (494 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_495 (hm : 495 % 3 = 2) (hp : (2 * 495 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 495 ^ 2 < p ∧ p < (495 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_496 (hm : 496 % 3 = 2) (hp : (2 * 496 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 496 ^ 2 < p ∧ p < (496 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_497 (hm : 497 % 3 = 2) (hp : (2 * 497 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 497 ^ 2 < p ∧ p < (497 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_498 (hm : 498 % 3 = 2) (hp : (2 * 498 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 498 ^ 2 < p ∧ p < (498 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_499 (hm : 499 % 3 = 2) (hp : (2 * 499 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 499 ^ 2 < p ∧ p < (499 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_500 (hm : 500 % 3 = 2) (hp : (2 * 500 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 500 ^ 2 < p ∧ p < (500 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)

private theorem block_351_375 (k : ℕ) (hlo : 351 ≤ k) (hhi : k ≤ 375) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (k : ℕ) (hlo : 376 ≤ k) (hhi : k ≤ 400) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (k : ℕ) (hlo : 401 ≤ k) (hhi : k ≤ 425) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (k : ℕ) (hlo : 426 ≤ k) (hhi : k ≤ 450) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
private theorem block_451_475 (k : ℕ) (hlo : 451 ≤ k) (hhi : k ≤ 475) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (k : ℕ) (hlo : 476 ≤ k) (hhi : k ≤ 500) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1

private theorem of_range (k : ℕ) (hlo : 351 ≤ k) (hN : k ≤ 500) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 376 with h376 | h376
  · exact block_351_375 k hlo (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge k 401 with h401 | h401
  · exact block_376_400 k h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge k 426 with h426 | h426
  · exact block_401_425 k h401 (Nat.lt_succ_iff.mp h426) h0 h1
  rcases Nat.lt_or_ge k 451 with h451 | h451
  · exact block_426_450 k h426 (Nat.lt_succ_iff.mp h451) h0 h1
  rcases Nat.lt_or_ge k 476 with h476 | h476
  · exact block_451_475 k h451 (Nat.lt_succ_iff.mp h476) h0 h1
  exact block_476_500 k h476 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 350 < k → k ≤ 500 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 500 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 351 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 500
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1
