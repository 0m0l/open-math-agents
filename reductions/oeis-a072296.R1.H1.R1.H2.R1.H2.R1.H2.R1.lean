import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 360 < m ≤ 510 satisfies the leftover claim of oeis-a072296.R1.H1.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (210 < m ≤ 360).
  The leftover is every m > 510.
-/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_361 (hm : (361 % 6 = 2 ∨ 361 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 361 :=
  absurd hm (by decide)
private theorem exists_362 (hm : (362 % 6 = 2 ∨ 362 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 362 :=
  ⟨3, 359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hm : (363 % 6 = 2 ∨ 363 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 363 :=
  absurd hm (by decide)
private theorem exists_364 (hm : (364 % 6 = 2 ∨ 364 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 364 :=
  ⟨5, 359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hm : (365 % 6 = 2 ∨ 365 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 365 :=
  absurd hm (by decide)
private theorem exists_366 (hm : (366 % 6 = 2 ∨ 366 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 366 :=
  absurd hm (by decide)
private theorem exists_367 (hm : (367 % 6 = 2 ∨ 367 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 367 :=
  absurd hm (by decide)
private theorem exists_368 (hm : (368 % 6 = 2 ∨ 368 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 368 :=
  ⟨19, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (hm : (369 % 6 = 2 ∨ 369 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 369 :=
  absurd hm (by decide)
private theorem exists_370 (hm : (370 % 6 = 2 ∨ 370 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 370 :=
  ⟨3, 367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hm : (371 % 6 = 2 ∨ 371 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 371 :=
  absurd hm (by decide)
private theorem exists_372 (hm : (372 % 6 = 2 ∨ 372 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 372 :=
  absurd hm (by decide)
private theorem exists_373 (hm : (373 % 6 = 2 ∨ 373 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 373 :=
  absurd hm (by decide)
private theorem exists_374 (hm : (374 % 6 = 2 ∨ 374 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 374 :=
  ⟨7, 367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hm : (375 % 6 = 2 ∨ 375 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 375 :=
  absurd hm (by decide)
private theorem exists_376 (hm : (376 % 6 = 2 ∨ 376 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 376 :=
  ⟨3, 373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hm : (377 % 6 = 2 ∨ 377 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 377 :=
  absurd hm (by decide)
private theorem exists_378 (hm : (378 % 6 = 2 ∨ 378 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 378 :=
  absurd hm (by decide)
private theorem exists_379 (hm : (379 % 6 = 2 ∨ 379 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 379 :=
  absurd hm (by decide)
private theorem exists_380 (hm : (380 % 6 = 2 ∨ 380 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 380 :=
  ⟨7, 373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hm : (381 % 6 = 2 ∨ 381 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 381 :=
  absurd hm (by decide)
private theorem exists_382 (hm : (382 % 6 = 2 ∨ 382 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 382 :=
  ⟨3, 379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hm : (383 % 6 = 2 ∨ 383 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 383 :=
  absurd hm (by decide)
private theorem exists_384 (hm : (384 % 6 = 2 ∨ 384 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 384 :=
  absurd hm (by decide)
private theorem exists_385 (hm : (385 % 6 = 2 ∨ 385 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 385 :=
  absurd hm (by decide)
private theorem exists_386 (hm : (386 % 6 = 2 ∨ 386 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 386 :=
  ⟨3, 383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hm : (387 % 6 = 2 ∨ 387 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 387 :=
  absurd hm (by decide)
private theorem exists_388 (hm : (388 % 6 = 2 ∨ 388 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 388 :=
  ⟨5, 383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hm : (389 % 6 = 2 ∨ 389 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 389 :=
  absurd hm (by decide)
private theorem exists_390 (hm : (390 % 6 = 2 ∨ 390 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 390 :=
  absurd hm (by decide)
private theorem exists_391 (hm : (391 % 6 = 2 ∨ 391 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 391 :=
  absurd hm (by decide)
private theorem exists_392 (hm : (392 % 6 = 2 ∨ 392 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 392 :=
  ⟨3, 389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hm : (393 % 6 = 2 ∨ 393 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 393 :=
  absurd hm (by decide)
private theorem exists_394 (hm : (394 % 6 = 2 ∨ 394 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 394 :=
  ⟨5, 389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hm : (395 % 6 = 2 ∨ 395 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 395 :=
  absurd hm (by decide)
private theorem exists_396 (hm : (396 % 6 = 2 ∨ 396 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 396 :=
  absurd hm (by decide)
private theorem exists_397 (hm : (397 % 6 = 2 ∨ 397 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 397 :=
  absurd hm (by decide)
private theorem exists_398 (hm : (398 % 6 = 2 ∨ 398 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 398 :=
  ⟨19, 379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hm : (399 % 6 = 2 ∨ 399 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 399 :=
  absurd hm (by decide)
private theorem exists_400 (hm : (400 % 6 = 2 ∨ 400 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 400 :=
  ⟨3, 397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (hm : (401 % 6 = 2 ∨ 401 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 401 :=
  absurd hm (by decide)
private theorem exists_402 (hm : (402 % 6 = 2 ∨ 402 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 402 :=
  absurd hm (by decide)
private theorem exists_403 (hm : (403 % 6 = 2 ∨ 403 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 403 :=
  absurd hm (by decide)
private theorem exists_404 (hm : (404 % 6 = 2 ∨ 404 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 404 :=
  ⟨3, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hm : (405 % 6 = 2 ∨ 405 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 405 :=
  absurd hm (by decide)
private theorem exists_406 (hm : (406 % 6 = 2 ∨ 406 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 406 :=
  ⟨5, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hm : (407 % 6 = 2 ∨ 407 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 407 :=
  absurd hm (by decide)
private theorem exists_408 (hm : (408 % 6 = 2 ∨ 408 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 408 :=
  absurd hm (by decide)
private theorem exists_409 (hm : (409 % 6 = 2 ∨ 409 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 409 :=
  absurd hm (by decide)
private theorem exists_410 (hm : (410 % 6 = 2 ∨ 410 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 410 :=
  ⟨13, 397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hm : (411 % 6 = 2 ∨ 411 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 411 :=
  absurd hm (by decide)
private theorem exists_412 (hm : (412 % 6 = 2 ∨ 412 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 412 :=
  ⟨3, 409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hm : (413 % 6 = 2 ∨ 413 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 413 :=
  absurd hm (by decide)
private theorem exists_414 (hm : (414 % 6 = 2 ∨ 414 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 414 :=
  absurd hm (by decide)
private theorem exists_415 (hm : (415 % 6 = 2 ∨ 415 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 415 :=
  absurd hm (by decide)
private theorem exists_416 (hm : (416 % 6 = 2 ∨ 416 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 416 :=
  ⟨7, 409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (hm : (417 % 6 = 2 ∨ 417 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 417 :=
  absurd hm (by decide)
private theorem exists_418 (hm : (418 % 6 = 2 ∨ 418 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 418 :=
  ⟨17, 401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hm : (419 % 6 = 2 ∨ 419 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 419 :=
  absurd hm (by decide)
private theorem exists_420 (hm : (420 % 6 = 2 ∨ 420 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 420 :=
  absurd hm (by decide)
private theorem exists_421 (hm : (421 % 6 = 2 ∨ 421 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 421 :=
  absurd hm (by decide)
private theorem exists_422 (hm : (422 % 6 = 2 ∨ 422 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 422 :=
  ⟨3, 419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hm : (423 % 6 = 2 ∨ 423 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 423 :=
  absurd hm (by decide)
private theorem exists_424 (hm : (424 % 6 = 2 ∨ 424 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 424 :=
  ⟨3, 421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hm : (425 % 6 = 2 ∨ 425 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 425 :=
  absurd hm (by decide)
private theorem exists_426 (hm : (426 % 6 = 2 ∨ 426 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 426 :=
  absurd hm (by decide)
private theorem exists_427 (hm : (427 % 6 = 2 ∨ 427 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 427 :=
  absurd hm (by decide)
private theorem exists_428 (hm : (428 % 6 = 2 ∨ 428 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 428 :=
  ⟨7, 421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hm : (429 % 6 = 2 ∨ 429 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 429 :=
  absurd hm (by decide)
private theorem exists_430 (hm : (430 % 6 = 2 ∨ 430 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 430 :=
  ⟨11, 419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hm : (431 % 6 = 2 ∨ 431 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 431 :=
  absurd hm (by decide)
private theorem exists_432 (hm : (432 % 6 = 2 ∨ 432 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 432 :=
  absurd hm (by decide)
private theorem exists_433 (hm : (433 % 6 = 2 ∨ 433 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 433 :=
  absurd hm (by decide)
private theorem exists_434 (hm : (434 % 6 = 2 ∨ 434 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 434 :=
  ⟨3, 431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hm : (435 % 6 = 2 ∨ 435 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 435 :=
  absurd hm (by decide)
private theorem exists_436 (hm : (436 % 6 = 2 ∨ 436 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 436 :=
  ⟨3, 433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hm : (437 % 6 = 2 ∨ 437 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 437 :=
  absurd hm (by decide)
private theorem exists_438 (hm : (438 % 6 = 2 ∨ 438 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 438 :=
  absurd hm (by decide)
private theorem exists_439 (hm : (439 % 6 = 2 ∨ 439 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 439 :=
  absurd hm (by decide)
private theorem exists_440 (hm : (440 % 6 = 2 ∨ 440 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 440 :=
  ⟨7, 433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hm : (441 % 6 = 2 ∨ 441 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 441 :=
  absurd hm (by decide)
private theorem exists_442 (hm : (442 % 6 = 2 ∨ 442 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 442 :=
  ⟨3, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hm : (443 % 6 = 2 ∨ 443 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 443 :=
  absurd hm (by decide)
private theorem exists_444 (hm : (444 % 6 = 2 ∨ 444 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 444 :=
  absurd hm (by decide)
private theorem exists_445 (hm : (445 % 6 = 2 ∨ 445 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 445 :=
  absurd hm (by decide)
private theorem exists_446 (hm : (446 % 6 = 2 ∨ 446 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 446 :=
  ⟨3, 443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hm : (447 % 6 = 2 ∨ 447 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 447 :=
  absurd hm (by decide)
private theorem exists_448 (hm : (448 % 6 = 2 ∨ 448 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 448 :=
  ⟨5, 443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (hm : (449 % 6 = 2 ∨ 449 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 449 :=
  absurd hm (by decide)
private theorem exists_450 (hm : (450 % 6 = 2 ∨ 450 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 450 :=
  absurd hm (by decide)
private theorem exists_451 (hm : (451 % 6 = 2 ∨ 451 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 451 :=
  absurd hm (by decide)
private theorem exists_452 (hm : (452 % 6 = 2 ∨ 452 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 452 :=
  ⟨3, 449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (hm : (453 % 6 = 2 ∨ 453 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 453 :=
  absurd hm (by decide)
private theorem exists_454 (hm : (454 % 6 = 2 ∨ 454 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 454 :=
  ⟨5, 449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (hm : (455 % 6 = 2 ∨ 455 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 455 :=
  absurd hm (by decide)
private theorem exists_456 (hm : (456 % 6 = 2 ∨ 456 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 456 :=
  absurd hm (by decide)
private theorem exists_457 (hm : (457 % 6 = 2 ∨ 457 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 457 :=
  absurd hm (by decide)
private theorem exists_458 (hm : (458 % 6 = 2 ∨ 458 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 458 :=
  ⟨19, 439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (hm : (459 % 6 = 2 ∨ 459 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 459 :=
  absurd hm (by decide)
private theorem exists_460 (hm : (460 % 6 = 2 ∨ 460 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 460 :=
  ⟨3, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (hm : (461 % 6 = 2 ∨ 461 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 461 :=
  absurd hm (by decide)
private theorem exists_462 (hm : (462 % 6 = 2 ∨ 462 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 462 :=
  absurd hm (by decide)
private theorem exists_463 (hm : (463 % 6 = 2 ∨ 463 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 463 :=
  absurd hm (by decide)
private theorem exists_464 (hm : (464 % 6 = 2 ∨ 464 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 464 :=
  ⟨3, 461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (hm : (465 % 6 = 2 ∨ 465 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 465 :=
  absurd hm (by decide)
private theorem exists_466 (hm : (466 % 6 = 2 ∨ 466 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 466 :=
  ⟨3, 463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (hm : (467 % 6 = 2 ∨ 467 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 467 :=
  absurd hm (by decide)
private theorem exists_468 (hm : (468 % 6 = 2 ∨ 468 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 468 :=
  absurd hm (by decide)
private theorem exists_469 (hm : (469 % 6 = 2 ∨ 469 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 469 :=
  absurd hm (by decide)
private theorem exists_470 (hm : (470 % 6 = 2 ∨ 470 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 470 :=
  ⟨3, 467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (hm : (471 % 6 = 2 ∨ 471 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 471 :=
  absurd hm (by decide)
private theorem exists_472 (hm : (472 % 6 = 2 ∨ 472 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 472 :=
  ⟨5, 467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (hm : (473 % 6 = 2 ∨ 473 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 473 :=
  absurd hm (by decide)
private theorem exists_474 (hm : (474 % 6 = 2 ∨ 474 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 474 :=
  absurd hm (by decide)
private theorem exists_475 (hm : (475 % 6 = 2 ∨ 475 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 475 :=
  absurd hm (by decide)
private theorem exists_476 (hm : (476 % 6 = 2 ∨ 476 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 476 :=
  ⟨13, 463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (hm : (477 % 6 = 2 ∨ 477 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 477 :=
  absurd hm (by decide)
private theorem exists_478 (hm : (478 % 6 = 2 ∨ 478 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 478 :=
  ⟨11, 467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (hm : (479 % 6 = 2 ∨ 479 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 479 :=
  absurd hm (by decide)
private theorem exists_480 (hm : (480 % 6 = 2 ∨ 480 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 480 :=
  absurd hm (by decide)
private theorem exists_481 (hm : (481 % 6 = 2 ∨ 481 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 481 :=
  absurd hm (by decide)
private theorem exists_482 (hm : (482 % 6 = 2 ∨ 482 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 482 :=
  ⟨3, 479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (hm : (483 % 6 = 2 ∨ 483 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 483 :=
  absurd hm (by decide)
private theorem exists_484 (hm : (484 % 6 = 2 ∨ 484 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 484 :=
  ⟨5, 479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (hm : (485 % 6 = 2 ∨ 485 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 485 :=
  absurd hm (by decide)
private theorem exists_486 (hm : (486 % 6 = 2 ∨ 486 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 486 :=
  absurd hm (by decide)
private theorem exists_487 (hm : (487 % 6 = 2 ∨ 487 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 487 :=
  absurd hm (by decide)
private theorem exists_488 (hm : (488 % 6 = 2 ∨ 488 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 488 :=
  ⟨31, 457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (hm : (489 % 6 = 2 ∨ 489 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 489 :=
  absurd hm (by decide)
private theorem exists_490 (hm : (490 % 6 = 2 ∨ 490 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 490 :=
  ⟨3, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (hm : (491 % 6 = 2 ∨ 491 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 491 :=
  absurd hm (by decide)
private theorem exists_492 (hm : (492 % 6 = 2 ∨ 492 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 492 :=
  absurd hm (by decide)
private theorem exists_493 (hm : (493 % 6 = 2 ∨ 493 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 493 :=
  absurd hm (by decide)
private theorem exists_494 (hm : (494 % 6 = 2 ∨ 494 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 494 :=
  ⟨3, 491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (hm : (495 % 6 = 2 ∨ 495 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 495 :=
  absurd hm (by decide)
private theorem exists_496 (hm : (496 % 6 = 2 ∨ 496 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 496 :=
  ⟨5, 491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (hm : (497 % 6 = 2 ∨ 497 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 497 :=
  absurd hm (by decide)
private theorem exists_498 (hm : (498 % 6 = 2 ∨ 498 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 498 :=
  absurd hm (by decide)
private theorem exists_499 (hm : (499 % 6 = 2 ∨ 499 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 499 :=
  absurd hm (by decide)
private theorem exists_500 (hm : (500 % 6 = 2 ∨ 500 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 500 :=
  ⟨13, 487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (hm : (501 % 6 = 2 ∨ 501 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 501 :=
  absurd hm (by decide)
private theorem exists_502 (hm : (502 % 6 = 2 ∨ 502 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 502 :=
  ⟨3, 499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (hm : (503 % 6 = 2 ∨ 503 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 503 :=
  absurd hm (by decide)
private theorem exists_504 (hm : (504 % 6 = 2 ∨ 504 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 504 :=
  absurd hm (by decide)
private theorem exists_505 (hm : (505 % 6 = 2 ∨ 505 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 505 :=
  absurd hm (by decide)
private theorem exists_506 (hm : (506 % 6 = 2 ∨ 506 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 506 :=
  ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (hm : (507 % 6 = 2 ∨ 507 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 507 :=
  absurd hm (by decide)
private theorem exists_508 (hm : (508 % 6 = 2 ∨ 508 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 508 :=
  ⟨5, 503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (hm : (509 % 6 = 2 ∨ 509 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 509 :=
  absurd hm (by decide)
private theorem exists_510 (hm : (510 % 6 = 2 ∨ 510 % 6 = 4)) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 510 :=
  absurd hm (by decide)
private theorem exists_block_361_380 (m : ℕ) (hlo : 361 ≤ m) (hhi : m ≤ 380) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_361 hm
  · exact exists_362 hm
  · exact exists_363 hm
  · exact exists_364 hm
  · exact exists_365 hm
  · exact exists_366 hm
  · exact exists_367 hm
  · exact exists_368 hm
  · exact exists_369 hm
  · exact exists_370 hm
  · exact exists_371 hm
  · exact exists_372 hm
  · exact exists_373 hm
  · exact exists_374 hm
  · exact exists_375 hm
  · exact exists_376 hm
  · exact exists_377 hm
  · exact exists_378 hm
  · exact exists_379 hm
  · exact exists_380 hm
private theorem exists_block_381_400 (m : ℕ) (hlo : 381 ≤ m) (hhi : m ≤ 400) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_381 hm
  · exact exists_382 hm
  · exact exists_383 hm
  · exact exists_384 hm
  · exact exists_385 hm
  · exact exists_386 hm
  · exact exists_387 hm
  · exact exists_388 hm
  · exact exists_389 hm
  · exact exists_390 hm
  · exact exists_391 hm
  · exact exists_392 hm
  · exact exists_393 hm
  · exact exists_394 hm
  · exact exists_395 hm
  · exact exists_396 hm
  · exact exists_397 hm
  · exact exists_398 hm
  · exact exists_399 hm
  · exact exists_400 hm
private theorem exists_block_401_420 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 420) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_401 hm
  · exact exists_402 hm
  · exact exists_403 hm
  · exact exists_404 hm
  · exact exists_405 hm
  · exact exists_406 hm
  · exact exists_407 hm
  · exact exists_408 hm
  · exact exists_409 hm
  · exact exists_410 hm
  · exact exists_411 hm
  · exact exists_412 hm
  · exact exists_413 hm
  · exact exists_414 hm
  · exact exists_415 hm
  · exact exists_416 hm
  · exact exists_417 hm
  · exact exists_418 hm
  · exact exists_419 hm
  · exact exists_420 hm
private theorem exists_block_421_440 (m : ℕ) (hlo : 421 ≤ m) (hhi : m ≤ 440) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_421 hm
  · exact exists_422 hm
  · exact exists_423 hm
  · exact exists_424 hm
  · exact exists_425 hm
  · exact exists_426 hm
  · exact exists_427 hm
  · exact exists_428 hm
  · exact exists_429 hm
  · exact exists_430 hm
  · exact exists_431 hm
  · exact exists_432 hm
  · exact exists_433 hm
  · exact exists_434 hm
  · exact exists_435 hm
  · exact exists_436 hm
  · exact exists_437 hm
  · exact exists_438 hm
  · exact exists_439 hm
  · exact exists_440 hm
private theorem exists_block_441_460 (m : ℕ) (hlo : 441 ≤ m) (hhi : m ≤ 460) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_441 hm
  · exact exists_442 hm
  · exact exists_443 hm
  · exact exists_444 hm
  · exact exists_445 hm
  · exact exists_446 hm
  · exact exists_447 hm
  · exact exists_448 hm
  · exact exists_449 hm
  · exact exists_450 hm
  · exact exists_451 hm
  · exact exists_452 hm
  · exact exists_453 hm
  · exact exists_454 hm
  · exact exists_455 hm
  · exact exists_456 hm
  · exact exists_457 hm
  · exact exists_458 hm
  · exact exists_459 hm
  · exact exists_460 hm
private theorem exists_block_461_480 (m : ℕ) (hlo : 461 ≤ m) (hhi : m ≤ 480) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_461 hm
  · exact exists_462 hm
  · exact exists_463 hm
  · exact exists_464 hm
  · exact exists_465 hm
  · exact exists_466 hm
  · exact exists_467 hm
  · exact exists_468 hm
  · exact exists_469 hm
  · exact exists_470 hm
  · exact exists_471 hm
  · exact exists_472 hm
  · exact exists_473 hm
  · exact exists_474 hm
  · exact exists_475 hm
  · exact exists_476 hm
  · exact exists_477 hm
  · exact exists_478 hm
  · exact exists_479 hm
  · exact exists_480 hm
private theorem exists_block_481_500 (m : ℕ) (hlo : 481 ≤ m) (hhi : m ≤ 500) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_481 hm
  · exact exists_482 hm
  · exact exists_483 hm
  · exact exists_484 hm
  · exact exists_485 hm
  · exact exists_486 hm
  · exact exists_487 hm
  · exact exists_488 hm
  · exact exists_489 hm
  · exact exists_490 hm
  · exact exists_491 hm
  · exact exists_492 hm
  · exact exists_493 hm
  · exact exists_494 hm
  · exact exists_495 hm
  · exact exists_496 hm
  · exact exists_497 hm
  · exact exists_498 hm
  · exact exists_499 hm
  · exact exists_500 hm
private theorem exists_block_501_510 (m : ℕ) (hlo : 501 ≤ m) (hhi : m ≤ 510) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_501 hm
  · exact exists_502 hm
  · exact exists_503 hm
  · exact exists_504 hm
  · exact exists_505 hm
  · exact exists_506 hm
  · exact exists_507 hm
  · exact exists_508 hm
  · exact exists_509 hm
  · exact exists_510 hm

private theorem exists_of_range (m : ℕ) (hn : 360 < m) (hN : m ≤ 510) (hm : (m % 6 = 2 ∨ m % 6 = 4)) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 381 with h381 | h381
  · exact exists_block_361_380 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h381) hm
  rcases Nat.lt_or_ge m 401 with h401 | h401
  · exact exists_block_381_400 m h381 (Nat.lt_succ_iff.mp h401) hm
  rcases Nat.lt_or_ge m 421 with h421 | h421
  · exact exists_block_401_420 m h401 (Nat.lt_succ_iff.mp h421) hm
  rcases Nat.lt_or_ge m 441 with h441 | h441
  · exact exists_block_421_440 m h421 (Nat.lt_succ_iff.mp h441) hm
  rcases Nat.lt_or_ge m 461 with h461 | h461
  · exact exists_block_441_460 m h441 (Nat.lt_succ_iff.mp h461) hm
  rcases Nat.lt_or_ge m 481 with h481 | h481
  · exact exists_block_461_480 m h461 (Nat.lt_succ_iff.mp h481) hm
  rcases Nat.lt_or_ge m 501 with h501 | h501
  · exact exists_block_481_500 m h481 (Nat.lt_succ_iff.mp h501) hm
  exact exists_block_501_510 m h501 hN hm

def H1 : Prop :=
  ∀ m : ℕ, 360 < m → m ≤ 510 → (m % 6 = 2 ∨ m % 6 = 4) → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop :=
  ∀ m : ℕ, 510 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hn hN hm
  exact exists_of_range m hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hl hm hx1 hx2 hx3 hx4
  rcases Nat.lt_or_ge 510 m with h | h
  · exact h2 m h hm hx1 hx2 hx3 hx4
  · exact h1 m hl h hm

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1
