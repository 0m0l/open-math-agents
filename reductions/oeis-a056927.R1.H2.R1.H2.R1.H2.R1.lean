import OMAReductions.R_oeis_a056927_R1_H2_R1_H2_R1
import Mathlib

/-
  Every m with 363 < m ≤ 513 satisfies the leftover claim of oeis-a056927.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (213 < m ≤ 363).
  The leftover is every m > 513.
-/

namespace OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1

private theorem exists_364 (ho : Odd 364) : ∃ p : ℕ, 364 ^ 2 < p ∧ p < (364 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_365 (ho : Odd 365) : ∃ p : ℕ, 365 ^ 2 < p ∧ p < (365 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨133241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) : ∃ p : ℕ, 366 ^ 2 < p ∧ p < (366 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_367 (ho : Odd 367) : ∃ p : ℕ, 367 ^ 2 < p ∧ p < (367 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨134699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) : ∃ p : ℕ, 368 ^ 2 < p ∧ p < (368 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_369 (ho : Odd 369) : ∃ p : ℕ, 369 ^ 2 < p ∧ p < (369 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨136163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) : ∃ p : ℕ, 370 ^ 2 < p ∧ p < (370 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_371 (ho : Odd 371) : ∃ p : ℕ, 371 ^ 2 < p ∧ p < (371 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨137653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) : ∃ p : ℕ, 372 ^ 2 < p ∧ p < (372 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_373 (ho : Odd 373) : ∃ p : ℕ, 373 ^ 2 < p ∧ p < (373 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨139133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) : ∃ p : ℕ, 374 ^ 2 < p ∧ p < (374 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_375 (ho : Odd 375) : ∃ p : ℕ, 375 ^ 2 < p ∧ p < (375 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨140627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) : ∃ p : ℕ, 376 ^ 2 < p ∧ p < (376 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_377 (ho : Odd 377) : ∃ p : ℕ, 377 ^ 2 < p ∧ p < (377 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨142151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) : ∃ p : ℕ, 378 ^ 2 < p ∧ p < (378 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_379 (ho : Odd 379) : ∃ p : ℕ, 379 ^ 2 < p ∧ p < (379 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨143651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) : ∃ p : ℕ, 380 ^ 2 < p ∧ p < (380 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_381 (ho : Odd 381) : ∃ p : ℕ, 381 ^ 2 < p ∧ p < (381 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨145177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) : ∃ p : ℕ, 382 ^ 2 < p ∧ p < (382 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_383 (ho : Odd 383) : ∃ p : ℕ, 383 ^ 2 < p ∧ p < (383 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨146701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) : ∃ p : ℕ, 384 ^ 2 < p ∧ p < (384 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_385 (ho : Odd 385) : ∃ p : ℕ, 385 ^ 2 < p ∧ p < (385 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨148229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) : ∃ p : ℕ, 386 ^ 2 < p ∧ p < (386 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_387 (ho : Odd 387) : ∃ p : ℕ, 387 ^ 2 < p ∧ p < (387 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨149771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) : ∃ p : ℕ, 388 ^ 2 < p ∧ p < (388 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_389 (ho : Odd 389) : ∃ p : ℕ, 389 ^ 2 < p ∧ p < (389 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨151337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) : ∃ p : ℕ, 390 ^ 2 < p ∧ p < (390 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_391 (ho : Odd 391) : ∃ p : ℕ, 391 ^ 2 < p ∧ p < (391 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨152897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) : ∃ p : ℕ, 392 ^ 2 < p ∧ p < (392 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_393 (ho : Odd 393) : ∃ p : ℕ, 393 ^ 2 < p ∧ p < (393 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨154459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) : ∃ p : ℕ, 394 ^ 2 < p ∧ p < (394 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_395 (ho : Odd 395) : ∃ p : ℕ, 395 ^ 2 < p ∧ p < (395 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨156041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) : ∃ p : ℕ, 396 ^ 2 < p ∧ p < (396 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_397 (ho : Odd 397) : ∃ p : ℕ, 397 ^ 2 < p ∧ p < (397 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨157627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) : ∃ p : ℕ, 398 ^ 2 < p ∧ p < (398 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_399 (ho : Odd 399) : ∃ p : ℕ, 399 ^ 2 < p ∧ p < (399 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨159209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) : ∃ p : ℕ, 400 ^ 2 < p ∧ p < (400 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_401 (ho : Odd 401) : ∃ p : ℕ, 401 ^ 2 < p ∧ p < (401 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨160807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) : ∃ p : ℕ, 402 ^ 2 < p ∧ p < (402 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_403 (ho : Odd 403) : ∃ p : ℕ, 403 ^ 2 < p ∧ p < (403 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨162413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) : ∃ p : ℕ, 404 ^ 2 < p ∧ p < (404 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_405 (ho : Odd 405) : ∃ p : ℕ, 405 ^ 2 < p ∧ p < (405 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨164039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) : ∃ p : ℕ, 406 ^ 2 < p ∧ p < (406 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_407 (ho : Odd 407) : ∃ p : ℕ, 407 ^ 2 < p ∧ p < (407 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨165653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) : ∃ p : ℕ, 408 ^ 2 < p ∧ p < (408 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_409 (ho : Odd 409) : ∃ p : ℕ, 409 ^ 2 < p ∧ p < (409 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨167309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) : ∃ p : ℕ, 410 ^ 2 < p ∧ p < (410 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_411 (ho : Odd 411) : ∃ p : ℕ, 411 ^ 2 < p ∧ p < (411 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨168937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) : ∃ p : ℕ, 412 ^ 2 < p ∧ p < (412 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_413 (ho : Odd 413) : ∃ p : ℕ, 413 ^ 2 < p ∧ p < (413 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨170579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) : ∃ p : ℕ, 414 ^ 2 < p ∧ p < (414 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_415 (ho : Odd 415) : ∃ p : ℕ, 415 ^ 2 < p ∧ p < (415 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨172243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) : ∃ p : ℕ, 416 ^ 2 < p ∧ p < (416 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_417 (ho : Odd 417) : ∃ p : ℕ, 417 ^ 2 < p ∧ p < (417 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨173891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) : ∃ p : ℕ, 418 ^ 2 < p ∧ p < (418 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_419 (ho : Odd 419) : ∃ p : ℕ, 419 ^ 2 < p ∧ p < (419 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨175573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) : ∃ p : ℕ, 420 ^ 2 < p ∧ p < (420 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_421 (ho : Odd 421) : ∃ p : ℕ, 421 ^ 2 < p ∧ p < (421 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨177257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (ho : Odd 422) : ∃ p : ℕ, 422 ^ 2 < p ∧ p < (422 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_423 (ho : Odd 423) : ∃ p : ℕ, 423 ^ 2 < p ∧ p < (423 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨178931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) : ∃ p : ℕ, 424 ^ 2 < p ∧ p < (424 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_425 (ho : Odd 425) : ∃ p : ℕ, 425 ^ 2 < p ∧ p < (425 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨180629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) : ∃ p : ℕ, 426 ^ 2 < p ∧ p < (426 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_427 (ho : Odd 427) : ∃ p : ℕ, 427 ^ 2 < p ∧ p < (427 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨182333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) : ∃ p : ℕ, 428 ^ 2 < p ∧ p < (428 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_429 (ho : Odd 429) : ∃ p : ℕ, 429 ^ 2 < p ∧ p < (429 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨184043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) : ∃ p : ℕ, 430 ^ 2 < p ∧ p < (430 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_431 (ho : Odd 431) : ∃ p : ℕ, 431 ^ 2 < p ∧ p < (431 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨185767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) : ∃ p : ℕ, 432 ^ 2 < p ∧ p < (432 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_433 (ho : Odd 433) : ∃ p : ℕ, 433 ^ 2 < p ∧ p < (433 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨187507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) : ∃ p : ℕ, 434 ^ 2 < p ∧ p < (434 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_435 (ho : Odd 435) : ∃ p : ℕ, 435 ^ 2 < p ∧ p < (435 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨189229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) : ∃ p : ℕ, 436 ^ 2 < p ∧ p < (436 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_437 (ho : Odd 437) : ∃ p : ℕ, 437 ^ 2 < p ∧ p < (437 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨190979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) : ∃ p : ℕ, 438 ^ 2 < p ∧ p < (438 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_439 (ho : Odd 439) : ∃ p : ℕ, 439 ^ 2 < p ∧ p < (439 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨192737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) : ∃ p : ℕ, 440 ^ 2 < p ∧ p < (440 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_441 (ho : Odd 441) : ∃ p : ℕ, 441 ^ 2 < p ∧ p < (441 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨194483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) : ∃ p : ℕ, 442 ^ 2 < p ∧ p < (442 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_443 (ho : Odd 443) : ∃ p : ℕ, 443 ^ 2 < p ∧ p < (443 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨196271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) : ∃ p : ℕ, 444 ^ 2 < p ∧ p < (444 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_445 (ho : Odd 445) : ∃ p : ℕ, 445 ^ 2 < p ∧ p < (445 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨198031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) : ∃ p : ℕ, 446 ^ 2 < p ∧ p < (446 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_447 (ho : Odd 447) : ∃ p : ℕ, 447 ^ 2 < p ∧ p < (447 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨199811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) : ∃ p : ℕ, 448 ^ 2 < p ∧ p < (448 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_449 (ho : Odd 449) : ∃ p : ℕ, 449 ^ 2 < p ∧ p < (449 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨201611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) : ∃ p : ℕ, 450 ^ 2 < p ∧ p < (450 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_451 (ho : Odd 451) : ∃ p : ℕ, 451 ^ 2 < p ∧ p < (451 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨203417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) : ∃ p : ℕ, 452 ^ 2 < p ∧ p < (452 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_453 (ho : Odd 453) : ∃ p : ℕ, 453 ^ 2 < p ∧ p < (453 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨205211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) : ∃ p : ℕ, 454 ^ 2 < p ∧ p < (454 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_455 (ho : Odd 455) : ∃ p : ℕ, 455 ^ 2 < p ∧ p < (455 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨207029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) : ∃ p : ℕ, 456 ^ 2 < p ∧ p < (456 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_457 (ho : Odd 457) : ∃ p : ℕ, 457 ^ 2 < p ∧ p < (457 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨208877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) : ∃ p : ℕ, 458 ^ 2 < p ∧ p < (458 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_459 (ho : Odd 459) : ∃ p : ℕ, 459 ^ 2 < p ∧ p < (459 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨210709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) : ∃ p : ℕ, 460 ^ 2 < p ∧ p < (460 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_461 (ho : Odd 461) : ∃ p : ℕ, 461 ^ 2 < p ∧ p < (461 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨212557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (ho : Odd 462) : ∃ p : ℕ, 462 ^ 2 < p ∧ p < (462 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_463 (ho : Odd 463) : ∃ p : ℕ, 463 ^ 2 < p ∧ p < (463 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨214373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (ho : Odd 464) : ∃ p : ℕ, 464 ^ 2 < p ∧ p < (464 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_465 (ho : Odd 465) : ∃ p : ℕ, 465 ^ 2 < p ∧ p < (465 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨216233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) : ∃ p : ℕ, 466 ^ 2 < p ∧ p < (466 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_467 (ho : Odd 467) : ∃ p : ℕ, 467 ^ 2 < p ∧ p < (467 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨218107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (ho : Odd 468) : ∃ p : ℕ, 468 ^ 2 < p ∧ p < (468 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_469 (ho : Odd 469) : ∃ p : ℕ, 469 ^ 2 < p ∧ p < (469 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨219971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) : ∃ p : ℕ, 470 ^ 2 < p ∧ p < (470 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_471 (ho : Odd 471) : ∃ p : ℕ, 471 ^ 2 < p ∧ p < (471 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨221849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) : ∃ p : ℕ, 472 ^ 2 < p ∧ p < (472 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_473 (ho : Odd 473) : ∃ p : ℕ, 473 ^ 2 < p ∧ p < (473 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨223747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) : ∃ p : ℕ, 474 ^ 2 < p ∧ p < (474 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_475 (ho : Odd 475) : ∃ p : ℕ, 475 ^ 2 < p ∧ p < (475 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨225629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) : ∃ p : ℕ, 476 ^ 2 < p ∧ p < (476 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_477 (ho : Odd 477) : ∃ p : ℕ, 477 ^ 2 < p ∧ p < (477 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨227531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) : ∃ p : ℕ, 478 ^ 2 < p ∧ p < (478 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_479 (ho : Odd 479) : ∃ p : ℕ, 479 ^ 2 < p ∧ p < (479 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨229459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (ho : Odd 480) : ∃ p : ℕ, 480 ^ 2 < p ∧ p < (480 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_481 (ho : Odd 481) : ∃ p : ℕ, 481 ^ 2 < p ∧ p < (481 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨231367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) : ∃ p : ℕ, 482 ^ 2 < p ∧ p < (482 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_483 (ho : Odd 483) : ∃ p : ℕ, 483 ^ 2 < p ∧ p < (483 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨233293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (ho : Odd 484) : ∃ p : ℕ, 484 ^ 2 < p ∧ p < (484 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_485 (ho : Odd 485) : ∃ p : ℕ, 485 ^ 2 < p ∧ p < (485 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨235231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (ho : Odd 486) : ∃ p : ℕ, 486 ^ 2 < p ∧ p < (486 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_487 (ho : Odd 487) : ∃ p : ℕ, 487 ^ 2 < p ∧ p < (487 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨237173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (ho : Odd 488) : ∃ p : ℕ, 488 ^ 2 < p ∧ p < (488 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_489 (ho : Odd 489) : ∃ p : ℕ, 489 ^ 2 < p ∧ p < (489 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨239137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) : ∃ p : ℕ, 490 ^ 2 < p ∧ p < (490 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_491 (ho : Odd 491) : ∃ p : ℕ, 491 ^ 2 < p ∧ p < (491 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨241093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (ho : Odd 492) : ∃ p : ℕ, 492 ^ 2 < p ∧ p < (492 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_493 (ho : Odd 493) : ∃ p : ℕ, 493 ^ 2 < p ∧ p < (493 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨243073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) : ∃ p : ℕ, 494 ^ 2 < p ∧ p < (494 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_495 (ho : Odd 495) : ∃ p : ℕ, 495 ^ 2 < p ∧ p < (495 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨245029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) : ∃ p : ℕ, 496 ^ 2 < p ∧ p < (496 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_497 (ho : Odd 497) : ∃ p : ℕ, 497 ^ 2 < p ∧ p < (497 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨247031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) : ∃ p : ℕ, 498 ^ 2 < p ∧ p < (498 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_499 (ho : Odd 499) : ∃ p : ℕ, 499 ^ 2 < p ∧ p < (499 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨249017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (ho : Odd 500) : ∃ p : ℕ, 500 ^ 2 < p ∧ p < (500 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_501 (ho : Odd 501) : ∃ p : ℕ, 501 ^ 2 < p ∧ p < (501 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨251003, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (ho : Odd 502) : ∃ p : ℕ, 502 ^ 2 < p ∧ p < (502 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_503 (ho : Odd 503) : ∃ p : ℕ, 503 ^ 2 < p ∧ p < (503 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨253013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (ho : Odd 504) : ∃ p : ℕ, 504 ^ 2 < p ∧ p < (504 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_505 (ho : Odd 505) : ∃ p : ℕ, 505 ^ 2 < p ∧ p < (505 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨255043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (ho : Odd 506) : ∃ p : ℕ, 506 ^ 2 < p ∧ p < (506 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_507 (ho : Odd 507) : ∃ p : ℕ, 507 ^ 2 < p ∧ p < (507 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨257053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (ho : Odd 508) : ∃ p : ℕ, 508 ^ 2 < p ∧ p < (508 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_509 (ho : Odd 509) : ∃ p : ℕ, 509 ^ 2 < p ∧ p < (509 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨259099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (ho : Odd 510) : ∃ p : ℕ, 510 ^ 2 < p ∧ p < (510 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_511 (ho : Odd 511) : ∃ p : ℕ, 511 ^ 2 < p ∧ p < (511 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨261127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (ho : Odd 512) : ∃ p : ℕ, 512 ^ 2 < p ∧ p < (512 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd ho (by decide)
private theorem exists_513 (ho : Odd 513) : ∃ p : ℕ, 513 ^ 2 < p ∧ p < (513 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨263171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_364_383 (m : ℕ) (hlo : 364 ≤ m) (hhi : m ≤ 383) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_381 ho
  · exact exists_382 ho
  · exact exists_383 ho
private theorem exists_block_384_403 (m : ℕ) (hlo : 384 ≤ m) (hhi : m ≤ 403) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_401 ho
  · exact exists_402 ho
  · exact exists_403 ho
private theorem exists_block_404_423 (m : ℕ) (hlo : 404 ≤ m) (hhi : m ≤ 423) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_421 ho
  · exact exists_422 ho
  · exact exists_423 ho
private theorem exists_block_424_443 (m : ℕ) (hlo : 424 ≤ m) (hhi : m ≤ 443) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_441 ho
  · exact exists_442 ho
  · exact exists_443 ho
private theorem exists_block_444_463 (m : ℕ) (hlo : 444 ≤ m) (hhi : m ≤ 463) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_461 ho
  · exact exists_462 ho
  · exact exists_463 ho
private theorem exists_block_464_483 (m : ℕ) (hlo : 464 ≤ m) (hhi : m ≤ 483) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_481 ho
  · exact exists_482 ho
  · exact exists_483 ho
private theorem exists_block_484_503 (m : ℕ) (hlo : 484 ≤ m) (hhi : m ≤ 503) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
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
  · exact exists_501 ho
  · exact exists_502 ho
  · exact exists_503 ho
private theorem exists_block_504_513 (m : ℕ) (hlo : 504 ≤ m) (hhi : m ≤ 513) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_504 ho
  · exact exists_505 ho
  · exact exists_506 ho
  · exact exists_507 ho
  · exact exists_508 ho
  · exact exists_509 ho
  · exact exists_510 ho
  · exact exists_511 ho
  · exact exists_512 ho
  · exact exists_513 ho

private theorem exists_of_range (m : ℕ) (hn : 363 < m) (hN : m ≤ 513) (ho : Odd m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge m 384 with h384 | h384
  · exact exists_block_364_383 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h384) ho
  rcases Nat.lt_or_ge m 404 with h404 | h404
  · exact exists_block_384_403 m h384 (Nat.lt_succ_iff.mp h404) ho
  rcases Nat.lt_or_ge m 424 with h424 | h424
  · exact exists_block_404_423 m h404 (Nat.lt_succ_iff.mp h424) ho
  rcases Nat.lt_or_ge m 444 with h444 | h444
  · exact exists_block_424_443 m h424 (Nat.lt_succ_iff.mp h444) ho
  rcases Nat.lt_or_ge m 464 with h464 | h464
  · exact exists_block_444_463 m h444 (Nat.lt_succ_iff.mp h464) ho
  rcases Nat.lt_or_ge m 484 with h484 | h484
  · exact exists_block_464_483 m h464 (Nat.lt_succ_iff.mp h484) ho
  rcases Nat.lt_or_ge m 504 with h504 | h504
  · exact exists_block_484_503 m h484 (Nat.lt_succ_iff.mp h504) ho
  exact exists_block_504_513 m h504 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 363 < m → m ≤ 513 → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 513 < m → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hl ho
  rcases Nat.lt_or_ge 513 m with h | h
  · exact h2 m h ho
  · exact h1 m hl h ho

end OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1
