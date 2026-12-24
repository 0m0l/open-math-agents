import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1
import Mathlib

/-
  Every j with 371 ≤ j ≤ 520 satisfies oeis-a309121.
  The leftover is every j > 520.
-/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1

private theorem exists_371 : ∃ p : ℕ, Nat.Prime p ∧ (371 ^ 2 + 3 * 371 - 2) / 2 ≤ p ∧ p ≤ 371 * (371 + 5) / 2 :=
  ⟨69379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p : ℕ, Nat.Prime p ∧ (372 ^ 2 + 3 * 372 - 2) / 2 ≤ p ∧ p ≤ 372 * (372 + 5) / 2 :=
  ⟨69761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p : ℕ, Nat.Prime p ∧ (373 ^ 2 + 3 * 373 - 2) / 2 ≤ p ∧ p ≤ 373 * (373 + 5) / 2 :=
  ⟨70123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p : ℕ, Nat.Prime p ∧ (374 ^ 2 + 3 * 374 - 2) / 2 ≤ p ∧ p ≤ 374 * (374 + 5) / 2 :=
  ⟨70501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p : ℕ, Nat.Prime p ∧ (375 ^ 2 + 3 * 375 - 2) / 2 ≤ p ∧ p ≤ 375 * (375 + 5) / 2 :=
  ⟨70877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p : ℕ, Nat.Prime p ∧ (376 ^ 2 + 3 * 376 - 2) / 2 ≤ p ∧ p ≤ 376 * (376 + 5) / 2 :=
  ⟨71257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p : ℕ, Nat.Prime p ∧ (377 ^ 2 + 3 * 377 - 2) / 2 ≤ p ∧ p ≤ 377 * (377 + 5) / 2 :=
  ⟨71633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p : ℕ, Nat.Prime p ∧ (378 ^ 2 + 3 * 378 - 2) / 2 ≤ p ∧ p ≤ 378 * (378 + 5) / 2 :=
  ⟨72019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p : ℕ, Nat.Prime p ∧ (379 ^ 2 + 3 * 379 - 2) / 2 ≤ p ∧ p ≤ 379 * (379 + 5) / 2 :=
  ⟨72421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p : ℕ, Nat.Prime p ∧ (380 ^ 2 + 3 * 380 - 2) / 2 ≤ p ∧ p ≤ 380 * (380 + 5) / 2 :=
  ⟨72797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ p : ℕ, Nat.Prime p ∧ (381 ^ 2 + 3 * 381 - 2) / 2 ≤ p ∧ p ≤ 381 * (381 + 5) / 2 :=
  ⟨73181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p : ℕ, Nat.Prime p ∧ (382 ^ 2 + 3 * 382 - 2) / 2 ≤ p ∧ p ≤ 382 * (382 + 5) / 2 :=
  ⟨73547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p : ℕ, Nat.Prime p ∧ (383 ^ 2 + 3 * 383 - 2) / 2 ≤ p ∧ p ≤ 383 * (383 + 5) / 2 :=
  ⟨73939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p : ℕ, Nat.Prime p ∧ (384 ^ 2 + 3 * 384 - 2) / 2 ≤ p ∧ p ≤ 384 * (384 + 5) / 2 :=
  ⟨74311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p : ℕ, Nat.Prime p ∧ (385 ^ 2 + 3 * 385 - 2) / 2 ≤ p ∧ p ≤ 385 * (385 + 5) / 2 :=
  ⟨74699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p : ℕ, Nat.Prime p ∧ (386 ^ 2 + 3 * 386 - 2) / 2 ≤ p ∧ p ≤ 386 * (386 + 5) / 2 :=
  ⟨75079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p : ℕ, Nat.Prime p ∧ (387 ^ 2 + 3 * 387 - 2) / 2 ≤ p ∧ p ≤ 387 * (387 + 5) / 2 :=
  ⟨75479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p : ℕ, Nat.Prime p ∧ (388 ^ 2 + 3 * 388 - 2) / 2 ≤ p ∧ p ≤ 388 * (388 + 5) / 2 :=
  ⟨75853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p : ℕ, Nat.Prime p ∧ (389 ^ 2 + 3 * 389 - 2) / 2 ≤ p ∧ p ≤ 389 * (389 + 5) / 2 :=
  ⟨76243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p : ℕ, Nat.Prime p ∧ (390 ^ 2 + 3 * 390 - 2) / 2 ≤ p ∧ p ≤ 390 * (390 + 5) / 2 :=
  ⟨76649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p : ℕ, Nat.Prime p ∧ (391 ^ 2 + 3 * 391 - 2) / 2 ≤ p ∧ p ≤ 391 * (391 + 5) / 2 :=
  ⟨77029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p : ℕ, Nat.Prime p ∧ (392 ^ 2 + 3 * 392 - 2) / 2 ≤ p ∧ p ≤ 392 * (392 + 5) / 2 :=
  ⟨77419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p : ℕ, Nat.Prime p ∧ (393 ^ 2 + 3 * 393 - 2) / 2 ≤ p ∧ p ≤ 393 * (393 + 5) / 2 :=
  ⟨77813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p : ℕ, Nat.Prime p ∧ (394 ^ 2 + 3 * 394 - 2) / 2 ≤ p ∧ p ≤ 394 * (394 + 5) / 2 :=
  ⟨78229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p : ℕ, Nat.Prime p ∧ (395 ^ 2 + 3 * 395 - 2) / 2 ≤ p ∧ p ≤ 395 * (395 + 5) / 2 :=
  ⟨78607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p : ℕ, Nat.Prime p ∧ (396 ^ 2 + 3 * 396 - 2) / 2 ≤ p ∧ p ≤ 396 * (396 + 5) / 2 :=
  ⟨79031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p : ℕ, Nat.Prime p ∧ (397 ^ 2 + 3 * 397 - 2) / 2 ≤ p ∧ p ≤ 397 * (397 + 5) / 2 :=
  ⟨79399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p : ℕ, Nat.Prime p ∧ (398 ^ 2 + 3 * 398 - 2) / 2 ≤ p ∧ p ≤ 398 * (398 + 5) / 2 :=
  ⟨79801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p : ℕ, Nat.Prime p ∧ (399 ^ 2 + 3 * 399 - 2) / 2 ≤ p ∧ p ≤ 399 * (399 + 5) / 2 :=
  ⟨80207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p : ℕ, Nat.Prime p ∧ (400 ^ 2 + 3 * 400 - 2) / 2 ≤ p ∧ p ≤ 400 * (400 + 5) / 2 :=
  ⟨80599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ p : ℕ, Nat.Prime p ∧ (401 ^ 2 + 3 * 401 - 2) / 2 ≤ p ∧ p ≤ 401 * (401 + 5) / 2 :=
  ⟨81001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, Nat.Prime p ∧ (402 ^ 2 + 3 * 402 - 2) / 2 ≤ p ∧ p ≤ 402 * (402 + 5) / 2 :=
  ⟨81409, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, Nat.Prime p ∧ (403 ^ 2 + 3 * 403 - 2) / 2 ≤ p ∧ p ≤ 403 * (403 + 5) / 2 :=
  ⟨81817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, Nat.Prime p ∧ (404 ^ 2 + 3 * 404 - 2) / 2 ≤ p ∧ p ≤ 404 * (404 + 5) / 2 :=
  ⟨82217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, Nat.Prime p ∧ (405 ^ 2 + 3 * 405 - 2) / 2 ≤ p ∧ p ≤ 405 * (405 + 5) / 2 :=
  ⟨82619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, Nat.Prime p ∧ (406 ^ 2 + 3 * 406 - 2) / 2 ≤ p ∧ p ≤ 406 * (406 + 5) / 2 :=
  ⟨83047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, Nat.Prime p ∧ (407 ^ 2 + 3 * 407 - 2) / 2 ≤ p ∧ p ≤ 407 * (407 + 5) / 2 :=
  ⟨83437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, Nat.Prime p ∧ (408 ^ 2 + 3 * 408 - 2) / 2 ≤ p ∧ p ≤ 408 * (408 + 5) / 2 :=
  ⟨83843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, Nat.Prime p ∧ (409 ^ 2 + 3 * 409 - 2) / 2 ≤ p ∧ p ≤ 409 * (409 + 5) / 2 :=
  ⟨84263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, Nat.Prime p ∧ (410 ^ 2 + 3 * 410 - 2) / 2 ≤ p ∧ p ≤ 410 * (410 + 5) / 2 :=
  ⟨84673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, Nat.Prime p ∧ (411 ^ 2 + 3 * 411 - 2) / 2 ≤ p ∧ p ≤ 411 * (411 + 5) / 2 :=
  ⟨85081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, Nat.Prime p ∧ (412 ^ 2 + 3 * 412 - 2) / 2 ≤ p ∧ p ≤ 412 * (412 + 5) / 2 :=
  ⟨85513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, Nat.Prime p ∧ (413 ^ 2 + 3 * 413 - 2) / 2 ≤ p ∧ p ≤ 413 * (413 + 5) / 2 :=
  ⟨85903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, Nat.Prime p ∧ (414 ^ 2 + 3 * 414 - 2) / 2 ≤ p ∧ p ≤ 414 * (414 + 5) / 2 :=
  ⟨86323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, Nat.Prime p ∧ (415 ^ 2 + 3 * 415 - 2) / 2 ≤ p ∧ p ≤ 415 * (415 + 5) / 2 :=
  ⟨86743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, Nat.Prime p ∧ (416 ^ 2 + 3 * 416 - 2) / 2 ≤ p ∧ p ≤ 416 * (416 + 5) / 2 :=
  ⟨87151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, Nat.Prime p ∧ (417 ^ 2 + 3 * 417 - 2) / 2 ≤ p ∧ p ≤ 417 * (417 + 5) / 2 :=
  ⟨87583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, Nat.Prime p ∧ (418 ^ 2 + 3 * 418 - 2) / 2 ≤ p ∧ p ≤ 418 * (418 + 5) / 2 :=
  ⟨87991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, Nat.Prime p ∧ (419 ^ 2 + 3 * 419 - 2) / 2 ≤ p ∧ p ≤ 419 * (419 + 5) / 2 :=
  ⟨88411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, Nat.Prime p ∧ (420 ^ 2 + 3 * 420 - 2) / 2 ≤ p ∧ p ≤ 420 * (420 + 5) / 2 :=
  ⟨88843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, Nat.Prime p ∧ (421 ^ 2 + 3 * 421 - 2) / 2 ≤ p ∧ p ≤ 421 * (421 + 5) / 2 :=
  ⟨89261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, Nat.Prime p ∧ (422 ^ 2 + 3 * 422 - 2) / 2 ≤ p ∧ p ≤ 422 * (422 + 5) / 2 :=
  ⟨89681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, Nat.Prime p ∧ (423 ^ 2 + 3 * 423 - 2) / 2 ≤ p ∧ p ≤ 423 * (423 + 5) / 2 :=
  ⟨90107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, Nat.Prime p ∧ (424 ^ 2 + 3 * 424 - 2) / 2 ≤ p ∧ p ≤ 424 * (424 + 5) / 2 :=
  ⟨90523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, Nat.Prime p ∧ (425 ^ 2 + 3 * 425 - 2) / 2 ≤ p ∧ p ≤ 425 * (425 + 5) / 2 :=
  ⟨90971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, Nat.Prime p ∧ (426 ^ 2 + 3 * 426 - 2) / 2 ≤ p ∧ p ≤ 426 * (426 + 5) / 2 :=
  ⟨91381, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, Nat.Prime p ∧ (427 ^ 2 + 3 * 427 - 2) / 2 ≤ p ∧ p ≤ 427 * (427 + 5) / 2 :=
  ⟨91807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, Nat.Prime p ∧ (428 ^ 2 + 3 * 428 - 2) / 2 ≤ p ∧ p ≤ 428 * (428 + 5) / 2 :=
  ⟨92233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, Nat.Prime p ∧ (429 ^ 2 + 3 * 429 - 2) / 2 ≤ p ∧ p ≤ 429 * (429 + 5) / 2 :=
  ⟨92669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, Nat.Prime p ∧ (430 ^ 2 + 3 * 430 - 2) / 2 ≤ p ∧ p ≤ 430 * (430 + 5) / 2 :=
  ⟨93097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, Nat.Prime p ∧ (431 ^ 2 + 3 * 431 - 2) / 2 ≤ p ∧ p ≤ 431 * (431 + 5) / 2 :=
  ⟨93529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, Nat.Prime p ∧ (432 ^ 2 + 3 * 432 - 2) / 2 ≤ p ∧ p ≤ 432 * (432 + 5) / 2 :=
  ⟨93967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, Nat.Prime p ∧ (433 ^ 2 + 3 * 433 - 2) / 2 ≤ p ∧ p ≤ 433 * (433 + 5) / 2 :=
  ⟨94397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, Nat.Prime p ∧ (434 ^ 2 + 3 * 434 - 2) / 2 ≤ p ∧ p ≤ 434 * (434 + 5) / 2 :=
  ⟨94837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, Nat.Prime p ∧ (435 ^ 2 + 3 * 435 - 2) / 2 ≤ p ∧ p ≤ 435 * (435 + 5) / 2 :=
  ⟨95267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, Nat.Prime p ∧ (436 ^ 2 + 3 * 436 - 2) / 2 ≤ p ∧ p ≤ 436 * (436 + 5) / 2 :=
  ⟨95701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, Nat.Prime p ∧ (437 ^ 2 + 3 * 437 - 2) / 2 ≤ p ∧ p ≤ 437 * (437 + 5) / 2 :=
  ⟨96149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, Nat.Prime p ∧ (438 ^ 2 + 3 * 438 - 2) / 2 ≤ p ∧ p ≤ 438 * (438 + 5) / 2 :=
  ⟨96581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, Nat.Prime p ∧ (439 ^ 2 + 3 * 439 - 2) / 2 ≤ p ∧ p ≤ 439 * (439 + 5) / 2 :=
  ⟨97021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, Nat.Prime p ∧ (440 ^ 2 + 3 * 440 - 2) / 2 ≤ p ∧ p ≤ 440 * (440 + 5) / 2 :=
  ⟨97459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, Nat.Prime p ∧ (441 ^ 2 + 3 * 441 - 2) / 2 ≤ p ∧ p ≤ 441 * (441 + 5) / 2 :=
  ⟨97919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, Nat.Prime p ∧ (442 ^ 2 + 3 * 442 - 2) / 2 ≤ p ∧ p ≤ 442 * (442 + 5) / 2 :=
  ⟨98347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, Nat.Prime p ∧ (443 ^ 2 + 3 * 443 - 2) / 2 ≤ p ∧ p ≤ 443 * (443 + 5) / 2 :=
  ⟨98801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, Nat.Prime p ∧ (444 ^ 2 + 3 * 444 - 2) / 2 ≤ p ∧ p ≤ 444 * (444 + 5) / 2 :=
  ⟨99233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, Nat.Prime p ∧ (445 ^ 2 + 3 * 445 - 2) / 2 ≤ p ∧ p ≤ 445 * (445 + 5) / 2 :=
  ⟨99679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, Nat.Prime p ∧ (446 ^ 2 + 3 * 446 - 2) / 2 ≤ p ∧ p ≤ 446 * (446 + 5) / 2 :=
  ⟨100129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, Nat.Prime p ∧ (447 ^ 2 + 3 * 447 - 2) / 2 ≤ p ∧ p ≤ 447 * (447 + 5) / 2 :=
  ⟨100591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, Nat.Prime p ∧ (448 ^ 2 + 3 * 448 - 2) / 2 ≤ p ∧ p ≤ 448 * (448 + 5) / 2 :=
  ⟨101027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, Nat.Prime p ∧ (449 ^ 2 + 3 * 449 - 2) / 2 ≤ p ∧ p ≤ 449 * (449 + 5) / 2 :=
  ⟨101477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 : ∃ p : ℕ, Nat.Prime p ∧ (450 ^ 2 + 3 * 450 - 2) / 2 ≤ p ∧ p ≤ 450 * (450 + 5) / 2 :=
  ⟨101929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 : ∃ p : ℕ, Nat.Prime p ∧ (451 ^ 2 + 3 * 451 - 2) / 2 ≤ p ∧ p ≤ 451 * (451 + 5) / 2 :=
  ⟨102397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ p : ℕ, Nat.Prime p ∧ (452 ^ 2 + 3 * 452 - 2) / 2 ≤ p ∧ p ≤ 452 * (452 + 5) / 2 :=
  ⟨102829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ p : ℕ, Nat.Prime p ∧ (453 ^ 2 + 3 * 453 - 2) / 2 ≤ p ∧ p ≤ 453 * (453 + 5) / 2 :=
  ⟨103289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ p : ℕ, Nat.Prime p ∧ (454 ^ 2 + 3 * 454 - 2) / 2 ≤ p ∧ p ≤ 454 * (454 + 5) / 2 :=
  ⟨103769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ p : ℕ, Nat.Prime p ∧ (455 ^ 2 + 3 * 455 - 2) / 2 ≤ p ∧ p ≤ 455 * (455 + 5) / 2 :=
  ⟨104207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ p : ℕ, Nat.Prime p ∧ (456 ^ 2 + 3 * 456 - 2) / 2 ≤ p ∧ p ≤ 456 * (456 + 5) / 2 :=
  ⟨104651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ p : ℕ, Nat.Prime p ∧ (457 ^ 2 + 3 * 457 - 2) / 2 ≤ p ∧ p ≤ 457 * (457 + 5) / 2 :=
  ⟨105137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ p : ℕ, Nat.Prime p ∧ (458 ^ 2 + 3 * 458 - 2) / 2 ≤ p ∧ p ≤ 458 * (458 + 5) / 2 :=
  ⟨105601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ p : ℕ, Nat.Prime p ∧ (459 ^ 2 + 3 * 459 - 2) / 2 ≤ p ∧ p ≤ 459 * (459 + 5) / 2 :=
  ⟨106031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ p : ℕ, Nat.Prime p ∧ (460 ^ 2 + 3 * 460 - 2) / 2 ≤ p ∧ p ≤ 460 * (460 + 5) / 2 :=
  ⟨106501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ p : ℕ, Nat.Prime p ∧ (461 ^ 2 + 3 * 461 - 2) / 2 ≤ p ∧ p ≤ 461 * (461 + 5) / 2 :=
  ⟨106957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ p : ℕ, Nat.Prime p ∧ (462 ^ 2 + 3 * 462 - 2) / 2 ≤ p ∧ p ≤ 462 * (462 + 5) / 2 :=
  ⟨107441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ p : ℕ, Nat.Prime p ∧ (463 ^ 2 + 3 * 463 - 2) / 2 ≤ p ∧ p ≤ 463 * (463 + 5) / 2 :=
  ⟨107881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ p : ℕ, Nat.Prime p ∧ (464 ^ 2 + 3 * 464 - 2) / 2 ≤ p ∧ p ≤ 464 * (464 + 5) / 2 :=
  ⟨108343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ p : ℕ, Nat.Prime p ∧ (465 ^ 2 + 3 * 465 - 2) / 2 ≤ p ∧ p ≤ 465 * (465 + 5) / 2 :=
  ⟨108821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ p : ℕ, Nat.Prime p ∧ (466 ^ 2 + 3 * 466 - 2) / 2 ≤ p ∧ p ≤ 466 * (466 + 5) / 2 :=
  ⟨109279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ p : ℕ, Nat.Prime p ∧ (467 ^ 2 + 3 * 467 - 2) / 2 ≤ p ∧ p ≤ 467 * (467 + 5) / 2 :=
  ⟨109751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ p : ℕ, Nat.Prime p ∧ (468 ^ 2 + 3 * 468 - 2) / 2 ≤ p ∧ p ≤ 468 * (468 + 5) / 2 :=
  ⟨110221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ p : ℕ, Nat.Prime p ∧ (469 ^ 2 + 3 * 469 - 2) / 2 ≤ p ∧ p ≤ 469 * (469 + 5) / 2 :=
  ⟨110711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ p : ℕ, Nat.Prime p ∧ (470 ^ 2 + 3 * 470 - 2) / 2 ≤ p ∧ p ≤ 470 * (470 + 5) / 2 :=
  ⟨111187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ p : ℕ, Nat.Prime p ∧ (471 ^ 2 + 3 * 471 - 2) / 2 ≤ p ∧ p ≤ 471 * (471 + 5) / 2 :=
  ⟨111637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ p : ℕ, Nat.Prime p ∧ (472 ^ 2 + 3 * 472 - 2) / 2 ≤ p ∧ p ≤ 472 * (472 + 5) / 2 :=
  ⟨112103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ p : ℕ, Nat.Prime p ∧ (473 ^ 2 + 3 * 473 - 2) / 2 ≤ p ∧ p ≤ 473 * (473 + 5) / 2 :=
  ⟨112573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ p : ℕ, Nat.Prime p ∧ (474 ^ 2 + 3 * 474 - 2) / 2 ≤ p ∧ p ≤ 474 * (474 + 5) / 2 :=
  ⟨113051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ p : ℕ, Nat.Prime p ∧ (475 ^ 2 + 3 * 475 - 2) / 2 ≤ p ∧ p ≤ 475 * (475 + 5) / 2 :=
  ⟨113537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ p : ℕ, Nat.Prime p ∧ (476 ^ 2 + 3 * 476 - 2) / 2 ≤ p ∧ p ≤ 476 * (476 + 5) / 2 :=
  ⟨114001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ p : ℕ, Nat.Prime p ∧ (477 ^ 2 + 3 * 477 - 2) / 2 ≤ p ∧ p ≤ 477 * (477 + 5) / 2 :=
  ⟨114479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ p : ℕ, Nat.Prime p ∧ (478 ^ 2 + 3 * 478 - 2) / 2 ≤ p ∧ p ≤ 478 * (478 + 5) / 2 :=
  ⟨114967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ p : ℕ, Nat.Prime p ∧ (479 ^ 2 + 3 * 479 - 2) / 2 ≤ p ∧ p ≤ 479 * (479 + 5) / 2 :=
  ⟨115459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ p : ℕ, Nat.Prime p ∧ (480 ^ 2 + 3 * 480 - 2) / 2 ≤ p ∧ p ≤ 480 * (480 + 5) / 2 :=
  ⟨115931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ p : ℕ, Nat.Prime p ∧ (481 ^ 2 + 3 * 481 - 2) / 2 ≤ p ∧ p ≤ 481 * (481 + 5) / 2 :=
  ⟨116411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ p : ℕ, Nat.Prime p ∧ (482 ^ 2 + 3 * 482 - 2) / 2 ≤ p ∧ p ≤ 482 * (482 + 5) / 2 :=
  ⟨116903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ p : ℕ, Nat.Prime p ∧ (483 ^ 2 + 3 * 483 - 2) / 2 ≤ p ∧ p ≤ 483 * (483 + 5) / 2 :=
  ⟨117371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ p : ℕ, Nat.Prime p ∧ (484 ^ 2 + 3 * 484 - 2) / 2 ≤ p ∧ p ≤ 484 * (484 + 5) / 2 :=
  ⟨117877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ p : ℕ, Nat.Prime p ∧ (485 ^ 2 + 3 * 485 - 2) / 2 ≤ p ∧ p ≤ 485 * (485 + 5) / 2 :=
  ⟨118343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ p : ℕ, Nat.Prime p ∧ (486 ^ 2 + 3 * 486 - 2) / 2 ≤ p ∧ p ≤ 486 * (486 + 5) / 2 :=
  ⟨118831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ p : ℕ, Nat.Prime p ∧ (487 ^ 2 + 3 * 487 - 2) / 2 ≤ p ∧ p ≤ 487 * (487 + 5) / 2 :=
  ⟨119321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ p : ℕ, Nat.Prime p ∧ (488 ^ 2 + 3 * 488 - 2) / 2 ≤ p ∧ p ≤ 488 * (488 + 5) / 2 :=
  ⟨119809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ p : ℕ, Nat.Prime p ∧ (489 ^ 2 + 3 * 489 - 2) / 2 ≤ p ∧ p ≤ 489 * (489 + 5) / 2 :=
  ⟨120293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ p : ℕ, Nat.Prime p ∧ (490 ^ 2 + 3 * 490 - 2) / 2 ≤ p ∧ p ≤ 490 * (490 + 5) / 2 :=
  ⟨120811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ p : ℕ, Nat.Prime p ∧ (491 ^ 2 + 3 * 491 - 2) / 2 ≤ p ∧ p ≤ 491 * (491 + 5) / 2 :=
  ⟨121283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ p : ℕ, Nat.Prime p ∧ (492 ^ 2 + 3 * 492 - 2) / 2 ≤ p ∧ p ≤ 492 * (492 + 5) / 2 :=
  ⟨121787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ p : ℕ, Nat.Prime p ∧ (493 ^ 2 + 3 * 493 - 2) / 2 ≤ p ∧ p ≤ 493 * (493 + 5) / 2 :=
  ⟨122263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ p : ℕ, Nat.Prime p ∧ (494 ^ 2 + 3 * 494 - 2) / 2 ≤ p ∧ p ≤ 494 * (494 + 5) / 2 :=
  ⟨122761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ p : ℕ, Nat.Prime p ∧ (495 ^ 2 + 3 * 495 - 2) / 2 ≤ p ∧ p ≤ 495 * (495 + 5) / 2 :=
  ⟨123259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ p : ℕ, Nat.Prime p ∧ (496 ^ 2 + 3 * 496 - 2) / 2 ≤ p ∧ p ≤ 496 * (496 + 5) / 2 :=
  ⟨123757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ p : ℕ, Nat.Prime p ∧ (497 ^ 2 + 3 * 497 - 2) / 2 ≤ p ∧ p ≤ 497 * (497 + 5) / 2 :=
  ⟨124249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ p : ℕ, Nat.Prime p ∧ (498 ^ 2 + 3 * 498 - 2) / 2 ≤ p ∧ p ≤ 498 * (498 + 5) / 2 :=
  ⟨124753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ p : ℕ, Nat.Prime p ∧ (499 ^ 2 + 3 * 499 - 2) / 2 ≤ p ∧ p ≤ 499 * (499 + 5) / 2 :=
  ⟨125261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ p : ℕ, Nat.Prime p ∧ (500 ^ 2 + 3 * 500 - 2) / 2 ≤ p ∧ p ≤ 500 * (500 + 5) / 2 :=
  ⟨125753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ p : ℕ, Nat.Prime p ∧ (501 ^ 2 + 3 * 501 - 2) / 2 ≤ p ∧ p ≤ 501 * (501 + 5) / 2 :=
  ⟨126257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ p : ℕ, Nat.Prime p ∧ (502 ^ 2 + 3 * 502 - 2) / 2 ≤ p ∧ p ≤ 502 * (502 + 5) / 2 :=
  ⟨126757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ p : ℕ, Nat.Prime p ∧ (503 ^ 2 + 3 * 503 - 2) / 2 ≤ p ∧ p ≤ 503 * (503 + 5) / 2 :=
  ⟨127261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ p : ℕ, Nat.Prime p ∧ (504 ^ 2 + 3 * 504 - 2) / 2 ≤ p ∧ p ≤ 504 * (504 + 5) / 2 :=
  ⟨127763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ p : ℕ, Nat.Prime p ∧ (505 ^ 2 + 3 * 505 - 2) / 2 ≤ p ∧ p ≤ 505 * (505 + 5) / 2 :=
  ⟨128273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ p : ℕ, Nat.Prime p ∧ (506 ^ 2 + 3 * 506 - 2) / 2 ≤ p ∧ p ≤ 506 * (506 + 5) / 2 :=
  ⟨128813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ p : ℕ, Nat.Prime p ∧ (507 ^ 2 + 3 * 507 - 2) / 2 ≤ p ∧ p ≤ 507 * (507 + 5) / 2 :=
  ⟨129287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ p : ℕ, Nat.Prime p ∧ (508 ^ 2 + 3 * 508 - 2) / 2 ≤ p ∧ p ≤ 508 * (508 + 5) / 2 :=
  ⟨129793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ p : ℕ, Nat.Prime p ∧ (509 ^ 2 + 3 * 509 - 2) / 2 ≤ p ∧ p ≤ 509 * (509 + 5) / 2 :=
  ⟨130303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ p : ℕ, Nat.Prime p ∧ (510 ^ 2 + 3 * 510 - 2) / 2 ≤ p ∧ p ≤ 510 * (510 + 5) / 2 :=
  ⟨130817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ p : ℕ, Nat.Prime p ∧ (511 ^ 2 + 3 * 511 - 2) / 2 ≤ p ∧ p ≤ 511 * (511 + 5) / 2 :=
  ⟨131357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ p : ℕ, Nat.Prime p ∧ (512 ^ 2 + 3 * 512 - 2) / 2 ≤ p ∧ p ≤ 512 * (512 + 5) / 2 :=
  ⟨131839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ p : ℕ, Nat.Prime p ∧ (513 ^ 2 + 3 * 513 - 2) / 2 ≤ p ∧ p ≤ 513 * (513 + 5) / 2 :=
  ⟨132361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ p : ℕ, Nat.Prime p ∧ (514 ^ 2 + 3 * 514 - 2) / 2 ≤ p ∧ p ≤ 514 * (514 + 5) / 2 :=
  ⟨132887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ p : ℕ, Nat.Prime p ∧ (515 ^ 2 + 3 * 515 - 2) / 2 ≤ p ∧ p ≤ 515 * (515 + 5) / 2 :=
  ⟨133387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ p : ℕ, Nat.Prime p ∧ (516 ^ 2 + 3 * 516 - 2) / 2 ≤ p ∧ p ≤ 516 * (516 + 5) / 2 :=
  ⟨133919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ p : ℕ, Nat.Prime p ∧ (517 ^ 2 + 3 * 517 - 2) / 2 ≤ p ∧ p ≤ 517 * (517 + 5) / 2 :=
  ⟨134437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ p : ℕ, Nat.Prime p ∧ (518 ^ 2 + 3 * 518 - 2) / 2 ≤ p ∧ p ≤ 518 * (518 + 5) / 2 :=
  ⟨134947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ p : ℕ, Nat.Prime p ∧ (519 ^ 2 + 3 * 519 - 2) / 2 ≤ p ∧ p ≤ 519 * (519 + 5) / 2 :=
  ⟨135461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ p : ℕ, Nat.Prime p ∧ (520 ^ 2 + 3 * 520 - 2) / 2 ≤ p ∧ p ≤ 520 * (520 + 5) / 2 :=
  ⟨135979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_371_390 (j : ℕ) (hlo : 371 ≤ j) (hhi : j ≤ 390) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_391_410 (j : ℕ) (hlo : 391 ≤ j) (hhi : j ≤ 410) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_411_430 (j : ℕ) (hlo : 411 ≤ j) (hhi : j ≤ 430) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_431_450 (j : ℕ) (hlo : 431 ≤ j) (hhi : j ≤ 450) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_451_470 (j : ℕ) (hlo : 451 ≤ j) (hhi : j ≤ 470) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_471_490 (j : ℕ) (hlo : 471 ≤ j) (hhi : j ≤ 490) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
private theorem exists_block_491_510 (j : ℕ) (hlo : 491 ≤ j) (hhi : j ≤ 510) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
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
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
private theorem exists_block_511_520 (j : ℕ) (hlo : 511 ≤ j) (hhi : j ≤ 520) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520

private theorem exists_of_range (j : ℕ) (hn : 370 < j) (hN : j ≤ 520) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 391 with h391 | h391
  · exact exists_block_371_390 j (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h391)
  rcases Nat.lt_or_ge j 411 with h411 | h411
  · exact exists_block_391_410 j h391 (Nat.lt_succ_iff.mp h411)
  rcases Nat.lt_or_ge j 431 with h431 | h431
  · exact exists_block_411_430 j h411 (Nat.lt_succ_iff.mp h431)
  rcases Nat.lt_or_ge j 451 with h451 | h451
  · exact exists_block_431_450 j h431 (Nat.lt_succ_iff.mp h451)
  rcases Nat.lt_or_ge j 471 with h471 | h471
  · exact exists_block_451_470 j h451 (Nat.lt_succ_iff.mp h471)
  rcases Nat.lt_or_ge j 491 with h491 | h491
  · exact exists_block_471_490 j h471 (Nat.lt_succ_iff.mp h491)
  rcases Nat.lt_or_ge j 511 with h511 | h511
  · exact exists_block_491_510 j h491 (Nat.lt_succ_iff.mp h511)
  exact exists_block_511_520 j h511 hN

def H1 : Prop :=
  ∀ j : ℕ, 370 < j → j ≤ 520 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop :=
  ∀ j : ℕ, 520 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hj hN
  exact exists_of_range j hj hN

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hj
  rcases Nat.lt_or_ge 520 j with h | h
  · exact h2 j h
  · exact h1 j hj h

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1
