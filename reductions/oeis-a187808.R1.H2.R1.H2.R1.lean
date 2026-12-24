import OMAReductions.R_oeis_a187808_R1_H2_R1
import Mathlib

/-
  Every even n with 400 < n ≤ 700 has a witness k for A187808.
  The leftover is every n > 700.
-/

namespace OMA.R_oeis_a187808_R1_H2_R1_H2_R1

private theorem exists_401 (he : 401 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 401 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (401 * (401 - k) - 1).Prime ∧ (401 * (401 + k) - 1).Prime := by
  omega
private theorem exists_402 (_ : 402 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 402 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (402 * (402 - k) - 1).Prime ∧ (402 * (402 + k) - 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : 403 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 403 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (403 * (403 - k) - 1).Prime ∧ (403 * (403 + k) - 1).Prime := by
  omega
private theorem exists_404 (_ : 404 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 404 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (404 * (404 - k) - 1).Prime ∧ (404 * (404 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (he : 405 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 405 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (405 * (405 - k) - 1).Prime ∧ (405 * (405 + k) - 1).Prime := by
  omega
private theorem exists_406 (_ : 406 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 406 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (406 * (406 - k) - 1).Prime ∧ (406 * (406 + k) - 1).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (he : 407 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 407 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (407 * (407 - k) - 1).Prime ∧ (407 * (407 + k) - 1).Prime := by
  omega
private theorem exists_408 (_ : 408 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 408 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (408 * (408 - k) - 1).Prime ∧ (408 * (408 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : 409 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 409 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (409 * (409 - k) - 1).Prime ∧ (409 * (409 + k) - 1).Prime := by
  omega
private theorem exists_410 (_ : 410 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 410 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (410 * (410 - k) - 1).Prime ∧ (410 * (410 + k) - 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (he : 411 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 411 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (411 * (411 - k) - 1).Prime ∧ (411 * (411 + k) - 1).Prime := by
  omega
private theorem exists_412 (_ : 412 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 412 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (412 * (412 - k) - 1).Prime ∧ (412 * (412 + k) - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (he : 413 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 413 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (413 * (413 - k) - 1).Prime ∧ (413 * (413 + k) - 1).Prime := by
  omega
private theorem exists_414 (_ : 414 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 414 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (414 * (414 - k) - 1).Prime ∧ (414 * (414 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (he : 415 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 415 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (415 * (415 - k) - 1).Prime ∧ (415 * (415 + k) - 1).Prime := by
  omega
private theorem exists_416 (_ : 416 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 416 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (416 * (416 - k) - 1).Prime ∧ (416 * (416 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : 417 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 417 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (417 * (417 - k) - 1).Prime ∧ (417 * (417 + k) - 1).Prime := by
  omega
private theorem exists_418 (_ : 418 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 418 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (418 * (418 - k) - 1).Prime ∧ (418 * (418 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : 419 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 419 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (419 * (419 - k) - 1).Prime ∧ (419 * (419 + k) - 1).Prime := by
  omega
private theorem exists_420 (_ : 420 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 420 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (420 * (420 - k) - 1).Prime ∧ (420 * (420 + k) - 1).Prime :=
  ⟨88, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (he : 421 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 421 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (421 * (421 - k) - 1).Prime ∧ (421 * (421 + k) - 1).Prime := by
  omega
private theorem exists_422 (_ : 422 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 422 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (422 * (422 - k) - 1).Prime ∧ (422 * (422 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : 423 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 423 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (423 * (423 - k) - 1).Prime ∧ (423 * (423 + k) - 1).Prime := by
  omega
private theorem exists_424 (_ : 424 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 424 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (424 * (424 - k) - 1).Prime ∧ (424 * (424 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : 425 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 425 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (425 * (425 - k) - 1).Prime ∧ (425 * (425 + k) - 1).Prime := by
  omega
private theorem exists_426 (_ : 426 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 426 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (426 * (426 - k) - 1).Prime ∧ (426 * (426 + k) - 1).Prime :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (he : 427 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 427 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (427 * (427 - k) - 1).Prime ∧ (427 * (427 + k) - 1).Prime := by
  omega
private theorem exists_428 (_ : 428 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 428 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (428 * (428 - k) - 1).Prime ∧ (428 * (428 + k) - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (he : 429 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 429 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (429 * (429 - k) - 1).Prime ∧ (429 * (429 + k) - 1).Prime := by
  omega
private theorem exists_430 (_ : 430 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 430 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (430 * (430 - k) - 1).Prime ∧ (430 * (430 + k) - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (he : 431 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 431 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (431 * (431 - k) - 1).Prime ∧ (431 * (431 + k) - 1).Prime := by
  omega
private theorem exists_432 (_ : 432 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 432 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (432 * (432 - k) - 1).Prime ∧ (432 * (432 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 (he : 433 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 433 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (433 * (433 - k) - 1).Prime ∧ (433 * (433 + k) - 1).Prime := by
  omega
private theorem exists_434 (_ : 434 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 434 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (434 * (434 - k) - 1).Prime ∧ (434 * (434 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : 435 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 435 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (435 * (435 - k) - 1).Prime ∧ (435 * (435 + k) - 1).Prime := by
  omega
private theorem exists_436 (_ : 436 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 436 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (436 * (436 - k) - 1).Prime ∧ (436 * (436 + k) - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : 437 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 437 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (437 * (437 - k) - 1).Prime ∧ (437 * (437 + k) - 1).Prime := by
  omega
private theorem exists_438 (_ : 438 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 438 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (438 * (438 - k) - 1).Prime ∧ (438 * (438 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (he : 439 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 439 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (439 * (439 - k) - 1).Prime ∧ (439 * (439 + k) - 1).Prime := by
  omega
private theorem exists_440 (_ : 440 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 440 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (440 * (440 - k) - 1).Prime ∧ (440 * (440 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (he : 441 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 441 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (441 * (441 - k) - 1).Prime ∧ (441 * (441 + k) - 1).Prime := by
  omega
private theorem exists_442 (_ : 442 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 442 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (442 * (442 - k) - 1).Prime ∧ (442 * (442 + k) - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (he : 443 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 443 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (443 * (443 - k) - 1).Prime ∧ (443 * (443 + k) - 1).Prime := by
  omega
private theorem exists_444 (_ : 444 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 444 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (444 * (444 - k) - 1).Prime ∧ (444 * (444 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (he : 445 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 445 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (445 * (445 - k) - 1).Prime ∧ (445 * (445 + k) - 1).Prime := by
  omega
private theorem exists_446 (_ : 446 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 446 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (446 * (446 - k) - 1).Prime ∧ (446 * (446 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : 447 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 447 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (447 * (447 - k) - 1).Prime ∧ (447 * (447 + k) - 1).Prime := by
  omega
private theorem exists_448 (_ : 448 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 448 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (448 * (448 - k) - 1).Prime ∧ (448 * (448 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : 449 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 449 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (449 * (449 - k) - 1).Prime ∧ (449 * (449 + k) - 1).Prime := by
  omega
private theorem exists_450 (_ : 450 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 450 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (450 * (450 - k) - 1).Prime ∧ (450 * (450 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : 451 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 451 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (451 * (451 - k) - 1).Prime ∧ (451 * (451 + k) - 1).Prime := by
  omega
private theorem exists_452 (_ : 452 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 452 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (452 * (452 - k) - 1).Prime ∧ (452 * (452 + k) - 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : 453 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 453 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (453 * (453 - k) - 1).Prime ∧ (453 * (453 + k) - 1).Prime := by
  omega
private theorem exists_454 (_ : 454 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 454 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (454 * (454 - k) - 1).Prime ∧ (454 * (454 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_455 (he : 455 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 455 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (455 * (455 - k) - 1).Prime ∧ (455 * (455 + k) - 1).Prime := by
  omega
private theorem exists_456 (_ : 456 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 456 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (456 * (456 - k) - 1).Prime ∧ (456 * (456 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_457 (he : 457 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 457 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (457 * (457 - k) - 1).Prime ∧ (457 * (457 + k) - 1).Prime := by
  omega
private theorem exists_458 (_ : 458 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 458 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (458 * (458 - k) - 1).Prime ∧ (458 * (458 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : 459 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 459 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (459 * (459 - k) - 1).Prime ∧ (459 * (459 + k) - 1).Prime := by
  omega
private theorem exists_460 (_ : 460 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 460 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (460 * (460 - k) - 1).Prime ∧ (460 * (460 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (he : 461 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 461 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (461 * (461 - k) - 1).Prime ∧ (461 * (461 + k) - 1).Prime := by
  omega
private theorem exists_462 (_ : 462 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 462 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (462 * (462 - k) - 1).Prime ∧ (462 * (462 + k) - 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : 463 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 463 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (463 * (463 - k) - 1).Prime ∧ (463 * (463 + k) - 1).Prime := by
  omega
private theorem exists_464 (_ : 464 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 464 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (464 * (464 - k) - 1).Prime ∧ (464 * (464 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (he : 465 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 465 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (465 * (465 - k) - 1).Prime ∧ (465 * (465 + k) - 1).Prime := by
  omega
private theorem exists_466 (_ : 466 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 466 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (466 * (466 - k) - 1).Prime ∧ (466 * (466 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (he : 467 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 467 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (467 * (467 - k) - 1).Prime ∧ (467 * (467 + k) - 1).Prime := by
  omega
private theorem exists_468 (_ : 468 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 468 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (468 * (468 - k) - 1).Prime ∧ (468 * (468 + k) - 1).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (he : 469 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 469 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (469 * (469 - k) - 1).Prime ∧ (469 * (469 + k) - 1).Prime := by
  omega
private theorem exists_470 (_ : 470 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 470 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (470 * (470 - k) - 1).Prime ∧ (470 * (470 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (he : 471 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 471 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (471 * (471 - k) - 1).Prime ∧ (471 * (471 + k) - 1).Prime := by
  omega
private theorem exists_472 (_ : 472 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 472 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (472 * (472 - k) - 1).Prime ∧ (472 * (472 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : 473 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 473 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (473 * (473 - k) - 1).Prime ∧ (473 * (473 + k) - 1).Prime := by
  omega
private theorem exists_474 (_ : 474 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 474 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (474 * (474 - k) - 1).Prime ∧ (474 * (474 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 (he : 475 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 475 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (475 * (475 - k) - 1).Prime ∧ (475 * (475 + k) - 1).Prime := by
  omega
private theorem exists_476 (_ : 476 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 476 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (476 * (476 - k) - 1).Prime ∧ (476 * (476 + k) - 1).Prime :=
  ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (he : 477 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 477 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (477 * (477 - k) - 1).Prime ∧ (477 * (477 + k) - 1).Prime := by
  omega
private theorem exists_478 (_ : 478 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 478 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (478 * (478 - k) - 1).Prime ∧ (478 * (478 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : 479 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 479 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (479 * (479 - k) - 1).Prime ∧ (479 * (479 + k) - 1).Prime := by
  omega
private theorem exists_480 (_ : 480 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 480 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (480 * (480 - k) - 1).Prime ∧ (480 * (480 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : 481 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 481 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (481 * (481 - k) - 1).Prime ∧ (481 * (481 + k) - 1).Prime := by
  omega
private theorem exists_482 (_ : 482 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 482 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (482 * (482 - k) - 1).Prime ∧ (482 * (482 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : 483 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 483 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (483 * (483 - k) - 1).Prime ∧ (483 * (483 + k) - 1).Prime := by
  omega
private theorem exists_484 (_ : 484 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 484 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (484 * (484 - k) - 1).Prime ∧ (484 * (484 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 (he : 485 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 485 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (485 * (485 - k) - 1).Prime ∧ (485 * (485 + k) - 1).Prime := by
  omega
private theorem exists_486 (_ : 486 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 486 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (486 * (486 - k) - 1).Prime ∧ (486 * (486 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 (he : 487 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 487 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (487 * (487 - k) - 1).Prime ∧ (487 * (487 + k) - 1).Prime := by
  omega
private theorem exists_488 (_ : 488 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 488 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (488 * (488 - k) - 1).Prime ∧ (488 * (488 + k) - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (he : 489 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 489 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (489 * (489 - k) - 1).Prime ∧ (489 * (489 + k) - 1).Prime := by
  omega
private theorem exists_490 (_ : 490 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 490 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (490 * (490 - k) - 1).Prime ∧ (490 * (490 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : 491 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 491 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (491 * (491 - k) - 1).Prime ∧ (491 * (491 + k) - 1).Prime := by
  omega
private theorem exists_492 (_ : 492 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 492 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (492 * (492 - k) - 1).Prime ∧ (492 * (492 + k) - 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 (he : 493 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 493 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (493 * (493 - k) - 1).Prime ∧ (493 * (493 + k) - 1).Prime := by
  omega
private theorem exists_494 (_ : 494 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 494 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (494 * (494 - k) - 1).Prime ∧ (494 * (494 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : 495 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 495 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (495 * (495 - k) - 1).Prime ∧ (495 * (495 + k) - 1).Prime := by
  omega
private theorem exists_496 (_ : 496 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 496 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (496 * (496 - k) - 1).Prime ∧ (496 * (496 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 (he : 497 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 497 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (497 * (497 - k) - 1).Prime ∧ (497 * (497 + k) - 1).Prime := by
  omega
private theorem exists_498 (_ : 498 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 498 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (498 * (498 - k) - 1).Prime ∧ (498 * (498 + k) - 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (he : 499 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 499 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (499 * (499 - k) - 1).Prime ∧ (499 * (499 + k) - 1).Prime := by
  omega
private theorem exists_500 (_ : 500 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 500 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (500 * (500 - k) - 1).Prime ∧ (500 * (500 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 (he : 501 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 501 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (501 * (501 - k) - 1).Prime ∧ (501 * (501 + k) - 1).Prime := by
  omega
private theorem exists_502 (_ : 502 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 502 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (502 * (502 - k) - 1).Prime ∧ (502 * (502 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : 503 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 503 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (503 * (503 - k) - 1).Prime ∧ (503 * (503 + k) - 1).Prime := by
  omega
private theorem exists_504 (_ : 504 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 504 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (504 * (504 - k) - 1).Prime ∧ (504 * (504 + k) - 1).Prime :=
  ⟨272, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : 505 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 505 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (505 * (505 - k) - 1).Prime ∧ (505 * (505 + k) - 1).Prime := by
  omega
private theorem exists_506 (_ : 506 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 506 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (506 * (506 - k) - 1).Prime ∧ (506 * (506 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : 507 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 507 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (507 * (507 - k) - 1).Prime ∧ (507 * (507 + k) - 1).Prime := by
  omega
private theorem exists_508 (_ : 508 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 508 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (508 * (508 - k) - 1).Prime ∧ (508 * (508 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : 509 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 509 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (509 * (509 - k) - 1).Prime ∧ (509 * (509 + k) - 1).Prime := by
  omega
private theorem exists_510 (_ : 510 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 510 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (510 * (510 - k) - 1).Prime ∧ (510 * (510 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (he : 511 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 511 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (511 * (511 - k) - 1).Prime ∧ (511 * (511 + k) - 1).Prime := by
  omega
private theorem exists_512 (_ : 512 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 512 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (512 * (512 - k) - 1).Prime ∧ (512 * (512 + k) - 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : 513 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 513 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (513 * (513 - k) - 1).Prime ∧ (513 * (513 + k) - 1).Prime := by
  omega
private theorem exists_514 (_ : 514 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 514 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (514 * (514 - k) - 1).Prime ∧ (514 * (514 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : 515 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 515 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (515 * (515 - k) - 1).Prime ∧ (515 * (515 + k) - 1).Prime := by
  omega
private theorem exists_516 (_ : 516 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 516 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (516 * (516 - k) - 1).Prime ∧ (516 * (516 + k) - 1).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (he : 517 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 517 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (517 * (517 - k) - 1).Prime ∧ (517 * (517 + k) - 1).Prime := by
  omega
private theorem exists_518 (_ : 518 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 518 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (518 * (518 - k) - 1).Prime ∧ (518 * (518 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : 519 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 519 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (519 * (519 - k) - 1).Prime ∧ (519 * (519 + k) - 1).Prime := by
  omega
private theorem exists_520 (_ : 520 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 520 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (520 * (520 - k) - 1).Prime ∧ (520 * (520 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (he : 521 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 521 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (521 * (521 - k) - 1).Prime ∧ (521 * (521 + k) - 1).Prime := by
  omega
private theorem exists_522 (_ : 522 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 522 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (522 * (522 - k) - 1).Prime ∧ (522 * (522 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : 523 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 523 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (523 * (523 - k) - 1).Prime ∧ (523 * (523 + k) - 1).Prime := by
  omega
private theorem exists_524 (_ : 524 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 524 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (524 * (524 - k) - 1).Prime ∧ (524 * (524 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : 525 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 525 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (525 * (525 - k) - 1).Prime ∧ (525 * (525 + k) - 1).Prime := by
  omega
private theorem exists_526 (_ : 526 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 526 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (526 * (526 - k) - 1).Prime ∧ (526 * (526 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : 527 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 527 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (527 * (527 - k) - 1).Prime ∧ (527 * (527 + k) - 1).Prime := by
  omega
private theorem exists_528 (_ : 528 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 528 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (528 * (528 - k) - 1).Prime ∧ (528 * (528 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : 529 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 529 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (529 * (529 - k) - 1).Prime ∧ (529 * (529 + k) - 1).Prime := by
  omega
private theorem exists_530 (_ : 530 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 530 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (530 * (530 - k) - 1).Prime ∧ (530 * (530 + k) - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : 531 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 531 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (531 * (531 - k) - 1).Prime ∧ (531 * (531 + k) - 1).Prime := by
  omega
private theorem exists_532 (_ : 532 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 532 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (532 * (532 - k) - 1).Prime ∧ (532 * (532 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (he : 533 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 533 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (533 * (533 - k) - 1).Prime ∧ (533 * (533 + k) - 1).Prime := by
  omega
private theorem exists_534 (_ : 534 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 534 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (534 * (534 - k) - 1).Prime ∧ (534 * (534 + k) - 1).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : 535 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 535 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (535 * (535 - k) - 1).Prime ∧ (535 * (535 + k) - 1).Prime := by
  omega
private theorem exists_536 (_ : 536 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 536 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (536 * (536 - k) - 1).Prime ∧ (536 * (536 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : 537 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 537 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (537 * (537 - k) - 1).Prime ∧ (537 * (537 + k) - 1).Prime := by
  omega
private theorem exists_538 (_ : 538 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 538 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (538 * (538 - k) - 1).Prime ∧ (538 * (538 + k) - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : 539 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 539 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (539 * (539 - k) - 1).Prime ∧ (539 * (539 + k) - 1).Prime := by
  omega
private theorem exists_540 (_ : 540 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 540 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (540 * (540 - k) - 1).Prime ∧ (540 * (540 + k) - 1).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : 541 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 541 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (541 * (541 - k) - 1).Prime ∧ (541 * (541 + k) - 1).Prime := by
  omega
private theorem exists_542 (_ : 542 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 542 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (542 * (542 - k) - 1).Prime ∧ (542 * (542 + k) - 1).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : 543 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 543 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (543 * (543 - k) - 1).Prime ∧ (543 * (543 + k) - 1).Prime := by
  omega
private theorem exists_544 (_ : 544 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 544 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (544 * (544 - k) - 1).Prime ∧ (544 * (544 + k) - 1).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : 545 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 545 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (545 * (545 - k) - 1).Prime ∧ (545 * (545 + k) - 1).Prime := by
  omega
private theorem exists_546 (_ : 546 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 546 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (546 * (546 - k) - 1).Prime ∧ (546 * (546 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (he : 547 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 547 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (547 * (547 - k) - 1).Prime ∧ (547 * (547 + k) - 1).Prime := by
  omega
private theorem exists_548 (_ : 548 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 548 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (548 * (548 - k) - 1).Prime ∧ (548 * (548 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : 549 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 549 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (549 * (549 - k) - 1).Prime ∧ (549 * (549 + k) - 1).Prime := by
  omega
private theorem exists_550 (_ : 550 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 550 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (550 * (550 - k) - 1).Prime ∧ (550 * (550 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : 551 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 551 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (551 * (551 - k) - 1).Prime ∧ (551 * (551 + k) - 1).Prime := by
  omega
private theorem exists_552 (_ : 552 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 552 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (552 * (552 - k) - 1).Prime ∧ (552 * (552 + k) - 1).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : 553 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 553 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (553 * (553 - k) - 1).Prime ∧ (553 * (553 + k) - 1).Prime := by
  omega
private theorem exists_554 (_ : 554 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 554 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (554 * (554 - k) - 1).Prime ∧ (554 * (554 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : 555 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 555 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (555 * (555 - k) - 1).Prime ∧ (555 * (555 + k) - 1).Prime := by
  omega
private theorem exists_556 (_ : 556 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 556 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (556 * (556 - k) - 1).Prime ∧ (556 * (556 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : 557 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 557 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (557 * (557 - k) - 1).Prime ∧ (557 * (557 + k) - 1).Prime := by
  omega
private theorem exists_558 (_ : 558 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 558 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (558 * (558 - k) - 1).Prime ∧ (558 * (558 + k) - 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : 559 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 559 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (559 * (559 - k) - 1).Prime ∧ (559 * (559 + k) - 1).Prime := by
  omega
private theorem exists_560 (_ : 560 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 560 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (560 * (560 - k) - 1).Prime ∧ (560 * (560 + k) - 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : 561 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 561 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (561 * (561 - k) - 1).Prime ∧ (561 * (561 + k) - 1).Prime := by
  omega
private theorem exists_562 (_ : 562 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 562 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (562 * (562 - k) - 1).Prime ∧ (562 * (562 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : 563 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 563 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (563 * (563 - k) - 1).Prime ∧ (563 * (563 + k) - 1).Prime := by
  omega
private theorem exists_564 (_ : 564 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 564 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (564 * (564 - k) - 1).Prime ∧ (564 * (564 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (he : 565 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 565 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (565 * (565 - k) - 1).Prime ∧ (565 * (565 + k) - 1).Prime := by
  omega
private theorem exists_566 (_ : 566 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 566 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (566 * (566 - k) - 1).Prime ∧ (566 * (566 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : 567 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 567 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (567 * (567 - k) - 1).Prime ∧ (567 * (567 + k) - 1).Prime := by
  omega
private theorem exists_568 (_ : 568 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 568 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (568 * (568 - k) - 1).Prime ∧ (568 * (568 + k) - 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : 569 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 569 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (569 * (569 - k) - 1).Prime ∧ (569 * (569 + k) - 1).Prime := by
  omega
private theorem exists_570 (_ : 570 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 570 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (570 * (570 - k) - 1).Prime ∧ (570 * (570 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : 571 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 571 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (571 * (571 - k) - 1).Prime ∧ (571 * (571 + k) - 1).Prime := by
  omega
private theorem exists_572 (_ : 572 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 572 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (572 * (572 - k) - 1).Prime ∧ (572 * (572 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : 573 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 573 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (573 * (573 - k) - 1).Prime ∧ (573 * (573 + k) - 1).Prime := by
  omega
private theorem exists_574 (_ : 574 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 574 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (574 * (574 - k) - 1).Prime ∧ (574 * (574 + k) - 1).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : 575 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 575 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (575 * (575 - k) - 1).Prime ∧ (575 * (575 + k) - 1).Prime := by
  omega
private theorem exists_576 (_ : 576 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 576 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (576 * (576 - k) - 1).Prime ∧ (576 * (576 + k) - 1).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (he : 577 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 577 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (577 * (577 - k) - 1).Prime ∧ (577 * (577 + k) - 1).Prime := by
  omega
private theorem exists_578 (_ : 578 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 578 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (578 * (578 - k) - 1).Prime ∧ (578 * (578 + k) - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : 579 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 579 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (579 * (579 - k) - 1).Prime ∧ (579 * (579 + k) - 1).Prime := by
  omega
private theorem exists_580 (_ : 580 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 580 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (580 * (580 - k) - 1).Prime ∧ (580 * (580 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : 581 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 581 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (581 * (581 - k) - 1).Prime ∧ (581 * (581 + k) - 1).Prime := by
  omega
private theorem exists_582 (_ : 582 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 582 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (582 * (582 - k) - 1).Prime ∧ (582 * (582 + k) - 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (he : 583 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 583 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (583 * (583 - k) - 1).Prime ∧ (583 * (583 + k) - 1).Prime := by
  omega
private theorem exists_584 (_ : 584 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 584 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (584 * (584 - k) - 1).Prime ∧ (584 * (584 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : 585 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 585 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (585 * (585 - k) - 1).Prime ∧ (585 * (585 + k) - 1).Prime := by
  omega
private theorem exists_586 (_ : 586 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 586 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (586 * (586 - k) - 1).Prime ∧ (586 * (586 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (he : 587 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 587 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (587 * (587 - k) - 1).Prime ∧ (587 * (587 + k) - 1).Prime := by
  omega
private theorem exists_588 (_ : 588 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 588 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (588 * (588 - k) - 1).Prime ∧ (588 * (588 + k) - 1).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : 589 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 589 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (589 * (589 - k) - 1).Prime ∧ (589 * (589 + k) - 1).Prime := by
  omega
private theorem exists_590 (_ : 590 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 590 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (590 * (590 - k) - 1).Prime ∧ (590 * (590 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (he : 591 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 591 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (591 * (591 - k) - 1).Prime ∧ (591 * (591 + k) - 1).Prime := by
  omega
private theorem exists_592 (_ : 592 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 592 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (592 * (592 - k) - 1).Prime ∧ (592 * (592 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : 593 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 593 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (593 * (593 - k) - 1).Prime ∧ (593 * (593 + k) - 1).Prime := by
  omega
private theorem exists_594 (_ : 594 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 594 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (594 * (594 - k) - 1).Prime ∧ (594 * (594 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (he : 595 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 595 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (595 * (595 - k) - 1).Prime ∧ (595 * (595 + k) - 1).Prime := by
  omega
private theorem exists_596 (_ : 596 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 596 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (596 * (596 - k) - 1).Prime ∧ (596 * (596 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (he : 597 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 597 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (597 * (597 - k) - 1).Prime ∧ (597 * (597 + k) - 1).Prime := by
  omega
private theorem exists_598 (_ : 598 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 598 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (598 * (598 - k) - 1).Prime ∧ (598 * (598 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : 599 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 599 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (599 * (599 - k) - 1).Prime ∧ (599 * (599 + k) - 1).Prime := by
  omega
private theorem exists_600 (_ : 600 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 600 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (600 * (600 - k) - 1).Prime ∧ (600 * (600 + k) - 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (he : 601 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 601 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (601 * (601 - k) - 1).Prime ∧ (601 * (601 + k) - 1).Prime := by
  omega
private theorem exists_602 (_ : 602 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 602 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (602 * (602 - k) - 1).Prime ∧ (602 * (602 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : 603 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 603 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (603 * (603 - k) - 1).Prime ∧ (603 * (603 + k) - 1).Prime := by
  omega
private theorem exists_604 (_ : 604 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 604 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (604 * (604 - k) - 1).Prime ∧ (604 * (604 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : 605 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 605 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (605 * (605 - k) - 1).Prime ∧ (605 * (605 + k) - 1).Prime := by
  omega
private theorem exists_606 (_ : 606 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 606 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (606 * (606 - k) - 1).Prime ∧ (606 * (606 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (he : 607 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 607 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (607 * (607 - k) - 1).Prime ∧ (607 * (607 + k) - 1).Prime := by
  omega
private theorem exists_608 (_ : 608 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 608 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (608 * (608 - k) - 1).Prime ∧ (608 * (608 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (he : 609 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 609 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (609 * (609 - k) - 1).Prime ∧ (609 * (609 + k) - 1).Prime := by
  omega
private theorem exists_610 (_ : 610 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 610 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (610 * (610 - k) - 1).Prime ∧ (610 * (610 + k) - 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : 611 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 611 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (611 * (611 - k) - 1).Prime ∧ (611 * (611 + k) - 1).Prime := by
  omega
private theorem exists_612 (_ : 612 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 612 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (612 * (612 - k) - 1).Prime ∧ (612 * (612 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (he : 613 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 613 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (613 * (613 - k) - 1).Prime ∧ (613 * (613 + k) - 1).Prime := by
  omega
private theorem exists_614 (_ : 614 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 614 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (614 * (614 - k) - 1).Prime ∧ (614 * (614 + k) - 1).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (he : 615 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 615 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (615 * (615 - k) - 1).Prime ∧ (615 * (615 + k) - 1).Prime := by
  omega
private theorem exists_616 (_ : 616 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 616 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (616 * (616 - k) - 1).Prime ∧ (616 * (616 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (he : 617 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 617 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (617 * (617 - k) - 1).Prime ∧ (617 * (617 + k) - 1).Prime := by
  omega
private theorem exists_618 (_ : 618 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 618 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (618 * (618 - k) - 1).Prime ∧ (618 * (618 + k) - 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (he : 619 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 619 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (619 * (619 - k) - 1).Prime ∧ (619 * (619 + k) - 1).Prime := by
  omega
private theorem exists_620 (_ : 620 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 620 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (620 * (620 - k) - 1).Prime ∧ (620 * (620 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : 621 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 621 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (621 * (621 - k) - 1).Prime ∧ (621 * (621 + k) - 1).Prime := by
  omega
private theorem exists_622 (_ : 622 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 622 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (622 * (622 - k) - 1).Prime ∧ (622 * (622 + k) - 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : 623 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 623 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (623 * (623 - k) - 1).Prime ∧ (623 * (623 + k) - 1).Prime := by
  omega
private theorem exists_624 (_ : 624 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 624 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (624 * (624 - k) - 1).Prime ∧ (624 * (624 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (he : 625 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 625 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (625 * (625 - k) - 1).Prime ∧ (625 * (625 + k) - 1).Prime := by
  omega
private theorem exists_626 (_ : 626 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 626 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (626 * (626 - k) - 1).Prime ∧ (626 * (626 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : 627 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 627 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (627 * (627 - k) - 1).Prime ∧ (627 * (627 + k) - 1).Prime := by
  omega
private theorem exists_628 (_ : 628 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 628 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (628 * (628 - k) - 1).Prime ∧ (628 * (628 + k) - 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : 629 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 629 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (629 * (629 - k) - 1).Prime ∧ (629 * (629 + k) - 1).Prime := by
  omega
private theorem exists_630 (_ : 630 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 630 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (630 * (630 - k) - 1).Prime ∧ (630 * (630 + k) - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (he : 631 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 631 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (631 * (631 - k) - 1).Prime ∧ (631 * (631 + k) - 1).Prime := by
  omega
private theorem exists_632 (_ : 632 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 632 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (632 * (632 - k) - 1).Prime ∧ (632 * (632 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : 633 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 633 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (633 * (633 - k) - 1).Prime ∧ (633 * (633 + k) - 1).Prime := by
  omega
private theorem exists_634 (_ : 634 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 634 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (634 * (634 - k) - 1).Prime ∧ (634 * (634 + k) - 1).Prime :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : 635 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 635 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (635 * (635 - k) - 1).Prime ∧ (635 * (635 + k) - 1).Prime := by
  omega
private theorem exists_636 (_ : 636 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 636 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (636 * (636 - k) - 1).Prime ∧ (636 * (636 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : 637 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 637 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (637 * (637 - k) - 1).Prime ∧ (637 * (637 + k) - 1).Prime := by
  omega
private theorem exists_638 (_ : 638 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 638 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (638 * (638 - k) - 1).Prime ∧ (638 * (638 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (he : 639 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 639 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (639 * (639 - k) - 1).Prime ∧ (639 * (639 + k) - 1).Prime := by
  omega
private theorem exists_640 (_ : 640 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 640 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (640 * (640 - k) - 1).Prime ∧ (640 * (640 + k) - 1).Prime :=
  ⟨230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (he : 641 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 641 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (641 * (641 - k) - 1).Prime ∧ (641 * (641 + k) - 1).Prime := by
  omega
private theorem exists_642 (_ : 642 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 642 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (642 * (642 - k) - 1).Prime ∧ (642 * (642 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (he : 643 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 643 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (643 * (643 - k) - 1).Prime ∧ (643 * (643 + k) - 1).Prime := by
  omega
private theorem exists_644 (_ : 644 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 644 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (644 * (644 - k) - 1).Prime ∧ (644 * (644 + k) - 1).Prime :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (he : 645 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 645 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (645 * (645 - k) - 1).Prime ∧ (645 * (645 + k) - 1).Prime := by
  omega
private theorem exists_646 (_ : 646 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 646 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (646 * (646 - k) - 1).Prime ∧ (646 * (646 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (he : 647 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 647 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (647 * (647 - k) - 1).Prime ∧ (647 * (647 + k) - 1).Prime := by
  omega
private theorem exists_648 (_ : 648 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 648 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (648 * (648 - k) - 1).Prime ∧ (648 * (648 + k) - 1).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (he : 649 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 649 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (649 * (649 - k) - 1).Prime ∧ (649 * (649 + k) - 1).Prime := by
  omega
private theorem exists_650 (_ : 650 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 650 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (650 * (650 - k) - 1).Prime ∧ (650 * (650 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (he : 651 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 651 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (651 * (651 - k) - 1).Prime ∧ (651 * (651 + k) - 1).Prime := by
  omega
private theorem exists_652 (_ : 652 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 652 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (652 * (652 - k) - 1).Prime ∧ (652 * (652 + k) - 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (he : 653 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 653 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (653 * (653 - k) - 1).Prime ∧ (653 * (653 + k) - 1).Prime := by
  omega
private theorem exists_654 (_ : 654 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 654 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (654 * (654 - k) - 1).Prime ∧ (654 * (654 + k) - 1).Prime :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (he : 655 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 655 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (655 * (655 - k) - 1).Prime ∧ (655 * (655 + k) - 1).Prime := by
  omega
private theorem exists_656 (_ : 656 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 656 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (656 * (656 - k) - 1).Prime ∧ (656 * (656 + k) - 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (he : 657 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 657 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (657 * (657 - k) - 1).Prime ∧ (657 * (657 + k) - 1).Prime := by
  omega
private theorem exists_658 (_ : 658 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 658 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (658 * (658 - k) - 1).Prime ∧ (658 * (658 + k) - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (he : 659 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 659 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (659 * (659 - k) - 1).Prime ∧ (659 * (659 + k) - 1).Prime := by
  omega
private theorem exists_660 (_ : 660 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 660 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (660 * (660 - k) - 1).Prime ∧ (660 * (660 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (he : 661 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 661 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (661 * (661 - k) - 1).Prime ∧ (661 * (661 + k) - 1).Prime := by
  omega
private theorem exists_662 (_ : 662 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 662 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (662 * (662 - k) - 1).Prime ∧ (662 * (662 + k) - 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (he : 663 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 663 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (663 * (663 - k) - 1).Prime ∧ (663 * (663 + k) - 1).Prime := by
  omega
private theorem exists_664 (_ : 664 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 664 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (664 * (664 - k) - 1).Prime ∧ (664 * (664 + k) - 1).Prime :=
  ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (he : 665 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 665 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (665 * (665 - k) - 1).Prime ∧ (665 * (665 + k) - 1).Prime := by
  omega
private theorem exists_666 (_ : 666 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 666 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (666 * (666 - k) - 1).Prime ∧ (666 * (666 + k) - 1).Prime :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (he : 667 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 667 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (667 * (667 - k) - 1).Prime ∧ (667 * (667 + k) - 1).Prime := by
  omega
private theorem exists_668 (_ : 668 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 668 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (668 * (668 - k) - 1).Prime ∧ (668 * (668 + k) - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (he : 669 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 669 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (669 * (669 - k) - 1).Prime ∧ (669 * (669 + k) - 1).Prime := by
  omega
private theorem exists_670 (_ : 670 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 670 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (670 * (670 - k) - 1).Prime ∧ (670 * (670 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (he : 671 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 671 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (671 * (671 - k) - 1).Prime ∧ (671 * (671 + k) - 1).Prime := by
  omega
private theorem exists_672 (_ : 672 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 672 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (672 * (672 - k) - 1).Prime ∧ (672 * (672 + k) - 1).Prime :=
  ⟨130, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (he : 673 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 673 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (673 * (673 - k) - 1).Prime ∧ (673 * (673 + k) - 1).Prime := by
  omega
private theorem exists_674 (_ : 674 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 674 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (674 * (674 - k) - 1).Prime ∧ (674 * (674 + k) - 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (he : 675 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 675 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (675 * (675 - k) - 1).Prime ∧ (675 * (675 + k) - 1).Prime := by
  omega
private theorem exists_676 (_ : 676 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 676 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (676 * (676 - k) - 1).Prime ∧ (676 * (676 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (he : 677 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 677 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (677 * (677 - k) - 1).Prime ∧ (677 * (677 + k) - 1).Prime := by
  omega
private theorem exists_678 (_ : 678 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 678 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (678 * (678 - k) - 1).Prime ∧ (678 * (678 + k) - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (he : 679 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 679 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (679 * (679 - k) - 1).Prime ∧ (679 * (679 + k) - 1).Prime := by
  omega
private theorem exists_680 (_ : 680 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 680 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (680 * (680 - k) - 1).Prime ∧ (680 * (680 + k) - 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (he : 681 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 681 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (681 * (681 - k) - 1).Prime ∧ (681 * (681 + k) - 1).Prime := by
  omega
private theorem exists_682 (_ : 682 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 682 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (682 * (682 - k) - 1).Prime ∧ (682 * (682 + k) - 1).Prime :=
  ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (he : 683 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 683 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (683 * (683 - k) - 1).Prime ∧ (683 * (683 + k) - 1).Prime := by
  omega
private theorem exists_684 (_ : 684 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 684 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (684 * (684 - k) - 1).Prime ∧ (684 * (684 + k) - 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (he : 685 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 685 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (685 * (685 - k) - 1).Prime ∧ (685 * (685 + k) - 1).Prime := by
  omega
private theorem exists_686 (_ : 686 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 686 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (686 * (686 - k) - 1).Prime ∧ (686 * (686 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (he : 687 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 687 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (687 * (687 - k) - 1).Prime ∧ (687 * (687 + k) - 1).Prime := by
  omega
private theorem exists_688 (_ : 688 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 688 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (688 * (688 - k) - 1).Prime ∧ (688 * (688 + k) - 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (he : 689 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 689 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (689 * (689 - k) - 1).Prime ∧ (689 * (689 + k) - 1).Prime := by
  omega
private theorem exists_690 (_ : 690 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 690 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (690 * (690 - k) - 1).Prime ∧ (690 * (690 + k) - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (he : 691 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 691 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (691 * (691 - k) - 1).Prime ∧ (691 * (691 + k) - 1).Prime := by
  omega
private theorem exists_692 (_ : 692 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 692 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (692 * (692 - k) - 1).Prime ∧ (692 * (692 + k) - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (he : 693 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 693 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (693 * (693 - k) - 1).Prime ∧ (693 * (693 + k) - 1).Prime := by
  omega
private theorem exists_694 (_ : 694 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 694 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (694 * (694 - k) - 1).Prime ∧ (694 * (694 + k) - 1).Prime :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (he : 695 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 695 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (695 * (695 - k) - 1).Prime ∧ (695 * (695 + k) - 1).Prime := by
  omega
private theorem exists_696 (_ : 696 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 696 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (696 * (696 - k) - 1).Prime ∧ (696 * (696 + k) - 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (he : 697 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 697 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (697 * (697 - k) - 1).Prime ∧ (697 * (697 + k) - 1).Prime := by
  omega
private theorem exists_698 (_ : 698 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 698 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (698 * (698 - k) - 1).Prime ∧ (698 * (698 + k) - 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (he : 699 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 699 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (699 * (699 - k) - 1).Prime ∧ (699 * (699 + k) - 1).Prime := by
  omega
private theorem exists_700 (_ : 700 % 2 = 0) : ∃ k : ℕ, 0 < k ∧ k < 700 ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (700 * (700 - k) - 1).Prime ∧ (700 * (700 + k) - 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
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
private theorem exists_block_441_460 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 460) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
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
  · exact exists_451 he
  · exact exists_452 he
  · exact exists_453 he
  · exact exists_454 he
  · exact exists_455 he
  · exact exists_456 he
  · exact exists_457 he
  · exact exists_458 he
  · exact exists_459 he
  · exact exists_460 he
private theorem exists_block_461_480 (n : ℕ) (hlo : 461 ≤ n) (hhi : n ≤ 480) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_461 he
  · exact exists_462 he
  · exact exists_463 he
  · exact exists_464 he
  · exact exists_465 he
  · exact exists_466 he
  · exact exists_467 he
  · exact exists_468 he
  · exact exists_469 he
  · exact exists_470 he
  · exact exists_471 he
  · exact exists_472 he
  · exact exists_473 he
  · exact exists_474 he
  · exact exists_475 he
  · exact exists_476 he
  · exact exists_477 he
  · exact exists_478 he
  · exact exists_479 he
  · exact exists_480 he
private theorem exists_block_481_500 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 500) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_481 he
  · exact exists_482 he
  · exact exists_483 he
  · exact exists_484 he
  · exact exists_485 he
  · exact exists_486 he
  · exact exists_487 he
  · exact exists_488 he
  · exact exists_489 he
  · exact exists_490 he
  · exact exists_491 he
  · exact exists_492 he
  · exact exists_493 he
  · exact exists_494 he
  · exact exists_495 he
  · exact exists_496 he
  · exact exists_497 he
  · exact exists_498 he
  · exact exists_499 he
  · exact exists_500 he
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_501 he
  · exact exists_502 he
  · exact exists_503 he
  · exact exists_504 he
  · exact exists_505 he
  · exact exists_506 he
  · exact exists_507 he
  · exact exists_508 he
  · exact exists_509 he
  · exact exists_510 he
  · exact exists_511 he
  · exact exists_512 he
  · exact exists_513 he
  · exact exists_514 he
  · exact exists_515 he
  · exact exists_516 he
  · exact exists_517 he
  · exact exists_518 he
  · exact exists_519 he
  · exact exists_520 he
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_521 he
  · exact exists_522 he
  · exact exists_523 he
  · exact exists_524 he
  · exact exists_525 he
  · exact exists_526 he
  · exact exists_527 he
  · exact exists_528 he
  · exact exists_529 he
  · exact exists_530 he
  · exact exists_531 he
  · exact exists_532 he
  · exact exists_533 he
  · exact exists_534 he
  · exact exists_535 he
  · exact exists_536 he
  · exact exists_537 he
  · exact exists_538 he
  · exact exists_539 he
  · exact exists_540 he
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_541 he
  · exact exists_542 he
  · exact exists_543 he
  · exact exists_544 he
  · exact exists_545 he
  · exact exists_546 he
  · exact exists_547 he
  · exact exists_548 he
  · exact exists_549 he
  · exact exists_550 he
  · exact exists_551 he
  · exact exists_552 he
  · exact exists_553 he
  · exact exists_554 he
  · exact exists_555 he
  · exact exists_556 he
  · exact exists_557 he
  · exact exists_558 he
  · exact exists_559 he
  · exact exists_560 he
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_561 he
  · exact exists_562 he
  · exact exists_563 he
  · exact exists_564 he
  · exact exists_565 he
  · exact exists_566 he
  · exact exists_567 he
  · exact exists_568 he
  · exact exists_569 he
  · exact exists_570 he
  · exact exists_571 he
  · exact exists_572 he
  · exact exists_573 he
  · exact exists_574 he
  · exact exists_575 he
  · exact exists_576 he
  · exact exists_577 he
  · exact exists_578 he
  · exact exists_579 he
  · exact exists_580 he
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_581 he
  · exact exists_582 he
  · exact exists_583 he
  · exact exists_584 he
  · exact exists_585 he
  · exact exists_586 he
  · exact exists_587 he
  · exact exists_588 he
  · exact exists_589 he
  · exact exists_590 he
  · exact exists_591 he
  · exact exists_592 he
  · exact exists_593 he
  · exact exists_594 he
  · exact exists_595 he
  · exact exists_596 he
  · exact exists_597 he
  · exact exists_598 he
  · exact exists_599 he
  · exact exists_600 he
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_601 he
  · exact exists_602 he
  · exact exists_603 he
  · exact exists_604 he
  · exact exists_605 he
  · exact exists_606 he
  · exact exists_607 he
  · exact exists_608 he
  · exact exists_609 he
  · exact exists_610 he
  · exact exists_611 he
  · exact exists_612 he
  · exact exists_613 he
  · exact exists_614 he
  · exact exists_615 he
  · exact exists_616 he
  · exact exists_617 he
  · exact exists_618 he
  · exact exists_619 he
  · exact exists_620 he
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_621 he
  · exact exists_622 he
  · exact exists_623 he
  · exact exists_624 he
  · exact exists_625 he
  · exact exists_626 he
  · exact exists_627 he
  · exact exists_628 he
  · exact exists_629 he
  · exact exists_630 he
  · exact exists_631 he
  · exact exists_632 he
  · exact exists_633 he
  · exact exists_634 he
  · exact exists_635 he
  · exact exists_636 he
  · exact exists_637 he
  · exact exists_638 he
  · exact exists_639 he
  · exact exists_640 he
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_641 he
  · exact exists_642 he
  · exact exists_643 he
  · exact exists_644 he
  · exact exists_645 he
  · exact exists_646 he
  · exact exists_647 he
  · exact exists_648 he
  · exact exists_649 he
  · exact exists_650 he
  · exact exists_651 he
  · exact exists_652 he
  · exact exists_653 he
  · exact exists_654 he
  · exact exists_655 he
  · exact exists_656 he
  · exact exists_657 he
  · exact exists_658 he
  · exact exists_659 he
  · exact exists_660 he
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_661 he
  · exact exists_662 he
  · exact exists_663 he
  · exact exists_664 he
  · exact exists_665 he
  · exact exists_666 he
  · exact exists_667 he
  · exact exists_668 he
  · exact exists_669 he
  · exact exists_670 he
  · exact exists_671 he
  · exact exists_672 he
  · exact exists_673 he
  · exact exists_674 he
  · exact exists_675 he
  · exact exists_676 he
  · exact exists_677 he
  · exact exists_678 he
  · exact exists_679 he
  · exact exists_680 he
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  interval_cases n
  · exact exists_681 he
  · exact exists_682 he
  · exact exists_683 he
  · exact exists_684 he
  · exact exists_685 he
  · exact exists_686 he
  · exact exists_687 he
  · exact exists_688 he
  · exact exists_689 he
  · exact exists_690 he
  · exact exists_691 he
  · exact exists_692 he
  · exact exists_693 he
  · exact exists_694 he
  · exact exists_695 he
  · exact exists_696 he
  · exact exists_697 he
  · exact exists_698 he
  · exact exists_699 he
  · exact exists_700 he

private theorem exists_of_range (n : ℕ) (hn : 400 < n) (hN : n ≤ 700) (he : n % 2 = 0) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime := by
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h421) he
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441) he
  rcases Nat.lt_or_ge n 461 with h461 | h461
  · exact exists_block_441_460 n h441 (Nat.lt_succ_iff.mp h461) he
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact exists_block_461_480 n h461 (Nat.lt_succ_iff.mp h481) he
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_481_500 n h481 (Nat.lt_succ_iff.mp h501) he
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n h501 (Nat.lt_succ_iff.mp h521) he
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) he
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561) he
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581) he
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_581_600 n h581 (Nat.lt_succ_iff.mp h601) he
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n h601 (Nat.lt_succ_iff.mp h621) he
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) he
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) he
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) he
  exact exists_block_681_700 n h681 hN he

def H1 : Prop :=
  ∀ n : ℕ, 400 < n → n ≤ 700 → n % 2 = 0 → ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 5 < n → n % 2 = 0 → 700 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ k % 3 ≠ 0 ∧ (2 * k - 3).Prime ∧ (2 * k + 3).Prime ∧ (n * (n - k) - 1).Prime ∧ (n * (n + k) - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a187808_R1_H2_R1.H2 := by
  intro h1 h2 n c0 he hn
  rcases Nat.lt_or_ge 700 n with h | h
  · exact h2 n c0 he h
  · exact h1 n hn h he

end OMA.R_oeis_a187808_R1_H2_R1_H2_R1
