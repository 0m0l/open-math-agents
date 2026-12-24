import OMAReductions.R_OeisA236998_conjecture_3_R1_H2_R1
import Mathlib

/-
  Every m with 401 < m ≤ 559 satisfies the leftover claim H2 of OeisA236998.conjecture_3.R1.H2.R1, by explicit witnesses.
  The leftover is every m > 559.
-/

namespace OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H2_R1

private theorem exists_402 (ho : Odd 402) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 402 ∧ 2 ∣ b ∧ IsSquare ((402 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 402 ∧ Odd b ∧ IsSquare ((2 * (402 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_403 (ho : Odd 403) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 403 ∧ 2 ∣ b ∧ IsSquare ((403 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 403 ∧ Odd b ∧ IsSquare ((2 * (403 - b)) * b.totient) :=
  absurd ⟨114, by norm_num, by norm_num, by norm_num, ⟨102, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_404 (ho : Odd 404) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 404 ∧ 2 ∣ b ∧ IsSquare ((404 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 404 ∧ Odd b ∧ IsSquare ((2 * (404 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_405 (ho : Odd 405) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 405 ∧ 2 ∣ b ∧ IsSquare ((405 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 405 ∧ Odd b ∧ IsSquare ((2 * (405 - b)) * b.totient) :=
  absurd ⟨42, by norm_num, by norm_num, by norm_num, ⟨66, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_406 (ho : Odd 406) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 406 ∧ 2 ∣ b ∧ IsSquare ((406 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 406 ∧ Odd b ∧ IsSquare ((2 * (406 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_407 (ho : Odd 407) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 407 ∧ 2 ∣ b ∧ IsSquare ((407 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 407 ∧ Odd b ∧ IsSquare ((2 * (407 - b)) * b.totient) :=
  absurd ⟨232, by norm_num, by norm_num, by norm_num, ⟨140, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_408 (ho : Odd 408) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 408 ∧ 2 ∣ b ∧ IsSquare ((408 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 408 ∧ Odd b ∧ IsSquare ((2 * (408 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_409 (ho : Odd 409) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 409 ∧ 2 ∣ b ∧ IsSquare ((409 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 409 ∧ Odd b ∧ IsSquare ((2 * (409 - b)) * b.totient) :=
  absurd ⟨48, by norm_num, by norm_num, by norm_num, ⟨76, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_410 (ho : Odd 410) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 410 ∧ 2 ∣ b ∧ IsSquare ((410 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 410 ∧ Odd b ∧ IsSquare ((2 * (410 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_411 (ho : Odd 411) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 411 ∧ 2 ∣ b ∧ IsSquare ((411 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 411 ∧ Odd b ∧ IsSquare ((2 * (411 - b)) * b.totient) :=
  absurd ⟨168, by norm_num, by norm_num, by norm_num, ⟨108, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_412 (ho : Odd 412) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 412 ∧ 2 ∣ b ∧ IsSquare ((412 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 412 ∧ Odd b ∧ IsSquare ((2 * (412 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_413 (ho : Odd 413) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 413 ∧ 2 ∣ b ∧ IsSquare ((413 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 413 ∧ Odd b ∧ IsSquare ((2 * (413 - b)) * b.totient) :=
  absurd ⟨138, by norm_num, by norm_num, by norm_num, ⟨110, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_414 (ho : Odd 414) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 414 ∧ 2 ∣ b ∧ IsSquare ((414 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 414 ∧ Odd b ∧ IsSquare ((2 * (414 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_415 (ho : Odd 415) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 415 ∧ 2 ∣ b ∧ IsSquare ((415 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 415 ∧ Odd b ∧ IsSquare ((2 * (415 - b)) * b.totient) :=
  absurd ⟨126, by norm_num, by norm_num, by norm_num, ⟨102, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_416 (ho : Odd 416) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 416 ∧ 2 ∣ b ∧ IsSquare ((416 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 416 ∧ Odd b ∧ IsSquare ((2 * (416 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_417 (ho : Odd 417) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 417 ∧ 2 ∣ b ∧ IsSquare ((417 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 417 ∧ Odd b ∧ IsSquare ((2 * (417 - b)) * b.totient) :=
  absurd ⟨128, by norm_num, by norm_num, by norm_num, ⟨136, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_418 (ho : Odd 418) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 418 ∧ 2 ∣ b ∧ IsSquare ((418 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 418 ∧ Odd b ∧ IsSquare ((2 * (418 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_419 (ho : Odd 419) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 419 ∧ 2 ∣ b ∧ IsSquare ((419 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 419 ∧ Odd b ∧ IsSquare ((2 * (419 - b)) * b.totient) :=
  absurd ⟨250, by norm_num, by norm_num, by norm_num, ⟨130, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_420 (ho : Odd 420) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 420 ∧ 2 ∣ b ∧ IsSquare ((420 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 420 ∧ Odd b ∧ IsSquare ((2 * (420 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_421 (ho : Odd 421) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 421 ∧ 2 ∣ b ∧ IsSquare ((421 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 421 ∧ Odd b ∧ IsSquare ((2 * (421 - b)) * b.totient) :=
  absurd ⟨60, by norm_num, by norm_num, by norm_num, ⟨76, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_422 (ho : Odd 422) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 422 ∧ 2 ∣ b ∧ IsSquare ((422 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 422 ∧ Odd b ∧ IsSquare ((2 * (422 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_423 (ho : Odd 423) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 423 ∧ 2 ∣ b ∧ IsSquare ((423 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 423 ∧ Odd b ∧ IsSquare ((2 * (423 - b)) * b.totient) :=
  absurd ⟨180, by norm_num, by norm_num, by norm_num, ⟨108, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_424 (ho : Odd 424) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 424 ∧ 2 ∣ b ∧ IsSquare ((424 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 424 ∧ Odd b ∧ IsSquare ((2 * (424 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_425 (ho : Odd 425) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 425 ∧ 2 ∣ b ∧ IsSquare ((425 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 425 ∧ Odd b ∧ IsSquare ((2 * (425 - b)) * b.totient) :=
  absurd ⟨136, by norm_num, by norm_num, by norm_num, ⟨136, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_426 (ho : Odd 426) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 426 ∧ 2 ∣ b ∧ IsSquare ((426 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 426 ∧ Odd b ∧ IsSquare ((2 * (426 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_427 (ho : Odd 427) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 427 ∧ 2 ∣ b ∧ IsSquare ((427 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 427 ∧ Odd b ∧ IsSquare ((2 * (427 - b)) * b.totient) :=
  absurd ⟨202, by norm_num, by norm_num, by norm_num, ⟨150, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_428 (ho : Odd 428) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 428 ∧ 2 ∣ b ∧ IsSquare ((428 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 428 ∧ Odd b ∧ IsSquare ((2 * (428 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_429 (ho : Odd 429) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 429 ∧ 2 ∣ b ∧ IsSquare ((429 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 429 ∧ Odd b ∧ IsSquare ((2 * (429 - b)) * b.totient) :=
  absurd ⟨204, by norm_num, by norm_num, by norm_num, ⟨120, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_430 (ho : Odd 430) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 430 ∧ 2 ∣ b ∧ IsSquare ((430 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 430 ∧ Odd b ∧ IsSquare ((2 * (430 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_431 (ho : Odd 431) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 431 ∧ 2 ∣ b ∧ IsSquare ((431 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 431 ∧ Odd b ∧ IsSquare ((2 * (431 - b)) * b.totient) :=
  absurd ⟨106, by norm_num, by norm_num, by norm_num, ⟨130, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_432 (ho : Odd 432) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 432 ∧ 2 ∣ b ∧ IsSquare ((432 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 432 ∧ Odd b ∧ IsSquare ((2 * (432 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_433 (ho : Odd 433) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 433 ∧ 2 ∣ b ∧ IsSquare ((433 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 433 ∧ Odd b ∧ IsSquare ((2 * (433 - b)) * b.totient) :=
  absurd ⟨432, by norm_num, by norm_num, by norm_num, ⟨12, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_434 (ho : Odd 434) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 434 ∧ 2 ∣ b ∧ IsSquare ((434 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 434 ∧ Odd b ∧ IsSquare ((2 * (434 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_435 (ho : Odd 435) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 435 ∧ 2 ∣ b ∧ IsSquare ((435 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 435 ∧ Odd b ∧ IsSquare ((2 * (435 - b)) * b.totient) :=
  absurd ⟨74, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_436 (ho : Odd 436) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 436 ∧ 2 ∣ b ∧ IsSquare ((436 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 436 ∧ Odd b ∧ IsSquare ((2 * (436 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_437 (ho : Odd 437) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 437 ∧ 2 ∣ b ∧ IsSquare ((437 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 437 ∧ Odd b ∧ IsSquare ((2 * (437 - b)) * b.totient) :=
  absurd ⟨76, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_438 (ho : Odd 438) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 438 ∧ 2 ∣ b ∧ IsSquare ((438 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 438 ∧ Odd b ∧ IsSquare ((2 * (438 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_439 (ho : Odd 439) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 439 ∧ 2 ∣ b ∧ IsSquare ((439 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 439 ∧ Odd b ∧ IsSquare ((2 * (439 - b)) * b.totient) :=
  absurd ⟨434, by norm_num, by norm_num, by norm_num, ⟨30, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_440 (ho : Odd 440) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 440 ∧ 2 ∣ b ∧ IsSquare ((440 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 440 ∧ Odd b ∧ IsSquare ((2 * (440 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_441 (ho : Odd 441) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 441 ∧ 2 ∣ b ∧ IsSquare ((441 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 441 ∧ Odd b ∧ IsSquare ((2 * (441 - b)) * b.totient) :=
  absurd ⟨432, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_442 (ho : Odd 442) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 442 ∧ 2 ∣ b ∧ IsSquare ((442 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 442 ∧ Odd b ∧ IsSquare ((2 * (442 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_443 (ho : Odd 443) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 443 ∧ 2 ∣ b ∧ IsSquare ((443 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 443 ∧ Odd b ∧ IsSquare ((2 * (443 - b)) * b.totient) :=
  absurd ⟨2, by norm_num, by norm_num, by norm_num, ⟨21, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_444 (ho : Odd 444) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 444 ∧ 2 ∣ b ∧ IsSquare ((444 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 444 ∧ Odd b ∧ IsSquare ((2 * (444 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_445 (ho : Odd 445) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 445 ∧ 2 ∣ b ∧ IsSquare ((445 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 445 ∧ Odd b ∧ IsSquare ((2 * (445 - b)) * b.totient) :=
  absurd ⟨200, by norm_num, by norm_num, by norm_num, ⟨140, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_446 (ho : Odd 446) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 446 ∧ 2 ∣ b ∧ IsSquare ((446 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 446 ∧ Odd b ∧ IsSquare ((2 * (446 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_447 (ho : Odd 447) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 447 ∧ 2 ∣ b ∧ IsSquare ((447 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 447 ∧ Odd b ∧ IsSquare ((2 * (447 - b)) * b.totient) :=
  absurd ⟨258, by norm_num, by norm_num, by norm_num, ⟨126, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_448 (ho : Odd 448) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 448 ∧ 2 ∣ b ∧ IsSquare ((448 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 448 ∧ Odd b ∧ IsSquare ((2 * (448 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_449 (ho : Odd 449) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 449 ∧ 2 ∣ b ∧ IsSquare ((449 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 449 ∧ Odd b ∧ IsSquare ((2 * (449 - b)) * b.totient) :=
  absurd ⟨8, by norm_num, by norm_num, by norm_num, ⟨42, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_450 (ho : Odd 450) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 450 ∧ 2 ∣ b ∧ IsSquare ((450 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 450 ∧ Odd b ∧ IsSquare ((2 * (450 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_451 (ho : Odd 451) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 451 ∧ 2 ∣ b ∧ IsSquare ((451 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 451 ∧ Odd b ∧ IsSquare ((2 * (451 - b)) * b.totient) :=
  absurd ⟨10, by norm_num, by norm_num, by norm_num, ⟨42, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_452 (ho : Odd 452) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 452 ∧ 2 ∣ b ∧ IsSquare ((452 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 452 ∧ Odd b ∧ IsSquare ((2 * (452 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_453 (ho : Odd 453) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 453 ∧ 2 ∣ b ∧ IsSquare ((453 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 453 ∧ Odd b ∧ IsSquare ((2 * (453 - b)) * b.totient) :=
  absurd ⟨12, by norm_num, by norm_num, by norm_num, ⟨42, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_454 (ho : Odd 454) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 454 ∧ 2 ∣ b ∧ IsSquare ((454 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 454 ∧ Odd b ∧ IsSquare ((2 * (454 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_455 (ho : Odd 455) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 455 ∧ 2 ∣ b ∧ IsSquare ((455 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 455 ∧ Odd b ∧ IsSquare ((2 * (455 - b)) * b.totient) :=
  absurd ⟨50, by norm_num, by norm_num, by norm_num, ⟨90, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_456 (ho : Odd 456) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 456 ∧ 2 ∣ b ∧ IsSquare ((456 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 456 ∧ Odd b ∧ IsSquare ((2 * (456 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_457 (ho : Odd 457) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 457 ∧ 2 ∣ b ∧ IsSquare ((457 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 457 ∧ Odd b ∧ IsSquare ((2 * (457 - b)) * b.totient) :=
  absurd ⟨432, by norm_num, by norm_num, by norm_num, ⟨60, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_458 (ho : Odd 458) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 458 ∧ 2 ∣ b ∧ IsSquare ((458 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 458 ∧ Odd b ∧ IsSquare ((2 * (458 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_459 (ho : Odd 459) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 459 ∧ 2 ∣ b ∧ IsSquare ((459 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 459 ∧ Odd b ∧ IsSquare ((2 * (459 - b)) * b.totient) :=
  absurd ⟨170, by norm_num, by norm_num, by norm_num, ⟨136, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_460 (ho : Odd 460) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 460 ∧ 2 ∣ b ∧ IsSquare ((460 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 460 ∧ Odd b ∧ IsSquare ((2 * (460 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_461 (ho : Odd 461) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 461 ∧ 2 ∣ b ∧ IsSquare ((461 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 461 ∧ Odd b ∧ IsSquare ((2 * (461 - b)) * b.totient) :=
  absurd ⟨218, by norm_num, by norm_num, by norm_num, ⟨162, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_462 (ho : Odd 462) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 462 ∧ 2 ∣ b ∧ IsSquare ((462 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 462 ∧ Odd b ∧ IsSquare ((2 * (462 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_463 (ho : Odd 463) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 463 ∧ 2 ∣ b ∧ IsSquare ((463 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 463 ∧ Odd b ∧ IsSquare ((2 * (463 - b)) * b.totient) :=
  absurd ⟨388, by norm_num, by norm_num, by norm_num, ⟨120, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_464 (ho : Odd 464) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 464 ∧ 2 ∣ b ∧ IsSquare ((464 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 464 ∧ Odd b ∧ IsSquare ((2 * (464 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_465 (ho : Odd 465) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 465 ∧ 2 ∣ b ∧ IsSquare ((465 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 465 ∧ Odd b ∧ IsSquare ((2 * (465 - b)) * b.totient) :=
  absurd ⟨220, by norm_num, by norm_num, by norm_num, ⟨140, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_466 (ho : Odd 466) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 466 ∧ 2 ∣ b ∧ IsSquare ((466 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 466 ∧ Odd b ∧ IsSquare ((2 * (466 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_467 (ho : Odd 467) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 467 ∧ 2 ∣ b ∧ IsSquare ((467 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 467 ∧ Odd b ∧ IsSquare ((2 * (467 - b)) * b.totient) :=
  absurd ⟨104, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_468 (ho : Odd 468) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 468 ∧ 2 ∣ b ∧ IsSquare ((468 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 468 ∧ Odd b ∧ IsSquare ((2 * (468 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_469 (ho : Odd 469) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 469 ∧ 2 ∣ b ∧ IsSquare ((469 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 469 ∧ Odd b ∧ IsSquare ((2 * (469 - b)) * b.totient) :=
  absurd ⟨108, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_470 (ho : Odd 470) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 470 ∧ 2 ∣ b ∧ IsSquare ((470 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 470 ∧ Odd b ∧ IsSquare ((2 * (470 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_471 (ho : Odd 471) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 471 ∧ 2 ∣ b ∧ IsSquare ((471 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 471 ∧ Odd b ∧ IsSquare ((2 * (471 - b)) * b.totient) :=
  absurd ⟨66, by norm_num, by norm_num, by norm_num, ⟨90, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_472 (ho : Odd 472) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 472 ∧ 2 ∣ b ∧ IsSquare ((472 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 472 ∧ Odd b ∧ IsSquare ((2 * (472 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_473 (ho : Odd 473) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 473 ∧ 2 ∣ b ∧ IsSquare ((473 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 473 ∧ Odd b ∧ IsSquare ((2 * (473 - b)) * b.totient) :=
  absurd ⟨32, by norm_num, by norm_num, by norm_num, ⟨84, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_474 (ho : Odd 474) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 474 ∧ 2 ∣ b ∧ IsSquare ((474 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 474 ∧ Odd b ∧ IsSquare ((2 * (474 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_475 (ho : Odd 475) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 475 ∧ 2 ∣ b ∧ IsSquare ((475 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 475 ∧ Odd b ∧ IsSquare ((2 * (475 - b)) * b.totient) :=
  absurd ⟨34, by norm_num, by norm_num, by norm_num, ⟨84, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_476 (ho : Odd 476) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 476 ∧ 2 ∣ b ∧ IsSquare ((476 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 476 ∧ Odd b ∧ IsSquare ((2 * (476 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_477 (ho : Odd 477) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 477 ∧ 2 ∣ b ∧ IsSquare ((477 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 477 ∧ Odd b ∧ IsSquare ((2 * (477 - b)) * b.totient) :=
  absurd ⟨468, by norm_num, by norm_num, by norm_num, ⟨36, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_478 (ho : Odd 478) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 478 ∧ 2 ∣ b ∧ IsSquare ((478 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 478 ∧ Odd b ∧ IsSquare ((2 * (478 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_479 (ho : Odd 479) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 479 ∧ 2 ∣ b ∧ IsSquare ((479 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 479 ∧ Odd b ∧ IsSquare ((2 * (479 - b)) * b.totient) :=
  absurd ⟨434, by norm_num, by norm_num, by norm_num, ⟨90, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_480 (ho : Odd 480) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 480 ∧ 2 ∣ b ∧ IsSquare ((480 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 480 ∧ Odd b ∧ IsSquare ((2 * (480 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_481 (ho : Odd 481) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 481 ∧ 2 ∣ b ∧ IsSquare ((481 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 481 ∧ Odd b ∧ IsSquare ((2 * (481 - b)) * b.totient) :=
  absurd ⟨40, by norm_num, by norm_num, by norm_num, ⟨84, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_482 (ho : Odd 482) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 482 ∧ 2 ∣ b ∧ IsSquare ((482 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 482 ∧ Odd b ∧ IsSquare ((2 * (482 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_483 (ho : Odd 483) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 483 ∧ 2 ∣ b ∧ IsSquare ((483 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 483 ∧ Odd b ∧ IsSquare ((2 * (483 - b)) * b.totient) :=
  absurd ⟨294, by norm_num, by norm_num, by norm_num, ⟨126, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_484 (ho : Odd 484) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 484 ∧ 2 ∣ b ∧ IsSquare ((484 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 484 ∧ Odd b ∧ IsSquare ((2 * (484 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_485 (ho : Odd 485) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 485 ∧ 2 ∣ b ∧ IsSquare ((485 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 485 ∧ Odd b ∧ IsSquare ((2 * (485 - b)) * b.totient) :=
  absurd ⟨364, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_486 (ho : Odd 486) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 486 ∧ 2 ∣ b ∧ IsSquare ((486 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 486 ∧ Odd b ∧ IsSquare ((2 * (486 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_487 (ho : Odd 487) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 487 ∧ 2 ∣ b ∧ IsSquare ((487 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 487 ∧ Odd b ∧ IsSquare ((2 * (487 - b)) * b.totient) :=
  absurd ⟨126, by norm_num, by norm_num, by norm_num, ⟨114, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_488 (ho : Odd 488) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 488 ∧ 2 ∣ b ∧ IsSquare ((488 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 488 ∧ Odd b ∧ IsSquare ((2 * (488 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_489 (ho : Odd 489) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 489 ∧ 2 ∣ b ∧ IsSquare ((489 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 489 ∧ Odd b ∧ IsSquare ((2 * (489 - b)) * b.totient) :=
  absurd ⟨48, by norm_num, by norm_num, by norm_num, ⟨84, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_490 (ho : Odd 490) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 490 ∧ 2 ∣ b ∧ IsSquare ((490 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 490 ∧ Odd b ∧ IsSquare ((2 * (490 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_491 (ho : Odd 491) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 491 ∧ 2 ∣ b ∧ IsSquare ((491 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 491 ∧ Odd b ∧ IsSquare ((2 * (491 - b)) * b.totient) :=
  absurd ⟨202, by norm_num, by norm_num, by norm_num, ⟨170, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_492 (ho : Odd 492) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 492 ∧ 2 ∣ b ∧ IsSquare ((492 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 492 ∧ Odd b ∧ IsSquare ((2 * (492 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_493 (ho : Odd 493) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 493 ∧ 2 ∣ b ∧ IsSquare ((493 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 493 ∧ Odd b ∧ IsSquare ((2 * (493 - b)) * b.totient) :=
  absurd ⟨130, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_494 (ho : Odd 494) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 494 ∧ 2 ∣ b ∧ IsSquare ((494 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 494 ∧ Odd b ∧ IsSquare ((2 * (494 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_495 (ho : Odd 495) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 495 ∧ 2 ∣ b ∧ IsSquare ((495 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 495 ∧ Odd b ∧ IsSquare ((2 * (495 - b)) * b.totient) :=
  ⟨95, by norm_num, by norm_num, by decide, ⟨240, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_496 (ho : Odd 496) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 496 ∧ 2 ∣ b ∧ IsSquare ((496 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 496 ∧ Odd b ∧ IsSquare ((2 * (496 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_497 (ho : Odd 497) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 497 ∧ 2 ∣ b ∧ IsSquare ((497 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 497 ∧ Odd b ∧ IsSquare ((2 * (497 - b)) * b.totient) :=
  absurd ⟨122, by norm_num, by norm_num, by norm_num, ⟨150, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_498 (ho : Odd 498) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 498 ∧ 2 ∣ b ∧ IsSquare ((498 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 498 ∧ Odd b ∧ IsSquare ((2 * (498 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_499 (ho : Odd 499) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 499 ∧ 2 ∣ b ∧ IsSquare ((499 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 499 ∧ Odd b ∧ IsSquare ((2 * (499 - b)) * b.totient) :=
  absurd ⟨124, by norm_num, by norm_num, by norm_num, ⟨150, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_500 (ho : Odd 500) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 500 ∧ 2 ∣ b ∧ IsSquare ((500 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 500 ∧ Odd b ∧ IsSquare ((2 * (500 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_501 (ho : Odd 501) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 501 ∧ 2 ∣ b ∧ IsSquare ((501 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 501 ∧ Odd b ∧ IsSquare ((2 * (501 - b)) * b.totient) :=
  absurd ⟨60, by norm_num, by norm_num, by norm_num, ⟨84, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_502 (ho : Odd 502) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 502 ∧ 2 ∣ b ∧ IsSquare ((502 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 502 ∧ Odd b ∧ IsSquare ((2 * (502 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_503 (ho : Odd 503) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 503 ∧ 2 ∣ b ∧ IsSquare ((503 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 503 ∧ Odd b ∧ IsSquare ((2 * (503 - b)) * b.totient) :=
  absurd ⟨140, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_504 (ho : Odd 504) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 504 ∧ 2 ∣ b ∧ IsSquare ((504 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 504 ∧ Odd b ∧ IsSquare ((2 * (504 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_505 (ho : Odd 505) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 505 ∧ 2 ∣ b ∧ IsSquare ((505 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 505 ∧ Odd b ∧ IsSquare ((2 * (505 - b)) * b.totient) :=
  absurd ⟨456, by norm_num, by norm_num, by norm_num, ⟨84, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_506 (ho : Odd 506) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 506 ∧ 2 ∣ b ∧ IsSquare ((506 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 506 ∧ Odd b ∧ IsSquare ((2 * (506 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_507 (ho : Odd 507) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 507 ∧ 2 ∣ b ∧ IsSquare ((507 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 507 ∧ Odd b ∧ IsSquare ((2 * (507 - b)) * b.totient) :=
  absurd ⟨144, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_508 (ho : Odd 508) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 508 ∧ 2 ∣ b ∧ IsSquare ((508 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 508 ∧ Odd b ∧ IsSquare ((2 * (508 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_509 (ho : Odd 509) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 509 ∧ 2 ∣ b ∧ IsSquare ((509 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 509 ∧ Odd b ∧ IsSquare ((2 * (509 - b)) * b.totient) :=
  absurd ⟨264, by norm_num, by norm_num, by norm_num, ⟨140, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_510 (ho : Odd 510) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 510 ∧ 2 ∣ b ∧ IsSquare ((510 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 510 ∧ Odd b ∧ IsSquare ((2 * (510 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_511 (ho : Odd 511) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 511 ∧ 2 ∣ b ∧ IsSquare ((511 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 511 ∧ Odd b ∧ IsSquare ((2 * (511 - b)) * b.totient) :=
  absurd ⟨496, by norm_num, by norm_num, by norm_num, ⟨60, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_512 (ho : Odd 512) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 512 ∧ 2 ∣ b ∧ IsSquare ((512 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 512 ∧ Odd b ∧ IsSquare ((2 * (512 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_513 (ho : Odd 513) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 513 ∧ 2 ∣ b ∧ IsSquare ((513 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 513 ∧ Odd b ∧ IsSquare ((2 * (513 - b)) * b.totient) :=
  absurd ⟨432, by norm_num, by norm_num, by norm_num, ⟨108, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_514 (ho : Odd 514) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 514 ∧ 2 ∣ b ∧ IsSquare ((514 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 514 ∧ Odd b ∧ IsSquare ((2 * (514 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_515 (ho : Odd 515) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 515 ∧ 2 ∣ b ∧ IsSquare ((515 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 515 ∧ Odd b ∧ IsSquare ((2 * (515 - b)) * b.totient) :=
  absurd ⟨74, by norm_num, by norm_num, by norm_num, ⟨126, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_516 (ho : Odd 516) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 516 ∧ 2 ∣ b ∧ IsSquare ((516 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 516 ∧ Odd b ∧ IsSquare ((2 * (516 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_517 (ho : Odd 517) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 517 ∧ 2 ∣ b ∧ IsSquare ((517 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 517 ∧ Odd b ∧ IsSquare ((2 * (517 - b)) * b.totient) :=
  absurd ⟨76, by norm_num, by norm_num, by norm_num, ⟨126, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_518 (ho : Odd 518) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 518 ∧ 2 ∣ b ∧ IsSquare ((518 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 518 ∧ Odd b ∧ IsSquare ((2 * (518 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_519 (ho : Odd 519) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 519 ∧ 2 ∣ b ∧ IsSquare ((519 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 519 ∧ Odd b ∧ IsSquare ((2 * (519 - b)) * b.totient) :=
  absurd ⟨156, by norm_num, by norm_num, by norm_num, ⟨132, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_520 (ho : Odd 520) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 520 ∧ 2 ∣ b ∧ IsSquare ((520 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 520 ∧ Odd b ∧ IsSquare ((2 * (520 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_521 (ho : Odd 521) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 521 ∧ 2 ∣ b ∧ IsSquare ((521 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 521 ∧ Odd b ∧ IsSquare ((2 * (521 - b)) * b.totient) :=
  absurd ⟨160, by norm_num, by norm_num, by norm_num, ⟨152, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_522 (ho : Odd 522) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 522 ∧ 2 ∣ b ∧ IsSquare ((522 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 522 ∧ Odd b ∧ IsSquare ((2 * (522 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_523 (ho : Odd 523) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 523 ∧ 2 ∣ b ∧ IsSquare ((523 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 523 ∧ Odd b ∧ IsSquare ((2 * (523 - b)) * b.totient) :=
  absurd ⟨348, by norm_num, by norm_num, by norm_num, ⟨140, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_524 (ho : Odd 524) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 524 ∧ 2 ∣ b ∧ IsSquare ((524 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 524 ∧ Odd b ∧ IsSquare ((2 * (524 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_525 (ho : Odd 525) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 525 ∧ 2 ∣ b ∧ IsSquare ((525 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 525 ∧ Odd b ∧ IsSquare ((2 * (525 - b)) * b.totient) :=
  absurd ⟨378, by norm_num, by norm_num, by norm_num, ⟨126, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_526 (ho : Odd 526) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 526 ∧ 2 ∣ b ∧ IsSquare ((526 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 526 ∧ Odd b ∧ IsSquare ((2 * (526 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_527 (ho : Odd 527) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 527 ∧ 2 ∣ b ∧ IsSquare ((527 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 527 ∧ Odd b ∧ IsSquare ((2 * (527 - b)) * b.totient) :=
  ⟨285, by norm_num, by norm_num, by decide, ⟨264, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_528 (ho : Odd 528) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 528 ∧ 2 ∣ b ∧ IsSquare ((528 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 528 ∧ Odd b ∧ IsSquare ((2 * (528 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_529 (ho : Odd 529) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 529 ∧ 2 ∣ b ∧ IsSquare ((529 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 529 ∧ Odd b ∧ IsSquare ((2 * (529 - b)) * b.totient) :=
  absurd ⟨154, by norm_num, by norm_num, by norm_num, ⟨150, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_530 (ho : Odd 530) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 530 ∧ 2 ∣ b ∧ IsSquare ((530 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 530 ∧ Odd b ∧ IsSquare ((2 * (530 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_531 (ho : Odd 531) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 531 ∧ 2 ∣ b ∧ IsSquare ((531 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 531 ∧ Odd b ∧ IsSquare ((2 * (531 - b)) * b.totient) :=
  absurd ⟨2, by norm_num, by norm_num, by norm_num, ⟨23, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_532 (ho : Odd 532) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 532 ∧ 2 ∣ b ∧ IsSquare ((532 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 532 ∧ Odd b ∧ IsSquare ((2 * (532 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_533 (ho : Odd 533) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 533 ∧ 2 ∣ b ∧ IsSquare ((533 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 533 ∧ Odd b ∧ IsSquare ((2 * (533 - b)) * b.totient) :=
  absurd ⟨26, by norm_num, by norm_num, by norm_num, ⟨78, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_534 (ho : Odd 534) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 534 ∧ 2 ∣ b ∧ IsSquare ((534 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 534 ∧ Odd b ∧ IsSquare ((2 * (534 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_535 (ho : Odd 535) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 535 ∧ 2 ∣ b ∧ IsSquare ((535 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 535 ∧ Odd b ∧ IsSquare ((2 * (535 - b)) * b.totient) :=
  absurd ⟨28, by norm_num, by norm_num, by norm_num, ⟨78, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_536 (ho : Odd 536) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 536 ∧ 2 ∣ b ∧ IsSquare ((536 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 536 ∧ Odd b ∧ IsSquare ((2 * (536 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_537 (ho : Odd 537) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 537 ∧ 2 ∣ b ∧ IsSquare ((537 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 537 ∧ Odd b ∧ IsSquare ((2 * (537 - b)) * b.totient) :=
  absurd ⟨8, by norm_num, by norm_num, by norm_num, ⟨46, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_538 (ho : Odd 538) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 538 ∧ 2 ∣ b ∧ IsSquare ((538 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 538 ∧ Odd b ∧ IsSquare ((2 * (538 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_539 (ho : Odd 539) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 539 ∧ 2 ∣ b ∧ IsSquare ((539 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 539 ∧ Odd b ∧ IsSquare ((2 * (539 - b)) * b.totient) :=
  absurd ⟨10, by norm_num, by norm_num, by norm_num, ⟨46, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_540 (ho : Odd 540) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 540 ∧ 2 ∣ b ∧ IsSquare ((540 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 540 ∧ Odd b ∧ IsSquare ((2 * (540 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_541 (ho : Odd 541) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 541 ∧ 2 ∣ b ∧ IsSquare ((541 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 541 ∧ Odd b ∧ IsSquare ((2 * (541 - b)) * b.totient) :=
  absurd ⟨12, by norm_num, by norm_num, by norm_num, ⟨46, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_542 (ho : Odd 542) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 542 ∧ 2 ∣ b ∧ IsSquare ((542 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 542 ∧ Odd b ∧ IsSquare ((2 * (542 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_543 (ho : Odd 543) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 543 ∧ 2 ∣ b ∧ IsSquare ((543 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 543 ∧ Odd b ∧ IsSquare ((2 * (543 - b)) * b.totient) :=
  absurd ⟨36, by norm_num, by norm_num, by norm_num, ⟨78, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_544 (ho : Odd 544) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 544 ∧ 2 ∣ b ∧ IsSquare ((544 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 544 ∧ Odd b ∧ IsSquare ((2 * (544 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_545 (ho : Odd 545) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 545 ∧ 2 ∣ b ∧ IsSquare ((545 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 545 ∧ Odd b ∧ IsSquare ((2 * (545 - b)) * b.totient) :=
  absurd ⟨300, by norm_num, by norm_num, by norm_num, ⟨140, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_546 (ho : Odd 546) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 546 ∧ 2 ∣ b ∧ IsSquare ((546 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 546 ∧ Odd b ∧ IsSquare ((2 * (546 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_547 (ho : Odd 547) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 547 ∧ 2 ∣ b ∧ IsSquare ((547 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 547 ∧ Odd b ∧ IsSquare ((2 * (547 - b)) * b.totient) :=
  absurd ⟨520, by norm_num, by norm_num, by norm_num, ⟨72, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_548 (ho : Odd 548) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 548 ∧ 2 ∣ b ∧ IsSquare ((548 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 548 ∧ Odd b ∧ IsSquare ((2 * (548 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_549 (ho : Odd 549) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 549 ∧ 2 ∣ b ∧ IsSquare ((549 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 549 ∧ Odd b ∧ IsSquare ((2 * (549 - b)) * b.totient) :=
  absurd ⟨42, by norm_num, by norm_num, by norm_num, ⟨78, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_550 (ho : Odd 550) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 550 ∧ 2 ∣ b ∧ IsSquare ((550 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 550 ∧ Odd b ∧ IsSquare ((2 * (550 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_551 (ho : Odd 551) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 551 ∧ 2 ∣ b ∧ IsSquare ((551 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 551 ∧ Odd b ∧ IsSquare ((2 * (551 - b)) * b.totient) :=
  absurd ⟨476, by norm_num, by norm_num, by norm_num, ⟨120, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_552 (ho : Odd 552) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 552 ∧ 2 ∣ b ∧ IsSquare ((552 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 552 ∧ Odd b ∧ IsSquare ((2 * (552 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_553 (ho : Odd 553) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 553 ∧ 2 ∣ b ∧ IsSquare ((553 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 553 ∧ Odd b ∧ IsSquare ((2 * (553 - b)) * b.totient) :=
  absurd ⟨192, by norm_num, by norm_num, by norm_num, ⟨152, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_554 (ho : Odd 554) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 554 ∧ 2 ∣ b ∧ IsSquare ((554 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 554 ∧ Odd b ∧ IsSquare ((2 * (554 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_555 (ho : Odd 555) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 555 ∧ 2 ∣ b ∧ IsSquare ((555 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 555 ∧ Odd b ∧ IsSquare ((2 * (555 - b)) * b.totient) :=
  absurd ⟨114, by norm_num, by norm_num, by norm_num, ⟨126, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_556 (ho : Odd 556) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 556 ∧ 2 ∣ b ∧ IsSquare ((556 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 556 ∧ Odd b ∧ IsSquare ((2 * (556 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_557 (ho : Odd 557) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 557 ∧ 2 ∣ b ∧ IsSquare ((557 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 557 ∧ Odd b ∧ IsSquare ((2 * (557 - b)) * b.totient) :=
  ⟨73, by norm_num, by norm_num, by decide, ⟨264, by set_option maxRecDepth 100000 in decide⟩⟩
private theorem exists_558 (ho : Odd 558) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 558 ∧ 2 ∣ b ∧ IsSquare ((558 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 558 ∧ Odd b ∧ IsSquare ((2 * (558 - b)) * b.totient) :=
  absurd ho (by decide)
private theorem exists_559 (ho : Odd 559) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < 559 ∧ 2 ∣ b ∧ IsSquare ((559 - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < 559 ∧ Odd b ∧ IsSquare ((2 * (559 - b)) * b.totient) :=
  absurd ⟨434, by norm_num, by norm_num, by norm_num, ⟨150, by set_option maxRecDepth 100000 in decide⟩⟩ hc
private theorem exists_block_402_421 (m : ℕ) (hlo : 402 ≤ m) (hhi : m ≤ 421) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_402 ho hc
  · exact exists_403 ho hc
  · exact exists_404 ho hc
  · exact exists_405 ho hc
  · exact exists_406 ho hc
  · exact exists_407 ho hc
  · exact exists_408 ho hc
  · exact exists_409 ho hc
  · exact exists_410 ho hc
  · exact exists_411 ho hc
  · exact exists_412 ho hc
  · exact exists_413 ho hc
  · exact exists_414 ho hc
  · exact exists_415 ho hc
  · exact exists_416 ho hc
  · exact exists_417 ho hc
  · exact exists_418 ho hc
  · exact exists_419 ho hc
  · exact exists_420 ho hc
  · exact exists_421 ho hc
private theorem exists_block_422_441 (m : ℕ) (hlo : 422 ≤ m) (hhi : m ≤ 441) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_422 ho hc
  · exact exists_423 ho hc
  · exact exists_424 ho hc
  · exact exists_425 ho hc
  · exact exists_426 ho hc
  · exact exists_427 ho hc
  · exact exists_428 ho hc
  · exact exists_429 ho hc
  · exact exists_430 ho hc
  · exact exists_431 ho hc
  · exact exists_432 ho hc
  · exact exists_433 ho hc
  · exact exists_434 ho hc
  · exact exists_435 ho hc
  · exact exists_436 ho hc
  · exact exists_437 ho hc
  · exact exists_438 ho hc
  · exact exists_439 ho hc
  · exact exists_440 ho hc
  · exact exists_441 ho hc
private theorem exists_block_442_461 (m : ℕ) (hlo : 442 ≤ m) (hhi : m ≤ 461) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_442 ho hc
  · exact exists_443 ho hc
  · exact exists_444 ho hc
  · exact exists_445 ho hc
  · exact exists_446 ho hc
  · exact exists_447 ho hc
  · exact exists_448 ho hc
  · exact exists_449 ho hc
  · exact exists_450 ho hc
  · exact exists_451 ho hc
  · exact exists_452 ho hc
  · exact exists_453 ho hc
  · exact exists_454 ho hc
  · exact exists_455 ho hc
  · exact exists_456 ho hc
  · exact exists_457 ho hc
  · exact exists_458 ho hc
  · exact exists_459 ho hc
  · exact exists_460 ho hc
  · exact exists_461 ho hc
private theorem exists_block_462_481 (m : ℕ) (hlo : 462 ≤ m) (hhi : m ≤ 481) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_462 ho hc
  · exact exists_463 ho hc
  · exact exists_464 ho hc
  · exact exists_465 ho hc
  · exact exists_466 ho hc
  · exact exists_467 ho hc
  · exact exists_468 ho hc
  · exact exists_469 ho hc
  · exact exists_470 ho hc
  · exact exists_471 ho hc
  · exact exists_472 ho hc
  · exact exists_473 ho hc
  · exact exists_474 ho hc
  · exact exists_475 ho hc
  · exact exists_476 ho hc
  · exact exists_477 ho hc
  · exact exists_478 ho hc
  · exact exists_479 ho hc
  · exact exists_480 ho hc
  · exact exists_481 ho hc
private theorem exists_block_482_501 (m : ℕ) (hlo : 482 ≤ m) (hhi : m ≤ 501) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_482 ho hc
  · exact exists_483 ho hc
  · exact exists_484 ho hc
  · exact exists_485 ho hc
  · exact exists_486 ho hc
  · exact exists_487 ho hc
  · exact exists_488 ho hc
  · exact exists_489 ho hc
  · exact exists_490 ho hc
  · exact exists_491 ho hc
  · exact exists_492 ho hc
  · exact exists_493 ho hc
  · exact exists_494 ho hc
  · exact exists_495 ho hc
  · exact exists_496 ho hc
  · exact exists_497 ho hc
  · exact exists_498 ho hc
  · exact exists_499 ho hc
  · exact exists_500 ho hc
  · exact exists_501 ho hc
private theorem exists_block_502_521 (m : ℕ) (hlo : 502 ≤ m) (hhi : m ≤ 521) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_502 ho hc
  · exact exists_503 ho hc
  · exact exists_504 ho hc
  · exact exists_505 ho hc
  · exact exists_506 ho hc
  · exact exists_507 ho hc
  · exact exists_508 ho hc
  · exact exists_509 ho hc
  · exact exists_510 ho hc
  · exact exists_511 ho hc
  · exact exists_512 ho hc
  · exact exists_513 ho hc
  · exact exists_514 ho hc
  · exact exists_515 ho hc
  · exact exists_516 ho hc
  · exact exists_517 ho hc
  · exact exists_518 ho hc
  · exact exists_519 ho hc
  · exact exists_520 ho hc
  · exact exists_521 ho hc
private theorem exists_block_522_541 (m : ℕ) (hlo : 522 ≤ m) (hhi : m ≤ 541) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_522 ho hc
  · exact exists_523 ho hc
  · exact exists_524 ho hc
  · exact exists_525 ho hc
  · exact exists_526 ho hc
  · exact exists_527 ho hc
  · exact exists_528 ho hc
  · exact exists_529 ho hc
  · exact exists_530 ho hc
  · exact exists_531 ho hc
  · exact exists_532 ho hc
  · exact exists_533 ho hc
  · exact exists_534 ho hc
  · exact exists_535 ho hc
  · exact exists_536 ho hc
  · exact exists_537 ho hc
  · exact exists_538 ho hc
  · exact exists_539 ho hc
  · exact exists_540 ho hc
  · exact exists_541 ho hc
private theorem exists_block_542_559 (m : ℕ) (hlo : 542 ≤ m) (hhi : m ≤ 559) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  interval_cases m
  · exact exists_542 ho hc
  · exact exists_543 ho hc
  · exact exists_544 ho hc
  · exact exists_545 ho hc
  · exact exists_546 ho hc
  · exact exists_547 ho hc
  · exact exists_548 ho hc
  · exact exists_549 ho hc
  · exact exists_550 ho hc
  · exact exists_551 ho hc
  · exact exists_552 ho hc
  · exact exists_553 ho hc
  · exact exists_554 ho hc
  · exact exists_555 ho hc
  · exact exists_556 ho hc
  · exact exists_557 ho hc
  · exact exists_558 ho hc
  · exact exists_559 ho hc

private theorem exists_of_range (m : ℕ) (hn : 401 < m) (hN : m ≤ 559) (ho : Odd m) (hc : (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient))) :
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient) := by
  rcases Nat.lt_or_ge m 422 with h422 | h422
  · exact exists_block_402_421 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h422) ho hc
  rcases Nat.lt_or_ge m 442 with h442 | h442
  · exact exists_block_422_441 m h422 (Nat.lt_succ_iff.mp h442) ho hc
  rcases Nat.lt_or_ge m 462 with h462 | h462
  · exact exists_block_442_461 m h442 (Nat.lt_succ_iff.mp h462) ho hc
  rcases Nat.lt_or_ge m 482 with h482 | h482
  · exact exists_block_462_481 m h462 (Nat.lt_succ_iff.mp h482) ho hc
  rcases Nat.lt_or_ge m 502 with h502 | h502
  · exact exists_block_482_501 m h482 (Nat.lt_succ_iff.mp h502) ho hc
  rcases Nat.lt_or_ge m 522 with h522 | h522
  · exact exists_block_502_521 m h502 (Nat.lt_succ_iff.mp h522) ho hc
  rcases Nat.lt_or_ge m 542 with h542 | h542
  · exact exists_block_522_541 m h522 (Nat.lt_succ_iff.mp h542) ho hc
  exact exists_block_542_559 m h542 hN ho hc

def H1 : Prop :=
  ∀ m : ℕ, 401 < m → m ≤ 559 → Odd m → (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)) →
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient)

def H2 : Prop :=
  ∀ m : ℕ, 559 < m → Odd m → (¬ ∃ b : ℕ, 0 < b ∧ b < m ∧ 2 ∣ b ∧ IsSquare ((m - b) * b.totient)) →
    ∃ b : ℕ, 0 < b ∧ b < m ∧ Odd b ∧ IsSquare ((2 * (m - b)) * b.totient)

theorem H1_holds : H1 := by
  intro m hn hN ho hc
  exact exists_of_range m hn hN ho hc

theorem main : H1 → H2 → OMA.R_OeisA236998_conjecture_3_R1_H2_R1.H2 := by
  intro h1 h2 m hn ho hc
  rcases Nat.lt_or_ge 559 m with h | h
  · exact h2 m h ho hc
  · exact h1 m hn h ho hc

end OMA.R_OeisA236998_conjecture_3_R1_H2_R1_H2_R1
