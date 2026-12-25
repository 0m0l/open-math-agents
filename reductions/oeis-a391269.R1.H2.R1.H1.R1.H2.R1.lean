import OMAReductions.R_oeis_a391269_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391269.R1.H2.R1.H1.R1 at p = 550 (cases in [401, 550]). -/

namespace OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a391269

private lemma gpf_eq (m p : ℕ) (fs : List ℕ) (hprod : fs.prod = m)
    (hprimes : ∀ q ∈ fs, q.Prime) (hmem : p ∈ fs) (hle : ∀ q ∈ fs, q ≤ p) :
    gpf m = p := by
  have hm0 : m ≠ 0 := by
    rw [← hprod]; exact List.prod_ne_zero (fun h => (hprimes 0 h).ne_zero rfl)
  have hpf : m.primeFactors = fs.toFinset := by
    ext q
    simp only [Nat.mem_primeFactors, List.mem_toFinset, ne_eq, hm0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hq, hd⟩
      exact mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq) (fun b hb => Nat.prime_iff.mp (hprimes b hb)) (hprod ▸ hd)
    · intro hq
      exact ⟨hprimes q hq, hprod ▸ List.dvd_prod hq⟩
  unfold gpf
  rw [hpf]
  exact le_antisymm (Finset.sup_le fun q hq => hle q (List.mem_toFinset.mp hq))
    (Finset.le_sup (f := id) (List.mem_toFinset.mpr hmem))



private theorem exists_401 (hp1 : Nat.Prime 401) (hp2 : Nat.Prime (2 * 401 + 1)) (hp3 : Nat.Prime (4 * 401 + 3)) (hp4 : Nat.Prime (8 * 401 + 7)) : ∃ j : ℕ, g^[j] (8 * 401 + 7) ≤ 401 :=
  absurd hp2 (by norm_num)
private theorem exists_402 (hp1 : Nat.Prime 402) (hp2 : Nat.Prime (2 * 402 + 1)) (hp3 : Nat.Prime (4 * 402 + 3)) (hp4 : Nat.Prime (8 * 402 + 7)) : ∃ j : ℕ, g^[j] (8 * 402 + 7) ≤ 402 :=
  absurd hp1 (by norm_num)
private theorem exists_403 (hp1 : Nat.Prime 403) (hp2 : Nat.Prime (2 * 403 + 1)) (hp3 : Nat.Prime (4 * 403 + 3)) (hp4 : Nat.Prime (8 * 403 + 7)) : ∃ j : ℕ, g^[j] (8 * 403 + 7) ≤ 403 :=
  absurd hp1 (by norm_num)
private theorem exists_404 (hp1 : Nat.Prime 404) (hp2 : Nat.Prime (2 * 404 + 1)) (hp3 : Nat.Prime (4 * 404 + 3)) (hp4 : Nat.Prime (8 * 404 + 7)) : ∃ j : ℕ, g^[j] (8 * 404 + 7) ≤ 404 :=
  absurd hp1 (by norm_num)
private theorem exists_405 (hp1 : Nat.Prime 405) (hp2 : Nat.Prime (2 * 405 + 1)) (hp3 : Nat.Prime (4 * 405 + 3)) (hp4 : Nat.Prime (8 * 405 + 7)) : ∃ j : ℕ, g^[j] (8 * 405 + 7) ≤ 405 :=
  absurd hp1 (by norm_num)
private theorem exists_406 (hp1 : Nat.Prime 406) (hp2 : Nat.Prime (2 * 406 + 1)) (hp3 : Nat.Prime (4 * 406 + 3)) (hp4 : Nat.Prime (8 * 406 + 7)) : ∃ j : ℕ, g^[j] (8 * 406 + 7) ≤ 406 :=
  absurd hp1 (by norm_num)
private theorem exists_407 (hp1 : Nat.Prime 407) (hp2 : Nat.Prime (2 * 407 + 1)) (hp3 : Nat.Prime (4 * 407 + 3)) (hp4 : Nat.Prime (8 * 407 + 7)) : ∃ j : ℕ, g^[j] (8 * 407 + 7) ≤ 407 :=
  absurd hp1 (by norm_num)
private theorem exists_408 (hp1 : Nat.Prime 408) (hp2 : Nat.Prime (2 * 408 + 1)) (hp3 : Nat.Prime (4 * 408 + 3)) (hp4 : Nat.Prime (8 * 408 + 7)) : ∃ j : ℕ, g^[j] (8 * 408 + 7) ≤ 408 :=
  absurd hp1 (by norm_num)
private theorem exists_409 (hp1 : Nat.Prime 409) (hp2 : Nat.Prime (2 * 409 + 1)) (hp3 : Nat.Prime (4 * 409 + 3)) (hp4 : Nat.Prime (8 * 409 + 7)) : ∃ j : ℕ, g^[j] (8 * 409 + 7) ≤ 409 :=
  absurd hp2 (by norm_num)
private theorem exists_410 (hp1 : Nat.Prime 410) (hp2 : Nat.Prime (2 * 410 + 1)) (hp3 : Nat.Prime (4 * 410 + 3)) (hp4 : Nat.Prime (8 * 410 + 7)) : ∃ j : ℕ, g^[j] (8 * 410 + 7) ≤ 410 :=
  absurd hp1 (by norm_num)
private theorem exists_411 (hp1 : Nat.Prime 411) (hp2 : Nat.Prime (2 * 411 + 1)) (hp3 : Nat.Prime (4 * 411 + 3)) (hp4 : Nat.Prime (8 * 411 + 7)) : ∃ j : ℕ, g^[j] (8 * 411 + 7) ≤ 411 :=
  absurd hp1 (by norm_num)
private theorem exists_412 (hp1 : Nat.Prime 412) (hp2 : Nat.Prime (2 * 412 + 1)) (hp3 : Nat.Prime (4 * 412 + 3)) (hp4 : Nat.Prime (8 * 412 + 7)) : ∃ j : ℕ, g^[j] (8 * 412 + 7) ≤ 412 :=
  absurd hp1 (by norm_num)
private theorem exists_413 (hp1 : Nat.Prime 413) (hp2 : Nat.Prime (2 * 413 + 1)) (hp3 : Nat.Prime (4 * 413 + 3)) (hp4 : Nat.Prime (8 * 413 + 7)) : ∃ j : ℕ, g^[j] (8 * 413 + 7) ≤ 413 :=
  absurd hp1 (by norm_num)
private theorem exists_414 (hp1 : Nat.Prime 414) (hp2 : Nat.Prime (2 * 414 + 1)) (hp3 : Nat.Prime (4 * 414 + 3)) (hp4 : Nat.Prime (8 * 414 + 7)) : ∃ j : ℕ, g^[j] (8 * 414 + 7) ≤ 414 :=
  absurd hp1 (by norm_num)
private theorem exists_415 (hp1 : Nat.Prime 415) (hp2 : Nat.Prime (2 * 415 + 1)) (hp3 : Nat.Prime (4 * 415 + 3)) (hp4 : Nat.Prime (8 * 415 + 7)) : ∃ j : ℕ, g^[j] (8 * 415 + 7) ≤ 415 :=
  absurd hp1 (by norm_num)
private theorem exists_416 (hp1 : Nat.Prime 416) (hp2 : Nat.Prime (2 * 416 + 1)) (hp3 : Nat.Prime (4 * 416 + 3)) (hp4 : Nat.Prime (8 * 416 + 7)) : ∃ j : ℕ, g^[j] (8 * 416 + 7) ≤ 416 :=
  absurd hp1 (by norm_num)
private theorem exists_417 (hp1 : Nat.Prime 417) (hp2 : Nat.Prime (2 * 417 + 1)) (hp3 : Nat.Prime (4 * 417 + 3)) (hp4 : Nat.Prime (8 * 417 + 7)) : ∃ j : ℕ, g^[j] (8 * 417 + 7) ≤ 417 :=
  absurd hp1 (by norm_num)
private theorem exists_418 (hp1 : Nat.Prime 418) (hp2 : Nat.Prime (2 * 418 + 1)) (hp3 : Nat.Prime (4 * 418 + 3)) (hp4 : Nat.Prime (8 * 418 + 7)) : ∃ j : ℕ, g^[j] (8 * 418 + 7) ≤ 418 :=
  absurd hp1 (by norm_num)
private theorem exists_419 (hp1 : Nat.Prime 419) (hp2 : Nat.Prime (2 * 419 + 1)) (hp3 : Nat.Prime (4 * 419 + 3)) (hp4 : Nat.Prime (8 * 419 + 7)) : ∃ j : ℕ, g^[j] (8 * 419 + 7) ≤ 419 :=
  absurd hp3 (by norm_num)
private theorem exists_420 (hp1 : Nat.Prime 420) (hp2 : Nat.Prime (2 * 420 + 1)) (hp3 : Nat.Prime (4 * 420 + 3)) (hp4 : Nat.Prime (8 * 420 + 7)) : ∃ j : ℕ, g^[j] (8 * 420 + 7) ≤ 420 :=
  absurd hp1 (by norm_num)
private theorem exists_421 (hp1 : Nat.Prime 421) (hp2 : Nat.Prime (2 * 421 + 1)) (hp3 : Nat.Prime (4 * 421 + 3)) (hp4 : Nat.Prime (8 * 421 + 7)) : ∃ j : ℕ, g^[j] (8 * 421 + 7) ≤ 421 :=
  absurd hp2 (by norm_num)
private theorem exists_422 (hp1 : Nat.Prime 422) (hp2 : Nat.Prime (2 * 422 + 1)) (hp3 : Nat.Prime (4 * 422 + 3)) (hp4 : Nat.Prime (8 * 422 + 7)) : ∃ j : ℕ, g^[j] (8 * 422 + 7) ≤ 422 :=
  absurd hp1 (by norm_num)
private theorem exists_423 (hp1 : Nat.Prime 423) (hp2 : Nat.Prime (2 * 423 + 1)) (hp3 : Nat.Prime (4 * 423 + 3)) (hp4 : Nat.Prime (8 * 423 + 7)) : ∃ j : ℕ, g^[j] (8 * 423 + 7) ≤ 423 :=
  absurd hp1 (by norm_num)
private theorem exists_424 (hp1 : Nat.Prime 424) (hp2 : Nat.Prime (2 * 424 + 1)) (hp3 : Nat.Prime (4 * 424 + 3)) (hp4 : Nat.Prime (8 * 424 + 7)) : ∃ j : ℕ, g^[j] (8 * 424 + 7) ≤ 424 :=
  absurd hp1 (by norm_num)
private theorem exists_425 (hp1 : Nat.Prime 425) (hp2 : Nat.Prime (2 * 425 + 1)) (hp3 : Nat.Prime (4 * 425 + 3)) (hp4 : Nat.Prime (8 * 425 + 7)) : ∃ j : ℕ, g^[j] (8 * 425 + 7) ≤ 425 :=
  absurd hp1 (by norm_num)
private theorem exists_426 (hp1 : Nat.Prime 426) (hp2 : Nat.Prime (2 * 426 + 1)) (hp3 : Nat.Prime (4 * 426 + 3)) (hp4 : Nat.Prime (8 * 426 + 7)) : ∃ j : ℕ, g^[j] (8 * 426 + 7) ≤ 426 :=
  absurd hp1 (by norm_num)
private theorem exists_427 (hp1 : Nat.Prime 427) (hp2 : Nat.Prime (2 * 427 + 1)) (hp3 : Nat.Prime (4 * 427 + 3)) (hp4 : Nat.Prime (8 * 427 + 7)) : ∃ j : ℕ, g^[j] (8 * 427 + 7) ≤ 427 :=
  absurd hp1 (by norm_num)
private theorem exists_428 (hp1 : Nat.Prime 428) (hp2 : Nat.Prime (2 * 428 + 1)) (hp3 : Nat.Prime (4 * 428 + 3)) (hp4 : Nat.Prime (8 * 428 + 7)) : ∃ j : ℕ, g^[j] (8 * 428 + 7) ≤ 428 :=
  absurd hp1 (by norm_num)
private theorem exists_429 (hp1 : Nat.Prime 429) (hp2 : Nat.Prime (2 * 429 + 1)) (hp3 : Nat.Prime (4 * 429 + 3)) (hp4 : Nat.Prime (8 * 429 + 7)) : ∃ j : ℕ, g^[j] (8 * 429 + 7) ≤ 429 :=
  absurd hp1 (by norm_num)
private theorem exists_430 (hp1 : Nat.Prime 430) (hp2 : Nat.Prime (2 * 430 + 1)) (hp3 : Nat.Prime (4 * 430 + 3)) (hp4 : Nat.Prime (8 * 430 + 7)) : ∃ j : ℕ, g^[j] (8 * 430 + 7) ≤ 430 :=
  absurd hp1 (by norm_num)
private theorem exists_431 (hp1 : Nat.Prime 431) (hp2 : Nat.Prime (2 * 431 + 1)) (hp3 : Nat.Prime (4 * 431 + 3)) (hp4 : Nat.Prime (8 * 431 + 7)) : ∃ j : ℕ, g^[j] (8 * 431 + 7) ≤ 431 :=
  absurd hp3 (by norm_num)
private theorem exists_432 (hp1 : Nat.Prime 432) (hp2 : Nat.Prime (2 * 432 + 1)) (hp3 : Nat.Prime (4 * 432 + 3)) (hp4 : Nat.Prime (8 * 432 + 7)) : ∃ j : ℕ, g^[j] (8 * 432 + 7) ≤ 432 :=
  absurd hp1 (by norm_num)
private theorem exists_433 (hp1 : Nat.Prime 433) (hp2 : Nat.Prime (2 * 433 + 1)) (hp3 : Nat.Prime (4 * 433 + 3)) (hp4 : Nat.Prime (8 * 433 + 7)) : ∃ j : ℕ, g^[j] (8 * 433 + 7) ≤ 433 :=
  absurd hp2 (by norm_num)
private theorem exists_434 (hp1 : Nat.Prime 434) (hp2 : Nat.Prime (2 * 434 + 1)) (hp3 : Nat.Prime (4 * 434 + 3)) (hp4 : Nat.Prime (8 * 434 + 7)) : ∃ j : ℕ, g^[j] (8 * 434 + 7) ≤ 434 :=
  absurd hp1 (by norm_num)
private theorem exists_435 (hp1 : Nat.Prime 435) (hp2 : Nat.Prime (2 * 435 + 1)) (hp3 : Nat.Prime (4 * 435 + 3)) (hp4 : Nat.Prime (8 * 435 + 7)) : ∃ j : ℕ, g^[j] (8 * 435 + 7) ≤ 435 :=
  absurd hp1 (by norm_num)
private theorem exists_436 (hp1 : Nat.Prime 436) (hp2 : Nat.Prime (2 * 436 + 1)) (hp3 : Nat.Prime (4 * 436 + 3)) (hp4 : Nat.Prime (8 * 436 + 7)) : ∃ j : ℕ, g^[j] (8 * 436 + 7) ≤ 436 :=
  absurd hp1 (by norm_num)
private theorem exists_437 (hp1 : Nat.Prime 437) (hp2 : Nat.Prime (2 * 437 + 1)) (hp3 : Nat.Prime (4 * 437 + 3)) (hp4 : Nat.Prime (8 * 437 + 7)) : ∃ j : ℕ, g^[j] (8 * 437 + 7) ≤ 437 :=
  absurd hp1 (by norm_num)
private theorem exists_438 (hp1 : Nat.Prime 438) (hp2 : Nat.Prime (2 * 438 + 1)) (hp3 : Nat.Prime (4 * 438 + 3)) (hp4 : Nat.Prime (8 * 438 + 7)) : ∃ j : ℕ, g^[j] (8 * 438 + 7) ≤ 438 :=
  absurd hp1 (by norm_num)
private theorem exists_439 (hp1 : Nat.Prime 439) (hp2 : Nat.Prime (2 * 439 + 1)) (hp3 : Nat.Prime (4 * 439 + 3)) (hp4 : Nat.Prime (8 * 439 + 7)) : ∃ j : ℕ, g^[j] (8 * 439 + 7) ≤ 439 :=
  absurd hp2 (by norm_num)
private theorem exists_440 (hp1 : Nat.Prime 440) (hp2 : Nat.Prime (2 * 440 + 1)) (hp3 : Nat.Prime (4 * 440 + 3)) (hp4 : Nat.Prime (8 * 440 + 7)) : ∃ j : ℕ, g^[j] (8 * 440 + 7) ≤ 440 :=
  absurd hp1 (by norm_num)
private theorem exists_441 (hp1 : Nat.Prime 441) (hp2 : Nat.Prime (2 * 441 + 1)) (hp3 : Nat.Prime (4 * 441 + 3)) (hp4 : Nat.Prime (8 * 441 + 7)) : ∃ j : ℕ, g^[j] (8 * 441 + 7) ≤ 441 :=
  absurd hp1 (by norm_num)
private theorem exists_442 (hp1 : Nat.Prime 442) (hp2 : Nat.Prime (2 * 442 + 1)) (hp3 : Nat.Prime (4 * 442 + 3)) (hp4 : Nat.Prime (8 * 442 + 7)) : ∃ j : ℕ, g^[j] (8 * 442 + 7) ≤ 442 :=
  absurd hp1 (by norm_num)
private theorem exists_443 (hp1 : Nat.Prime 443) (hp2 : Nat.Prime (2 * 443 + 1)) (hp3 : Nat.Prime (4 * 443 + 3)) (hp4 : Nat.Prime (8 * 443 + 7)) : ∃ j : ℕ, g^[j] (8 * 443 + 7) ≤ 443 :=
  absurd hp3 (by norm_num)
private theorem exists_444 (hp1 : Nat.Prime 444) (hp2 : Nat.Prime (2 * 444 + 1)) (hp3 : Nat.Prime (4 * 444 + 3)) (hp4 : Nat.Prime (8 * 444 + 7)) : ∃ j : ℕ, g^[j] (8 * 444 + 7) ≤ 444 :=
  absurd hp1 (by norm_num)
private theorem exists_445 (hp1 : Nat.Prime 445) (hp2 : Nat.Prime (2 * 445 + 1)) (hp3 : Nat.Prime (4 * 445 + 3)) (hp4 : Nat.Prime (8 * 445 + 7)) : ∃ j : ℕ, g^[j] (8 * 445 + 7) ≤ 445 :=
  absurd hp1 (by norm_num)
private theorem exists_446 (hp1 : Nat.Prime 446) (hp2 : Nat.Prime (2 * 446 + 1)) (hp3 : Nat.Prime (4 * 446 + 3)) (hp4 : Nat.Prime (8 * 446 + 7)) : ∃ j : ℕ, g^[j] (8 * 446 + 7) ≤ 446 :=
  absurd hp1 (by norm_num)
private theorem exists_447 (hp1 : Nat.Prime 447) (hp2 : Nat.Prime (2 * 447 + 1)) (hp3 : Nat.Prime (4 * 447 + 3)) (hp4 : Nat.Prime (8 * 447 + 7)) : ∃ j : ℕ, g^[j] (8 * 447 + 7) ≤ 447 :=
  absurd hp1 (by norm_num)
private theorem exists_448 (hp1 : Nat.Prime 448) (hp2 : Nat.Prime (2 * 448 + 1)) (hp3 : Nat.Prime (4 * 448 + 3)) (hp4 : Nat.Prime (8 * 448 + 7)) : ∃ j : ℕ, g^[j] (8 * 448 + 7) ≤ 448 :=
  absurd hp1 (by norm_num)
private theorem exists_449 (hp1 : Nat.Prime 449) (hp2 : Nat.Prime (2 * 449 + 1)) (hp3 : Nat.Prime (4 * 449 + 3)) (hp4 : Nat.Prime (8 * 449 + 7)) : ∃ j : ℕ, g^[j] (8 * 449 + 7) ≤ 449 :=
  absurd hp2 (by norm_num)
private theorem exists_450 (hp1 : Nat.Prime 450) (hp2 : Nat.Prime (2 * 450 + 1)) (hp3 : Nat.Prime (4 * 450 + 3)) (hp4 : Nat.Prime (8 * 450 + 7)) : ∃ j : ℕ, g^[j] (8 * 450 + 7) ≤ 450 :=
  absurd hp1 (by norm_num)
private theorem exists_451 (hp1 : Nat.Prime 451) (hp2 : Nat.Prime (2 * 451 + 1)) (hp3 : Nat.Prime (4 * 451 + 3)) (hp4 : Nat.Prime (8 * 451 + 7)) : ∃ j : ℕ, g^[j] (8 * 451 + 7) ≤ 451 :=
  absurd hp1 (by norm_num)
private theorem exists_452 (hp1 : Nat.Prime 452) (hp2 : Nat.Prime (2 * 452 + 1)) (hp3 : Nat.Prime (4 * 452 + 3)) (hp4 : Nat.Prime (8 * 452 + 7)) : ∃ j : ℕ, g^[j] (8 * 452 + 7) ≤ 452 :=
  absurd hp1 (by norm_num)
private theorem exists_453 (hp1 : Nat.Prime 453) (hp2 : Nat.Prime (2 * 453 + 1)) (hp3 : Nat.Prime (4 * 453 + 3)) (hp4 : Nat.Prime (8 * 453 + 7)) : ∃ j : ℕ, g^[j] (8 * 453 + 7) ≤ 453 :=
  absurd hp1 (by norm_num)
private theorem exists_454 (hp1 : Nat.Prime 454) (hp2 : Nat.Prime (2 * 454 + 1)) (hp3 : Nat.Prime (4 * 454 + 3)) (hp4 : Nat.Prime (8 * 454 + 7)) : ∃ j : ℕ, g^[j] (8 * 454 + 7) ≤ 454 :=
  absurd hp1 (by norm_num)
private theorem exists_455 (hp1 : Nat.Prime 455) (hp2 : Nat.Prime (2 * 455 + 1)) (hp3 : Nat.Prime (4 * 455 + 3)) (hp4 : Nat.Prime (8 * 455 + 7)) : ∃ j : ℕ, g^[j] (8 * 455 + 7) ≤ 455 :=
  absurd hp1 (by norm_num)
private theorem exists_456 (hp1 : Nat.Prime 456) (hp2 : Nat.Prime (2 * 456 + 1)) (hp3 : Nat.Prime (4 * 456 + 3)) (hp4 : Nat.Prime (8 * 456 + 7)) : ∃ j : ℕ, g^[j] (8 * 456 + 7) ≤ 456 :=
  absurd hp1 (by norm_num)
private theorem exists_457 (hp1 : Nat.Prime 457) (hp2 : Nat.Prime (2 * 457 + 1)) (hp3 : Nat.Prime (4 * 457 + 3)) (hp4 : Nat.Prime (8 * 457 + 7)) : ∃ j : ℕ, g^[j] (8 * 457 + 7) ≤ 457 :=
  absurd hp2 (by norm_num)
private theorem exists_458 (hp1 : Nat.Prime 458) (hp2 : Nat.Prime (2 * 458 + 1)) (hp3 : Nat.Prime (4 * 458 + 3)) (hp4 : Nat.Prime (8 * 458 + 7)) : ∃ j : ℕ, g^[j] (8 * 458 + 7) ≤ 458 :=
  absurd hp1 (by norm_num)
private theorem exists_459 (hp1 : Nat.Prime 459) (hp2 : Nat.Prime (2 * 459 + 1)) (hp3 : Nat.Prime (4 * 459 + 3)) (hp4 : Nat.Prime (8 * 459 + 7)) : ∃ j : ℕ, g^[j] (8 * 459 + 7) ≤ 459 :=
  absurd hp1 (by norm_num)
private theorem exists_460 (hp1 : Nat.Prime 460) (hp2 : Nat.Prime (2 * 460 + 1)) (hp3 : Nat.Prime (4 * 460 + 3)) (hp4 : Nat.Prime (8 * 460 + 7)) : ∃ j : ℕ, g^[j] (8 * 460 + 7) ≤ 460 :=
  absurd hp1 (by norm_num)
private theorem exists_461 (hp1 : Nat.Prime 461) (hp2 : Nat.Prime (2 * 461 + 1)) (hp3 : Nat.Prime (4 * 461 + 3)) (hp4 : Nat.Prime (8 * 461 + 7)) : ∃ j : ℕ, g^[j] (8 * 461 + 7) ≤ 461 :=
  absurd hp2 (by norm_num)
private theorem exists_462 (hp1 : Nat.Prime 462) (hp2 : Nat.Prime (2 * 462 + 1)) (hp3 : Nat.Prime (4 * 462 + 3)) (hp4 : Nat.Prime (8 * 462 + 7)) : ∃ j : ℕ, g^[j] (8 * 462 + 7) ≤ 462 :=
  absurd hp1 (by norm_num)
private theorem exists_463 (hp1 : Nat.Prime 463) (hp2 : Nat.Prime (2 * 463 + 1)) (hp3 : Nat.Prime (4 * 463 + 3)) (hp4 : Nat.Prime (8 * 463 + 7)) : ∃ j : ℕ, g^[j] (8 * 463 + 7) ≤ 463 :=
  absurd hp2 (by norm_num)
private theorem exists_464 (hp1 : Nat.Prime 464) (hp2 : Nat.Prime (2 * 464 + 1)) (hp3 : Nat.Prime (4 * 464 + 3)) (hp4 : Nat.Prime (8 * 464 + 7)) : ∃ j : ℕ, g^[j] (8 * 464 + 7) ≤ 464 :=
  absurd hp1 (by norm_num)
private theorem exists_465 (hp1 : Nat.Prime 465) (hp2 : Nat.Prime (2 * 465 + 1)) (hp3 : Nat.Prime (4 * 465 + 3)) (hp4 : Nat.Prime (8 * 465 + 7)) : ∃ j : ℕ, g^[j] (8 * 465 + 7) ≤ 465 :=
  absurd hp1 (by norm_num)
private theorem exists_466 (hp1 : Nat.Prime 466) (hp2 : Nat.Prime (2 * 466 + 1)) (hp3 : Nat.Prime (4 * 466 + 3)) (hp4 : Nat.Prime (8 * 466 + 7)) : ∃ j : ℕ, g^[j] (8 * 466 + 7) ≤ 466 :=
  absurd hp1 (by norm_num)
private theorem exists_467 (hp1 : Nat.Prime 467) (hp2 : Nat.Prime (2 * 467 + 1)) (hp3 : Nat.Prime (4 * 467 + 3)) (hp4 : Nat.Prime (8 * 467 + 7)) : ∃ j : ℕ, g^[j] (8 * 467 + 7) ≤ 467 :=
  absurd hp2 (by norm_num)
private theorem exists_468 (hp1 : Nat.Prime 468) (hp2 : Nat.Prime (2 * 468 + 1)) (hp3 : Nat.Prime (4 * 468 + 3)) (hp4 : Nat.Prime (8 * 468 + 7)) : ∃ j : ℕ, g^[j] (8 * 468 + 7) ≤ 468 :=
  absurd hp1 (by norm_num)
private theorem exists_469 (hp1 : Nat.Prime 469) (hp2 : Nat.Prime (2 * 469 + 1)) (hp3 : Nat.Prime (4 * 469 + 3)) (hp4 : Nat.Prime (8 * 469 + 7)) : ∃ j : ℕ, g^[j] (8 * 469 + 7) ≤ 469 :=
  absurd hp1 (by norm_num)
private theorem exists_470 (hp1 : Nat.Prime 470) (hp2 : Nat.Prime (2 * 470 + 1)) (hp3 : Nat.Prime (4 * 470 + 3)) (hp4 : Nat.Prime (8 * 470 + 7)) : ∃ j : ℕ, g^[j] (8 * 470 + 7) ≤ 470 :=
  absurd hp1 (by norm_num)
private theorem exists_471 (hp1 : Nat.Prime 471) (hp2 : Nat.Prime (2 * 471 + 1)) (hp3 : Nat.Prime (4 * 471 + 3)) (hp4 : Nat.Prime (8 * 471 + 7)) : ∃ j : ℕ, g^[j] (8 * 471 + 7) ≤ 471 :=
  absurd hp1 (by norm_num)
private theorem exists_472 (hp1 : Nat.Prime 472) (hp2 : Nat.Prime (2 * 472 + 1)) (hp3 : Nat.Prime (4 * 472 + 3)) (hp4 : Nat.Prime (8 * 472 + 7)) : ∃ j : ℕ, g^[j] (8 * 472 + 7) ≤ 472 :=
  absurd hp1 (by norm_num)
private theorem exists_473 (hp1 : Nat.Prime 473) (hp2 : Nat.Prime (2 * 473 + 1)) (hp3 : Nat.Prime (4 * 473 + 3)) (hp4 : Nat.Prime (8 * 473 + 7)) : ∃ j : ℕ, g^[j] (8 * 473 + 7) ≤ 473 :=
  absurd hp1 (by norm_num)
private theorem exists_474 (hp1 : Nat.Prime 474) (hp2 : Nat.Prime (2 * 474 + 1)) (hp3 : Nat.Prime (4 * 474 + 3)) (hp4 : Nat.Prime (8 * 474 + 7)) : ∃ j : ℕ, g^[j] (8 * 474 + 7) ≤ 474 :=
  absurd hp1 (by norm_num)
private theorem exists_475 (hp1 : Nat.Prime 475) (hp2 : Nat.Prime (2 * 475 + 1)) (hp3 : Nat.Prime (4 * 475 + 3)) (hp4 : Nat.Prime (8 * 475 + 7)) : ∃ j : ℕ, g^[j] (8 * 475 + 7) ≤ 475 :=
  absurd hp1 (by norm_num)
private theorem exists_476 (hp1 : Nat.Prime 476) (hp2 : Nat.Prime (2 * 476 + 1)) (hp3 : Nat.Prime (4 * 476 + 3)) (hp4 : Nat.Prime (8 * 476 + 7)) : ∃ j : ℕ, g^[j] (8 * 476 + 7) ≤ 476 :=
  absurd hp1 (by norm_num)
private theorem exists_477 (hp1 : Nat.Prime 477) (hp2 : Nat.Prime (2 * 477 + 1)) (hp3 : Nat.Prime (4 * 477 + 3)) (hp4 : Nat.Prime (8 * 477 + 7)) : ∃ j : ℕ, g^[j] (8 * 477 + 7) ≤ 477 :=
  absurd hp1 (by norm_num)
private theorem exists_478 (hp1 : Nat.Prime 478) (hp2 : Nat.Prime (2 * 478 + 1)) (hp3 : Nat.Prime (4 * 478 + 3)) (hp4 : Nat.Prime (8 * 478 + 7)) : ∃ j : ℕ, g^[j] (8 * 478 + 7) ≤ 478 :=
  absurd hp1 (by norm_num)
private theorem exists_479 (hp1 : Nat.Prime 479) (hp2 : Nat.Prime (2 * 479 + 1)) (hp3 : Nat.Prime (4 * 479 + 3)) (hp4 : Nat.Prime (8 * 479 + 7)) : ∃ j : ℕ, g^[j] (8 * 479 + 7) ≤ 479 :=
  absurd hp2 (by norm_num)
private theorem exists_480 (hp1 : Nat.Prime 480) (hp2 : Nat.Prime (2 * 480 + 1)) (hp3 : Nat.Prime (4 * 480 + 3)) (hp4 : Nat.Prime (8 * 480 + 7)) : ∃ j : ℕ, g^[j] (8 * 480 + 7) ≤ 480 :=
  absurd hp1 (by norm_num)
private theorem exists_481 (hp1 : Nat.Prime 481) (hp2 : Nat.Prime (2 * 481 + 1)) (hp3 : Nat.Prime (4 * 481 + 3)) (hp4 : Nat.Prime (8 * 481 + 7)) : ∃ j : ℕ, g^[j] (8 * 481 + 7) ≤ 481 :=
  absurd hp1 (by norm_num)
private theorem exists_482 (hp1 : Nat.Prime 482) (hp2 : Nat.Prime (2 * 482 + 1)) (hp3 : Nat.Prime (4 * 482 + 3)) (hp4 : Nat.Prime (8 * 482 + 7)) : ∃ j : ℕ, g^[j] (8 * 482 + 7) ≤ 482 :=
  absurd hp1 (by norm_num)
private theorem exists_483 (hp1 : Nat.Prime 483) (hp2 : Nat.Prime (2 * 483 + 1)) (hp3 : Nat.Prime (4 * 483 + 3)) (hp4 : Nat.Prime (8 * 483 + 7)) : ∃ j : ℕ, g^[j] (8 * 483 + 7) ≤ 483 :=
  absurd hp1 (by norm_num)
private theorem exists_484 (hp1 : Nat.Prime 484) (hp2 : Nat.Prime (2 * 484 + 1)) (hp3 : Nat.Prime (4 * 484 + 3)) (hp4 : Nat.Prime (8 * 484 + 7)) : ∃ j : ℕ, g^[j] (8 * 484 + 7) ≤ 484 :=
  absurd hp1 (by norm_num)
private theorem exists_485 (hp1 : Nat.Prime 485) (hp2 : Nat.Prime (2 * 485 + 1)) (hp3 : Nat.Prime (4 * 485 + 3)) (hp4 : Nat.Prime (8 * 485 + 7)) : ∃ j : ℕ, g^[j] (8 * 485 + 7) ≤ 485 :=
  absurd hp1 (by norm_num)
private theorem exists_486 (hp1 : Nat.Prime 486) (hp2 : Nat.Prime (2 * 486 + 1)) (hp3 : Nat.Prime (4 * 486 + 3)) (hp4 : Nat.Prime (8 * 486 + 7)) : ∃ j : ℕ, g^[j] (8 * 486 + 7) ≤ 486 :=
  absurd hp1 (by norm_num)
private theorem exists_487 (hp1 : Nat.Prime 487) (hp2 : Nat.Prime (2 * 487 + 1)) (hp3 : Nat.Prime (4 * 487 + 3)) (hp4 : Nat.Prime (8 * 487 + 7)) : ∃ j : ℕ, g^[j] (8 * 487 + 7) ≤ 487 :=
  absurd hp2 (by norm_num)
private theorem exists_488 (hp1 : Nat.Prime 488) (hp2 : Nat.Prime (2 * 488 + 1)) (hp3 : Nat.Prime (4 * 488 + 3)) (hp4 : Nat.Prime (8 * 488 + 7)) : ∃ j : ℕ, g^[j] (8 * 488 + 7) ≤ 488 :=
  absurd hp1 (by norm_num)
private theorem exists_489 (hp1 : Nat.Prime 489) (hp2 : Nat.Prime (2 * 489 + 1)) (hp3 : Nat.Prime (4 * 489 + 3)) (hp4 : Nat.Prime (8 * 489 + 7)) : ∃ j : ℕ, g^[j] (8 * 489 + 7) ≤ 489 :=
  absurd hp1 (by norm_num)
private theorem exists_490 (hp1 : Nat.Prime 490) (hp2 : Nat.Prime (2 * 490 + 1)) (hp3 : Nat.Prime (4 * 490 + 3)) (hp4 : Nat.Prime (8 * 490 + 7)) : ∃ j : ℕ, g^[j] (8 * 490 + 7) ≤ 490 :=
  absurd hp1 (by norm_num)
private theorem exists_491 (hp1 : Nat.Prime 491) (hp2 : Nat.Prime (2 * 491 + 1)) (hp3 : Nat.Prime (4 * 491 + 3)) (hp4 : Nat.Prime (8 * 491 + 7)) : ∃ j : ℕ, g^[j] (8 * 491 + 7) ≤ 491 :=
  absurd hp3 (by norm_num)
private theorem exists_492 (hp1 : Nat.Prime 492) (hp2 : Nat.Prime (2 * 492 + 1)) (hp3 : Nat.Prime (4 * 492 + 3)) (hp4 : Nat.Prime (8 * 492 + 7)) : ∃ j : ℕ, g^[j] (8 * 492 + 7) ≤ 492 :=
  absurd hp1 (by norm_num)
private theorem exists_493 (hp1 : Nat.Prime 493) (hp2 : Nat.Prime (2 * 493 + 1)) (hp3 : Nat.Prime (4 * 493 + 3)) (hp4 : Nat.Prime (8 * 493 + 7)) : ∃ j : ℕ, g^[j] (8 * 493 + 7) ≤ 493 :=
  absurd hp1 (by norm_num)
private theorem exists_494 (hp1 : Nat.Prime 494) (hp2 : Nat.Prime (2 * 494 + 1)) (hp3 : Nat.Prime (4 * 494 + 3)) (hp4 : Nat.Prime (8 * 494 + 7)) : ∃ j : ℕ, g^[j] (8 * 494 + 7) ≤ 494 :=
  absurd hp1 (by norm_num)
private theorem exists_495 (hp1 : Nat.Prime 495) (hp2 : Nat.Prime (2 * 495 + 1)) (hp3 : Nat.Prime (4 * 495 + 3)) (hp4 : Nat.Prime (8 * 495 + 7)) : ∃ j : ℕ, g^[j] (8 * 495 + 7) ≤ 495 :=
  absurd hp1 (by norm_num)
private theorem exists_496 (hp1 : Nat.Prime 496) (hp2 : Nat.Prime (2 * 496 + 1)) (hp3 : Nat.Prime (4 * 496 + 3)) (hp4 : Nat.Prime (8 * 496 + 7)) : ∃ j : ℕ, g^[j] (8 * 496 + 7) ≤ 496 :=
  absurd hp1 (by norm_num)
private theorem exists_497 (hp1 : Nat.Prime 497) (hp2 : Nat.Prime (2 * 497 + 1)) (hp3 : Nat.Prime (4 * 497 + 3)) (hp4 : Nat.Prime (8 * 497 + 7)) : ∃ j : ℕ, g^[j] (8 * 497 + 7) ≤ 497 :=
  absurd hp1 (by norm_num)
private theorem exists_498 (hp1 : Nat.Prime 498) (hp2 : Nat.Prime (2 * 498 + 1)) (hp3 : Nat.Prime (4 * 498 + 3)) (hp4 : Nat.Prime (8 * 498 + 7)) : ∃ j : ℕ, g^[j] (8 * 498 + 7) ≤ 498 :=
  absurd hp1 (by norm_num)
private theorem exists_499 (hp1 : Nat.Prime 499) (hp2 : Nat.Prime (2 * 499 + 1)) (hp3 : Nat.Prime (4 * 499 + 3)) (hp4 : Nat.Prime (8 * 499 + 7)) : ∃ j : ℕ, g^[j] (8 * 499 + 7) ≤ 499 :=
  absurd hp2 (by norm_num)
private theorem exists_500 (hp1 : Nat.Prime 500) (hp2 : Nat.Prime (2 * 500 + 1)) (hp3 : Nat.Prime (4 * 500 + 3)) (hp4 : Nat.Prime (8 * 500 + 7)) : ∃ j : ℕ, g^[j] (8 * 500 + 7) ≤ 500 :=
  absurd hp1 (by norm_num)
private theorem exists_501 (hp1 : Nat.Prime 501) (hp2 : Nat.Prime (2 * 501 + 1)) (hp3 : Nat.Prime (4 * 501 + 3)) (hp4 : Nat.Prime (8 * 501 + 7)) : ∃ j : ℕ, g^[j] (8 * 501 + 7) ≤ 501 :=
  absurd hp1 (by norm_num)
private theorem exists_502 (hp1 : Nat.Prime 502) (hp2 : Nat.Prime (2 * 502 + 1)) (hp3 : Nat.Prime (4 * 502 + 3)) (hp4 : Nat.Prime (8 * 502 + 7)) : ∃ j : ℕ, g^[j] (8 * 502 + 7) ≤ 502 :=
  absurd hp1 (by norm_num)
private theorem exists_503 (hp1 : Nat.Prime 503) (hp2 : Nat.Prime (2 * 503 + 1)) (hp3 : Nat.Prime (4 * 503 + 3)) (hp4 : Nat.Prime (8 * 503 + 7)) : ∃ j : ℕ, g^[j] (8 * 503 + 7) ≤ 503 :=
  absurd hp2 (by norm_num)
private theorem exists_504 (hp1 : Nat.Prime 504) (hp2 : Nat.Prime (2 * 504 + 1)) (hp3 : Nat.Prime (4 * 504 + 3)) (hp4 : Nat.Prime (8 * 504 + 7)) : ∃ j : ℕ, g^[j] (8 * 504 + 7) ≤ 504 :=
  absurd hp1 (by norm_num)
private theorem exists_505 (hp1 : Nat.Prime 505) (hp2 : Nat.Prime (2 * 505 + 1)) (hp3 : Nat.Prime (4 * 505 + 3)) (hp4 : Nat.Prime (8 * 505 + 7)) : ∃ j : ℕ, g^[j] (8 * 505 + 7) ≤ 505 :=
  absurd hp1 (by norm_num)
private theorem exists_506 (hp1 : Nat.Prime 506) (hp2 : Nat.Prime (2 * 506 + 1)) (hp3 : Nat.Prime (4 * 506 + 3)) (hp4 : Nat.Prime (8 * 506 + 7)) : ∃ j : ℕ, g^[j] (8 * 506 + 7) ≤ 506 :=
  absurd hp1 (by norm_num)
private theorem exists_507 (hp1 : Nat.Prime 507) (hp2 : Nat.Prime (2 * 507 + 1)) (hp3 : Nat.Prime (4 * 507 + 3)) (hp4 : Nat.Prime (8 * 507 + 7)) : ∃ j : ℕ, g^[j] (8 * 507 + 7) ≤ 507 :=
  absurd hp1 (by norm_num)
private theorem exists_508 (hp1 : Nat.Prime 508) (hp2 : Nat.Prime (2 * 508 + 1)) (hp3 : Nat.Prime (4 * 508 + 3)) (hp4 : Nat.Prime (8 * 508 + 7)) : ∃ j : ℕ, g^[j] (8 * 508 + 7) ≤ 508 :=
  absurd hp1 (by norm_num)
private theorem exists_509 (hp1 : Nat.Prime 509) (hp2 : Nat.Prime (2 * 509 + 1)) (hp3 : Nat.Prime (4 * 509 + 3)) (hp4 : Nat.Prime (8 * 509 + 7)) : ∃ j : ℕ, g^[j] (8 * 509 + 7) ≤ 509 :=
  by
  have h1 : g 4079 = 199 := gpf_eq 8159 199 [41, 199] (by norm_num) (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_cons.mpr ⟨by norm_num, (List.forall_mem_nil _)⟩)⟩) (by decide) (by decide)
  refine ⟨1, ?_⟩
  rw [Function.iterate_succ_apply, h1, Function.iterate_zero_apply]
  norm_num
private theorem exists_510 (hp1 : Nat.Prime 510) (hp2 : Nat.Prime (2 * 510 + 1)) (hp3 : Nat.Prime (4 * 510 + 3)) (hp4 : Nat.Prime (8 * 510 + 7)) : ∃ j : ℕ, g^[j] (8 * 510 + 7) ≤ 510 :=
  absurd hp1 (by norm_num)
private theorem exists_511 (hp1 : Nat.Prime 511) (hp2 : Nat.Prime (2 * 511 + 1)) (hp3 : Nat.Prime (4 * 511 + 3)) (hp4 : Nat.Prime (8 * 511 + 7)) : ∃ j : ℕ, g^[j] (8 * 511 + 7) ≤ 511 :=
  absurd hp1 (by norm_num)
private theorem exists_512 (hp1 : Nat.Prime 512) (hp2 : Nat.Prime (2 * 512 + 1)) (hp3 : Nat.Prime (4 * 512 + 3)) (hp4 : Nat.Prime (8 * 512 + 7)) : ∃ j : ℕ, g^[j] (8 * 512 + 7) ≤ 512 :=
  absurd hp1 (by norm_num)
private theorem exists_513 (hp1 : Nat.Prime 513) (hp2 : Nat.Prime (2 * 513 + 1)) (hp3 : Nat.Prime (4 * 513 + 3)) (hp4 : Nat.Prime (8 * 513 + 7)) : ∃ j : ℕ, g^[j] (8 * 513 + 7) ≤ 513 :=
  absurd hp1 (by norm_num)
private theorem exists_514 (hp1 : Nat.Prime 514) (hp2 : Nat.Prime (2 * 514 + 1)) (hp3 : Nat.Prime (4 * 514 + 3)) (hp4 : Nat.Prime (8 * 514 + 7)) : ∃ j : ℕ, g^[j] (8 * 514 + 7) ≤ 514 :=
  absurd hp1 (by norm_num)
private theorem exists_515 (hp1 : Nat.Prime 515) (hp2 : Nat.Prime (2 * 515 + 1)) (hp3 : Nat.Prime (4 * 515 + 3)) (hp4 : Nat.Prime (8 * 515 + 7)) : ∃ j : ℕ, g^[j] (8 * 515 + 7) ≤ 515 :=
  absurd hp1 (by norm_num)
private theorem exists_516 (hp1 : Nat.Prime 516) (hp2 : Nat.Prime (2 * 516 + 1)) (hp3 : Nat.Prime (4 * 516 + 3)) (hp4 : Nat.Prime (8 * 516 + 7)) : ∃ j : ℕ, g^[j] (8 * 516 + 7) ≤ 516 :=
  absurd hp1 (by norm_num)
private theorem exists_517 (hp1 : Nat.Prime 517) (hp2 : Nat.Prime (2 * 517 + 1)) (hp3 : Nat.Prime (4 * 517 + 3)) (hp4 : Nat.Prime (8 * 517 + 7)) : ∃ j : ℕ, g^[j] (8 * 517 + 7) ≤ 517 :=
  absurd hp1 (by norm_num)
private theorem exists_518 (hp1 : Nat.Prime 518) (hp2 : Nat.Prime (2 * 518 + 1)) (hp3 : Nat.Prime (4 * 518 + 3)) (hp4 : Nat.Prime (8 * 518 + 7)) : ∃ j : ℕ, g^[j] (8 * 518 + 7) ≤ 518 :=
  absurd hp1 (by norm_num)
private theorem exists_519 (hp1 : Nat.Prime 519) (hp2 : Nat.Prime (2 * 519 + 1)) (hp3 : Nat.Prime (4 * 519 + 3)) (hp4 : Nat.Prime (8 * 519 + 7)) : ∃ j : ℕ, g^[j] (8 * 519 + 7) ≤ 519 :=
  absurd hp1 (by norm_num)
private theorem exists_520 (hp1 : Nat.Prime 520) (hp2 : Nat.Prime (2 * 520 + 1)) (hp3 : Nat.Prime (4 * 520 + 3)) (hp4 : Nat.Prime (8 * 520 + 7)) : ∃ j : ℕ, g^[j] (8 * 520 + 7) ≤ 520 :=
  absurd hp1 (by norm_num)
private theorem exists_521 (hp1 : Nat.Prime 521) (hp2 : Nat.Prime (2 * 521 + 1)) (hp3 : Nat.Prime (4 * 521 + 3)) (hp4 : Nat.Prime (8 * 521 + 7)) : ∃ j : ℕ, g^[j] (8 * 521 + 7) ≤ 521 :=
  absurd hp2 (by norm_num)
private theorem exists_522 (hp1 : Nat.Prime 522) (hp2 : Nat.Prime (2 * 522 + 1)) (hp3 : Nat.Prime (4 * 522 + 3)) (hp4 : Nat.Prime (8 * 522 + 7)) : ∃ j : ℕ, g^[j] (8 * 522 + 7) ≤ 522 :=
  absurd hp1 (by norm_num)
private theorem exists_523 (hp1 : Nat.Prime 523) (hp2 : Nat.Prime (2 * 523 + 1)) (hp3 : Nat.Prime (4 * 523 + 3)) (hp4 : Nat.Prime (8 * 523 + 7)) : ∃ j : ℕ, g^[j] (8 * 523 + 7) ≤ 523 :=
  absurd hp2 (by norm_num)
private theorem exists_524 (hp1 : Nat.Prime 524) (hp2 : Nat.Prime (2 * 524 + 1)) (hp3 : Nat.Prime (4 * 524 + 3)) (hp4 : Nat.Prime (8 * 524 + 7)) : ∃ j : ℕ, g^[j] (8 * 524 + 7) ≤ 524 :=
  absurd hp1 (by norm_num)
private theorem exists_525 (hp1 : Nat.Prime 525) (hp2 : Nat.Prime (2 * 525 + 1)) (hp3 : Nat.Prime (4 * 525 + 3)) (hp4 : Nat.Prime (8 * 525 + 7)) : ∃ j : ℕ, g^[j] (8 * 525 + 7) ≤ 525 :=
  absurd hp1 (by norm_num)
private theorem exists_526 (hp1 : Nat.Prime 526) (hp2 : Nat.Prime (2 * 526 + 1)) (hp3 : Nat.Prime (4 * 526 + 3)) (hp4 : Nat.Prime (8 * 526 + 7)) : ∃ j : ℕ, g^[j] (8 * 526 + 7) ≤ 526 :=
  absurd hp1 (by norm_num)
private theorem exists_527 (hp1 : Nat.Prime 527) (hp2 : Nat.Prime (2 * 527 + 1)) (hp3 : Nat.Prime (4 * 527 + 3)) (hp4 : Nat.Prime (8 * 527 + 7)) : ∃ j : ℕ, g^[j] (8 * 527 + 7) ≤ 527 :=
  absurd hp1 (by norm_num)
private theorem exists_528 (hp1 : Nat.Prime 528) (hp2 : Nat.Prime (2 * 528 + 1)) (hp3 : Nat.Prime (4 * 528 + 3)) (hp4 : Nat.Prime (8 * 528 + 7)) : ∃ j : ℕ, g^[j] (8 * 528 + 7) ≤ 528 :=
  absurd hp1 (by norm_num)
private theorem exists_529 (hp1 : Nat.Prime 529) (hp2 : Nat.Prime (2 * 529 + 1)) (hp3 : Nat.Prime (4 * 529 + 3)) (hp4 : Nat.Prime (8 * 529 + 7)) : ∃ j : ℕ, g^[j] (8 * 529 + 7) ≤ 529 :=
  absurd hp1 (by norm_num)
private theorem exists_530 (hp1 : Nat.Prime 530) (hp2 : Nat.Prime (2 * 530 + 1)) (hp3 : Nat.Prime (4 * 530 + 3)) (hp4 : Nat.Prime (8 * 530 + 7)) : ∃ j : ℕ, g^[j] (8 * 530 + 7) ≤ 530 :=
  absurd hp1 (by norm_num)
private theorem exists_531 (hp1 : Nat.Prime 531) (hp2 : Nat.Prime (2 * 531 + 1)) (hp3 : Nat.Prime (4 * 531 + 3)) (hp4 : Nat.Prime (8 * 531 + 7)) : ∃ j : ℕ, g^[j] (8 * 531 + 7) ≤ 531 :=
  absurd hp1 (by norm_num)
private theorem exists_532 (hp1 : Nat.Prime 532) (hp2 : Nat.Prime (2 * 532 + 1)) (hp3 : Nat.Prime (4 * 532 + 3)) (hp4 : Nat.Prime (8 * 532 + 7)) : ∃ j : ℕ, g^[j] (8 * 532 + 7) ≤ 532 :=
  absurd hp1 (by norm_num)
private theorem exists_533 (hp1 : Nat.Prime 533) (hp2 : Nat.Prime (2 * 533 + 1)) (hp3 : Nat.Prime (4 * 533 + 3)) (hp4 : Nat.Prime (8 * 533 + 7)) : ∃ j : ℕ, g^[j] (8 * 533 + 7) ≤ 533 :=
  absurd hp1 (by norm_num)
private theorem exists_534 (hp1 : Nat.Prime 534) (hp2 : Nat.Prime (2 * 534 + 1)) (hp3 : Nat.Prime (4 * 534 + 3)) (hp4 : Nat.Prime (8 * 534 + 7)) : ∃ j : ℕ, g^[j] (8 * 534 + 7) ≤ 534 :=
  absurd hp1 (by norm_num)
private theorem exists_535 (hp1 : Nat.Prime 535) (hp2 : Nat.Prime (2 * 535 + 1)) (hp3 : Nat.Prime (4 * 535 + 3)) (hp4 : Nat.Prime (8 * 535 + 7)) : ∃ j : ℕ, g^[j] (8 * 535 + 7) ≤ 535 :=
  absurd hp1 (by norm_num)
private theorem exists_536 (hp1 : Nat.Prime 536) (hp2 : Nat.Prime (2 * 536 + 1)) (hp3 : Nat.Prime (4 * 536 + 3)) (hp4 : Nat.Prime (8 * 536 + 7)) : ∃ j : ℕ, g^[j] (8 * 536 + 7) ≤ 536 :=
  absurd hp1 (by norm_num)
private theorem exists_537 (hp1 : Nat.Prime 537) (hp2 : Nat.Prime (2 * 537 + 1)) (hp3 : Nat.Prime (4 * 537 + 3)) (hp4 : Nat.Prime (8 * 537 + 7)) : ∃ j : ℕ, g^[j] (8 * 537 + 7) ≤ 537 :=
  absurd hp1 (by norm_num)
private theorem exists_538 (hp1 : Nat.Prime 538) (hp2 : Nat.Prime (2 * 538 + 1)) (hp3 : Nat.Prime (4 * 538 + 3)) (hp4 : Nat.Prime (8 * 538 + 7)) : ∃ j : ℕ, g^[j] (8 * 538 + 7) ≤ 538 :=
  absurd hp1 (by norm_num)
private theorem exists_539 (hp1 : Nat.Prime 539) (hp2 : Nat.Prime (2 * 539 + 1)) (hp3 : Nat.Prime (4 * 539 + 3)) (hp4 : Nat.Prime (8 * 539 + 7)) : ∃ j : ℕ, g^[j] (8 * 539 + 7) ≤ 539 :=
  absurd hp1 (by norm_num)
private theorem exists_540 (hp1 : Nat.Prime 540) (hp2 : Nat.Prime (2 * 540 + 1)) (hp3 : Nat.Prime (4 * 540 + 3)) (hp4 : Nat.Prime (8 * 540 + 7)) : ∃ j : ℕ, g^[j] (8 * 540 + 7) ≤ 540 :=
  absurd hp1 (by norm_num)
private theorem exists_541 (hp1 : Nat.Prime 541) (hp2 : Nat.Prime (2 * 541 + 1)) (hp3 : Nat.Prime (4 * 541 + 3)) (hp4 : Nat.Prime (8 * 541 + 7)) : ∃ j : ℕ, g^[j] (8 * 541 + 7) ≤ 541 :=
  absurd hp2 (by norm_num)
private theorem exists_542 (hp1 : Nat.Prime 542) (hp2 : Nat.Prime (2 * 542 + 1)) (hp3 : Nat.Prime (4 * 542 + 3)) (hp4 : Nat.Prime (8 * 542 + 7)) : ∃ j : ℕ, g^[j] (8 * 542 + 7) ≤ 542 :=
  absurd hp1 (by norm_num)
private theorem exists_543 (hp1 : Nat.Prime 543) (hp2 : Nat.Prime (2 * 543 + 1)) (hp3 : Nat.Prime (4 * 543 + 3)) (hp4 : Nat.Prime (8 * 543 + 7)) : ∃ j : ℕ, g^[j] (8 * 543 + 7) ≤ 543 :=
  absurd hp1 (by norm_num)
private theorem exists_544 (hp1 : Nat.Prime 544) (hp2 : Nat.Prime (2 * 544 + 1)) (hp3 : Nat.Prime (4 * 544 + 3)) (hp4 : Nat.Prime (8 * 544 + 7)) : ∃ j : ℕ, g^[j] (8 * 544 + 7) ≤ 544 :=
  absurd hp1 (by norm_num)
private theorem exists_545 (hp1 : Nat.Prime 545) (hp2 : Nat.Prime (2 * 545 + 1)) (hp3 : Nat.Prime (4 * 545 + 3)) (hp4 : Nat.Prime (8 * 545 + 7)) : ∃ j : ℕ, g^[j] (8 * 545 + 7) ≤ 545 :=
  absurd hp1 (by norm_num)
private theorem exists_546 (hp1 : Nat.Prime 546) (hp2 : Nat.Prime (2 * 546 + 1)) (hp3 : Nat.Prime (4 * 546 + 3)) (hp4 : Nat.Prime (8 * 546 + 7)) : ∃ j : ℕ, g^[j] (8 * 546 + 7) ≤ 546 :=
  absurd hp1 (by norm_num)
private theorem exists_547 (hp1 : Nat.Prime 547) (hp2 : Nat.Prime (2 * 547 + 1)) (hp3 : Nat.Prime (4 * 547 + 3)) (hp4 : Nat.Prime (8 * 547 + 7)) : ∃ j : ℕ, g^[j] (8 * 547 + 7) ≤ 547 :=
  absurd hp2 (by norm_num)
private theorem exists_548 (hp1 : Nat.Prime 548) (hp2 : Nat.Prime (2 * 548 + 1)) (hp3 : Nat.Prime (4 * 548 + 3)) (hp4 : Nat.Prime (8 * 548 + 7)) : ∃ j : ℕ, g^[j] (8 * 548 + 7) ≤ 548 :=
  absurd hp1 (by norm_num)
private theorem exists_549 (hp1 : Nat.Prime 549) (hp2 : Nat.Prime (2 * 549 + 1)) (hp3 : Nat.Prime (4 * 549 + 3)) (hp4 : Nat.Prime (8 * 549 + 7)) : ∃ j : ℕ, g^[j] (8 * 549 + 7) ≤ 549 :=
  absurd hp1 (by norm_num)
private theorem exists_550 (hp1 : Nat.Prime 550) (hp2 : Nat.Prime (2 * 550 + 1)) (hp3 : Nat.Prime (4 * 550 + 3)) (hp4 : Nat.Prime (8 * 550 + 7)) : ∃ j : ℕ, g^[j] (8 * 550 + 7) ≤ 550 :=
  absurd hp1 (by norm_num)

private theorem block_401_425 (p : ℕ) (hlo : 401 ≤ p) (hhi : p ≤ 425) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_401 h0 h1 h2 h3
  · exact exists_402 h0 h1 h2 h3
  · exact exists_403 h0 h1 h2 h3
  · exact exists_404 h0 h1 h2 h3
  · exact exists_405 h0 h1 h2 h3
  · exact exists_406 h0 h1 h2 h3
  · exact exists_407 h0 h1 h2 h3
  · exact exists_408 h0 h1 h2 h3
  · exact exists_409 h0 h1 h2 h3
  · exact exists_410 h0 h1 h2 h3
  · exact exists_411 h0 h1 h2 h3
  · exact exists_412 h0 h1 h2 h3
  · exact exists_413 h0 h1 h2 h3
  · exact exists_414 h0 h1 h2 h3
  · exact exists_415 h0 h1 h2 h3
  · exact exists_416 h0 h1 h2 h3
  · exact exists_417 h0 h1 h2 h3
  · exact exists_418 h0 h1 h2 h3
  · exact exists_419 h0 h1 h2 h3
  · exact exists_420 h0 h1 h2 h3
  · exact exists_421 h0 h1 h2 h3
  · exact exists_422 h0 h1 h2 h3
  · exact exists_423 h0 h1 h2 h3
  · exact exists_424 h0 h1 h2 h3
  · exact exists_425 h0 h1 h2 h3
private theorem block_426_450 (p : ℕ) (hlo : 426 ≤ p) (hhi : p ≤ 450) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_426 h0 h1 h2 h3
  · exact exists_427 h0 h1 h2 h3
  · exact exists_428 h0 h1 h2 h3
  · exact exists_429 h0 h1 h2 h3
  · exact exists_430 h0 h1 h2 h3
  · exact exists_431 h0 h1 h2 h3
  · exact exists_432 h0 h1 h2 h3
  · exact exists_433 h0 h1 h2 h3
  · exact exists_434 h0 h1 h2 h3
  · exact exists_435 h0 h1 h2 h3
  · exact exists_436 h0 h1 h2 h3
  · exact exists_437 h0 h1 h2 h3
  · exact exists_438 h0 h1 h2 h3
  · exact exists_439 h0 h1 h2 h3
  · exact exists_440 h0 h1 h2 h3
  · exact exists_441 h0 h1 h2 h3
  · exact exists_442 h0 h1 h2 h3
  · exact exists_443 h0 h1 h2 h3
  · exact exists_444 h0 h1 h2 h3
  · exact exists_445 h0 h1 h2 h3
  · exact exists_446 h0 h1 h2 h3
  · exact exists_447 h0 h1 h2 h3
  · exact exists_448 h0 h1 h2 h3
  · exact exists_449 h0 h1 h2 h3
  · exact exists_450 h0 h1 h2 h3
private theorem block_451_475 (p : ℕ) (hlo : 451 ≤ p) (hhi : p ≤ 475) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_451 h0 h1 h2 h3
  · exact exists_452 h0 h1 h2 h3
  · exact exists_453 h0 h1 h2 h3
  · exact exists_454 h0 h1 h2 h3
  · exact exists_455 h0 h1 h2 h3
  · exact exists_456 h0 h1 h2 h3
  · exact exists_457 h0 h1 h2 h3
  · exact exists_458 h0 h1 h2 h3
  · exact exists_459 h0 h1 h2 h3
  · exact exists_460 h0 h1 h2 h3
  · exact exists_461 h0 h1 h2 h3
  · exact exists_462 h0 h1 h2 h3
  · exact exists_463 h0 h1 h2 h3
  · exact exists_464 h0 h1 h2 h3
  · exact exists_465 h0 h1 h2 h3
  · exact exists_466 h0 h1 h2 h3
  · exact exists_467 h0 h1 h2 h3
  · exact exists_468 h0 h1 h2 h3
  · exact exists_469 h0 h1 h2 h3
  · exact exists_470 h0 h1 h2 h3
  · exact exists_471 h0 h1 h2 h3
  · exact exists_472 h0 h1 h2 h3
  · exact exists_473 h0 h1 h2 h3
  · exact exists_474 h0 h1 h2 h3
  · exact exists_475 h0 h1 h2 h3
private theorem block_476_500 (p : ℕ) (hlo : 476 ≤ p) (hhi : p ≤ 500) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_476 h0 h1 h2 h3
  · exact exists_477 h0 h1 h2 h3
  · exact exists_478 h0 h1 h2 h3
  · exact exists_479 h0 h1 h2 h3
  · exact exists_480 h0 h1 h2 h3
  · exact exists_481 h0 h1 h2 h3
  · exact exists_482 h0 h1 h2 h3
  · exact exists_483 h0 h1 h2 h3
  · exact exists_484 h0 h1 h2 h3
  · exact exists_485 h0 h1 h2 h3
  · exact exists_486 h0 h1 h2 h3
  · exact exists_487 h0 h1 h2 h3
  · exact exists_488 h0 h1 h2 h3
  · exact exists_489 h0 h1 h2 h3
  · exact exists_490 h0 h1 h2 h3
  · exact exists_491 h0 h1 h2 h3
  · exact exists_492 h0 h1 h2 h3
  · exact exists_493 h0 h1 h2 h3
  · exact exists_494 h0 h1 h2 h3
  · exact exists_495 h0 h1 h2 h3
  · exact exists_496 h0 h1 h2 h3
  · exact exists_497 h0 h1 h2 h3
  · exact exists_498 h0 h1 h2 h3
  · exact exists_499 h0 h1 h2 h3
  · exact exists_500 h0 h1 h2 h3
private theorem block_501_525 (p : ℕ) (hlo : 501 ≤ p) (hhi : p ≤ 525) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_501 h0 h1 h2 h3
  · exact exists_502 h0 h1 h2 h3
  · exact exists_503 h0 h1 h2 h3
  · exact exists_504 h0 h1 h2 h3
  · exact exists_505 h0 h1 h2 h3
  · exact exists_506 h0 h1 h2 h3
  · exact exists_507 h0 h1 h2 h3
  · exact exists_508 h0 h1 h2 h3
  · exact exists_509 h0 h1 h2 h3
  · exact exists_510 h0 h1 h2 h3
  · exact exists_511 h0 h1 h2 h3
  · exact exists_512 h0 h1 h2 h3
  · exact exists_513 h0 h1 h2 h3
  · exact exists_514 h0 h1 h2 h3
  · exact exists_515 h0 h1 h2 h3
  · exact exists_516 h0 h1 h2 h3
  · exact exists_517 h0 h1 h2 h3
  · exact exists_518 h0 h1 h2 h3
  · exact exists_519 h0 h1 h2 h3
  · exact exists_520 h0 h1 h2 h3
  · exact exists_521 h0 h1 h2 h3
  · exact exists_522 h0 h1 h2 h3
  · exact exists_523 h0 h1 h2 h3
  · exact exists_524 h0 h1 h2 h3
  · exact exists_525 h0 h1 h2 h3
private theorem block_526_550 (p : ℕ) (hlo : 526 ≤ p) (hhi : p ≤ 550) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  interval_cases p
  · exact exists_526 h0 h1 h2 h3
  · exact exists_527 h0 h1 h2 h3
  · exact exists_528 h0 h1 h2 h3
  · exact exists_529 h0 h1 h2 h3
  · exact exists_530 h0 h1 h2 h3
  · exact exists_531 h0 h1 h2 h3
  · exact exists_532 h0 h1 h2 h3
  · exact exists_533 h0 h1 h2 h3
  · exact exists_534 h0 h1 h2 h3
  · exact exists_535 h0 h1 h2 h3
  · exact exists_536 h0 h1 h2 h3
  · exact exists_537 h0 h1 h2 h3
  · exact exists_538 h0 h1 h2 h3
  · exact exists_539 h0 h1 h2 h3
  · exact exists_540 h0 h1 h2 h3
  · exact exists_541 h0 h1 h2 h3
  · exact exists_542 h0 h1 h2 h3
  · exact exists_543 h0 h1 h2 h3
  · exact exists_544 h0 h1 h2 h3
  · exact exists_545 h0 h1 h2 h3
  · exact exists_546 h0 h1 h2 h3
  · exact exists_547 h0 h1 h2 h3
  · exact exists_548 h0 h1 h2 h3
  · exact exists_549 h0 h1 h2 h3
  · exact exists_550 h0 h1 h2 h3

private theorem of_range (p : ℕ) (hlo : 401 ≤ p) (hN : p ≤ 550) (h0 : p.Prime) (h1 : (2 * p + 1).Prime) (h2 : (4 * p + 3).Prime) (h3 : (8 * p + 7).Prime) :
    ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p := by
  rcases Nat.lt_or_ge p 426 with h426 | h426
  · exact block_401_425 p hlo (Nat.lt_succ_iff.mp h426) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 451 with h451 | h451
  · exact block_426_450 p h426 (Nat.lt_succ_iff.mp h451) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 476 with h476 | h476
  · exact block_451_475 p h451 (Nat.lt_succ_iff.mp h476) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 501 with h501 | h501
  · exact block_476_500 p h476 (Nat.lt_succ_iff.mp h501) h0 h1 h2 h3
  rcases Nat.lt_or_ge p 526 with h526 | h526
  · exact block_501_525 p h501 (Nat.lt_succ_iff.mp h526) h0 h1 h2 h3
  exact block_526_550 p h526 hN h0 h1 h2 h3

def H1 : Prop := ∀ p : ℕ, 400 < p → p ≤ 550 → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

def H2 : Prop := ∀ p : ℕ, 550 < p → p.Prime → (2 * p + 1).Prime → (4 * p + 3).Prime → (8 * p + 7).Prime → ∃ j : ℕ, g^[j] (8 * p + 7) ≤ p

theorem H1_holds : H1 := by
  intro p hlo hhi h0 h1 h2 h3
  have hl : 401 ≤ p := by omega
  exact of_range p hl hhi h0 h1 h2 h3

theorem main : H1 → H2 → OMA.R_oeis_a391269_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo a0 a1 a2 a3
  by_cases hle : p ≤ 550
  · exact h1 p hlo hle a0 a1 a2 a3
  · exact h2 p (by omega) a0 a1 a2 a3

end OMA.R_oeis_a391269_R1_H2_R1_H1_R1_H2_R1
