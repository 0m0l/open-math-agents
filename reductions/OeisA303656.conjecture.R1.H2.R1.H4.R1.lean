import OMAReductions.R_OeisA303656_conjecture_R1_H2_R1
import Mathlib

/-!
  Every n with 500 < n ≤ 660 satisfying the side condition of claim H4 of OeisA303656.conjecture.R1.H2.R1
  is witnessed by explicit exponents c and d; the residual is factored explicitly.
  The leftover is every n > 660.
-/

namespace OMA.R_OeisA303656_conjecture_R1_H2_R1_H4_R1

private theorem exists_501 (hc0 : 500 < 501) (hc1 : 501 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 501 ∧
      ∀ q ∈ (501 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (501 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_502 (hc0 : 500 < 502) (hc1 : 502 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 502 ∧
      ∀ q ∈ (502 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (502 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 502 - (2) = 500 := by norm_num
  rw [show 502 - (3 ^ 0 + 5 ^ 0) = 500 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (5 ^ 3) := by rw [show (2 ^ 2 * (5 ^ 3):ℕ) = 500 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq5
    exact absurd h3 (by decide)
private theorem exists_503 (hc0 : 500 < 503) (hc1 : 503 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 503 ∧
      ∀ q ∈ (503 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (503 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_504 (hc0 : 500 < 504) (hc1 : 504 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 504 ∧
      ∀ q ∈ (504 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (504 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 504 - (4) = 500 := by norm_num
  rw [show 504 - (3 ^ 1 + 5 ^ 0) = 500 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (5 ^ 3) := by rw [show (2 ^ 2 * (5 ^ 3):ℕ) = 500 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq5
    exact absurd h3 (by decide)
private theorem exists_505 (hc0 : 500 < 505) (hc1 : 505 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 505 ∧
      ∀ q ∈ (505 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (505 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_506 (hc0 : 500 < 506) (hc1 : 506 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 506 ∧
      ∀ q ∈ (506 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (506 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 506 - (6) = 500 := by norm_num
  rw [show 506 - (3 ^ 0 + 5 ^ 1) = 500 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (5 ^ 3) := by rw [show (2 ^ 2 * (5 ^ 3):ℕ) = 500 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq5
    exact absurd h3 (by decide)
private theorem exists_507 (hc0 : 500 < 507) (hc1 : 507 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 507 ∧
      ∀ q ∈ (507 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (507 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_508 (hc0 : 500 < 508) (hc1 : 508 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 508 ∧
      ∀ q ∈ (508 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (508 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 508 - (26) = 482 := by norm_num
  rw [show 508 - (3 ^ 0 + 5 ^ 2) = 482 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (241) := by rw [show (2 * (241):ℕ) = 482 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq241 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq241
    exact absurd h3 (by decide)
private theorem exists_509 (hc0 : 500 < 509) (hc1 : 509 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 509 ∧
      ∀ q ∈ (509 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (509 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_510 (hc0 : 500 < 510) (hc1 : 510 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 510 ∧
      ∀ q ∈ (510 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (510 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 510 - (26) = 484 := by norm_num
  rw [show 510 - (3 ^ 0 + 5 ^ 2) = 484 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (11 ^ 2) := by rw [show (2 ^ 2 * (11 ^ 2):ℕ) = 484 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq11 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq11
    haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    rw [show (484:ℕ) = 11 ^ 2 * (2 ^ 2) by norm_num,
      padicValNat.mul (by norm_num) (by norm_num)]
    rw [padicValNat.prime_pow]
    have hz : padicValNat 11 (2 ^ 2) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact ⟨1, by omega⟩
private theorem exists_511 (hc0 : 500 < 511) (hc1 : 511 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 511 ∧
      ∀ q ∈ (511 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (511 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_512 (hc0 : 500 < 512) (hc1 : 512 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 512 ∧
      ∀ q ∈ (512 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (512 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 512 - (126) = 386 := by norm_num
  rw [show 512 - (3 ^ 0 + 5 ^ 3) = 386 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (193) := by rw [show (2 * (193):ℕ) = 386 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq193 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq193
    exact absurd h3 (by decide)
private theorem exists_513 (hc0 : 500 < 513) (hc1 : 513 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 513 ∧
      ∀ q ∈ (513 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (513 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_514 (hc0 : 500 < 514) (hc1 : 514 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 514 ∧
      ∀ q ∈ (514 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (514 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 514 - (2) = 512 := by norm_num
  rw [show 514 - (3 ^ 0 + 5 ^ 0) = 512 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 9 := by rw [show (2 ^ 9:ℕ) = 512 by norm_num]; exact hd
  have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hdvd); subst hq2
  exact absurd h3 (by decide)
private theorem exists_515 (hc0 : 500 < 515) (hc1 : 515 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 515 ∧
      ∀ q ∈ (515 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (515 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_516 (hc0 : 500 < 516) (hc1 : 516 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 516 ∧
      ∀ q ∈ (516 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (516 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 516 - (2) = 514 := by norm_num
  rw [show 516 - (3 ^ 0 + 5 ^ 0) = 514 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (257) := by rw [show (2 * (257):ℕ) = 514 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq257 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq257
    exact absurd h3 (by decide)
private theorem exists_517 (hc0 : 500 < 517) (hc1 : 517 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 517 ∧
      ∀ q ∈ (517 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (517 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_518 (hc0 : 500 < 518) (hc1 : 518 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 518 ∧
      ∀ q ∈ (518 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (518 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 518 - (6) = 512 := by norm_num
  rw [show 518 - (3 ^ 0 + 5 ^ 1) = 512 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 9 := by rw [show (2 ^ 9:ℕ) = 512 by norm_num]; exact hd
  have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hdvd); subst hq2
  exact absurd h3 (by decide)
private theorem exists_519 (hc0 : 500 < 519) (hc1 : 519 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 519 ∧
      ∀ q ∈ (519 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (519 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_520 (hc0 : 500 < 520) (hc1 : 520 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 520 ∧
      ∀ q ∈ (520 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (520 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 520 - (6) = 514 := by norm_num
  rw [show 520 - (3 ^ 0 + 5 ^ 1) = 514 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (257) := by rw [show (2 * (257):ℕ) = 514 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq257 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq257
    exact absurd h3 (by decide)
private theorem exists_521 (hc0 : 500 < 521) (hc1 : 521 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 521 ∧
      ∀ q ∈ (521 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (521 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_522 (hc0 : 500 < 522) (hc1 : 522 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 522 ∧
      ∀ q ∈ (522 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (522 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 522 - (2) = 520 := by norm_num
  rw [show 522 - (3 ^ 0 + 5 ^ 0) = 520 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (5 * (13)) := by rw [show (2 ^ 3 * (5 * (13)):ℕ) = 520 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq13
      exact absurd h3 (by decide)
private theorem exists_523 (hc0 : 500 < 523) (hc1 : 523 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 523 ∧
      ∀ q ∈ (523 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (523 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_524 (hc0 : 500 < 524) (hc1 : 524 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 524 ∧
      ∀ q ∈ (524 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (524 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 524 - (2) = 522 := by norm_num
  rw [show 524 - (3 ^ 0 + 5 ^ 0) = 522 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (3 ^ 2 * (29)) := by rw [show (2 * (3 ^ 2 * (29)):ℕ) = 522 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (522:ℕ) = 3 ^ 2 * (2 * (29)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 * (29)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq29
      exact absurd h3 (by decide)
private theorem exists_525 (hc0 : 500 < 525) (hc1 : 525 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 525 ∧
      ∀ q ∈ (525 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (525 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_526 (hc0 : 500 < 526) (hc1 : 526 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 526 ∧
      ∀ q ∈ (526 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (526 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 526 - (6) = 520 := by norm_num
  rw [show 526 - (3 ^ 0 + 5 ^ 1) = 520 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (5 * (13)) := by rw [show (2 ^ 3 * (5 * (13)):ℕ) = 520 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq13
      exact absurd h3 (by decide)
private theorem exists_527 (hc0 : 500 < 527) (hc1 : 527 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 527 ∧
      ∀ q ∈ (527 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (527 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_528 (hc0 : 500 < 528) (hc1 : 528 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 528 ∧
      ∀ q ∈ (528 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (528 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 528 - (6) = 522 := by norm_num
  rw [show 528 - (3 ^ 0 + 5 ^ 1) = 522 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (3 ^ 2 * (29)) := by rw [show (2 * (3 ^ 2 * (29)):ℕ) = 522 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (522:ℕ) = 3 ^ 2 * (2 * (29)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 * (29)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq29
      exact absurd h3 (by decide)
private theorem exists_529 (hc0 : 500 < 529) (hc1 : 529 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 529 ∧
      ∀ q ∈ (529 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (529 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_530 (hc0 : 500 < 530) (hc1 : 530 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 530 ∧
      ∀ q ∈ (530 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (530 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 530 - (126) = 404 := by norm_num
  rw [show 530 - (3 ^ 0 + 5 ^ 3) = 404 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (101) := by rw [show (2 ^ 2 * (101):ℕ) = 404 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq101 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq101
    exact absurd h3 (by decide)
private theorem exists_531 (hc0 : 500 < 531) (hc1 : 531 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 531 ∧
      ∀ q ∈ (531 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (531 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_532 (hc0 : 500 < 532) (hc1 : 532 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 532 ∧
      ∀ q ∈ (532 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (532 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 532 - (2) = 530 := by norm_num
  rw [show 532 - (3 ^ 0 + 5 ^ 0) = 530 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 * (53)) := by rw [show (2 * (5 * (53)):ℕ) = 530 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq53 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq53
      exact absurd h3 (by decide)
private theorem exists_533 (hc0 : 500 < 533) (hc1 : 533 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 533 ∧
      ∀ q ∈ (533 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (533 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_534 (hc0 : 500 < 534) (hc1 : 534 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 534 ∧
      ∀ q ∈ (534 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (534 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 534 - (4) = 530 := by norm_num
  rw [show 534 - (3 ^ 1 + 5 ^ 0) = 530 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 * (53)) := by rw [show (2 * (5 * (53)):ℕ) = 530 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq53 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq53
      exact absurd h3 (by decide)
private theorem exists_535 (hc0 : 500 < 535) (hc1 : 535 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 535 ∧
      ∀ q ∈ (535 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (535 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_536 (hc0 : 500 < 536) (hc1 : 536 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 536 ∧
      ∀ q ∈ (536 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (536 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 536 - (6) = 530 := by norm_num
  rw [show 536 - (3 ^ 0 + 5 ^ 1) = 530 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 * (53)) := by rw [show (2 * (5 * (53)):ℕ) = 530 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq53 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq53
      exact absurd h3 (by decide)
private theorem exists_537 (hc0 : 500 < 537) (hc1 : 537 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 537 ∧
      ∀ q ∈ (537 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (537 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_538 (hc0 : 500 < 538) (hc1 : 538 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 538 ∧
      ∀ q ∈ (538 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (538 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 538 - (26) = 512 := by norm_num
  rw [show 538 - (3 ^ 0 + 5 ^ 2) = 512 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 9 := by rw [show (2 ^ 9:ℕ) = 512 by norm_num]; exact hd
  have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hdvd); subst hq2
  exact absurd h3 (by decide)
private theorem exists_539 (hc0 : 500 < 539) (hc1 : 539 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 539 ∧
      ∀ q ∈ (539 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (539 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_540 (hc0 : 500 < 540) (hc1 : 540 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 540 ∧
      ∀ q ∈ (540 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (540 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 540 - (2) = 538 := by norm_num
  rw [show 540 - (3 ^ 0 + 5 ^ 0) = 538 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (269) := by rw [show (2 * (269):ℕ) = 538 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq269 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq269
    exact absurd h3 (by decide)
private theorem exists_541 (hc0 : 500 < 541) (hc1 : 541 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 541 ∧
      ∀ q ∈ (541 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (541 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_542 (hc0 : 500 < 542) (hc1 : 542 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 542 ∧
      ∀ q ∈ (542 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (542 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 542 - (126) = 416 := by norm_num
  rw [show 542 - (3 ^ 0 + 5 ^ 3) = 416 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 5 * (13) := by rw [show (2 ^ 5 * (13):ℕ) = 416 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq13
    exact absurd h3 (by decide)
private theorem exists_543 (hc0 : 500 < 543) (hc1 : 543 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 543 ∧
      ∀ q ∈ (543 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (543 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_544 (hc0 : 500 < 544) (hc1 : 544 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 544 ∧
      ∀ q ∈ (544 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (544 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 544 - (6) = 538 := by norm_num
  rw [show 544 - (3 ^ 0 + 5 ^ 1) = 538 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (269) := by rw [show (2 * (269):ℕ) = 538 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq269 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq269
    exact absurd h3 (by decide)
private theorem exists_545 (hc0 : 500 < 545) (hc1 : 545 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 545 ∧
      ∀ q ∈ (545 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (545 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_546 (hc0 : 500 < 546) (hc1 : 546 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 546 ∧
      ∀ q ∈ (546 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (546 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 546 - (2) = 544 := by norm_num
  rw [show 546 - (3 ^ 0 + 5 ^ 0) = 544 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 5 * (17) := by rw [show (2 ^ 5 * (17):ℕ) = 544 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
    exact absurd h3 (by decide)
private theorem exists_547 (hc0 : 500 < 547) (hc1 : 547 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 547 ∧
      ∀ q ∈ (547 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (547 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_548 (hc0 : 500 < 548) (hc1 : 548 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 548 ∧
      ∀ q ∈ (548 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (548 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 548 - (26) = 522 := by norm_num
  rw [show 548 - (3 ^ 0 + 5 ^ 2) = 522 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (3 ^ 2 * (29)) := by rw [show (2 * (3 ^ 2 * (29)):ℕ) = 522 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (522:ℕ) = 3 ^ 2 * (2 * (29)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 * (29)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq29
      exact absurd h3 (by decide)
private theorem exists_549 (hc0 : 500 < 549) (hc1 : 549 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 549 ∧
      ∀ q ∈ (549 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (549 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_550 (hc0 : 500 < 550) (hc1 : 550 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 550 ∧
      ∀ q ∈ (550 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (550 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 550 - (2) = 548 := by norm_num
  rw [show 550 - (3 ^ 0 + 5 ^ 0) = 548 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (137) := by rw [show (2 ^ 2 * (137):ℕ) = 548 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq137 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq137
    exact absurd h3 (by decide)
private theorem exists_551 (hc0 : 500 < 551) (hc1 : 551 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 551 ∧
      ∀ q ∈ (551 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (551 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_552 (hc0 : 500 < 552) (hc1 : 552 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 552 ∧
      ∀ q ∈ (552 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (552 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 552 - (4) = 548 := by norm_num
  rw [show 552 - (3 ^ 1 + 5 ^ 0) = 548 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (137) := by rw [show (2 ^ 2 * (137):ℕ) = 548 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq137 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq137
    exact absurd h3 (by decide)
private theorem exists_553 (hc0 : 500 < 553) (hc1 : 553 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 553 ∧
      ∀ q ∈ (553 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (553 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_554 (hc0 : 500 < 554) (hc1 : 554 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 554 ∧
      ∀ q ∈ (554 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (554 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 554 - (6) = 548 := by norm_num
  rw [show 554 - (3 ^ 0 + 5 ^ 1) = 548 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (137) := by rw [show (2 ^ 2 * (137):ℕ) = 548 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq137 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq137
    exact absurd h3 (by decide)
private theorem exists_555 (hc0 : 500 < 555) (hc1 : 555 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 555 ∧
      ∀ q ∈ (555 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (555 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_556 (hc0 : 500 < 556) (hc1 : 556 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 556 ∧
      ∀ q ∈ (556 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (556 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 556 - (2) = 554 := by norm_num
  rw [show 556 - (3 ^ 0 + 5 ^ 0) = 554 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (277) := by rw [show (2 * (277):ℕ) = 554 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq277 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq277
    exact absurd h3 (by decide)
private theorem exists_557 (hc0 : 500 < 557) (hc1 : 557 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 557 ∧
      ∀ q ∈ (557 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (557 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_558 (hc0 : 500 < 558) (hc1 : 558 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 558 ∧
      ∀ q ∈ (558 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (558 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 558 - (4) = 554 := by norm_num
  rw [show 558 - (3 ^ 1 + 5 ^ 0) = 554 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (277) := by rw [show (2 * (277):ℕ) = 554 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq277 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq277
    exact absurd h3 (by decide)
private theorem exists_559 (hc0 : 500 < 559) (hc1 : 559 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 559 ∧
      ∀ q ∈ (559 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (559 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_560 (hc0 : 500 < 560) (hc1 : 560 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 560 ∧
      ∀ q ∈ (560 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (560 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 560 - (6) = 554 := by norm_num
  rw [show 560 - (3 ^ 0 + 5 ^ 1) = 554 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (277) := by rw [show (2 * (277):ℕ) = 554 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq277 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq277
    exact absurd h3 (by decide)
private theorem exists_561 (hc0 : 500 < 561) (hc1 : 561 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 561 ∧
      ∀ q ∈ (561 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (561 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_562 (hc0 : 500 < 562) (hc1 : 562 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 562 ∧
      ∀ q ∈ (562 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (562 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 562 - (126) = 436 := by norm_num
  rw [show 562 - (3 ^ 0 + 5 ^ 3) = 436 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (109) := by rw [show (2 ^ 2 * (109):ℕ) = 436 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq109 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq109
    exact absurd h3 (by decide)
private theorem exists_563 (hc0 : 500 < 563) (hc1 : 563 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 563 ∧
      ∀ q ∈ (563 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (563 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_564 (hc0 : 500 < 564) (hc1 : 564 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 564 ∧
      ∀ q ∈ (564 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (564 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 564 - (2) = 562 := by norm_num
  rw [show 564 - (3 ^ 0 + 5 ^ 0) = 562 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (281) := by rw [show (2 * (281):ℕ) = 562 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq281 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq281
    exact absurd h3 (by decide)
private theorem exists_565 (hc0 : 500 < 565) (hc1 : 565 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 565 ∧
      ∀ q ∈ (565 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (565 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_566 (hc0 : 500 < 566) (hc1 : 566 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 566 ∧
      ∀ q ∈ (566 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (566 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 566 - (4) = 562 := by norm_num
  rw [show 566 - (3 ^ 1 + 5 ^ 0) = 562 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (281) := by rw [show (2 * (281):ℕ) = 562 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq281 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq281
    exact absurd h3 (by decide)
private theorem exists_567 (hc0 : 500 < 567) (hc1 : 567 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 567 ∧
      ∀ q ∈ (567 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (567 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_568 (hc0 : 500 < 568) (hc1 : 568 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 568 ∧
      ∀ q ∈ (568 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (568 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 568 - (6) = 562 := by norm_num
  rw [show 568 - (3 ^ 0 + 5 ^ 1) = 562 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (281) := by rw [show (2 * (281):ℕ) = 562 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq281 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq281
    exact absurd h3 (by decide)
private theorem exists_569 (hc0 : 500 < 569) (hc1 : 569 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 569 ∧
      ∀ q ∈ (569 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (569 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_570 (hc0 : 500 < 570) (hc1 : 570 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 570 ∧
      ∀ q ∈ (570 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (570 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 570 - (26) = 544 := by norm_num
  rw [show 570 - (3 ^ 0 + 5 ^ 2) = 544 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 5 * (17) := by rw [show (2 ^ 5 * (17):ℕ) = 544 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
    exact absurd h3 (by decide)
private theorem exists_571 (hc0 : 500 < 571) (hc1 : 571 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 571 ∧
      ∀ q ∈ (571 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (571 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_572 (hc0 : 500 < 572) (hc1 : 572 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 572 ∧
      ∀ q ∈ (572 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (572 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 2, by norm_num, ?_⟩
  have hr : 572 - (28) = 544 := by norm_num
  rw [show 572 - (3 ^ 1 + 5 ^ 2) = 544 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 5 * (17) := by rw [show (2 ^ 5 * (17):ℕ) = 544 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
    exact absurd h3 (by decide)
private theorem exists_573 (hc0 : 500 < 573) (hc1 : 573 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 573 ∧
      ∀ q ∈ (573 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (573 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_574 (hc0 : 500 < 574) (hc1 : 574 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 574 ∧
      ∀ q ∈ (574 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (574 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 574 - (26) = 548 := by norm_num
  rw [show 574 - (3 ^ 0 + 5 ^ 2) = 548 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (137) := by rw [show (2 ^ 2 * (137):ℕ) = 548 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq137 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq137
    exact absurd h3 (by decide)
private theorem exists_575 (hc0 : 500 < 575) (hc1 : 575 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 575 ∧
      ∀ q ∈ (575 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (575 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_576 (hc0 : 500 < 576) (hc1 : 576 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 576 ∧
      ∀ q ∈ (576 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (576 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 576 - (126) = 450 := by norm_num
  rw [show 576 - (3 ^ 0 + 5 ^ 3) = 450 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (3 ^ 2 * (5 ^ 2)) := by rw [show (2 * (3 ^ 2 * (5 ^ 2)):ℕ) = 450 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (450:ℕ) = 3 ^ 2 * (2 * (5 ^ 2)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 * (5 ^ 2)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq5
      exact absurd h3 (by decide)
private theorem exists_577 (hc0 : 500 < 577) (hc1 : 577 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 577 ∧
      ∀ q ∈ (577 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (577 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_578 (hc0 : 500 < 578) (hc1 : 578 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 578 ∧
      ∀ q ∈ (578 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (578 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 578 - (2) = 576 := by norm_num
  rw [show 578 - (3 ^ 0 + 5 ^ 0) = 576 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 6 * (3 ^ 2) := by rw [show (2 ^ 6 * (3 ^ 2):ℕ) = 576 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq3
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [show (576:ℕ) = 3 ^ 2 * (2 ^ 6) by norm_num,
      padicValNat.mul (by norm_num) (by norm_num)]
    rw [padicValNat.prime_pow]
    have hz : padicValNat 3 (2 ^ 6) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact ⟨1, by omega⟩
private theorem exists_579 (hc0 : 500 < 579) (hc1 : 579 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 579 ∧
      ∀ q ∈ (579 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (579 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_580 (hc0 : 500 < 580) (hc1 : 580 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 580 ∧
      ∀ q ∈ (580 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (580 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 580 - (2) = 578 := by norm_num
  rw [show 580 - (3 ^ 0 + 5 ^ 0) = 578 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (17 ^ 2) := by rw [show (2 * (17 ^ 2):ℕ) = 578 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq17
    exact absurd h3 (by decide)
private theorem exists_581 (hc0 : 500 < 581) (hc1 : 581 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 581 ∧
      ∀ q ∈ (581 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (581 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_582 (hc0 : 500 < 582) (hc1 : 582 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 582 ∧
      ∀ q ∈ (582 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (582 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 582 - (2) = 580 := by norm_num
  rw [show 582 - (3 ^ 0 + 5 ^ 0) = 580 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (5 * (29)) := by rw [show (2 ^ 2 * (5 * (29)):ℕ) = 580 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq29
      exact absurd h3 (by decide)
private theorem exists_583 (hc0 : 500 < 583) (hc1 : 583 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 583 ∧
      ∀ q ∈ (583 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (583 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_584 (hc0 : 500 < 584) (hc1 : 584 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 584 ∧
      ∀ q ∈ (584 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (584 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 584 - (6) = 578 := by norm_num
  rw [show 584 - (3 ^ 0 + 5 ^ 1) = 578 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (17 ^ 2) := by rw [show (2 * (17 ^ 2):ℕ) = 578 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq17
    exact absurd h3 (by decide)
private theorem exists_585 (hc0 : 500 < 585) (hc1 : 585 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 585 ∧
      ∀ q ∈ (585 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (585 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_586 (hc0 : 500 < 586) (hc1 : 586 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 586 ∧
      ∀ q ∈ (586 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (586 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 586 - (2) = 584 := by norm_num
  rw [show 586 - (3 ^ 0 + 5 ^ 0) = 584 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (73) := by rw [show (2 ^ 3 * (73):ℕ) = 584 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq73 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq73
    exact absurd h3 (by decide)
private theorem exists_587 (hc0 : 500 < 587) (hc1 : 587 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 587 ∧
      ∀ q ∈ (587 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (587 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_588 (hc0 : 500 < 588) (hc1 : 588 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 588 ∧
      ∀ q ∈ (588 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (588 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 588 - (2) = 586 := by norm_num
  rw [show 588 - (3 ^ 0 + 5 ^ 0) = 586 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (293) := by rw [show (2 * (293):ℕ) = 586 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq293 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq293
    exact absurd h3 (by decide)
private theorem exists_589 (hc0 : 500 < 589) (hc1 : 589 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 589 ∧
      ∀ q ∈ (589 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (589 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_590 (hc0 : 500 < 590) (hc1 : 590 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 590 ∧
      ∀ q ∈ (590 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (590 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 590 - (6) = 584 := by norm_num
  rw [show 590 - (3 ^ 0 + 5 ^ 1) = 584 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (73) := by rw [show (2 ^ 3 * (73):ℕ) = 584 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq73 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq73
    exact absurd h3 (by decide)
private theorem exists_591 (hc0 : 500 < 591) (hc1 : 591 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 591 ∧
      ∀ q ∈ (591 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (591 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_592 (hc0 : 500 < 592) (hc1 : 592 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 592 ∧
      ∀ q ∈ (592 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (592 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 592 - (6) = 586 := by norm_num
  rw [show 592 - (3 ^ 0 + 5 ^ 1) = 586 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (293) := by rw [show (2 * (293):ℕ) = 586 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq293 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq293
    exact absurd h3 (by decide)
private theorem exists_593 (hc0 : 500 < 593) (hc1 : 593 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 593 ∧
      ∀ q ∈ (593 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (593 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_594 (hc0 : 500 < 594) (hc1 : 594 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 594 ∧
      ∀ q ∈ (594 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (594 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 594 - (2) = 592 := by norm_num
  rw [show 594 - (3 ^ 0 + 5 ^ 0) = 592 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 4 * (37) := by rw [show (2 ^ 4 * (37):ℕ) = 592 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq37 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq37
    exact absurd h3 (by decide)
private theorem exists_595 (hc0 : 500 < 595) (hc1 : 595 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 595 ∧
      ∀ q ∈ (595 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (595 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_596 (hc0 : 500 < 596) (hc1 : 596 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 596 ∧
      ∀ q ∈ (596 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (596 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 596 - (4) = 592 := by norm_num
  rw [show 596 - (3 ^ 1 + 5 ^ 0) = 592 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 4 * (37) := by rw [show (2 ^ 4 * (37):ℕ) = 592 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq37 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq37
    exact absurd h3 (by decide)
private theorem exists_597 (hc0 : 500 < 597) (hc1 : 597 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 597 ∧
      ∀ q ∈ (597 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (597 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_598 (hc0 : 500 < 598) (hc1 : 598 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 598 ∧
      ∀ q ∈ (598 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (598 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 598 - (2) = 596 := by norm_num
  rw [show 598 - (3 ^ 0 + 5 ^ 0) = 596 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (149) := by rw [show (2 ^ 2 * (149):ℕ) = 596 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq149 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq149
    exact absurd h3 (by decide)
private theorem exists_599 (hc0 : 500 < 599) (hc1 : 599 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 599 ∧
      ∀ q ∈ (599 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (599 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_600 (hc0 : 500 < 600) (hc1 : 600 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 600 ∧
      ∀ q ∈ (600 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (600 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 0, by norm_num, ?_⟩
  have hr : 600 - (4) = 596 := by norm_num
  rw [show 600 - (3 ^ 1 + 5 ^ 0) = 596 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (149) := by rw [show (2 ^ 2 * (149):ℕ) = 596 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq149 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq149
    exact absurd h3 (by decide)
private theorem exists_601 (hc0 : 500 < 601) (hc1 : 601 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 601 ∧
      ∀ q ∈ (601 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (601 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_602 (hc0 : 500 < 602) (hc1 : 602 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 602 ∧
      ∀ q ∈ (602 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (602 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 602 - (6) = 596 := by norm_num
  rw [show 602 - (3 ^ 0 + 5 ^ 1) = 596 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (149) := by rw [show (2 ^ 2 * (149):ℕ) = 596 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq149 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq149
    exact absurd h3 (by decide)
private theorem exists_603 (hc0 : 500 < 603) (hc1 : 603 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 603 ∧
      ∀ q ∈ (603 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (603 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_604 (hc0 : 500 < 604) (hc1 : 604 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 604 ∧
      ∀ q ∈ (604 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (604 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 604 - (26) = 578 := by norm_num
  rw [show 604 - (3 ^ 0 + 5 ^ 2) = 578 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (17 ^ 2) := by rw [show (2 * (17 ^ 2):ℕ) = 578 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq17
    exact absurd h3 (by decide)
private theorem exists_605 (hc0 : 500 < 605) (hc1 : 605 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 605 ∧
      ∀ q ∈ (605 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (605 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_606 (hc0 : 500 < 606) (hc1 : 606 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 606 ∧
      ∀ q ∈ (606 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (606 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 606 - (26) = 580 := by norm_num
  rw [show 606 - (3 ^ 0 + 5 ^ 2) = 580 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (5 * (29)) := by rw [show (2 ^ 2 * (5 * (29)):ℕ) = 580 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq29
      exact absurd h3 (by decide)
private theorem exists_607 (hc0 : 500 < 607) (hc1 : 607 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 607 ∧
      ∀ q ∈ (607 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (607 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_608 (hc0 : 500 < 608) (hc1 : 608 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 608 ∧
      ∀ q ∈ (608 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (608 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 608 - (126) = 482 := by norm_num
  rw [show 608 - (3 ^ 0 + 5 ^ 3) = 482 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (241) := by rw [show (2 * (241):ℕ) = 482 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq241 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq241
    exact absurd h3 (by decide)
private theorem exists_609 (hc0 : 500 < 609) (hc1 : 609 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 609 ∧
      ∀ q ∈ (609 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (609 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_610 (hc0 : 500 < 610) (hc1 : 610 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 610 ∧
      ∀ q ∈ (610 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (610 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 610 - (26) = 584 := by norm_num
  rw [show 610 - (3 ^ 0 + 5 ^ 2) = 584 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (73) := by rw [show (2 ^ 3 * (73):ℕ) = 584 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq73 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq73
    exact absurd h3 (by decide)
private theorem exists_611 (hc0 : 500 < 611) (hc1 : 611 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 611 ∧
      ∀ q ∈ (611 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (611 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_612 (hc0 : 500 < 612) (hc1 : 612 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 612 ∧
      ∀ q ∈ (612 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (612 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 612 - (2) = 610 := by norm_num
  rw [show 612 - (3 ^ 0 + 5 ^ 0) = 610 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 * (61)) := by rw [show (2 * (5 * (61)):ℕ) = 610 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq61 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq61
      exact absurd h3 (by decide)
private theorem exists_613 (hc0 : 500 < 613) (hc1 : 613 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 613 ∧
      ∀ q ∈ (613 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (613 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_614 (hc0 : 500 < 614) (hc1 : 614 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 614 ∧
      ∀ q ∈ (614 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (614 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 614 - (2) = 612 := by norm_num
  rw [show 614 - (3 ^ 0 + 5 ^ 0) = 612 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (3 ^ 2 * (17)) := by rw [show (2 ^ 2 * (3 ^ 2 * (17)):ℕ) = 612 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (612:ℕ) = 3 ^ 2 * (2 ^ 2 * (17)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 ^ 2 * (17)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
      exact absurd h3 (by decide)
private theorem exists_615 (hc0 : 500 < 615) (hc1 : 615 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 615 ∧
      ∀ q ∈ (615 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (615 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_616 (hc0 : 500 < 616) (hc1 : 616 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 616 ∧
      ∀ q ∈ (616 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (616 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 616 - (6) = 610 := by norm_num
  rw [show 616 - (3 ^ 0 + 5 ^ 1) = 610 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 * (61)) := by rw [show (2 * (5 * (61)):ℕ) = 610 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq5
      exact absurd h3 (by decide)
    ·
      have hq61 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq61
      exact absurd h3 (by decide)
private theorem exists_617 (hc0 : 500 < 617) (hc1 : 617 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 617 ∧
      ∀ q ∈ (617 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (617 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_618 (hc0 : 500 < 618) (hc1 : 618 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 618 ∧
      ∀ q ∈ (618 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (618 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 618 - (6) = 612 := by norm_num
  rw [show 618 - (3 ^ 0 + 5 ^ 1) = 612 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (3 ^ 2 * (17)) := by rw [show (2 ^ 2 * (3 ^ 2 * (17)):ℕ) = 612 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (612:ℕ) = 3 ^ 2 * (2 ^ 2 * (17)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 ^ 2 * (17)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
      exact absurd h3 (by decide)
private theorem exists_619 (hc0 : 500 < 619) (hc1 : 619 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 619 ∧
      ∀ q ∈ (619 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (619 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_620 (hc0 : 500 < 620) (hc1 : 620 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 620 ∧
      ∀ q ∈ (620 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (620 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 1, by norm_num, ?_⟩
  have hr : 620 - (8) = 612 := by norm_num
  rw [show 620 - (3 ^ 1 + 5 ^ 1) = 612 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (3 ^ 2 * (17)) := by rw [show (2 ^ 2 * (3 ^ 2 * (17)):ℕ) = 612 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (612:ℕ) = 3 ^ 2 * (2 ^ 2 * (17)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 ^ 2 * (17)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
      exact absurd h3 (by decide)
private theorem exists_621 (hc0 : 500 < 621) (hc1 : 621 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 621 ∧
      ∀ q ∈ (621 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (621 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_622 (hc0 : 500 < 622) (hc1 : 622 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 622 ∧
      ∀ q ∈ (622 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (622 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 622 - (26) = 596 := by norm_num
  rw [show 622 - (3 ^ 0 + 5 ^ 2) = 596 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (149) := by rw [show (2 ^ 2 * (149):ℕ) = 596 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq149 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq149
    exact absurd h3 (by decide)
private theorem exists_623 (hc0 : 500 < 623) (hc1 : 623 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 623 ∧
      ∀ q ∈ (623 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (623 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_624 (hc0 : 500 < 624) (hc1 : 624 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 624 ∧
      ∀ q ∈ (624 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (624 - (3 ^ c + 5 ^ d))) := by
  refine ⟨1, 2, by norm_num, ?_⟩
  have hr : 624 - (28) = 596 := by norm_num
  rw [show 624 - (3 ^ 1 + 5 ^ 2) = 596 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (149) := by rw [show (2 ^ 2 * (149):ℕ) = 596 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq149 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq149
    exact absurd h3 (by decide)
private theorem exists_625 (hc0 : 500 < 625) (hc1 : 625 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 625 ∧
      ∀ q ∈ (625 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (625 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_626 (hc0 : 500 < 626) (hc1 : 626 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 626 ∧
      ∀ q ∈ (626 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (626 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 626 - (126) = 500 := by norm_num
  rw [show 626 - (3 ^ 0 + 5 ^ 3) = 500 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (5 ^ 3) := by rw [show (2 ^ 2 * (5 ^ 3):ℕ) = 500 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq5
    exact absurd h3 (by decide)
private theorem exists_627 (hc0 : 500 < 627) (hc1 : 627 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 627 ∧
      ∀ q ∈ (627 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (627 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_628 (hc0 : 500 < 628) (hc1 : 628 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 628 ∧
      ∀ q ∈ (628 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (628 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 628 - (2) = 626 := by norm_num
  rw [show 628 - (3 ^ 0 + 5 ^ 0) = 626 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (313) := by rw [show (2 * (313):ℕ) = 626 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq313 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq313
    exact absurd h3 (by decide)
private theorem exists_629 (hc0 : 500 < 629) (hc1 : 629 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 629 ∧
      ∀ q ∈ (629 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (629 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_630 (hc0 : 500 < 630) (hc1 : 630 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 630 ∧
      ∀ q ∈ (630 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (630 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 630 - (2) = 628 := by norm_num
  rw [show 630 - (3 ^ 0 + 5 ^ 0) = 628 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (157) := by rw [show (2 ^ 2 * (157):ℕ) = 628 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq157 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq157
    exact absurd h3 (by decide)
private theorem exists_631 (hc0 : 500 < 631) (hc1 : 631 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 631 ∧
      ∀ q ∈ (631 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (631 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_632 (hc0 : 500 < 632) (hc1 : 632 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 632 ∧
      ∀ q ∈ (632 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (632 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 632 - (6) = 626 := by norm_num
  rw [show 632 - (3 ^ 0 + 5 ^ 1) = 626 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (313) := by rw [show (2 * (313):ℕ) = 626 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq313 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq313
    exact absurd h3 (by decide)
private theorem exists_633 (hc0 : 500 < 633) (hc1 : 633 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 633 ∧
      ∀ q ∈ (633 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (633 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_634 (hc0 : 500 < 634) (hc1 : 634 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 634 ∧
      ∀ q ∈ (634 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (634 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 634 - (6) = 628 := by norm_num
  rw [show 634 - (3 ^ 0 + 5 ^ 1) = 628 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (157) := by rw [show (2 ^ 2 * (157):ℕ) = 628 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq157 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq157
    exact absurd h3 (by decide)
private theorem exists_635 (hc0 : 500 < 635) (hc1 : 635 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 635 ∧
      ∀ q ∈ (635 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (635 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_636 (hc0 : 500 < 636) (hc1 : 636 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 636 ∧
      ∀ q ∈ (636 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (636 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 636 - (2) = 634 := by norm_num
  rw [show 636 - (3 ^ 0 + 5 ^ 0) = 634 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (317) := by rw [show (2 * (317):ℕ) = 634 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq317 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq317
    exact absurd h3 (by decide)
private theorem exists_637 (hc0 : 500 < 637) (hc1 : 637 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 637 ∧
      ∀ q ∈ (637 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (637 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_638 (hc0 : 500 < 638) (hc1 : 638 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 638 ∧
      ∀ q ∈ (638 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (638 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 638 - (26) = 612 := by norm_num
  rw [show 638 - (3 ^ 0 + 5 ^ 2) = 612 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 2 * (3 ^ 2 * (17)) := by rw [show (2 ^ 2 * (3 ^ 2 * (17)):ℕ) = 612 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (612:ℕ) = 3 ^ 2 * (2 ^ 2 * (17)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 ^ 2 * (17)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq17
      exact absurd h3 (by decide)
private theorem exists_639 (hc0 : 500 < 639) (hc1 : 639 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 639 ∧
      ∀ q ∈ (639 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (639 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_640 (hc0 : 500 < 640) (hc1 : 640 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 640 ∧
      ∀ q ∈ (640 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (640 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 640 - (6) = 634 := by norm_num
  rw [show 640 - (3 ^ 0 + 5 ^ 1) = 634 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (317) := by rw [show (2 * (317):ℕ) = 634 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq317 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq317
    exact absurd h3 (by decide)
private theorem exists_641 (hc0 : 500 < 641) (hc1 : 641 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 641 ∧
      ∀ q ∈ (641 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (641 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_642 (hc0 : 500 < 642) (hc1 : 642 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 642 ∧
      ∀ q ∈ (642 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (642 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 642 - (2) = 640 := by norm_num
  rw [show 642 - (3 ^ 0 + 5 ^ 0) = 640 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 7 * (5) := by rw [show (2 ^ 7 * (5):ℕ) = 640 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq5
    exact absurd h3 (by decide)
private theorem exists_643 (hc0 : 500 < 643) (hc1 : 643 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 643 ∧
      ∀ q ∈ (643 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (643 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_644 (hc0 : 500 < 644) (hc1 : 644 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 644 ∧
      ∀ q ∈ (644 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (644 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 4, by norm_num, ?_⟩
  have hr : 644 - (626) = 18 := by norm_num
  rw [show 644 - (3 ^ 0 + 5 ^ 4) = 18 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (3 ^ 2) := by rw [show (2 * (3 ^ 2):ℕ) = 18 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq3
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [show (18:ℕ) = 3 ^ 2 * (2) by norm_num,
      padicValNat.mul (by norm_num) (by norm_num)]
    rw [padicValNat.prime_pow]
    have hz : padicValNat 3 (2) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact ⟨1, by omega⟩
private theorem exists_645 (hc0 : 500 < 645) (hc1 : 645 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 645 ∧
      ∀ q ∈ (645 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (645 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_646 (hc0 : 500 < 646) (hc1 : 646 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 646 ∧
      ∀ q ∈ (646 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (646 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 646 - (6) = 640 := by norm_num
  rw [show 646 - (3 ^ 0 + 5 ^ 1) = 640 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 7 * (5) := by rw [show (2 ^ 7 * (5):ℕ) = 640 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq5
    exact absurd h3 (by decide)
private theorem exists_647 (hc0 : 500 < 647) (hc1 : 647 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 647 ∧
      ∀ q ∈ (647 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (647 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_648 (hc0 : 500 < 648) (hc1 : 648 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 648 ∧
      ∀ q ∈ (648 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (648 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 3, by norm_num, ?_⟩
  have hr : 648 - (126) = 522 := by norm_num
  rw [show 648 - (3 ^ 0 + 5 ^ 3) = 522 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (3 ^ 2 * (29)) := by rw [show (2 * (3 ^ 2 * (29)):ℕ) = 522 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq3
      haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [show (522:ℕ) = 3 ^ 2 * (2 * (29)) by norm_num,
        padicValNat.mul (by norm_num) (by norm_num)]
      rw [padicValNat.prime_pow]
      have hz : padicValNat 3 (2 * (29)) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
      exact ⟨1, by omega⟩
    ·
      have hq29 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq29
      exact absurd h3 (by decide)
private theorem exists_649 (hc0 : 500 < 649) (hc1 : 649 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 649 ∧
      ∀ q ∈ (649 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (649 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_650 (hc0 : 500 < 650) (hc1 : 650 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 650 ∧
      ∀ q ∈ (650 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (650 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 650 - (2) = 648 := by norm_num
  rw [show 650 - (3 ^ 0 + 5 ^ 0) = 648 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (3 ^ 4) := by rw [show (2 ^ 3 * (3 ^ 4):ℕ) = 648 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq3
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [show (648:ℕ) = 3 ^ 4 * (2 ^ 3) by norm_num,
      padicValNat.mul (by norm_num) (by norm_num)]
    rw [padicValNat.prime_pow]
    have hz : padicValNat 3 (2 ^ 3) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact ⟨2, by omega⟩
private theorem exists_651 (hc0 : 500 < 651) (hc1 : 651 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 651 ∧
      ∀ q ∈ (651 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (651 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_652 (hc0 : 500 < 652) (hc1 : 652 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 652 ∧
      ∀ q ∈ (652 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (652 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 652 - (2) = 650 := by norm_num
  rw [show 652 - (3 ^ 0 + 5 ^ 0) = 650 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 ^ 2 * (13)) := by rw [show (2 * (5 ^ 2 * (13)):ℕ) = 650 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq5
      exact absurd h3 (by decide)
    ·
      have hq13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq13
      exact absurd h3 (by decide)
private theorem exists_653 (hc0 : 500 < 653) (hc1 : 653 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 653 ∧
      ∀ q ∈ (653 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (653 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_654 (hc0 : 500 < 654) (hc1 : 654 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 654 ∧
      ∀ q ∈ (654 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (654 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 654 - (6) = 648 := by norm_num
  rw [show 654 - (3 ^ 0 + 5 ^ 1) = 648 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 3 * (3 ^ 4) := by rw [show (2 ^ 3 * (3 ^ 4):ℕ) = 648 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq3 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hB); subst hq3
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    rw [show (648:ℕ) = 3 ^ 4 * (2 ^ 3) by norm_num,
      padicValNat.mul (by norm_num) (by norm_num)]
    rw [padicValNat.prime_pow]
    have hz : padicValNat 3 (2 ^ 3) = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    exact ⟨2, by omega⟩
private theorem exists_655 (hc0 : 500 < 655) (hc1 : 655 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 655 ∧
      ∀ q ∈ (655 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (655 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_656 (hc0 : 500 < 656) (hc1 : 656 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 656 ∧
      ∀ q ∈ (656 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (656 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 1, by norm_num, ?_⟩
  have hr : 656 - (6) = 650 := by norm_num
  rw [show 656 - (3 ^ 0 + 5 ^ 1) = 650 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (5 ^ 2 * (13)) := by rw [show (2 * (5 ^ 2 * (13)):ℕ) = 650 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    rcases (Nat.Prime.dvd_mul hp).mp hB with hA | hB
    ·
      have hq5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq5
      exact absurd h3 (by decide)
    ·
      have hq13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq13
      exact absurd h3 (by decide)
private theorem exists_657 (hc0 : 500 < 657) (hc1 : 657 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 657 ∧
      ∀ q ∈ (657 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (657 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_658 (hc0 : 500 < 658) (hc1 : 658 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 658 ∧
      ∀ q ∈ (658 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (658 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 0, by norm_num, ?_⟩
  have hr : 658 - (2) = 656 := by norm_num
  rw [show 658 - (3 ^ 0 + 5 ^ 0) = 656 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 ^ 4 * (41) := by rw [show (2 ^ 4 * (41):ℕ) = 656 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hA); subst hq2
    exact absurd h3 (by decide)
  ·
    have hq41 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq41
    exact absurd h3 (by decide)
private theorem exists_659 (hc0 : 500 < 659) (hc1 : 659 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 659 ∧
      ∀ q ∈ (659 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (659 - (3 ^ c + 5 ^ d))) := by
  exact absurd hc1 (by decide)
private theorem exists_660 (hc0 : 500 < 660) (hc1 : 660 % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ 660 ∧
      ∀ q ∈ (660 - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (660 - (3 ^ c + 5 ^ d))) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  have hr : 660 - (26) = 634 := by norm_num
  rw [show 660 - (3 ^ 0 + 5 ^ 2) = 634 by norm_num]
  intro q hq h3
  have hp := Nat.prime_of_mem_primeFactors hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hdvd : q ∣ 2 * (317) := by rw [show (2 * (317):ℕ) = 634 by norm_num]; exact hd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with hA | hB
  ·
    have hq2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hA; subst hq2
    exact absurd h3 (by decide)
  ·
    have hq317 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hB; subst hq317
    exact absurd h3 (by decide)
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_501 hc0 hc1
  · exact exists_502 hc0 hc1
  · exact exists_503 hc0 hc1
  · exact exists_504 hc0 hc1
  · exact exists_505 hc0 hc1
  · exact exists_506 hc0 hc1
  · exact exists_507 hc0 hc1
  · exact exists_508 hc0 hc1
  · exact exists_509 hc0 hc1
  · exact exists_510 hc0 hc1
  · exact exists_511 hc0 hc1
  · exact exists_512 hc0 hc1
  · exact exists_513 hc0 hc1
  · exact exists_514 hc0 hc1
  · exact exists_515 hc0 hc1
  · exact exists_516 hc0 hc1
  · exact exists_517 hc0 hc1
  · exact exists_518 hc0 hc1
  · exact exists_519 hc0 hc1
  · exact exists_520 hc0 hc1
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_521 hc0 hc1
  · exact exists_522 hc0 hc1
  · exact exists_523 hc0 hc1
  · exact exists_524 hc0 hc1
  · exact exists_525 hc0 hc1
  · exact exists_526 hc0 hc1
  · exact exists_527 hc0 hc1
  · exact exists_528 hc0 hc1
  · exact exists_529 hc0 hc1
  · exact exists_530 hc0 hc1
  · exact exists_531 hc0 hc1
  · exact exists_532 hc0 hc1
  · exact exists_533 hc0 hc1
  · exact exists_534 hc0 hc1
  · exact exists_535 hc0 hc1
  · exact exists_536 hc0 hc1
  · exact exists_537 hc0 hc1
  · exact exists_538 hc0 hc1
  · exact exists_539 hc0 hc1
  · exact exists_540 hc0 hc1
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_541 hc0 hc1
  · exact exists_542 hc0 hc1
  · exact exists_543 hc0 hc1
  · exact exists_544 hc0 hc1
  · exact exists_545 hc0 hc1
  · exact exists_546 hc0 hc1
  · exact exists_547 hc0 hc1
  · exact exists_548 hc0 hc1
  · exact exists_549 hc0 hc1
  · exact exists_550 hc0 hc1
  · exact exists_551 hc0 hc1
  · exact exists_552 hc0 hc1
  · exact exists_553 hc0 hc1
  · exact exists_554 hc0 hc1
  · exact exists_555 hc0 hc1
  · exact exists_556 hc0 hc1
  · exact exists_557 hc0 hc1
  · exact exists_558 hc0 hc1
  · exact exists_559 hc0 hc1
  · exact exists_560 hc0 hc1
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_561 hc0 hc1
  · exact exists_562 hc0 hc1
  · exact exists_563 hc0 hc1
  · exact exists_564 hc0 hc1
  · exact exists_565 hc0 hc1
  · exact exists_566 hc0 hc1
  · exact exists_567 hc0 hc1
  · exact exists_568 hc0 hc1
  · exact exists_569 hc0 hc1
  · exact exists_570 hc0 hc1
  · exact exists_571 hc0 hc1
  · exact exists_572 hc0 hc1
  · exact exists_573 hc0 hc1
  · exact exists_574 hc0 hc1
  · exact exists_575 hc0 hc1
  · exact exists_576 hc0 hc1
  · exact exists_577 hc0 hc1
  · exact exists_578 hc0 hc1
  · exact exists_579 hc0 hc1
  · exact exists_580 hc0 hc1
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_581 hc0 hc1
  · exact exists_582 hc0 hc1
  · exact exists_583 hc0 hc1
  · exact exists_584 hc0 hc1
  · exact exists_585 hc0 hc1
  · exact exists_586 hc0 hc1
  · exact exists_587 hc0 hc1
  · exact exists_588 hc0 hc1
  · exact exists_589 hc0 hc1
  · exact exists_590 hc0 hc1
  · exact exists_591 hc0 hc1
  · exact exists_592 hc0 hc1
  · exact exists_593 hc0 hc1
  · exact exists_594 hc0 hc1
  · exact exists_595 hc0 hc1
  · exact exists_596 hc0 hc1
  · exact exists_597 hc0 hc1
  · exact exists_598 hc0 hc1
  · exact exists_599 hc0 hc1
  · exact exists_600 hc0 hc1
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_601 hc0 hc1
  · exact exists_602 hc0 hc1
  · exact exists_603 hc0 hc1
  · exact exists_604 hc0 hc1
  · exact exists_605 hc0 hc1
  · exact exists_606 hc0 hc1
  · exact exists_607 hc0 hc1
  · exact exists_608 hc0 hc1
  · exact exists_609 hc0 hc1
  · exact exists_610 hc0 hc1
  · exact exists_611 hc0 hc1
  · exact exists_612 hc0 hc1
  · exact exists_613 hc0 hc1
  · exact exists_614 hc0 hc1
  · exact exists_615 hc0 hc1
  · exact exists_616 hc0 hc1
  · exact exists_617 hc0 hc1
  · exact exists_618 hc0 hc1
  · exact exists_619 hc0 hc1
  · exact exists_620 hc0 hc1
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_621 hc0 hc1
  · exact exists_622 hc0 hc1
  · exact exists_623 hc0 hc1
  · exact exists_624 hc0 hc1
  · exact exists_625 hc0 hc1
  · exact exists_626 hc0 hc1
  · exact exists_627 hc0 hc1
  · exact exists_628 hc0 hc1
  · exact exists_629 hc0 hc1
  · exact exists_630 hc0 hc1
  · exact exists_631 hc0 hc1
  · exact exists_632 hc0 hc1
  · exact exists_633 hc0 hc1
  · exact exists_634 hc0 hc1
  · exact exists_635 hc0 hc1
  · exact exists_636 hc0 hc1
  · exact exists_637 hc0 hc1
  · exact exists_638 hc0 hc1
  · exact exists_639 hc0 hc1
  · exact exists_640 hc0 hc1
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  interval_cases n
  · exact exists_641 hc0 hc1
  · exact exists_642 hc0 hc1
  · exact exists_643 hc0 hc1
  · exact exists_644 hc0 hc1
  · exact exists_645 hc0 hc1
  · exact exists_646 hc0 hc1
  · exact exists_647 hc0 hc1
  · exact exists_648 hc0 hc1
  · exact exists_649 hc0 hc1
  · exact exists_650 hc0 hc1
  · exact exists_651 hc0 hc1
  · exact exists_652 hc0 hc1
  · exact exists_653 hc0 hc1
  · exact exists_654 hc0 hc1
  · exact exists_655 hc0 hc1
  · exact exists_656 hc0 hc1
  · exact exists_657 hc0 hc1
  · exact exists_658 hc0 hc1
  · exact exists_659 hc0 hc1
  · exact exists_660 hc0 hc1

private theorem exists_of_range (n : ℕ) (hn : 500 < n) (hN : n ≤ 660) (hc0 : 500 < n) (hc1 : n % 2 = 0) :
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d))) := by
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h521) hc0 hc1
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541) hc0 hc1
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561) hc0 hc1
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581) hc0 hc1
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_581_600 n h581 (Nat.lt_succ_iff.mp h601) hc0 hc1
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n h601 (Nat.lt_succ_iff.mp h621) hc0 hc1
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) hc0 hc1
  exact exists_block_641_660 n h641 hN hc0 hc1

def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 660 → n % 2 = 0 →
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d)))

def H2 : Prop :=
  ∀ n : ℕ, 660 < n → n % 2 = 0 →
    ∃ c d : ℕ, 3 ^ c + 5 ^ d ≤ n ∧
      ∀ q ∈ (n - (3 ^ c + 5 ^ d)).primeFactors,
        q % 4 = 3 → Even (padicValNat q (n - (3 ^ c + 5 ^ d)))

theorem H1_holds : H1 := by
  intro n hn hN hc1
  exact exists_of_range n hn hN hn hc1

theorem main : H1 → H2 → OMA.R_OeisA303656_conjecture_R1_H2_R1.H4 := by
  intro h1 h2 n hn hc1
  rcases Nat.lt_or_ge 660 n with h | h
  · exact h2 n h hc1
  · exact h1 n hn h hc1

end OMA.R_OeisA303656_conjecture_R1_H2_R1_H4_R1
